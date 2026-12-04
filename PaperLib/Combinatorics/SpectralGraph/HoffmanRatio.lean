/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.LeastEigenvalue
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.FinCases

/-!
# Hoffman's Ratio Bound and Strongly Regular Spectral Parameter Identities

This module establishes Hoffman's ratio bound (the Delsarte–Hoffman coclique bound) for finite
regular graphs in terms of the smallest adjacency eigenvalue `SimpleGraph.leastAdjEigenvalue`,
together with parameter recovery identities for strongly regular graphs from their three
eigenvalues and concrete tightness witnesses:

1. `SimpleGraph.IsRegularOfDegree.card_indep_mul_le_hoffman`,
   `SimpleGraph.IsRegularOfDegree.card_indep_le_hoffman`,
   `SimpleGraph.IsRegularOfDegree.indepNum_mul_le_hoffman`,
   `SimpleGraph.IsRegularOfDegree.hoffman_indepNum_le`: Hoffman's ratio bound
   `α(G) ≤ -|V| * λ_min / (k - λ_min)` for any `k`-regular graph (`0 < k` and `Nonempty V`, or
   equivalently `G ≠ ⊥`), proved directly from the Rayleigh quotient lower bound
   `SimpleGraph.leastAdjEigenvalue_le_dotProduct_mulVec`.
2. `SimpleGraph.coe_mu_eq_k_add_srgEigPos_mul_srgEigNeg`,
   `SimpleGraph.coe_ell_eq_k_add_srgEigPos_add_srgEigNeg_add_mul`,
   `SimpleGraph.IsSRGWith.param_recovery_of_eigs`: recovery of strongly regular parameters
   `(ℓ, μ)` from `(k, θ₁, θ₂)` via `ℓ = k + θ₁ + θ₂ + θ₁ θ₂` and `μ = k + θ₁ θ₂`.
3. Tightness and parameter recovery witnesses on `K_3` (`Fin 3`) and `cycleGraph 5` (`Fin 5`)
   under standard Lean axioms.
-/

public section

open scoped BigOperators Matrix

namespace SimpleGraph

/-! ### 1. Hoffman's Ratio Bound for Regular Graphs -/

section HoffmanBound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Hoffman's ratio bound (product form for an independent set)**:
For any `k`-regular finite simple graph `G` and any independent set `S : Finset V`,
`(S.card : ℝ) * ((k : ℝ) - G.leastAdjEigenvalue) ≤ (Fintype.card V : ℝ) * (-G.leastAdjEigenvalue)`.
This holds without division or nonemptiness side-conditions. -/
theorem IsRegularOfDegree.card_indep_mul_le_hoffman {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (S.card : ℝ) * ((k : ℝ) - G.leastAdjEigenvalue) ≤
      (Fintype.card V : ℝ) * (-G.leastAdjEigenvalue) := by
  by_cases hV : Fintype.card V = 0
  · have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hV ▸ Finset.card_le_univ S))
    simp [hV, hemp]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr G.leastAdjEigenvalue_nonpos)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  let n : ℝ := (Fintype.card V : ℝ)
  let s : ℝ := (S.card : ℝ)
  let c : ℝ := s / n
  let x : V → ℝ := fun v ↦ (if v ∈ S then (1 : ℝ) else 0) - c
  have hsum_ind : (∑ v : V, if v ∈ S then (1 : ℝ) else 0) = s := by
    simp [s]
  have hsum_ind_sq : (∑ v : V, (if v ∈ S then (1 : ℝ) else 0) ^ 2) = s := by
    have hpt : ∀ v : V, (if v ∈ S then (1 : ℝ) else 0) ^ 2 = if v ∈ S then 1 else 0 := fun v ↦ by
      split_ifs <;> norm_num
    simp [hpt, s]
  have hnorm_sq : x ⬝ᵥ x = s - s ^ 2 / n := by
    simp only [dotProduct, x]
    have hexp : ∀ v : V, ((if v ∈ S then (1 : ℝ) else 0) - c) *
        ((if v ∈ S then (1 : ℝ) else 0) - c) =
        (if v ∈ S then (1 : ℝ) else 0) ^ 2 - 2 * c * (if v ∈ S then (1 : ℝ) else 0) + c ^ 2 :=
      fun v ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_ind_sq, hsum_ind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c, n]
    field_simp [hn_ne]
    ring
  have hadj_one : ∀ u : V, (∑ v : V, G.adjMatrix ℝ u v) = (k : ℝ) := by
    intro u
    have h := congrFun (adjMatrix_mulVec_one_of_regular G hreg) u
    simpa [Matrix.mulVec, dotProduct] using h
  have hadj_one_left : ∀ v : V, (∑ u : V, G.adjMatrix ℝ u v) = (k : ℝ) := by
    intro v
    simp_rw [G.adjMatrix_apply, adj_comm, ← G.adjMatrix_apply]
    exact hadj_one v
  have hindep_zero : (∑ u : V, ∑ v : V,
      (if u ∈ S then (1 : ℝ) else 0) * G.adjMatrix ℝ u v * (if v ∈ S then (1 : ℝ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · have hnadj : ¬ G.Adj u v := fun hadj ↦ hS hu hv (G.ne_of_adj hadj) hadj
        simp [hu, hv, adjMatrix_apply, hnadj]
      · simp [hv]
    · simp [hu]
  have hquad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = -(k : ℝ) * s ^ 2 / n := by
    simp only [dotProduct, Matrix.mulVec, x]
    have hexp : ∀ u : V, ((if u ∈ S then (1 : ℝ) else 0) - c) *
        (∑ v : V, G.adjMatrix ℝ u v * ((if v ∈ S then (1 : ℝ) else 0) - c)) =
        (∑ v : V, ((if u ∈ S then (1 : ℝ) else 0) * G.adjMatrix ℝ u v *
          (if v ∈ S then (1 : ℝ) else 0) -
          c * ((if u ∈ S then (1 : ℝ) else 0) * G.adjMatrix ℝ u v) -
          c * (G.adjMatrix ℝ u v * (if v ∈ S then (1 : ℝ) else 0)) +
          c ^ 2 * G.adjMatrix ℝ u v)) := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    have hsum1 : (∑ u : V, c * ((if u ∈ S then (1 : ℝ) else 0) *
        ∑ v : V, G.adjMatrix ℝ u v)) = c * (s * (k : ℝ)) := by
      simp_rw [hadj_one, ← Finset.mul_sum, ← Finset.sum_mul, hsum_ind]
    have hsum2 : (∑ u : V, c * ∑ v : V, G.adjMatrix ℝ u v * (if v ∈ S then (1 : ℝ) else 0)) =
        c * (s * (k : ℝ)) := by
      calc (∑ u : V, c * ∑ v : V, G.adjMatrix ℝ u v * (if v ∈ S then (1 : ℝ) else 0))
          = c * ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * (if v ∈ S then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
        _ = c * ∑ v : V, ∑ u : V, G.adjMatrix ℝ u v * (if v ∈ S then (1 : ℝ) else 0) := by
              rw [Finset.sum_comm]
        _ = c * ∑ v : V, (∑ u : V, G.adjMatrix ℝ u v) * (if v ∈ S then (1 : ℝ) else 0) := by
              simp_rw [← Finset.sum_mul]
        _ = c * ∑ v : V, (k : ℝ) * (if v ∈ S then (1 : ℝ) else 0) := by
              simp_rw [hadj_one_left]
        _ = c * (s * (k : ℝ)) := by
              rw [← Finset.mul_sum, hsum_ind, mul_comm (k : ℝ) s]
    have hsum3 : (∑ u : V, c ^ 2 * ∑ v : V, G.adjMatrix ℝ u v) = c ^ 2 * (n * (k : ℝ)) := by
      simp_rw [hadj_one, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
    have hquad_sum : (∑ u : V, ((if u ∈ S then (1 : ℝ) else 0) - c) *
        (∑ v : V, G.adjMatrix ℝ u v * ((if v ∈ S then (1 : ℝ) else 0) - c))) =
        (∑ u : V, ∑ v : V, (if u ∈ S then (1 : ℝ) else 0) * G.adjMatrix ℝ u v *
          (if v ∈ S then (1 : ℝ) else 0)) -
        (∑ u : V, c * ((if u ∈ S then (1 : ℝ) else 0) * ∑ v : V, G.adjMatrix ℝ u v)) -
        (∑ u : V, c * ∑ v : V, G.adjMatrix ℝ u v * (if v ∈ S then (1 : ℝ) else 0)) +
        (∑ u : V, c ^ 2 * ∑ v : V, G.adjMatrix ℝ u v) := by
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hquad_sum, hindep_zero, hsum1, hsum2, hsum3]
    dsimp [c, n]
    field_simp [hn_ne]
    ring
  have hray := G.leastAdjEigenvalue_le_dotProduct_mulVec x
  rw [hnorm_sq, hquad] at hray
  have hmul_n : G.leastAdjEigenvalue * (n * s - s ^ 2) ≤ -(k : ℝ) * s ^ 2 := by
    have h1 : (G.leastAdjEigenvalue * (s - s ^ 2 / n)) * n ≤ (-(k : ℝ) * s ^ 2 / n) * n :=
      mul_le_mul_of_nonneg_right hray hn_pos.le
    have hlhs : (G.leastAdjEigenvalue * (s - s ^ 2 / n)) * n =
        G.leastAdjEigenvalue * (n * s - s ^ 2) := by
      calc (G.leastAdjEigenvalue * (s - s ^ 2 / n)) * n
          = G.leastAdjEigenvalue * (s * n - (s ^ 2 / n) * n) := by ring
        _ = G.leastAdjEigenvalue * (n * s - s ^ 2) := by
            rw [div_mul_cancel₀ _ hn_ne, mul_comm s n]
    have hrhs : (-(k : ℝ) * s ^ 2 / n) * n = -(k : ℝ) * s ^ 2 :=
      div_mul_cancel₀ _ hn_ne
    rwa [hlhs, hrhs] at h1
  have hfactor : s * (s * ((k : ℝ) - G.leastAdjEigenvalue)) ≤
      s * (n * (-G.leastAdjEigenvalue)) := by
    nlinarith
  exact le_of_mul_le_mul_left hfactor hS_pos

/-- **Hoffman's ratio bound (product form for `indepNum`)**:
For any `k`-regular finite simple graph `G`,
`(G.indepNum : ℝ) * ((k : ℝ) - G.leastAdjEigenvalue) ≤
  (Fintype.card V : ℝ) * (-G.leastAdjEigenvalue)`. -/
theorem IsRegularOfDegree.indepNum_mul_le_hoffman {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (G.indepNum : ℝ) * ((k : ℝ) - G.leastAdjEigenvalue) ≤
      (Fintype.card V : ℝ) * (-G.leastAdjEigenvalue) := by
  obtain ⟨S, hSind⟩ := G.exists_isNIndepSet_indepNum
  have h := hreg.card_indep_mul_le_hoffman hSind.isIndepSet
  rwa [hSind.card_eq] at h

/-- Strict positivity of `(k : ℝ) - G.leastAdjEigenvalue` whenever `0 < k`. -/
theorem IsRegularOfDegree.sub_leastAdjEigenvalue_pos {k : ℕ}
    (_hreg : G.IsRegularOfDegree k) (hk : 0 < k) :
    0 < (k : ℝ) - G.leastAdjEigenvalue := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hle : G.leastAdjEigenvalue ≤ 0 := G.leastAdjEigenvalue_nonpos
  linarith

/-- **Hoffman's ratio bound (division form for an independent set)**:
For any `k`-regular finite simple graph `G` with `0 < k`, every independent
set `S : Finset V` satisfies
`(S.card : ℝ) ≤ -(Fintype.card V : ℝ) * G.leastAdjEigenvalue / ((k : ℝ) - G.leastAdjEigenvalue)`. -/
theorem IsRegularOfDegree.card_indep_le_hoffman {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 0 < k) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (S.card : ℝ) ≤
      -(Fintype.card V : ℝ) * G.leastAdjEigenvalue / ((k : ℝ) - G.leastAdjEigenvalue) := by
  have hden : 0 < (k : ℝ) - G.leastAdjEigenvalue := hreg.sub_leastAdjEigenvalue_pos hk
  rw [le_div_iff₀ hden, neg_mul, ← mul_neg]
  exact hreg.card_indep_mul_le_hoffman hS

/-- **Hoffman's ratio bound (Delsarte–Hoffman bound on `indepNum`)**:
For any `k`-regular finite simple graph `G` with `0 < k`,
`(G.indepNum : ℝ) ≤
  -(Fintype.card V : ℝ) * G.leastAdjEigenvalue / ((k : ℝ) - G.leastAdjEigenvalue)`. -/
theorem IsRegularOfDegree.hoffman_indepNum_le {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 0 < k) :
    (G.indepNum : ℝ) ≤
      -(Fintype.card V : ℝ) * G.leastAdjEigenvalue / ((k : ℝ) - G.leastAdjEigenvalue) := by
  have hden : 0 < (k : ℝ) - G.leastAdjEigenvalue := hreg.sub_leastAdjEigenvalue_pos hk
  rw [le_div_iff₀ hden, neg_mul, ← mul_neg]
  exact hreg.indepNum_mul_le_hoffman

/-- **Hoffman's ratio bound from `G ≠ ⊥`**:
For any `k`-regular finite simple graph `G` with `G ≠ ⊥`, both `Nonempty V` and `0 < k` hold
automatically, so `(G.indepNum : ℝ) ≤
  -(Fintype.card V : ℝ) * G.leastAdjEigenvalue / ((k : ℝ) - G.leastAdjEigenvalue)`. -/
theorem IsRegularOfDegree.hoffman_indepNum_le_of_ne_bot {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hG : G ≠ ⊥) :
    let _ : Nonempty V := not_isEmpty_iff.mp fun _ ↦ hG (Subsingleton.elim _ _)
    (G.indepNum : ℝ) ≤
      -(Fintype.card V : ℝ) * G.leastAdjEigenvalue / ((k : ℝ) - G.leastAdjEigenvalue) := by
  let _ : Nonempty V := not_isEmpty_iff.mp fun _ ↦ hG (Subsingleton.elim _ _)
  have hk : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.le_zero.mp (not_lt.mp hk0)
    subst hk_eq
    apply hG
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    have hdeg := hreg u
    have hpos : 0 < G.degree u := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
    omega
  exact hreg.hoffman_indepNum_le hk

end HoffmanBound

/-! ### 2. Strongly Regular Parameter Recovery from Eigenvalues -/

section SRGParameters

/-- Recovery of `μ` from `(k, θ₁, θ₂)` in a strongly regular graph: when
`0 ≤ srgDiscriminant k ℓ μ`, `(μ : ℝ) = (k : ℝ) + srgEigPos k ℓ μ * srgEigNeg k ℓ μ`. -/
theorem coe_mu_eq_k_add_srgEigPos_mul_srgEigNeg {k ℓ μ : ℕ}
    (hΔ : 0 ≤ srgDiscriminant k ℓ μ) :
    (μ : ℝ) = (k : ℝ) + srgEigPos k ℓ μ * srgEigNeg k ℓ μ := by
  rw [srgEigPos_mul_srgEigNeg hΔ]
  ring

/-- Recovery of `ℓ` from `(k, θ₁, θ₂)` in a strongly regular graph: when
`0 ≤ srgDiscriminant k ℓ μ`,
`(ℓ : ℝ) = (k : ℝ) + srgEigPos k ℓ μ + srgEigNeg k ℓ μ + srgEigPos k ℓ μ * srgEigNeg k ℓ μ`. -/
theorem coe_ell_eq_k_add_srgEigPos_add_srgEigNeg_add_mul {k ℓ μ : ℕ}
    (hΔ : 0 ≤ srgDiscriminant k ℓ μ) :
    (ℓ : ℝ) = (k : ℝ) + srgEigPos k ℓ μ + srgEigNeg k ℓ μ +
      srgEigPos k ℓ μ * srgEigNeg k ℓ μ := by
  rw [add_assoc (k : ℝ), srgEigPos_add_srgEigNeg, srgEigPos_mul_srgEigNeg hΔ]
  ring

/-- Complete parameter recovery on an SRG `G.IsSRGWith n k ℓ μ`
(`hμ : 0 < μ`, `hkn : k + 1 < n`). -/
theorem IsSRGWith.param_recovery_of_eigs {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    (μ : ℝ) = (k : ℝ) + srgEigPos k ℓ μ * srgEigNeg k ℓ μ ∧
      (ℓ : ℝ) = (k : ℝ) + srgEigPos k ℓ μ + srgEigNeg k ℓ μ +
        srgEigPos k ℓ μ * srgEigNeg k ℓ μ := by
  have hΔ := (hG.srgDiscriminant_pos hμ hkn).le
  exact ⟨coe_mu_eq_k_add_srgEigPos_mul_srgEigNeg hΔ,
    coe_ell_eq_k_add_srgEigPos_add_srgEigNeg_add_mul hΔ⟩

end SRGParameters

/-! ### 3. Tightness and Separation Witnesses -/

section Witnesses

/-- Tightness of Hoffman's ratio bound on `K_3` (`Fin 3`): `indepNum = 1`, `k = 2`, `λ_min = -1`,
and the Hoffman bound `-3 * (-1) / (2 - (-1)) = 1` is attained with equality. -/
theorem hoffman_tight_completeGraph_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    G.IsRegularOfDegree 2 ∧
      G.indepNum = 1 ∧
      G.leastAdjEigenvalue = -1 ∧
      -(Fintype.card (Fin 3) : ℝ) * G.leastAdjEigenvalue / ((2 : ℝ) - G.leastAdjEigenvalue) =
        (G.indepNum : ℝ) := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by
    fin_cases v <;> decide
  have hind : G.indepNum = 1 := by
    obtain ⟨S, hSind⟩ := G.exists_isNIndepSet_indepNum
    have hsub : (S : Set (Fin 3)).Subsingleton := fun a ha b hb ↦ by
      by_contra hab
      exact hSind.isIndepSet ha hb hab (by simp [G, hab])
    have hle : S.card ≤ 1 := Finset.card_le_one.mpr hsub
    have hge : 1 ≤ G.indepNum := by
      have hs : G.IsIndepSet (({(0 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3)) :=
        fun a ha b hb hab ↦ absurd (by simp_all) hab
      simpa using hs.card_le_indepNum
    have hcard := hSind.card_eq
    omega
  have heig : G.leastAdjEigenvalue = -1 := leastAdjEigenvalue_completeGraph_fin_three
  refine ⟨hreg, hind, heig, ?_⟩
  rw [Fintype.card_fin, hind, heig]
  norm_num

/-- SRG parameter recovery witness on `cycleGraph 5` (`IsSRGWith 5 2 0 1`). -/
theorem srg_param_recovery_cycleGraph_five :
    (cycleGraph 5).IsSRGWith 5 2 0 1 ∧
      (1 : ℝ) = (2 : ℝ) + srgEigPos 2 0 1 * srgEigNeg 2 0 1 ∧
      (0 : ℝ) = (2 : ℝ) + srgEigPos 2 0 1 + srgEigNeg 2 0 1 +
        srgEigPos 2 0 1 * srgEigNeg 2 0 1 := by
  have hsrg : (cycleGraph 5).IsSRGWith 5 2 0 1 := isSRGWith_cycleGraph_five
  have hrec := IsSRGWith.param_recovery_of_eigs hsrg (by decide) (by decide)
  exact ⟨hsrg, by simpa using hrec.1, by simpa using hrec.2⟩

end Witnesses

end SimpleGraph

end
