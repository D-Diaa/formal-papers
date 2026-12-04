module

public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import PaperLib.Combinatorics.SmallUnitDistance.SmallOrder
public import PaperLib.Meta.Megatheorem

import PaperLib.Combinatorics.SimpleGraph.UnitDistance.ConvexDegreeBound
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Superlinear Planar Unit-Distance Upper Bounds and Convex Degree Inequalities

This module formalizes superlinear upper bounds on the edge count of finite planar unit-distance
graphs—spanning Erdős's classical strict $v^{3/2}$ bound, the medium-order convex degree inequality
of Ágoston and Pálvölgyi (2022, Section 4) proved unconditionally under standard Lean axioms, and
the crossing-number $v^{4/3}$ bound of Ágoston and Pálvölgyi (2022, Theorem 1)—together with
discrete-convex monotonicity and fractional ceiling–floor interfaces, two-dimensional real inner
product space transfers (`Module.rank ℝ E = 2`), small-order unconditional proofs for `v ≤ 7`, and
hypothesis-sharpness witnesses at `v = 2` and in dimension `4` (Lenz's orthogonal-circles
realization of $K_{m, k}$ in `ℝ⁴`):

1. **Discrete-convex & fractional interfaces (under standard Lean axioms)**:
   `PaperLib.SimpleGraph.agostonPalvolgyiConvexLHS`, its exact Pascal reduction
   (`PaperLib.SimpleGraph.agostonPalvolgyiConvexLHS_eq`), unit-step recurrence
   (`PaperLib.SimpleGraph.agostonPalvolgyiConvexLHS_succ`), strict and weak monotonicity in the edge
   count (`PaperLib.SimpleGraph.agostonPalvolgyiConvexLHS_strictMono`,
   `PaperLib.SimpleGraph.agostonPalvolgyiConvexLHS_mono`), and equivalence with the real fractional
   ceiling–floor inequality (`PaperLib.SimpleGraph.agostonPalvolgyi_real_iff_convexLHS_le`).
2. **Erdős's strict $v^{3/2}$ planar bound (under standard Lean axioms)**: deduced unconditionally
   from Reiman's $K_{2,3}$-free bound for `1 ≤ n`
   (`PaperLib.SimpleGraph.reiman_three_lt_rpow_three_halves`,
   `PaperLib.SimpleGraph.planarMaxUnitDistances_lt_rpow_three_halves`,
   `PaperLib.SimpleGraph.maxUnitDistances_lt_rpow_three_halves`,
   `PaperLib.SimpleGraph.ncard_edgeSet_lt_rpow_three_halves_of_rank_eq_two`,
   `PaperLib.SimpleGraph.ncard_edgeSet_lt_rpow_three_halves`).
3. **Small-order unconditional proofs (`v ≤ 7`) and sharpness witnesses (under standard Lean
   axioms)**: unconditional verification of both Ágoston–Pálvölgyi bounds for `Nat.card V ≤ 7`
   from `planarMaxUnitDistances 0..7 = 0, 0, 1, 3, 5, 7, 9, 12`, sharpness of `3 ≤ v` at `v = 2`
   (`K_2` in `ℝ²`, `28 > 26`), and Lenz's strict realization of every finite complete bipartite
   graph `completeBipartiteGraph (Fin m) (Fin k)` in `ℝ⁴` refuting $4 e^3 \le 29 v^4$ at
   `m = k = 30`.
4. **Ágoston–Pálvölgyi convex degree inequality (under standard Lean axioms) and $v^{4/3}$
   `megatheorem` pillar**: `PaperLib.SimpleGraph.agostonPalvolgyi_convex_degree_bound` and all its
   real fractional, `planarMaxUnitDistances`, and `Module.rank ℝ E = 2` corollaries are proved
   unconditionally under standard Lean axioms via
   `PaperLib.Combinatorics.SimpleGraph.UnitDistance.ConvexDegreeBound`, while
   `PaperLib.SimpleGraph.four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi` and its $v^{4/3}$
   `@[megatheorem_corollary]` interfaces remain declared on the published $v^{4/3}$ pillar.

## Main definitions

- `PaperLib.SimpleGraph.agostonPalvolgyiConvexLHS`,
  `PaperLib.SimpleGraph.topFinTwoStrictEmbeddingPlane`,
  `PaperLib.SimpleGraph.lenzBipartiteStrictEmbeddingFinFour`

## Main results

All declarations below live inside `namespace PaperLib.SimpleGraph`:

- `agostonPalvolgyiConvexLHS_eq`, `agostonPalvolgyiConvexLHS_succ`,
  `agostonPalvolgyiConvexLHS_strictMono`, `agostonPalvolgyiConvexLHS_mono`,
  `agostonPalvolgyi_real_iff_convexLHS_le`
- `reiman_three_lt_rpow_three_halves`, `planarMaxUnitDistances_lt_rpow_three_halves`,
  `maxUnitDistances_lt_rpow_three_halves`, `ncard_edgeSet_lt_rpow_three_halves_of_rank_eq_two`,
  `ncard_edgeSet_lt_rpow_three_halves`
- `four_mul_ncard_edgeSet_pow_three_le_of_card_le_seven`,
  `four_mul_ncard_edgeSet_pow_three_le_of_card_le_seven_of_rank_eq_two`,
  `agostonPalvolgyi_convex_degree_bound_of_card_le_seven`,
  `agostonPalvolgyi_convex_degree_bound_of_card_le_seven_of_rank_eq_two`,
  `isStrictUnitDistRealizable_top_fin_two_plane`, `not_agostonPalvolgyiConvexLHS_two_one_le`,
  `lenzBipartiteStrictEmbeddingFinFour_p_inl`, `lenzBipartiteStrictEmbeddingFinFour_p_inr`,
  `isStrictUnitDistRealizable_completeBipartiteGraph_fin_four`,
  `isUnitDistRealizable_completeBipartiteGraph_fin_four`,
  `not_four_mul_ncard_edgeSet_pow_three_le_completeBipartiteGraph_thirty_fin_four`
- `agostonPalvolgyi_convex_degree_bound`, `agostonPalvolgyiConvexLHS_ncard_edgeSet_le`,
  `agostonPalvolgyi_convex_degree_bound_real`,
  `agostonPalvolgyiConvexLHS_planarMaxUnitDistances_le`,
  `agostonPalvolgyi_convex_degree_bound_of_rank_eq_two`,
  `agostonPalvolgyi_convex_degree_bound_real_of_rank_eq_two`,
  `agostonPalvolgyiConvexLHS_maxUnitDistances_le`
- `four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi`, `ncard_edgeSet_le_agostonPalvolgyi_rpow`,
  `four_mul_planarMaxUnitDistances_pow_three_le`, `planarMaxUnitDistances_le_agostonPalvolgyi_rpow`,
  `four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi_of_rank_eq_two`,
  `ncard_edgeSet_le_agostonPalvolgyi_rpow_of_rank_eq_two`,
  `four_mul_maxUnitDistances_pow_three_le_agostonPalvolgyi`,
  `maxUnitDistances_le_agostonPalvolgyi_rpow`

## References

- P. Ágoston and D. Pálvölgyi, *An improved constant factor for the unit distance problem*,
  Studia Scientiarum Mathematicarum Hungarica (2022), Theorem 1 and Section 4.
  doi:10.1556/012.2022.01517
- P. Erdős, *On sets of distances of $n$ points*, Amer. Math. Monthly 53 (1946), 248–250.
  doi:10.1080/00029890.1946.11991674
- L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*,
  Combin. Probab. Comput. 6 (1997), no. 3, 353–358.
  doi:10.1017/S0963548397002976
-/

public section

open SimpleGraph (planarMaxUnitDistances planarMaxUnitDistances_def planarMaxUnitDistances_three
  planarMaxUnitDistances_four planarMaxUnitDistances_five planarMaxUnitDistances_six
  planarMaxUnitDistances_seven planarMaxUnitDistances_le_reiman maxUnitDistances
  maxUnitDistances_le_reiman maxUnitDistances_eq_planarMaxUnitDistances
  card_edgeFinset_le_maxUnitDistances exists_strictUnitDistRealizable_natCard_edgeSet_eq
  wheelSixStrictEmbeddingPlane wheelSixGraph natCard_edgeSet_wheelSixGraph
  isStrictUnitDistRealizable_wheelSixGraph_plane hexUnitPoint isStrictUnitDistRealizable_iff
  card_edgeSet encard_edgeSet_completeBipartiteGraph)

namespace PaperLib.SimpleGraph

/-! ### Discrete-convex degree functional, monotonicity, and fractional equivalence -/

section ConvexDegreeAlgebra

/-- Left-hand side `Φ(v, e) = (v - m) * q.choose 2 + m * (q + 1).choose 2 + 4 * e + 24` of the
Ágoston–Pálvölgyi convex degree inequality, where `q = 2 * e / v` and `m = 2 * e % v`. -/
@[expose] def agostonPalvolgyiConvexLHS (v e : ℕ) : ℕ :=
  (v - 2 * e % v) * ((2 * e / v).choose 2) +
    (2 * e % v) * ((2 * e / v + 1).choose 2) + 4 * e + 24

/-- Definitional expansion of `PaperLib.SimpleGraph.agostonPalvolgyiConvexLHS`. -/
theorem agostonPalvolgyiConvexLHS_def (v e : ℕ) :
    agostonPalvolgyiConvexLHS v e =
      (v - 2 * e % v) * ((2 * e / v).choose 2) +
        (2 * e % v) * ((2 * e / v + 1).choose 2) + 4 * e + 24 := rfl

/-- Evaluation at `e = 0` for any `v : ℕ`: `agostonPalvolgyiConvexLHS v 0 = 24`. -/
@[simp, grind =]
theorem agostonPalvolgyiConvexLHS_zero_right (v : ℕ) :
    agostonPalvolgyiConvexLHS v 0 = 24 := by
  simp [agostonPalvolgyiConvexLHS_def]

private def balancedChooseSum (v k : ℕ) : ℕ :=
  (v - k % v) * ((k / v).choose 2) + (k % v) * ((k / v + 1).choose 2)

private lemma balancedChooseSum_eq {v : ℕ} (hv : 1 ≤ v) (k : ℕ) :
    balancedChooseSum v k = v * ((k / v).choose 2) + (k % v) * (k / v) := by
  have hmod : k % v < v := Nat.mod_lt k (by omega)
  have hpascal : (k / v + 1).choose 2 = (k / v).choose 2 + (k / v) := by
    simpa [add_comm] using Nat.choose_succ_succ (k / v) 1
  dsimp only [balancedChooseSum]
  rw [hpascal, left_distrib, ← add_assoc, ← right_distrib, Nat.sub_add_cancel hmod.le]

private lemma balancedChooseSum_succ {v : ℕ} (hv : 1 ≤ v) (k : ℕ) :
    balancedChooseSum v (k + 1) = balancedChooseSum v k + k / v := by
  rw [balancedChooseSum_eq hv (k + 1), balancedChooseSum_eq hv k]
  set q := k / v
  set m := k % v
  have hmod : m < v := Nat.mod_lt k (by omega)
  have hdiv_id : k = v * q + m := (Nat.div_add_mod k v).symm
  by_cases hm : m + 1 < v
  · have hk1 : k + 1 = (m + 1) + q * v := by nlinarith [hdiv_id]
    have hdiv1 : (k + 1) / v = q := by
      rw [hk1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hm, zero_add]
    have hmod1 : (k + 1) % v = m + 1 := by
      rw [hk1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
    rw [hdiv1, hmod1]
    ring
  · have hmv : m + 1 = v := by omega
    have hk1 : k + 1 = (q + 1) * v := by nlinarith [hdiv_id, hmv]
    have hdiv1 : (k + 1) / v = q + 1 := by
      rw [hk1, Nat.mul_div_cancel _ (by omega)]
    have hmod1 : (k + 1) % v = 0 := by
      rw [hk1, Nat.mul_mod_left]
    have hpascal : (q + 1).choose 2 = q.choose 2 + q := by
      simpa [add_comm] using Nat.choose_succ_succ q 1
    rw [hdiv1, hmod1, hpascal, zero_mul, add_zero, left_distrib, ← hmv]
    ring

/-- Simplified Pascal form of `agostonPalvolgyiConvexLHS v e` when `1 ≤ v`:
`v * ((2 * e / v).choose 2) + (2 * e % v) * (2 * e / v) + 4 * e + 24`. -/
theorem agostonPalvolgyiConvexLHS_eq {v : ℕ} (hv : 1 ≤ v) (e : ℕ) :
    agostonPalvolgyiConvexLHS v e =
      v * ((2 * e / v).choose 2) + (2 * e % v) * (2 * e / v) + 4 * e + 24 := by
  change balancedChooseSum v (2 * e) + 4 * e + 24 = _
  rw [balancedChooseSum_eq hv (2 * e)]

/-- Exact unit-step recurrence for `agostonPalvolgyiConvexLHS v` (`1 ≤ v`): incrementing `e` by `1`
adds `(2 * e) / v + (2 * e + 1) / v + 4`. -/
theorem agostonPalvolgyiConvexLHS_succ {v : ℕ} (hv : 1 ≤ v) (e : ℕ) :
    agostonPalvolgyiConvexLHS v (e + 1) =
      agostonPalvolgyiConvexLHS v e + 2 * e / v + (2 * e + 1) / v + 4 := by
  have he2 : 2 * (e + 1) = 2 * e + 1 + 1 := by omega
  change balancedChooseSum v (2 * (e + 1)) + 4 * (e + 1) + 24 =
    (balancedChooseSum v (2 * e) + 4 * e + 24) + 2 * e / v + (2 * e + 1) / v + 4
  rw [he2, balancedChooseSum_succ hv (2 * e + 1), balancedChooseSum_succ hv (2 * e)]
  omega

/-- For fixed `v ≥ 1`, `agostonPalvolgyiConvexLHS v` is strictly increasing in the edge count. -/
theorem agostonPalvolgyiConvexLHS_strictMono {v : ℕ} (hv : 1 ≤ v) :
    StrictMono (agostonPalvolgyiConvexLHS v) :=
  strictMono_nat_of_lt_succ fun e ↦ by
    rw [agostonPalvolgyiConvexLHS_succ hv e, add_assoc, add_assoc]
    exact Nat.lt_add_of_pos_right (by positivity)

/-- Monotonicity of `agostonPalvolgyiConvexLHS v` in the edge count (`1 ≤ v`, `e₁ ≤ e₂`). -/
theorem agostonPalvolgyiConvexLHS_mono {v e₁ e₂ : ℕ} (hv : 1 ≤ v) (he : e₁ ≤ e₂) :
    agostonPalvolgyiConvexLHS v e₁ ≤ agostonPalvolgyiConvexLHS v e₂ :=
  (agostonPalvolgyiConvexLHS_strictMono hv).monotone he

/-- Equivalence between the integer convex degree inequality
`agostonPalvolgyiConvexLHS v e ≤ v ^ 2 + 11 * v` and the real fractional ceiling–floor formula
`2 * r - 11 + 24 / v + (1 - s) * (⌊r⌋₊.choose 2) + s * (⌈r⌉₊.choose 2) ≤ v` (`r = 2e / v`,
`s = r - ⌊r⌋₊`) for every `v ≥ 1` and `e : ℕ`. -/
theorem agostonPalvolgyi_real_iff_convexLHS_le {v e : ℕ} (hv : 1 ≤ v) :
    (let r : ℝ := 2 * (e : ℝ) / (v : ℝ)
     let s : ℝ := r - (⌊r⌋₊ : ℝ)
     2 * r - 11 + 24 / (v : ℝ) +
       (1 - s) * ((⌊r⌋₊.choose 2 : ℕ) : ℝ) + s * ((⌈r⌉₊.choose 2 : ℕ) : ℝ) ≤ (v : ℝ)) ↔
      agostonPalvolgyiConvexLHS v e ≤ v ^ 2 + 11 * v := by
  dsimp only
  set q : ℕ := 2 * e / v
  set m : ℕ := 2 * e % v
  set r : ℝ := 2 * (e : ℝ) / (v : ℝ)
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
  have hm_lt : m < v := Nat.mod_lt (2 * e) (by omega)
  have hm_lt_real : (m : ℝ) < (v : ℝ) := Nat.cast_lt.mpr hm_lt
  have hdiv_mod_nat : v * q + m = 2 * e := Nat.div_add_mod (2 * e) v
  have hdiv_mod_real : (v : ℝ) * (q : ℝ) + (m : ℝ) = 2 * (e : ℝ) := by exact_mod_cast hdiv_mod_nat
  have hr_decomp : r = (q : ℝ) + (m : ℝ) / (v : ℝ) := by
    dsimp only [r]
    rw [← hdiv_mod_real, add_div, mul_comm (v : ℝ) (q : ℝ), mul_div_cancel_right₀ (q : ℝ) hv_ne]
  have hfloor : ⌊r⌋₊ = q := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    refine ⟨?_, ?_⟩
    · rw [hr_decomp]
      linarith [div_nonneg (Nat.cast_nonneg m) hv_pos.le]
    · rw [hr_decomp]
      have hdiv_lt : (m : ℝ) / (v : ℝ) < 1 := (div_lt_one hv_pos).mpr hm_lt_real
      linarith
  set s : ℝ := r - (⌊r⌋₊ : ℝ)
  have hs_eq : s = (m : ℝ) / (v : ℝ) := by
    dsimp only [s]
    rw [hfloor, hr_decomp, add_sub_cancel_left]
  have hconv_term :
      (v : ℝ) * ((1 - s) * ((⌊r⌋₊.choose 2 : ℕ) : ℝ) + s * ((⌈r⌉₊.choose 2 : ℕ) : ℝ)) =
        ((v - m : ℕ) : ℝ) * ((q.choose 2 : ℕ) : ℝ) + (m : ℝ) * (((q + 1).choose 2 : ℕ) : ℝ) := by
    rw [hfloor, hs_eq, Nat.cast_sub hm_lt.le]
    by_cases hm0 : m = 0
    · have hr_nat : r = (q : ℝ) := by rw [hr_decomp, hm0]; simp
      have hceil : ⌈r⌉₊ = q := by rw [hr_nat, Nat.ceil_natCast]
      rw [hceil, hm0]
      simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hceil : ⌈r⌉₊ = q + 1 := by
        apply (Nat.ceil_eq_iff (by omega)).mpr
        rw [Nat.add_sub_cancel, hr_decomp]
        refine ⟨?_, ?_⟩
        · linarith [div_pos hm_pos hv_pos]
        · push_cast
          linarith [(div_lt_one hv_pos).mpr hm_lt_real]
      rw [hceil]
      field_simp [hv_ne]
  have h2rv : (v : ℝ) * (2 * r) = 4 * (e : ℝ) := by
    dsimp only [r]
    field_simp [hv_ne]
    ring
  have hlhs_mul :
      (v : ℝ) * (2 * r - 11 + 24 / (v : ℝ) +
          (1 - s) * ((⌊r⌋₊.choose 2 : ℕ) : ℝ) + s * ((⌈r⌉₊.choose 2 : ℕ) : ℝ)) =
        (agostonPalvolgyiConvexLHS v e : ℝ) - 11 * (v : ℝ) := by
    have hsplit :
        (v : ℝ) * (2 * r - 11 + 24 / (v : ℝ) +
            (1 - s) * ((⌊r⌋₊.choose 2 : ℕ) : ℝ) + s * ((⌈r⌉₊.choose 2 : ℕ) : ℝ)) =
          (v : ℝ) * (2 * r) - 11 * (v : ℝ) + (v : ℝ) * (24 / (v : ℝ)) +
            (v : ℝ) * ((1 - s) * ((⌊r⌋₊.choose 2 : ℕ) : ℝ) +
              s * ((⌈r⌉₊.choose 2 : ℕ) : ℝ)) := by ring
    rw [hsplit, h2rv, mul_div_cancel₀ 24 hv_ne, hconv_term, agostonPalvolgyiConvexLHS_def]
    push_cast
    ring
  constructor
  · intro hreal
    have hmul := mul_le_mul_of_nonneg_left hreal hv_pos.le
    rw [hlhs_mul] at hmul
    have hreal_nat : (agostonPalvolgyiConvexLHS v e : ℝ) ≤ ((v ^ 2 + 11 * v : ℕ) : ℝ) := by
      push_cast
      nlinarith [hmul]
    exact_mod_cast hreal_nat
  · intro hnat
    have hreal_nat : (agostonPalvolgyiConvexLHS v e : ℝ) ≤ ((v ^ 2 + 11 * v : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal_nat
    have hmul :
        (v : ℝ) * (2 * r - 11 + 24 / (v : ℝ) +
            (1 - s) * ((⌊r⌋₊.choose 2 : ℕ) : ℝ) + s * ((⌈r⌉₊.choose 2 : ℕ) : ℝ)) ≤
          (v : ℝ) * (v : ℝ) := by
      rw [hlhs_mul]
      nlinarith [hreal_nat]
    exact le_of_mul_le_mul_left hmul hv_pos

end ConvexDegreeAlgebra

/-! ### Finite-graph `edgeSet.ncard` bridge to `maxUnitDistances` -/

section FiniteEdgeCardBridge

private theorem ncard_edgeSet_le_maxUnitDistances_of_finite {V E : Type*} [Finite V]
    [MetricSpace E] {G : SimpleGraph V} (hG : G.IsUnitDistRealizable E) :
    G.edgeSet.ncard ≤ maxUnitDistances E (Nat.card V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← Set.fintypeCard_eq_ncard, G.card_edgeSet]
  exact card_edgeFinset_le_maxUnitDistances (Nat.card_eq_fintype_card (α := V)).symm hG

private theorem rank_euclideanSpace_fin_two_eq :
    Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace_fin]
  rfl

private noncomputable def linearIsometryEquivPlane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2) :
    E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := by
  have _ : Module.Finite ℝ E := Module.finite_of_rank_eq_nat (n := 2) hdim
  have hfr : Module.finrank ℝ E = 2 := Module.finrank_eq_of_rank_eq (n := 2) hdim
  exact ((stdOrthonormalBasis ℝ E).reindex (finCongr hfr)).repr

end FiniteEdgeCardBridge

/-! ### Erdős's strict $v^{3/2}$ planar unit-distance bound (under standard Lean axioms) -/

section ErdosThreeHalvesBound

/-- For every `n ≥ 1`, Reiman's $K_{2,3}$-free upper bound is strictly smaller than `n ^ (3 / 2)`:
`(n / 4) * (1 + √(8n - 7)) < n ^ (3 / 2)`. -/
theorem reiman_three_lt_rpow_three_halves {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 4 * (1 + Real.sqrt (8 * (n : ℝ) - 7)) < (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn1
  have hsqn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hrad_lt : 8 * (n : ℝ) - 7 < (4 * Real.sqrt (n : ℝ) - 1) ^ 2 := by
    have hdiff : (4 * Real.sqrt (n : ℝ) - 1) ^ 2 - (8 * (n : ℝ) - 7) =
        8 * (Real.sqrt (n : ℝ) - 1 / 2) ^ 2 + 6 := by nlinarith [hsqn_sq]
    nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 1 / 2), hdiff]
  have hsqrt_lt : Real.sqrt (8 * (n : ℝ) - 7) < 4 * Real.sqrt (n : ℝ) - 1 :=
    (Real.sqrt_lt' (by linarith)).mpr hrad_lt
  have hrpow : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,
      show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hn_pos, Real.rpow_one]
  have hmul : (n : ℝ) / 4 * (1 + Real.sqrt (8 * (n : ℝ) - 7)) <
      (n : ℝ) / 4 * (4 * Real.sqrt (n : ℝ)) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  linarith [hmul, hrpow]

/-- Erdős's strict $n^{3/2}$ upper bound on `planarMaxUnitDistances n` for every `n ≥ 1`. -/
theorem planarMaxUnitDistances_lt_rpow_three_halves {n : ℕ} (hn : 1 ≤ n) :
    (planarMaxUnitDistances n : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) :=
  (planarMaxUnitDistances_le_reiman hn).trans_lt (reiman_three_lt_rpow_three_halves hn)

/-- Erdős's strict $n^{3/2}$ upper bound on `maxUnitDistances E n` in any two-dimensional real
inner product space `E` (`Module.rank ℝ E = 2`) for `n ≥ 1`. -/
theorem maxUnitDistances_lt_rpow_three_halves {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2) {n : ℕ} (hn : 1 ≤ n) :
    (maxUnitDistances E n : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) :=
  (maxUnitDistances_le_reiman hdim hn).trans_lt (reiman_three_lt_rpow_three_halves hn)

/-- Erdős's strict $v^{3/2}$ edge bound for any nonempty finite simple graph `G` unit-distance
realizable in a two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`,
`1 ≤ Nat.card V`). -/
theorem ncard_edgeSet_lt_rpow_three_halves_of_rank_eq_two {V E : Type*} [Finite V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2)
    (G : SimpleGraph V) (hG : G.IsUnitDistRealizable E) (hn : 1 ≤ Nat.card V) :
    (G.edgeSet.ncard : ℝ) < (Nat.card V : ℝ) ^ (3 / 2 : ℝ) := by
  have hle : (G.edgeSet.ncard : ℝ) ≤ (maxUnitDistances E (Nat.card V) : ℝ) := by
    exact_mod_cast ncard_edgeSet_le_maxUnitDistances_of_finite hG
  exact hle.trans_lt (maxUnitDistances_lt_rpow_three_halves hdim hn)

/-- Erdős's strict $v^{3/2}$ edge bound for any nonempty finite planar unit-distance graph
(`1 ≤ Nat.card V`). -/
theorem ncard_edgeSet_lt_rpow_three_halves {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) (hn : 1 ≤ Nat.card V) :
    (G.edgeSet.ncard : ℝ) < (Nat.card V : ℝ) ^ (3 / 2 : ℝ) :=
  ncard_edgeSet_lt_rpow_three_halves_of_rank_eq_two rank_euclideanSpace_fin_two_eq G hG hn

end ErdosThreeHalvesBound

/-! ### Unconditional small-order proofs (`v ≤ 7`) and sharpness witnesses (`v = 2`, `ℝ⁴`) -/

section SmallOrderAndSharpness

/-- Unconditional verification of $4 u_2(n)^3 \le 29 n^4$ for all `n ≤ 7` from the exact small-order
table `u_2(0..7) = 0, 0, 1, 3, 5, 7, 9, 12`. -/
theorem four_mul_planarMaxUnitDistances_pow_three_le_of_le_seven {n : ℕ} (hn : n ≤ 7) :
    4 * planarMaxUnitDistances n ^ 3 ≤ 29 * n ^ 4 := by
  interval_cases n <;> simp

/-- Unconditional proof under standard Lean axioms of the Ágoston–Pálvölgyi $4 e^3 \le 29 v^4$
inequality for every finite planar unit-distance graph on at most `7` vertices. -/
theorem four_mul_ncard_edgeSet_pow_three_le_of_card_le_seven {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)))
    (hn : Nat.card V ≤ 7) :
    4 * G.edgeSet.ncard ^ 3 ≤ 29 * Nat.card V ^ 4 := by
  have he : G.edgeSet.ncard ≤ planarMaxUnitDistances (Nat.card V) := by
    rw [planarMaxUnitDistances_def]
    exact ncard_edgeSet_le_maxUnitDistances_of_finite hG
  exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left he 3)).trans
    (four_mul_planarMaxUnitDistances_pow_three_le_of_le_seven hn)

/-- Transfer of `four_mul_ncard_edgeSet_pow_three_le_of_card_le_seven` to any two-dimensional real
inner product space `E` (`Module.rank ℝ E = 2`). -/
theorem four_mul_ncard_edgeSet_pow_three_le_of_card_le_seven_of_rank_eq_two {V E : Type*}
    [Finite V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2)
    (G : SimpleGraph V) (hG : G.IsUnitDistRealizable E) (hn : Nat.card V ≤ 7) :
    4 * G.edgeSet.ncard ^ 3 ≤ 29 * Nat.card V ^ 4 :=
  four_mul_ncard_edgeSet_pow_three_le_of_card_le_seven G
    (hG.of_isometry (linearIsometryEquivPlane hdim).isometry) hn

/-- Unconditional verification of `agostonPalvolgyiConvexLHS n (planarMaxUnitDistances n) ≤
n ^ 2 + 11 * n` for `3 ≤ n ≤ 7`. -/
theorem agostonPalvolgyiConvexLHS_planarMaxUnitDistances_le_of_le_seven {n : ℕ}
    (hn3 : 3 ≤ n) (hn7 : n ≤ 7) :
    agostonPalvolgyiConvexLHS n (planarMaxUnitDistances n) ≤ n ^ 2 + 11 * n := by
  interval_cases n <;> simp only [planarMaxUnitDistances_three, planarMaxUnitDistances_four,
    planarMaxUnitDistances_five, planarMaxUnitDistances_six, planarMaxUnitDistances_seven] <;>
    decide

/-- Unconditional proof under standard Lean axioms of the Ágoston–Pálvölgyi convex degree
inequality for every finite planar unit-distance graph with `3 ≤ Nat.card V ≤ 7`. -/
theorem agostonPalvolgyi_convex_degree_bound_of_card_le_seven {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)))
    (hn3 : 3 ≤ Nat.card V) (hn7 : Nat.card V ≤ 7) :
    (Nat.card V - 2 * G.edgeSet.ncard % Nat.card V) *
        ((2 * G.edgeSet.ncard / Nat.card V).choose 2) +
      (2 * G.edgeSet.ncard % Nat.card V) *
        ((2 * G.edgeSet.ncard / Nat.card V + 1).choose 2) +
      4 * G.edgeSet.ncard + 24 ≤ Nat.card V ^ 2 + 11 * Nat.card V := by
  rw [← agostonPalvolgyiConvexLHS_def]
  have he : G.edgeSet.ncard ≤ planarMaxUnitDistances (Nat.card V) := by
    rw [planarMaxUnitDistances_def]
    exact ncard_edgeSet_le_maxUnitDistances_of_finite hG
  exact (agostonPalvolgyiConvexLHS_mono (by omega) he).trans
    (agostonPalvolgyiConvexLHS_planarMaxUnitDistances_le_of_le_seven hn3 hn7)

/-- Transfer of `agostonPalvolgyi_convex_degree_bound_of_card_le_seven` to any two-dimensional
real inner product space `E` (`Module.rank ℝ E = 2`). -/
theorem agostonPalvolgyi_convex_degree_bound_of_card_le_seven_of_rank_eq_two {V E : Type*}
    [Finite V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2)
    (G : SimpleGraph V) (hG : G.IsUnitDistRealizable E)
    (hn3 : 3 ≤ Nat.card V) (hn7 : Nat.card V ≤ 7) :
    (Nat.card V - 2 * G.edgeSet.ncard % Nat.card V) *
        ((2 * G.edgeSet.ncard / Nat.card V).choose 2) +
      (2 * G.edgeSet.ncard % Nat.card V) *
        ((2 * G.edgeSet.ncard / Nat.card V + 1).choose 2) +
      4 * G.edgeSet.ncard + 24 ≤ Nat.card V ^ 2 + 11 * Nat.card V :=
  agostonPalvolgyi_convex_degree_bound_of_card_le_seven G
    (hG.of_isometry (linearIsometryEquivPlane hdim).isometry) hn3 hn7

/-- Explicit strict planar unit-distance embedding of `K_2 = (⊤ : SimpleGraph (Fin 2))` via
`0 ↦ (0, 0)` and `1 ↦ (1, 0)`. -/
@[expose] noncomputable def topFinTwoStrictEmbeddingPlane :
    (⊤ : SimpleGraph (Fin 2)).StrictUnitDistEmbedding (EuclideanSpace ℝ (Fin 2)) :=
  wheelSixStrictEmbeddingPlane.embed
    { toFun := Fin.castLE (by decide : 2 ≤ 7)
      inj' := Fin.castLE_injective (by decide : 2 ≤ 7)
      map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }

/-- Vertex placement of `PaperLib.SimpleGraph.topFinTwoStrictEmbeddingPlane`. -/
@[simp, grind =]
theorem topFinTwoStrictEmbeddingPlane_p_apply (i : Fin 2) :
    topFinTwoStrictEmbeddingPlane.p i = hexUnitPoint (Fin.castLE (by decide : 2 ≤ 7) i) := rfl

/-- `K_2 = (⊤ : SimpleGraph (Fin 2))` is strictly unit-distance realizable in `ℝ²`. -/
theorem isStrictUnitDistRealizable_top_fin_two_plane :
    (⊤ : SimpleGraph (Fin 2)).IsStrictUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) :=
  isStrictUnitDistRealizable_iff.mpr ⟨topFinTwoStrictEmbeddingPlane⟩

private lemma ncard_edgeSet_top_fin_two : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
  decide

/-- Numerical violation at `(v, e) = (2, 1)`: `agostonPalvolgyiConvexLHS 2 1 = 28 > 26 =
2 ^ 2 + 11 * 2`. -/
theorem not_agostonPalvolgyiConvexLHS_two_one_le :
    ¬ (agostonPalvolgyiConvexLHS 2 1 ≤ 2 ^ 2 + 11 * 2) := by
  decide

/-- Sharpness of the `3 ≤ Nat.card V` hypothesis in `agostonPalvolgyi_convex_degree_bound`: on
`V = Fin 2`, `K_2 = ⊤` is strictly unit-distance realizable in `ℝ²` with `Nat.card (Fin 2) = 2` and
`edgeSet.ncard = 1`, yet violates the convex degree inequality (`28 ≤ 26` is false). -/
theorem not_agostonPalvolgyiConvexLHS_top_fin_two_le :
    (⊤ : SimpleGraph (Fin 2)).IsStrictUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) ∧
      Nat.card (Fin 2) = 2 ∧
      (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 ∧
      ¬ (agostonPalvolgyiConvexLHS (Nat.card (Fin 2)) (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard ≤
          Nat.card (Fin 2) ^ 2 + 11 * Nat.card (Fin 2)) := by
  refine ⟨isStrictUnitDistRealizable_top_fin_two_plane, Nat.card_fin 2, ncard_edgeSet_top_fin_two,
    ?_⟩
  rw [Nat.card_fin 2, ncard_edgeSet_top_fin_two]
  exact not_agostonPalvolgyiConvexLHS_two_one_le

private noncomputable def lenzCoord (n : ℕ) (i : Fin n) : ℝ :=
  (i.val : ℝ) / (2 * ((n : ℝ) + 1))

private lemma lenzCoord_nonneg (n : ℕ) (i : Fin n) : 0 ≤ lenzCoord n i := by
  dsimp only [lenzCoord]
  positivity

private lemma lenzCoord_lt_half (n : ℕ) (i : Fin n) : lenzCoord n i < 1 / 2 := by
  dsimp only [lenzCoord]
  have hi : (i.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (lt_trans i.isLt (Nat.lt_succ_self n))
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [div_lt_iff₀ hden]
  linarith

private lemma half_sub_lenzCoord_sq_pos (n : ℕ) (i : Fin n) :
    0 < 1 / 2 - lenzCoord n i ^ 2 := by
  have h0 := lenzCoord_nonneg n i
  have h1 := lenzCoord_lt_half n i
  nlinarith

private lemma lenzCoord_injective (n : ℕ) : Function.Injective (lenzCoord n) := by
  intro i₁ i₂ heq
  dsimp only [lenzCoord] at heq
  have hden : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hval_real : (i₁.val : ℝ) = (i₂.val : ℝ) := (div_left_inj₀ hden).mp heq
  exact Fin.ext (Nat.cast_injective hval_real)

private noncomputable def lenzPoint (m k : ℕ) : Fin m ⊕ Fin k → EuclideanSpace ℝ (Fin 4)
  | .inl i => WithLp.toLp 2 ![lenzCoord m i, Real.sqrt (1 / 2 - lenzCoord m i ^ 2), 0, 0]
  | .inr j => WithLp.toLp 2 ![0, 0, lenzCoord k j, Real.sqrt (1 / 2 - lenzCoord k j ^ 2)]

private lemma lenzPoint_injective (m k : ℕ) : Function.Injective (lenzPoint m k) := by
  intro u v huv
  rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
  · have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) huv
    exact congrArg Sum.inl (lenzCoord_injective m hc0)
  · have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) huv
    change Real.sqrt (1 / 2 - lenzCoord m i₁ ^ 2) = 0 at hc1
    have hpos := Real.sqrt_pos.mpr (half_sub_lenzCoord_sq_pos m i₁)
    linarith
  · have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) huv
    change (0 : ℝ) = Real.sqrt (1 / 2 - lenzCoord m i₂ ^ 2) at hc1
    have hpos := Real.sqrt_pos.mpr (half_sub_lenzCoord_sq_pos m i₂)
    linarith
  · have hc2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) huv
    exact congrArg Sum.inr (lenzCoord_injective k hc2)

private lemma dist_sq_four (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    Dist.dist (WithLp.toLp 2 ![a₀, a₁, a₂, a₃] : EuclideanSpace ℝ (Fin 4))
      (WithLp.toLp 2 ![b₀, b₁, b₂, b₃]) ^ 2 =
      (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 + (a₃ - b₃) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.dist_eq, sq_abs]

private lemma dist_lenzPoint_same_part_lt_one {n : ℕ} (i₁ i₂ : Fin n) :
    (lenzCoord n i₁ - lenzCoord n i₂) ^ 2 +
      (Real.sqrt (1 / 2 - lenzCoord n i₁ ^ 2) -
        Real.sqrt (1 / 2 - lenzCoord n i₂ ^ 2)) ^ 2 < 1 := by
  set t₁ := lenzCoord n i₁
  set t₂ := lenzCoord n i₂
  set r₁ := Real.sqrt (1 / 2 - t₁ ^ 2)
  set r₂ := Real.sqrt (1 / 2 - t₂ ^ 2)
  have ht₁ : 0 ≤ t₁ := lenzCoord_nonneg n i₁
  have ht₂ : 0 ≤ t₂ := lenzCoord_nonneg n i₂
  have hp₁ : 0 < 1 / 2 - t₁ ^ 2 := half_sub_lenzCoord_sq_pos n i₁
  have hp₂ : 0 < 1 / 2 - t₂ ^ 2 := half_sub_lenzCoord_sq_pos n i₂
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hp₁
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr hp₂
  have hr₁_sq : r₁ ^ 2 = 1 / 2 - t₁ ^ 2 := Real.sq_sqrt hp₁.le
  have hr₂_sq : r₂ ^ 2 = 1 / 2 - t₂ ^ 2 := Real.sq_sqrt hp₂.le
  have hprod_pos : 0 < r₁ * r₂ := mul_pos hr₁_pos hr₂_pos
  have hprod_nonneg : 0 ≤ t₁ * t₂ := mul_nonneg ht₁ ht₂
  nlinarith

/-- Lenz's explicit strict unit-distance embedding of the complete bipartite graph
`completeBipartiteGraph (Fin m) (Fin k)` into four-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 4)` along two orthogonal circles of radius `1 / √2`. -/
noncomputable def lenzBipartiteStrictEmbeddingFinFour (m k : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin k)).StrictUnitDistEmbedding
      (EuclideanSpace ℝ (Fin 4)) where
  p := ⟨lenzPoint m k, lenzPoint_injective m k⟩
  adj_iff {u v} := by
    simp only [Function.Embedding.coeFn_mk]
    have hdist_one :
        Dist.dist (lenzPoint m k u) (lenzPoint m k v) = 1 ↔
          Dist.dist (lenzPoint m k u) (lenzPoint m k v) ^ 2 = 1 :=
      ⟨fun h ↦ by rw [h, one_pow],
       fun h ↦ by nlinarith [dist_nonneg (x := lenzPoint m k u) (y := lenzPoint m k v)]⟩
    rw [hdist_one]
    rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
    · refine iff_of_false (by simp) ?_
      dsimp only [lenzPoint]
      rw [dist_sq_four]
      have hlt := dist_lenzPoint_same_part_lt_one i₁ i₂
      linarith
    · refine iff_of_true (by simp) ?_
      dsimp only [lenzPoint]
      rw [dist_sq_four]
      have hsq1 : Real.sqrt (1 / 2 - lenzCoord m i₁ ^ 2) ^ 2 = 1 / 2 - lenzCoord m i₁ ^ 2 :=
        Real.sq_sqrt (half_sub_lenzCoord_sq_pos m i₁).le
      have hsq2 : Real.sqrt (1 / 2 - lenzCoord k j₂ ^ 2) ^ 2 = 1 / 2 - lenzCoord k j₂ ^ 2 :=
        Real.sq_sqrt (half_sub_lenzCoord_sq_pos k j₂).le
      nlinarith [hsq1, hsq2]
    · refine iff_of_true (by simp) ?_
      dsimp only [lenzPoint]
      rw [dist_sq_four]
      have hsq1 : Real.sqrt (1 / 2 - lenzCoord k j₁ ^ 2) ^ 2 = 1 / 2 - lenzCoord k j₁ ^ 2 :=
        Real.sq_sqrt (half_sub_lenzCoord_sq_pos k j₁).le
      have hsq2 : Real.sqrt (1 / 2 - lenzCoord m i₂ ^ 2) ^ 2 = 1 / 2 - lenzCoord m i₂ ^ 2 :=
        Real.sq_sqrt (half_sub_lenzCoord_sq_pos m i₂).le
      nlinarith [hsq1, hsq2]
    · refine iff_of_false (by simp) ?_
      dsimp only [lenzPoint]
      rw [dist_sq_four]
      have hlt := dist_lenzPoint_same_part_lt_one j₁ j₂
      linarith

/-- Left-part vertex placement of
`PaperLib.SimpleGraph.lenzBipartiteStrictEmbeddingFinFour`. -/
@[simp, grind =]
theorem lenzBipartiteStrictEmbeddingFinFour_p_inl (m k : ℕ) (i : Fin m) :
    (lenzBipartiteStrictEmbeddingFinFour m k).p (.inl i) =
      WithLp.toLp 2 ![(i.val : ℝ) / (2 * ((m : ℝ) + 1)),
        Real.sqrt (1 / 2 - ((i.val : ℝ) / (2 * ((m : ℝ) + 1))) ^ 2), 0, 0] := by
  rw [lenzBipartiteStrictEmbeddingFinFour]
  rfl

/-- Right-part vertex placement of
`PaperLib.SimpleGraph.lenzBipartiteStrictEmbeddingFinFour`. -/
@[simp, grind =]
theorem lenzBipartiteStrictEmbeddingFinFour_p_inr (m k : ℕ) (j : Fin k) :
    (lenzBipartiteStrictEmbeddingFinFour m k).p (.inr j) =
      WithLp.toLp 2 ![0, 0, (j.val : ℝ) / (2 * ((k : ℝ) + 1)),
        Real.sqrt (1 / 2 - ((j.val : ℝ) / (2 * ((k : ℝ) + 1))) ^ 2)] := by
  rw [lenzBipartiteStrictEmbeddingFinFour]
  rfl

/-- Every finite complete bipartite graph $K_{m, k}$ is strictly unit-distance realizable in
`ℝ⁴`. -/
theorem isStrictUnitDistRealizable_completeBipartiteGraph_fin_four (m k : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin k)).IsStrictUnitDistRealizable
      (EuclideanSpace ℝ (Fin 4)) :=
  isStrictUnitDistRealizable_iff.mpr ⟨lenzBipartiteStrictEmbeddingFinFour m k⟩

/-- Every finite complete bipartite graph $K_{m, k}$ is unit-distance realizable in `ℝ⁴`. -/
theorem isUnitDistRealizable_completeBipartiteGraph_fin_four (m k : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin k)).IsUnitDistRealizable
      (EuclideanSpace ℝ (Fin 4)) :=
  (isStrictUnitDistRealizable_completeBipartiteGraph_fin_four m k).isUnitDistRealizable

private lemma ncard_edgeSet_completeBipartiteGraph (W₁ W₂ : Type*) [Finite W₁] [Finite W₂] :
    (completeBipartiteGraph W₁ W₂).edgeSet.ncard = Nat.card W₁ * Nat.card W₂ := by
  rw [Set.ncard_def, encard_edgeSet_completeBipartiteGraph, ENat.card_eq_coe_natCard,
    ENat.card_eq_coe_natCard, ← Nat.cast_mul, ENat.toNat_natCast]

/-- Dimensional sharpness of the Ágoston–Pálvölgyi $4 e^3 \le 29 v^4$ bound: in `ℝ⁴`, $K_{30, 30}$
is strictly unit-distance realizable on `60` vertices with `900` edges, refuting
`4 * e ^ 3 ≤ 29 * v ^ 4` (`2,916,000,000 > 375,840,000`). -/
theorem not_four_mul_ncard_edgeSet_pow_three_le_completeBipartiteGraph_thirty_fin_four :
    (completeBipartiteGraph (Fin 30) (Fin 30)).IsStrictUnitDistRealizable
        (EuclideanSpace ℝ (Fin 4)) ∧
      Nat.card (Fin 30 ⊕ Fin 30) = 60 ∧
      (completeBipartiteGraph (Fin 30) (Fin 30)).edgeSet.ncard = 900 ∧
      ¬ (4 * (completeBipartiteGraph (Fin 30) (Fin 30)).edgeSet.ncard ^ 3 ≤
          29 * Nat.card (Fin 30 ⊕ Fin 30) ^ 4) := by
  have hv : Nat.card (Fin 30 ⊕ Fin 30) = 60 := by simp
  have he : (completeBipartiteGraph (Fin 30) (Fin 30)).edgeSet.ncard = 900 := by
    rw [ncard_edgeSet_completeBipartiteGraph]
    simp
  refine ⟨isStrictUnitDistRealizable_completeBipartiteGraph_fin_four 30 30, hv, he, ?_⟩
  rw [hv, he]
  norm_num

end SmallOrderAndSharpness

/-! ### Ágoston–Pálvölgyi convex degree inequality (standard Lean axioms) and $v^{4/3}$ pillar -/

section AgostonPalvolgyiPillars

/-- **Ágoston–Pálvölgyi $v^{4/3}$ planar unit-distance theorem** (Ágoston and Pálvölgyi, 2022,
*Studia Sci. Math. Hungar.*, `doi:10.1556/012.2022.01517`, Theorem 1): every finite simple graph
`G` unit-distance realizable in `EuclideanSpace ℝ (Fin 2)` satisfies
`4 * |E(G)|^3 ≤ 29 * |V|^4`. -/
megatheorem four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) :
    4 * G.edgeSet.ncard ^ 3 ≤ 29 * Nat.card V ^ 4

/-- **Ágoston–Pálvölgyi convex degree inequality** (Ágoston and Pálvölgyi, 2022,
*Studia Sci. Math. Hungar.*, `doi:10.1556/012.2022.01517`, Section 4; proved unconditionally under
standard Lean axioms): every finite simple graph `G` on `v ≥ 3` vertices with `e` edges that is
unit-distance realizable in `EuclideanSpace ℝ (Fin 2)` satisfies
`(v - m) * q.choose 2 + m * (q + 1).choose 2 + 4 * e + 24 ≤ v ^ 2 + 11 * v` where `q = 2 * e / v`
and `m = 2 * e % v`. -/
theorem agostonPalvolgyi_convex_degree_bound {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) (hn : 3 ≤ Nat.card V) :
    (Nat.card V - 2 * G.edgeSet.ncard % Nat.card V) *
        ((2 * G.edgeSet.ncard / Nat.card V).choose 2) +
      (2 * G.edgeSet.ncard % Nat.card V) *
        ((2 * G.edgeSet.ncard / Nat.card V + 1).choose 2) +
      4 * G.edgeSet.ncard + 24 ≤ Nat.card V ^ 2 + 11 * Nat.card V :=
  agostonPalvolgyi_convex_degree_bound_proof G hG hn

private lemma rpow_four_thirds_of_four_mul_pow_three_le {e v : ℕ}
    (h : 4 * e ^ 3 ≤ 29 * v ^ 4) :
    (e : ℝ) ≤ (29 / 4 : ℝ) ^ (1 / 3 : ℝ) * (v : ℝ) ^ (4 / 3 : ℝ) := by
  have hreal : 4 * (e : ℝ) ^ 3 ≤ 29 * (v : ℝ) ^ 4 := by exact_mod_cast h
  have hdiv : (e : ℝ) ^ 3 ≤ (29 / 4 : ℝ) * (v : ℝ) ^ 4 := by linarith
  have he_nonneg : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hv_nonneg : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hlhs : ((e : ℝ) ^ 3) ^ (1 / 3 : ℝ) = (e : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he_nonneg]
    norm_num
  have hrhs : ((29 / 4 : ℝ) * (v : ℝ) ^ 4) ^ (1 / 3 : ℝ) =
      (29 / 4 : ℝ) ^ (1 / 3 : ℝ) * (v : ℝ) ^ (4 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (v : ℝ) 4,
      ← Real.rpow_mul hv_nonneg]
    norm_num
  rwa [hlhs, hrhs] at hrpow

/-- Real cube-root formulation of the Ágoston–Pálvölgyi planar unit-distance bound:
`|E(G)| ≤ (29 / 4) ^ (1 / 3) * |V| ^ (4 / 3)`. -/
@[megatheorem_corollary]
theorem ncard_edgeSet_le_agostonPalvolgyi_rpow {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) :
    (G.edgeSet.ncard : ℝ) ≤ (29 / 4 : ℝ) ^ (1 / 3 : ℝ) * (Nat.card V : ℝ) ^ (4 / 3 : ℝ) :=
  rpow_four_thirds_of_four_mul_pow_three_le
    (four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi G hG)

/-- Polynomial Ágoston–Pálvölgyi bound on Erdős's planar extremal unit-distance function:
`4 * planarMaxUnitDistances n ^ 3 ≤ 29 * n ^ 4` for every `n : ℕ`. -/
@[megatheorem_corollary]
theorem four_mul_planarMaxUnitDistances_pow_three_le (n : ℕ) :
    4 * planarMaxUnitDistances n ^ 3 ≤ 29 * n ^ 4 := by
  have hfin : ∃ S₀ : Finset (EuclideanSpace ℝ (Fin 2)), S₀.card = n :=
    Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) n
  obtain ⟨G, hG, hcard⟩ :=
    exists_strictUnitDistRealizable_natCard_edgeSet_eq (E := EuclideanSpace ℝ (Fin 2)) hfin
  have hncard : G.edgeSet.ncard = planarMaxUnitDistances n := by
    rw [← Nat.card_coe_set_eq, hcard, planarMaxUnitDistances_def]
  simpa [hncard, Nat.card_fin] using
    four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi G hG.isUnitDistRealizable

/-- Real `rpow` Ágoston–Pálvölgyi bound on `planarMaxUnitDistances n` for every `n : ℕ`. -/
@[megatheorem_corollary]
theorem planarMaxUnitDistances_le_agostonPalvolgyi_rpow (n : ℕ) :
    (planarMaxUnitDistances n : ℝ) ≤ (29 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) :=
  rpow_four_thirds_of_four_mul_pow_three_le (four_mul_planarMaxUnitDistances_pow_three_le n)

/-- Named-functional form of `agostonPalvolgyi_convex_degree_bound` using
`agostonPalvolgyiConvexLHS`. -/
theorem agostonPalvolgyiConvexLHS_ncard_edgeSet_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) (hn : 3 ≤ Nat.card V) :
    agostonPalvolgyiConvexLHS (Nat.card V) G.edgeSet.ncard ≤
      Nat.card V ^ 2 + 11 * Nat.card V :=
  agostonPalvolgyi_convex_degree_bound G hG hn

/-- Fractional real ceiling–floor formulation of the Ágoston–Pálvölgyi convex degree inequality for
any finite planar unit-distance graph on `v ≥ 3` vertices (`r = 2e / v`, `s = r - ⌊r⌋₊`):
`2 * r - 11 + 24 / v + (1 - s) * (⌊r⌋₊.choose 2) + s * (⌈r⌉₊.choose 2) ≤ v`. -/
theorem agostonPalvolgyi_convex_degree_bound_real {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) (hn : 3 ≤ Nat.card V) :
    let r : ℝ := 2 * (G.edgeSet.ncard : ℝ) / (Nat.card V : ℝ)
    let s : ℝ := r - (⌊r⌋₊ : ℝ)
    2 * r - 11 + 24 / (Nat.card V : ℝ) +
      (1 - s) * ((⌊r⌋₊.choose 2 : ℕ) : ℝ) + s * ((⌈r⌉₊.choose 2 : ℕ) : ℝ) ≤
      (Nat.card V : ℝ) :=
  (agostonPalvolgyi_real_iff_convexLHS_le (by omega)).mpr
    (agostonPalvolgyi_convex_degree_bound G hG hn)

/-- Ágoston–Pálvölgyi convex degree bound specialized to `planarMaxUnitDistances n` for every
`n ≥ 3`. -/
theorem agostonPalvolgyiConvexLHS_planarMaxUnitDistances_le {n : ℕ} (hn : 3 ≤ n) :
    agostonPalvolgyiConvexLHS n (planarMaxUnitDistances n) ≤ n ^ 2 + 11 * n := by
  have hfin : ∃ S₀ : Finset (EuclideanSpace ℝ (Fin 2)), S₀.card = n :=
    Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) n
  obtain ⟨G, hG, hcard⟩ :=
    exists_strictUnitDistRealizable_natCard_edgeSet_eq (E := EuclideanSpace ℝ (Fin 2)) hfin
  have hncard : G.edgeSet.ncard = planarMaxUnitDistances n := by
    rw [← Nat.card_coe_set_eq, hcard, planarMaxUnitDistances_def]
  have hbound := agostonPalvolgyiConvexLHS_ncard_edgeSet_le G hG.isUnitDistRealizable
    (by simpa [Nat.card_fin] using hn)
  simpa [hncard, Nat.card_fin] using hbound

/-- Transfer of `four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi` to any two-dimensional real
inner product space `E` (`Module.rank ℝ E = 2`). -/
@[megatheorem_corollary]
theorem four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi_of_rank_eq_two {V E : Type*}
    [Finite V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2)
    (G : SimpleGraph V) (hG : G.IsUnitDistRealizable E) :
    4 * G.edgeSet.ncard ^ 3 ≤ 29 * Nat.card V ^ 4 :=
  four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi G
    (hG.of_isometry (linearIsometryEquivPlane hdim).isometry)

/-- Transfer of `ncard_edgeSet_le_agostonPalvolgyi_rpow` to any two-dimensional real inner product
space `E` (`Module.rank ℝ E = 2`). -/
@[megatheorem_corollary]
theorem ncard_edgeSet_le_agostonPalvolgyi_rpow_of_rank_eq_two {V E : Type*} [Finite V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2)
    (G : SimpleGraph V) (hG : G.IsUnitDistRealizable E) :
    (G.edgeSet.ncard : ℝ) ≤ (29 / 4 : ℝ) ^ (1 / 3 : ℝ) * (Nat.card V : ℝ) ^ (4 / 3 : ℝ) :=
  rpow_four_thirds_of_four_mul_pow_three_le
    (four_mul_ncard_edgeSet_pow_three_le_agostonPalvolgyi_of_rank_eq_two hdim G hG)

/-- Polynomial Ágoston–Pálvölgyi bound on `maxUnitDistances E n` in any two-dimensional real inner
product space `E` (`Module.rank ℝ E = 2`). -/
@[megatheorem_corollary]
theorem four_mul_maxUnitDistances_pow_three_le_agostonPalvolgyi {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2) (n : ℕ) :
    4 * maxUnitDistances E n ^ 3 ≤ 29 * n ^ 4 := by
  rw [maxUnitDistances_eq_planarMaxUnitDistances hdim]
  exact four_mul_planarMaxUnitDistances_pow_three_le n

/-- Real `rpow` Ágoston–Pálvölgyi bound on `maxUnitDistances E n` in any two-dimensional real inner
product space `E` (`Module.rank ℝ E = 2`). -/
@[megatheorem_corollary]
theorem maxUnitDistances_le_agostonPalvolgyi_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2) (n : ℕ) :
    (maxUnitDistances E n : ℝ) ≤ (29 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) := by
  rw [maxUnitDistances_eq_planarMaxUnitDistances hdim]
  exact planarMaxUnitDistances_le_agostonPalvolgyi_rpow n

/-- Transfer of `agostonPalvolgyi_convex_degree_bound` to any two-dimensional real inner product
space `E` (`Module.rank ℝ E = 2`). -/
theorem agostonPalvolgyi_convex_degree_bound_of_rank_eq_two {V E : Type*} [Finite V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2)
    (G : SimpleGraph V) (hG : G.IsUnitDistRealizable E) (hn : 3 ≤ Nat.card V) :
    (Nat.card V - 2 * G.edgeSet.ncard % Nat.card V) *
        ((2 * G.edgeSet.ncard / Nat.card V).choose 2) +
      (2 * G.edgeSet.ncard % Nat.card V) *
        ((2 * G.edgeSet.ncard / Nat.card V + 1).choose 2) +
      4 * G.edgeSet.ncard + 24 ≤ Nat.card V ^ 2 + 11 * Nat.card V :=
  agostonPalvolgyi_convex_degree_bound G
    (hG.of_isometry (linearIsometryEquivPlane hdim).isometry) hn

/-- Transfer of `agostonPalvolgyi_convex_degree_bound_real` to any two-dimensional real inner
product space `E` (`Module.rank ℝ E = 2`). -/
theorem agostonPalvolgyi_convex_degree_bound_real_of_rank_eq_two {V E : Type*} [Finite V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2)
    (G : SimpleGraph V) (hG : G.IsUnitDistRealizable E) (hn : 3 ≤ Nat.card V) :
    let r : ℝ := 2 * (G.edgeSet.ncard : ℝ) / (Nat.card V : ℝ)
    let s : ℝ := r - (⌊r⌋₊ : ℝ)
    2 * r - 11 + 24 / (Nat.card V : ℝ) +
      (1 - s) * ((⌊r⌋₊.choose 2 : ℕ) : ℝ) + s * ((⌈r⌉₊.choose 2 : ℕ) : ℝ) ≤
      (Nat.card V : ℝ) :=
  agostonPalvolgyi_convex_degree_bound_real G
    (hG.of_isometry (linearIsometryEquivPlane hdim).isometry) hn

/-- Ágoston–Pálvölgyi convex degree bound on `maxUnitDistances E n` (`n ≥ 3`) in any
two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`). -/
theorem agostonPalvolgyiConvexLHS_maxUnitDistances_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2) {n : ℕ} (hn : 3 ≤ n) :
    agostonPalvolgyiConvexLHS n (maxUnitDistances E n) ≤ n ^ 2 + 11 * n := by
  rw [maxUnitDistances_eq_planarMaxUnitDistances hdim]
  exact agostonPalvolgyiConvexLHS_planarMaxUnitDistances_le hn

-- Non-degenerate witness under standard Lean axioms (`wheelSixGraph`: `v = 7`, `e = 12`).
example :
    wheelSixGraph.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) ∧
      3 ≤ Nat.card (Fin 7) ∧
      wheelSixGraph.edgeSet.ncard = 12 ∧
      4 * wheelSixGraph.edgeSet.ncard ^ 3 ≤ 29 * Nat.card (Fin 7) ^ 4 := by
  refine ⟨isStrictUnitDistRealizable_wheelSixGraph_plane.isUnitDistRealizable, by simp, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq]
    exact natCard_edgeSet_wheelSixGraph
  · exact four_mul_ncard_edgeSet_pow_three_le_of_card_le_seven wheelSixGraph
      isStrictUnitDistRealizable_wheelSixGraph_plane.isUnitDistRealizable (by simp)

end AgostonPalvolgyiPillars

end PaperLib.SimpleGraph
