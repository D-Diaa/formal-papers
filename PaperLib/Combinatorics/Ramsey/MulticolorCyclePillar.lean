module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Combinatorics.Regularity.ConnectedMatchingCycle
import PaperLib.Combinatorics.Regularity.MulticolorReducedGraph
import PaperLib.Combinatorics.SimpleGraph.MatchingEdgeBound
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multicolor Cycle Ramsey Asymptotic Theorems (Łuczak–Simonovits–Skokan and Li–Lih)

This module proves the canonical multicolor cycle Ramsey asymptotic theorems unconditionally under
standard Lean axioms via multicolor Szemerédi regularity (`MulticolorReducedGraph`), connected
matchings with bounded parity-adjusting walks (`MatchingEdgeBound`), and blow-up cycle embedding
(`ConnectedMatchingCycle`), together with their parity-indexed and uniform asymptotic corollaries:

1. **Main asymptotic theorems**:
   - `SimpleGraph.luczak_simonovits_skokan_odd_cycleRamsey`: for every $c \ge 4$, there exists
     $g(n) = o(n)$ as $n \to \infty$ such that $R_c(C_n) \le c \cdot 2^c \cdot n + g(n)$ for all
     odd $n \ge 3$ (Łuczak–Simonovits–Skokan 2012).
   - `SimpleGraph.li_lih_even_cycleRamsey`: for every $c \ge 2$, there exists $g(n) = o(n)$ as
     $n \to \infty$ such that $R_c(C_n) \le c n + g(n)$ for all even $n \ge 4$ (Li–Lih 2009).
2. **Threshold-free parity corollaries and eventual linear bounds**:
   - `SimpleGraph.odd_cycleRamsey_le_add_isLittleO` and
     `SimpleGraph.even_cycleRamsey_le_add_isLittleO`: parity-indexed $o(n)$ error bounds extended
     across all odd $n \in \mathbb{N}$ ($c \ge 4$) and all even $n \in \mathbb{N}$ ($c \ge 2$).
   - `SimpleGraph.odd_cycleRamsey_eventually_le` and
     `SimpleGraph.even_cycleRamsey_eventually_le`: eventual $\varepsilon$-$N_0$ linear upper
     bounds along `Filter.atTop`.
   - `SimpleGraph.multicolor_cycleRamsey_le_add_isLittleO`,
     `SimpleGraph.multicolor_cycleRamsey_eventually_le`, and
     `SimpleGraph.isBigO_multicolor_cycleRamsey`: parity-combined uniform $c \cdot 2^c \cdot n +
     o(n)$ and $O(n)$ bounds for all $n \in \mathbb{N}$ when $c \ge 4$.

Unconditional small-cycle evaluations ($R_1(C_n) = n$, $R(C_3, C_3) = 6$, $R(C_4, C_4) = 6$), the
Bondy–Simonovits multicolor even-cycle bound $R_c(C_{2k}) \le 36 c k + o(k)$, and the recursive
bipartite-doubling lower bound $2^{c - 1}(n - 1) < R_c(C_n)$ (refuting $c n + o(n)$ for odd cycles
when $c \ge 4$) are proved under standard Lean axioms in
`PaperLib.Combinatorics.Ramsey.MulticolorCycle`.

## Main declarations

- `SimpleGraph.luczak_simonovits_skokan_odd_cycleRamsey`: odd-cycle multicolor Ramsey asymptotic
  theorem ($c \ge 4$).
- `SimpleGraph.li_lih_even_cycleRamsey`: even-cycle multicolor Ramsey asymptotic theorem
  ($c \ge 2$).
- `SimpleGraph.odd_cycleRamsey_le_add_isLittleO`,
  `SimpleGraph.even_cycleRamsey_le_add_isLittleO`: parity-indexed global `IsLittleO` corollaries.
- `SimpleGraph.odd_cycleRamsey_eventually_le`,
  `SimpleGraph.even_cycleRamsey_eventually_le`: eventual `(C + ε) * n` upper-bound corollaries.
- `SimpleGraph.multicolor_cycleRamsey_le_add_isLittleO`,
  `SimpleGraph.multicolor_cycleRamsey_eventually_le`,
  `SimpleGraph.isBigO_multicolor_cycleRamsey`: uniform all-$n$ multicolor cycle Ramsey corollaries
  for $c \ge 4$.
-/

public section

open Filter Asymptotics

namespace SimpleGraph

private lemma edgeFinset_card_add_compl {K : ℕ} (R : SimpleGraph (Fin K))
    [DecidableRel R.Adj] [DecidableRel Rᶜ.Adj] :
    2 * R.edgeFinset.card + 2 * Rᶜ.edgeFinset.card = K * (K - 1) := by
  have hsumR := SimpleGraph.sum_degrees_eq_twice_card_edges R
  have hsumRc := SimpleGraph.sum_degrees_eq_twice_card_edges Rᶜ
  have hdeg : ∀ u : Fin K, R.degree u + Rᶜ.degree u = K - 1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (R.neighborFinset u) (Rᶜ.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [SimpleGraph.mem_neighborFinset] at hv1 hv2
      exact hv2.2 hv1
    have hunion : R.neighborFinset u ∪ Rᶜ.neighborFinset u = Finset.univ.erase u := by
      ext v
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        Finset.mem_univ, and_true, SimpleGraph.compl_adj]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact (R.ne_of_adj h).symm
        · exact hne.symm
      · intro hv
        by_cases hadj : R.Adj u v
        · exact Or.inl hadj
        · exact Or.inr ⟨hv.symm, hadj⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  calc 2 * R.edgeFinset.card + 2 * Rᶜ.edgeFinset.card
      = ∑ u : Fin K, R.degree u + ∑ u : Fin K, Rᶜ.degree u := by rw [hsumR, hsumRc]
    _ = ∑ u : Fin K, (R.degree u + Rᶜ.degree u) := Finset.sum_add_distrib.symm
    _ = ∑ _u : Fin K, (K - 1) := Finset.sum_congr rfl fun u _ ↦ hdeg u
    _ = K * (K - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma mul_quarter_one_add_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x / 2 ≤ (1 - x / 4) * (1 + x) := by
  nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx1)]

private lemma one_sub_mul_one_sub_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - (a + b) ≤ (1 - a) * (1 - b) := by
  nlinarith [mul_nonneg ha hb]

private lemma floor_t_bounds {C δ : ℝ} {K : ℕ}
    (hC : 2 ≤ C) (hδ₀ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hK_lo : 200 * C ^ 2 / δ ≤ (K : ℝ)) :
    let t := Nat.floor ((1 - δ / (8 * C)) * (K : ℝ) / (2 * C))
    1 ≤ t ∧ t ≤ K ∧ (1 - δ / (7 * C)) * (K : ℝ) ≤ 2 * C * (t : ℝ) := by
  intro t
  have hC_pos : 0 < C := by linarith only [hC]
  have hδC_lt : δ / (8 * C) ≤ 1 / 32 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hC, hδ_half]
  have h1sub8_ge : 1 / 2 ≤ 1 - δ / (8 * C) := by linarith only [hδC_lt]
  have hδK : 200 * C ^ 2 ≤ δ * (K : ℝ) := by
    have h1 := (div_le_iff₀ hδ₀).1 hK_lo
    linarith only [h1]
  have hC2 : 2 * C ≤ C ^ 2 := by nlinarith only [hC]
  have hC2_nn : 0 ≤ C ^ 2 := by positivity
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have h1 : 4 * C ≤ (K : ℝ) := by
    have h2 : δ * (4 * C) ≤ δ * (K : ℝ) := by
      have hC0 : (0 : ℝ) ≤ 4 * C := by positivity
      have hmul : δ * (4 * C) ≤ (1 / 2) * (4 * C) := mul_le_mul_of_nonneg_right hδ_half hC0
      linarith only [hmul, hC2, hC2_nn, hδK]
    exact le_of_mul_le_mul_left h2 hδ₀
  have h2C_le : 2 * C ≤ (1 - δ / (8 * C)) * (K : ℝ) := by
    have hmul : (1 / 2 : ℝ) * (K : ℝ) ≤ (1 - δ / (8 * C)) * (K : ℝ) :=
      mul_le_mul_of_nonneg_right h1sub8_ge hK_nn
    linarith only [h1, hmul]
  have ht_ge1 : 1 ≤ t := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div (by positivity)]
    exact h2C_le
  have ht_leK : t ≤ K := by
    have hfloor_le : (t : ℝ) ≤ (1 - δ / (8 * C)) * (K : ℝ) / (2 * C) :=
      Nat.floor_le (by positivity)
    have hle1 : 1 - δ / (8 * C) ≤ 1 := by
      have h0 : 0 ≤ δ / (8 * C) := by positivity
      linarith only [h0]
    have hnum_le : (1 - δ / (8 * C)) * (K : ℝ) ≤ (K : ℝ) := mul_le_of_le_one_left hK_nn hle1
    have hdiv_le : (1 - δ / (8 * C)) * (K : ℝ) / (2 * C) ≤ (K : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hC1 : 1 ≤ 2 * C := by linarith only [hC]
      exact hnum_le.trans (le_mul_of_one_le_right hK_nn hC1)
    exact_mod_cast hfloor_le.trans hdiv_le
  have ht_prod : (1 - δ / (7 * C)) * (K : ℝ) ≤ 2 * C * (t : ℝ) := by
    have hlt : (1 - δ / (8 * C)) * (K : ℝ) / (2 * C) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : (1 - δ / (8 * C)) * (K : ℝ) < 2 * C * (t : ℝ) + 2 * C := by
      have h1' := (div_lt_iff₀ (by positivity)).1 hlt
      linarith only [h1']
    have hdiff : 56 * C * (δ / (7 * C) - δ / (8 * C)) = δ := by
      field_simp [hC_pos.ne']
      ring
    have hgap : 2 * C ≤ (δ / (7 * C) - δ / (8 * C)) * (K : ℝ) := by
      have h1' : 56 * C * (2 * C) ≤ 56 * C * ((δ / (7 * C) - δ / (8 * C)) * (K : ℝ)) := by
        calc 56 * C * (2 * C) = 112 * C ^ 2 := by ring
          _ ≤ 200 * C ^ 2 := by nlinarith
          _ ≤ δ * (K : ℝ) := hδK
          _ = 56 * C * (δ / (7 * C) - δ / (8 * C)) * (K : ℝ) := by rw [hdiff]
          _ = 56 * C * ((δ / (7 * C) - δ / (8 * C)) * (K : ℝ)) := by ring
      exact le_of_mul_le_mul_left h1' (by positivity)
    have hid : (1 - δ / (7 * C)) * (K : ℝ) =
        (1 - δ / (8 * C)) * (K : ℝ) - (δ / (7 * C) - δ / (8 * C)) * (K : ℝ) := by ring
    linarith only [hmul, hgap, hid]
  exact ⟨ht_ge1, ht_leK, ht_prod⟩

private lemma floor_M_bound {C δ ε' : ℝ} {c K s Kmax : ℕ}
    (hC : 2 ≤ C) (hδ₀ : 0 < δ)
    (hε'_bound : 15 * (c : ℝ) * ε' ≤ δ / (13 * C)) (hKKmax : K ≤ Kmax)
    (hs_lo : (100 * C / δ) * (6 * (Kmax : ℝ) ^ 2 + 2) ≤ (s : ℝ))
    (hs6K : 6 * K ^ 2 ≤ s) :
    let M := Nat.floor ((1 - 15 * (c : ℝ) * ε') * ((s - 6 * K ^ 2 : ℕ) : ℝ))
    (1 - δ / (10 * C)) * ((s : ℝ) + 1) ≤ (M : ℝ) := by
  intro M
  have hC_pos : 0 < C := by linarith only [hC]
  let β₁₀ : ℝ := δ / (10 * C)
  let β₁₃ : ℝ := δ / (13 * C)
  have hβ10_nn : 0 ≤ β₁₀ := by positivity
  have hβ13_nn : 0 ≤ β₁₃ := by positivity
  have hm_cast : ((s - 6 * K ^ 2 : ℕ) : ℝ) = (s : ℝ) - 6 * (K : ℝ) ^ 2 := by
    rw [Nat.cast_sub hs6K]; push_cast; ring
  have hm_nn : 0 ≤ ((s - 6 * K ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hltM : (1 - 15 * (c : ℝ) * ε') * ((s - 6 * K ^ 2 : ℕ) : ℝ) < (M : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h1_le : (1 - β₁₃) * ((s : ℝ) - 6 * (K : ℝ) ^ 2) ≤
      (1 - 15 * (c : ℝ) * ε') * ((s - 6 * K ^ 2 : ℕ) : ℝ) := by
    rw [hm_cast]
    have h1 : 1 - β₁₃ ≤ 1 - 15 * (c : ℝ) * ε' := by linarith only [hε'_bound]
    have h2 : 0 ≤ (s : ℝ) - 6 * (K : ℝ) ^ 2 := by linarith only [hm_nn, hm_cast]
    exact mul_le_mul_of_nonneg_right h1 h2
  have hdiff : 130 * C * (β₁₀ - β₁₃) = 3 * δ := by
    dsimp [β₁₀, β₁₃]
    field_simp [hC_pos.ne']
    ring
  have hKKmax_r : (K : ℝ) ^ 2 ≤ (Kmax : ℝ) ^ 2 := by
    have h1 : (K : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hKKmax
    exact pow_le_pow_left₀ (Nat.cast_nonneg K) h1 2
  have hs_mul : 100 * C * (6 * (Kmax : ℝ) ^ 2 + 2) ≤ δ * (s : ℝ) := by
    rw [← div_le_iff₀' hδ₀]
    have heq : 100 * C * (6 * (Kmax : ℝ) ^ 2 + 2) / δ =
        (100 * C / δ) * (6 * (Kmax : ℝ) ^ 2 + 2) := by ring
    linarith only [hs_lo, heq]
  have hgapM : 6 * (K : ℝ) ^ 2 + 2 ≤ (β₁₀ - β₁₃) * (s : ℝ) := by
    have h1 : 130 * C * (6 * (K : ℝ) ^ 2 + 2) ≤ 130 * C * ((β₁₀ - β₁₃) * (s : ℝ)) := by
      have h0 : 0 ≤ 6 * (Kmax : ℝ) ^ 2 + 2 := by positivity
      calc 130 * C * (6 * (K : ℝ) ^ 2 + 2)
          ≤ 130 * C * (6 * (Kmax : ℝ) ^ 2 + 2) := by gcongr
        _ ≤ 300 * C * (6 * (Kmax : ℝ) ^ 2 + 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC_pos]) h0
        _ = 3 * (100 * C * (6 * (Kmax : ℝ) ^ 2 + 2)) := by ring
        _ ≤ 3 * (δ * (s : ℝ)) := by gcongr
        _ = 130 * C * (β₁₀ - β₁₃) * (s : ℝ) := by rw [hdiff]; ring
        _ = 130 * C * ((β₁₀ - β₁₃) * (s : ℝ)) := by ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hK6_le : (1 - β₁₃) * (6 * (K : ℝ) ^ 2) ≤ 6 * (K : ℝ) ^ 2 := by
    have h0 : 0 ≤ 6 * (K : ℝ) ^ 2 := by positivity
    exact mul_le_of_le_one_left h0 (by linarith only [hβ13_nn])
  have hstep1 : (1 - β₁₀) * ((s : ℝ) + 1) ≤ (1 - β₁₃) * ((s : ℝ) - 6 * (K : ℝ) ^ 2) - 1 := by
    have hid1 : (1 - β₁₃) * ((s : ℝ) - 6 * (K : ℝ) ^ 2) - 1 - (1 - β₁₀) * ((s : ℝ) + 1) =
        ((β₁₀ - β₁₃) * (s : ℝ) - (6 * (K : ℝ) ^ 2 + 2)) +
          (6 * (K : ℝ) ^ 2 - (1 - β₁₃) * (6 * (K : ℝ) ^ 2)) + β₁₀ := by ring
    linarith only [hid1, hgapM, hK6_le, hβ10_nn]
  have hstep2 : (1 - β₁₃) * ((s : ℝ) - 6 * (K : ℝ) ^ 2) - 1 < (M : ℝ) := by
    linarith only [h1_le, hltM]
  exact (hstep1.trans_lt hstep2).le

private lemma combine_t_M_bound {C δ : ℝ} {K s n N t M : ℕ}
    (hC : 2 ≤ C) (hδ₀ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (ht_prod : (1 - δ / (7 * C)) * (K : ℝ) ≤ 2 * C * (t : ℝ))
    (hM_prod : (1 - δ / (10 * C)) * ((s : ℝ) + 1) ≤ (M : ℝ))
    (hNKs : N ≤ K * (s + 1)) (hN_lo : (C + δ) * (n : ℝ) - 1 ≤ (N : ℝ))
    (hn_lo : 2 / δ ≤ (n : ℝ)) :
    n ≤ 2 * t * M := by
  have hC_pos : 0 < C := by linarith only [hC]
  have h1sub7_nn : 0 ≤ 1 - δ / (7 * C) := by
    have h1 : δ / (7 * C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hC, hδ_half]
    linarith only [h1]
  have h1sub10_nn : 0 ≤ 1 - δ / (10 * C) := by
    have h1 : δ / (10 * C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hC, hδ_half]
    linarith only [h1]
  have hprod_ge : ((1 - δ / (7 * C)) * (1 - δ / (10 * C))) * ((K : ℝ) * ((s : ℝ) + 1)) ≤
      C * (2 * (t : ℝ) * (M : ℝ)) := by
    have hmul := mul_le_mul ht_prod hM_prod (by positivity) (by positivity)
    have hassoc : ((1 - δ / (7 * C)) * (1 - δ / (10 * C))) * ((K : ℝ) * ((s : ℝ) + 1)) =
        ((1 - δ / (7 * C)) * (K : ℝ)) * ((1 - δ / (10 * C)) * ((s : ℝ) + 1)) := by ring
    have hassoc2 : (2 * C * (t : ℝ)) * (M : ℝ) = C * (2 * (t : ℝ) * (M : ℝ)) := by ring
    linarith only [hmul, hassoc, hassoc2]
  have hcomb : 1 - δ / (4 * C) ≤ (1 - δ / (7 * C)) * (1 - δ / (10 * C)) := by
    have hsub := one_sub_mul_one_sub_ge (show 0 ≤ δ / (7 * C) by positivity)
      (show 0 ≤ δ / (10 * C) by positivity)
    have hsum : δ / (7 * C) + δ / (10 * C) ≤ δ / (4 * C) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hid : (δ * (10 * C) + 7 * C * δ) * (4 * C) + 2 * (δ * C ^ 2) =
          δ * (7 * C * (10 * C)) := by ring
      have hnn : 0 ≤ 2 * (δ * C ^ 2) := by positivity
      linarith only [hid, hnn]
    linarith only [hsub, hsum]
  have h1sub4_nn : 0 ≤ 1 - δ / (4 * C) := by
    have h1 : δ / (4 * C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hC, hδ_half]
    linarith only [h1]
  have hNKs_r : (N : ℝ) ≤ (K : ℝ) * ((s : ℝ) + 1) := by exact_mod_cast hNKs
  have hKS_ge : (C + δ) * (n : ℝ) - 1 ≤ (K : ℝ) * ((s : ℝ) + 1) := hN_lo.trans hNKs_r
  have hKS_nn : 0 ≤ (K : ℝ) * ((s : ℝ) + 1) := by positivity
  have hquad_ge : (1 - δ / (4 * C)) * ((C + δ) * (n : ℝ) - 1) ≤
      C * (2 * (t : ℝ) * (M : ℝ)) := by
    calc (1 - δ / (4 * C)) * ((C + δ) * (n : ℝ) - 1)
        ≤ (1 - δ / (4 * C)) * ((K : ℝ) * ((s : ℝ) + 1)) := by gcongr
      _ ≤ ((1 - δ / (7 * C)) * (1 - δ / (10 * C))) * ((K : ℝ) * ((s : ℝ) + 1)) := by gcongr
      _ ≤ C * (2 * (t : ℝ) * (M : ℝ)) := hprod_ge
  let x : ℝ := δ / C
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by dsimp [x]; rw [div_le_one hC_pos]; linarith only [hC, hδ_half]
  have hmulq := mul_quarter_one_add_ge hx0 hx1
  have hCn_nn : 0 ≤ C * (n : ℝ) := by positivity
  have hx_eq1 : 1 - x / 4 = 1 - δ / (4 * C) := by dsimp [x]; ring
  have hx_eq2 : C * (n : ℝ) * (1 + x) = (C + δ) * (n : ℝ) := by
    dsimp [x]; field_simp [hC_pos.ne']
  have hx_eq3 : C * (n : ℝ) * (1 + x / 2) = C * (n : ℝ) + δ * (n : ℝ) / 2 := by
    dsimp [x]; field_simp [hC_pos.ne']
  have hδn : 2 ≤ δ * (n : ℝ) := (div_le_iff₀' hδ₀).1 hn_lo
  have hfin : C * (n : ℝ) ≤ C * (2 * (t : ℝ) * (M : ℝ)) := by
    calc C * (n : ℝ)
        ≤ C * (n : ℝ) + δ * (n : ℝ) / 2 - 1 := by linarith only [hδn]
      _ = C * (n : ℝ) * (1 + x / 2) - 1 := by rw [hx_eq3]
      _ ≤ C * (n : ℝ) * ((1 - x / 4) * (1 + x)) - (1 - x / 4) := by
          have h1 := mul_le_mul_of_nonneg_left hmulq hCn_nn
          have h2 : 1 - x / 4 ≤ 1 := by linarith only [hx0]
          linarith only [h1, h2]
      _ = (1 - x / 4) * (C * (n : ℝ) * (1 + x) - 1) := by ring
      _ = (1 - δ / (4 * C)) * ((C + δ) * (n : ℝ) - 1) := by rw [hx_eq1, hx_eq2]
      _ ≤ C * (2 * (t : ℝ) * (M : ℝ)) := hquad_ge
  have hn_real : (n : ℝ) ≤ 2 * (t : ℝ) * (M : ℝ) := le_of_mul_le_mul_left hfin hC_pos
  exact_mod_cast hn_real

private lemma two_mul_t_mul_floor_ge {C δ ε' : ℝ} {c K s Kmax n N : ℕ}
    (hC : 2 ≤ C) (hδ₀ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hε'_bound : 15 * (c : ℝ) * ε' ≤ δ / (13 * C))
    (hK_lo : 200 * C ^ 2 / δ ≤ (K : ℝ)) (hKKmax : K ≤ Kmax)
    (hs_lo : (100 * C / δ) * (6 * (Kmax : ℝ) ^ 2 + 2) ≤ (s : ℝ))
    (hs6K : 6 * K ^ 2 ≤ s) (hNKs : N ≤ K * (s + 1))
    (hN_lo : (C + δ) * (n : ℝ) - 1 ≤ (N : ℝ)) (hn_lo : 2 / δ ≤ (n : ℝ)) :
    let t := Nat.floor ((1 - δ / (8 * C)) * (K : ℝ) / (2 * C))
    let M := Nat.floor ((1 - 15 * (c : ℝ) * ε') * ((s - 6 * K ^ 2 : ℕ) : ℝ))
    1 ≤ t ∧ t ≤ K ∧ n ≤ 2 * t * M := by
  obtain ⟨ht_ge1, ht_leK, ht_prod⟩ := floor_t_bounds hC hδ₀ hδ_half hK_lo
  have hM_prod := floor_M_bound hC hδ₀ hε'_bound hKKmax hs_lo hs6K
  exact ⟨ht_ge1, ht_leK, combine_t_M_bound hC hδ₀ hδ_half ht_prod hM_prod hNKs hN_lo hn_lo⟩

private lemma even_cycleRamsey_edge_bound {c K : ℕ} {δ ε' : ℝ}
    (hc : 2 ≤ c) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hε'_def : ε' = δ / (200 * (c : ℝ) ^ 2)) (hK_gt : 200 * (c : ℝ) ^ 2 / δ < (K : ℝ))
    (R : SimpleGraph (Fin K)) [DecidableRel R.Adj] [DecidableRel Rᶜ.Adj]
    (hRc_card : (Rᶜ.edgeFinset.card : ℝ) ≤ ε' * (K : ℝ) ^ 2) :
    let t := Nat.floor ((1 - δ / (8 * (c : ℝ))) * (K : ℝ) / (2 * (c : ℝ)))
    1 ≤ t → t ≤ K → c * (t - 1) * K < R.edgeFinset.card := by
  intro t ht htK
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc_r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hK_pos : 0 < K := ht.trans htK
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have h1sub8_nn : 0 ≤ 1 - δ / (8 * (c : ℝ)) := by
    have h1 : δ / (8 * (c : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hc_r, hδ_half]
    linarith only [h1]
  have ht_le_r : (t : ℝ) ≤ (1 - δ / (8 * (c : ℝ))) * (K : ℝ) / (2 * (c : ℝ)) :=
    Nat.floor_le (div_nonneg (mul_nonneg h1sub8_nn hK_nn) (by positivity))
  have h2ctK : 2 * (c : ℝ) * (t : ℝ) * (K : ℝ) ≤ (1 - δ / (8 * (c : ℝ))) * (K : ℝ) ^ 2 := by
    have h1 : 2 * (c : ℝ) * (t : ℝ) ≤ (1 - δ / (8 * (c : ℝ))) * (K : ℝ) := by
      have h2 := (le_div_iff₀ (by positivity)).1 ht_le_r
      linarith only [h2]
    calc 2 * (c : ℝ) * (t : ℝ) * (K : ℝ)
        ≤ (1 - δ / (8 * (c : ℝ))) * (K : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right h1 hK_nn
      _ = (1 - δ / (8 * (c : ℝ))) * (K : ℝ) ^ 2 := by ring
  have hK_gt_lt : 200 * (c : ℝ) ^ 2 < δ * (K : ℝ) := by
    have hmul := (div_lt_iff₀ hδ_pos).1 hK_gt
    linarith only [hmul]
  have hK_lt_term : (K : ℝ) < (δ / (16 * (c : ℝ))) * (K : ℝ) ^ 2 := by
    have hc2 : 16 * (c : ℝ) ≤ 200 * (c : ℝ) ^ 2 := by nlinarith only [hc_r]
    have h1 : 16 * (c : ℝ) < δ * (K : ℝ) := lt_of_le_of_lt hc2 hK_gt_lt
    have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK_pos
    have h2 : 16 * (c : ℝ) * (K : ℝ) < δ * (K : ℝ) * (K : ℝ) := mul_lt_mul_of_pos_right h1 hKp
    have h3 : (16 * (c : ℝ)) * (K : ℝ) <
        (16 * (c : ℝ)) * ((δ / (16 * (c : ℝ))) * (K : ℝ) ^ 2) := by
      calc (16 * (c : ℝ)) * (K : ℝ) = 16 * (c : ℝ) * (K : ℝ) := by ring
        _ < δ * (K : ℝ) * (K : ℝ) := h2
        _ = (16 * (c : ℝ)) * ((δ / (16 * (c : ℝ))) * (K : ℝ) ^ 2) := by
            field_simp [hc_pos.ne']
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  have heps_term : 2 * (Rᶜ.edgeFinset.card : ℝ) ≤ (δ / (16 * (c : ℝ))) * (K : ℝ) ^ 2 := by
    have h1 : 2 * ε' ≤ δ / (16 * (c : ℝ)) := by
      rw [hε'_def, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have hle : (32 : ℝ) ≤ 200 * (c : ℝ) := by linarith only [hc_r]
      have h0 : 0 ≤ δ * (c : ℝ) := by positivity
      calc 2 * δ * (16 * (c : ℝ)) = 32 * (δ * (c : ℝ)) := by ring
        _ ≤ 200 * (c : ℝ) * (δ * (c : ℝ)) := mul_le_mul_of_nonneg_right hle h0
        _ = δ * (200 * (c : ℝ) ^ 2) := by ring
    have hK2_nn : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
    calc 2 * (Rᶜ.edgeFinset.card : ℝ) ≤ 2 * (ε' * (K : ℝ) ^ 2) := by linarith only [hRc_card]
      _ = (2 * ε') * (K : ℝ) ^ 2 := by ring
      _ ≤ (δ / (16 * (c : ℝ))) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 hK2_nn
  have hsum_edges := edgeFinset_card_add_compl R
  have hsum_r : 2 * (R.edgeFinset.card : ℝ) + 2 * (Rᶜ.edgeFinset.card : ℝ) =
      (K : ℝ) * ((K : ℝ) - 1) := by
    have hnat : ((2 * R.edgeFinset.card + 2 * Rᶜ.edgeFinset.card : ℕ) : ℝ) =
        ((K * (K - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_edges
    push_cast [Nat.cast_sub hK_pos] at hnat
    exact hnat
  have h2c_lt : 2 * (c : ℝ) * ((t - 1 : ℕ) : ℝ) * (K : ℝ) < 2 * (R.edgeFinset.card : ℝ) := by
    have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
    have h2ct1 : 2 * (c : ℝ) * ((t - 1 : ℕ) : ℝ) * (K : ℝ) ≤
        2 * (c : ℝ) * (t : ℝ) * (K : ℝ) := by gcongr
    have hK2_eq : (1 - δ / (8 * (c : ℝ))) * (K : ℝ) ^ 2 + (δ / (16 * (c : ℝ))) * (K : ℝ) ^ 2 +
        (δ / (16 * (c : ℝ))) * (K : ℝ) ^ 2 = (K : ℝ) ^ 2 := by ring
    have hid : (K : ℝ) * ((K : ℝ) - 1) = (K : ℝ) ^ 2 - (K : ℝ) := by ring
    linarith only [h2ct1, h2ctK, hK_lt_term, heps_term, hsum_r, hK2_eq, hid]
  have hnat_lt : 2 * (c * (t - 1) * K) < 2 * R.edgeFinset.card := by
    exact_mod_cast (by
      push_cast; linarith only [h2c_lt] :
      ((2 * (c * (t - 1) * K) : ℕ) : ℝ) < ((2 * R.edgeFinset.card : ℕ) : ℝ))
  omega

private lemma odd_cycleRamsey_sparse_bound {c K : ℕ} {δ ε' : ℝ}
    (hc : 4 ≤ c) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hε'_def : ε' = δ / (200 * (c : ℝ) ^ 2 * (8 : ℝ) ^ c))
    (hK_gt : 200 * ((c : ℝ) * (2 : ℝ) ^ c) ^ 2 / δ < (K : ℝ))
    (R : SimpleGraph (Fin K)) [DecidableRel Rᶜ.Adj]
    (hRc_card : (Rᶜ.edgeFinset.card : ℝ) ≤ ε' * (K : ℝ) ^ 2) :
    let C : ℝ := (c : ℝ) * (2 : ℝ) ^ c
    let t : ℕ := Nat.floor ((1 - δ / (8 * C)) * (K : ℝ) / (2 * C))
    1 ≤ t → t ≤ K → ∀ w : ℕ, K ≤ 2 ^ c * w →
      2 * c * (t - 1) * w + 2 * Rᶜ.edgeFinset.card < w * (w - 1) := by
  intro C t ht htK w hKw
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc_r : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num)
  have hC_ge : 2 ≤ C := by dsimp [C]; nlinarith only [hc_r, h2pow_ge1]
  have hC_pos : 0 < C := by linarith only [hC_ge]
  have hK_pos : 0 < K := ht.trans htK
  have hw_pos : 0 < w := by
    by_contra! hw0
    have hwz : w = 0 := by omega
    rw [hwz, mul_zero] at hKw
    omega
  have hw_r : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.2 hw_pos
  have hKw_r : (K : ℝ) ≤ (2 : ℝ) ^ c * (w : ℝ) := by exact_mod_cast hKw
  have h1sub8_nn : 0 ≤ 1 - δ / (8 * C) := by
    have h1 : δ / (8 * C) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hC_ge, hδ_half]
    linarith only [h1]
  have ht_le_r : (t : ℝ) ≤ (1 - δ / (8 * C)) * (K : ℝ) / (2 * C) :=
    Nat.floor_le (div_nonneg (mul_nonneg h1sub8_nn (Nat.cast_nonneg K)) (by positivity))
  have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
  have hterm1 : 2 * (c : ℝ) * ((t - 1 : ℕ) : ℝ) * (w : ℝ) ≤
      (1 - δ / (8 * C)) * (w : ℝ) ^ 2 := by
    have h1 : 2 * (c : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ 2 * (c : ℝ) * (t : ℝ) := by gcongr
    have h2 : 2 * (c : ℝ) * (t : ℝ) ≤
        2 * (c : ℝ) * ((1 - δ / (8 * C)) * (K : ℝ) / (2 * C)) := by gcongr
    have h3 : 2 * (c : ℝ) * ((1 - δ / (8 * C)) * (K : ℝ) / (2 * C)) =
        (1 - δ / (8 * C)) * ((K : ℝ) / (2 : ℝ) ^ c) := by
      dsimp [C]; field_simp [hc_pos.ne', h2pow_pos.ne']
    have h4 : (K : ℝ) / (2 : ℝ) ^ c ≤ (w : ℝ) :=
      (div_le_iff₀ h2pow_pos).2 (by linarith only [hKw_r])
    have h4' : (1 - δ / (8 * C)) * ((K : ℝ) / (2 : ℝ) ^ c) ≤
        (1 - δ / (8 * C)) * (w : ℝ) := mul_le_mul_of_nonneg_left h4 h1sub8_nn
    have h5 : 2 * (c : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ (1 - δ / (8 * C)) * (w : ℝ) := by
      linarith only [h1, h2, h3, h4']
    calc 2 * (c : ℝ) * ((t - 1 : ℕ) : ℝ) * (w : ℝ)
        ≤ (1 - δ / (8 * C)) * (w : ℝ) * (w : ℝ) := mul_le_mul_of_nonneg_right h5 hw_r.le
      _ = (1 - δ / (8 * C)) * (w : ℝ) ^ 2 := by ring
  have h4pow : (4 : ℝ) ^ c = (2 : ℝ) ^ c * (2 : ℝ) ^ c := by rw [← mul_pow]; norm_num
  have hC2_eq : C ^ 2 = (c : ℝ) ^ 2 * (4 : ℝ) ^ c := by
    dsimp [C]
    calc ((c : ℝ) * (2 : ℝ) ^ c) ^ 2 = (c : ℝ) ^ 2 * ((2 : ℝ) ^ c * (2 : ℝ) ^ c) := by ring
      _ = (c : ℝ) ^ 2 * (4 : ℝ) ^ c := by rw [h4pow]
  have hterm2 : 2 * (Rᶜ.edgeFinset.card : ℝ) ≤ (δ / (400 * C)) * (w : ℝ) ^ 2 := by
    have hK2 : (K : ℝ) ^ 2 ≤ (4 : ℝ) ^ c * (w : ℝ) ^ 2 := by
      have hsq : (K : ℝ) ^ 2 ≤ ((2 : ℝ) ^ c * (w : ℝ)) ^ 2 := by gcongr
      have h24 : ((2 : ℝ) ^ c * (w : ℝ)) ^ 2 = (4 : ℝ) ^ c * (w : ℝ) ^ 2 := by
        rw [mul_pow, h4pow]; ring
      linarith only [hsq, h24]
    have h8 : (2 : ℝ) ^ c * (4 : ℝ) ^ c = (8 : ℝ) ^ c := by rw [← mul_pow]; norm_num
    have heps_mul : 2 * ε' * (4 : ℝ) ^ c ≤ δ / (400 * C) := by
      rw [hε'_def]
      dsimp [C]
      rw [show 2 * (δ / (200 * (c : ℝ) ^ 2 * (8 : ℝ) ^ c)) * (4 : ℝ) ^ c =
          δ * (2 * (4 : ℝ) ^ c) / (200 * (c : ℝ) ^ 2 * (8 : ℝ) ^ c) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hLHS_eq : δ * (2 * (4 : ℝ) ^ c) * (400 * ((c : ℝ) * (2 : ℝ) ^ c)) =
          δ * (800 * (c : ℝ)) * (8 : ℝ) ^ c := by
        calc δ * (2 * (4 : ℝ) ^ c) * (400 * ((c : ℝ) * (2 : ℝ) ^ c))
            = δ * (800 * (c : ℝ)) * ((2 : ℝ) ^ c * (4 : ℝ) ^ c) := by ring
          _ = δ * (800 * (c : ℝ)) * (8 : ℝ) ^ c := by rw [h8]
      have hle_num : 800 * (c : ℝ) ≤ 200 * (c : ℝ) ^ 2 := by nlinarith only [hc_r]
      have h0 : 0 ≤ δ * (8 : ℝ) ^ c := by positivity
      have hmul := mul_le_mul_of_nonneg_right hle_num h0
      linarith only [hLHS_eq, hmul]
    have hw2_nn : 0 ≤ (w : ℝ) ^ 2 := by positivity
    calc 2 * (Rᶜ.edgeFinset.card : ℝ)
        ≤ 2 * (ε' * (K : ℝ) ^ 2) := by linarith only [hRc_card]
      _ ≤ 2 * (ε' * ((4 : ℝ) ^ c * (w : ℝ) ^ 2)) := by
          have h2eps : 0 ≤ 2 * ε' := by rw [hε'_def]; positivity
          calc 2 * (ε' * (K : ℝ) ^ 2) = (2 * ε') * (K : ℝ) ^ 2 := by ring
            _ ≤ (2 * ε') * ((4 : ℝ) ^ c * (w : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hK2 h2eps
            _ = 2 * (ε' * ((4 : ℝ) ^ c * (w : ℝ) ^ 2)) := by ring
      _ = (2 * ε' * (4 : ℝ) ^ c) * (w : ℝ) ^ 2 := by ring
      _ ≤ (δ / (400 * C)) * (w : ℝ) ^ 2 := mul_le_mul_of_nonneg_right heps_mul hw2_nn
  have hterm3 : (w : ℝ) < (δ / (800 * C)) * (w : ℝ) ^ 2 := by
    have hk0_lt : 200 * C ^ 2 < δ * (K : ℝ) := by
      have h1 := (div_lt_iff₀ hδ_pos).1 hK_gt
      change 200 * C ^ 2 < (K : ℝ) * δ at h1
      linarith only [h1]
    have hkC : 800 * C * (2 : ℝ) ^ c < δ * (K : ℝ) := by
      have h800 : 800 * C * (2 : ℝ) ^ c ≤ 200 * C ^ 2 := by
        dsimp [C]
        have h0 : 0 ≤ (4 : ℝ) ^ c := by positivity
        have hle_c : 800 * (c : ℝ) ≤ 200 * (c : ℝ) ^ 2 := by nlinarith only [hc_r]
        calc 800 * ((c : ℝ) * (2 : ℝ) ^ c) * (2 : ℝ) ^ c
            = 800 * (c : ℝ) * ((2 : ℝ) ^ c * (2 : ℝ) ^ c) := by ring
          _ = 800 * (c : ℝ) * (4 : ℝ) ^ c := by rw [h4pow]
          _ ≤ 200 * (c : ℝ) ^ 2 * (4 : ℝ) ^ c := mul_le_mul_of_nonneg_right hle_c h0
          _ = 200 * ((c : ℝ) ^ 2 * (4 : ℝ) ^ c) := by ring
          _ = 200 * C ^ 2 := by rw [← hC2_eq]
      linarith only [h800, hk0_lt]
    have hw_gt : 800 * C < δ * (w : ℝ) := by
      have h1 : δ * (K : ℝ) ≤ δ * ((2 : ℝ) ^ c * (w : ℝ)) :=
        mul_le_mul_of_nonneg_left hKw_r hδ_pos.le
      have h2 : 800 * C * (2 : ℝ) ^ c < (δ * (w : ℝ)) * (2 : ℝ) ^ c := by linarith only [hkC, h1]
      exact lt_of_mul_lt_mul_right h2 h2pow_pos.le
    have hw1 : (1 : ℝ) < (δ / (800 * C)) * (w : ℝ) := by
      rw [mul_comm, ← mul_div_assoc, one_lt_div (by positivity)]
      linarith only [hw_gt]
    calc (w : ℝ) = 1 * (w : ℝ) := (one_mul _).symm
      _ < ((δ / (800 * C)) * (w : ℝ)) * (w : ℝ) := mul_lt_mul_of_pos_right hw1 hw_r
      _ = (δ / (800 * C)) * (w : ℝ) ^ 2 := by ring
  have hsum_lt : 2 * (c : ℝ) * ((t - 1 : ℕ) : ℝ) * (w : ℝ) +
      2 * (Rᶜ.edgeFinset.card : ℝ) + (w : ℝ) < (w : ℝ) ^ 2 := by
    have hcoeff : 1 - δ / (8 * C) + δ / (400 * C) + δ / (800 * C) ≤ 1 := by
      have hadd : δ / (400 * C) + δ / (800 * C) ≤ δ / (8 * C) := by
        rw [div_add_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h0 : 0 ≤ δ * C ^ 2 := by positivity
        linarith only [h0]
      linarith only [hadd]
    have hw2_nn : 0 ≤ (w : ℝ) ^ 2 := by positivity
    have hid : (1 - δ / (8 * C)) * (w : ℝ) ^ 2 + (δ / (400 * C)) * (w : ℝ) ^ 2 +
        (δ / (800 * C)) * (w : ℝ) ^ 2 =
        (1 - δ / (8 * C) + δ / (400 * C) + δ / (800 * C)) * (w : ℝ) ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right hcoeff hw2_nn
    linarith only [hterm1, hterm2, hterm3, hid, hmul]
  have hnat : ((2 * c * (t - 1) * w + 2 * Rᶜ.edgeFinset.card + w : ℕ) : ℝ) <
      ((w * w : ℕ) : ℝ) := by
    push_cast
    have hsq : (w : ℝ) * (w : ℝ) = (w : ℝ) ^ 2 := (sq _).symm
    linarith only [hsum_lt, hsq]
  have hnat' : 2 * c * (t - 1) * w + 2 * Rᶜ.edgeFinset.card + w < w * w := by
    exact_mod_cast hnat
  have hw_mul : w * (w - 1) + w = w * w := by
    cases w with
    | zero => simp at hw_pos
    | succ w' => simp [Nat.mul_succ]
  omega

private lemma even_cycleRamsey_eventually_le_aux {c : ℕ} (hc : 2 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → Even n →
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
          ((c : ℝ) + ε) * (n : ℝ) := by
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc_r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  let ε' : ℝ := δ / (200 * (c : ℝ) ^ 2)
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le : ε' ≤ 1 / (100 * (c : ℝ) ^ 2) := by
    dsimp [ε']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hc2_nn : 0 ≤ (c : ℝ) ^ 2 := by positivity
    have h1 : δ * 100 ≤ 200 := by linarith only [hδ_half]
    calc δ * (100 * (c : ℝ) ^ 2) = (δ * 100) * (c : ℝ) ^ 2 := by ring
      _ ≤ 200 * (c : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 hc2_nn
      _ = 1 * (200 * (c : ℝ) ^ 2) := by ring
  have hε'_15 : 15 * (c : ℝ) * ε' ≤ δ / (13 * (c : ℝ)) := by
    dsimp [ε']
    rw [show 15 * (c : ℝ) * (δ / (200 * (c : ℝ) ^ 2)) =
        (15 * δ * (c : ℝ)) / (200 * (c : ℝ) ^ 2) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ δ * (c : ℝ) ^ 2 := by positivity
    linarith only [h0]
  let k₀ : ℕ := Nat.ceil (200 * (c : ℝ) ^ 2 / δ) + 10
  have hk₀_pos : 0 < k₀ := by omega
  obtain ⟨m₀, hm₀⟩ := exists_cycleGraph_of_connectedMatching_regularPair hc
  let Kmax : ℕ := TauCeti.equitablePairColorRegularityBound ε' k₀
  let mReq : ℕ := max (m₀ + 6 * Kmax ^ 2 + 1)
    (max (24 * c * Kmax ^ 2) (Nat.ceil (100 * (c : ℝ) / δ) * (6 * Kmax ^ 2 + 2)))
  let N₀ : ℕ := max 4 (max (Kmax * max 3 mReq) (max (6 * Kmax ^ 2) (Nat.ceil (2 / δ))))
  refine ⟨N₀, le_max_left _ _, ?_⟩
  intro n hn hn_even
  have hn_ge_4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_ge_Kmax : Kmax * max 3 mReq ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_ge_6K : 6 * Kmax ^ 2 ≤ n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn_ge_ceil : Nat.ceil (2 / δ) ≤ n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn_lo : 2 / δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn_ge_ceil)
  let N : ℕ := Nat.floor (((c : ℝ) + δ) * (n : ℝ))
  have hN_le_real : (N : ℝ) ≤ ((c : ℝ) + δ) * (n : ℝ) := Nat.floor_le (by positivity)
  have hN_eps : (N : ℝ) ≤ ((c : ℝ) + ε) * (n : ℝ) := by
    calc (N : ℝ) ≤ ((c : ℝ) + δ) * (n : ℝ) := hN_le_real
      _ ≤ ((c : ℝ) + ε) * (n : ℝ) := by gcongr
  suffices hram : edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) ≤ N by
    exact (Nat.cast_le.2 hram).trans hN_eps
  have hn_le_N : n ≤ N := by
    refine Nat.le_floor ?_
    exact le_mul_of_one_le_left (Nat.cast_nonneg n) (by linarith only [hc_r, hδ_pos])
  have hN_red : TauCeti.equitablePairColorRegularityBound ε' k₀ * max 3 mReq ≤ N :=
    hn_ge_Kmax.trans hn_le_N
  rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
  intro C
  obtain ⟨K, s, parts, R, _, C_R, hk₀K, hKKmax, hs3, hsmReq, _, hNKs,
      hparts_disj, hparts_card, hRc_card, hR_prop⟩ :=
    exists_pairColor_regular_reducedGraph (by omega : 0 < c) C hε'_pos hk₀_pos
      (m₀ := mReq) (hN_red.trans_eq (Fintype.card_fin N).symm)
  rw [Fintype.card_fin] at hNKs
  have hsm₀ : m₀ + 6 * K ^ 2 + 1 ≤ s := by
    have h1 : m₀ + 6 * Kmax ^ 2 + 1 ≤ mReq := le_max_left _ _
    have h2 : K ^ 2 ≤ Kmax ^ 2 := Nat.pow_le_pow_left hKKmax 2
    omega
  have hs24 : 24 * c * K ^ 2 ≤ s := by
    have h1 : 24 * c * Kmax ^ 2 ≤ mReq := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : K ^ 2 ≤ Kmax ^ 2 := Nat.pow_le_pow_left hKKmax 2
    have h3 : 24 * c * K ^ 2 ≤ 24 * c * Kmax ^ 2 := Nat.mul_le_mul_left _ h2
    omega
  have hs6K : 6 * K ^ 2 ≤ s := by omega
  have hs_lo : (100 * (c : ℝ) / δ) * (6 * (Kmax : ℝ) ^ 2 + 2) ≤ (s : ℝ) := by
    have h1 : Nat.ceil (100 * (c : ℝ) / δ) * (6 * Kmax ^ 2 + 2) ≤ mReq :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (Nat.ceil (100 * (c : ℝ) / δ) * (6 * Kmax ^ 2 + 2) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast h1.trans hsmReq
    have h3 : 100 * (c : ℝ) / δ ≤ (Nat.ceil (100 * (c : ℝ) / δ) : ℝ) := Nat.le_ceil _
    have h4 : 0 ≤ 6 * (Kmax : ℝ) ^ 2 + 2 := by positivity
    calc (100 * (c : ℝ) / δ) * (6 * (Kmax : ℝ) ^ 2 + 2)
        ≤ (Nat.ceil (100 * (c : ℝ) / δ) : ℝ) * (6 * (Kmax : ℝ) ^ 2 + 2) :=
            mul_le_mul_of_nonneg_right h3 h4
      _ = (Nat.ceil (100 * (c : ℝ) / δ) * (6 * Kmax ^ 2 + 2) : ℝ) := by ring
      _ ≤ (s : ℝ) := h2
  have hK_gt : 200 * (c : ℝ) ^ 2 / δ < (K : ℝ) := by
    have h1 : 200 * (c : ℝ) ^ 2 / δ ≤ (Nat.ceil (200 * (c : ℝ) ^ 2 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (k₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk₀K
    dsimp [k₀] at h2
    push_cast at h2
    linarith only [h1, h2]
  have hN_lo : ((c : ℝ) + δ) * (n : ℝ) - 1 < (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (((c : ℝ) + δ) * (n : ℝ))
    linarith only [hlt]
  obtain ⟨ht, htK, hn_hi_base⟩ := two_mul_t_mul_floor_ge hc_r hδ_pos hδ_half hε'_15
    hK_gt.le hKKmax hs_lo hs6K hNKs hN_lo.le hn_lo
  have hedge : c * (Nat.floor ((1 - δ / (8 * (c : ℝ))) * (K : ℝ) / (2 * (c : ℝ))) - 1) * K <
      R.edgeFinset.card :=
    even_cycleRamsey_edge_bound hc hδ_pos hδ_half rfl hK_gt R hRc_card ht htK
  obtain ⟨col, a, b, ha_inj, hb_inj, hab_disj, hadj, W, hW, hpar_even⟩ :=
    exists_even_cycle_walk_connectedMatching ht C_R hedge
  refine ⟨col, ?_⟩
  let t : ℕ := Nat.floor ((1 - δ / (8 * (c : ℝ))) * (K : ℝ) / (2 * (c : ℝ)))
  have hL_par : n % 2 = (t + ∑ i : Fin t, (W i).length) % 2 := by
    rw [Nat.even_iff.1 hn_even, Nat.even_iff.1 hpar_even]
  have hW_sum : ∑ i : Fin t, (W i).length ≤ 3 * K ^ 2 := by
    calc ∑ i : Fin t, (W i).length
        ≤ ∑ _i : Fin t, 3 * K := Finset.sum_le_sum fun i _ ↦ (hW i).2.le
      _ = t * (3 * K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ K * (3 * K) := Nat.mul_le_mul_right _ htK
      _ = 3 * K ^ 2 := by ring
  have hL_lo : 3 * t + ∑ i : Fin t, (W i).length ≤ n := by
    have hK_sq : K ≤ K ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) K
    have hK2_max : K ^ 2 ≤ Kmax ^ 2 := Nat.pow_le_pow_left hKKmax 2
    calc 3 * t + ∑ i : Fin t, (W i).length
        ≤ 3 * K + 3 * K ^ 2 := by omega
      _ ≤ 3 * K ^ 2 + 3 * K ^ 2 := by omega
      _ = 6 * K ^ 2 := by ring
      _ ≤ 6 * Kmax ^ 2 := by omega
      _ ≤ n := hn_ge_6K
  have hL_hi : n ≤ t + ∑ i : Fin t, (W i).length +
      2 * t * Nat.floor ((1 - 15 * (c : ℝ) * ε') * ((s - 6 * K ^ 2 : ℕ) : ℝ)) :=
    hn_hi_base.trans (Nat.le_add_left _ _)
  exact hm₀ ht hε'_pos hε'_le htK hsm₀ hs24 hparts_disj hparts_card ha_inj hb_inj hab_disj
    (hR_prop col) hadj W hW hL_par hL_lo hL_hi

private lemma odd_cycleRamsey_eventually_le_aux {c : ℕ} (hc : 4 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → Odd n →
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
          ((c : ℝ) * (2 : ℝ) ^ c + ε) * (n : ℝ) := by
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc_r : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num)
  let C : ℝ := (c : ℝ) * (2 : ℝ) ^ c
  have hC_ge : 2 ≤ C := by dsimp [C]; nlinarith only [hc_r, h2pow_ge1]
  have hC_pos : 0 < C := by linarith only [hC_ge]
  let ε' : ℝ := δ / (200 * (c : ℝ) ^ 2 * (8 : ℝ) ^ c)
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le : ε' ≤ 1 / (100 * (c : ℝ) ^ 2) := by
    dsimp [ε']
    have h8ge : (1 : ℝ) ≤ (8 : ℝ) ^ c := one_le_pow₀ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ (c : ℝ) ^ 2 := by positivity
    have h1 : δ * 100 ≤ 200 := by linarith only [hδ_half]
    calc δ * (100 * (c : ℝ) ^ 2) = (δ * 100) * (c : ℝ) ^ 2 * 1 := by ring
      _ ≤ (200 * (c : ℝ) ^ 2) * (8 : ℝ) ^ c := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1 h0) h8ge zero_le_one (by positivity)
      _ = 1 * (200 * (c : ℝ) ^ 2 * (8 : ℝ) ^ c) := by ring
  have hε'_15 : 15 * (c : ℝ) * ε' ≤ δ / (13 * C) := by
    dsimp [ε', C]
    rw [show 15 * (c : ℝ) * (δ / (200 * (c : ℝ) ^ 2 * (8 : ℝ) ^ c)) =
        (15 * δ * (c : ℝ)) / (200 * (c : ℝ) ^ 2 * (8 : ℝ) ^ c) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2_le_8 : (2 : ℝ) ^ c ≤ (8 : ℝ) ^ c := pow_le_pow_left₀ (by positivity) (by norm_num) c
    have hlhs_le : 15 * δ * (c : ℝ) * (13 * ((c : ℝ) * (2 : ℝ) ^ c)) ≤
        195 * δ * (c : ℝ) ^ 2 * (8 : ℝ) ^ c := by
      have h1 : 15 * δ * (c : ℝ) * (13 * ((c : ℝ) * (2 : ℝ) ^ c)) =
          (195 * δ * (c : ℝ) ^ 2) * (2 : ℝ) ^ c := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2_le_8 (by positivity)
    have hrhs_ge : 195 * δ * (c : ℝ) ^ 2 * (8 : ℝ) ^ c ≤
        δ * (200 * (c : ℝ) ^ 2 * (8 : ℝ) ^ c) := by
      have h0 : 0 ≤ δ * (c : ℝ) ^ 2 * (8 : ℝ) ^ c := by positivity
      linarith only [h0]
    exact hlhs_le.trans hrhs_ge
  let k₀ : ℕ := Nat.ceil (200 * (c : ℝ) ^ 2 * (4 : ℝ) ^ c / δ) + 10
  have hk₀_pos : 0 < k₀ := by omega
  obtain ⟨m₀, hm₀⟩ := exists_cycleGraph_of_connectedMatching_regularPair (by omega : 2 ≤ c)
  let Kmax : ℕ := TauCeti.equitablePairColorRegularityBound ε' k₀
  let mReq : ℕ := max (m₀ + 6 * Kmax ^ 2 + 1)
    (max (24 * c * Kmax ^ 2) (Nat.ceil (100 * C / δ) * (6 * Kmax ^ 2 + 2)))
  let N₀ : ℕ := max 3 (max (Kmax * max 3 mReq) (max (6 * Kmax ^ 2) (Nat.ceil (2 / δ))))
  refine ⟨N₀, le_max_left _ _, ?_⟩
  intro n hn hn_odd
  have hn_ge_Kmax : Kmax * max 3 mReq ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_ge_6K : 6 * Kmax ^ 2 ≤ n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn_ge_ceil : Nat.ceil (2 / δ) ≤ n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
  have hn_lo : 2 / δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn_ge_ceil)
  let N : ℕ := Nat.floor ((C + δ) * (n : ℝ))
  have hN_le_real : (N : ℝ) ≤ (C + δ) * (n : ℝ) := Nat.floor_le (by positivity)
  have hN_eps : (N : ℝ) ≤ (C + ε) * (n : ℝ) := by
    calc (N : ℝ) ≤ (C + δ) * (n : ℝ) := hN_le_real
      _ ≤ (C + ε) * (n : ℝ) := by gcongr
  suffices hram : edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) ≤ N by
    exact (Nat.cast_le.2 hram).trans hN_eps
  have hn_le_N : n ≤ N := by
    refine Nat.le_floor ?_
    exact le_mul_of_one_le_left (Nat.cast_nonneg n) (by linarith only [hC_ge, hδ_pos])
  have hN_red : TauCeti.equitablePairColorRegularityBound ε' k₀ * max 3 mReq ≤ N :=
    hn_ge_Kmax.trans hn_le_N
  rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
  intro Col
  obtain ⟨K, s, parts, R, _, C_R, hk₀K, hKKmax, hs3, hsmReq, _, hNKs,
      hparts_disj, hparts_card, hRc_card, hR_prop⟩ :=
    exists_pairColor_regular_reducedGraph (by omega : 0 < c) Col hε'_pos hk₀_pos
      (m₀ := mReq) (hN_red.trans_eq (Fintype.card_fin N).symm)
  rw [Fintype.card_fin] at hNKs
  have hsm₀ : m₀ + 6 * K ^ 2 + 1 ≤ s := by
    have h1 : m₀ + 6 * Kmax ^ 2 + 1 ≤ mReq := le_max_left _ _
    have h2 : K ^ 2 ≤ Kmax ^ 2 := Nat.pow_le_pow_left hKKmax 2
    omega
  have hs24 : 24 * c * K ^ 2 ≤ s := by
    have h1 : 24 * c * Kmax ^ 2 ≤ mReq := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : K ^ 2 ≤ Kmax ^ 2 := Nat.pow_le_pow_left hKKmax 2
    have h3 : 24 * c * K ^ 2 ≤ 24 * c * Kmax ^ 2 := Nat.mul_le_mul_left _ h2
    omega
  have hs6K : 6 * K ^ 2 ≤ s := by omega
  have hs_lo : (100 * C / δ) * (6 * (Kmax : ℝ) ^ 2 + 2) ≤ (s : ℝ) := by
    have h1 : Nat.ceil (100 * C / δ) * (6 * Kmax ^ 2 + 2) ≤ mReq :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (Nat.ceil (100 * C / δ) * (6 * Kmax ^ 2 + 2) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast h1.trans hsmReq
    have h3 : 100 * C / δ ≤ (Nat.ceil (100 * C / δ) : ℝ) := Nat.le_ceil _
    have h4 : 0 ≤ 6 * (Kmax : ℝ) ^ 2 + 2 := by positivity
    calc (100 * C / δ) * (6 * (Kmax : ℝ) ^ 2 + 2)
        ≤ (Nat.ceil (100 * C / δ) : ℝ) * (6 * (Kmax : ℝ) ^ 2 + 2) :=
            mul_le_mul_of_nonneg_right h3 h4
      _ = (Nat.ceil (100 * C / δ) * (6 * Kmax ^ 2 + 2) : ℝ) := by ring
      _ ≤ (s : ℝ) := h2
  have hC2_eq : C ^ 2 = (c : ℝ) ^ 2 * (4 : ℝ) ^ c := by
    dsimp [C]
    have h4 : ((2 : ℝ) ^ c) ^ 2 = (4 : ℝ) ^ c := by
      rw [← pow_mul, mul_comm c 2, pow_mul]
      norm_num
    calc ((c : ℝ) * (2 : ℝ) ^ c) ^ 2 = (c : ℝ) ^ 2 * ((2 : ℝ) ^ c) ^ 2 := by ring
      _ = (c : ℝ) ^ 2 * (4 : ℝ) ^ c := by rw [h4]
  have hK_gt : 200 * C ^ 2 / δ < (K : ℝ) := by
    rw [hC2_eq]
    have h0 : 200 * ((c : ℝ) ^ 2 * (4 : ℝ) ^ c) / δ =
        200 * (c : ℝ) ^ 2 * (4 : ℝ) ^ c / δ := by ring
    have h1 : 200 * (c : ℝ) ^ 2 * (4 : ℝ) ^ c / δ ≤
        (Nat.ceil (200 * (c : ℝ) ^ 2 * (4 : ℝ) ^ c / δ) : ℝ) := Nat.le_ceil _
    have h2 : (k₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk₀K
    dsimp [k₀] at h2
    push_cast at h2
    linarith only [h0, h1, h2]
  have hN_lo : (C + δ) * (n : ℝ) - 1 < (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((C + δ) * (n : ℝ))
    linarith only [hlt]
  obtain ⟨ht, htK, hn_hi_base⟩ := two_mul_t_mul_floor_ge hC_ge hδ_pos hδ_half hε'_15
    hK_gt.le hKKmax hs_lo hs6K hNKs hN_lo.le hn_lo
  have hsparse : ∀ w : ℕ, K ≤ 2 ^ c * w →
      2 * c * (Nat.floor ((1 - δ / (8 * C)) * (K : ℝ) / (2 * C)) - 1) * w +
        2 * Rᶜ.edgeFinset.card < w * (w - 1) :=
    odd_cycleRamsey_sparse_bound hc hδ_pos hδ_half rfl hK_gt R hRc_card ht htK
  obtain ⟨col, a, b, ha_inj, hb_inj, hab_disj, hadj, W, hW, hpar_odd⟩ :=
    exists_odd_cycle_walk_connectedMatching ht C_R hsparse
  refine ⟨col, ?_⟩
  let t : ℕ := Nat.floor ((1 - δ / (8 * C)) * (K : ℝ) / (2 * C))
  have hL_par : n % 2 = (t + ∑ i : Fin t, (W i).length) % 2 := by
    rw [Nat.odd_iff.1 hn_odd, Nat.odd_iff.1 hpar_odd]
  have hW_sum : ∑ i : Fin t, (W i).length ≤ 3 * K ^ 2 := by
    calc ∑ i : Fin t, (W i).length
        ≤ ∑ _i : Fin t, 3 * K := Finset.sum_le_sum fun i _ ↦ (hW i).2.le
      _ = t * (3 * K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ K * (3 * K) := Nat.mul_le_mul_right _ htK
      _ = 3 * K ^ 2 := by ring
  have hL_lo : 3 * t + ∑ i : Fin t, (W i).length ≤ n := by
    have hK_sq : K ≤ K ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) K
    have hK2_max : K ^ 2 ≤ Kmax ^ 2 := Nat.pow_le_pow_left hKKmax 2
    calc 3 * t + ∑ i : Fin t, (W i).length
        ≤ 3 * K + 3 * K ^ 2 := by omega
      _ ≤ 3 * K ^ 2 + 3 * K ^ 2 := by omega
      _ = 6 * K ^ 2 := by ring
      _ ≤ 6 * Kmax ^ 2 := by omega
      _ ≤ n := hn_ge_6K
  have hL_hi : n ≤ t + ∑ i : Fin t, (W i).length +
      2 * t * Nat.floor ((1 - 15 * (c : ℝ) * ε') * ((s - 6 * K ^ 2 : ℕ) : ℝ)) :=
    hn_hi_base.trans (Nat.le_add_left _ _)
  exact hm₀ ht hε'_pos hε'_le htK hsm₀ hs24 hparts_disj hparts_card ha_inj hb_inj hab_disj
    (hR_prop col) hadj W hW hL_par hL_lo hL_hi

/-! ### 1. Canonical Multicolor Cycle Ramsey Asymptotic Theorems -/

section MainTheorems

/-- **Łuczak–Simonovits–Skokan Multicolor Odd-Cycle Ramsey Theorem**
(T. Łuczak, M. Simonovits, and J. Skokan, *On the multi-colored Ramsey numbers of cycles*,
J. Graph Theory 69 (2012), no. 2, 169–175):
for every palette size $c \ge 4$, there exists an error term $g : \mathbb{N} \to \mathbb{R}$ with
$g(n) = o(n)$ as $n \to \infty$ such that for every odd cycle length $n \ge 3$,
$R_c(C_n) \le c \cdot 2^c \cdot n + g(n)$. -/
theorem luczak_simonovits_skokan_odd_cycleRamsey {c : ℕ} (hc : 4 ≤ c) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, 3 ≤ n → Odd n →
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
          (c : ℝ) * (2 : ℝ) ^ c * (n : ℝ) + g n := by
  classical
  let g : ℕ → ℝ := fun n ↦
    if 3 ≤ n ∧ Odd n then
      max 0 ((edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) -
        (c : ℝ) * (2 : ℝ) ^ c * (n : ℝ))
    else 0
  refine ⟨g, IsLittleO.of_bound fun ε hε ↦ ?_, fun n hn3 hnodd ↦ ?_⟩
  · obtain ⟨N₀, _, hbound⟩ := odd_cycleRamsey_eventually_le_aux hc hε
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have hg_nonneg : 0 ≤ g n := by
      dsimp [g]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hg_le : g n ≤ ε * (n : ℝ) := by
      dsimp [g]
      split_ifs with h
      · refine max_le (mul_nonneg hε.le (Nat.cast_nonneg n)) ?_
        have := hbound n hn h.2
        linarith
      · exact mul_nonneg hε.le (Nat.cast_nonneg n)
    rwa [abs_of_nonneg hg_nonneg]
  · dsimp [g]
    rw [ite_eq_left ⟨hn3, hnodd⟩]
    linarith [le_max_right (0 : ℝ) ((edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) -
      (c : ℝ) * (2 : ℝ) ^ c * (n : ℝ))]

/-- **Li–Lih Multicolor Even-Cycle Ramsey Theorem**
(Y. Li and K.-W. Lih, *Multi-color Ramsey numbers of even cycles*, European J. Combin. 30 (2009),
no. 1, 114–118; see also T. Łuczak, M. Simonovits, and J. Skokan, J. Graph Theory 69 (2012),
169–175):
for every palette size $c \ge 2$, there exists an error term $g : \mathbb{N} \to \mathbb{R}$ with
$g(n) = o(n)$ as $n \to \infty$ such that for every even cycle length $n \ge 4$,
$R_c(C_n) \le c \cdot n + g(n)$. -/
theorem li_lih_even_cycleRamsey {c : ℕ} (hc : 2 ≤ c) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, 4 ≤ n → Even n →
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
          (c : ℝ) * (n : ℝ) + g n := by
  classical
  let g : ℕ → ℝ := fun n ↦
    if 4 ≤ n ∧ Even n then
      max 0 ((edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) - (c : ℝ) * (n : ℝ))
    else 0
  refine ⟨g, IsLittleO.of_bound fun ε hε ↦ ?_, fun n hn4 hneven ↦ ?_⟩
  · obtain ⟨N₀, _, hbound⟩ := even_cycleRamsey_eventually_le_aux hc hε
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have hg_nonneg : 0 ≤ g n := by
      dsimp [g]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hg_le : g n ≤ ε * (n : ℝ) := by
      dsimp [g]
      split_ifs with h
      · refine max_le (mul_nonneg hε.le (Nat.cast_nonneg n)) ?_
        have := hbound n hn h.2
        linarith
      · exact mul_nonneg hε.le (Nat.cast_nonneg n)
    rwa [abs_of_nonneg hg_nonneg]
  · dsimp [g]
    rw [ite_eq_left ⟨hn4, hneven⟩]
    linarith [le_max_right (0 : ℝ)
      ((edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) - (c : ℝ) * (n : ℝ))]

end MainTheorems

/-! ### 2. Global Parity-Indexed and Uniform Asymptotic Corollaries -/

section Corollaries

/-- Global odd-parity `IsLittleO` multicolor cycle Ramsey bound: for every $c \ge 4$, there exists
$g : \mathbb{N} \to \mathbb{R}$ with $g(n) = o(n)$ as $n \to \infty$ such that
$R_c(C_n) \le c \cdot 2^c \cdot n + g(n)$ for every odd $n \in \mathbb{N}$. -/
theorem odd_cycleRamsey_le_add_isLittleO {c : ℕ} (hc : 4 ≤ c) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, Odd n →
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
          (c : ℝ) * (2 : ℝ) ^ c * (n : ℝ) + g n := by
  classical
  obtain ⟨g₀, hg₀_o, hg₀_le⟩ := luczak_simonovits_skokan_odd_cycleRamsey hc
  let v₁ : ℝ :=
    (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph 1) : ℝ) - (c : ℝ) * (2 : ℝ) ^ c * (1 : ℝ)
  let g : ℕ → ℝ := Function.update g₀ 1 v₁
  refine ⟨g, IsLittleO.of_bound fun ε hε ↦ ?_, fun n hodd ↦ ?_⟩
  · filter_upwards [hg₀_o.bound hε, Filter.eventually_ge_atTop 2] with n hbound hn2
    simpa only [g, Function.update_of_ne (by omega : n ≠ 1)] using hbound
  · by_cases hn3 : 3 ≤ n
    · rw [show g n = g₀ n from Function.update_of_ne (by omega) _ _]
      exact hg₀_le n hn3 hodd
    · obtain ⟨k, hk⟩ := hodd
      have hn1 : n = 1 := by omega
      subst hn1
      simp only [g, v₁, Function.update_self, Nat.cast_one]
      linarith

/-- Global even-parity `IsLittleO` multicolor cycle Ramsey bound: for every $c \ge 2$, there exists
$g : \mathbb{N} \to \mathbb{R}$ with $g(n) = o(n)$ as $n \to \infty$ such that
$R_c(C_n) \le c \cdot n + g(n)$ for every even $n \in \mathbb{N}$. -/
theorem even_cycleRamsey_le_add_isLittleO {c : ℕ} (hc : 2 ≤ c) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, Even n →
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
          (c : ℝ) * (n : ℝ) + g n := by
  classical
  obtain ⟨g₀, hg₀_o, hg₀_le⟩ := li_lih_even_cycleRamsey hc
  let v₀ : ℝ := (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph 0) : ℝ)
  let v₂ : ℝ := (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph 2) : ℝ) - (c : ℝ) * (2 : ℝ)
  let g : ℕ → ℝ := Function.update (Function.update g₀ 0 v₀) 2 v₂
  refine ⟨g, IsLittleO.of_bound fun ε hε ↦ ?_, fun n heven ↦ ?_⟩
  · filter_upwards [hg₀_o.bound hε, Filter.eventually_ge_atTop 3] with n hbound hn3
    have hne2 : n ≠ 2 := by omega
    have hne0 : n ≠ 0 := by omega
    simpa only [g, Function.update_of_ne hne2, Function.update_of_ne hne0] using hbound
  · by_cases hn4 : 4 ≤ n
    · have hne2 : n ≠ 2 := by omega
      have hne0 : n ≠ 0 := by omega
      rw [show g n = g₀ n by simp [g, Function.update_of_ne hne2, Function.update_of_ne hne0]]
      exact hg₀_le n hn4 heven
    · obtain ⟨k, hk⟩ := heven
      rcases (by omega : n = 0 ∨ n = 2) with rfl | rfl
      · simp only [g, v₀, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2), Function.update_self,
          Nat.cast_zero, mul_zero, zero_add, le_refl]
      · simp only [g, v₂, Function.update_self, Nat.cast_ofNat]
        linarith

/-- Eventual linear upper bound for multicolor odd-cycle Ramsey numbers ($c \ge 4$): for every
$\varepsilon > 0$, eventually as $n \to \infty$, every odd $n$ satisfies
$R_c(C_n) \le (c \cdot 2^c + \varepsilon) n$. -/
theorem odd_cycleRamsey_eventually_le {c : ℕ} (hc : 4 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, Odd n →
      (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
        ((c : ℝ) * (2 : ℝ) ^ c + ε) * (n : ℝ) := by
  obtain ⟨g, hg_o, hg_le⟩ := odd_cycleRamsey_le_add_isLittleO hc
  filter_upwards [hg_o.bound hε] with n hgn hodd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hgn
  have hgn' : g n ≤ ε * (n : ℝ) := (le_abs_self (g n)).trans hgn
  have hbase := hg_le n hodd
  linarith

/-- Eventual linear upper bound for multicolor even-cycle Ramsey numbers ($c \ge 2$): for every
$\varepsilon > 0$, eventually as $n \to \infty$, every even $n$ satisfies
$R_c(C_n) \le (c + \varepsilon) n$. -/
theorem even_cycleRamsey_eventually_le {c : ℕ} (hc : 2 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, Even n →
      (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
        ((c : ℝ) + ε) * (n : ℝ) := by
  obtain ⟨g, hg_o, hg_le⟩ := even_cycleRamsey_le_add_isLittleO hc
  filter_upwards [hg_o.bound hε] with n hgn heven
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hgn
  have hgn' : g n ≤ ε * (n : ℝ) := (le_abs_self (g n)).trans hgn
  have hbase := hg_le n heven
  linarith

/-- Parity-combined multicolor cycle Ramsey `IsLittleO` upper bound ($c \ge 4$): there exists
$g : \mathbb{N} \to \mathbb{R}$ with $g(n) = o(n)$ as $n \to \infty$ such that
$R_c(C_n) \le c \cdot 2^c \cdot n + g(n)$ for all $n \in \mathbb{N}$. -/
theorem multicolor_cycleRamsey_le_add_isLittleO {c : ℕ} (hc : 4 ≤ c) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ,
        (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
          (c : ℝ) * (2 : ℝ) ^ c * (n : ℝ) + g n := by
  obtain ⟨g₁, hg₁_o, hg₁_le⟩ := odd_cycleRamsey_le_add_isLittleO hc
  obtain ⟨g₂, hg₂_o, hg₂_le⟩ := even_cycleRamsey_le_add_isLittleO (by omega : 2 ≤ c)
  let g : ℕ → ℝ := fun n ↦ |g₁ n| + |g₂ n|
  refine ⟨g, IsLittleO.of_bound fun ε hε ↦ ?_, fun n ↦ ?_⟩
  · have hε2 : 0 < ε / 2 := half_pos hε
    filter_upwards [hg₁_o.bound hε2, hg₂_o.bound hε2] with n hb₁ hb₂
    rw [Real.norm_eq_abs] at hb₁ hb₂ ⊢
    have hnonneg : 0 ≤ |g₁ n| + |g₂ n| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [abs_of_nonneg hnonneg]
    linarith
  · rcases Nat.even_or_odd n with heven | hodd
    · have hbase := hg₂_le n heven
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num)
      have hcn_nonneg : 0 ≤ (c : ℝ) * (n : ℝ) :=
        mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg n)
      have hcoeff : (c : ℝ) * (n : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ c * (n : ℝ) := by
        calc (c : ℝ) * (n : ℝ) = ((c : ℝ) * (n : ℝ)) * 1 := (mul_one _).symm
          _ ≤ ((c : ℝ) * (n : ℝ)) * (2 : ℝ) ^ c := mul_le_mul_of_nonneg_left hpow hcn_nonneg
          _ = (c : ℝ) * (2 : ℝ) ^ c * (n : ℝ) := by ring
      have hg₂ : g₂ n ≤ g n := le_add_of_nonneg_of_le (abs_nonneg (g₁ n)) (le_abs_self (g₂ n))
      linarith
    · have hbase := hg₁_le n hodd
      have hg₁ : g₁ n ≤ g n := le_add_of_le_of_nonneg (le_abs_self (g₁ n)) (abs_nonneg (g₂ n))
      linarith

/-- Parity-combined eventual linear upper bound for multicolor cycle Ramsey numbers ($c \ge 4$):
for every $\varepsilon > 0$, eventually as $n \to \infty$,
$R_c(C_n) \le (c \cdot 2^c + \varepsilon) n$. -/
theorem multicolor_cycleRamsey_eventually_le {c : ℕ} (hc : 4 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ) ≤
        ((c : ℝ) * (2 : ℝ) ^ c + ε) * (n : ℝ) := by
  filter_upwards [odd_cycleRamsey_eventually_le hc ε hε,
    even_cycleRamsey_eventually_le (by omega : 2 ≤ c) ε hε] with n hodd_le heven_le
  rcases Nat.even_or_odd n with heven | hodd
  · have hbase := heven_le heven
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num)
    have hcn_nonneg : 0 ≤ (c : ℝ) * (n : ℝ) :=
      mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg n)
    have hcoeff : (c : ℝ) * (n : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ c * (n : ℝ) := by
      calc (c : ℝ) * (n : ℝ) = ((c : ℝ) * (n : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((c : ℝ) * (n : ℝ)) * (2 : ℝ) ^ c := mul_le_mul_of_nonneg_left hpow hcn_nonneg
        _ = (c : ℝ) * (2 : ℝ) ^ c * (n : ℝ) := by ring
    linarith
  · exact hodd_le hodd

/-- Linear `IsBigO` growth of multicolor cycle Ramsey numbers for $c \ge 4$:
$R_c(C_n) = O(n)$ as $n \to \infty$. -/
theorem isBigO_multicolor_cycleRamsey {c : ℕ} (hc : 4 ≤ c) :
    (fun n : ℕ ↦ (edgeRamseyNumber (fun _ : Fin c ↦ cycleGraph n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine IsBigO.of_bound ((c : ℝ) * (2 : ℝ) ^ c + 1) ?_
  filter_upwards [multicolor_cycleRamsey_eventually_le hc 1 zero_lt_one] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hn

end Corollaries

end SimpleGraph
