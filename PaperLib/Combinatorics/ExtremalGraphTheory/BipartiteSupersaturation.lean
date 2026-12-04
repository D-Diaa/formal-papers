module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Positivity

/-!
# Complete Bipartite Supersaturation and Dense Bipartite Subgraphs

This module establishes two quantitative Kövári–Sós–Turán-type theorems for complete bipartite
subgraphs in dense and moderately sparse graphs:

1. **Supersaturation for `K_{s, t}`**: for positive integers `s ≤ t`, there exist constants
   `C, c > 0` such that every `n`-vertex graph with `p * n.choose 2` edges and
   `p ≥ C * n ^ (-1 / s)` contains at least `c * p ^ (s * t) * n ^ (s + t)` ordered copies
   `(A, B)` of `K_{s, t}`.
2. **Large complete bipartite subgraphs in dense graphs**: for every `ε > 0`, there exist `δ > 0`
   and `N` such that every graph on `n ≥ N` vertices with at least `ε * n ^ 2` edges contains a
   complete bipartite subgraph `K_{s, t}` with `s ≥ δ * log n` and `t ≥ n ^ 0.99`.

## Main declarations

- `SimpleGraph.exists_supersaturation_complete_bipartite`: supersaturation lower bound for
  ordered copies of `K_{s, t}` above the Zarankiewicz threshold.
- `SimpleGraph.exists_large_complete_bipartite_of_dense`: existence of a `K_{δ log n, n^{0.99}}`
  subgraph in every sufficiently large dense graph.

## References

- T. Kövári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. **3**
  (1954), 50–57.
- P. Erdős and M. Simonovits, *Supersaturated graphs and hypergraphs*, Combinatorica **3** (1983),
  181–192.
- Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press (2023), §1.4.
-/

public section

namespace SimpleGraph

/-! ### Convexity and Double-Counting Helpers -/

private lemma nat_pow_sub_le_factorial_mul_choose (k m : ℕ) :
    (m - k) ^ k ≤ k.factorial * m.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc (m - k) ^ k = ∏ _i ∈ Finset.range k, (m - k) := by simp
    _ ≤ ∏ i ∈ Finset.range k, (m - i) :=
      Finset.prod_le_prod fun i hi ↦ by have := Finset.mem_range.mp hi; omega

private lemma nat_factorial_mul_choose_le_pow (k m : ℕ) :
    k.factorial * m.choose k ≤ m ^ k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow m k

private lemma convex_choose_sum_bound {α : Type*} (S : Finset α) (f : α → ℕ) (k : ℕ) (X : ℝ)
    (hS : S.Nonempty) (hX : 0 ≤ X)
    (hsum : (S.card : ℝ) * (X + (k : ℝ)) ≤ ∑ a ∈ S, (f a : ℝ)) :
    (S.card : ℝ) * X ^ k ≤ (k.factorial : ℝ) * ∑ a ∈ S, ((f a).choose k : ℝ) := by
  have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hScard_ne : (S.card : ℝ) ≠ 0 := hScard_pos.ne'
  let g : α → ℝ := fun a ↦ ((f a - k : ℕ) : ℝ)
  have hfg : ∀ a ∈ S, (f a : ℝ) ≤ g a + (k : ℝ) := fun a _ ↦ by
    dsimp [g]; exact_mod_cast (show f a ≤ (f a - k) + k by omega)
  have hsum_le : ∑ a ∈ S, (f a : ℝ) ≤ (∑ a ∈ S, g a) + (S.card : ℝ) * (k : ℝ) :=
    (Finset.sum_le_sum hfg).trans (by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul])
  have hSX_le : (S.card : ℝ) * X ≤ ∑ a ∈ S, g a := by linarith
  have hX_le_mean : X ≤ ∑ a ∈ S, (S.card : ℝ)⁻¹ * g a := by
    rw [← Finset.mul_sum]
    calc X = (S.card : ℝ)⁻¹ * ((S.card : ℝ) * X) := by field_simp
      _ ≤ (S.card : ℝ)⁻¹ * ∑ a ∈ S, g a := by gcongr
  have h_jensen :
      (∑ a ∈ S, (S.card : ℝ)⁻¹ * g a) ^ k ≤ ∑ a ∈ S, (S.card : ℝ)⁻¹ * (g a) ^ k :=
    Real.pow_arith_mean_le_arith_mean_pow S (fun _ ↦ (S.card : ℝ)⁻¹) g
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hScard_ne])
      (fun _ _ ↦ Nat.cast_nonneg _) k
  have h_pow_le : X ^ k ≤ (S.card : ℝ)⁻¹ * ∑ a ∈ S, (g a) ^ k := by
    rw [Finset.mul_sum]
    exact (pow_le_pow_left₀ hX hX_le_mean k).trans h_jensen
  have h_card_pow : (S.card : ℝ) * X ^ k ≤ ∑ a ∈ S, (g a) ^ k := by
    calc (S.card : ℝ) * X ^ k
        ≤ (S.card : ℝ) * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, (g a) ^ k) := by gcongr
      _ = ∑ a ∈ S, (g a) ^ k := by field_simp
  have h_term : ∀ a ∈ S, (g a) ^ k ≤ (k.factorial : ℝ) * ((f a).choose k : ℝ) := fun a _ ↦ by
    dsimp [g]; exact_mod_cast nat_pow_sub_le_factorial_mul_choose k (f a)
  exact h_card_pow.trans ((Finset.sum_le_sum h_term).trans_eq (Finset.mul_sum ..).symm)

private lemma sum_commonNeighbors_eq_sum_choose_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    ∑ A ∈ (Finset.univ : Finset V).powersetCard s,
        (Finset.univ.filter fun v ↦ ∀ u ∈ A, G.Adj u v).card =
      ∑ v : V, (G.degree v).choose s := by
  have h1 : ∀ A : Finset V,
      (Finset.univ.filter fun v ↦ ∀ u ∈ A, G.Adj u v).card =
        ∑ v : V, if ∀ u ∈ A, G.Adj u v then 1 else 0 := fun A ↦
    Finset.card_filter _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.card_filter]
  have h2 : ((Finset.univ : Finset V).powersetCard s).filter (fun A ↦ ∀ u ∈ A, G.Adj u v) =
      (G.neighborFinset v).powersetCard s := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨hc, ha⟩ ↦ ⟨fun u hu ↦ (G.mem_neighborFinset v u).mpr (ha u hu).symm, hc⟩,
      fun ⟨ha, hc⟩ ↦ ⟨hc, fun u hu ↦ ((G.mem_neighborFinset v u).mp (ha hu)).symm⟩⟩
  rw [h2, Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]

private lemma sum_degrees_eq_mul_pred {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ} (hn1 : 1 ≤ Fintype.card V)
    (hedge : (G.edgeFinset.card : ℝ) = p * ((Fintype.card V).choose 2 : ℝ)) :
    ∑ v : V, (G.degree v : ℝ) = p * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  set n := Fintype.card V
  have hdeg_real : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hc2_nat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hc2_eq : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h : (2 * (n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hc2_nat
    push_cast [hn1] at h
    exact h
  rw [hdeg_real, hedge]
  linear_combination p * hc2_eq

private lemma sum_choose_commonNeighbors_eq_card_ordered_kst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ) :
    ∑ A ∈ (Finset.univ : Finset V).powersetCard s,
        ((Finset.univ.filter fun v : V ↦ ∀ u ∈ A, G.Adj u v).card).choose t =
      (Finset.univ.filter fun P : Finset V × Finset V ↦
        P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
          ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h_outer :
      ∑ A : Finset V, ∑ B : Finset V,
        (if A.card = s ∧ B.card = t ∧ Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, G.Adj u v then 1 else 0) =
      ∑ A ∈ (Finset.univ : Finset V).powersetCard s, ∑ B : Finset V,
        (if B.card = t ∧ Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, G.Adj u v then 1 else 0) := by
    have h_eq : Finset.univ.filter (fun A : Finset V ↦ A.card = s) =
        (Finset.univ : Finset V).powersetCard s := by
      ext A; simp
    rw [← h_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : A.card = s <;> simp [hA]
  rw [h_outer]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.card_filter, ← Finset.card_powersetCard]
  congr 1; ext B
  simp only [Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨hsub, hcard⟩ ↦ ⟨hcard, Finset.disjoint_left.mpr fun x hxA hxB ↦
      G.loopless.irrefl x (hsub hxB x hxA), fun u hu v hv ↦ hsub hv u hu⟩,
    fun ⟨hcard, _, hadj⟩ ↦ ⟨fun v hv u hu ↦ hadj u hu v hv, hcard⟩⟩

private lemma supersat_step2_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hsn : s ≤ Fintype.card V)
    (h_2t_le : 2 * (t : ℝ) ≤ (Fintype.card V : ℝ) * p ^ s / (4 : ℝ) ^ s)
    (h_step1 : (Fintype.card V : ℝ) * (p * (Fintype.card V : ℝ) / 4) ^ s ≤
      (s.factorial : ℝ) * ∑ A ∈ (Finset.univ : Finset V).powersetCard s,
        ((Finset.univ.filter fun v : V ↦ ∀ u ∈ A, G.Adj u v).card : ℝ)) :
    ((Fintype.card V).choose s : ℝ) * ((Fintype.card V : ℝ) * p ^ s / (2 * (4 : ℝ) ^ s)) ^ t ≤
      (t.factorial : ℝ) * ∑ A ∈ (Finset.univ : Finset V).powersetCard s,
        (((Finset.univ.filter fun v : V ↦ ∀ u ∈ A, G.Adj u v).card).choose t : ℝ) := by
  set n := Fintype.card V
  let CN : Finset V → Finset V := fun A ↦ Finset.univ.filter fun v ↦ ∀ u ∈ A, G.Adj u v
  let X1 : ℝ := p * (n : ℝ) / 4
  let X2 : ℝ := (n : ℝ) * p ^ s / (2 * (4 : ℝ) ^ s)
  have hsf_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have h_pcard_ne : ((Finset.univ : Finset V).powersetCard s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hsn
  have h_X2_add_t : X2 + (t : ℝ) ≤ 2 * X2 := by
    have h2 : 2 * X2 = (n : ℝ) * p ^ s / (4 : ℝ) ^ s := by dsimp [X2]; ring
    linarith
  have h_ns_upper : (s.factorial : ℝ) * (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by
    exact_mod_cast nat_factorial_mul_choose_le_pow s n
  have h_id_X1_X2 : (n : ℝ) ^ s * (2 * X2) = (n : ℝ) * X1 ^ s := by
    dsimp [X1, X2]; rw [div_pow, mul_pow]; ring
  have h_hyp2 :
      (((Finset.univ : Finset V).powersetCard s).card : ℝ) * (X2 + (t : ℝ)) ≤
        ∑ A ∈ (Finset.univ : Finset V).powersetCard s, ((CN A).card : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    have hmul :
        (s.factorial : ℝ) * ((n.choose s : ℝ) * (X2 + (t : ℝ))) ≤
          (s.factorial : ℝ) *
            ∑ A ∈ (Finset.univ : Finset V).powersetCard s, ((CN A).card : ℝ) := by
      calc (s.factorial : ℝ) * ((n.choose s : ℝ) * (X2 + (t : ℝ)))
          = ((s.factorial : ℝ) * (n.choose s : ℝ)) * (X2 + (t : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ s * (2 * X2) := by gcongr
        _ = (n : ℝ) * X1 ^ s := h_id_X1_X2
        _ ≤ (s.factorial : ℝ) *
              ∑ A ∈ (Finset.univ : Finset V).powersetCard s, ((CN A).card : ℝ) := h_step1
    exact le_of_mul_le_mul_left hmul hsf_pos
  have h_res2 := convex_choose_sum_bound ((Finset.univ : Finset V).powersetCard s)
    (fun A ↦ (CN A).card) t X2 h_pcard_ne (by dsimp [X2]; positivity) h_hyp2
  rw [Finset.card_powersetCard, Finset.card_univ] at h_res2
  exact h_res2

/-! ### 1. Complete Bipartite Supersaturation -/

/-- **Supersaturation for `K_{s, t}`.** For positive integers `s ≤ t`, there exist constants
`C, c > 0` such that every `n`-vertex graph (`n ≥ 2`) with `p * n.choose 2` edges and
`p ≥ C * n ^ (-1 / s)` contains at least `c * p ^ (s * t) * n ^ (s + t)` ordered copies
`(A, B)` of `K_{s, t}`. -/
theorem exists_supersaturation_complete_bipartite (s t : ℕ) (hs : 0 < s) (hst : s ≤ t) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ),
        2 ≤ Fintype.card V →
        (G.edgeFinset.card : ℝ) = p * ((Fintype.card V).choose 2 : ℝ) →
        C * (Fintype.card V : ℝ) ^ (-(1 : ℝ) / (s : ℝ)) ≤ p →
        c * p ^ (s * t) * (Fintype.card V : ℝ) ^ (s + t) ≤
          ((Finset.univ.filter fun P : Finset V × Finset V ↦
            P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
              ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v).card : ℝ) := by
  let C : ℝ := 4 * max (s : ℝ) ((2 * (t : ℝ)) ^ ((1 : ℝ) / (s : ℝ)))
  let c : ℝ := 1 / ((s.factorial : ℝ) * (t.factorial : ℝ) * (2 : ℝ) ^ (s + t + 2 * s * t + 1))
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsf_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have htf_pos : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have hC_ge_4s : 4 * (s : ℝ) ≤ C := by
    dsimp [C]
    linarith [le_max_left (s : ℝ) ((2 * (t : ℝ)) ^ ((1 : ℝ) / (s : ℝ)))]
  have hC_pos : 0 < C := by linarith
  refine ⟨C, c, hC_pos, by positivity, ?_⟩
  intro V _ _ G _ p hn2 hedge hpC
  set n := Fintype.card V
  have ht_pos : 0 < t := lt_of_lt_of_le hs hst
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hC4_pow_ge_2t : 2 * (t : ℝ) ≤ (C / 4) ^ s := by
    have h1 : (2 * (t : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) ≤ C / 4 := by
      dsimp [C]
      linarith [le_max_right (s : ℝ) ((2 * (t : ℝ)) ^ ((1 : ℝ) / (s : ℝ)))]
    have h2 : ((2 * (t : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) ^ s ≤ (C / 4) ^ s := by gcongr
    have h3 : ((2 * (t : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) ^ s = 2 * (t : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hmul : (1 : ℝ) / (s : ℝ) * (s : ℝ) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    linarith
  have hp_le_one : p ≤ 1 := by
    have hle : (G.edgeFinset.card : ℝ) ≤ (n.choose 2 : ℝ) :=
      Nat.cast_le.mpr G.card_edgeFinset_le_card_choose_two
    have hc2_pos : (0 : ℝ) < n.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos hn2)
    nlinarith
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hpC
  have hC_le_rpow : C ≤ (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * p := by
    have hmul :
        (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (C * (n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))) ≤
          (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * p := by gcongr
    have hsimp :
        (n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (C * (n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))) = C := by
      rw [mul_left_comm, ← Real.rpow_add hn_real_pos]
      have : (1 : ℝ) / (s : ℝ) + -(1 : ℝ) / (s : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero, mul_one]
    linarith
  have hCs_le_nps : C ^ s ≤ (n : ℝ) * p ^ s := by
    calc C ^ s ≤ ((n : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * p) ^ s := by gcongr
      _ = ((n : ℝ) ^ ((1 : ℝ) / (s : ℝ))) ^ s * p ^ s := mul_pow _ _ _
      _ = (n : ℝ) ^ (((1 : ℝ) / (s : ℝ)) * (s : ℝ)) * p ^ s := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_real_pos.le]
      _ = (n : ℝ) * p ^ s := by
          have : (1 : ℝ) / (s : ℝ) * (s : ℝ) = 1 := by field_simp
          rw [this, Real.rpow_one]
  have hps_le_p : p ^ s ≤ p := pow_le_of_le_one hp_pos.le hp_le_one hs.ne'
  have hCs_le_np : C ^ s ≤ (n : ℝ) * p := hCs_le_nps.trans (by gcongr)
  have h4s_le_Cs : 4 * (s : ℝ) ≤ C ^ s := by
    have h1 : 1 ≤ C := by
      have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
      linarith
    linarith [le_self_pow₀ h1 hs.ne']
  have h4s_le_n : 4 * s ≤ n := by
    have : 4 * (s : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hn_ge_4 : 4 ≤ n := by omega
  have h_sum_deg := sum_degrees_eq_mul_pred G (by omega) hedge
  let CN : Finset V → Finset V := fun A ↦ Finset.univ.filter fun v ↦ ∀ u ∈ A, G.Adj u v
  let X1 : ℝ := p * (n : ℝ) / 4
  have h_step1 :
      (n : ℝ) * X1 ^ s ≤
        (s.factorial : ℝ) * ∑ A ∈ (Finset.univ : Finset V).powersetCard s, ((CN A).card : ℝ) := by
    have h_univ_ne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp hn_pos
    have h_hyp1 :
        ((Finset.univ : Finset V).card : ℝ) * (X1 + (s : ℝ)) ≤ ∑ v : V, (G.degree v : ℝ) := by
      rw [Finset.card_univ, h_sum_deg]
      have hn4_real : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn_ge_4
      have hnp_ge_4s : 4 * (s : ℝ) ≤ p * (n : ℝ) := by linarith
      dsimp [X1]; nlinarith
    have h_res1 := convex_choose_sum_bound Finset.univ (fun v ↦ G.degree v) s X1
      h_univ_ne (by dsimp [X1]; positivity) h_hyp1
    rw [Finset.card_univ] at h_res1
    have h_dc1_real :
        ∑ A ∈ (Finset.univ : Finset V).powersetCard s, ((CN A).card : ℝ) =
          ∑ v : V, ((G.degree v).choose s : ℝ) := by
      exact_mod_cast sum_commonNeighbors_eq_sum_choose_degree G s
    rw [h_dc1_real]; exact h_res1
  let X2 : ℝ := (n : ℝ) * p ^ s / (2 * (4 : ℝ) ^ s)
  have h_2t_le : 2 * (t : ℝ) ≤ (n : ℝ) * p ^ s / (4 : ℝ) ^ s := by
    have h1 : (C / 4) ^ s ≤ (n : ℝ) * p ^ s / (4 : ℝ) ^ s := by rw [div_pow]; gcongr
    linarith
  have h_step2 := supersat_step2_bound G hp_pos (by omega) h_2t_le h_step1
  have h_ns_lower : ((n : ℝ) / 2) ^ s ≤ (s.factorial : ℝ) * (n.choose s : ℝ) := by
    have h1 : (n : ℝ) / 2 ≤ ((n - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : 4 * (s : ℝ) ≤ n := by exact_mod_cast h4s_le_n
      linarith
    exact (pow_le_pow_left₀ (by positivity) h1 s).trans
      (by exact_mod_cast nat_pow_sub_le_factorial_mul_choose s n)
  have h_dc2_real :
      ∑ A ∈ (Finset.univ : Finset V).powersetCard s, (((CN A).card).choose t : ℝ) =
        ((Finset.univ.filter fun P : Finset V × Finset V ↦
          P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
            ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v).card : ℝ) := by
    exact_mod_cast sum_choose_commonNeighbors_eq_card_ordered_kst G s t
  rw [← h_dc2_real]
  have h_prod_bound :
      ((n : ℝ) / 2) ^ s * X2 ^ t ≤
        (s.factorial : ℝ) * (t.factorial : ℝ) *
          ∑ A ∈ (Finset.univ : Finset V).powersetCard s, (((CN A).card).choose t : ℝ) := by
    calc ((n : ℝ) / 2) ^ s * X2 ^ t
        ≤ ((s.factorial : ℝ) * (n.choose s : ℝ)) * X2 ^ t := by gcongr
      _ = (s.factorial : ℝ) * ((n.choose s : ℝ) * X2 ^ t) := by ring
      _ ≤ (s.factorial : ℝ) * ((t.factorial : ℝ) *
            ∑ A ∈ (Finset.univ : Finset V).powersetCard s, (((CN A).card).choose t : ℝ)) := by
            gcongr
      _ = (s.factorial : ℝ) * (t.factorial : ℝ) *
            ∑ A ∈ (Finset.univ : Finset V).powersetCard s, (((CN A).card).choose t : ℝ) := by
            ring
  have h_lhs_id :
      ((n : ℝ) / 2) ^ s * X2 ^ t =
        p ^ (s * t) * (n : ℝ) ^ (s + t) / ((2 : ℝ) ^ s * (2 * (4 : ℝ) ^ s) ^ t) := by
    dsimp [X2]; rw [div_pow, div_pow, mul_pow, ← pow_mul, pow_add]; ring
  have h_denom_le :
      (2 : ℝ) ^ s * (2 * (4 : ℝ) ^ s) ^ t ≤ (2 : ℝ) ^ (s + t + 2 * s * t + 1) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have h_c_le :
      c * p ^ (s * t) * (n : ℝ) ^ (s + t) ≤
        ((n : ℝ) / 2) ^ s * X2 ^ t / ((s.factorial : ℝ) * (t.factorial : ℝ)) := by
    rw [h_lhs_id, div_div]
    dsimp [c]
    rw [show 1 / ((s.factorial : ℝ) * (t.factorial : ℝ) * (2 : ℝ) ^ (s + t + 2 * s * t + 1)) *
        p ^ (s * t) * (n : ℝ) ^ (s + t) =
        p ^ (s * t) * (n : ℝ) ^ (s + t) /
          ((2 : ℝ) ^ (s + t + 2 * s * t + 1) * ((s.factorial : ℝ) * (t.factorial : ℝ))) by ring]
    gcongr
  exact h_c_le.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))

/-! ### 2. Large Complete Bipartite Subgraphs in Dense Graphs -/

private lemma kst_asymptotic_contradiction {ε₁ δ : ℝ} {n s t : ℕ}
    (hε₁_pos : 0 < ε₁) (hlog_ε₁ : Real.log ε₁ < 0) (hδ_mul : δ * Real.log ε₁ = -0.005)
    (hn_real_pos : (0 : ℝ) < n) (hs_le : (s : ℝ) ≤ δ * Real.log n + 1)
    (hs_le_εn : (s : ℝ) ≤ ε₁ * n) (ht_le_two : (t : ℝ) ≤ 2 * (n : ℝ) ^ (0.99 : ℝ))
    (hN₃_cast : (2 / ε₁) ^ (200 : ℕ) ≤ (n : ℝ)) :
    (n : ℝ) ^ s * (t : ℝ) ≤ (n : ℝ) * (2 * ε₁ * n - s) ^ s := by
  have h_εpow_ge : ε₁ * (n : ℝ) ^ (-0.005 : ℝ) ≤ ε₁ ^ s := by
    have h1 : -0.005 * Real.log n + Real.log ε₁ ≤ (s : ℝ) * Real.log ε₁ := by
      have hmul := mul_le_mul_of_nonpos_right hs_le hlog_ε₁.le
      have heq : (δ * Real.log n + 1) * Real.log ε₁ = -0.005 * Real.log n + Real.log ε₁ := by
        linear_combination Real.log n * hδ_mul
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log hε₁_pos] at h2
    have hexp_n : Real.exp (-0.005 * Real.log n) = (n : ℝ) ^ (-0.005 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_real_pos]; ring_nf
    have hexp_s : Real.exp ((s : ℝ) * Real.log ε₁) = ε₁ ^ s := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hε₁_pos]; ring_nf
    rw [hexp_n, hexp_s, mul_comm] at h2
    exact h2
  have h_N₃_ineq : 2 ≤ ε₁ * (n : ℝ) ^ (0.005 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) hN₃_cast (by norm_num : (0 : ℝ) ≤ 0.005)
    have hmul_exp : ((200 : ℕ) : ℝ) * (0.005 : ℝ) = 1 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hmul_exp, Real.rpow_one,
      div_le_iff₀ hε₁_pos] at hr
    linarith
  have h_rpow_eq : (n : ℝ) ^ (0.005 : ℝ) * (n : ℝ) ^ (0.99 : ℝ) =
      (n : ℝ) ^ (-0.005 : ℝ) * (n : ℝ) := by
    rw [← Real.rpow_add hn_real_pos, ← Real.rpow_add_one hn_real_pos.ne']; norm_num
  have h_pow_mono : (ε₁ * n) ^ s ≤ (2 * ε₁ * n - s) ^ s :=
    pow_le_pow_left₀ (by positivity) (by linarith) s
  calc (n : ℝ) ^ s * (t : ℝ)
      ≤ (n : ℝ) ^ s * (2 * (n : ℝ) ^ (0.99 : ℝ)) := by gcongr
    _ = 2 * ((n : ℝ) ^ (0.99 : ℝ) * (n : ℝ) ^ s) := by ring
    _ ≤ (ε₁ * (n : ℝ) ^ (0.005 : ℝ)) * ((n : ℝ) ^ (0.99 : ℝ) * (n : ℝ) ^ s) := by gcongr
    _ = ε₁ * ((n : ℝ) ^ (0.005 : ℝ) * (n : ℝ) ^ (0.99 : ℝ)) * (n : ℝ) ^ s := by ring
    _ = (ε₁ * (n : ℝ) ^ (-0.005 : ℝ)) * ((n : ℝ) * (n : ℝ) ^ s) := by rw [h_rpow_eq]; ring
    _ ≤ ε₁ ^ s * ((n : ℝ) * (n : ℝ) ^ s) := by gcongr
    _ = (n : ℝ) * (ε₁ * n) ^ s := by rw [mul_pow]; ring
    _ ≤ (n : ℝ) * (2 * ε₁ * n - s) ^ s := by gcongr

/-- **Dense graphs contain `K_{δ log n, n^{0.99}}`.** For every `ε > 0`, there exist `δ > 0` and
`N : ℕ` such that every graph on `n ≥ N` vertices with at least `ε * n ^ 2` edges contains disjoint
vertex subsets `S, T` with `#S ≥ δ * log n`, `#T ≥ n ^ 0.99`, and all edges between `S` and `T`. -/
theorem exists_large_complete_bipartite_of_dense (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V →
      ε * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      ∃ S T : Finset V,
        Disjoint S T ∧
        δ * Real.log (Fintype.card V) ≤ (S.card : ℝ) ∧
        (Fintype.card V : ℝ) ^ (0.99 : ℝ) ≤ (T.card : ℝ) ∧
        ∀ u ∈ S, ∀ v ∈ T, G.Adj u v := by
  let ε₁ : ℝ := min ε (1 / 4)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁_le : ε₁ ≤ 1 / 4 := min_le_right _ _
  have hlog_ε₁ : Real.log ε₁ < 0 := Real.log_neg hε₁_pos (by linarith)
  have hneg_log_pos : 0 < -Real.log ε₁ := neg_pos.mpr hlog_ε₁
  let δ : ℝ := 0.005 / (-Real.log ε₁)
  have hδ_pos : 0 < δ := div_pos (by norm_num) hneg_log_pos
  have hδ_mul : δ * Real.log ε₁ = -0.005 := by
    have hne : -Real.log ε₁ ≠ 0 := hneg_log_pos.ne'
    dsimp [δ]
    rw [div_mul_eq_mul_div, show 0.005 * Real.log ε₁ = -0.005 * (-Real.log ε₁) by ring,
      mul_div_cancel_right₀ _ hne]
  let N₂ : ℕ := ⌈((2 * δ + 1) / ε₁) ^ (2 : ℕ)⌉₊
  let N₃ : ℕ := ⌈(2 / ε₁) ^ (200 : ℕ)⌉₊
  refine ⟨δ, hδ_pos, max 2 (max N₂ N₃), ?_⟩
  intro V _ G _ hn hG
  classical
  set n := Fintype.card V
  have hG₁ : ε₁ * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
    have hle : ε₁ ≤ ε := min_le_left _ _
    nlinarith [sq_nonneg (n : ℝ)]
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_N₂ : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_N₃ : N₃ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_ge_two : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
  have hn_ge_one : (1 : ℝ) ≤ n := by linarith
  have hlog_n_pos : 0 < Real.log n := Real.log_pos (by linarith)
  let s : ℕ := ⌈δ * Real.log n⌉₊
  let t : ℕ := ⌈(n : ℝ) ^ (0.99 : ℝ)⌉₊
  have hs_ge : δ * Real.log n ≤ s := Nat.le_ceil _
  have hs_le : (s : ℝ) ≤ δ * Real.log n + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (mul_nonneg hδ_pos.le hlog_n_pos.le))
  have ht_ge : (n : ℝ) ^ (0.99 : ℝ) ≤ t := Nat.le_ceil _
  have ht_le_two : (t : ℝ) ≤ 2 * (n : ℝ) ^ (0.99 : ℝ) := by
    have ht_le : (t : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) := Real.one_le_rpow hn_ge_one (by norm_num)
    linarith
  have hlog_le_sqrt : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_real_pos (1 / 2 : ℝ))
    rw [Real.log_rpow hn_real_pos] at h1
    linarith
  have hs_le_εn : (s : ℝ) ≤ ε₁ * n := by
    have hN₂_cast : ((2 * δ + 1) / ε₁) ^ (2 : ℕ) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn_N₂)
    have hsq : (2 * δ + 1) / ε₁ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) hN₂_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr
      norm_num at hr
      exact hr
    have hmul : (2 * δ + 1) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ ε₁ * n := by
      have hmul1 : 2 * δ + 1 ≤ ε₁ * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [div_le_iff₀ hε₁_pos] at hsq; linarith
      have hsqrt_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = n := by
        rw [← Real.rpow_add hn_real_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hn_real_pos (1 / 2 : ℝ)]
    have h1_le_sqrt : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow hn_ge_one (by norm_num)
    nlinarith
  have hs_le_n : s ≤ n := by
    have : (s : ℝ) ≤ n := by nlinarith
    exact Nat.cast_le.mp this
  let 𝒮 : Finset (Finset V) := Finset.univ.powersetCard s
  let CN : Finset V → Finset V := fun S ↦ Finset.univ.filter fun v ↦ ∀ u ∈ S, G.Adj u v
  by_contra h_no_kst
  push Not at h_no_kst
  have h_card_lt : ∀ S ∈ 𝒮, (CN S).card < t := by
    intro S hS
    have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS).2
    by_contra hge
    push Not at hge
    have hdisj : Disjoint S (CN S) := Finset.disjoint_left.mpr fun x hxS hxT ↦
      G.loopless.irrefl x ((Finset.mem_filter.mp hxT).2 x hxS)
    obtain ⟨u, hu, v, hv, hnadj⟩ := h_no_kst S (CN S) hdisj (hS_card ▸ hs_ge)
      (ht_ge.trans (Nat.cast_le.mpr hge))
    exact hnadj ((Finset.mem_filter.mp hv).2 u hu)
  have h𝒮_ne : 𝒮.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hs_le_n
  have h_upper_nat : ∑ v : V, (G.degree v).choose s < n.choose s * t := by
    rw [← sum_commonNeighbors_eq_sum_choose_degree G s]
    calc ∑ S ∈ 𝒮, (CN S).card < ∑ _S ∈ 𝒮, t := Finset.sum_lt_sum_of_nonempty h𝒮_ne h_card_lt
      _ = n.choose s * t := by simp [𝒮, n]
  have h_upper :
      (s.factorial : ℝ) * ∑ v : V, ((G.degree v).choose s : ℝ) < (n : ℝ) ^ s * (t : ℝ) := by
    have h1 : s.factorial * ∑ v : V, (G.degree v).choose s < s.factorial * (n.choose s * t) :=
      Nat.mul_lt_mul_of_pos_left h_upper_nat (Nat.factorial_pos s)
    have h2 : s.factorial * (n.choose s * t) ≤ n ^ s * t := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right t (nat_factorial_mul_choose_le_pow s n)
    exact_mod_cast lt_of_lt_of_le h1 h2
  have h_lower :
      (n : ℝ) * (2 * ε₁ * n - s) ^ s ≤
        (s.factorial : ℝ) * ∑ v : V, ((G.degree v).choose s : ℝ) := by
    have hsum_deg : ∑ v : V, (G.degree v : ℝ) = 2 * G.edgeFinset.card := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have h_univ_ne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp hn_pos
    have h_hyp : ((Finset.univ : Finset V).card : ℝ) * ((2 * ε₁ * n - s) + s) ≤
        ∑ v : V, (G.degree v : ℝ) := by
      rw [Finset.card_univ, hsum_deg]; nlinarith
    have h_res := convex_choose_sum_bound Finset.univ (fun v ↦ G.degree v) s (2 * ε₁ * n - s)
      h_univ_ne (by linarith) h_hyp
    rw [Finset.card_univ] at h_res
    exact h_res
  have h_contra_ineq : (n : ℝ) * (2 * ε₁ * n - s) ^ s < (n : ℝ) ^ s * (t : ℝ) :=
    lt_of_le_of_lt h_lower h_upper
  have h_rev : (n : ℝ) ^ s * (t : ℝ) ≤ (n : ℝ) * (2 * ε₁ * n - s) ^ s :=
    kst_asymptotic_contradiction hε₁_pos hlog_ε₁ hδ_mul hn_real_pos hs_le hs_le_εn ht_le_two
      (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn_N₃))
  linarith

end SimpleGraph
