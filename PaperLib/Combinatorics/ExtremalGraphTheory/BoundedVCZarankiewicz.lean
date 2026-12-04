/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SetFamily.ShallowPackingReal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound

/-!
# Zarankiewicz Bounds for $K_{k, k}$-Free Bipartite Graphs of Bounded VC-Dimension

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) the **Fox–Pach–Sheffer–Suk–Zahl (2017) Zarankiewicz Theorem** for $K_{k, k}$-free
bipartite graphs whose neighborhood family has polynomial shatter growth of exponent $d > 1$:

Let $G = (P, Q, E)$ be a $K_{k, k}$-free bipartite graph with $|P| = m$ and $|Q| = n$ such that
the neighborhood set system $\mathcal{F}_1 := \{N(q) : q \in Q\} \subseteq 2^P$ satisfies
$|\mathcal{F}_1|_U| \le c\,|U|^d$ for every nonempty subset $U \subseteq P$, where $c > 0$ and
$d > 1$. Then there exists a constant $c_1 = c_1(c, d, k) > 0$ depending only on $(c, d, k)$ such
that
\[
  |E(G)| \le c_1 \bigl(m n^{1 - 1 / d} + n\bigr).
\]

## Main definitions

- `SimpleGraph.vcDimBound`: explicit VC-dimension upper bound `2 * p * (⌈c⌉₊ + 2 * p + 2)` where
  `p = max 1 ⌈d⌉₊`.
- `SimpleGraph.zarankiewiczVCConst`: explicit Zarankiewicz constant `c₁(c, d, k)`.

## Main results

- `SimpleGraph.zarankiewiczVCConst_pos`: strict positivity of `zarankiewiczVCConst c d k` for
  `1 ≤ k`.
- `SimpleGraph.card_edges_le_of_card_trace_le_rpow`: general bipartite incidence bound for any
  $K_{k, k}$-free relation `adj : α → β → Prop` on `P ×ˢ Q` with `#(ℱ₁.trace U) ≤ c * (#U) ^ d`
  for all nonempty `U ⊆ P` (`d > 1`).
- `SimpleGraph.exists_const_card_edges_le_of_card_trace_le_rpow`: existential-constant form
  `∃ c₁ > 0, ∀ ...` across arbitrary vertex universes.
- `SimpleGraph.card_edgeFinset_le_of_card_trace_le_rpow`: specialization to
  `G : SimpleGraph (V ⊕ W)` with `G ≤ completeBipartiteGraph V W` and
  `(completeBipartiteGraph (Fin k) (Fin k)).Free G`.
- `SimpleGraph.exists_boundedVCZarankiewicz_witness`: existential joint witness for
  `c = 3, d = 2, k = 2` on subsets of `Fin 3` (verified by the `6`-cycle on `univ ×ˢ univ`).

## References

- J. Fox, J. Pach, A. Sheffer, A. Suk, and J. Zahl, *A semi-algebraic version of Zarankiewicz's
  problem*, J. Eur. Math. Soc. (JEMS) **19** (2017), 1785–1810, `doi:10.4171/jems/705`.
- T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. **3**
  (1954), 50–57, `doi:10.4064/cm-3-1-50-57`.
- J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics **212**, Springer,
  New York, 2002, `doi:10.1007/978-1-4613-0039-7`.
- S. Jukna, *Extremal Combinatorics*, 2nd ed., Texts in Theoretical Computer Science, Springer,
  Heidelberg, 2011, `doi:10.1007/978-3-642-17364-6`.

## Tags

Zarankiewicz problem, VC-dimension, shallow packing, bipartite graph, extremal graph theory
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Explicit VC-dimension bound and Zarankiewicz constant -/

section Constants

/-- Explicit integer VC-dimension upper bound `2 * p * (⌈c⌉₊ + 2 * p + 2)` where
`p = max 1 ⌈d⌉₊` for families satisfying `#(𝒜.trace U) ≤ c * (#U) ^ d`. -/
@[expose] noncomputable def vcDimBound (c d : ℝ) : ℕ :=
  let p : ℕ := max 1 (Nat.ceil d)
  2 * p * (Nat.ceil c + 2 * p + 2)

/-- Explicit positive constant `c₁(c, d, k)` in the Fox–Pach–Sheffer–Suk–Zahl Zarankiewicz
bound `|E(G)| ≤ c₁(c, d, k) * (m * n ^ (1 - 1 / d) + n)` for `K_{k, k}`-free bipartite graphs
with trace exponent `d > 1`. -/
@[expose] noncomputable def zarankiewiczVCConst (c d : ℝ) (k : ℕ) : ℝ :=
  let D : ℕ := vcDimBound c d
  let K₀ : ℝ := Finset.shallowPackingConstReal D d c 1
  let A : ℝ := 2 * (k : ℝ) * K₀
  let N₀ : ℕ := max (Nat.ceil A) (2 * k)
  let C_edge : ℝ := 2 * ((k - 1 : ℕ) : ℝ) * A ^ (1 / d) * (d / (d - 1))
  max (max C_edge ((N₀ : ℝ) ^ (1 / d))) (k : ℝ)

/-- `zarankiewiczVCConst c d k` is strictly positive whenever `1 ≤ k`. -/
theorem zarankiewiczVCConst_pos (c d : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 < zarankiewiczVCConst c d k := by
  dsimp only [zarankiewiczVCConst]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact lt_of_lt_of_le hk_pos (le_max_right _ _)

end Constants

/-! ### 2. VC-dimension bound and Mean Value Theorem telescoping helper -/

section Helpers

private lemma nat_sq_le_two_pow_of_four_le {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h2m1 : 2 * m + 1 ≤ m ^ 2 := by nlinarith
    calc
      (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      _ ≤ m ^ 2 + m ^ 2 := Nat.add_le_add_left h2m1 _
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih ih
      _ = 2 ^ (m + 1) := by ring

private lemma one_add_inv_pow_le_two {z p : ℕ} (hp : 1 ≤ p) (hz : 2 * p ≤ z) :
    (1 + 1 / (z : ℝ)) ^ p ≤ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2p1_pos : (0 : ℝ) < 2 * (p : ℝ) + 1 := by positivity
  have ha_ge : (- 2 : ℝ) ≤ - 1 / (2 * (p : ℝ) + 1) := by
    have h1 : (1 : ℝ) / (2 * (p : ℝ) + 1) ≤ 1 := (div_le_one h2p1_pos).mpr (by linarith)
    calc
      (- 2 : ℝ) ≤ - 1 := by norm_num
      _ ≤ - (1 / (2 * (p : ℝ) + 1)) := neg_le_neg h1
      _ = - 1 / (2 * (p : ℝ) + 1) := by ring
  have hbern : (1 : ℝ) + (p : ℝ) * (- 1 / (2 * (p : ℝ) + 1)) ≤
      (1 + (- 1 / (2 * (p : ℝ) + 1))) ^ p :=
    one_add_mul_le_pow ha_ge p
  have hhalf : (1 / 2 : ℝ) ≤ (2 * (p : ℝ) / (2 * (p : ℝ) + 1)) ^ p := by
    have h1 : (1 / 2 : ℝ) ≤ 1 + (p : ℝ) * (- 1 / (2 * (p : ℝ) + 1)) := by
      have hmul : (1 / 2 : ℝ) * (2 * (p : ℝ) + 1) ≤ (2 * (p : ℝ) + 1 - (p : ℝ)) := by linarith
      have hdiv : (1 / 2 : ℝ) ≤ ((2 * (p : ℝ) + 1 - (p : ℝ)) / (2 * (p : ℝ) + 1)) :=
        (le_div_iff₀ h2p1_pos).mpr hmul
      have heq : (2 * (p : ℝ) + 1 - (p : ℝ)) / (2 * (p : ℝ) + 1) =
          1 + (p : ℝ) * (- 1 / (2 * (p : ℝ) + 1)) := by field_simp; ring
      linarith
    have h2 : (1 : ℝ) + (- 1 / (2 * (p : ℝ) + 1)) = 2 * (p : ℝ) / (2 * (p : ℝ) + 1) := by
      field_simp; ring
    rw [← h2]
    exact h1.trans hbern
  have hinv : ((2 * (p : ℝ) + 1) / (2 * (p : ℝ))) ^ p ≤ 2 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    rw [← inv_pow, inv_div] at h1
    linarith
  have hmono : (1 + 1 / (z : ℝ)) ^ p ≤ ((2 * (p : ℝ) + 1) / (2 * (p : ℝ))) ^ p := by
    refine pow_le_pow_left₀ (by positivity) ?_ p
    have h2pz : (2 * (p : ℝ)) ≤ (z : ℝ) := by exact_mod_cast hz
    have hdiv : 1 / (z : ℝ) ≤ 1 / (2 * (p : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) h2pz
    have hsum : (1 : ℝ) + 1 / (2 * (p : ℝ)) = (2 * (p : ℝ) + 1) / (2 * (p : ℝ)) := by
      field_simp
    linarith
  exact hmono.trans hinv

private lemma c_mul_pow_lt_two_pow_of_gt {c : ℝ} {p z : ℕ} (hp : 1 ≤ p)
    (hz : 2 * p * (Nat.ceil c + 2 * p + 2) < z) :
    c * (z : ℝ) ^ p < (2 : ℝ) ^ z := by
  set K : ℕ := Nat.ceil c + 2 * p + 2
  set z₀ : ℕ := 2 * p * K + 1
  have hK4 : 4 ≤ K := by omega
  have hbase : c * (z₀ : ℝ) ^ p < (2 : ℝ) ^ z₀ := by
    by_cases hc0 : c ≤ 0
    · have h1 : c * (z₀ : ℝ) ^ p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc0 (pow_nonneg (Nat.cast_nonneg _) _)
      have h2 : (0 : ℝ) < (2 : ℝ) ^ z₀ := by positivity
      exact lt_of_le_of_lt h1 h2
    · push Not at hc0
      have hcK : c ≤ (K : ℝ) :=
        (Nat.le_ceil c).trans (by exact_mod_cast (by omega : Nat.ceil c ≤ K))
      have hz₀K2 : z₀ ≤ K ^ 2 := by
        have h1 : 2 * p + 1 ≤ K := by omega
        calc
          z₀ = 2 * p * K + 1 := rfl
          _ ≤ 2 * p * K + K := by omega
          _ = (2 * p + 1) * K := by ring
          _ ≤ K * K := Nat.mul_le_mul_right K h1
          _ = K ^ 2 := by ring
      have hK2_pow : (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ K := by
        exact_mod_cast nat_sq_le_two_pow_of_four_le hK4
      have hcK2 : c ≤ (K : ℝ) ^ 2 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
        exact hcK.trans (by nlinarith)
      have hz₀_real : (z₀ : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hz₀K2
      have hp1 : p + 1 ≤ 2 * p := by omega
      have hK2_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
        nlinarith
      calc
        c * (z₀ : ℝ) ^ p ≤ (K : ℝ) ^ 2 * ((K : ℝ) ^ 2) ^ p := by
          gcongr
        _ = ((K : ℝ) ^ 2) ^ (p + 1) := by ring
        _ ≤ ((K : ℝ) ^ 2) ^ (2 * p) := pow_le_pow_right₀ hK2_ge1 hp1
        _ ≤ ((2 : ℝ) ^ K) ^ (2 * p) := pow_le_pow_left₀ (by positivity) hK2_pow _
        _ = (2 : ℝ) ^ (2 * p * K) := by rw [← pow_mul, mul_comm K (2 * p)]
        _ < (2 : ℝ) ^ (2 * p * K + 1) := by
          rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * p * K) by positivity]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = z₀ + m := ⟨z - z₀, by omega⟩
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    have hzm : 2 * p ≤ z₀ + m := by
      have h1 : 2 * p ≤ 2 * p * K := Nat.le_mul_of_pos_right (2 * p) (by omega)
      omega
    have hzm_pos : (0 : ℝ) < ((z₀ + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (((z₀ + m + 1 : ℕ) : ℝ)) ^ p ≤ 2 * (((z₀ + m : ℕ) : ℝ)) ^ p := by
      have hne : (((z₀ + m : ℕ) : ℝ)) ≠ 0 := hzm_pos.ne'
      have h1 : (((z₀ + m + 1 : ℕ) : ℝ)) = (((z₀ + m : ℕ) : ℝ)) *
          (1 + 1 / (((z₀ + m : ℕ) : ℝ))) := by
        rw [mul_add, mul_one, mul_one_div_cancel hne]
        push_cast
        ring
      rw [h1, mul_pow]
      have h2 := mul_le_mul_of_nonneg_left (one_add_inv_pow_le_two hp hzm)
        (pow_nonneg hzm_pos.le p)
      linarith
    have hlt_zm : 2 * p * K < z₀ + m := by omega
    have ih' := ih hlt_zm
    by_cases hc0 : c ≤ 0
    · have h1 : c * (((z₀ + m + 1 : ℕ) : ℝ)) ^ p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc0 (pow_nonneg (Nat.cast_nonneg _) _)
      exact lt_of_le_of_lt h1 (by positivity)
    · push Not at hc0
      calc
        c * (((z₀ + m + 1 : ℕ) : ℝ)) ^ p ≤ c * (2 * (((z₀ + m : ℕ) : ℝ)) ^ p) :=
          mul_le_mul_of_nonneg_left hstep hc0.le
        _ = 2 * (c * (((z₀ + m : ℕ) : ℝ)) ^ p) := by ring
        _ < 2 * (2 : ℝ) ^ (z₀ + m) := mul_lt_mul_of_pos_left ih' (by norm_num)
        _ = (2 : ℝ) ^ (z₀ + (m + 1)) := by rw [← add_assoc, pow_succ]; ring

private lemma vcDim_le_of_card_trace_le_rpow {α : Type*} [DecidableEq α]
    {P : Finset α} {𝒜 : Finset (Finset α)} {c d : ℝ}
    (hsub : 𝒜 ⊆ P.powerset)
    (htrace : ∀ U ⊆ P, U.Nonempty → (#(𝒜.trace U) : ℝ) ≤ c * (#U : ℝ) ^ d) :
    𝒜.vcDim ≤ vcDimBound c d := by
  by_cases h𝒜 : 𝒜.Nonempty
  · obtain ⟨S, hScard, hS⟩ := exists_shatters_card_eq_vcDim h𝒜
    rw [← hScard]
    by_contra hgt
    push Not at hgt
    have hSne : S.Nonempty := card_pos.mp (by omega)
    have hSP : S ⊆ P := fun x hx ↦ by
      obtain ⟨A, hA, hSA⟩ := hS.exists_inter_eq_singleton hx
      have hxA : x ∈ A := (mem_inter.mp (hSA ▸ mem_singleton_self x)).2
      exact mem_powerset.mp (hsub hA) hxA
    have htrace_eq : #(𝒜.trace S) = 2 ^ #S := shatters_iff_card_trace_eq.mp hS
    have htr := htrace S hSP hSne
    rw [htrace_eq] at htr
    set p : ℕ := max 1 (Nat.ceil d)
    have hp1 : 1 ≤ p := le_max_left 1 _
    have hdp : d ≤ (p : ℝ) :=
      (Nat.le_ceil d).trans (by exact_mod_cast (le_max_right 1 (Nat.ceil d)))
    have hS1 : (1 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast (card_pos.mpr hSne)
    have hrpow_le : (#S : ℝ) ^ d ≤ (#S : ℝ) ^ p := by
      calc
        (#S : ℝ) ^ d ≤ (#S : ℝ) ^ (p : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 hdp
        _ = (#S : ℝ) ^ p := Real.rpow_natCast _ p
    have h2le : (2 : ℝ) ^ (#S) ≤ c * (#S : ℝ) ^ p := by
      by_cases hc0 : c ≤ 0
      · have h1 : c * (#S : ℝ) ^ d ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have h2 : (0 : ℝ) < (2 : ℝ) ^ (#S) := by positivity
        have htr' : (2 : ℝ) ^ (#S) ≤ c * (#S : ℝ) ^ d := by exact_mod_cast htr
        linarith
      · push Not at hc0
        have htr' : (2 : ℝ) ^ (#S) ≤ c * (#S : ℝ) ^ d := by exact_mod_cast htr
        exact htr'.trans (mul_le_mul_of_nonneg_left hrpow_le hc0.le)
    have hlt := c_mul_pow_lt_two_pow_of_gt (c := c) (p := p) (z := #S) hp1 hgt
    linarith
  · rw [not_nonempty_iff_eq_empty] at h𝒜
    rw [h𝒜, vcDim_empty]
    exact Nat.zero_le _

private lemma rpow_neg_inv_le_sub {d : ℝ} (hd : 1 < d) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (- 1 / d) ≤
      (d / (d - 1)) * ((n : ℝ) ^ (1 - 1 / d) - ((n - 1 : ℕ) : ℝ) ^ (1 - 1 / d)) := by
  set α : ℝ := 1 - 1 / d
  have hd_pos : 0 < d := by linarith
  have hα_pos : 0 < α := by
    simp only [α, sub_pos, div_lt_one hd_pos]
    exact hd
  have hα_sub : α - 1 = - 1 / d := by simp only [α]; ring
  set x : ℝ := ((n - 1 : ℕ) : ℝ)
  have hx_nonneg : 0 ≤ x := Nat.cast_nonneg _
  have hn_eq : (n : ℝ) = x + 1 := by
    simp only [x]
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  let f : ℝ → ℝ := fun t ↦ t ^ α
  have hcont : ContinuousOn f (Set.Icc x (x + 1)) :=
    (continuous_iff_continuousAt.mpr fun t ↦
      continuousAt_id.rpow_const (Or.inr hα_pos.le)).continuousOn
  obtain ⟨ξ, hξ, hderiv_eq⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ α * t ^ (α - 1))
    (by linarith : x < x + 1) hcont
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hx_nonneg ht.1).ne'))
  have hξ_pos : 0 < ξ := lt_of_le_of_lt hx_nonneg hξ.1
  have hrpow_mono : (x + 1) ^ (α - 1) ≤ ξ ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le
      (hα_sub ▸ div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
  have hdiff_eq : (x + 1) ^ α - x ^ α = α * ξ ^ (α - 1) := by
    have h1 : (x + 1) - x = 1 := by ring
    dsimp only [f] at hderiv_eq
    rw [h1, div_one] at hderiv_eq
    exact hderiv_eq.symm
  have hineq : α * (x + 1) ^ (- 1 / d) ≤ (x + 1) ^ α - x ^ α := by
    rw [← hα_sub, hdiff_eq]
    exact mul_le_mul_of_nonneg_left hrpow_mono hα_pos.le
  have hinv_α : α⁻¹ = d / (d - 1) := by
    simp only [α]
    field_simp
  rw [hn_eq]
  calc
    (x + 1) ^ (- 1 / d) = α⁻¹ * (α * (x + 1) ^ (- 1 / d)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
    _ ≤ α⁻¹ * ((x + 1) ^ α - x ^ α) := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hα_pos.le)
    _ = (d / (d - 1)) * ((x + 1) ^ (1 - 1 / d) - x ^ (1 - 1 / d)) := by rw [hinv_α]

end Helpers

/-! ### 3. Fox–Pach–Sheffer–Suk–Zahl Zarankiewicz theorem -/

section ZarankiewiczVC

private lemma exists_low_degree_vertex_of_k_free
    {α β : Type*} [DecidableEq α]
    {P : Finset α} {Q Q' : Finset β} (hQ'Q : Q' ⊆ Q)
    {adj : α → β → Prop} [DecidableRel adj]
    {c d : ℝ} {k : ℕ} (hc : 0 < c) (hd : 1 < d) (hk : 1 ≤ k)
    (hP_pos : 1 ≤ #P)
    (htrace : ∀ U ⊆ P, U.Nonempty →
      (#((Q.image fun q ↦ P.filter fun p ↦ adj p q).trace U) : ℝ) ≤ c * (#U : ℝ) ^ d)
    (hfree : ∀ (f : Fin k ↪ P) (g : Fin k ↪ Q), ∃ i j, ¬ adj (f i).1 (g j).1)
    (hQ'_large : max (Nat.ceil (2 * (k : ℝ) *
      Finset.shallowPackingConstReal (vcDimBound c d) d c 1)) (2 * k) ≤ #Q') :
    ∃ q₀ ∈ Q', (#(P.filter fun p ↦ adj p q₀) : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ) *
        ((#P : ℝ) * ((2 * (k : ℝ) *
          Finset.shallowPackingConstReal (vcDimBound c d) d c 1) / (#Q' : ℝ)) ^ (1 / d)) := by
  classical
  let N : β → Finset α := fun q ↦ P.filter fun p ↦ adj p q
  set D : ℕ := vcDimBound c d
  set K₀ : ℝ := Finset.shallowPackingConstReal D d c 1
  set A : ℝ := 2 * (k : ℝ) * K₀
  set n : ℕ := #Q'
  set s : ℝ := (#P : ℝ) * (A / (n : ℝ)) ^ (1 / d)
  have hd_pos : 0 < d := by linarith
  have hK₀_ge1 : 1 ≤ K₀ := Finset.one_le_shallowPackingConstReal hd_pos.le hc.le le_rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hA_pos : 0 < A := by positivity
  have hn_ge_ceil : Nat.ceil A ≤ n := le_trans (le_max_left _ _) hQ'_large
  have hn_ge_2k : 2 * k ≤ n := le_trans (le_max_right _ _) hQ'_large
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_real_pos : (0 : ℝ) < (#P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hs_pos : 0 < s := by positivity
  have hs_le_P : s ≤ (#P : ℝ) := by
    have hAn_le1 : A / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.ceil_le.mp hn_ge_ceil)
    have hrpow_le1 : (A / (n : ℝ)) ^ (1 / d) ≤ 1 :=
      Real.rpow_le_one (by positivity) hAn_le1 (by positivity)
    calc
      s = (#P : ℝ) * (A / (n : ℝ)) ^ (1 / d) := rfl
      _ ≤ (#P : ℝ) * 1 := mul_le_mul_of_nonneg_left hrpow_le1 hP_real_pos.le
      _ = (#P : ℝ) := mul_one _
  -- Step 1: Bound the VC-dimension and trace growth of the `Q'`-neighborhood family.
  have hsub : ∀ q : Q', N q.1 ⊆ P := fun q ↦ filter_subset _ P
  have hvc_Q : (Q.image N).vcDim ≤ D := by
    refine vcDim_le_of_card_trace_le_rpow (fun A hA ↦ ?_) htrace
    obtain ⟨q, _, rfl⟩ := mem_image.mp hA
    exact mem_powerset.mpr (filter_subset _ P)
  have himg_sub : (univ.image fun q : Q' ↦ N q.1) ⊆ Q.image N := by
    intro B hB
    obtain ⟨q, _, rfl⟩ := mem_image.mp hB
    exact mem_image_of_mem N (hQ'Q q.2)
  have hvc : (univ.image fun q : Q' ↦ N q.1).vcDim ≤ D :=
    (vcDim_mono himg_sub).trans hvc_Q
  have htrace' : ∀ U ⊆ P,
      (#((univ.image fun q : Q' ↦ N q.1).trace U) : ℝ) ≤ c * (#U : ℝ) ^ d + 1 := by
    intro U hUP
    have htr_mono : #((univ.image fun q : Q' ↦ N q.1).trace U) ≤ #((Q.image N).trace U) :=
      card_le_card (trace_mono_left himg_sub U)
    by_cases hUne : U.Nonempty
    · have htr_U : (#((Q.image N).trace U) : ℝ) ≤ c * (#U : ℝ) ^ d := htrace U hUP hUne
      have htr_cast : (#((univ.image fun q : Q' ↦ N q.1).trace U) : ℝ) ≤
          (#((Q.image N).trace U) : ℝ) :=
        Nat.cast_le.mpr htr_mono
      linarith
    · rw [not_nonempty_iff_eq_empty] at hUne
      subst hUne
      have hsub_empty : (univ.image fun q : Q' ↦ N q.1).trace ∅ ⊆ {∅} := by
        simpa only [powerset_empty] using trace_subset_powerset (univ.image fun q : Q' ↦ N q.1) ∅
      have hle1 : #((univ.image fun q : Q' ↦ N q.1).trace ∅) ≤ 1 :=
        (card_le_card hsub_empty).trans_eq (card_singleton ∅)
      have hcast1 : (#((univ.image fun q : Q' ↦ N q.1).trace ∅) : ℝ) ≤ 1 := by
        exact_mod_cast hle1
      have hnonneg : 0 ≤ c * (#(∅ : Finset α) : ℝ) ^ d := by positivity
      linarith
  -- Step 2: Partition `Q'` into at most `n / (2 * k)` parts of `symmDiff`-diameter `≤ 2 * s`.
  obtain ⟨m, part, hm_bound, hpart_diam⟩ :=
    Finset.exists_partition_card_symmDiff_le_of_card_trace_le_rpow
      hsub hvc hd_pos.le hc.le le_rfl htrace' hs_pos hs_le_P
  have hm_mul_2k : m * (2 * k) ≤ n := by
    have hpow_d : ((#P : ℝ) / s) ^ d = (n : ℝ) / A := by
      rw [Real.div_rpow hP_real_pos.le hs_pos.le]
      simp only [s]
      rw [Real.mul_rpow hP_real_pos.le (by positivity),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have hP_pow_ne : (#P : ℝ) ^ d ≠ 0 := (Real.rpow_pos_of_pos hP_real_pos d).ne'
      field_simp
    have hm_le_real : (m : ℝ) ≤ (n : ℝ) / (2 * (k : ℝ)) := by
      calc
        (m : ℝ) ≤ K₀ * ((#P : ℝ) / s) ^ d := hm_bound
        _ = K₀ * ((n : ℝ) / A) := by rw [hpow_d]
        _ = (n : ℝ) / (2 * (k : ℝ)) := by simp only [A]; field_simp
    have hmul_real : (m : ℝ) * (2 * (k : ℝ)) ≤ (n : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hm_le_real
    exact_mod_cast hmul_real
  -- Step 3: Pigeonhole a fiber of size `≥ k` and pick `k` distinct vertices `q 0, ..., q (k - 1)`.
  have hex_fiber : ∃ i₀ : Fin m, k ≤ #(univ.filter fun q : Q' ↦ part q = i₀) := by
    have hQ'ne : Q'.Nonempty := card_pos.mp (by omega)
    obtain ⟨q_wit, hq_wit⟩ := hQ'ne
    have hm_pos : 1 ≤ m := Fin.pos_iff_nonempty.mpr ⟨part ⟨q_wit, hq_wit⟩⟩
    by_contra hlt_all
    push Not at hlt_all
    have hsum_eq : ∑ i : Fin m, #(univ.filter fun q : Q' ↦ part q = i) = n := by
      have hcard_sum := card_eq_sum_card_fiberwise (f := part) (s := (univ : Finset Q'))
        (t := (univ : Finset (Fin m))) (fun q _ ↦ mem_univ (part q))
      simpa [n] using hcard_sum.symm
    have hsum_le : ∑ i : Fin m, #(univ.filter fun q : Q' ↦ part q = i) ≤ m * (k - 1) := by
      calc
        ∑ i : Fin m, #(univ.filter fun q : Q' ↦ part q = i)
            ≤ #(univ : Finset (Fin m)) • (k - 1) :=
              sum_le_card_nsmul _ _ _ fun i _ ↦ Nat.le_pred_of_lt (hlt_all i)
        _ = m * (k - 1) := by simp [smul_eq_mul]
    have hlt_prod : m * (k - 1) < m * (2 * k) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
    omega
  obtain ⟨i₀, hi₀⟩ := hex_fiber
  obtain ⟨S_Q, hSQ_sub, hSQ_card⟩ := exists_subset_card_eq hi₀
  let eQ : Fin k ≃ S_Q := (Fintype.equivFinOfCardEq (by simp [hSQ_card])).symm
  let q : Fin k → β := fun j ↦ (eQ j).1.1
  have hq_inj : Function.Injective q := fun j₁ j₂ h ↦
    eQ.injective (Subtype.ext (Subtype.ext h))
  have hq_mem : ∀ j : Fin k, q j ∈ Q' := fun j ↦ (eQ j).1.2
  have hq_part : ∀ j : Fin k, part (eQ j).1 = i₀ := fun j ↦
    (mem_filter.mp (hSQ_sub (eQ j).2)).2
  let j₀ : Fin k := ⟨0, hk⟩
  let q₀ : β := q j₀
  have hq₀_mem : q₀ ∈ Q' := hq_mem j₀
  -- Step 4: Bound `#(N q₀)` via the common neighborhood `I` and pairwise symmetric differences.
  let I : Finset α := P.filter fun p ↦ ∀ j : Fin k, adj p (q j)
  have hI_lt : #I < k := by
    by_contra hkI
    push Not at hkI
    obtain ⟨S_P, hSP_sub, hSP_card⟩ := exists_subset_card_eq hkI
    let eP : Fin k ≃ S_P := (Fintype.equivFinOfCardEq (by simp [hSP_card])).symm
    let f : Fin k ↪ P :=
      { toFun := fun i ↦ ⟨(eP i).1, (mem_filter.mp (hSP_sub (eP i).2)).1⟩
        inj' := fun i₁ i₂ h ↦ eP.injective (Subtype.ext (Subtype.mk.inj h)) }
    let g : Fin k ↪ Q :=
      { toFun := fun j ↦ ⟨q j, hQ'Q (hq_mem j)⟩
        inj' := fun j₁ j₂ h ↦ hq_inj (Subtype.mk.inj h) }
    obtain ⟨i, j, hij⟩ := hfree f g
    exact hij ((mem_filter.mp (hSP_sub (eP i).2)).2 j)
  have hI_le : #I ≤ k - 1 := Nat.le_pred_of_lt hI_lt
  have hsdiff_sub : N q₀ \ I ⊆ (univ.erase j₀).biUnion fun j ↦ symmDiff (N q₀) (N (q j)) := by
    intro p hp
    rw [mem_sdiff] at hp
    have hpP : p ∈ P := (mem_filter.mp hp.1).1
    have hpq₀ : adj p q₀ := (mem_filter.mp hp.1).2
    have hnot_all : ¬ ∀ j : Fin k, adj p (q j) := fun h ↦
      hp.2 (mem_filter.mpr ⟨hpP, h⟩)
    push Not at hnot_all
    obtain ⟨j, hj⟩ := hnot_all
    have hj_ne : j ≠ j₀ := fun h ↦ hj (h ▸ hpq₀)
    refine mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj_ne, mem_univ j⟩, ?_⟩
    exact mem_symmDiff.mpr (Or.inl ⟨hp.1, fun hmem ↦ hj (mem_filter.mp hmem).2⟩)
  have hsdiff_le : (#(N q₀ \ I) : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) * s := by
    have hnat : #(N q₀ \ I) ≤ ∑ j ∈ univ.erase j₀, #(symmDiff (N q₀) (N (q j))) :=
      (card_le_card hsdiff_sub).trans card_biUnion_le
    have hreal : (#(N q₀ \ I) : ℝ) ≤ ∑ j ∈ univ.erase j₀, (#(symmDiff (N q₀) (N (q j))) : ℝ) := by
      exact_mod_cast hnat
    have hsum_le : ∑ j ∈ univ.erase j₀, (#(symmDiff (N q₀) (N (q j))) : ℝ) ≤
        ∑ _j ∈ univ.erase j₀, (2 * s) :=
      sum_le_sum fun j _ ↦ hpart_diam (eQ j₀).1 (eQ j).1 ((hq_part j₀).trans (hq_part j).symm)
    have hcard_erase : #(univ.erase j₀) = k - 1 := by
      rw [card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin]
    rw [sum_const, hcard_erase, nsmul_eq_mul] at hsum_le
    linarith
  have hNq₀_le : #(N q₀) ≤ #I + #(N q₀ \ I) :=
    (card_le_card_sdiff_add_card (s := N q₀) (t := I)).trans_eq (add_comm _ _)
  have hNq₀_real : (#(N q₀) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 2 * ((k - 1 : ℕ) : ℝ) * s := by
    have hsum_cast : (#(N q₀) : ℝ) ≤ (#I : ℝ) + (#(N q₀ \ I) : ℝ) := by exact_mod_cast hNq₀_le
    have hI_cast : (#I : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hI_le
    linarith
  exact ⟨q₀, hq₀_mem, hNq₀_real⟩

/-- **Fox–Pach–Sheffer–Suk–Zahl Zarankiewicz Theorem** (bipartite relation form):
let `P : Finset α` and `Q : Finset β` be finite vertex sets with a decidable adjacency relation
`adj : α → β → Prop` that is $K_{k, k}$-free (`1 ≤ k`), and suppose the neighborhood family
`ℱ₁ = {N(q) : q ∈ Q}` satisfies `#(ℱ₁.trace U) ≤ c * (#U) ^ d` for every nonempty subset
`U ⊆ P`, where `c > 0` and `d > 1`. Then
`#((P ×ˢ Q).filter fun e ↦ adj e.1 e.2) ≤
  zarankiewiczVCConst c d k * (#P * #Q ^ (1 - 1 / d) + #Q)`. -/
theorem card_edges_le_of_card_trace_le_rpow
    {α β : Type*} [DecidableEq α]
    {P : Finset α} {Q : Finset β} {adj : α → β → Prop} [DecidableRel adj]
    {c d : ℝ} {k : ℕ} (hc : 0 < c) (hd : 1 < d) (hk : 1 ≤ k)
    (htrace : ∀ U ⊆ P, U.Nonempty →
      (#((Q.image fun q ↦ P.filter fun p ↦ adj p q).trace U) : ℝ) ≤ c * (#U : ℝ) ^ d)
    (hfree : ∀ (f : Fin k ↪ P) (g : Fin k ↪ Q), ∃ i j, ¬ adj (f i).1 (g j).1) :
    (#((P ×ˢ Q).filter fun e ↦ adj e.1 e.2) : ℝ) ≤
      zarankiewiczVCConst c d k * ((#P : ℝ) * (#Q : ℝ) ^ (1 - 1 / d) + (#Q : ℝ)) := by
  classical
  let N : β → Finset α := fun q ↦ P.filter fun p ↦ adj p q
  have hedge_sum : #((P ×ˢ Q).filter fun e ↦ adj e.1 e.2) = ∑ q ∈ Q, #(N q) := by
    rw [card_filter, sum_product_right]
    exact sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
  rw [hedge_sum]
  set M : ℝ := zarankiewiczVCConst c d k
  have hM_pos : 0 < M := zarankiewiczVCConst_pos c d hk
  set D : ℕ := vcDimBound c d
  set K₀ : ℝ := Finset.shallowPackingConstReal D d c 1
  set A : ℝ := 2 * (k : ℝ) * K₀
  set N₀ : ℕ := max (Nat.ceil A) (2 * k)
  set C_edge : ℝ := 2 * ((k - 1 : ℕ) : ℝ) * A ^ (1 / d) * (d / (d - 1))
  have hd_pos : 0 < d := by linarith
  have hC_edge_le_M : C_edge ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hN₀_le_M : (N₀ : ℝ) ^ (1 / d) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hk_le_M : (k : ℝ) ≤ M := le_max_right _ _
  have hkm1_le_M : ((k - 1 : ℕ) : ℝ) ≤ M :=
    (by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ)).trans hk_le_M
  suffices hmain : ∀ n : ℕ, ∀ Q' : Finset β, #Q' = n → Q' ⊆ Q →
      (∑ q ∈ Q', (#(N q) : ℝ)) ≤ M * ((#P : ℝ) * (#Q' : ℝ) ^ (1 - 1 / d) + (#Q' : ℝ)) by
    simpa only [Nat.cast_sum] using hmain #Q Q rfl Subset.rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q' hQ'card hQ'Q
    by_cases hP0 : #P = 0
    · have hPemp : P = ∅ := card_eq_zero.mp hP0
      have hsum0 : (∑ q ∈ Q', (#(N q) : ℝ)) = 0 := by
        refine sum_eq_zero fun q _ ↦ ?_
        simp [N, hPemp]
      rw [hsum0]
      positivity
    · have hP_pos : 1 ≤ #P := Nat.pos_of_ne_zero hP0
      by_cases hn_le : n ≤ N₀
      -- Base case: `n ≤ N₀`.
      · by_cases hn0 : n = 0
        · have hQ'emp : Q' = ∅ := card_eq_zero.mp (hQ'card.trans hn0)
          rw [hQ'emp, sum_empty]
          positivity
        · have hn_pos_nat : 1 ≤ n := Nat.pos_of_ne_zero hn0
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
          have hsum_le : (∑ q ∈ Q', (#(N q) : ℝ)) ≤ (n : ℝ) * (#P : ℝ) := by
            have hnat : ∑ q ∈ Q', #(N q) ≤ n * #P := by
              calc
                ∑ q ∈ Q', #(N q) ≤ ∑ _q ∈ Q', #P :=
                  sum_le_sum fun q _ ↦ card_le_card (filter_subset _ P)
                _ = n * #P := by rw [sum_const, hQ'card, smul_eq_mul]
            exact_mod_cast hnat
          have hn_split : (n : ℝ) = (n : ℝ) ^ (1 / d) * (n : ℝ) ^ (1 - 1 / d) := by
            rw [← Real.rpow_add hn_pos]
            have hexp : (1 / d : ℝ) + (1 - 1 / d) = 1 := by ring
            rw [hexp, Real.rpow_one]
          have hn_rpow_le : (n : ℝ) ^ (1 / d) ≤ (N₀ : ℝ) ^ (1 / d) :=
            Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn_le) (by positivity)
          have hn_le_M : (n : ℝ) ^ (1 / d) ≤ M := hn_rpow_le.trans hN₀_le_M
          rw [hQ'card]
          have hprod_le : (n : ℝ) * (#P : ℝ) ≤ M * ((#P : ℝ) * (n : ℝ) ^ (1 - 1 / d)) := by
            have hprod_nn : 0 ≤ (#P : ℝ) * (n : ℝ) ^ (1 - 1 / d) :=
              mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            calc
              (n : ℝ) * (#P : ℝ)
                  = ((n : ℝ) ^ (1 / d) * (n : ℝ) ^ (1 - 1 / d)) * (#P : ℝ) := by
                    rw [← hn_split]
              _ = (n : ℝ) ^ (1 / d) * ((#P : ℝ) * (n : ℝ) ^ (1 - 1 / d)) := by ring
              _ ≤ M * ((#P : ℝ) * (n : ℝ) ^ (1 - 1 / d)) :=
                    mul_le_mul_of_nonneg_right hn_le_M hprod_nn
          have hadd_le : M * ((#P : ℝ) * (n : ℝ) ^ (1 - 1 / d)) ≤
              M * ((#P : ℝ) * (n : ℝ) ^ (1 - 1 / d) + (n : ℝ)) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact hsum_le.trans (hprod_le.trans hadd_le)
      -- Inductive step: `N₀ < n`; peel a low-degree vertex `q₀ ∈ Q'` and telescope via MVT.
      · push Not at hn_le
        have hn_ge_N₀ : N₀ ≤ #Q' := hQ'card ▸ hn_le.le
        have hn_pos_nat : 1 ≤ n := by omega
        obtain ⟨q₀, hq₀, hNq₀⟩ := exists_low_degree_vertex_of_k_free hQ'Q hc hd hk hP_pos
          htrace hfree hn_ge_N₀
        have hsub_erase : Q'.erase q₀ ⊆ Q := (erase_subset q₀ Q').trans hQ'Q
        have hcard_erase : #(Q'.erase q₀) = n - 1 := by
          rw [card_erase_of_mem hq₀, hQ'card]
        have hIH := ih (n - 1) (by omega) (Q'.erase q₀) hcard_erase hsub_erase
        have hsum_split : (∑ q ∈ Q', (#(N q) : ℝ)) =
            (#(N q₀) : ℝ) + ∑ q ∈ Q'.erase q₀, (#(N q) : ℝ) := by
          have hnat := (add_sum_erase Q' (fun q ↦ #(N q)) hq₀).symm
          exact_mod_cast hnat
        have hmvt := rpow_neg_inv_le_sub hd hn_pos_nat
        have hsub_nonneg : 0 ≤ (n : ℝ) ^ (1 - 1 / d) - ((n - 1 : ℕ) : ℝ) ^ (1 - 1 / d) := by
          have hexp_pos : (0 : ℝ) < 1 - 1 / d := by rw [sub_pos, div_lt_one hd_pos]; exact hd
          have hpred_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          linarith [Real.rpow_le_rpow (Nat.cast_nonneg _) hpred_le hexp_pos.le]
        have hA_nonneg : 0 ≤ A := by
          have hK₀_nn : 0 ≤ K₀ := Finset.shallowPackingConstReal_nonneg hc.le (by norm_num)
          positivity
        have hs_eq : (#P : ℝ) * (A / (#Q' : ℝ)) ^ (1 / d) =
            (#P : ℝ) * A ^ (1 / d) * (n : ℝ) ^ (- 1 / d) := by
          rw [hQ'card, Real.div_rpow hA_nonneg (Nat.cast_nonneg n),
            div_eq_mul_inv (A ^ (1 / d)), ← Real.rpow_neg (Nat.cast_nonneg n) (1 / d),
            show -(1 / d) = - 1 / d by ring]
          ring
        have hterm_edge : 2 * ((k - 1 : ℕ) : ℝ) * ((#P : ℝ) * (A / (#Q' : ℝ)) ^ (1 / d)) ≤
            M * (#P : ℝ) * ((n : ℝ) ^ (1 - 1 / d) - ((n - 1 : ℕ) : ℝ) ^ (1 - 1 / d)) := by
          calc
            2 * ((k - 1 : ℕ) : ℝ) * ((#P : ℝ) * (A / (#Q' : ℝ)) ^ (1 / d))
                = 2 * ((k - 1 : ℕ) : ℝ) * ((#P : ℝ) * A ^ (1 / d) * (n : ℝ) ^ (- 1 / d)) := by
                  rw [hs_eq]
            _ ≤ 2 * ((k - 1 : ℕ) : ℝ) * ((#P : ℝ) * A ^ (1 / d) *
                  ((d / (d - 1)) * ((n : ℝ) ^ (1 - 1 / d) - ((n - 1 : ℕ) : ℝ) ^ (1 - 1 / d)))) := by
                  gcongr
            _ = C_edge * (#P : ℝ) * ((n : ℝ) ^ (1 - 1 / d) - ((n - 1 : ℕ) : ℝ) ^ (1 - 1 / d)) := by
                  simp only [C_edge]; ring
            _ ≤ M * (#P : ℝ) * ((n : ℝ) ^ (1 - 1 / d) - ((n - 1 : ℕ) : ℝ) ^ (1 - 1 / d)) := by
                  gcongr
        have hn_sub_one : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub hn_pos_nat, Nat.cast_one]; ring
        have hterm_vtx : ((k - 1 : ℕ) : ℝ) ≤ M * ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) := by
          rw [hn_sub_one, mul_one]
          exact hkm1_le_M
        rw [hQ'card]
        rw [hcard_erase] at hIH
        linarith

/-- Existential-constant form of the **Fox–Pach–Sheffer–Suk–Zahl Zarankiewicz Theorem**:
for any `c > 0`, `d > 1`, and `k ≥ 1`, there exists `c₁ > 0` depending only on `(c, d, k)`
(uniform across all vertex types and universes) such that every $K_{k, k}$-free bipartite relation
with `#(ℱ₁.trace U) ≤ c * (#U) ^ d` for all nonempty `U ⊆ P` has at most
`c₁ * (#P * #Q ^ (1 - 1 / d) + #Q)` edges. -/
theorem exists_const_card_edges_le_of_card_trace_le_rpow
    {c d : ℝ} {k : ℕ} (hc : 0 < c) (hd : 1 < d) (hk : 1 ≤ k) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]
        (P : Finset α) (Q : Finset β) (adj : α → β → Prop) [DecidableRel adj],
        (∀ U ⊆ P, U.Nonempty →
          (#((Q.image fun q ↦ P.filter fun p ↦ adj p q).trace U) : ℝ) ≤ c * (#U : ℝ) ^ d) →
        (∀ (f : Fin k ↪ P) (g : Fin k ↪ Q), ∃ i j, ¬ adj (f i).1 (g j).1) →
        (#((P ×ˢ Q).filter fun e ↦ adj e.1 e.2) : ℝ) ≤
          c₁ * ((#P : ℝ) * (#Q : ℝ) ^ (1 - 1 / d) + (#Q : ℝ)) :=
  ⟨zarankiewiczVCConst c d k, zarankiewiczVCConst_pos c d hk,
    fun _ _ _ _ htrace hfree ↦ card_edges_le_of_card_trace_le_rpow hc hd hk htrace hfree⟩

/-- **Fox–Pach–Sheffer–Suk–Zahl Zarankiewicz Theorem** for `SimpleGraph (V ⊕ W)`:
if `G ≤ completeBipartiteGraph V W` is `(completeBipartiteGraph (Fin k) (Fin k)).Free` (`k ≥ 1`)
and the neighborhood family `ℱ₁ = {N_V(w) : w ∈ W}` satisfies `#(ℱ₁.trace U) ≤ c * (#U) ^ d`
for every nonempty `U ⊆ V` (`c > 0`, `d > 1`), then
`#G.edgeFinset ≤ zarankiewiczVCConst c d k * (|V| * |W| ^ (1 - 1 / d) + |W|)`. -/
theorem card_edgeFinset_le_of_card_trace_le_rpow
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    {c d : ℝ} {k : ℕ} (hc : 0 < c) (hd : 1 < d) (hk : 1 ≤ k)
    (hG : G ≤ completeBipartiteGraph V W)
    (htrace : ∀ U : Finset V, U.Nonempty →
      (#(((univ : Finset W).image fun w ↦ univ.filter fun v ↦ G.Adj (Sum.inl v)
        (Sum.inr w)).trace U) : ℝ) ≤
        c * (#U : ℝ) ^ d)
    (hfree : (completeBipartiteGraph (Fin k) (Fin k)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      zarankiewiczVCConst c d k *
        ((Fintype.card V : ℝ) * (Fintype.card W : ℝ) ^ (1 - 1 / d) + (Fintype.card W : ℝ)) := by
  classical
  let adj : V → W → Prop := fun v w ↦ G.Adj (Sum.inl v) (Sum.inr w)
  have htrace' : ∀ U ⊆ (univ : Finset V), U.Nonempty →
      (#(((univ : Finset W).image fun w ↦
        (univ : Finset V).filter fun v ↦ adj v w).trace U) : ℝ) ≤ c * (#U : ℝ) ^ d :=
    fun U _ hUne ↦ htrace U hUne
  have hfree' : ∀ (f : Fin k ↪ (univ : Finset V)) (g : Fin k ↪ (univ : Finset W)),
      ∃ i j, ¬ adj (f i).1 (g j).1 := by
    intro f g
    by_contra hall
    push Not at hall
    let left : Finset (V ⊕ W) := univ.image fun i ↦ Sum.inl (f i).1
    let right : Finset (V ⊕ W) := univ.image fun j ↦ Sum.inr (g j).1
    have hleft_card : #left = Fintype.card (Fin k) := by
      rw [card_image_of_injective _ (fun i₁ i₂ h ↦ f.injective (Subtype.ext (Sum.inl.inj h))),
        card_univ]
    have hright_card : #right = Fintype.card (Fin k) := by
      rw [card_image_of_injective _ (fun j₁ j₂ h ↦ g.injective (Subtype.ext (Sum.inr.inj h))),
        card_univ]
    have hcomp : G.IsCompleteBetween left right := by
      intro x hx y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      exact hall i j
    exact hfree ⟨Copy.completeBipartiteGraph left right hleft_card hright_card hcomp⟩
  have hedge_eq : #G.edgeFinset =
      #(((univ : Finset V) ×ˢ (univ : Finset W)).filter fun e ↦ adj e.1 e.2) := by
    have hsum_deg : #G.edgeFinset = ∑ w : W, G.degree (Sum.inr w) :=
      (sum_degree_inr_eq_card_edgeFinset hG).symm
    have hdeg_eq : ∀ w : W,
        G.degree (Sum.inr w) = #((univ : Finset V).filter fun v ↦ adj v w) := by
      intro w
      rw [← card_neighborFinset_eq_degree]
      have hnb : G.neighborFinset (Sum.inr w) =
          ((univ : Finset V).filter fun v ↦ adj v w).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x
        cases x with
        | inl v =>
          simp only [mem_neighborFinset, mem_map, mem_filter, mem_univ, true_and,
            Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, adj_comm, adj]
        | inr w' =>
          simp only [mem_neighborFinset, mem_map, mem_filter, mem_univ, true_and,
            Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
          intro hadj
          have hcomp := hG hadj
          simp [completeBipartiteGraph_adj] at hcomp
      rw [hnb, card_map]
    rw [hsum_deg, card_filter, sum_product_right]
    simp_rw [hdeg_eq, card_filter]
  have hbound := card_edges_le_of_card_trace_le_rpow hc hd hk htrace' hfree'
  simpa only [hedge_eq, card_univ] using hbound

end ZarankiewiczVC

/-! ### 4. Joint non-vacuity witness -/

section Witness

private theorem boundedVCZarankiewicz_c6_witness :
    #(((univ : Finset (Fin 3)) ×ˢ (univ : Finset (Fin 3))).filter
      fun e ↦ e.1 = e.2 ∨ e.1 = e.2 + 1) = 6 ∧
      (∀ U ⊆ (univ : Finset (Fin 3)), U.Nonempty →
        (#(((univ : Finset (Fin 3)).image fun q ↦
          (univ : Finset (Fin 3)).filter fun p ↦ p = q ∨ p = q + 1).trace U) : ℝ) ≤
            3 * (#U : ℝ) ^ (2 : ℝ)) ∧
      (∀ (f : Fin 2 ↪ (univ : Finset (Fin 3))) (g : Fin 2 ↪ (univ : Finset (Fin 3))),
        ∃ i j, ¬ ((f i).1 = (g j).1 ∨ (f i).1 = (g j).1 + 1)) ∧
      (#(((univ : Finset (Fin 3)) ×ˢ (univ : Finset (Fin 3))).filter
        fun e ↦ e.1 = e.2 ∨ e.1 = e.2 + 1) : ℝ) ≤
          zarankiewiczVCConst 3 2 2 *
            ((#(univ : Finset (Fin 3)) : ℝ) *
              (#(univ : Finset (Fin 3)) : ℝ) ^ (1 - 1 / (2 : ℝ)) +
              (#(univ : Finset (Fin 3)) : ℝ)) := by
  let P : Finset (Fin 3) := univ
  let Q : Finset (Fin 3) := univ
  let adj : Fin 3 → Fin 3 → Prop := fun p q ↦ p = q ∨ p = q + 1
  have hedge6 : #((P ×ˢ Q).filter fun e ↦ adj e.1 e.2) = 6 := by decide
  have htrace : ∀ U ⊆ P, U.Nonempty →
      (#((Q.image fun q ↦ P.filter fun p ↦ adj p q).trace U) : ℝ) ≤ 3 * (#U : ℝ) ^ (2 : ℝ) := by
    intro U _ hUne
    have hle_card : #((Q.image fun q ↦ P.filter fun p ↦ adj p q).trace U) ≤ 3 :=
      (card_trace_le_card _ U).trans (card_image_le.trans_eq (by simp [Q]))
    have h1U : 1 ≤ #U := card_pos.mpr hUne
    have hsq : 1 ≤ #U ^ 2 := Nat.one_le_pow 2 #U h1U
    have hnat : #((Q.image fun q ↦ P.filter fun p ↦ adj p q).trace U) ≤ 3 * #U ^ 2 :=
      hle_card.trans (Nat.le_trans (by decide : 3 ≤ 3 * 1) (Nat.mul_le_mul_left 3 hsq))
    have hreal : (#((Q.image fun q ↦ P.filter fun p ↦ adj p q).trace U) : ℝ) ≤
        ((3 * #U ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hreal
    simpa only [show ((#U : ℝ) ^ (2 : ℝ)) = (#U : ℝ) ^ (2 : ℕ) by norm_cast] using hreal
  have hfree : ∀ (f : Fin 2 ↪ P) (g : Fin 2 ↪ Q), ∃ i j, ¬ adj (f i).1 (g j).1 := by
    intro f g
    have hforall : ∀ a0 a1 b0 b1 : Fin 3, a0 ≠ a1 → b0 ≠ b1 →
        ¬ ((a0 = b0 ∨ a0 = b0 + 1) ∧ (a0 = b1 ∨ a0 = b1 + 1) ∧
           (a1 = b0 ∨ a1 = b0 + 1) ∧ (a1 = b1 ∨ a1 = b1 + 1)) := by
      decide
    by_contra hall
    push Not at hall
    have hf : (f 0).1 ≠ (f 1).1 := fun h ↦ absurd (Subtype.ext h) (f.injective.ne (by decide))
    have hg : (g 0).1 ≠ (g 1).1 := fun h ↦ absurd (Subtype.ext h) (g.injective.ne (by decide))
    exact hforall (f 0).1 (f 1).1 (g 0).1 (g 1).1 hf hg
      ⟨hall 0 0, hall 0 1, hall 1 0, hall 1 1⟩
  exact ⟨hedge6, htrace, hfree,
    card_edges_le_of_card_trace_le_rpow (by norm_num) (by norm_num) (by omega) htrace hfree⟩

/-- Existential joint witness for `card_edges_le_of_card_trace_le_rpow` at `c = 3`, `d = 2`,
and `k = 2` on subsets of `Fin 3` (verified by `boundedVCZarankiewicz_c6_witness` using the
`6`-cycle on `univ ×ˢ univ`). -/
theorem exists_boundedVCZarankiewicz_witness :
    ∃ (P Q : Finset (Fin 3)) (adj : Fin 3 → Fin 3 → Prop) (_ : DecidableRel adj),
      (∀ U ⊆ P, U.Nonempty →
        (#((Q.image fun q ↦ P.filter fun p ↦ adj p q).trace U) : ℝ) ≤ 3 * (#U : ℝ) ^ (2 : ℝ)) ∧
      (∀ (f : Fin 2 ↪ P) (g : Fin 2 ↪ Q), ∃ i j, ¬ adj (f i).1 (g j).1) ∧
      (#((P ×ˢ Q).filter fun e ↦ adj e.1 e.2) : ℝ) ≤
        zarankiewiczVCConst 3 2 2 * ((#P : ℝ) * (#Q : ℝ) ^ (1 - 1 / (2 : ℝ)) + (#Q : ℝ)) := by
  have ⟨_, htrace, hfree, hbound⟩ := boundedVCZarankiewicz_c6_witness
  exact ⟨univ, univ, fun p q ↦ p = q ∨ p = q + 1, inferInstance, htrace, hfree, hbound⟩

end Witness

end SimpleGraph
