module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import PaperLib.Combinatorics.SimpleGraph.Energy
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralTuran

/-!
# Induced Multipartite Stability and the Bollobás–Nikiforov Two-Eigenvalue Conjecture

Establishes the Nikiforov–Rousseau induced $r$-partite edge-stability theorem, the
Bollobás–Nikiforov spectral induced $r$-partite stability theorem, and the canonical statement and
unconditional special cases / sharpness boundary of the Bollobás–Nikiforov two-eigenvalue
conjecture:

1. **Nikiforov–Rousseau induced $r$-partite stability**: for $r \ge 2$,
   $0 < \beta \le 2^{-9} r^{-6}$, and any nonempty $K_{r+1}$-free graph $G$ with
   $|E(G)| \ge (\frac{r - 1}{2 r} - \beta) |V|^2$, there exists a nonempty vertex subset
   $U \subseteq V$ such that $G[U]$ is $r$-colorable, $|U| > (1 - 2 \beta^{1/3}) |V|$, and
   $\delta(G[U]) \ge (1 - \frac{1}{r} - 4 \beta^{1/3}) |V|$.
2. **Spectral induced $r$-partite stability**: for $r \ge 2$, $0 < \alpha \le 2^{-10} r^{-6}$,
   and any nonempty $K_{r+1}$-free graph $G$ with $\mu(G) \ge (1 - \frac{1}{r} - \alpha) |V|$,
   $G$ has at least $(\frac{r - 1}{2 r} - \alpha) |V|^2$ edges and contains a nonempty induced
   $r$-colorable subgraph $G[U]$ with $|U| > (1 - 3 \alpha^{1/3}) |V|$ and
   $\delta(G[U]) > (1 - \frac{1}{r} - 6 \alpha^{1/3}) |V|$, together with the exact $\alpha = 0$
   Turán rigidity case and the uniform $0 \le \alpha \le 2^{-10} r^{-6}$ non-strict theorem.
3. **Bollobás–Nikiforov two-eigenvalue conjecture**: canonical predicate
   `PaperLib.SimpleGraph.SatisfiesBollobasNikiforovBound` and global statement
   `PaperLib.SimpleGraph.BollobasNikiforovConjecture` ($r \ge 2$, $|V| \ge r + 1$), paired with
   exact equality on balanced complete equipartite graphs ($q \ge 2$), the $K_r$ boundary
   obstruction at $|V| = r$, and the unconditional proof for all bipartite graphs of order
   $|V| \ge 3$.

## Main definitions

* `PaperLib.SimpleGraph.SatisfiesBollobasNikiforovBound`: predicate asserting $|V| \ge 2$ and
  $\mu_1(G)^2 + \mu_2(G)^2 \le \frac{r - 1}{r} 2 |E(G)|$.
* `PaperLib.SimpleGraph.BollobasNikiforovConjecture`: the Bollobás–Nikiforov two-eigenvalue
  conjecture for all $r \ge 2$ and $K_{r+1}$-free graphs on $|V| \ge r + 1$ vertices.

## Main results

* `PaperLib.SimpleGraph.exists_induced_colorable_of_card_edgeFinset_ge`: Nikiforov–Rousseau
  induced $r$-partite stability theorem.
* `PaperLib.SimpleGraph.CliqueFree.card_edgeFinset_ge_of_adjSpectralRadius_ge`,
  `PaperLib.SimpleGraph.exists_induced_colorable_of_adjSpectralRadius_ge_pos`,
  `PaperLib.SimpleGraph.exists_induced_colorable_of_adjSpectralRadius_ge_zero`,
  `PaperLib.SimpleGraph.exists_induced_colorable_of_adjSpectralRadius_ge`: spectral-to-edge lower
  bound and Bollobás–Nikiforov spectral induced stability.
* `PaperLib.SimpleGraph.Iso.satisfiesBollobasNikiforovBound_iff`,
  `PaperLib.SimpleGraph.CliqueFree.satisfiesBollobasNikiforovBound_of_conjecture`,
  `PaperLib.SimpleGraph.satisfiesBollobasNikiforovBound_completeEquipartiteGraph`,
  `PaperLib.SimpleGraph.not_satisfiesBollobasNikiforovBound_completeEquipartiteGraph_one`,
  `PaperLib.SimpleGraph.IsBipartite.satisfiesBollobasNikiforovBound_two`: isomorphism invariance,
  universe-polymorphic instantiation, balanced Turán tightness, $K_r$ boundary obstruction, and
  the unconditional bipartite theorem.

## References

- Vladimir Nikiforov and Cecil C. Rousseau, *Large generalized books are $p$-good*, Journal of
  Combinatorial Theory, Series B (2004). DOI: 10.1016/j.jctb.2004.03.009.
- Béla Bollobás and Vladimir Nikiforov, *Cliques and the spectral radius*, Journal of
  Combinatorial Theory, Series B (2007). DOI: 10.1016/j.jctb.2006.12.002.
- Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998.
  DOI: 10.1007/978-1-4612-0619-4.
-/

public section

open Finset _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Induced Subgraph Degree, Edge Peeling, and Turán Remainder Helpers -/

section InducedHelpers

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  calc (x ^ (1 / 3 : ℝ)) ^ 3
      = (x ^ (1 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ = x ^ ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) := (Real.rpow_mul hx _ _).symm
    _ = x ^ (1 : ℝ) := by norm_num
    _ = x := Real.rpow_one x

private lemma beta_cube_root_le {r : ℕ} {β : ℝ} (hβ_nn : 0 ≤ β)
    (hβ_le : β ≤ (2 : ℝ) ^ (-9 : ℝ) * (r : ℝ) ^ (-6 : ℝ)) :
    β ^ (1 / 3 : ℝ) ≤ 1 / (8 * (r : ℝ) ^ 2) := by
  have h29 : (2 : ℝ) ^ (-9 : ℝ) = 1 / 512 := by
    rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    norm_num
  have hr6 : (r : ℝ) ^ (-6 : ℝ) = ((r : ℝ) ^ 6)⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg r),
      Real.rpow_natCast]
  have hcube : (β ^ (1 / 3 : ℝ)) ^ 3 ≤ (1 / (8 * (r : ℝ) ^ 2)) ^ 3 := by
    rw [rpow_one_third_cube hβ_nn]
    calc β ≤ (2 : ℝ) ^ (-9 : ℝ) * (r : ℝ) ^ (-6 : ℝ) := hβ_le
      _ = (1 / 512) * ((r : ℝ) ^ 6)⁻¹ := by rw [h29, hr6]
      _ = (1 / (8 * (r : ℝ) ^ 2)) ^ 3 := by ring
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hβ_nn _) (by positivity) (by decide : 3 ≠ 0)).mp
    hcube

private lemma degree_induce_finset_eq {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (u : (W : Set V)) :
    (G.induce (W : Set V)).degree u = #(W.filter (G.Adj u.1)) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr
      ⟨x.2, ((G.induce (W : Set V)).mem_neighborFinset u x).mp hx⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyW, hadj⟩
    exact ⟨⟨y, hyW⟩, ((G.induce (W : Set V)).mem_neighborFinset u ⟨y, hyW⟩).mpr hadj, rfl⟩

private lemma two_mul_card_edgeFinset_induce {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    2 * #(G.induce (W : Set V)).edgeFinset = ∑ u ∈ W, #(W.filter (G.Adj u)) := by
  classical
  rw [← (G.induce (W : Set V)).sum_degrees_eq_twice_card_edges]
  simp_rw [degree_induce_finset_eq]
  refine Finset.sum_bij (fun (x : (W : Set V)) _ ↦ x.1) (fun x _ ↦ x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma card_edgeFinset_induce_univ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset = #G.edgeFinset := by
  classical
  apply Nat.mul_left_cancel zero_lt_two
  rw [two_mul_card_edgeFinset_induce, ← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

private lemma card_edgeFinset_induce_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Finset V} {v : V} (hv : v ∈ W) :
    #(G.induce (W : Set V)).edgeFinset =
      #(W.filter (G.Adj v)) + #(G.induce ((W.erase v : Finset V) : Set V)).edgeFinset := by
  apply Nat.mul_left_cancel zero_lt_two
  rw [mul_add, two_mul_card_edgeFinset_induce, two_mul_card_edgeFinset_induce,
    ← Finset.add_sum_erase _ _ hv]
  have hstep : ∀ u ∈ W.erase v,
      #(W.filter (G.Adj u)) = (if G.Adj v u then 1 else 0) + #((W.erase v).filter (G.Adj u)) := by
    intro u _
    conv_lhs => rw [← Finset.insert_erase hv, Finset.filter_insert]
    by_cases huv : G.Adj u v
    · have hvu : G.Adj v u := huv.symm
      simp only [huv, hvu, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp), add_comm]
    · have hnvu : ¬ G.Adj v u := fun h ↦ huv h.symm
      simp only [huv, hnvu, ↓reduceIte, zero_add]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.card_filter]
  have hfilt : (W.erase v).filter (G.Adj v) = W.filter (G.Adj v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hw⟩, ha⟩ ↦ ⟨hw, ha⟩, fun ⟨hw, ha⟩ ↦ ⟨⟨(G.ne_of_adj ha).symm, hw⟩, ha⟩⟩
  rw [hfilt]
  ring

private lemma cliqueFree_induce {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (hcf : G.CliqueFree m) (s : Set V) :
    (G.induce s).CliqueFree m := by
  classical
  intro t ht
  have hmap : G.IsNClique m (t.map (Function.Embedding.subtype (· ∈ s))) := by
    refine ⟨?_, by simp [ht.2]⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
    exact ht.1 hx₀ hy₀ (Subtype.coe_ne_coe.mp hxy)
  exact hcf _ hmap

private lemma card_edgeFinset_induce_le_real {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r)
    (hcf : G.CliqueFree (r + 1)) (W : Finset V) :
    (#(G.induce (W : Set V)).edgeFinset : ℝ) ≤
      (((r : ℝ) - 1) / (2 * r)) * (#W : ℝ) ^ 2 := by
  have h1 : #(G.induce (W : Set V)).edgeFinset ≤ turanNumber #W r := by
    simpa [Fintype.card_coe] using (cliqueFree_induce G hcf (W : Set V)).card_edgeFinset_le
  have h2 := card_edgeFinset_turanGraph_le_real #W r hr
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have heq : (1 - 1 / (r : ℝ)) * ((#W : ℝ) ^ 2 / 2) =
      (((r : ℝ) - 1) / (2 * r)) * (#W : ℝ) ^ 2 := by field_simp
  exact (Nat.cast_le.mpr h1).trans (heq ▸ h2)

private lemma turan_exact_of_edge_gap_lt_quarter {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1))
    (hgap : (((r : ℝ) - 1) / (2 * r)) * (Fintype.card V : ℝ) ^ 2 - 1 / 4 <
      (#G.edgeFinset : ℝ)) :
    r ∣ Fintype.card V ∧
      (#G.edgeFinset : ℝ) = (((r : ℝ) - 1) / (2 * r)) * (Fintype.card V : ℝ) ^ 2 ∧
      ∀ v : V, (G.degree v : ℝ) = (((r : ℝ) - 1) / r) * (Fintype.card V : ℝ) := by
  classical
  let n := Fintype.card V
  have hr_pos : 0 < r := by omega
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hr_ne : (r : ℝ) ≠ 0 := hr_real.ne'
  have ht_le_real : ((turanGraph n r).edgeFinset.card : ℝ) ≤
      (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 := by
    have h := card_edgeFinset_turanGraph_le_real n r hr_pos
    have heq : (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) =
        (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 := by field_simp
    exact heq ▸ h
  have hedge_eq_turan : #G.edgeFinset = (turanGraph n r).edgeFinset.card := by
    have hle : #G.edgeFinset ≤ (turanGraph n r).edgeFinset.card := hcf.card_edgeFinset_le
    by_contra hne
    have hlt : (#G.edgeFinset : ℝ) + 1 ≤ ((turanGraph n r).edgeFinset.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle hne)
    linarith
  -- Compute the exact Turán remainder `2 * r * (((r - 1)/(2r)) * n^2 - e(T_{n,r})) = s * (r - s)`:
  set s := n % r
  set q := n / r
  have hs_le_n : s ≤ n := Nat.mod_le n r
  have hs2_le_n2 : s ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs_le_n 2
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self (r : ℤ)
  have h_dvd_int : (2 * (r : ℤ)) ∣ ((n : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((r : ℤ) - 1) := by
    refine ⟨q * s * ((r : ℤ) - 1) + q ^ 2 * k, ?_⟩
    have hnq : (n : ℤ) = (r : ℤ) * q + s := by exact_mod_cast (Nat.div_add_mod n r).symm
    rw [hnq]
    linear_combination (q : ℤ) ^ 2 * (r : ℤ) * hk
  have h_dvd : 2 * r ∣ (n ^ 2 - s ^ 2) * (r - 1) := by
    apply Int.ofNat_dvd.mp
    have hr1 : 1 ≤ r := hr_pos
    push_cast [hs2_le_n2, hr1]
    exact h_dvd_int
  have h_choose : 2 * s.choose 2 = s * (s - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
  have h_card_nat :
      2 * r * (turanGraph n r).edgeFinset.card =
        (n ^ 2 - s ^ 2) * (r - 1) + r * (s * (s - 1)) := by
    change 2 * r * turanNumber n r = _
    rw [turanNumber_eq, mul_add, Nat.mul_div_cancel' h_dvd,
      show 2 * r * s.choose 2 = r * (2 * s.choose 2) by ring, h_choose]
  have h_pred_cast : ((s * (s - 1) : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
    cases s with | zero => simp | succ _ => simp
  have h_diff : 2 * (r : ℝ) * ((((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 - (#G.edgeFinset : ℝ)) =
      (s : ℝ) * ((r : ℝ) - (s : ℝ)) := by
    have hr1 : 1 ≤ r := hr_pos
    have h1 : (((2 * r * (turanGraph n r).edgeFinset.card : ℕ)) : ℝ) =
        (((n ^ 2 - s ^ 2) * (r - 1) + r * (s * (s - 1)) : ℕ) : ℝ) :=
      congrArg Nat.cast h_card_nat
    push_cast [hs2_le_n2, hr1, h_pred_cast] at h1
    rw [hedge_eq_turan]
    have h2 : 2 * (r : ℝ) * ((((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2) =
        ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by field_simp
    linear_combination h2 - h1
  have hs_zero : s = 0 := by
    by_contra hs_ne
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast Nat.pos_of_ne_zero hs_ne
    have hs_ub : (s : ℝ) ≤ (r : ℝ) - 1 := by
      have : s + 1 ≤ r := Nat.mod_lt n hr_pos
      have hc : (s : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
      linarith
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hprod_lb : (r : ℝ) / 2 ≤ (s : ℝ) * ((r : ℝ) - (s : ℝ)) := by
      have hid : (s : ℝ) * ((r : ℝ) - (s : ℝ)) - ((r : ℝ) - 1) =
          ((s : ℝ) - 1) * ((r : ℝ) - 1 - (s : ℝ)) := by ring
      have hnn : 0 ≤ ((s : ℝ) - 1) * ((r : ℝ) - 1 - (s : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith [hid, hr2]
    have hlt_diff : 2 * (r : ℝ) *
        ((((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 - (#G.edgeFinset : ℝ)) < (r : ℝ) / 2 := by
      have hsub_lt : (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 - (#G.edgeFinset : ℝ) < 1 / 4 := by
        linarith
      have hmul := mul_lt_mul_of_pos_left hsub_lt (by positivity : (0 : ℝ) < 2 * r)
      linarith
    linarith
  have hdvd : r ∣ n := Nat.dvd_of_mod_eq_zero hs_zero
  have hedge_real : (#G.edgeFinset : ℝ) = (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 := by
    rw [hedge_eq_turan]
    have h := (card_edgeFinset_turanGraph_eq_iff_dvd n r hr_pos).mpr hdvd
    have heq : (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ 2 / 2) =
        (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 := by field_simp
    exact heq ▸ h
  obtain ⟨m, hm⟩ := id hdvd
  have hm_pos : 1 ≤ m := by
    have hn_pos : 0 < n := Fintype.card_pos
    rcases m with _ | m
    · exfalso; simp [hm] at hn_pos
    · omega
  let d₀ : ℕ := (r - 1) * m
  have hd₀_real : (d₀ : ℝ) = (((r : ℝ) - 1) / r) * (n : ℝ) := by
    have hr1 : 1 ≤ r := hr_pos
    have hn_real : (n : ℝ) = (r : ℝ) * m := by exact_mod_cast hm
    dsimp [d₀]; push_cast [hr1]; rw [hn_real]; field_simp
  have hdeg_ge : ∀ v : V, d₀ ≤ G.degree v := by
    intro v
    by_contra hlt
    have hdeg_le : (G.degree v : ℝ) ≤ (d₀ : ℝ) - 1 := by
      have : G.degree v + 1 ≤ d₀ := Nat.lt_iff_add_one_le.mp (not_le.mp hlt)
      have hc : ((G.degree v : ℝ) + 1) ≤ (d₀ : ℝ) := by exact_mod_cast this
      linarith
    have herase := card_edgeFinset_induce_erase G (Finset.mem_univ v)
    rw [card_edgeFinset_induce_univ] at herase
    have hfilt_deg : #((Finset.univ : Finset V).filter (G.Adj v)) = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt_deg] at herase
    have hcard_er : (#(Finset.univ.erase v : Finset V) : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have hn1 : 1 ≤ n := Fintype.card_pos
      exact_mod_cast rfl
    have hrem_le := card_edgeFinset_induce_le_real G hr_pos hcf (Finset.univ.erase v)
    rw [hcard_er] at hrem_le
    have herase_r : (#G.edgeFinset : ℝ) =
        (G.degree v : ℝ) +
          (#(G.induce ((Finset.univ.erase v : Finset V) : Set V)).edgeFinset : ℝ) :=
      by exact_mod_cast herase
    have hsum_ub : (#G.edgeFinset : ℝ) ≤
        (((r : ℝ) - 1) / r) * (n : ℝ) - 1 + (((r : ℝ) - 1) / (2 * r)) * ((n : ℝ) - 1) ^ 2 := by
      linarith [hd₀_real]
    have hid : (((r : ℝ) - 1) / r) * (n : ℝ) - 1 +
          (((r : ℝ) - 1) / (2 * r)) * ((n : ℝ) - 1) ^ 2 =
        (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 - ((r : ℝ) + 1) / (2 * r) := by
      field_simp; ring
    have hpos_frac : 0 < ((r : ℝ) + 1) / (2 * r) := by positivity
    linarith [hsum_ub, hedge_real, hid]
  have hsum_deg : ∑ v : V, G.degree v = ∑ _v : V, d₀ := by
    have h1 : ((∑ v : V, G.degree v : ℕ) : ℝ) = ((∑ _v : V, d₀ : ℕ) : ℝ) := by
      rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      push_cast
      rw [hedge_real, hd₀_real]
      change 2 * ((((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2) =
        (n : ℝ) * ((((r : ℝ) - 1) / r) * (n : ℝ))
      field_simp
    exact Nat.cast_injective h1
  have hdeg_eq : ∀ v : V, G.degree v = d₀ := fun v ↦
    ((Finset.sum_eq_sum_iff_of_le fun u _ ↦ hdeg_ge u).mp hsum_deg.symm v (Finset.mem_univ v)).symm
  exact ⟨hdvd, hedge_real, fun v ↦ by rw [hdeg_eq v, hd₀_real]⟩

end InducedHelpers

/-! ### 2. Nikiforov–Rousseau Induced Multipartite Edge Stability -/

section NikiforovRousseau

private lemma peeled_sub_lt_floor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr_pos : 0 < r)
    (hcf : G.CliqueFree (r + 1)) {β γ : ℝ} (hβ_pos : 0 < β) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1 / (8 * (r : ℝ) ^ 3)) (hβ_eq_γ : β = (r : ℝ) ^ 3 * γ ^ 3)
    (hedges : (((r : ℝ) - 1) / (2 * r) - β) * (Fintype.card V : ℝ) ^ 2 ≤ #G.edgeFinset)
    {t₀ : ℕ} (ht₀_le : (t₀ : ℝ) ≤ γ * (Fintype.card V : ℝ))
    (ht₀_gt_half : γ * (Fintype.card V : ℝ) / 2 < (t₀ : ℝ))
    (hn_pos : (0 : ℝ) < Fintype.card V)
    {W : Finset V} (ht_le_t₀ : Fintype.card V - #W ≤ t₀)
    (hW_edge : (#G.edgeFinset : ℝ) ≤
      ((Fintype.card V - #W : ℕ) : ℝ) * (((r : ℝ) - 1) / r - γ) * (Fintype.card V : ℝ) +
        (#(G.induce (W : Set V)).edgeFinset : ℝ)) :
    Fintype.card V - #W < t₀ := by
  let n := Fintype.card V
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr_pos).ne'
  refine lt_of_le_of_ne ht_le_t₀ fun heq ↦ ?_
  have hrem_turan := card_edgeFinset_induce_le_real G hr_pos hcf W
  have hcard_W_r : (#W : ℝ) = (n : ℝ) - (t₀ : ℝ) := by
    have hsub : #W + (n - #W) = n := Nat.add_sub_of_le (Finset.card_le_univ W)
    rw [heq] at hsub
    have hc : (#W : ℝ) + (t₀ : ℝ) = (n : ℝ) := by exact_mod_cast hsub
    linarith
  rw [hcard_W_r] at hrem_turan
  have hineq : γ * (t₀ : ℝ) * (n : ℝ) - (((r : ℝ) - 1) / (2 * r)) * (t₀ : ℝ) ^ 2 ≤
      β * (n : ℝ) ^ 2 := by
    have hexp : (t₀ : ℝ) * (((r : ℝ) - 1) / r - γ) * (n : ℝ) +
          (((r : ℝ) - 1) / (2 * r)) * ((n : ℝ) - (t₀ : ℝ)) ^ 2 =
        (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 -
          (γ * (t₀ : ℝ) * (n : ℝ) - (((r : ℝ) - 1) / (2 * r)) * (t₀ : ℝ) ^ 2) := by
      field_simp; ring
    have hW_edge' : (#G.edgeFinset : ℝ) ≤
        (t₀ : ℝ) * (((r : ℝ) - 1) / r - γ) * (n : ℝ) +
          (#(G.induce (W : Set V)).edgeFinset : ℝ) := by simpa [heq] using hW_edge
    have hlhs : (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 - β * (n : ℝ) ^ 2 ≤
        (#G.edgeFinset : ℝ) := by linarith
    linarith [hlhs]
  have hcoef_half : (((r : ℝ) - 1) / (2 * r)) * (t₀ : ℝ) ^ 2 < (t₀ : ℝ) ^ 2 / 2 := by
    have ht₀_pos : (0 : ℝ) < t₀ := by linarith [mul_pos hγ_pos hn_pos]
    have hfrac : ((r : ℝ) - 1) / (2 * r) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [mul_lt_mul_of_pos_right hfrac (sq_pos_of_pos ht₀_pos)]
  have hquad_lb : γ ^ 2 * (n : ℝ) ^ 2 / 4 <
      γ * (t₀ : ℝ) * (n : ℝ) - (((r : ℝ) - 1) / (2 * r)) * (t₀ : ℝ) ^ 2 := by
    have h1 : (γ * (n : ℝ) / 2) * (γ * (n : ℝ) / 2) ≤
        (t₀ : ℝ) * (γ * (n : ℝ) - (t₀ : ℝ) / 2) := by nlinarith [ht₀_le, ht₀_gt_half]
    nlinarith [hcoef_half]
  have h2β : 2 * β * (n : ℝ) ^ 2 ≤ γ ^ 2 * (n : ℝ) ^ 2 / 4 := by
    rw [hβ_eq_γ]
    have h1 : 8 * (r : ℝ) ^ 3 * γ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hγ_le (by positivity : (0 : ℝ) ≤ 8 * (r : ℝ) ^ 3)
      have hsimp : 8 * (r : ℝ) ^ 3 * (1 / (8 * (r : ℝ) ^ 3)) = 1 := by field_simp
      linarith
    have h2 : 2 * ((r : ℝ) ^ 3 * γ ^ 3) * (n : ℝ) ^ 2 =
        (8 * (r : ℝ) ^ 3 * γ) * (γ ^ 2 * (n : ℝ) ^ 2 / 4) := by ring
    rw [h2]
    exact mul_le_of_le_one_left (by positivity) h1
  linarith [mul_pos hβ_pos (sq_pos_of_pos hn_pos)]

private lemma exists_peeled_finset_of_card_edgeFinset_ge {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) {β : ℝ}
    (hβ_pos : 0 < β) (hβ_le : β ≤ (2 : ℝ) ^ (-9 : ℝ) * (r : ℝ) ^ (-6 : ℝ))
    (hcf : G.CliqueFree (r + 1))
    (hedges : (((r : ℝ) - 1) / (2 * r) - β) * (Fintype.card V : ℝ) ^ 2 ≤ #G.edgeFinset) :
    let n := Fintype.card V
    let γ := β ^ (1 / 3 : ℝ) / (r : ℝ)
    ∃ W : Finset V,
      W.Nonempty ∧
      ((n - #W : ℕ) : ℝ) < γ * (n : ℝ) ∧
      ∀ u ∈ W, (((r : ℝ) - 1) / r - γ) * (n : ℝ) ≤ (#(W.filter (G.Adj u)) : ℝ) := by
  classical
  intro n γ
  have hr_pos : 0 < r := by omega
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hr_ne : (r : ℝ) ≠ 0 := hr_real.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  set b := β ^ (1 / 3 : ℝ)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hβ_pos _
  have hb_cube : b ^ 3 = β := rpow_one_third_cube hβ_pos.le
  have hb_le : b ≤ 1 / (8 * (r : ℝ) ^ 2) := beta_cube_root_le hβ_pos.le hβ_le
  have hγ_pos : 0 < γ := div_pos hb_pos hr_real
  have hγ_le : γ ≤ 1 / (8 * (r : ℝ) ^ 3) := by
    dsimp [γ]
    rw [div_le_iff₀ hr_real]
    calc b ≤ 1 / (8 * (r : ℝ) ^ 2) := hb_le
      _ = 1 / (8 * (r : ℝ) ^ 3) * (r : ℝ) := by field_simp
  have hβ_eq_γ : β = (r : ℝ) ^ 3 * γ ^ 3 := by
    calc β = b ^ 3 := hb_cube.symm
      _ = (β ^ (1 / 3 : ℝ)) ^ 3 := rfl
      _ = (r : ℝ) ^ 3 * γ ^ 3 := by dsimp [γ]; field_simp
  by_cases hγn : γ * (n : ℝ) ≤ 1
  · -- Small-deficit regime `γ n ≤ 1`: `β n^2 ≤ 1/8 < 1/4`, so `G` is already regular Turán!
    have hβn2 : β * (n : ℝ) ^ 2 ≤ 1 / 8 := by
      have hsq : (γ * (n : ℝ)) ^ 2 ≤ 1 := by nlinarith [mul_pos hγ_pos hn_pos]
      have h1 : β * (n : ℝ) ^ 2 = (r : ℝ) ^ 3 * γ * (γ * (n : ℝ)) ^ 2 := by
        rw [hβ_eq_γ]; ring
      have h2 : (r : ℝ) ^ 3 * γ ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left hγ_le (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 3)
        have hsimp : (r : ℝ) ^ 3 * (1 / (8 * (r : ℝ) ^ 3)) = 1 / 8 := by field_simp
        linarith
      rw [h1]
      nlinarith [mul_pos (by positivity : (0 : ℝ) < (r : ℝ) ^ 3) hγ_pos,
        sq_nonneg (γ * (n : ℝ))]
    have hgap : (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 - 1 / 4 < (#G.edgeFinset : ℝ) := by
      have : (((r : ℝ) - 1) / (2 * r) - β) * (n : ℝ) ^ 2 =
          (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 - β * (n : ℝ) ^ 2 := by ring
      linarith
    obtain ⟨_, _, hdeg_all⟩ := turan_exact_of_edge_gap_lt_quarter G hr hcf hgap
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_, ?_⟩
    · rw [Finset.card_univ, Nat.sub_self, Nat.cast_zero]
      exact mul_pos hγ_pos hn_pos
    · intro u _
      have hfilt : #((Finset.univ : Finset V).filter (G.Adj u)) = G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, hdeg_all u]
      nlinarith [mul_pos hγ_pos hn_pos]
  · -- Large regime `1 < γ n`: peel minimum-cardinality `W` satisfying the edge invariant!
    push Not at hγn
    let t₀ : ℕ := ⌊γ * (n : ℝ)⌋₊
    let P : Finset V → Prop := fun W ↦
      n - #W ≤ t₀ ∧
        (#G.edgeFinset : ℝ) ≤
          ((n - #W : ℕ) : ℝ) * (((r : ℝ) - 1) / r - γ) * (n : ℝ) +
            (#(G.induce (W : Set V)).edgeFinset : ℝ)
    classical
    let valid : Finset (Finset V) := Finset.univ.filter P
    have huniv_mem : (Finset.univ : Finset V) ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [n]
      · rw [card_edgeFinset_induce_univ]; simp [n]
    let cards : Finset ℕ := valid.image Finset.card
    have hcards_ne : cards.Nonempty := ⟨#Finset.univ, Finset.mem_image_of_mem _ huniv_mem⟩
    obtain ⟨W, hW_mem, hW_min_eq⟩ := Finset.mem_image.mp (Finset.min'_mem cards hcards_ne)
    rcases (Finset.mem_filter.mp hW_mem).2 with ⟨ht_le_t₀, hW_edge⟩
    have hW_min : ∀ W' : Finset V, P W' → #W ≤ #W' := fun W' hW' ↦ by
      rw [hW_min_eq]
      exact Finset.min'_le cards #W' (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW'⟩))
    have ht₀_le : (t₀ : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (mul_pos hγ_pos hn_pos).le
    have ht₀_gt_half : γ * (n : ℝ) / 2 < (t₀ : ℝ) := by
      have ht₀_ge1 : (1 : ℝ) ≤ (t₀ : ℝ) := by
        have : 1 ≤ t₀ := Nat.le_floor (by simpa using hγn.le)
        exact_mod_cast this
      have hlt1 : γ * (n : ℝ) < (⌊γ * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (γ * (n : ℝ))
      change γ * (n : ℝ) < (t₀ : ℝ) + 1 at hlt1
      linarith [ht₀_ge1, hlt1]
    have hγ_small : γ ≤ 1 / 64 := by
      have hr3 : (8 : ℝ) ≤ (r : ℝ) ^ 3 := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr
        nlinarith
      have : 1 / (8 * (r : ℝ) ^ 3) ≤ (1 / 64 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hW_card_le : #W ≤ n := Finset.card_le_univ W
    have ht_lt_t₀ : n - #W < t₀ :=
      peeled_sub_lt_floor G hr_pos hcf hβ_pos hγ_pos hγ_le hβ_eq_γ hedges ht₀_le ht₀_gt_half
        hn_pos ht_le_t₀ hW_edge
    have hW_ne : W.Nonempty := by
      apply Finset.card_pos.mp
      have ht_lt_n : ((n - #W : ℕ) : ℝ) < (n : ℝ) := by
        calc ((n - #W : ℕ) : ℝ) < (t₀ : ℝ) := Nat.cast_lt.mpr ht_lt_t₀
          _ ≤ γ * (n : ℝ) := ht₀_le
          _ ≤ (1 / 64) * (n : ℝ) := mul_le_mul_of_nonneg_right hγ_small hn_pos.le
          _ < (n : ℝ) := by linarith
      have : n - #W < n := Nat.cast_lt.mp ht_lt_n
      omega
    refine ⟨W, hW_ne, (Nat.cast_lt.mpr ht_lt_t₀).trans_le ht₀_le, ?_⟩
    intro u hu
    by_contra hlt_deg
    push Not at hlt_deg
    have herase := card_edgeFinset_induce_erase G hu
    have hcard_er : #(W.erase u) = #W - 1 := Finset.card_erase_of_mem hu
    have hsub_er : n - #(W.erase u) = (n - #W) + 1 := by
      have hW_pos : 1 ≤ #W := hW_ne.card_pos
      omega
    have hP_er : P (W.erase u) := by
      refine ⟨by omega, ?_⟩
      have her_r : (#(G.induce (W : Set V)).edgeFinset : ℝ) =
          (#(W.filter (G.Adj u)) : ℝ) +
            (#(G.induce ((W.erase u : Finset V) : Set V)).edgeFinset : ℝ) :=
        by exact_mod_cast herase
      rw [hsub_er]
      push_cast
      linarith
    have hmin_contra := hW_min (W.erase u) hP_er
    have : #W - 1 < #W := Nat.sub_lt hW_ne.card_pos zero_lt_one
    omega

private lemma exists_r_clique_of_peeled {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (8 * (r : ℝ) ^ 3)) {W : Finset V} (hW_ne : W.Nonempty)
    {δW : ℕ} (hδW_le_deg : ∀ u ∈ W, δW ≤ #(W.filter (G.Adj u)))
    (hδW_lb : (((r : ℝ) - 1) / r - γ) * (Fintype.card V : ℝ) ≤ (δW : ℝ)) :
    ∃ C : Finset V, C ⊆ W ∧ #C = r ∧ G.IsClique (C : Set V) := by
  classical
  let n := Fintype.card V
  let t : ℕ := n - #W
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hW_card_r : (#W : ℝ) = (n : ℝ) - (t : ℝ) := by
    have hc : (#W : ℝ) + (t : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (Finset.card_le_univ W)
    linarith
  have hδW_le_W : δW ≤ #W := by
    obtain ⟨u, hu⟩ := hW_ne
    exact (hδW_le_deg u hu).trans (Finset.card_filter_le W _)
  have hex_clique : ∀ k ≤ r, ∃ C : Finset V, C ⊆ W ∧ #C = k ∧ G.IsClique (C : Set V) := by
    intro k hk
    induction k with
    | zero => exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
    | succ k ih =>
      obtain ⟨C, hCW, hCk, hCcl⟩ := ih (by omega)
      let NC := W.filter fun u ↦ ∀ x ∈ C, G.Adj x u
      have hbad_sub : W \ NC ⊆ C.biUnion fun x ↦ W \ W.filter (G.Adj x) := by
        intro u hu
        rcases Finset.mem_sdiff.mp hu with ⟨huW, huNC⟩
        simp only [NC, Finset.mem_filter, huW, true_and, not_forall] at huNC
        obtain ⟨x, hxC, hnadj⟩ := huNC
        exact Finset.mem_biUnion.mpr ⟨x, hxC,
          Finset.mem_sdiff.mpr ⟨huW, by simp [huW, hnadj]⟩⟩
      have hbad_card : #(W \ NC) ≤ k * (#W - δW) := by
        calc #(W \ NC) ≤ #(C.biUnion fun x ↦ W \ W.filter (G.Adj x)) :=
              Finset.card_le_card hbad_sub
          _ ≤ ∑ x ∈ C, #(W \ W.filter (G.Adj x)) := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ C, (#W - δW) := by
              refine Finset.sum_le_sum fun x hxC ↦ ?_
              rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
              exact Nat.sub_le_sub_left (hδW_le_deg x (hCW hxC)) #W
          _ = k * (#W - δW) := by simp [hCk]
      have hbad_lt : #(W \ NC) < #W := by
        have hk_le : (k : ℝ) ≤ (r : ℝ) - 1 := by
          have hc : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hk
          linarith
        have h1 : ((#(W \ NC) : ℕ) : ℝ) ≤ ((r : ℝ) - 1) * ((#W : ℝ) - (δW : ℝ)) := by
          calc ((#(W \ NC) : ℕ) : ℝ) ≤ ((k * (#W - δW) : ℕ) : ℝ) := Nat.cast_le.mpr hbad_card
            _ = (k : ℝ) * ((#W : ℝ) - (δW : ℝ)) := by push_cast [hδW_le_W]; rfl
            _ ≤ ((r : ℝ) - 1) * ((#W : ℝ) - (δW : ℝ)) :=
                mul_le_mul_of_nonneg_right hk_le (sub_nonneg.mpr (Nat.cast_le.mpr hδW_le_W))
        have hstrict : ((r : ℝ) - 1) * ((#W : ℝ) - (δW : ℝ)) < (#W : ℝ) := by
          have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
          have hgap_r : 0 < (1 / (r : ℝ) - ((r : ℝ) - 1) * γ) * (n : ℝ) := by
            refine mul_pos ?_ hn_pos
            have hγ_lt : ((r : ℝ) - 1) * γ < 1 / (r : ℝ) := by
              calc ((r : ℝ) - 1) * γ < (r : ℝ) * (1 / (8 * (r : ℝ) ^ 3)) := by
                    nlinarith [hγ_pos, hγ_le]
                _ = 1 / (8 * (r : ℝ) ^ 2) := by field_simp
                _ < 1 / (r : ℝ) := by
                    rw [div_lt_div_iff₀ (by positivity) hr_real]; nlinarith
            linarith
          have hid : (#W : ℝ) -
                ((r : ℝ) - 1) * ((#W : ℝ) - (((r : ℝ) - 1) / r - γ) * (n : ℝ)) =
              (1 / (r : ℝ) - ((r : ℝ) - 1) * γ) * (n : ℝ) + ((r : ℝ) - 2) * (t : ℝ) := by
            rw [hW_card_r]; have : (r : ℝ) ≠ 0 := hr_real.ne'; field_simp; ring
          have ht_nn : (0 : ℝ) ≤ ((r : ℝ) - 2) * (t : ℝ) :=
            mul_nonneg (by linarith) (Nat.cast_nonneg t)
          nlinarith [hδW_lb]
        exact Nat.cast_lt.mp (h1.trans_lt hstrict)
      have hNC_ne : NC.Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        rw [he, Finset.sdiff_empty] at hbad_lt
        exact lt_irrefl #W hbad_lt
      obtain ⟨v, hv⟩ := hNC_ne
      rcases Finset.mem_filter.mp hv with ⟨hvW, hvC⟩
      have hv_notMem : v ∉ C := fun hv_in ↦ G.loopless.irrefl v (hvC v hv_in)
      refine ⟨insert v C, Finset.insert_subset_iff.mpr ⟨hvW, hCW⟩,
        by rw [Finset.card_insert_of_notMem hv_notMem, hCk], ?_⟩
      rw [Finset.coe_insert]
      exact hCcl.insert fun x hx _ ↦ (hvC x hx).symm
  exact hex_clique r le_rfl

private lemma colorable_filter_of_r_clique {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) {W C : Finset V}
    (hCr : #C = r) (hCcl : G.IsClique (C : Set V)) :
    (∀ u ∈ W, #(C.filter (G.Adj u)) ≤ r - 1) ∧
      (G.induce
        ((W.filter fun u ↦ #(C.filter (G.Adj u)) = r - 1 : Finset V) : Set V)).Colorable r := by
  classical
  have hC_deg_le : ∀ u ∈ W, #(C.filter (G.Adj u)) ≤ r - 1 := by
    intro u _
    have hle_r : #(C.filter (G.Adj u)) ≤ r := hCr ▸ Finset.card_filter_le C _
    have hlt_r : #(C.filter (G.Adj u)) < r := by
      refine lt_of_le_of_ne hle_r fun heq ↦ ?_
      have hall : C.filter (G.Adj u) = C :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [heq, hCr])
      have hadj_C : ∀ x ∈ C, G.Adj u x := fun x hx ↦
        (Finset.mem_filter.mp (hall ▸ hx)).2
      have hu_notMem : u ∉ C := fun huC ↦ G.loopless.irrefl u (hadj_C u huC)
      have hcl_succ : G.IsNClique (r + 1) (insert u C) :=
        ⟨by rw [Finset.coe_insert]; exact hCcl.insert fun x hx _ ↦ hadj_C x hx,
          by rw [Finset.card_insert_of_notMem hu_notMem, hCr]⟩
      exact hcf _ hcl_succ
    omega
  let U : Finset V := W.filter fun u ↦ #(C.filter (G.Adj u)) = r - 1
  let eC : Fin r ≃ (C : Set V) := Fintype.equivOfCardEq (by simp [hCr])
  have hex_miss : ∀ u : (U : Set V), ∃ i : Fin r, ¬ G.Adj u.1 (eC i).1 := by
    intro u
    by_contra hall
    push Not at hall
    have heqC : C.filter (G.Adj u.1) = C := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      simpa using hall (eC.symm ⟨x, hx⟩)
    have huU := (Finset.mem_filter.mp u.2).2
    rw [heqC, hCr] at huU
    omega
  refine ⟨hC_deg_le, ⟨Coloring.mk (fun u ↦ Classical.choose (hex_miss u)) ?_⟩⟩
  intro u w hadj heq_col
  set i := Classical.choose (hex_miss u)
  have hnu : ¬ G.Adj u.1 (eC i).1 := Classical.choose_spec (hex_miss u)
  have hnw : ¬ G.Adj w.1 (eC i).1 := heq_col ▸ Classical.choose_spec (hex_miss w)
  have hall_other : ∀ z : (U : Set V), ¬ G.Adj z.1 (eC i).1 →
      ∀ x ∈ C.erase (eC i).1, G.Adj z.1 x := by
    intro z hnz x hx
    rcases Finset.mem_erase.mp hx with ⟨hx_ne, hxC⟩
    by_contra hzx
    have hsub_sdiff : ({(eC i).1, x} : Finset V) ⊆ C \ C.filter (G.Adj z.1) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact Finset.mem_sdiff.mpr ⟨(eC i).2, by simp [hnz]⟩
      · rw [Finset.mem_singleton.mp hy1]
        exact Finset.mem_sdiff.mpr ⟨hxC, by simp [hzx]⟩
    have hcard2 : 2 ≤ #(C \ C.filter (G.Adj z.1)) := by
      calc 2 = #({(eC i).1, x} : Finset V) := (Finset.card_pair hx_ne.symm).symm
        _ ≤ _ := Finset.card_le_card hsub_sdiff
    have hzU := (Finset.mem_filter.mp z.2).2
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hzU, hCr] at hcard2
    omega
  have hu_oth := hall_other u hnu
  have hw_oth := hall_other w hnw
  have hadj_uw : G.Adj u.1 w.1 := hadj
  have huw_ne : u.1 ≠ w.1 := G.ne_of_adj hadj_uw
  have hw_not_er : w.1 ∉ C.erase (eC i).1 := fun hm ↦ G.loopless.irrefl w.1 (hw_oth w.1 hm)
  have hu_not_ins : u.1 ∉ insert w.1 (C.erase (eC i).1) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨huw_ne, fun hm ↦ G.loopless.irrefl u.1 (hu_oth u.1 hm)⟩
  have hcl_er : G.IsClique ((C.erase (eC i).1 : Finset V) : Set V) :=
    fun a ha b hb hab ↦ hCcl (Finset.erase_subset _ C ha) (Finset.erase_subset _ C hb) hab
  have hcl_w : G.IsClique ((insert w.1 (C.erase (eC i).1) : Finset V) : Set V) := by
    rw [Finset.coe_insert]; exact hcl_er.insert fun x hx _ ↦ hw_oth x hx
  have hcl_uw : G.IsClique ((insert u.1 (insert w.1 (C.erase (eC i).1)) : Finset V) : Set V) := by
    rw [Finset.coe_insert]
    refine hcl_w.insert fun x hx _ ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hxer
    · exact hadj_uw
    · exact hu_oth x hxer
  have hcard_uw : #(insert u.1 (insert w.1 (C.erase (eC i).1))) = r + 1 := by
    rw [Finset.card_insert_of_notMem hu_not_ins, Finset.card_insert_of_notMem hw_not_er,
      Finset.card_erase_of_mem (eC i).2, hCr]
    omega
  exact hcf _ ⟨hcl_uw, hcard_uw⟩

/-- **Nikiforov–Rousseau induced $r$-partite stability theorem**: for $r \ge 2$,
$0 < \beta \le 2^{-9} r^{-6}$, and any nonempty $K_{r+1}$-free finite simple graph $G$ with
$|E(G)| \ge (\frac{r - 1}{2 r} - \beta) |V|^2$, there exists a nonempty vertex subset
$U \subseteq V$ such that $G[U]$ is $r$-colorable, $|U| > (1 - 2 \beta^{1/3}) |V|$, and
$\delta(G[U]) \ge (1 - \frac{1}{r} - 4 \beta^{1/3}) |V|$ (indeed strictly
$> (1 - \frac{1}{r} - 4 \beta^{1/3}) |V|$). -/
theorem exists_induced_colorable_of_card_edgeFinset_ge {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) {β : ℝ} (hβ_pos : 0 < β)
    (hβ_le : β ≤ (2 : ℝ) ^ (-9 : ℝ) * (r : ℝ) ^ (-6 : ℝ)) (hcf : G.CliqueFree (r + 1))
    (hedges : (((r : ℝ) - 1) / (2 * r) - β) * (Fintype.card V : ℝ) ^ 2 ≤ #G.edgeFinset) :
    ∃ U : Finset V,
      U.Nonempty ∧
      (G.induce (U : Set V)).Colorable r ∧
      (1 - 2 * β ^ (1 / 3 : ℝ)) * (Fintype.card V : ℝ) < #U ∧
      (1 - 1 / (r : ℝ) - 4 * β ^ (1 / 3 : ℝ)) * (Fintype.card V : ℝ) ≤
        ((G.induce (U : Set V)).minDegree : ℝ) := by
  classical
  let n := Fintype.card V
  set b := β ^ (1 / 3 : ℝ)
  let γ := b / (r : ℝ)
  have hr_pos : 0 < r := by omega
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hβ_pos _
  have hb_le : b ≤ 1 / (8 * (r : ℝ) ^ 2) := beta_cube_root_le hβ_pos.le hβ_le
  have hγ_pos : 0 < γ := div_pos hb_pos hr_real
  have hγ_le : γ ≤ 1 / (8 * (r : ℝ) ^ 3) := by
    dsimp [γ]; rw [div_le_iff₀ hr_real]
    calc b ≤ 1 / (8 * (r : ℝ) ^ 2) := hb_le
      _ = 1 / (8 * (r : ℝ) ^ 3) * (r : ℝ) := by field_simp
  obtain ⟨W, hW_ne, _, hW_deg⟩ :=
    exists_peeled_finset_of_card_edgeFinset_ge G hr hβ_pos hβ_le hcf hedges
  let t : ℕ := n - #W
  have ht_add : #W + t = n := Nat.add_sub_of_le (Finset.card_le_univ W)
  have hW_card_r : (#W : ℝ) = (n : ℝ) - (t : ℝ) := by
    have hc : (#W : ℝ) + (t : ℝ) = (n : ℝ) := by exact_mod_cast ht_add
    linarith
  have hne_W_sub : Nonempty (W : Set V) := hW_ne.to_subtype
  let δW : ℕ := (G.induce (W : Set V)).minDegree
  have hδW_le_deg : ∀ u ∈ W, δW ≤ #(W.filter (G.Adj u)) := fun u hu ↦ by
    rw [← degree_induce_finset_eq G W ⟨u, hu⟩]
    exact (G.induce (W : Set V)).minDegree_le_degree ⟨u, hu⟩
  have hδW_lb : (((r : ℝ) - 1) / r - γ) * (n : ℝ) ≤ (δW : ℝ) := by
    obtain ⟨u₀, hu₀⟩ := (G.induce (W : Set V)).exists_minimal_degree_vertex
    rw [show δW = (G.induce (W : Set V)).degree u₀ from hu₀, degree_induce_finset_eq]
    exact hW_deg u₀.1 u₀.2
  obtain ⟨C, hCW, hCr, hCcl⟩ :=
    exists_r_clique_of_peeled G hr hγ_pos hγ_le hW_ne hδW_le_deg hδW_lb
  obtain ⟨hC_deg_le, hcol_U⟩ := colorable_filter_of_r_clique G hr hcf (W := W) hCr hCcl
  let U : Finset V := W.filter fun u ↦ #(C.filter (G.Adj u)) = r - 1
  have hUW : U ⊆ W := Finset.filter_subset _ W
  have hcross_eq : ∑ x ∈ C, #(W.filter (G.Adj x)) = ∑ u ∈ W, #(C.filter (G.Adj u)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp [G.adj_comm]
  have hcross_lb : r * δW ≤ ∑ x ∈ C, #(W.filter (G.Adj x)) := by
    calc r * δW = ∑ _x ∈ C, δW := by simp [hCr]
      _ ≤ ∑ x ∈ C, #(W.filter (G.Adj x)) := Finset.sum_le_sum fun x hx ↦ hδW_le_deg x (hCW hx)
  have hcross_ub : ∑ u ∈ W, #(C.filter (G.Adj u)) + #(W \ U) ≤ #W * (r - 1) := by
    rw [← Finset.sum_sdiff hUW]
    have h1 : ∑ u ∈ U, #(C.filter (G.Adj u)) = #U * (r - 1) := by
      calc ∑ u ∈ U, #(C.filter (G.Adj u)) = ∑ _u ∈ U, (r - 1) :=
            Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2
        _ = #U * (r - 1) := by simp
    have h2 : ∑ u ∈ W \ U, #(C.filter (G.Adj u)) ≤ #(W \ U) * (r - 2) := by
      calc ∑ u ∈ W \ U, #(C.filter (G.Adj u)) ≤ ∑ _u ∈ W \ U, (r - 2) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            rcases Finset.mem_sdiff.mp hu with ⟨huW, huU⟩
            have hle1 := hC_deg_le u huW
            have hne1 : #(C.filter (G.Adj u)) ≠ r - 1 := fun he ↦
              huU (Finset.mem_filter.mpr ⟨huW, he⟩)
            omega
        _ = #(W \ U) * (r - 2) := by simp
    have hpart_W : #(W \ U) + #U = #W := Finset.card_sdiff_add_card_eq_card hUW
    have hr_sub : (r - 2) + 1 = r - 1 := by omega
    calc (∑ u ∈ W \ U, #(C.filter (G.Adj u)) + ∑ u ∈ U, #(C.filter (G.Adj u))) + #(W \ U)
        ≤ (#(W \ U) * (r - 2) + #U * (r - 1)) + #(W \ U) * 1 := by linarith
      _ = #(W \ U) * ((r - 2) + 1) + #U * (r - 1) := by ring
      _ = #W * (r - 1) := by rw [hr_sub, ← add_mul, hpart_W]
  have hsdiff_nat : r * δW + #(W \ U) ≤ #W * (r - 1) := by linarith
  have hsdiff_ub : (#(W \ U) : ℝ) ≤ (r : ℝ) * γ * (n : ℝ) - ((r : ℝ) - 1) * (t : ℝ) := by
    have hr1 : 1 ≤ r := hr_pos
    have hc : ((r * δW + #(W \ U) : ℕ) : ℝ) ≤ ((#W * (r - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsdiff_nat
    push_cast [hr1] at hc
    have hlin : ((r : ℝ) - 1) * (#W : ℝ) - (r : ℝ) * ((((r : ℝ) - 1) / r - γ) * (n : ℝ)) =
        (r : ℝ) * γ * (n : ℝ) - ((r : ℝ) - 1) * (t : ℝ) := by
      rw [hW_card_r]; have : (r : ℝ) ≠ 0 := hr_real.ne'; field_simp; ring
    have hmul_δ : (r : ℝ) * ((((r : ℝ) - 1) / r - γ) * (n : ℝ)) ≤ (r : ℝ) * (δW : ℝ) :=
      mul_le_mul_of_nonneg_left hδW_lb hr_real.le
    linarith
  have hU_card_lb : (1 - b) * (n : ℝ) ≤ (#U : ℝ) := by
    have hpart_W : #(W \ U) + #U = #W := Finset.card_sdiff_add_card_eq_card hUW
    have hpart_r : (#(W \ U) : ℝ) + (#U : ℝ) = (n : ℝ) - (t : ℝ) := by
      have hc : (#(W \ U) : ℝ) + (#U : ℝ) = (#W : ℝ) := by exact_mod_cast hpart_W
      linarith [hW_card_r]
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hrγn : (r : ℝ) * γ * (n : ℝ) = b * (n : ℝ) := by
      dsimp [γ]; have : (r : ℝ) ≠ 0 := hr_real.ne'; field_simp
    have ht_nn : (0 : ℝ) ≤ ((r : ℝ) - 2) * (t : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg t)
    linarith [hsdiff_ub, hpart_r, hrγn, ht_nn]
  have hU_card_strict : (1 - 2 * b) * (n : ℝ) < (#U : ℝ) := by
    nlinarith [mul_pos hb_pos hn_pos, hU_card_lb]
  have hU_ne : U.Nonempty := by
    apply Finset.card_pos.mp
    have hb_small : b ≤ 1 / 32 := by
      have : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr
        nlinarith
      have : 1 / (8 * (r : ℝ) ^ 2) ≤ (1 / 32 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hpos_U : (0 : ℝ) < (#U : ℝ) := by nlinarith [hn_pos, hb_small, hU_card_strict]
    exact Nat.cast_pos.mp hpos_U
  have hne_U_sub : Nonempty (U : Set V) := hU_ne.to_subtype
  have hmin_U : (1 - 1 / (r : ℝ) - 4 * b) * (n : ℝ) ≤
      ((G.induce (U : Set V)).minDegree : ℝ) := by
    obtain ⟨u₀, hu₀⟩ := (G.induce (U : Set V)).exists_minimal_degree_vertex
    rw [hu₀, degree_induce_finset_eq]
    have hu₀W : u₀.1 ∈ W := hUW u₀.2
    have hsub_nb : W.filter (G.Adj u₀.1) ⊆ U.filter (G.Adj u₀.1) ∪ (W \ U) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxW, hax⟩
      by_cases hxU : x ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxU, hax⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxW, hxU⟩)
    have hnb_nat : #(W.filter (G.Adj u₀.1)) ≤ #(U.filter (G.Adj u₀.1)) + #(W \ U) :=
      (Finset.card_le_card hsub_nb).trans (Finset.card_union_le _ _)
    have hnb_r : (δW : ℝ) ≤ (#(U.filter (G.Adj u₀.1)) : ℝ) + (#(W \ U) : ℝ) := by
      exact_mod_cast (hδW_le_deg u₀.1 hu₀W).trans hnb_nat
    have hr1_t : (0 : ℝ) ≤ ((r : ℝ) - 1) * (t : ℝ) := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      exact mul_nonneg (by linarith) (Nat.cast_nonneg t)
    have h1 : (((r : ℝ) - 1) / r - ((r : ℝ) + 1) * γ) * (n : ℝ) ≤
        (#(U.filter (G.Adj u₀.1)) : ℝ) := by
      linarith [hδW_lb, hsdiff_ub, hnb_r, hr1_t]
    have hcoef_eq : ((r : ℝ) - 1) / r = 1 - 1 / (r : ℝ) := by
      have : (r : ℝ) ≠ 0 := hr_real.ne'; field_simp
    have hγ_le_4b : ((r : ℝ) + 1) * γ ≤ 4 * b := by
      dsimp [γ]
      rw [mul_div_assoc', div_le_iff₀ hr_real]
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith [hb_pos]
    nlinarith [h1, hcoef_eq, mul_le_mul_of_nonneg_right hγ_le_4b hn_pos.le]
  exact ⟨U, hU_ne, hcol_U, hU_card_strict, hmin_U⟩

end NikiforovRousseau

/-! ### 3. Spectral-to-Edge Lower Bound and Spectral Induced Multipartite Stability -/

section SpectralStability

/-- **Spectral-to-edge lower bound** for $K_{r+1}$-free graphs: if $r \ge 2$,
$\alpha \le 1 - \frac{1}{r}$, and $\mu(G) \ge (1 - \frac{1}{r} - \alpha) |V|$, then
$|E(G)| \ge (\frac{r - 1}{2 r} - \alpha) |V|^2$. -/
theorem CliqueFree.card_edgeFinset_ge_of_adjSpectralRadius_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hα_ub : α ≤ 1 - 1 / (r : ℝ)) (hcf : G.CliqueFree (r + 1))
    (hμ : (1 - 1 / (r : ℝ) - α) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius) :
    (((r : ℝ) - 1) / (2 * r) - α) * (Fintype.card V : ℝ) ^ 2 ≤ #G.edgeFinset := by
  let n := Fintype.card V
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hnn : 0 ≤ (1 - 1 / (r : ℝ) - α) * (n : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg n)
  have hsq_lb : ((1 - 1 / (r : ℝ) - α) * (n : ℝ)) ^ 2 ≤ G.adjSpectralRadius ^ 2 :=
    pow_le_pow_left₀ hnn hμ 2
  have hnik := hcf.adjSpectralRadius_sq_le (by omega)
  have h1mr_pos : 0 < 1 - 1 / (r : ℝ) := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have : 1 / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by linarith)
    linarith
  have h1mr_eq : 1 - 1 / (r : ℝ) = ((r : ℝ) - 1) / r := by field_simp
  have hquad : 2 * (1 - 1 / (r : ℝ)) *
      ((((r : ℝ) - 1) / (2 * r) - α) * (n : ℝ) ^ 2) ≤
      ((1 - 1 / (r : ℝ) - α) * (n : ℝ)) ^ 2 := by
    rw [h1mr_eq]
    have hdiff : (((r : ℝ) - 1) / r - α) ^ 2 -
        2 * (((r : ℝ) - 1) / r) * ((((r : ℝ) - 1) / (2 * r) - α)) = α ^ 2 := by
      field_simp; ring
    have hsq_α : 0 ≤ α ^ 2 * (n : ℝ) ^ 2 := mul_nonneg (sq_nonneg α) (sq_nonneg _)
    nlinarith
  have hmul_le : 2 * (1 - 1 / (r : ℝ)) *
      ((((r : ℝ) - 1) / (2 * r) - α) * (n : ℝ) ^ 2) ≤
      2 * (1 - 1 / (r : ℝ)) * (#G.edgeFinset : ℝ) := by
    linarith [hsq_lb, hnik]
  exact le_of_mul_le_mul_left hmul_le (by positivity)

/-- **Bollobás–Nikiforov spectral induced $r$-partite stability** ($\alpha > 0$ strict regime):
if $r \ge 2$, $0 < \alpha \le 2^{-10} r^{-6}$, and $G$ is a nonempty $K_{r+1}$-free finite simple
graph with $\mu(G) \ge (1 - \frac{1}{r} - \alpha) |V|$, then $G$ contains a nonempty induced
$r$-colorable subgraph $G[U]$ satisfying the strict bounds $|U| > (1 - 3 \alpha^{1/3}) |V|$ and
$\delta(G[U]) > (1 - \frac{1}{r} - 6 \alpha^{1/3}) |V|$. -/
theorem exists_induced_colorable_of_adjSpectralRadius_ge_pos {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ (2 : ℝ) ^ (-10 : ℝ) * (r : ℝ) ^ (-6 : ℝ)) (hcf : G.CliqueFree (r + 1))
    (hμ : (1 - 1 / (r : ℝ) - α) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius) :
    ∃ U : Finset V,
      U.Nonempty ∧
      (G.induce (U : Set V)).Colorable r ∧
      (1 - 3 * α ^ (1 / 3 : ℝ)) * (Fintype.card V : ℝ) < #U ∧
      (1 - 1 / (r : ℝ) - 6 * α ^ (1 / 3 : ℝ)) * (Fintype.card V : ℝ) <
        ((G.induce (U : Set V)).minDegree : ℝ) := by
  let n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h210 : (2 : ℝ) ^ (-10 : ℝ) = (1 / 2) * (2 : ℝ) ^ (-9 : ℝ) := by
    rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num,
      show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_neg zero_le_two,
      Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  let β := 2 * α
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ (2 : ℝ) ^ (-9 : ℝ) * (r : ℝ) ^ (-6 : ℝ) := by
    dsimp [β]
    calc 2 * α ≤ 2 * ((2 : ℝ) ^ (-10 : ℝ) * (r : ℝ) ^ (-6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hα_le zero_le_two
      _ = (2 : ℝ) ^ (-9 : ℝ) * (r : ℝ) ^ (-6 : ℝ) := by rw [h210]; ring
  have hα_ub : α ≤ 1 - 1 / (r : ℝ) := by
    have hb_le := beta_cube_root_le hβ_pos.le hβ_le
    have hr2 : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    have hb_small : β ^ (1 / 3 : ℝ) ≤ 1 / 32 := by
      have : 1 / (8 * (r : ℝ) ^ 2) ≤ (1 / 32 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hβ_small : β ≤ (1 / 32) ^ 3 := by
      rw [← rpow_one_third_cube hβ_pos.le]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hβ_pos.le _) hb_small 3
    have h1mr : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have : 1 / (r : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hr_pos (by norm_num)).mpr (by linarith)
      linarith
    dsimp [β] at hβ_small
    linarith [show ((1 / 32 : ℝ) ^ 3) < 1 by norm_num]
  have hedges_α := CliqueFree.card_edgeFinset_ge_of_adjSpectralRadius_ge hr hα_ub hcf hμ
  have hedges_β : (((r : ℝ) - 1) / (2 * r) - β) * (n : ℝ) ^ 2 ≤ #G.edgeFinset := by
    have : (0 : ℝ) ≤ α * (n : ℝ) ^ 2 := by positivity
    dsimp [β]; nlinarith
  obtain ⟨U, hU_ne, hU_col, hU_card, hU_deg⟩ :=
    exists_induced_colorable_of_card_edgeFinset_ge G hr hβ_pos hβ_le hcf hedges_β
  have h2_lt_3 : 2 * β ^ (1 / 3 : ℝ) < 3 * α ^ (1 / 3 : ℝ) := by
    have hc : (2 * β ^ (1 / 3 : ℝ)) ^ 3 < (3 * α ^ (1 / 3 : ℝ)) ^ 3 := by
      have h1 : (2 * β ^ (1 / 3 : ℝ)) ^ 3 = 8 * (β ^ (1 / 3 : ℝ)) ^ 3 := by ring
      have h2 : (3 * α ^ (1 / 3 : ℝ)) ^ 3 = 27 * (α ^ (1 / 3 : ℝ)) ^ 3 := by ring
      rw [h1, h2, rpow_one_third_cube hβ_pos.le, rpow_one_third_cube hα_pos.le]
      dsimp [β]; linarith
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hc
  have h4_lt_6 : 4 * β ^ (1 / 3 : ℝ) < 6 * α ^ (1 / 3 : ℝ) := by linarith
  refine ⟨U, hU_ne, hU_col, ?_, ?_⟩
  · nlinarith [mul_lt_mul_of_pos_right h2_lt_3 hn_pos]
  · nlinarith [mul_lt_mul_of_pos_right h4_lt_6 hn_pos]

/-- Exact $\alpha = 0$ Turán rigidity case of Bollobás–Nikiforov spectral stability: if $r \ge 2$
and $G$ is a nonempty $K_{r+1}$-free finite simple graph with $\mu(G) \ge (1 - \frac{1}{r}) |V|$,
then $U = V$ is $r$-colorable with $|U| = |V|$ and $\delta(G[U]) = (1 - \frac{1}{r}) |V|$. -/
theorem exists_induced_colorable_of_adjSpectralRadius_ge_zero {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) (hcf : G.CliqueFree (r + 1))
    (hμ : (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius) :
    ∃ U : Finset V,
      U.Nonempty ∧
      (G.induce (U : Set V)).Colorable r ∧
      #U = Fintype.card V ∧
      ((G.induce (U : Set V)).minDegree : ℝ) = (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) := by
  classical
  let n := Fintype.card V
  have hr_pos : 0 < r := by omega
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hα0_ub : (0 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have : 1 / (r : ℝ) ≤ 1 := (div_le_one hr_real).mpr (by linarith)
    linarith
  have hedges0 : (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 ≤ #G.edgeFinset := by
    simpa using CliqueFree.card_edgeFinset_ge_of_adjSpectralRadius_ge hr hα0_ub hcf
      (by simpa using hμ)
  have hgap : (((r : ℝ) - 1) / (2 * r)) * (n : ℝ) ^ 2 - 1 / 4 < (#G.edgeFinset : ℝ) := by
    linarith
  obtain ⟨_, _, hdeg_all⟩ := turan_exact_of_edge_gap_lt_quarter G hr hcf hgap
  -- Invoke Nikiforov–Rousseau at tiny `β > 0` with `2 * β^(1/3) * n < 1`, forcing `#U = n`!
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let β : ℝ := ((2 : ℝ) ^ (-9 : ℝ) * (r : ℝ) ^ (-6 : ℝ)) / (8 * (n : ℝ) ^ 3)
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ (2 : ℝ) ^ (-9 : ℝ) * (r : ℝ) ^ (-6 : ℝ) := by
    dsimp [β]
    refine div_le_self (by positivity) ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hedges_β : (((r : ℝ) - 1) / (2 * r) - β) * (n : ℝ) ^ 2 ≤ #G.edgeFinset := by
    have : (0 : ℝ) ≤ β * (n : ℝ) ^ 2 := by positivity
    nlinarith [hedges0]
  obtain ⟨U, hU_ne, hU_col, hU_card_gt, _⟩ :=
    exists_induced_colorable_of_card_edgeFinset_ge G hr hβ_pos hβ_le hcf hedges_β
  have h2bn_lt_one : 2 * β ^ (1 / 3 : ℝ) * (n : ℝ) < 1 := by
    have hc : (2 * β ^ (1 / 3 : ℝ) * (n : ℝ)) ^ 3 < 1 := by
      have h1 : (2 * β ^ (1 / 3 : ℝ) * (n : ℝ)) ^ 3 =
          8 * (β ^ (1 / 3 : ℝ)) ^ 3 * (n : ℝ) ^ 3 := by ring
      rw [h1, rpow_one_third_cube hβ_pos.le]
      dsimp [β]
      have h29 : (2 : ℝ) ^ (-9 : ℝ) = 1 / 512 := by
        rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
          Real.rpow_natCast]
        norm_num
      have hr6 : (r : ℝ) ^ (-6 : ℝ) ≤ 1 / 64 := by
        rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg r),
          Real.rpow_natCast]
        have hr2 : (64 : ℝ) ≤ (r : ℝ) ^ 6 := by
          calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
            _ ≤ (r : ℝ) ^ 6 := pow_le_pow_left₀ zero_le_two (by exact_mod_cast hr) 6
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 64) hr2
        linarith
      have hn3_ne : (n : ℝ) ^ 3 ≠ 0 := (pow_pos hn_pos 3).ne'
      have hsimp : 8 * (((2 : ℝ) ^ (-9 : ℝ) * (r : ℝ) ^ (-6 : ℝ)) / (8 * (n : ℝ) ^ 3)) *
          (n : ℝ) ^ 3 = (2 : ℝ) ^ (-9 : ℝ) * (r : ℝ) ^ (-6 : ℝ) := by field_simp [hn3_ne]
      rw [hsimp, h29]
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg r) (-6 : ℝ)]
    exact (pow_lt_one_iff_of_nonneg (by positivity) (by decide : 3 ≠ 0)).mp hc
  have hU_eq_univ : U = Finset.univ := by
    apply Finset.eq_univ_of_card U
    have hgt : (n : ℝ) - 1 < (#U : ℝ) := by nlinarith [hU_card_gt, h2bn_lt_one]
    have hle : #U ≤ n := Finset.card_le_univ U
    have hlt_nat : n - 1 < #U := by
      have hn1 : 1 ≤ n := Fintype.card_pos
      have hc : ((n - 1 : ℕ) : ℝ) < (#U : ℝ) := by push_cast [hn1]; exact hgt
      exact Nat.cast_lt.mp hc
    omega
  subst hU_eq_univ
  have hne_sub : Nonempty ((Finset.univ : Finset V) : Set V) :=
    (Finset.univ_nonempty (α := V)).to_subtype
  have hdeg_ind_all : ∀ u : ((Finset.univ : Finset V) : Set V),
      ((G.induce ((Finset.univ : Finset V) : Set V)).degree u : ℝ) =
        (1 - 1 / (r : ℝ)) * (n : ℝ) := by
    intro u
    rw [degree_induce_finset_eq]
    have hfilt : #((Finset.univ : Finset V).filter (G.Adj u.1)) = G.degree u.1 := by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, hdeg_all u.1]
    dsimp [n]
    have : (r : ℝ) ≠ 0 := hr_real.ne'; field_simp
  have hmin_eq : ((G.induce ((Finset.univ : Finset V) : Set V)).minDegree : ℝ) =
      (1 - 1 / (r : ℝ)) * (n : ℝ) := by
    obtain ⟨u₀, hu₀⟩ := (G.induce ((Finset.univ : Finset V) : Set V)).exists_minimal_degree_vertex
    rw [hu₀, hdeg_ind_all u₀]
  exact ⟨Finset.univ, Finset.univ_nonempty, hU_col, Finset.card_univ, hmin_eq⟩

/-- **Uniform non-strict Bollobás–Nikiforov spectral stability** across the full closed parameter
interval $0 \le \alpha \le 2^{-10} r^{-6}$ (and arbitrary finite vertex types $V$): there exists an
induced $r$-colorable subgraph $G[U]$ with $|U| \ge (1 - 3 \alpha^{1/3}) |V|$ and
$\delta(G[U]) \ge (1 - \frac{1}{r} - 6 \alpha^{1/3}) |V|$. -/
theorem exists_induced_colorable_of_adjSpectralRadius_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα_nn : 0 ≤ α)
    (hα_le : α ≤ (2 : ℝ) ^ (-10 : ℝ) * (r : ℝ) ^ (-6 : ℝ)) (hcf : G.CliqueFree (r + 1))
    (hμ : (1 - 1 / (r : ℝ) - α) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius) :
    ∃ U : Finset V,
      (G.induce (U : Set V)).Colorable r ∧
      (1 - 3 * α ^ (1 / 3 : ℝ)) * (Fintype.card V : ℝ) ≤ #U ∧
      (1 - 1 / (r : ℝ) - 6 * α ^ (1 / 3 : ℝ)) * (Fintype.card V : ℝ) ≤
        ((G.induce (U : Set V)).minDegree : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, ⟨Coloring.ofIsEmpty⟩, ?_, ?_⟩
    · simp [Fintype.card_eq_zero]
    · simp [Fintype.card_eq_zero]
  · rcases eq_or_lt_of_le hα_nn with rfl | hα_pos
    · obtain ⟨U, _, hcol, hcard, hdeg⟩ :=
        exists_induced_colorable_of_adjSpectralRadius_ge_zero G hr hcf (by simpa using hμ)
      have h0 : (0 : ℝ) ^ (1 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      exact ⟨U, hcol, by rw [h0, hcard]; linarith, by rw [h0, hdeg]; linarith⟩
    · obtain ⟨U, _, hcol, hcard, hdeg⟩ :=
        exists_induced_colorable_of_adjSpectralRadius_ge_pos G hr hα_pos hα_le hcf hμ
      exact ⟨U, hcol, hcard.le, hdeg.le⟩

end SpectralStability

/-! ### 4. The Bollobás–Nikiforov Two-Eigenvalue Conjecture and Unconditional Cases -/

section BollobasNikiforovConjecture

/-- Predicate asserting that a finite simple graph $G$ of order $|V| \ge 2$ satisfies the
**Bollobás–Nikiforov two-eigenvalue bound** at parameter $r$:
$\mu_1(G)^2 + \mu_2(G)^2 \le \frac{r - 1}{r} 2 |E(G)|$. -/
@[expose] def SatisfiesBollobasNikiforovBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∃ hV : 2 ≤ Fintype.card V,
    G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 ≤
      (((r : ℝ) - 1) / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ))

theorem satisfiesBollobasNikiforovBound_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    SatisfiesBollobasNikiforovBound G r ↔
      ∃ hV : 2 ≤ Fintype.card V,
        G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 ≤
          (((r : ℝ) - 1) / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) :=
  Iff.rfl

@[simp]
theorem satisfiesBollobasNikiforovBound_iff_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hV : 2 ≤ Fintype.card V) :
    SatisfiesBollobasNikiforovBound G r ↔
      G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 ≤
        (((r : ℝ) - 1) / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hV, h⟩⟩

/-- **The Bollobás–Nikiforov two-eigenvalue conjecture**: for every $r \ge 2$ and every
$K_{r+1}$-free finite simple graph $G$ on $|V| \ge r + 1$ vertices,
$\mu_1(G)^2 + \mu_2(G)^2 \le \frac{r - 1}{r} 2 |E(G)|$.
(Excluding $|V| = r$ is mathematically necessary because $K_r$ has $\mu_1 = r - 1$ and
$\mu_2 = -1$, violating the inequality by $1$.) -/
@[expose] def BollobasNikiforovConjecture : Prop :=
  ∀ ⦃r : ℕ⦄, 2 ≤ r →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      r + 1 ≤ Fintype.card V → G.CliqueFree (r + 1) → SatisfiesBollobasNikiforovBound G r

theorem bollobasNikiforovConjecture_def :
    BollobasNikiforovConjecture ↔
      ∀ ⦃r : ℕ⦄, 2 ≤ r →
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          r + 1 ≤ Fintype.card V → G.CliqueFree (r + 1) →
            SatisfiesBollobasNikiforovBound G r :=
  Iff.rfl

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.SatisfiesBollobasNikiforovBound`. -/
theorem Iso.satisfiesBollobasNikiforovBound_iff {V : Type*} [Fintype V] [DecidableEq V]
    {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (r : ℕ) :
    SatisfiesBollobasNikiforovBound G r ↔ SatisfiesBollobasNikiforovBound H r := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hedge : #G.edgeFinset = #H.edgeFinset := e.card_edgeFinset_eq
  have heig0 : ∀ (hV : 2 ≤ Fintype.card V) (_hW : 2 ≤ Fintype.card W),
      G.adjEigenvalues ⟨0, by omega⟩ = H.adjEigenvalues ⟨0, by omega⟩ := fun _ _ ↦
    (congrFun e.adjEigenvalues_eq ⟨0, by omega⟩).trans (congrArg H.adjEigenvalues (by ext; simp))
  have heig1 : ∀ (hV : 2 ≤ Fintype.card V) (_hW : 2 ≤ Fintype.card W),
      G.adjEigenvalues ⟨1, by omega⟩ = H.adjEigenvalues ⟨1, by omega⟩ := fun _ _ ↦
    (congrFun e.adjEigenvalues_eq ⟨1, by omega⟩).trans (congrArg H.adjEigenvalues (by ext; simp))
  simp only [SatisfiesBollobasNikiforovBound]
  exact ⟨fun ⟨hV, h⟩ ↦ ⟨hcard ▸ hV, by
      rwa [← heig0 hV (hcard ▸ hV), ← heig1 hV (hcard ▸ hV), ← hedge]⟩,
    fun ⟨hW, h⟩ ↦ ⟨hcard.symm ▸ hW, by
      rwa [heig0 (hcard.symm ▸ hW) hW, heig1 (hcard.symm ▸ hW) hW, hedge]⟩⟩

/-- Conditional instantiation: under `PaperLib.SimpleGraph.BollobasNikiforovConjecture`, any
$K_{r+1}$-free graph on an arbitrary finite vertex carrier `V : Type*` of order $|V| \ge r + 1$
($r \ge 2$) satisfies the two-eigenvalue bound. -/
theorem CliqueFree.satisfiesBollobasNikiforovBound_of_conjecture
    (hconj : BollobasNikiforovConjecture) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hV : r + 1 ≤ Fintype.card V) (hcf : G.CliqueFree (r + 1)) :
    SatisfiesBollobasNikiforovBound G r := by
  let φ := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap φ.symm
  let e : G ≃g H :=
    { toEquiv := φ
      map_rel_iff' := @fun a b ↦ by simp [H] }
  have hH_card : r + 1 ≤ Fintype.card (Fin (Fintype.card V)) := by simpa using hV
  have hH_cf : H.CliqueFree (r + 1) := by
    rintro S ⟨hclS, hcardS⟩
    refine hcf (S.map φ.symm.toEmbedding) ⟨?_, by simp [hcardS]⟩
    intro a ha b hb hab
    rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
    exact hclS hi hj fun hij ↦ hab (congrArg _ hij)
  exact (Iso.satisfiesBollobasNikiforovBound_iff e r).mpr
    (hconj hr (Fin (Fintype.card V)) H hH_card hH_cf)

/-- **Balanced Turán tightness ($q \ge 2$)**: for every $r \ge 2$ and $q \ge 2$, the balanced
complete equipartite graph $T_r(q r) = K_{q, \dots, q}$ (`completeEquipartiteGraph r q`) has
$\mu_1 = (r - 1) q$, $\mu_2 = 0$, and attains exact equality
$\mu_1^2 + \mu_2^2 = \frac{r - 1}{r} 2 |E|$. -/
theorem satisfiesBollobasNikiforovBound_completeEquipartiteGraph {r q : ℕ}
    (hr : 2 ≤ r) (hq : 2 ≤ q) :
    let G := completeEquipartiteGraph r q
    have hV : 2 ≤ Fintype.card (Fin r × Fin q) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith
    G.adjEigenvalues ⟨0, by omega⟩ = ((r - 1 : ℕ) : ℝ) * q ∧
      G.adjEigenvalues ⟨1, by omega⟩ = 0 ∧
      G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 =
        (((r : ℝ) - 1) / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) ∧
      SatisfiesBollobasNikiforovBound G r := by
  intro G hV
  have hq1 : 1 ≤ q := by omega
  have hr1 : 1 ≤ r := by omega
  have hμ0 : G.adjEigenvalues ⟨0, by omega⟩ = ((r - 1 : ℕ) : ℝ) * q := by
    simpa using adjEigenvalues_completeEquipartiteGraph hr hq1 ⟨0, by omega⟩
  have h1_le : 1 ≤ r * (q - 1) := by
    have : 1 ≤ q - 1 := by omega
    exact le_trans (by omega : 1 ≤ r * 1) (Nat.mul_le_mul_left r this)
  have hμ1 : G.adjEigenvalues ⟨1, by omega⟩ = 0 := by
    have h := adjEigenvalues_completeEquipartiteGraph hr hq1 ⟨1, by omega⟩
    simp only [show (1 : ℕ) ≠ 0 by decide, h1_le, ↓reduceIte] at h
    exact h
  have h2m_nat : 2 * #G.edgeFinset = r * q * ((r - 1) * q) := by
    have hs := (completeEquipartiteGraph r q).sum_degrees_eq_twice_card_edges
    simp only [(isRegularOfDegree_completeEquipartiteGraph r q).degree_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at hs
    exact hs.symm
  have heq_sq : G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 =
      (((r : ℝ) - 1) / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by
    have h2m : 2 * (#G.edgeFinset : ℝ) = (r : ℝ) * q * (((r : ℝ) - 1) * q) := by
      have hc : ((2 * #G.edgeFinset : ℕ) : ℝ) = ((r * q * ((r - 1) * q) : ℕ) : ℝ) :=
        congrArg Nat.cast h2m_nat
      push_cast [hr1] at hc
      linarith
    rw [hμ0, hμ1, h2m]
    push_cast [hr1]
    have : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < r)).ne'
    field_simp
    ring
  exact ⟨hμ0, hμ1, heq_sq, ⟨hV, heq_sq.le⟩⟩

/-- **Boundary obstruction at $q = 1$ ($|V| = r$)**: for every $r \ge 2$, the $K_{r+1}$-free
complete graph $K_r \cong T_r(r)$ (`completeEquipartiteGraph r 1`) has $\mu_1 = r - 1$ and
$\mu_2 = -1$, so $\mu_1^2 + \mu_2^2 = (r - 1)^2 + 1 > (r - 1)^2 = \frac{r - 1}{r} 2 |E(K_r)|$
and `PaperLib.SimpleGraph.SatisfiesBollobasNikiforovBound G r` is false. -/
theorem not_satisfiesBollobasNikiforovBound_completeEquipartiteGraph_one {r : ℕ} (hr : 2 ≤ r) :
    let G := completeEquipartiteGraph r 1
    G.CliqueFree (r + 1) ∧ ¬ SatisfiesBollobasNikiforovBound G r := by
  intro G
  have hr1 : 1 ≤ r := by omega
  have hV : 2 ≤ Fintype.card (Fin r × Fin 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  have hcf : G.CliqueFree (r + 1) := by
    intro t ht
    have hle : #t ≤ Fintype.card (Fin r × Fin 1) := Finset.card_le_univ t
    rw [ht.2, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
    omega
  have hμ0 : G.adjEigenvalues ⟨0, by omega⟩ = ((r - 1 : ℕ) : ℝ) := by
    simpa using adjEigenvalues_completeEquipartiteGraph hr le_rfl ⟨0, by omega⟩
  have hμ1 : G.adjEigenvalues ⟨1, by omega⟩ = -1 := by
    simpa using adjEigenvalues_completeEquipartiteGraph hr le_rfl ⟨1, by omega⟩
  have h2m_nat : 2 * #G.edgeFinset = r * (r - 1) := by
    have hs := (completeEquipartiteGraph r 1).sum_degrees_eq_twice_card_edges
    simp only [(isRegularOfDegree_completeEquipartiteGraph r 1).degree_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one] at hs
    exact hs.symm
  refine ⟨hcf, ?_⟩
  rw [satisfiesBollobasNikiforovBound_iff_of_two_le G r hV, hμ0, hμ1]
  have h2m : 2 * (#G.edgeFinset : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    have hc : ((2 * #G.edgeFinset : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast h2m_nat
    push_cast [hr1] at hc
    linarith
  rw [h2m]
  push_cast [hr1]
  have : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < r)).ne'
  have hrhs : (((r : ℝ) - 1) / (r : ℝ)) * ((r : ℝ) * ((r : ℝ) - 1)) =
      ((r : ℝ) - 1) ^ 2 := by field_simp
  rw [hrhs]
  linarith

/-- **Unconditional bipartite case of the Bollobás–Nikiforov conjecture ($r = 2$, $|V| \ge 3$)**:
every bipartite finite simple graph $G$ on $|V| \ge 3$ vertices satisfies
$\mu_1(G)^2 + \mu_2(G)^2 \le |E(G)| = \frac{2 - 1}{2} 2 |E(G)|$. -/
theorem IsBipartite.satisfiesBollobasNikiforovBound_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite)
    (hV : 3 ≤ Fintype.card V) :
    SatisfiesBollobasNikiforovBound G 2 := by
  let n := Fintype.card V
  have hV2 : 2 ≤ n := by omega
  rw [satisfiesBollobasNikiforovBound_iff_of_two_le G 2 hV2]
  have htrace := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
  have hrhs : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) * (2 * (#G.edgeFinset : ℝ)) =
      (#G.edgeFinset : ℝ) := by
    push_cast; ring
  rw [hrhs]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hrev0 : G.adjEigenvalues (Fin.rev i₀) ^ 2 = G.adjEigenvalues i₀ ^ 2 := by
    rw [hG.adjEigenvalues_rev i₀, neg_sq]
  rcases eq_or_lt_of_le hV with hn3 | hn4
  · -- At `n = 3`, `Fin.rev ⟨1, _⟩ = ⟨1, _⟩`, so `μ_1 = -μ_1 = 0`, and `{i₀, Fin.rev i₀}` are
    -- distinct indices in `Fin 3`.
    have hn3' : n = 3 := hn3.symm
    have hrev1_eq : Fin.rev i₁ = i₁ := by
      ext; simp [i₁, Fin.rev, hn3']
    have hμ1_zero : G.adjEigenvalues i₁ = 0 := by
      have h := hG.adjEigenvalues_rev i₁
      rw [hrev1_eq] at h
      linarith
    have hne0 : i₀ ≠ Fin.rev i₀ := by
      intro he; have := congrArg Fin.val he; simp [i₀, Fin.rev, hn3'] at this
    have hsub : ({i₀, Fin.rev i₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hpair_le : ∑ i ∈ ({i₀, Fin.rev i₀} : Finset (Fin n)), G.adjEigenvalues i ^ 2 ≤
        ∑ i : Fin n, G.adjEigenvalues i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_pair hne0, hrev0, htrace] at hpair_le
    change G.adjEigenvalues i₀ ^ 2 + G.adjEigenvalues i₁ ^ 2 ≤ (#G.edgeFinset : ℝ)
    rw [hμ1_zero]; linarith
  · -- For `n ≥ 4`, `i₀, i₁, Fin.rev i₁, Fin.rev i₀` are four pairwise distinct indices.
    have hrev1 : G.adjEigenvalues (Fin.rev i₁) ^ 2 = G.adjEigenvalues i₁ ^ 2 := by
      rw [hG.adjEigenvalues_rev i₁, neg_sq]
    let S4 : Finset (Fin n) := {i₀, i₁, Fin.rev i₁, Fin.rev i₀}
    have h0_not : i₀ ∉ ({i₁, Fin.rev i₁, Fin.rev i₀} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i₀, i₁, Fin.rev]; omega
    have h1_not : i₁ ∉ ({Fin.rev i₁, Fin.rev i₀} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i₀, i₁, Fin.rev]; omega
    have hr1_not : Fin.rev i₁ ≠ Fin.rev i₀ := by
      simp only [ne_eq, Fin.ext_iff, i₀, i₁, Fin.rev]; omega
    have hsum4 : ∑ i ∈ S4, G.adjEigenvalues i ^ 2 =
        2 * (G.adjEigenvalues i₀ ^ 2 + G.adjEigenvalues i₁ ^ 2) := by
      dsimp [S4]
      rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_pair hr1_not,
        hrev1, hrev0]
      ring
    have h4_le : ∑ i ∈ S4, G.adjEigenvalues i ^ 2 ≤ ∑ i : Fin n, G.adjEigenvalues i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    rw [hsum4, htrace] at h4_le
    change G.adjEigenvalues i₀ ^ 2 + G.adjEigenvalues i₁ ^ 2 ≤ (#G.edgeFinset : ℝ)
    linarith

private theorem induced_stability_witness_bipartite :
    let G := turanGraph 4 2
    Nontrivial (Fin 4) ∧
      G.CliqueFree 3 ∧
      SatisfiesBollobasNikiforovBound G 2 ∧
      ∃ U : Finset (Fin 4),
        U.Nonempty ∧
        (G.induce (U : Set (Fin 4))).Colorable 2 ∧
        #U = 4 ∧
        ((G.induce (U : Set (Fin 4))).minDegree : ℝ) = 2 := by
  intro G
  have hnt : Nontrivial (Fin 4) := inferInstance
  have hcf : G.CliqueFree 3 := turanGraph_cliqueFree zero_lt_two
  have hbip : G.IsBipartite := by
    refine ⟨Coloring.mk (fun v : Fin 4 ↦ if v.1 % 2 = 0 then 0 else 1) ?_⟩
    intro u v hadj
    change u.1 % 2 ≠ v.1 % 2 at hadj
    fin_cases u <;> fin_cases v <;> simp_all
  have hbn : SatisfiesBollobasNikiforovBound G 2 :=
    IsBipartite.satisfiesBollobasNikiforovBound_two hbip (by decide)
  have hdvd : 2 ∣ Fintype.card (Fin 4) := by decide
  have hiso : Nonempty (G ≃g turanGraph (Fintype.card (Fin 4)) 2) := by
    rw [Fintype.card_fin]; exact ⟨_root_.SimpleGraph.Iso.refl⟩
  have hμ : G.adjSpectralRadius = 2 := by
    have h := adjSpectralRadius_eq_of_dvd_card_of_iso_turanGraph (G := G) (r := 2)
      (by omega) hdvd hiso
    rw [Fintype.card_fin] at h; linarith
  obtain ⟨U, hUne, hUcol, hUcard, hUdeg⟩ :=
    exists_induced_colorable_of_adjSpectralRadius_ge_zero G (r := 2) (by omega) hcf
      (by rw [hμ, Fintype.card_fin]; norm_num)
  rw [Fintype.card_fin] at hUcard hUdeg
  exact ⟨hnt, hcf, hbn, U, hUne, hUcol, hUcard, by linarith⟩

end BollobasNikiforovConjecture

end PaperLib.SimpleGraph
