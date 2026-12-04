module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ColorCriticalStability

import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Positivity

/-!
# Simonovits's Color-Critical Turán Theorem

This module proves **Simonovits's 1968 exact extremal theorem** for color-critical graphs, showing
that for every finite color-critical simple graph `H` of chromatic number `χ(H) = r + 1 ≥ 2` and
every sufficiently large vertex count `n`, the Turán graph `turanGraph n r` achieves the exact
extremal number `extremalNumber n H` and is the unique extremal `H`-free graph up to isomorphism:

1. **Exact Turán step-difference identity**: for `1 ≤ r` and `n : ℕ`, adding one vertex to
   `turanGraph n r` increases its edge count by `n - n / r`
   (`SimpleGraph.card_edgeFinset_turanGraph_succ_eq_add`,
   `SimpleGraph.card_edgeFinset_turanGraph_succ_sub`).
2. **Simonovits's minimum-degree chromatic threshold theorem**: for any finite color-critical graph
   `H` with `χ(H) = r + 1` (`1 ≤ r`), there exist `η > 0` and `M₀ : ℕ` such that every `H`-free
   graph `G` on `m ≥ M₀` vertices with minimum degree at least `(1 - 1 / r - η) * m` is properly
   `r`-colorable (`SimpleGraph.IsColorCritical.exists_colorable_of_minDegree`).
3. **Simonovits's exact color-critical Turán theorem and uniqueness**: via progressive vertex
   peeling against `card_edgeFinset_turanGraph_succ_eq_add`, every sufficiently large `H`-free
   graph `G` satisfies `#G.edgeFinset ≤ #(turanGraph (Fintype.card V) r).edgeFinset`, with equality
   if and only if `G` is isomorphic to `turanGraph (Fintype.card V) r`
   (`SimpleGraph.IsColorCritical.exists_card_edgeFinset_le_turanGraph`,
   `SimpleGraph.IsColorCritical.eventually_extremalNumber_eq_turanGraph`,
   `SimpleGraph.IsColorCritical.exists_isExtremal_free_iff_nonempty_iso_turanGraph`).
4. **Concrete witnesses and sharpness**: positive exact Turán specializations for odd cycles
   `C_{2k + 3}`, the pentagon `C₅`, and generalized books `B_{r, k}`, together with a sharpness
   witness on `C₄` (`χ(C₄) = 2`, not color-critical) where `extremalNumber n (cycleGraph 4)`
   strictly exceeds `#(turanGraph n 1).edgeFinset = 0` for all `n ≥ 4`.

## Main declarations

- `SimpleGraph.card_edgeFinset_turanGraph_succ_eq_add`,
  `SimpleGraph.card_edgeFinset_turanGraph_succ_sub`.
- `SimpleGraph.IsColorCritical.exists_colorable_of_minDegree`.
- `SimpleGraph.IsColorCritical.exists_card_edgeFinset_le_turanGraph`,
  `SimpleGraph.IsColorCritical.eventually_extremalNumber_eq_turanGraph`,
  `SimpleGraph.IsColorCritical.exists_isExtremal_free_iff_nonempty_iso_turanGraph`.
- `SimpleGraph.eventually_extremalNumber_cycleGraph_odd_eq_turanGraph`,
  `SimpleGraph.eventually_extremalNumber_cycleGraph_five_eq_turanGraph`,
  `SimpleGraph.eventually_extremalNumber_genBookGraph_eq_turanGraph`,
  `SimpleGraph.card_edgeFinset_turanGraph_one_lt_extremalNumber_cycleGraph_four`,
  `SimpleGraph.cycleGraph_four_not_isColorCritical_sharpness`.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Exact Turán Step-Difference Identity -/

section TuranStep

private lemma card_filter_mod_eq {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    #((range n).filter (fun i ↦ i % r = n % r)) = n / r := by
  have hmod_lt : n % r < r := Nat.mod_lt n hr
  rw [← card_range (n / r)]
  symm
  refine Finset.card_bij (fun k _ ↦ k * r + n % r) ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    have hk1 : k * r + r ≤ n / r * r := by
      simpa [add_one_mul] using Nat.mul_le_mul_right r (Nat.succ_le_of_lt hk)
    have hdiv : n / r * r + n % r = n := by rw [mul_comm]; exact Nat.div_add_mod n r
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  · intro k₁ _ k₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_right_cancel h)
  · intro i hi
    obtain ⟨hi_lt, hi_mod⟩ := mem_filter.mp hi
    rw [mem_range] at hi_lt
    refine ⟨i / r, mem_range.mpr ?_, ?_⟩
    · by_contra hge
      have hmul_le : n / r * r ≤ i / r * r := Nat.mul_le_mul_right r (Nat.le_of_not_lt hge)
      have hn_eq : n / r * r + n % r = n := by rw [mul_comm]; exact Nat.div_add_mod n r
      have hi_eq : i / r * r + i % r = i := by rw [mul_comm]; exact Nat.div_add_mod i r
      omega
    · rw [← hi_mod, mul_comm]
      exact Nat.div_add_mod i r

private lemma degree_turanGraph_last {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (turanGraph (n + 1) r).degree (Fin.last n) = n - n / r := by
  rw [← card_neighborFinset_eq_degree]
  have hbij : #((turanGraph (n + 1) r).neighborFinset (Fin.last n)) =
      #((range n).filter (fun i ↦ i % r ≠ n % r)) := by
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro v hv
      rw [mem_neighborFinset] at hv
      have hv_ne : v ≠ Fin.last n := (turanGraph (n + 1) r).ne_of_adj hv.symm
      have hv_lt : v.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ v.2) (Fin.val_ne_of_ne hv_ne)
      rw [turanGraph_adj] at hv
      exact mem_filter.mpr ⟨mem_range.mpr hv_lt, hv.symm⟩
    · intro i hi
      obtain ⟨hi_lt, hi_mod⟩ := mem_filter.mp hi
      refine ⟨⟨i, Nat.lt_succ_of_lt (mem_range.mp hi_lt)⟩, ?_, rfl⟩
      rw [mem_neighborFinset, turanGraph_adj]
      exact hi_mod.symm
  rw [hbij]
  have hpart := card_filter_add_card_filter_not (s := range n) (p := fun i ↦ i % r = n % r)
  rw [card_range, card_filter_mod_eq hr n] at hpart
  change #((range n).filter (fun i ↦ ¬ i % r = n % r)) = n - n / r
  omega

private def turanGraphInduceComplLastIso (n r : ℕ) :
    turanGraph n r ≃g (turanGraph (n + 1) r).induce ({Fin.last n}ᶜ : Set (Fin (n + 1))) where
  toFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  invFun v := v.1.castPred v.2
  left_inv _ := Fin.castPred_castSucc
  right_inv v := Subtype.ext (Fin.castSucc_castPred v.1 v.2)
  map_rel_iff' := by
    intro i j
    change (turanGraph (n + 1) r).Adj i.castSucc j.castSucc ↔ (turanGraph n r).Adj i j
    simp [turanGraph_adj]

/-- **Exact Turán step-difference identity (additive form).** For `1 ≤ r` and `n : ℕ`, adding one
vertex to `turanGraph n r` adds exactly `n - n / r` edges. -/
theorem card_edgeFinset_turanGraph_succ_eq_add {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    #(turanGraph (n + 1) r).edgeFinset = #(turanGraph n r).edgeFinset + (n - n / r) := by
  have hiso := (turanGraphInduceComplLastIso n r).card_edgeFinset_eq
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet] at hiso
  have hdeg_le : (turanGraph (n + 1) r).degree (Fin.last n) ≤
      #(turanGraph (n + 1) r).edgeFinset := by
    rw [← card_incidenceFinset_eq_degree]
    exact card_le_card ((turanGraph (n + 1) r).incidenceFinset_subset (Fin.last n))
  rw [degree_turanGraph_last hr n] at hiso hdeg_le
  omega

/-- **Exact Turán step-difference identity (subtraction form).** For `1 ≤ r` and `n : ℕ`, the edge
difference between `turanGraph (n + 1) r` and `turanGraph n r` equals `n - n / r`. -/
theorem card_edgeFinset_turanGraph_succ_sub {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    #(turanGraph (n + 1) r).edgeFinset - #(turanGraph n r).edgeFinset = n - n / r := by
  rw [card_edgeFinset_turanGraph_succ_eq_add hr n, Nat.add_sub_cancel_left]

end TuranStep

/-! ### 2. Simonovits's Minimum-Degree Chromatic Threshold Theorem -/

section MinDegreeThreshold

private lemma colorable_one_of_isColorCritical_free {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} (hH : H.IsColorCritical)
    (hχ : H.chromaticNumber = ((1 + 1 : ℕ) : ℕ∞))
    (G : SimpleGraph V) (hm : Fintype.card W ≤ Fintype.card V) (hfree : H.Free G) :
    G.Colorable 1 := by
  refine ⟨Coloring.mk (fun _ ↦ 0) fun {x y} hxy ↦ (hfree ?_).elim⟩
  exact hH.isContained_of_completeMultipartite_add_edge hχ
    (A := fun _ : Fin 1 ↦ Finset.univ)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (fun _ ↦ by simpa using hm)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    ⟨0, x, mem_univ x, y, mem_univ y, hxy⟩

private def monoSubgraph {V : Type*} (G : SimpleGraph V) {r : ℕ} (c : V → Fin r) :
    SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

private instance instDecidableRelMonoSubgraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) : DecidableRel (monoSubgraph G c).Adj :=
  fun _ _ ↦ instDecidableAnd

private def cutSubgraph {V : Type*} (G : SimpleGraph V) {r : ℕ} (c : V → Fin r) :
    SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

private instance instDecidableRelCutSubgraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) : DecidableRel (cutSubgraph G c).Adj :=
  fun _ _ ↦ instDecidableAnd

private def colorPart {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) (j : Fin r) : Finset V :=
  univ.filter (fun v ↦ c v = j)

private def degIn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (j : Fin r) (v : V) : ℕ :=
  #((G.neighborFinset v).filter (fun u ↦ c u = j))

private lemma sum_card_colorPart {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) :
    ∑ j : Fin r, #(colorPart c j) = Fintype.card V := by
  simpa [colorPart] using (Finset.card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ)
    (fun x _ ↦ mem_univ (c x))).symm

private lemma sum_degIn_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) (v : V) :
    ∑ j : Fin r, degIn G c j v = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree v]
  simpa [degIn] using (Finset.card_eq_sum_card_fiberwise (f := c) (s := G.neighborFinset v)
    (t := univ) (fun x _ ↦ mem_univ (c x))).symm

private lemma monoSubgraph_degree_eq_degIn {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) (v : V) :
    (monoSubgraph G c).degree v = degIn G c (c v) v := by
  rw [← card_neighborFinset_eq_degree]; congr 1; ext u
  rw [mem_neighborFinset, mem_filter, mem_neighborFinset]
  exact and_congr_right fun _ ↦ eq_comm

private lemma sum_degIn_self_eq_twice_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    ∑ v : V, degIn G c (c v) v = 2 * #(monoSubgraph G c).edgeFinset := by
  simpa [monoSubgraph_degree_eq_degIn] using (monoSubgraph G c).sum_degrees_eq_twice_card_edges

private lemma card_edgeFinset_eq_mono_add_cut {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    #G.edgeFinset = #(monoSubgraph G c).edgeFinset + #(cutSubgraph G c).edgeFinset := by
  classical
  have hdisj : Disjoint (monoSubgraph G c).edgeFinset (cutSubgraph G c).edgeFinset := by
    rw [Finset.disjoint_left]; intro e he₁ he₂; induction e using Sym2.ind with | _ x y =>
    exact ((cutSubgraph G c).mem_edgeFinset.mp he₂).2 ((monoSubgraph G c).mem_edgeFinset.mp he₁).2
  have hunion : (monoSubgraph G c).edgeFinset ∪ (cutSubgraph G c).edgeFinset = G.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ x y =>
    rw [mem_union, mem_edgeFinset, mem_edgeFinset, mem_edgeFinset]
    change (G.Adj x y ∧ c x = c y) ∨ (G.Adj x y ∧ c x ≠ c y) ↔ G.Adj x y
    by_cases h : c x = c y <;> simp [h]
  rw [← hunion, card_union_of_disjoint hdisj]

private lemma degIn_self_le_of_min_monoSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} {c : V → Fin r}
    (hmin : ∀ c' : V → Fin r, #(monoSubgraph G c).edgeFinset ≤ #(monoSubgraph G c').edgeFinset)
    (v : V) (j : Fin r) :
    degIn G c (c v) v ≤ degIn G c j v := by
  classical
  let c' : V → Fin r := Function.update c v j
  have hdel_card :
      #((monoSubgraph G c).deleteIncidenceSet v).edgeFinset =
        #((monoSubgraph G c').deleteIncidenceSet v).edgeFinset := by
    rw [edgeFinset_deleteIncidenceSet_eq_filter, edgeFinset_deleteIncidenceSet_eq_filter]
    congr 1
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [mem_filter, mem_edgeFinset, Sym2.mem_iff, not_or]
    refine and_congr_left fun ⟨hvx, hvy⟩ ↦ ?_
    have hx' : c' x = c x := Function.update_of_ne (Ne.symm hvx) j c
    have hy' : c' y = c y := Function.update_of_ne (Ne.symm hvy) j c
    change (G.Adj x y ∧ c x = c y) ↔ G.Adj x y ∧ c' x = c' y
    rw [hx', hy']
  have hcard_eq (c₀ : V → Fin r) :
      #(monoSubgraph G c₀).edgeFinset =
        #((monoSubgraph G c₀).deleteIncidenceSet v).edgeFinset + degIn G c₀ (c₀ v) v := by
    have hsub := (monoSubgraph G c₀).card_edgeFinset_deleteIncidenceSet v
    have hle : (monoSubgraph G c₀).degree v ≤ #(monoSubgraph G c₀).edgeFinset := by
      rw [← card_incidenceFinset_eq_degree]
      exact card_le_card ((monoSubgraph G c₀).incidenceFinset_subset v)
    rw [monoSubgraph_degree_eq_degIn] at hsub hle
    omega
  have hdeg_c' : degIn G c' (c' v) v = degIn G c j v := by
    have hcv : c' v = j := Function.update_self v j c
    rw [hcv]
    dsimp [degIn]
    congr 1
    refine filter_congr fun u hu ↦ ?_
    rw [mem_neighborFinset] at hu
    simp [c', (G.ne_of_adj hu).symm]
  have hcmp := hmin c'
  rw [hcard_eq c, hcard_eq c', hdel_card, hdeg_c'] at hcmp
  omega

private lemma abs_card_colorPart_sub_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (c : V → Fin r) {μ η₀ ε : ℝ}
    (hμ : 0 ≤ μ) (hsum_param : η₀ + 2 * ε ≤ μ ^ 2)
    (hedges : (1 - 1 / (r : ℝ) - η₀) * (Fintype.card V : ℝ) ^ 2 ≤ 2 * (#G.edgeFinset : ℝ))
    (hmono : (#(monoSubgraph G c).edgeFinset : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2)
    (j : Fin r) :
    |(#(colorPart c j) : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| ≤ μ * (Fintype.card V : ℝ) := by
  classical
  let m : ℕ := Fintype.card V
  have hcut_deg (v : V) : (cutSubgraph G c).degree v ≤ m - #(colorPart c (c v)) := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : (cutSubgraph G c).neighborFinset v ⊆ univ \ colorPart c (c v) := by
      intro u hu
      rw [mem_neighborFinset] at hu
      exact mem_sdiff.mpr ⟨mem_univ u, fun hmem ↦ hu.2 (mem_filter.mp hmem).2.symm⟩
    exact (card_le_card hsub).trans_eq (by rw [card_sdiff_of_subset (subset_univ _), card_univ])
  have hcut_sum_nat : 2 * #(cutSubgraph G c).edgeFinset ≤
      ∑ i : Fin r, #(colorPart c i) * (m - #(colorPart c i)) := by
    rw [← (cutSubgraph G c).sum_degrees_eq_twice_card_edges]
    calc ∑ v : V, (cutSubgraph G c).degree v
        ≤ ∑ v : V, (m - #(colorPart c (c v))) := sum_le_sum fun v _ ↦ hcut_deg v
      _ = ∑ i : Fin r, ∑ v ∈ colorPart c i, (m - #(colorPart c (c v))) := by
        simpa [colorPart] using (Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := c)
          (fun x _ ↦ mem_univ (c x)) (fun v ↦ m - #(colorPart c (c v)))).symm
      _ = ∑ i : Fin r, #(colorPart c i) * (m - #(colorPart c i)) :=
        sum_congr rfl fun i _ ↦ by
          rw [sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2], sum_const, smul_eq_mul]
  have hpart_sum : ∑ i : Fin r, (#(colorPart c i) : ℝ) = (m : ℝ) := by
    exact_mod_cast sum_card_colorPart c
  have hcut_real : 2 * ((#G.edgeFinset : ℝ) - (#(monoSubgraph G c).edgeFinset : ℝ)) ≤
      (m : ℝ) ^ 2 - ∑ i : Fin r, (#(colorPart c i) : ℝ) ^ 2 := by
    have hcast : (#G.edgeFinset : ℝ) =
        (#(monoSubgraph G c).edgeFinset : ℝ) + (#(cutSubgraph G c).edgeFinset : ℝ) := by
      exact_mod_cast card_edgeFinset_eq_mono_add_cut G c
    have h1 : ((2 * #(cutSubgraph G c).edgeFinset : ℕ) : ℝ) ≤
        ((∑ i : Fin r, #(colorPart c i) * (m - #(colorPart c i)) : ℕ) : ℝ) := by
      exact_mod_cast hcut_sum_nat
    push_cast at h1
    have h2 : (2 * (#(cutSubgraph G c).edgeFinset : ℝ)) ≤
        ∑ i : Fin r, (#(colorPart c i) : ℝ) * ((m : ℝ) - (#(colorPart c i) : ℝ)) :=
      h1.trans_eq (sum_congr rfl fun i _ ↦ by rw [Nat.cast_sub (card_le_univ _)])
    have hexpand : ∑ i : Fin r, (#(colorPart c i) : ℝ) * ((m : ℝ) - (#(colorPart c i) : ℝ)) =
        (m : ℝ) ^ 2 - ∑ i : Fin r, (#(colorPart c i) : ℝ) ^ 2 := by
      have hmul_sub : ∀ i : Fin r, (#(colorPart c i) : ℝ) * ((m : ℝ) - (#(colorPart c i) : ℝ)) =
          (m : ℝ) * (#(colorPart c i) : ℝ) - (#(colorPart c i) : ℝ) ^ 2 := fun _ ↦ by ring
      simp_rw [hmul_sub, sum_sub_distrib, ← mul_sum, hpart_sum, sq]
    linarith
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hvar_eq : ∑ i : Fin r, ((#(colorPart c i) : ℝ) - (m : ℝ) / (r : ℝ)) ^ 2 =
      (∑ i : Fin r, (#(colorPart c i) : ℝ) ^ 2) - (m : ℝ) ^ 2 / (r : ℝ) := by
    have hterm : ∀ i : Fin r, ((#(colorPart c i) : ℝ) - (m : ℝ) / (r : ℝ)) ^ 2 =
        (#(colorPart c i) : ℝ) ^ 2 - 2 * ((m : ℝ) / (r : ℝ)) * (#(colorPart c i) : ℝ) +
          ((m : ℝ) / (r : ℝ)) ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hpart_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hr_ne]
    ring
  have hvar_le : ∑ i : Fin r, ((#(colorPart c i) : ℝ) - (m : ℝ) / (r : ℝ)) ^ 2 ≤
      (μ * (m : ℝ)) ^ 2 := by
    have hparam_m : (η₀ + 2 * ε) * (m : ℝ) ^ 2 ≤ μ ^ 2 * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hsum_param (sq_nonneg (m : ℝ))
    have h1mr : (1 - 1 / (r : ℝ) - η₀) * (m : ℝ) ^ 2 =
        (m : ℝ) ^ 2 - (m : ℝ) ^ 2 / (r : ℝ) - η₀ * (m : ℝ) ^ 2 := by ring
    have hmu2 : (μ * (m : ℝ)) ^ 2 = μ ^ 2 * (m : ℝ) ^ 2 := by ring
    dsimp only [m] at *
    linarith
  have hsingle : ((#(colorPart c j) : ℝ) - (m : ℝ) / (r : ℝ)) ^ 2 ≤ (μ * (m : ℝ)) ^ 2 :=
    (single_le_sum (f := fun i : Fin r ↦ ((#(colorPart c i) : ℝ) - (m : ℝ) / (r : ℝ)) ^ 2)
      (fun i _ ↦ sq_nonneg _) (mem_univ j)).trans hvar_le
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsingle (mul_nonneg hμ (Nat.cast_nonneg m)))

private lemma card_colorPart_sdiff_neighborFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) {μ η₀ : ℝ}
    (hη₀_le : η₀ ≤ μ) {v : V} {j : Fin r} (hj : j ≠ c v)
    (hgood : (degIn G c (c v) v : ℝ) < μ * (Fintype.card V : ℝ))
    (hpart : |(#(colorPart c (c v)) : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| ≤
      μ * (Fintype.card V : ℝ))
    (hdeg : (1 - 1 / (r : ℝ) - η₀) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    (#(colorPart c j \ G.neighborFinset v) : ℝ) ≤ 3 * μ * (Fintype.card V : ℝ) := by
  let m : ℕ := Fintype.card V
  have hsub : colorPart c j \ G.neighborFinset v ⊆
      (univ \ colorPart c (c v)) \ (G.neighborFinset v \ colorPart c (c v)) := by
    intro z hz
    obtain ⟨hz_j, hz_not_nb⟩ := mem_sdiff.mp hz
    have hcz : c z = j := (mem_filter.mp hz_j).2
    refine mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ z, ?_⟩, fun hz_in ↦ hz_not_nb (mem_sdiff.mp hz_in).1⟩
    exact fun hz_cv ↦ hj (hcz.symm.trans (mem_filter.mp hz_cv).2)
  have hnb_sub : G.neighborFinset v \ colorPart c (c v) ⊆ univ \ colorPart c (c v) :=
    sdiff_subset_sdiff (subset_univ _) Subset.rfl
  have hcard_nb_sdiff :
      #(G.neighborFinset v \ colorPart c (c v)) = G.degree v - degIn G c (c v) v := by
    have hinter : G.neighborFinset v ∩ colorPart c (c v) =
        (G.neighborFinset v).filter (fun u ↦ c u = c v) := by ext u; simp [colorPart]
    have hadd := card_sdiff_add_card_inter (G.neighborFinset v) (colorPart c (c v))
    rw [hinter, card_neighborFinset_eq_degree] at hadd
    change #(G.neighborFinset v \ colorPart c (c v)) + degIn G c (c v) v = G.degree v at hadd
    omega
  have hcard_le_nat : #(colorPart c j \ G.neighborFinset v) ≤
      (m - #(colorPart c (c v))) - (G.degree v - degIn G c (c v) v) := by
    calc #(colorPart c j \ G.neighborFinset v)
        ≤ #((univ \ colorPart c (c v)) \ (G.neighborFinset v \ colorPart c (c v))) :=
          card_le_card hsub
      _ = (m - #(colorPart c (c v))) - (G.degree v - degIn G c (c v) v) := by
          rw [card_sdiff_of_subset hnb_sub, card_sdiff_of_subset (subset_univ _),
            card_univ, hcard_nb_sdiff]
  have hdegIn_le_deg : degIn G c (c v) v ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]; exact card_filter_le _ _
  have hsub_le_outer : G.degree v - degIn G c (c v) v ≤ m - #(colorPart c (c v)) := by
    have h1 := card_le_card hnb_sub
    rwa [hcard_nb_sdiff, card_sdiff_of_subset (subset_univ _), card_univ] at h1
  have h1 : (#(colorPart c j \ G.neighborFinset v) : ℝ) ≤
      (((m - #(colorPart c (c v))) - (G.degree v - degIn G c (c v) v) : ℕ) : ℝ) := by
    exact_mod_cast hcard_le_nat
  rw [Nat.cast_sub hsub_le_outer, Nat.cast_sub (card_le_univ _), Nat.cast_sub hdegIn_le_deg] at h1
  have hpart_low : (m : ℝ) / (r : ℝ) - μ * (m : ℝ) ≤ (#(colorPart c (c v)) : ℝ) := by
    dsimp only [m] at *; linarith [(abs_le.mp hpart).1]
  have hη₀_m : η₀ * (m : ℝ) ≤ μ * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hη₀_le (Nat.cast_nonneg m)
  have hdiv_eq : (1 - 1 / (r : ℝ) - η₀) * (m : ℝ) =
      (m : ℝ) - (m : ℝ) / (r : ℝ) - η₀ * (m : ℝ) := by ring
  dsimp only [m] at *
  linarith

private lemma cross_degIn_ge_of_min_monoSubgraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr2 : 2 ≤ r) {c : V → Fin r}
    (hmin : ∀ v j, degIn G c (c v) v ≤ degIn G c j v) {μ η₀ : ℝ}
    (hμ_pos : 0 ≤ μ) (hη₀_le : η₀ ≤ μ) (hr3_μ : (r : ℝ) ^ 3 * μ ≤ 1 / 64)
    (hpart_up : ∀ i : Fin r,
      (#(colorPart c i) : ℝ) ≤ (Fintype.card V : ℝ) / (r : ℝ) + μ * (Fintype.card V : ℝ))
    {x : V} (hdeg : (1 - 1 / (r : ℝ) - η₀) * (Fintype.card V : ℝ) ≤ (G.degree x : ℝ))
    {j : Fin r} (hj : j ≠ c x) :
    (1 / (2 * (r : ℝ) ^ 2)) * (Fintype.card V : ℝ) ≤ (degIn G c j x : ℝ) := by
  let m : ℕ := Fintype.card V
  by_cases hhigh : (1 / (2 * (r : ℝ) ^ 2)) * (m : ℝ) ≤ (degIn G c (c x) x : ℝ)
  · exact hhigh.trans (Nat.cast_le.mpr (hmin x j))
  · push Not at hhigh
    let rest : Finset (Fin r) := (univ.erase (c x)).erase j
    have hj_mem : j ∈ (univ : Finset (Fin r)).erase (c x) := mem_erase.mpr ⟨hj, mem_univ j⟩
    have hsum_split : (G.degree x : ℝ) = (degIn G c (c x) x : ℝ) + (degIn G c j x : ℝ) +
        ∑ i ∈ rest, (degIn G c i x : ℝ) := by
      have hnat := sum_degIn_eq_degree G c x
      have h1 := (add_sum_erase univ (fun i ↦ degIn G c i x) (mem_univ (c x))).symm
      have h2 := (add_sum_erase (univ.erase (c x)) (fun i ↦ degIn G c i x) hj_mem).symm
      have htot : G.degree x = degIn G c (c x) x + degIn G c j x + ∑ i ∈ rest, degIn G c i x := by
        dsimp only [rest]; omega
      exact_mod_cast htot
    have hdegIn_le_part (i : Fin r) : (degIn G c i x : ℝ) ≤ (#(colorPart c i) : ℝ) :=
      Nat.cast_le.mpr (card_le_card fun u hu ↦ mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩)
    have hrest_card : (#rest : ℝ) = (r : ℝ) - 2 := by
      have hc2 : #rest = r - 2 := by
        dsimp [rest]
        rw [card_erase_of_mem hj_mem, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      rw [hc2, Nat.cast_sub hr2, Nat.cast_ofNat]
    have hrest_sum : ∑ i ∈ rest, (degIn G c i x : ℝ) ≤
        ((r : ℝ) - 2) * ((m : ℝ) / (r : ℝ) + μ * (m : ℝ)) := by
      calc ∑ i ∈ rest, (degIn G c i x : ℝ)
          ≤ ∑ _i ∈ rest, ((m : ℝ) / (r : ℝ) + μ * (m : ℝ)) :=
            sum_le_sum fun i _ ↦ (hdegIn_le_part i).trans (hpart_up i)
        _ = ((r : ℝ) - 2) * ((m : ℝ) / (r : ℝ) + μ * (m : ℝ)) := by
            rw [sum_const, nsmul_eq_mul, hrest_card]
    have hr_pos : (0 : ℝ) < r := by positivity
    have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    have hcoeff : 1 / (2 * (r : ℝ) ^ 2) ≤
        (1 - 1 / (r : ℝ) - η₀) - 1 / (2 * (r : ℝ) ^ 2) - ((r : ℝ) - 2) * (1 / (r : ℝ) + μ) := by
      have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hr2_pos
      have hlhs : (r : ℝ) ^ 2 * (1 / (2 * (r : ℝ) ^ 2)) = 1 / 2 := by field_simp [hr_pos.ne']
      have hrhs : (r : ℝ) ^ 2 * ((1 - 1 / (r : ℝ) - η₀) - 1 / (2 * (r : ℝ) ^ 2) -
            ((r : ℝ) - 2) * (1 / (r : ℝ) + μ)) =
          (r : ℝ) - 1 / 2 - (r : ℝ) ^ 2 * η₀ - (r : ℝ) ^ 2 * ((r : ℝ) - 2) * μ := by
        field_simp [hr_pos.ne']; ring
      have h1 : (r : ℝ) ^ 2 * η₀ ≤ (r : ℝ) ^ 2 * μ :=
        mul_le_mul_of_nonneg_left hη₀_le hr2_pos.le
      have h2 : (r : ℝ) ^ 2 * μ + (r : ℝ) ^ 2 * ((r : ℝ) - 2) * μ ≤ (r : ℝ) ^ 3 * μ := by
        nlinarith [hμ_pos, hr2_pos]
      linarith
    have hcoeff_m := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg m)
    have hprod_expand : ((r : ℝ) - 2) * ((m : ℝ) / (r : ℝ) + μ * (m : ℝ)) =
        ((r : ℝ) - 2) * (1 / (r : ℝ) + μ) * (m : ℝ) := by ring
    dsimp only [m] at *
    linarith

private lemma card_sub_one_le_card_erase {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    #s - 1 ≤ #(s.erase a) := by
  by_cases ha : a ∈ s
  · rw [card_erase_of_mem ha]
  · rw [erase_eq_of_notMem ha]; omega

private lemma exists_initial_part_with_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hr2 : 2 ≤ r) (ht2 : 2 ≤ t)
    (c : V → Fin r) {μ : ℝ} (hμ_def : μ = 1 / (32 * (r : ℝ) ^ 3 * (t : ℝ)))
    (hm_large : 4 * r ^ 2 * t + 4 * r * t + 1 ≤ Fintype.card V) {B_bad : Finset V}
    (hB_def : ∀ v : V, v ∈ B_bad ↔ μ * (Fintype.card V : ℝ) ≤ (degIn G c (c v) v : ℝ))
    (hB_card : (#B_bad : ℝ) ≤ (μ / 2) * (Fintype.card V : ℝ))
    (hpart_low : ∀ j : Fin r,
      (Fintype.card V : ℝ) / (r : ℝ) - μ * (Fintype.card V : ℝ) ≤ (#(colorPart c j) : ℝ))
    {x₀ y₀ : V} (hadj₀ : G.Adj x₀ y₀) (hc₀ : c x₀ = c y₀) :
    ∃ (i₀ : Fin r) (x y : V) (A₀ : Finset V),
      G.Adj x y ∧ c x = i₀ ∧ x ∈ A₀ ∧ y ∈ A₀ ∧ A₀ ⊆ colorPart c i₀ ∧ #A₀ = t ∧
      ∀ u ∈ A₀.erase x, u ∉ B_bad := by
  let m : ℕ := Fintype.card V
  let i₀ : Fin r := c x₀
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hμ_pos : 0 < μ := by rw [hμ_def]; positivity
  have hgood_edge : ∃ x y : V, G.Adj x y ∧ c x = i₀ ∧ c y = i₀ ∧ y ∉ B_bad := by
    by_cases hy₀ : y₀ ∈ B_bad
    · have hdeg_ge : μ * (m : ℝ) ≤ (degIn G c i₀ y₀ : ℝ) := by
        have h1 := (hB_def y₀).mp hy₀; rwa [← hc₀] at h1
      have hμm_pos : 0 < μ * (m : ℝ) := mul_pos hμ_pos hm_pos
      have hlt_deg : #B_bad < #((G.neighborFinset y₀).filter (fun u ↦ c u = i₀)) := by
        have hlt_real : (#B_bad : ℝ) < (degIn G c i₀ y₀ : ℝ) := by
          dsimp only [m] at *; linarith
        exact_mod_cast hlt_real
      have hne_sdiff : (((G.neighborFinset y₀).filter (fun u ↦ c u = i₀)) \ B_bad).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
        exact not_le_of_gt hlt_deg (card_le_card hempty)
      obtain ⟨y', hy'⟩ := hne_sdiff
      obtain ⟨hy'_in, hy'_good⟩ := mem_sdiff.mp hy'
      obtain ⟨hy'_nb, hy'_c⟩ := mem_filter.mp hy'_in
      rw [mem_neighborFinset] at hy'_nb
      exact ⟨y₀, y', hy'_nb, hc₀.symm, hy'_c, hy'_good⟩
    · exact ⟨x₀, y₀, hadj₀, rfl, hc₀.symm, hy₀⟩
  obtain ⟨x, y, hxy, hcx, hcy, hy_good⟩ := hgood_edge
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  let pool : Finset V := ((colorPart c i₀ \ B_bad).erase x).erase y
  have hpool_ge : t - 2 ≤ #pool := by
    have h1 : #(colorPart c i₀) - #B_bad ≤ #(colorPart c i₀ \ B_bad) :=
      le_card_sdiff B_bad (colorPart c i₀)
    have ha := card_sub_one_le_card_erase (colorPart c i₀ \ B_bad) x
    have hb := card_sub_one_le_card_erase ((colorPart c i₀ \ B_bad).erase x) y
    have h2 : #(colorPart c i₀ \ B_bad) - 2 ≤ #pool := by dsimp only [pool]; omega
    have hr_pos : (0 : ℝ) < r := by positivity
    have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    have ht_ge2 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    have hμ_bound : (3 / 2 : ℝ) * μ ≤ 1 / (2 * (r : ℝ)) := by
      rw [hμ_def, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have hr3 : (r : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith [sq_nonneg (r : ℝ)]
      nlinarith
    have hm_t : (2 * (r : ℝ)) * (t : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show 2 * r * t ≤ m by nlinarith)
    have hdiff_real : (t : ℝ) ≤ (#(colorPart c i₀) : ℝ) - (#B_bad : ℝ) := by
      have hlow := hpart_low i₀
      have hmul := mul_le_mul_of_nonneg_right hμ_bound hm_pos.le
      have hsub_half : (m : ℝ) / (r : ℝ) - (m : ℝ) / (2 * (r : ℝ)) =
          (1 / (2 * (r : ℝ))) * (m : ℝ) := by field_simp [hr_pos.ne']; ring
      have ht_le_div : (t : ℝ) ≤ (m : ℝ) / (2 * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      dsimp only [m] at *
      linarith
    have hdiff_nat : t ≤ #(colorPart c i₀) - #B_bad := by
      by_cases hle : #B_bad ≤ #(colorPart c i₀)
      · rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hle]; exact hdiff_real
      · have hlt : (#(colorPart c i₀) : ℝ) < (#B_bad : ℝ) := by exact_mod_cast not_le.mp hle
        linarith
    omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := exists_subset_card_eq hpool_ge
  let A₀ : Finset V := insert x (insert y S₀)
  have hy_not_S₀ : y ∉ S₀ := fun hyS ↦ (mem_erase.mp (hS₀_sub hyS)).1 rfl
  have hx_not_S₀ : x ∉ S₀ := fun hxS ↦ (mem_erase.mp (mem_erase.mp (hS₀_sub hxS)).2).1 rfl
  have hx_not_ins : x ∉ insert y S₀ := by
    rw [mem_insert]
    rintro (rfl | hxS)
    · exact hxy_ne rfl
    · exact hx_not_S₀ hxS
  have hA₀_card : #A₀ = t := by
    dsimp [A₀]; rw [card_insert_of_notMem hx_not_ins, card_insert_of_notMem hy_not_S₀, hS₀_card]
    omega
  have hA₀_sub : A₀ ⊆ colorPart c i₀ := by
    intro u hu
    simp only [A₀, mem_insert] at hu
    rcases hu with rfl | rfl | huS
    · exact mem_filter.mpr ⟨mem_univ u, hcx⟩
    · exact mem_filter.mpr ⟨mem_univ u, hcy⟩
    · exact (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase (hS₀_sub huS)))).1
  refine ⟨i₀, x, y, A₀, hxy, hcx, mem_insert_self x _, mem_insert_of_mem (mem_insert_self y S₀),
    hA₀_sub, hA₀_card, fun u hu ↦ ?_⟩
  obtain ⟨hu_ne_x, hu_in⟩ := mem_erase.mp hu
  simp only [A₀, mem_insert] at hu_in
  rcases hu_in with rfl | rfl | huS
  · exact (hu_ne_x rfl).elim
  · exact hy_good
  · exact (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase (hS₀_sub huS)))).2

private lemma exists_next_part_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hr2 : 2 ≤ r)
    (c : V → Fin r) {μ : ℝ} (hμ_def : μ = 1 / (32 * (r : ℝ) ^ 3 * (t : ℝ)))
    (hm_large : 4 * r ^ 2 * t + 4 * r * t + 1 ≤ Fintype.card V) {B_bad : Finset V}
    (hB_card : (#B_bad : ℝ) ≤ (μ / 2) * (Fintype.card V : ℝ))
    (hmiss : ∀ ⦃u : V⦄, u ∉ B_bad → ∀ ⦃j : Fin r⦄, j ≠ c u →
      (#(colorPart c j \ G.neighborFinset u) : ℝ) ≤ 3 * μ * (Fintype.card V : ℝ))
    (hcross : ∀ (z : V) ⦃j : Fin r⦄, j ≠ c z →
      (1 / (2 * (r : ℝ) ^ 2)) * (Fintype.card V : ℝ) ≤ (degIn G c j z : ℝ))
    {x : V} {j₀ : Fin r} (hj₀_ne_cx : j₀ ≠ c x) (A : Fin r → Finset V)
    (hAi_le : ∀ i : Fin r, #((A i).erase x) ≤ t)
    (hAi_good : ∀ i : Fin r, i ≠ j₀ → ∀ u ∈ (A i).erase x, u ∉ B_bad ∧ c u ≠ j₀) :
    ∃ T₀ : Finset V, T₀ ⊆ colorPart c j₀ \ B_bad ∧ #T₀ = t ∧
      ∀ w ∈ T₀, ∀ i : Fin r, i ≠ j₀ → ∀ u ∈ A i, G.Adj u w := by
  let m : ℕ := Fintype.card V
  let goodPrev : Finset V := (univ.erase j₀).biUnion (fun i ↦ (A i).erase x)
  let startSet : Finset V := ((G.neighborFinset x).filter (fun w ↦ c w = j₀)) \ B_bad
  let badMiss : Finset V := goodPrev.biUnion (fun u ↦ colorPart c j₀ \ G.neighborFinset u)
  let cand : Finset V :=
    (colorPart c j₀ \ B_bad).filter (fun w ↦ ∀ i : Fin r, i ≠ j₀ → ∀ u ∈ A i, G.Adj u w)
  have hsub_cand : startSet \ badMiss ⊆ cand := by
    intro w hw
    obtain ⟨hw_start, hw_not_miss⟩ := mem_sdiff.mp hw
    obtain ⟨hw_nb_x, hw_good⟩ := mem_sdiff.mp hw_start
    obtain ⟨hw_x, hcw⟩ := mem_filter.mp hw_nb_x
    rw [mem_neighborFinset] at hw_x
    have hw_part : w ∈ colorPart c j₀ := mem_filter.mpr ⟨mem_univ w, hcw⟩
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw_part, hw_good⟩, fun i hi_ne u huA ↦ ?_⟩
    by_cases hux : u = x
    · exact hux ▸ hw_x
    · have hu_prev : u ∈ goodPrev :=
        mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi_ne, mem_univ i⟩, mem_erase.mpr ⟨hux, huA⟩⟩
      by_contra hnot_adj
      refine hw_not_miss (mem_biUnion.mpr ⟨u, hu_prev, mem_sdiff.mpr ⟨hw_part, ?_⟩⟩)
      rwa [mem_neighborFinset]
  have hgoodPrev_props : ∀ u ∈ goodPrev, u ∉ B_bad ∧ c u ≠ j₀ := by
    intro u hu
    obtain ⟨i, hi_er, hu_er⟩ := mem_biUnion.mp hu
    exact hAi_good i (mem_erase.mp hi_er).1 u hu_er
  have hgoodPrev_card : #goodPrev ≤ r * t := by
    calc #goodPrev ≤ ∑ i ∈ univ.erase j₀, #((A i).erase x) := card_biUnion_le
      _ ≤ ∑ _i ∈ univ.erase j₀, t := sum_le_sum fun i _ ↦ hAi_le i
      _ = #(univ.erase j₀) * t := by rw [sum_const, smul_eq_mul]
      _ ≤ r * t := Nat.mul_le_mul_right t (card_erase_le.trans_eq (by simp))
  have hmiss_card : (#badMiss : ℝ) ≤ 3 * (r : ℝ) * (t : ℝ) * μ * (m : ℝ) := by
    have h1_r : (#badMiss : ℝ) ≤
        ∑ u ∈ goodPrev, (#(colorPart c j₀ \ G.neighborFinset u) : ℝ) := by
      exact_mod_cast (card_biUnion_le :
        #badMiss ≤ ∑ u ∈ goodPrev, #(colorPart c j₀ \ G.neighborFinset u))
    have h2_r : ∑ u ∈ goodPrev, (#(colorPart c j₀ \ G.neighborFinset u) : ℝ) ≤
        (#goodPrev : ℝ) * (3 * μ * (m : ℝ)) := by
      calc ∑ u ∈ goodPrev, (#(colorPart c j₀ \ G.neighborFinset u) : ℝ)
          ≤ ∑ _u ∈ goodPrev, (3 * μ * (m : ℝ)) := sum_le_sum fun u hu ↦
            hmiss (hgoodPrev_props u hu).1 (hgoodPrev_props u hu).2.symm
        _ = (#goodPrev : ℝ) * (3 * μ * (m : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    have hμ_nn : 0 ≤ μ := by rw [hμ_def]; positivity
    have hgp_r : (#goodPrev : ℝ) ≤ (r : ℝ) * (t : ℝ) := by exact_mod_cast hgoodPrev_card
    have hmul := mul_le_mul_of_nonneg_right hgp_r (show 0 ≤ 3 * μ * (m : ℝ) by positivity)
    linarith
  have hcand_ge : t ≤ #cand := by
    by_cases ht0 : t = 0
    · omega
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht0
    have hr_pos : (0 : ℝ) < r := by positivity
    have hcross_x : (1 / (2 * (r : ℝ) ^ 2)) * (m : ℝ) ≤ (degIn G c j₀ x : ℝ) :=
      hcross x hj₀_ne_cx
    have hμ_sum : μ / 2 + 3 * (r : ℝ) * (t : ℝ) * μ ≤ 1 / (4 * (r : ℝ) ^ 2) := by
      rw [hμ_def]
      have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero ht0
      have hrt_ge1 : (1 : ℝ) ≤ 2 * (r : ℝ) * (t : ℝ) := by nlinarith
      have hd : 0 ≤ 1 / (32 * (r : ℝ) ^ 3 * (t : ℝ)) := by positivity
      have h1 : (1 / (32 * (r : ℝ) ^ 3 * (t : ℝ))) / 2 ≤
          (r : ℝ) * (t : ℝ) * (1 / (32 * (r : ℝ) ^ 3 * (t : ℝ))) := by nlinarith
      have h2 : 4 * (r : ℝ) * (t : ℝ) * (1 / (32 * (r : ℝ) ^ 3 * (t : ℝ))) =
          1 / (8 * (r : ℝ) ^ 2) := by field_simp [hr_pos.ne', ht_pos.ne']; ring
      have h3 : 1 / (8 * (r : ℝ) ^ 2) ≤ 1 / (4 * (r : ℝ) ^ 2) := by gcongr; norm_num
      linarith
    have hm_t : 4 * (r : ℝ) ^ 2 * (t : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show 4 * r ^ 2 * t ≤ m by omega)
    have ht_real : (t : ℝ) ≤ (degIn G c j₀ x : ℝ) - (#B_bad : ℝ) - (#badMiss : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hμ_sum (Nat.cast_nonneg m)
      have hdiff : (1 / (2 * (r : ℝ) ^ 2)) * (m : ℝ) - (1 / (4 * (r : ℝ) ^ 2)) * (m : ℝ) =
          (1 / (4 * (r : ℝ) ^ 2)) * (m : ℝ) := by field_simp [hr_pos.ne']; ring
      have hdiv : (1 / (4 * (r : ℝ) ^ 2)) * (4 * (r : ℝ) ^ 2 * (t : ℝ)) = (t : ℝ) := by
        field_simp [hr_pos.ne']
      have hq_pos : (0 : ℝ) ≤ 1 / (4 * (r : ℝ) ^ 2) := by positivity
      have ht_le_q : (t : ℝ) ≤ (1 / (4 * (r : ℝ) ^ 2)) * (m : ℝ) := by nlinarith
      dsimp only [m] at *; linarith
    have hstart_ge : degIn G c j₀ x - #B_bad ≤ #startSet :=
      le_card_sdiff B_bad ((G.neighborFinset x).filter (fun w ↦ c w = j₀))
    have hsdiff_ge : #startSet - #badMiss ≤ #(startSet \ badMiss) := le_card_sdiff badMiss startSet
    have hcand_ge_sdiff : #(startSet \ badMiss) ≤ #cand := card_le_card hsub_cand
    by_cases hB_le : #B_bad ≤ degIn G c j₀ x
    · by_cases hM_le : #badMiss ≤ degIn G c j₀ x - #B_bad
      · have hnat_le : t ≤ degIn G c j₀ x - #B_bad - #badMiss := by
          rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hM_le, Nat.cast_sub hB_le]; exact ht_real
        omega
      · have hlt : ((degIn G c j₀ x - #B_bad : ℕ) : ℝ) < (#badMiss : ℝ) := by
          exact_mod_cast not_le.mp hM_le
        rw [Nat.cast_sub hB_le] at hlt; linarith
    · have hlt : (degIn G c j₀ x : ℝ) < (#B_bad : ℝ) := by exact_mod_cast not_le.mp hB_le
      linarith
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq hcand_ge
  exact ⟨T₀, hT₀_sub.trans (filter_subset _ _), hT₀_card,
    fun w hw ↦ (mem_filter.mp (hT₀_sub hw)).2⟩

private lemma exists_complete_multipartite_parts_of_initial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hr2 : 2 ≤ r)
    (c : V → Fin r) {μ : ℝ} (hμ_def : μ = 1 / (32 * (r : ℝ) ^ 3 * (t : ℝ)))
    (hm_large : 4 * r ^ 2 * t + 4 * r * t + 1 ≤ Fintype.card V) {B_bad : Finset V}
    (hB_card : (#B_bad : ℝ) ≤ (μ / 2) * (Fintype.card V : ℝ))
    (hmiss : ∀ ⦃u : V⦄, u ∉ B_bad → ∀ ⦃j : Fin r⦄, j ≠ c u →
      (#(colorPart c j \ G.neighborFinset u) : ℝ) ≤ 3 * μ * (Fintype.card V : ℝ))
    (hcross : ∀ (z : V) ⦃j : Fin r⦄, j ≠ c z →
      (1 / (2 * (r : ℝ) ^ 2)) * (Fintype.card V : ℝ) ≤ (degIn G c j z : ℝ))
    {i₀ : Fin r} {x : V} {A₀ : Finset V}
    (hcx : c x = i₀) (hA₀_sub : A₀ ⊆ colorPart c i₀) (hA₀_card : #A₀ = t)
    (hA₀_good : ∀ u ∈ A₀.erase x, u ∉ B_bad) :
    ∃ A : Fin r → Finset V,
      A i₀ = A₀ ∧ (∀ j : Fin r, A j ⊆ colorPart c j) ∧ (∀ j : Fin r, #(A j) = t) ∧
      (∀ ⦃i j : Fin r⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → G.Adj u v) := by
  suffices hind : ∀ k : ℕ, k ≤ r →
      ∃ A : Fin r → Finset V,
        A i₀ = A₀ ∧
        (∀ j : Fin r, j ≠ i₀ → j.1 < k → A j ⊆ colorPart c j \ B_bad ∧ #(A j) = t) ∧
        (∀ j : Fin r, j ≠ i₀ → k ≤ j.1 → A j = ∅) ∧
        (∀ ⦃i j : Fin r⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → G.Adj u v) by
    obtain ⟨A, hAi₀, hlt, _, hcomp⟩ := hind r le_rfl
    refine ⟨A, hAi₀, fun j ↦ ?_, fun j ↦ ?_, hcomp⟩
    · by_cases hj : j = i₀; · exact hj ▸ hAi₀ ▸ hA₀_sub
      · exact (hlt j hj j.2).1.trans sdiff_subset
    · by_cases hj : j = i₀; · exact hj ▸ hAi₀ ▸ hA₀_card
      · exact (hlt j hj j.2).2
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun j ↦ if j = i₀ then A₀ else ∅, by simp, fun j _ hjlt ↦ ?_,
      fun j hj _ ↦ by simp [hj], fun i j hij u hu v hv ↦ ?_⟩
    · exact (Nat.not_lt_zero j.1 hjlt).elim
    · by_cases hi : i = i₀
      · simp [show j ≠ i₀ from fun h ↦ hij (hi.trans h.symm)] at hv
      · simp [hi] at hu
  | succ k ih =>
    intro hk_le
    obtain ⟨A, hAi₀, hlt, hge, hcomp⟩ := ih (Nat.le_of_succ_le hk_le)
    let j₀ : Fin r := ⟨k, hk_le⟩
    by_cases hj₀_eq : j₀ = i₀
    · refine ⟨A, hAi₀, fun j hj hj_lt ↦ ?_, fun j hj hj_ge ↦ hge j hj (by omega), hcomp⟩
      have hj_ne_k : j.1 ≠ k := fun hval ↦ hj (hj₀_eq ▸ Fin.ext hval)
      exact hlt j hj (by omega)
    · obtain ⟨T₀, hT₀_sub, hT₀_card, hT₀_adj⟩ :=
        exists_next_part_subset G hr2 c hμ_def hm_large hB_card hmiss hcross
          (by rwa [hcx]) A
          (fun i ↦ card_erase_le.trans (by
            by_cases hi₀ : i = i₀; · rw [hi₀, hAi₀, hA₀_card]
            · by_cases hik : i.1 < k; · rw [(hlt i hi₀ hik).2]
              · rw [hge i hi₀ (Nat.le_of_not_lt hik), card_empty]; exact Nat.zero_le t))
          (fun i hi_ne_j₀ u hu_er ↦ by
            obtain ⟨hu_ne_x, huA⟩ := mem_erase.mp hu_er
            by_cases hi₀ : i = i₀
            · rw [hi₀] at hi_ne_j₀; rw [hi₀, hAi₀] at huA
              exact ⟨hA₀_good u (mem_erase.mpr ⟨hu_ne_x, huA⟩),
                (mem_filter.mp (hA₀_sub huA)).2 ▸ hi_ne_j₀⟩
            · by_cases hik : i.1 < k
              · obtain ⟨hu_part, hu_good⟩ := mem_sdiff.mp ((hlt i hi₀ hik).1 huA)
                exact ⟨hu_good, (mem_filter.mp hu_part).2 ▸ hi_ne_j₀⟩
              · rw [hge i hi₀ (Nat.le_of_not_lt hik)] at huA; exact (notMem_empty u huA).elim)
      let A' : Fin r → Finset V := Function.update A j₀ T₀
      refine ⟨A', ?_, ?_, ?_, ?_⟩
      · dsimp [A']; rw [Function.update_of_ne (Ne.symm hj₀_eq), hAi₀]
      · intro j hj_ne_i₀ hj_lt; dsimp [A']
        by_cases hjj₀ : j = j₀
        · subst hjj₀; rw [Function.update_self]; exact ⟨hT₀_sub, hT₀_card⟩
        · rw [Function.update_of_ne hjj₀]
          have hj_ne_k : j.1 ≠ k := fun hval ↦ hjj₀ (Fin.ext hval)
          exact hlt j hj_ne_i₀ (by omega)
      · intro j hj_ne_i₀ hj_ge
        have hjj₀ : j ≠ j₀ := fun h ↦ by have : j.1 = k := congrArg Fin.val h; omega
        dsimp [A']; rw [Function.update_of_ne hjj₀]; exact hge j hj_ne_i₀ (by omega)
      · intro i j hij u hu v hv; dsimp [A'] at hu hv
        by_cases hij₀ : i = j₀
        · subst hij₀; have hjj₀ : j ≠ j₀ := hij.symm
          rw [Function.update_self] at hu; rw [Function.update_of_ne hjj₀] at hv
          exact (hT₀_adj u hu j hjj₀ v hv).symm
        · rw [Function.update_of_ne hij₀] at hu
          by_cases hjj₀ : j = j₀
          · subst hjj₀; rw [Function.update_self] at hv; exact hT₀_adj v hv i hij₀ u hu
          · rw [Function.update_of_ne hjj₀] at hv; exact hcomp hij hu hv

/-- **Simonovits's minimum-degree chromatic threshold theorem for color-critical graphs.** Let `H`
be a finite color-critical simple graph with chromatic number `χ(H) = r + 1` (`1 ≤ r`). There exist
`η > 0` and `M₀ : ℕ` such that every `H`-free finite simple graph `G` on at least `M₀` vertices with
minimum degree at least `(1 - 1 / r - η) * |V|` is properly `r`-colorable. -/
theorem IsColorCritical.exists_colorable_of_minDegree
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ}
    (hH : H.IsColorCritical) (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ η : ℝ, 0 < η ∧ ∃ M₀ : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      M₀ ≤ Fintype.card V → H.Free G →
      (∀ v : V, (1 - 1 / (r : ℝ) - η) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      G.Colorable r := by
  cases nonempty_fintype W
  rcases eq_or_lt_of_le hr with rfl | hr2_lt
  · refine ⟨1 / 2, by norm_num, max 1 (Fintype.card W),
      fun {V} _ G _ hm hfree ↦ imp_intro ?_⟩
    exact colorable_one_of_isColorCritical_free hH hχ G ((le_max_right _ _).trans hm) hfree
  · classical
    have hr2 : 2 ≤ r := hr2_lt
    let t : ℕ := max 2 (Fintype.card W)
    have ht2 : 2 ≤ t := le_max_left 2 _
    have htW : Fintype.card W ≤ t := le_max_right 2 _
    let μ : ℝ := 1 / (32 * (r : ℝ) ^ 3 * (t : ℝ))
    have hμ_pos : 0 < μ := by positivity
    let η₀ : ℝ := μ ^ 2 / 2
    let ε : ℝ := μ ^ 2 / 4
    obtain ⟨δ₀, hδ₀_pos, N₀, hstab⟩ :=
      erdos_simonovits_stability_of_chromaticNumber hr hχ (show 0 < ε by positivity)
    let η : ℝ := min η₀ δ₀
    let M₀ : ℕ := max N₀ (4 * r ^ 2 * t + 4 * r * t + 1)
    refine ⟨η, lt_min (by positivity) hδ₀_pos, M₀, fun {V} _ G _ hm hfree hdeg ↦ ?_⟩
    let m : ℕ := Fintype.card V
    have hm_N₀ : N₀ ≤ m := (le_max_left _ _).trans hm
    have hm_large : 4 * r ^ 2 * t + 4 * r * t + 1 ≤ m := (le_max_right _ _).trans hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h2edges : (1 - 1 / (r : ℝ) - η) * (m : ℝ) ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) := by
      have hsum_deg : ∑ _v : V, (1 - 1 / (r : ℝ) - η) * (m : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) :=
        sum_le_sum fun v _ ↦ hdeg v
      rw [sum_const, card_univ, nsmul_eq_mul] at hsum_deg
      have htwice : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      dsimp only [m] at *
      nlinarith
    have hstab_edges : (1 - 1 / (r : ℝ) - δ₀) * ((m : ℝ) ^ 2 / 2) ≤ (#G.edgeFinset : ℝ) := by
      have hη_le : η ≤ δ₀ := min_le_right η₀ δ₀
      nlinarith [sq_nonneg (m : ℝ)]
    obtain ⟨E, _, hE_card, ⟨C₀⟩⟩ := hstab G hm_N₀ hfree hstab_edges
    have hmono_C₀ : (#(monoSubgraph G C₀).edgeFinset : ℝ) ≤ ε * (m : ℝ) ^ 2 := by
      have hsub : (monoSubgraph G C₀).edgeFinset ⊆ E := by
        intro e he
        induction e using Sym2.ind with | _ u v =>
        obtain ⟨huv, hc_eq⟩ := (monoSubgraph G C₀).mem_edgeFinset.mp he
        by_contra hnotE
        exact C₀.valid (deleteEdges_adj.mpr ⟨huv, by simpa [mem_coe] using hnotE⟩) hc_eq
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans hE_card
    have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    obtain ⟨c, -, hc_min⟩ :=
      exists_min_image (univ : Finset (V → Fin r)) (fun c' ↦ #(monoSubgraph G c').edgeFinset)
        univ_nonempty
    have hmin_c : ∀ c' : V → Fin r,
        #(monoSubgraph G c).edgeFinset ≤ #(monoSubgraph G c').edgeFinset :=
      fun c' ↦ hc_min c' (mem_univ c')
    have hmono_c : (#(monoSubgraph G c).edgeFinset : ℝ) ≤ ε * (m : ℝ) ^ 2 :=
      (Nat.cast_le.mpr (hmin_c C₀)).trans hmono_C₀
    have hη_le_η₀ : η ≤ η₀ := min_le_left η₀ δ₀
    have h2edges_η₀ : (1 - 1 / (r : ℝ) - η₀) * (m : ℝ) ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) := by
      nlinarith [sq_nonneg (m : ℝ)]
    have hdeg_η₀ (v : V) : (1 - 1 / (r : ℝ) - η₀) * (m : ℝ) ≤ (G.degree v : ℝ) := by
      dsimp only [m] at *; nlinarith [hdeg v, hm_pos]
    have hpart_abs (j : Fin r) : |(#(colorPart c j) : ℝ) - (m : ℝ) / (r : ℝ)| ≤ μ * (m : ℝ) :=
      abs_card_colorPart_sub_le G hr c hμ_pos.le (by dsimp [η₀, ε]; linarith)
        h2edges_η₀ hmono_c j
    have hμ_le1 : μ ≤ 1 := by
      dsimp [μ]
      have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hr)
      have ht_ge2 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hη₀_le_μ : η₀ ≤ μ := by dsimp [η₀]; nlinarith [hμ_pos]
    have hr3_μ : (r : ℝ) ^ 3 * μ ≤ 1 / 64 := by
      dsimp [μ]
      have hr_pos : (0 : ℝ) < r := by positivity
      have ht_ge2 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
      have hcancel : (r : ℝ) ^ 3 * (1 / (32 * (r : ℝ) ^ 3 * (t : ℝ))) = 1 / (32 * (t : ℝ)) := by
        field_simp [hr_pos.ne', (show (0 : ℝ) < t by positivity).ne']
      rw [hcancel]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    let B_bad : Finset V := univ.filter (fun v ↦ μ * (m : ℝ) ≤ (degIn G c (c v) v : ℝ))
    have hB_card : (#B_bad : ℝ) ≤ (μ / 2) * (m : ℝ) := by
      have hmarkov : μ * (m : ℝ) * (#B_bad : ℝ) ≤ ∑ v : V, (degIn G c (c v) v : ℝ) := by
        calc μ * (m : ℝ) * (#B_bad : ℝ)
            = ∑ _v ∈ B_bad, μ * (m : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ B_bad, (degIn G c (c v) v : ℝ) := sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
          _ ≤ ∑ v : V, (degIn G c (c v) v : ℝ) :=
              sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      have hsum_mono : ∑ v : V, (degIn G c (c v) v : ℝ) =
          2 * (#(monoSubgraph G c).edgeFinset : ℝ) := by
        exact_mod_cast sum_degIn_self_eq_twice_mono G c
      have h2mono : 2 * (#(monoSubgraph G c).edgeFinset : ℝ) ≤
          (μ * (m : ℝ)) * ((μ / 2) * (m : ℝ)) := by dsimp [ε] at hmono_c; nlinarith
      exact le_of_mul_le_mul_left (by linarith) (mul_pos hμ_pos hm_pos)
    refine ⟨Coloring.mk c fun {x₀ y₀} hadj₀ hc₀ ↦ ?_⟩
    obtain ⟨i₀, x, y, A₀, hxy, hcx, hxA₀, hyA₀, hA₀_sub, hA₀_card, hA₀_good⟩ :=
      exists_initial_part_with_edge G hr2 ht2 c rfl hm_large
        (fun v ↦ mem_filter.trans (and_iff_right (mem_univ v))) hB_card
        (fun j ↦ by linarith [(abs_le.mp (hpart_abs j)).1]) hadj₀ hc₀
    obtain ⟨A, hAi₀, hA_sub, hA_card, hA_comp⟩ :=
      exists_complete_multipartite_parts_of_initial G hr2 c rfl hm_large hB_card
        (fun u hu j hj ↦ card_colorPart_sdiff_neighborFinset_le G c hη₀_le_μ hj
          (not_le.mp fun hle ↦ hu (mem_filter.mpr ⟨mem_univ u, hle⟩))
          (hpart_abs (c u)) (hdeg_η₀ u))
        (fun z j hj ↦ cross_degIn_ge_of_min_monoSubgraph G hr2
          (degIn_self_le_of_min_monoSubgraph G hmin_c) hμ_pos.le hη₀_le_μ hr3_μ
          (fun i ↦ by linarith [(abs_le.mp (hpart_abs i)).2]) (hdeg_η₀ z) hj)
        hcx hA₀_sub hA₀_card hA₀_good
    have hdisj : Pairwise (Disjoint on A) := fun i j hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      exact fun v hvi hvj ↦
        hij ((mem_filter.mp (hA_sub i hvi)).2.symm.trans (mem_filter.mp (hA_sub j hvj)).2)
    exact hfree (hH.isContained_of_completeMultipartite_add_edge hχ hdisj
      (fun j ↦ htW.trans_eq (hA_card j).symm) hA_comp ⟨i₀, x, hAi₀ ▸ hxA₀, y, hAi₀ ▸ hyA₀, hxy⟩)

end MinDegreeThreshold

/-! ### 3. Simonovits's Exact Color-Critical Turán Theorem & Uniqueness -/

section ExactTuran

private lemma degree_add_one_le_turan_step_of_lt {r n d : ℕ} {η : ℝ}
    (hr : 1 ≤ r) (hη_large : 2 < η * ((n + 1 : ℕ) : ℝ))
    (hd : (d : ℝ) < (1 - 1 / (r : ℝ) - η) * ((n + 1 : ℕ) : ℝ)) :
    d + 1 ≤ n - n / r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdiv_le : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) :=
    (le_div_iff₀ hr_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n r)
  have hstep_ge : (1 - 1 / (r : ℝ)) * (n : ℝ) ≤ ((n - n / r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self n r)]
    have hexp : (1 - 1 / (r : ℝ)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (r : ℝ) := by ring
    linarith
  have h1r_nn : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
  have hlt_real : ((d + 1 : ℕ) : ℝ) < ((n - n / r : ℕ) : ℝ) := by
    push_cast at hd hη_large ⊢
    have hexp : (1 - 1 / (r : ℝ) - η) * ((n : ℝ) + 1) + 1 =
        (1 - 1 / (r : ℝ)) * (n : ℝ) + (2 - 1 / (r : ℝ) - η * ((n : ℝ) + 1)) := by ring
    linarith
  exact (Nat.cast_lt.mp hlt_real).le

private lemma surplus_eq_zero_and_colorable_of_free
    {W : Type*} {H : SimpleGraph W} {r M₁ : ℕ}
    (hr : 1 ≤ r) {η : ℝ} (hη_pos : 0 < η) (hη_M₁ : ⌈2 / η⌉₊ + 2 ≤ M₁)
    (hmin_col : ∀ {n : ℕ}, M₁ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      H.Free G →
      (∀ v : Fin n, (1 - 1 / (r : ℝ) - η) * (n : ℝ) ≤ (G.degree v : ℝ)) →
      G.Colorable r) :
    ∀ (k s : ℕ), M₁.choose 2 < s + k →
      ∀ (G : SimpleGraph (Fin (M₁ + k))) [DecidableRel G.Adj],
        H.Free G →
        #(turanGraph (M₁ + k) r).edgeFinset + s ≤ #G.edgeFinset →
        s = 0 ∧ G.Colorable r := by
  intro k
  induction k with
  | zero =>
    intro s hs G _
    refine imp_intro fun hedges ↦ ?_
    have hmax : #G.edgeFinset ≤ M₁.choose 2 := by
      simpa [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two
    omega
  | succ k ih =>
    intro s hs G _ hfree hedges
    let n : ℕ := M₁ + k
    change #(turanGraph (n + 1) r).edgeFinset + s ≤ #G.edgeFinset at hedges
    by_cases hdeg : ∀ v : Fin (n + 1),
        (1 - 1 / (r : ℝ) - η) * ((n + 1 : ℕ) : ℝ) ≤ (G.degree v : ℝ)
    · have hcol : G.Colorable r := hmin_col (by omega) G hfree hdeg
      have hcf : G.CliqueFree (r + 1) := hcol.cliqueFree (Nat.lt_succ_self r)
      have hle_turan : #G.edgeFinset ≤ #(turanGraph (n + 1) r).edgeFinset := by
        have hle := hcf.card_edgeFinset_le
        rwa [Fintype.card_fin] at hle
      exact ⟨by omega, hcol⟩
    · classical
      push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      have hη_large : 2 < η * ((n + 1 : ℕ) : ℝ) := by
        have hlt_n1 : (⌈2 / η⌉₊ : ℝ) < ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show ⌈2 / η⌉₊ < n + 1 by omega)
        have hdiv_lt : 2 / η < ((n + 1 : ℕ) : ℝ) := (Nat.le_ceil (2 / η)).trans_lt hlt_n1
        rwa [div_lt_iff₀ hη_pos, mul_comm] at hdiv_lt
      have hdeg_step : G.degree v + 1 ≤ n - n / r :=
        degree_add_one_le_turan_step_of_lt hr hη_large hv
      have hcard_compl : Fintype.card ({v}ᶜ : Set (Fin (n + 1))) = n := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fintype.card_ofFinset]
        have heq : univ.filter (fun x : Fin (n + 1) ↦ ¬ x = v) = univ.erase v := by
          ext x; simp [and_comm]
        rw [heq, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      let φ : ({v}ᶜ : Set (Fin (n + 1))) ≃ Fin n := Fintype.equivFinOfCardEq hcard_compl
      let G' : SimpleGraph (Fin n) := (G.induce ({v}ᶜ : Set (Fin (n + 1)))).map φ.toEmbedding
      have hiso' : G.induce ({v}ᶜ : Set (Fin (n + 1))) ≃g G' :=
        Iso.map φ (G.induce ({v}ᶜ : Set (Fin (n + 1))))
      have hfree' : H.Free G' := fun hcont ↦
        hfree ((hcont.trans ⟨hiso'.symm.toCopy⟩).trans ⟨Copy.induce G ({v}ᶜ : Set (Fin (n + 1)))⟩)
      have hcard_G' : #G'.edgeFinset = #G.edgeFinset - G.degree v := by
        rw [← hiso'.card_edgeFinset_eq, card_edgeFinset_induce_compl_singleton,
          card_edgeFinset_deleteIncidenceSet]
      have hdeg_le_edges : G.degree v ≤ #G.edgeFinset := by
        rw [← card_incidenceFinset_eq_degree]
        exact card_le_card (G.incidenceFinset_subset v)
      have hturan_succ := card_edgeFinset_turanGraph_succ_eq_add hr n
      have hedges' : #(turanGraph n r).edgeFinset + (s + 1) ≤ #G'.edgeFinset := by omega
      have hfalse := (ih (s + 1) (by omega) G' hfree' hedges').1
      omega

/-- **Simonovits's exact color-critical Turán theorem with uniqueness.** Let `H` be a finite
color-critical simple graph with chromatic number `χ(H) = r + 1` (`1 ≤ r`). There exists `N₀ : ℕ`
such that every `H`-free finite simple graph `G` on at least `N₀` vertices satisfies
`#G.edgeFinset ≤ #(turanGraph (Fintype.card V) r).edgeFinset`, and equality holds only when `G` is
properly `r`-colorable and isomorphic to `turanGraph (Fintype.card V) r`. -/
theorem IsColorCritical.exists_card_edgeFinset_le_turanGraph
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ}
    (hH : H.IsColorCritical) (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → H.Free G →
      #G.edgeFinset ≤ #(turanGraph (Fintype.card V) r).edgeFinset ∧
        (#G.edgeFinset = #(turanGraph (Fintype.card V) r).edgeFinset →
          G.Colorable r ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r)) := by
  obtain ⟨η, hη_pos, M₀, hmin⟩ := hH.exists_colorable_of_minDegree hr hχ
  set M₁ : ℕ := max M₀ (⌈2 / η⌉₊ + 2)
  let N₀ : ℕ := M₁ + M₁.choose 2 + 1
  have hpeel := surplus_eq_zero_and_colorable_of_free (H := H) (M₁ := M₁) hr hη_pos
    (le_max_right M₀ _) fun {n} hn G _ hfree hdeg ↦
      hmin G (by rw [Fintype.card_fin]; exact (le_max_left M₀ (⌈2 / η⌉₊ + 2)).trans hn)
        hfree (by simpa [Fintype.card_fin] using hdeg)
  refine ⟨N₀, fun {V} _ G _ hn hfree ↦ ?_⟩
  classical
  set k : ℕ := Fintype.card V - M₁
  have hcard_eq : Fintype.card V = M₁ + k := by omega
  have hk_gt : M₁.choose 2 < k := by omega
  let φ : V ≃ Fin (M₁ + k) := Fintype.equivFinOfCardEq hcard_eq
  let G₀ : SimpleGraph (Fin (M₁ + k)) := G.map φ.toEmbedding
  have hiso₀ : G ≃g G₀ := Iso.map φ G
  have hfree₀ : H.Free G₀ := fun hcont ↦ hfree (hcont.trans ⟨hiso₀.symm.toCopy⟩)
  have hle : #G.edgeFinset ≤ #(turanGraph (Fintype.card V) r).edgeFinset := by
    by_contra hgt
    push Not at hgt
    set s : ℕ := #G.edgeFinset - #(turanGraph (Fintype.card V) r).edgeFinset
    have hs_pos : 1 ≤ s := by omega
    have hedges₀ : #(turanGraph (M₁ + k) r).edgeFinset + s ≤ #G₀.edgeFinset := by
      rw [← hiso₀.card_edgeFinset_eq, ← hcard_eq]; omega
    have hs0 := (hpeel k s (by omega) G₀ hfree₀ hedges₀).1
    omega
  refine ⟨hle, fun heq ↦ ?_⟩
  have hedges₀_eq : #(turanGraph (M₁ + k) r).edgeFinset + 0 ≤ #G₀.edgeFinset := by
    rw [← hiso₀.card_edgeFinset_eq, ← hcard_eq, heq, add_zero]
  have hcol : G.Colorable r :=
    ((hpeel k 0 (by omega) G₀ hfree₀ hedges₀_eq).2).of_hom hiso₀.toHom
  refine ⟨hcol, ?_⟩
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have htop_free : (⊤ : SimpleGraph (Fin (r + 1))).Free G := by
    rintro ⟨f⟩
    have hχ_le := (hcol.of_hom f.toHom).chromaticNumber_le
    rw [chromaticNumber_top, Fintype.card_fin] at hχ_le
    norm_cast at hχ_le; omega
  have hex_top : #G.edgeFinset =
      extremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin (r + 1))) := by
    rw [extremalNumber_top, Fintype.card_fin, Nat.add_sub_cancel, heq]
  have hiso_turan :=
    (card_edgeFinset_eq_extremalNumber_top_iff_nonempty_iso_turanGraph
      (α := Fin (r + 1)) (G := G)).mp ⟨htop_free, hex_top⟩
  simpa [Fintype.card_fin] using hiso_turan

/-- **Simonovits's exact extremal number formula for color-critical graphs.** Let `H` be a finite
color-critical simple graph with chromatic number `χ(H) = r + 1` (`1 ≤ r`). For all sufficiently
large `n`, `extremalNumber n H = #(turanGraph n r).edgeFinset`. -/
theorem IsColorCritical.eventually_extremalNumber_eq_turanGraph
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ}
    (hH : H.IsColorCritical) (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      extremalNumber n H = #(turanGraph n r).edgeFinset := by
  obtain ⟨N₀, hbound⟩ := hH.exists_card_edgeFinset_le_turanGraph hr hχ
  refine ⟨N₀, fun n hn ↦ le_antisymm ?_ ?_⟩
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree
    simpa [Fintype.card_fin] using (hbound G (by simpa using hn) hfree).1
  · have hfree_T : H.Free (turanGraph n r) :=
      (turanGraph_satisfies_erdos_simonovits_stability hr hχ n le_rfl).1
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree_T

/-- **Full extremal characterization for color-critical graphs.** Let `H` be a finite
color-critical simple graph with chromatic number `χ(H) = r + 1` (`1 ≤ r`). For all sufficiently
large finite vertex types `V`, a graph `G : SimpleGraph V` is extremal `H`-free if and only if `G`
is isomorphic to `turanGraph (Fintype.card V) r`. -/
theorem IsColorCritical.exists_isExtremal_free_iff_nonempty_iso_turanGraph
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ}
    (hH : H.IsColorCritical) (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsExtremal H.Free ↔ Nonempty (G ≃g turanGraph (Fintype.card V) r)) := by
  obtain ⟨N₀, hbound⟩ := hH.exists_card_edgeFinset_le_turanGraph hr hχ
  refine ⟨N₀, fun {V} _ G _ hn ↦ ?_⟩
  have hfree_T : H.Free (turanGraph (Fintype.card V) r) :=
    (turanGraph_satisfies_erdos_simonovits_stability hr hχ (Fintype.card V) le_rfl).1
  have hex_eq : extremalNumber (Fintype.card V) H =
      #(turanGraph (Fintype.card V) r).edgeFinset :=
    le_antisymm
      ((extremalNumber_le_iff H _).mpr fun G' _ hfree' ↦ (hbound G' hn hfree').1)
      (by simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree_T)
  rw [isExtremal_free_iff, hex_eq]
  exact ⟨fun ⟨hfree, heq⟩ ↦ ((hbound G hn hfree).2 heq).2,
    fun ⟨φ⟩ ↦ ⟨fun hcont ↦ hfree_T (hcont.trans ⟨φ.toCopy⟩), φ.card_edgeFinset_eq⟩⟩

end ExactTuran

/-! ### 4. Concrete Witnesses and Non-Color-Critical Sharpness -/

section Witnesses

/-- **Exact Turán number for odd cycles.** For every `k : ℕ`, the odd cycle `C_{2k + 3}` has
`extremalNumber n (cycleGraph (2 * k + 3)) = #(turanGraph n 2).edgeFinset` for all sufficiently
large `n`. -/
theorem eventually_extremalNumber_cycleGraph_odd_eq_turanGraph (k : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      extremalNumber n (cycleGraph (2 * k + 3)) = #(turanGraph n 2).edgeFinset := by
  have hcrit : (cycleGraph (2 * k + 3)).IsColorCritical := isColorCritical_cycleGraph_odd k
  have hχ : (cycleGraph (2 * k + 3)).chromaticNumber = ((2 + 1 : ℕ) : ℕ∞) :=
    chromaticNumber_cycleGraph_of_odd (2 * k + 3) (by omega) ⟨k + 1, by omega⟩
  exact hcrit.eventually_extremalNumber_eq_turanGraph (by omega) hχ

/-- **Positive concrete witness (`C₅`).** For all sufficiently large `n`,
`extremalNumber n (cycleGraph 5) = #(turanGraph n 2).edgeFinset`. -/
theorem eventually_extremalNumber_cycleGraph_five_eq_turanGraph :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      extremalNumber n (cycleGraph 5) = #(turanGraph n 2).edgeFinset :=
  eventually_extremalNumber_cycleGraph_odd_eq_turanGraph 1

/-- **Positive concrete witness (`B_{r, k}`).** For every `r ≥ 2` and `k ≥ 1`, the generalized
book graph `genBookGraph r k` satisfies
`extremalNumber n (genBookGraph r k) = #(turanGraph n r).edgeFinset` for all sufficiently large `n`.
-/
theorem eventually_extremalNumber_genBookGraph_eq_turanGraph {r k : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      extremalNumber n (genBookGraph r k) = #(turanGraph n r).edgeFinset := by
  have hcrit : (genBookGraph r k).IsColorCritical := isColorCritical_genBookGraph hr hk
  have hχ : (genBookGraph r k).chromaticNumber = ((r + 1 : ℕ) : ℕ∞) :=
    chromaticNumber_genBookGraph hk
  exact hcrit.eventually_extremalNumber_eq_turanGraph (by omega) hχ

/-- **Sharpness against dropping `IsColorCritical` (`C₄`, pointwise form).** Although
`χ(C₄) = 1 + 1 = 2`, for every `n ≥ 4` the extremal number `extremalNumber n (cycleGraph 4)` is
strictly larger than `#(turanGraph n 1).edgeFinset = 0`. -/
theorem card_edgeFinset_turanGraph_one_lt_extremalNumber_cycleGraph_four {n : ℕ} (hn : 4 ≤ n) :
    #(turanGraph n 1).edgeFinset < extremalNumber n (cycleGraph 4) := by
  classical
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  have hu_ne : u₀ ≠ u₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun x y ↦ x = u₀ ∧ y = u₁)
  have hfree : (cycleGraph 4).Free G := by
    rintro ⟨f⟩
    have hadj01 : G.Adj (f 0) (f 1) := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
    have hadj12 : G.Adj (f 1) (f 2) := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
    rw [fromRel_adj] at hadj01 hadj12
    have hne02 : (0 : Fin 4) ≠ 2 := by decide
    rcases hadj01.2 with ⟨hf0, hf1⟩ | ⟨hf1, hf0⟩ <;>
      rcases hadj12.2 with ⟨hf1', hf2⟩ | ⟨hf2, hf1'⟩
    · exact hu_ne.symm (hf1.symm.trans hf1')
    · exact hne02 (f.injective (hf0.trans hf2.symm))
    · exact hne02 (f.injective (hf0.trans hf2.symm))
    · exact hu_ne.symm (hf1'.symm.trans hf1)
  have hcard_pos : 0 < #G.edgeFinset := by
    rw [card_pos]
    exact ⟨s(u₀, u₁), G.mem_edgeFinset.mpr
      (G.mem_edgeSet.mpr ((fromRel_adj _ _ _).mpr ⟨hu_ne, Or.inl ⟨rfl, rfl⟩⟩))⟩
  have hex_ge : #G.edgeFinset ≤ extremalNumber n (cycleGraph 4) := by
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree
  have hturan0 : #(turanGraph n 1).edgeFinset = 0 := by simp [turanGraph_one]
  omega

/-- **Bundled hypothesis-sharpness witness (`C₄`).** The `4`-cycle `cycleGraph 4` has chromatic
number `2 = 1 + 1` (`r = 1`), fails `IsColorCritical`, satisfies
`#(turanGraph n 1).edgeFinset < extremalNumber n (cycleGraph 4)` for all `n ≥ 4`, and therefore
refutes the conclusion of `IsColorCritical.eventually_extremalNumber_eq_turanGraph` when
`IsColorCritical` is omitted. -/
theorem cycleGraph_four_not_isColorCritical_sharpness :
    ¬ (cycleGraph 4).IsColorCritical ∧
      (cycleGraph 4).chromaticNumber = ((1 + 1 : ℕ) : ℕ∞) ∧
      (∀ n : ℕ, 4 ≤ n → #(turanGraph n 1).edgeFinset < extremalNumber n (cycleGraph 4)) ∧
      ¬ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        extremalNumber n (cycleGraph 4) = #(turanGraph n 1).edgeFinset := by
  refine ⟨not_isColorCritical_cycleGraph_four,
    chromaticNumber_cycleGraph_of_even 4 (by omega) ⟨2, rfl⟩,
    fun n hn ↦ card_edgeFinset_turanGraph_one_lt_extremalNumber_cycleGraph_four hn, ?_⟩
  rintro ⟨N₀, hN₀⟩
  have hlt := card_edgeFinset_turanGraph_one_lt_extremalNumber_cycleGraph_four (le_max_left 4 N₀)
  have heq := hN₀ (max 4 N₀) (le_max_right 4 N₀)
  omega

end Witnesses

end SimpleGraph
