module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Independence Numbers of Triangle-Free and Locally Sparse Graphs

Quantitative lower bounds on the independence number $\alpha(G)$ of finite simple graphs in terms
of vertex count, degree bounds, and triangle counts:
1. **Greedy maximum-degree bound**: $|V| \le (\Delta + 1)\,\alpha(G)$,
   $|V| / (\Delta + 1) \le \alpha(G)$, and $\lceil |V| / (\Delta + 1) \rceil \le \alpha(G)$.
2. **Shearer's triangle-free bound**: closed-neighborhood deletion identities across
   $H[V \setminus N_H[v]]$, convexity and differential inequalities for
   $\varphi(x) = \frac{2 \ln(x + 2)}{3(x + 1)}$, and
   $\frac{2}{3} |V| \frac{\ln(\bar{d} + 2)}{\bar{d} + 1} \le \alpha(H)$ with degree corollaries.
3. **Bollobás's locally sparse bound**: deterministic triangle-deletion alteration, Bernoulli
   vertex sampling, and supporting-tangent linearization proving
   $\frac{|V|}{10 \Delta}\bigl(\ln \Delta - \frac{1}{2}\ln(T / |V|)\bigr) \le \alpha(G)$ whenever
   $1 \le \Delta$, $\forall v,\, d_G(v) \le \Delta$, $t_3(G) \le T$, and $|V| \le T$.
4. **Floor-condition sharpness**: `SimpleGraph.triangleTailGraph` ($\Delta(G_L) = 3$,
   $t_3(G_L) = 1$), showing that omitting $|V| \le T$ at $L = 2^{90}$ violates the bound.

## Main declarations

- `card_le_mul_indepNum_of_degree_le`, `div_degree_bound_add_one_le_indepNum`,
  `ceil_div_degree_bound_add_one_le_indepNum`, `div_maxDegree_add_one_le_indepNum`,
  `ceil_div_maxDegree_add_one_le_indepNum`, `exists_isIndepSet_card_ge_div_maxDegree_add_one`.
- `indepNum_induce_compl_closedNeighbor_add_one_le`, `sum_card_compl_closedNeighbor_eq`,
  `sum_two_mul_card_edgeFinset_induce_compl_closedNeighbor_eq`,
  `indepNum_ge_shearer_of_cliqueFree_three`,
  `indepNum_ge_shearer_degree_bound_of_cliqueFree_three`,
  `indepNum_ge_shearer_maxDegree_of_cliqueFree_three`.
- `exists_cliqueFree_three_subset_of_finset`, `indepNum_ge_of_cliqueFinset_three_le`,
  `indepNum_ge_maxDegree_of_cliqueFinset_three_le`, `indepNum_ge_bollobas_max`,
  `indepNum_ge_bollobas_of_card_le`.
- `triangleTailGraph`, `instDecidableRelTriangleTailGraphAdj`, `triangleTailGraph_def`,
  `triangleTailGraph_adj`, `connected_triangleTailGraph`, `maxDegree_triangleTailGraph`,
  `card_cliqueFinset_three_triangleTailGraph`, `indepNum_triangleTailGraph_lt_unclamped_bollobas`.
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset

/-! ### 1. Greedy Maximum-Degree Independence Bound -/

section GreedyBound

variable {V : Type*} [Fintype V]

/-- If every vertex of `G` has degree at most `Δ`, then `|V| ≤ (Δ + 1) * G.indepNum`. -/
theorem card_le_mul_indepNum_of_degree_le {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) : Fintype.card V ≤ (Δ + 1) * G.indepNum := by
  classical
  obtain ⟨I, hI_indep, hI_card⟩ := G.exists_isNIndepSet_indepNum
  have hcov : (Finset.univ : Finset V) ⊆ I.biUnion fun v ↦ insert v (G.neighborFinset v) := by
    intro u _; rw [Finset.mem_biUnion]
    by_cases huI : u ∈ I
    · exact ⟨u, huI, Finset.mem_insert_self u _⟩
    · by_contra! hno
      have hind' : G.IsIndepSet ((insert u I : Finset V) : Set V) := fun a ha b hb hab hadj ↦ by
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hab rfl
        · exact hno b hb (Finset.mem_insert_of_mem ((G.mem_neighborFinset b a).mpr hadj.symm))
        · exact hno a ha (Finset.mem_insert_of_mem ((G.mem_neighborFinset a b).mpr hadj))
        · exact hI_indep ha hb hab hadj
      have hle := hind'.card_le_indepNum
      rw [Finset.card_insert_of_notMem huI, hI_card] at hle; omega
  calc Fintype.card V = #(Finset.univ : Finset V) := Finset.card_univ.symm
    _ ≤ #(I.biUnion fun v ↦ insert v (G.neighborFinset v)) := Finset.card_le_card hcov
    _ ≤ ∑ v ∈ I, #(insert v (G.neighborFinset v)) := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ I, (Δ + 1) := Finset.sum_le_sum fun v _ ↦ by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
          G.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (hdeg v) 1
    _ = (Δ + 1) * G.indepNum := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hI_card]

/-- **Greedy degree bound.** If `∀ v, G.degree v ≤ Δ`, then `|V| / (Δ + 1) ≤ G.indepNum`. -/
theorem div_degree_bound_add_one_le_indepNum {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) : (Fintype.card V : ℝ) / ((Δ : ℝ) + 1) ≤ (G.indepNum : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have hr : (Fintype.card V : ℝ) ≤ ((Δ : ℝ) + 1) * (G.indepNum : ℝ) := by
    exact_mod_cast card_le_mul_indepNum_of_degree_le hdeg
  linarith

/-- Ceiling form of `div_degree_bound_add_one_le_indepNum`. -/
theorem ceil_div_degree_bound_add_one_le_indepNum {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) : ⌈(Fintype.card V : ℝ) / ((Δ : ℝ) + 1)⌉₊ ≤ G.indepNum :=
  Nat.ceil_le.mpr (div_degree_bound_add_one_le_indepNum hdeg)

/-- Every finite simple graph `G` satisfies `|V| / (G.maxDegree + 1) ≤ G.indepNum`. -/
theorem div_maxDegree_add_one_le_indepNum (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) / ((G.maxDegree : ℝ) + 1) ≤ (G.indepNum : ℝ) :=
  div_degree_bound_add_one_le_indepNum G.degree_le_maxDegree

/-- Every finite simple graph `G` satisfies `⌈|V| / (G.maxDegree + 1)⌉₊ ≤ G.indepNum`. -/
theorem ceil_div_maxDegree_add_one_le_indepNum (G : SimpleGraph V) [DecidableRel G.Adj] :
    ⌈(Fintype.card V : ℝ) / ((G.maxDegree : ℝ) + 1)⌉₊ ≤ G.indepNum :=
  Nat.ceil_le.mpr G.div_maxDegree_add_one_le_indepNum

/-- Every finite simple graph `G` has an independent set of size at least
`|V| / (G.maxDegree + 1)`. -/
theorem exists_isIndepSet_card_ge_div_maxDegree_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      (Fintype.card V : ℝ) / ((G.maxDegree : ℝ) + 1) ≤ (I.card : ℝ) := by
  obtain ⟨I, hI_indep, hI_card⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨I, hI_indep, hI_card.symm ▸ G.div_maxDegree_add_one_le_indepNum⟩

end GreedyBound

/-! ### 2. Closed-Neighborhood Deletion and Shearer's Triangle-Free Bound -/

private noncomputable def shearerPhi (x : ℝ) : ℝ := (2 / 3 : ℝ) * Real.log (x + 2) / (x + 1)

private noncomputable def shearerPhiDeriv (x : ℝ) : ℝ :=
  (2 / 3 : ℝ) * ((x + 1) / (x + 2) - Real.log (x + 2)) / (x + 1) ^ 2

private lemma monotoneOn_Ici_zero_of_hasDerivAt {f f' : ℝ → ℝ}
    (hderiv : ∀ y : ℝ, -1 < y → HasDerivAt f (f' y) y) (hnonneg : ∀ y : ℝ, 0 < y → 0 ≤ f' y) :
    MonotoneOn f (Set.Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0)
    (fun y hy ↦ (hderiv y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt)
    (fun y hy ↦ by
      rw [interior_Ici] at hy; exact (hderiv y (by linarith [Set.mem_Ioi.mp hy])).hasDerivWithinAt)
    (fun y hy ↦ by rw [interior_Ici] at hy; exact hnonneg y (Set.mem_Ioi.mp hy))

private lemma shearerPhi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < shearerPhi x := by
  unfold shearerPhi; have := Real.log_pos (by linarith : 1 < x + 2); positivity

private lemma hasDerivAt_shearerPhi {x : ℝ} (hx : -1 < x) :
    HasDerivAt shearerPhi (shearerPhiDeriv x) x := by
  unfold shearerPhi shearerPhiDeriv
  have hx1 : x + 1 ≠ 0 := by linarith
  have hx2 : x + 2 ≠ 0 := by linarith
  convert ((((hasDerivAt_id' x).add_const 2).log hx2).const_mul (2 / 3 : ℝ)).div
    ((hasDerivAt_id' x).add_const (1 : ℝ)) hx1 using 1; field_simp

private lemma shearerPhiDeriv_neg {x : ℝ} (hx : 0 ≤ x) : shearerPhiDeriv x < 0 := by
  let g : ℝ → ℝ := fun y ↦ Real.log (y + 2) - (y + 1) / (y + 2)
  let g' : ℝ → ℝ := fun y ↦ (y + 1) / (y + 2) ^ 2
  have hg_deriv : ∀ y : ℝ, -1 < y → HasDerivAt g (g' y) y := fun y hy ↦ by
    have hy2 : y + 2 ≠ 0 := by linarith
    convert (((hasDerivAt_id' y).add_const 2).log hy2).sub
      (((hasDerivAt_id' y).add_const 1).div ((hasDerivAt_id' y).add_const 2) hy2) using 1
    simp only [g']; field_simp; ring
  have hg_mono := monotoneOn_Ici_zero_of_hasDerivAt hg_deriv fun y hy ↦ by
    dsimp only [g']; positivity
  have hg0 : 0 < g 0 := by dsimp only [g]; linarith [Real.log_two_gt_d9]
  have hgx : 0 < g x := lt_of_lt_of_le hg0 (hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx)
  unfold shearerPhiDeriv
  exact div_neg_of_neg_of_pos (by dsimp only [g] at hgx; linarith) (by positivity)

private lemma shearerPhiDeriv_nonpos {x : ℝ} (hx : 0 ≤ x) : shearerPhiDeriv x ≤ 0 :=
  (shearerPhiDeriv_neg hx).le

private lemma antitoneOn_shearerPhi : AntitoneOn shearerPhi (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (f' := shearerPhiDeriv) (convex_Ici 0)
    (fun x hx ↦
      (hasDerivAt_shearerPhi (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_shearerPhi (by linarith [Set.mem_Ioi.mp hx])).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ici] at hx; exact shearerPhiDeriv_nonpos (Set.mem_Ioi.mp hx).le)

private lemma monotoneOn_shearerPhiDeriv : MonotoneOn shearerPhiDeriv (Set.Ici 0) := by
  let M : ℝ → ℝ := fun y ↦ 2 * Real.log (y + 2) - 3 + 4 / (y + 2) - 1 / (y + 2) ^ 2
  let M' : ℝ → ℝ := fun y ↦ 2 * (y + 1) ^ 2 / (y + 2) ^ 3
  have hM_deriv : ∀ y : ℝ, -1 < y → HasDerivAt M (M' y) y := fun y hy ↦ by
    have hy2 : y + 2 ≠ 0 := by linarith
    have h1 := ((((hasDerivAt_id' y).add_const 2).log hy2).const_mul 2).sub_const 3
    have h2 := (hasDerivAt_const y (4 : ℝ)).div ((hasDerivAt_id' y).add_const 2) hy2
    have h3 := (hasDerivAt_const y (1 : ℝ)).div (((hasDerivAt_id' y).add_const 2).pow 2)
      (pow_ne_zero 2 hy2)
    convert (h1.add h2).sub h3 using 1; simp only [M', Pi.pow_apply]; field_simp; ring
  have hM_mono := monotoneOn_Ici_zero_of_hasDerivAt hM_deriv fun y hy ↦ by
    dsimp only [M']; positivity
  have hM0 : 0 < M 0 := by dsimp only [M]; norm_num; linarith [Real.log_two_gt_d9]
  let φ'' : ℝ → ℝ := fun y ↦ (2 / 3 : ℝ) * M y / (y + 1) ^ 3
  have hφ'_deriv : ∀ y : ℝ, -1 < y → HasDerivAt shearerPhiDeriv (φ'' y) y := fun y hy ↦ by
    unfold shearerPhiDeriv
    have hy1 : y + 1 ≠ 0 := by linarith
    have hy2 : y + 2 ≠ 0 := by linarith
    have hrat := ((hasDerivAt_id' y).add_const 1).div ((hasDerivAt_id' y).add_const 2) hy2
    have hnum := (hrat.sub (((hasDerivAt_id' y).add_const 2).log hy2)).const_mul (2 / 3 : ℝ)
    convert hnum.div (((hasDerivAt_id' y).add_const 1).pow 2) (pow_ne_zero 2 hy1) using 1
    simp only [φ'', M, Pi.div_apply, Pi.pow_apply, Pi.sub_apply]; field_simp; ring
  exact monotoneOn_Ici_zero_of_hasDerivAt hφ'_deriv fun y hy ↦ by
    have hMy : 0 < M y := lt_of_lt_of_le hM0 (hM_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy.le hy.le)
    dsimp only [φ'']; positivity

private lemma shearerPhi_supporting_tangent {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    shearerPhi x + shearerPhiDeriv x * (z - x) ≤ shearerPhi z := by
  rcases lt_trichotomy x z with hxz | rfl | hzx
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shearerPhi shearerPhiDeriv hxz
      (fun y hy ↦ (hasDerivAt_shearerPhi (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy ↦ hasDerivAt_shearerPhi (by linarith [hy.1]))
    have hle := monotoneOn_shearerPhiDeriv hx (hx.trans hc.1.le) hc.1.le
    rw [eq_div_iff (by linarith)] at hslope; nlinarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope shearerPhi shearerPhiDeriv hzx
      (fun y hy ↦ (hasDerivAt_shearerPhi (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy ↦ hasDerivAt_shearerPhi (by linarith [hy.1]))
    have hle := monotoneOn_shearerPhiDeriv (hz.trans hc.1.le) hx hc.2.le
    rw [eq_div_iff (by linarith)] at hslope; nlinarith

private lemma shearerPhi_diff_ineq {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) * shearerPhi x + x * (x - 1) * shearerPhiDeriv x ≤ 1 := by
  let t : ℝ := x + 1
  have ht : 1 ≤ t := by dsimp only [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; ring
  have hlog_bound : Real.log (t + 1) ≤ (t + 1) / 8 + 13 / 12 := by
    rw [show Real.log (t + 1) = Real.log 8 + Real.log ((t + 1) / 8) by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (t + 1) / 8 by positivity), Real.log_two_lt_d9]
  have hpoly : (3 * t - 2) * (t + 1) * ((t + 1) / 8 + 13 / 12) + t * (t - 1) * (t - 2) ≤
      (3 / 2 : ℝ) * t ^ 2 * (t + 1) := by
    nlinarith [sq_nonneg (t - 40 / 27), mul_nonneg (sq_nonneg (t - 1)) (sub_nonneg.mpr ht)]
  have hmain : (3 * t - 2) * (t + 1) * Real.log (t + 1) + t * (t - 1) * (t - 2) ≤
      (3 / 2 : ℝ) * t ^ 2 * (t + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog_bound
      (show 0 ≤ (3 * t - 2) * (t + 1) from mul_nonneg (by linarith) (by linarith))]
  unfold shearerPhi shearerPhiDeriv
  have hdenom : 0 < t ^ 2 * (t + 1) := by positivity
  rw [show x + 2 = t + 1 by dsimp only [t]; ring, show x + 1 = t from rfl,
    show x = t - 1 by dsimp only [t]; ring, show t - 1 - 1 = t - 2 by ring, ← sub_nonneg]
  have hrewrite :
      1 - (t * ((2 / 3 : ℝ) * Real.log (t + 1) / t) +
        (t - 1) * (t - 2) * ((2 / 3 : ℝ) * (t / (t + 1) - Real.log (t + 1)) / t ^ 2)) =
      (2 / 3 : ℝ) * ((3 / 2 : ℝ) * t ^ 2 * (t + 1) -
        ((3 * t - 2) * (t + 1) * Real.log (t + 1) + t * (t - 1) * (t - 2))) /
        (t ^ 2 * (t + 1)) := by field_simp; ring
  rw [hrewrite]; exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) hdenom.le

private lemma two_mul_card_edgeFinset_induce {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) :
    2 * #(G.induce (s : Set V)).edgeFinset = #((s ×ˢ s).filter fun p : V × V ↦ G.Adj p.1 p.2) := by
  classical
  rw [(G.induce (s : Set V)).two_mul_card_edgeFinset]
  refine Finset.card_bij' (fun pq _ ↦ (pq.1.1, pq.2.1))
    (fun xy hxy ↦
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
      (⟨xy.1, hmem.1⟩, ⟨xy.2, hmem.2⟩)) ?_ ?_ (fun _ _ ↦ by ext <;> rfl) (fun _ _ ↦ by ext <;> rfl)
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, comap_adj,
      Function.Embedding.coe_subtype] at hpq
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨pq.1.2, pq.2.2⟩, hpq⟩
  · intro xy hxy; simp only [Finset.mem_filter, Finset.mem_product] at hxy; simp [hxy.2]

private lemma shearerPhi_linear_induce_le {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) {x : ℝ} (hx : 0 ≤ x)
    (hsh : (Fintype.card (s : Set V) : ℝ) *
      shearerPhi ((2 * (#(G.induce (s : Set V)).edgeFinset : ℝ)) /
        (Fintype.card (s : Set V) : ℝ)) ≤ ((G.induce (s : Set V)).indepNum : ℝ)) :
    (#s : ℝ) * shearerPhi x +
      shearerPhiDeriv x * (2 * (#(G.induce (s : Set V)).edgeFinset : ℝ) - (#s : ℝ) * x) ≤
      ((G.induce (s : Set V)).indepNum : ℝ) := by
  have hcard : Fintype.card (s : Set V) = #s := by simp
  rw [hcard] at hsh
  let ds : ℝ := (2 * (#(G.induce (s : Set V)).edgeFinset : ℝ)) / (#s : ℝ)
  change (#s : ℝ) * shearerPhi ds ≤ _ at hsh
  have hs_ds : (#s : ℝ) * ds = 2 * (#(G.induce (s : Set V)).edgeFinset : ℝ) := by
    by_cases h0 : #s = 0
    · have hle := (G.induce (s : Set V)).card_edgeFinset_le_card_choose_two
      rw [hcard, h0] at hle
      have hedge0 : #(G.induce (s : Set V)).edgeFinset = 0 := by simpa using hle
      simp [ds, h0, hedge0]
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)
  have h1 := mul_le_mul_of_nonneg_left
    (shearerPhi_supporting_tangent hx (by positivity : 0 ≤ ds)) (Nat.cast_nonneg #s)
  calc (#s : ℝ) * shearerPhi x +
        shearerPhiDeriv x * (2 * (#(G.induce (s : Set V)).edgeFinset : ℝ) - (#s : ℝ) * x)
      = (#s : ℝ) * shearerPhi x + shearerPhiDeriv x * ((#s : ℝ) * ds - (#s : ℝ) * x) := by
        rw [hs_ds]
    _ = (#s : ℝ) * (shearerPhi x + shearerPhiDeriv x * (ds - x)) := by ring
    _ ≤ ((G.induce (s : Set V)).indepNum : ℝ) := h1.trans hsh

section ClosedNeighborhoodDeletion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting the closed neighborhood `insert v (H.neighborFinset v)` of any vertex `v` drops the
independence number by at most `1`. -/
theorem indepNum_induce_compl_closedNeighbor_add_one_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) :
    (H.induce ((Finset.univ \ insert v (H.neighborFinset v) : Finset V) : Set V)).indepNum + 1 ≤
      H.indepNum := by
  let s : Finset V := Finset.univ \ insert v (H.neighborFinset v)
  obtain ⟨I', hI'_indep, hI'_card⟩ := (H.induce (s : Set V)).exists_isNIndepSet_indepNum
  let I : Finset V := insert v (I'.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hv_notMem : v ∉ I'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro u _ huv; have hu := u.2; rw [huv] at hu; simp [s] at hu
  have hI_indep : H.IsIndepSet (I : Set V) := fun a ha b hb hab hadj ↦ by
    simp only [I, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
    · exact hab rfl
    · have hw_mem := w.2
      simp only [Finset.mem_coe, s, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        mem_neighborFinset, true_and, not_or] at hw_mem; exact hw_mem.2 hadj
    · have hu_mem := u.2
      simp only [Finset.mem_coe, s, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        mem_neighborFinset, true_and, not_or] at hu_mem; exact hu_mem.2 hadj.symm
    · exact hI'_indep hu hw (fun h ↦ hab (congrArg Subtype.val h)) hadj
  simpa [I, Finset.card_insert_of_notMem hv_notMem, hI'_card] using hI_indep.card_le_indepNum

/-- Sum of residual vertex counts across closed-neighborhood deletions in a finite simple
graph. -/
theorem sum_card_compl_closedNeighbor_eq (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ v : V, #(Finset.univ \ insert v (H.neighborFinset v)) =
      Fintype.card V * (Fintype.card V - 1) - 2 * #H.edgeFinset := by
  have hcard : ∀ v : V,
      #(Finset.univ \ insert v (H.neighborFinset v)) = Fintype.card V - 1 - H.degree v := fun v ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem (H.notMem_neighborFinset_self v),
      H.card_neighborFinset_eq_degree]; omega
  have hsum : ∑ v : V, (Fintype.card V - 1 - H.degree v) + ∑ v : V, H.degree v =
      ∑ _v : V, (Fintype.card V - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦
      Nat.sub_add_cancel (by have := H.degree_lt_card_verts v; omega)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, H.sum_degrees_eq_twice_card_edges] at hsum
  rw [Finset.sum_congr rfl fun v _ ↦ hcard v]; omega

private lemma sum_two_mul_card_edgeFinset_induce_compl_closedNeighbor_add_eq {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.CliqueFree 3) :
    (∑ v : V, 2 *
        #(H.induce ((Finset.univ \ insert v (H.neighborFinset v) : Finset V) : Set V)).edgeFinset) +
      2 * ∑ x : V, H.degree x ^ 2 = Fintype.card V * (2 * #H.edgeFinset) := by
  let s : V → Finset V := fun v ↦ Finset.univ \ insert v (H.neighborFinset v)
  let D : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2
  have hdisj_adj : ∀ {x y : V}, H.Adj x y → Disjoint (H.neighborFinset x) (H.neighborFinset y) :=
    fun {x y} hadj ↦ Finset.disjoint_left.mpr fun z hzx hzy ↦ hH {x, y, z}
      (is3Clique_triple_iff.mpr
        ⟨hadj, (H.mem_neighborFinset x z).mp hzx, (H.mem_neighborFinset y z).mp hzy⟩)
  have hlhs : ∑ v : V, 2 * #(H.induce (s v : Set V)).edgeFinset =
      ∑ p ∈ D, (Fintype.card V - (H.degree p.1 + H.degree p.2)) := by
    calc ∑ v : V, 2 * #(H.induce (s v : Set V)).edgeFinset
        = ∑ v : V, #(D.filter fun p ↦ p.1 ∈ s v ∧ p.2 ∈ s v) :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [two_mul_card_edgeFinset_induce]; congr 1; ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_product, D, Finset.mem_univ, true_and]; tauto
      _ = ∑ p ∈ D, #(Finset.univ.filter fun v : V ↦ p.1 ∈ s v ∧ p.2 ∈ s v) := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ p ∈ D, (Fintype.card V - (H.degree p.1 + H.degree p.2)) :=
          Finset.sum_congr rfl fun ⟨x, y⟩ hp ↦ by
            have hadj : H.Adj x y := (Finset.mem_filter.mp hp).2
            have hfilt : (Finset.univ.filter fun v : V ↦ x ∈ s v ∧ y ∈ s v) =
                Finset.univ \ (H.neighborFinset x ∪ H.neighborFinset y) := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_sdiff,
                Finset.mem_insert, mem_neighborFinset, Finset.mem_union]
              refine ⟨fun ⟨hxv, hyv⟩ h ↦ h.elim (fun hvx ↦ hxv (Or.inr hvx.symm))
                (fun hvy ↦ hyv (Or.inr hvy.symm)), fun hv ↦ ⟨?_, ?_⟩⟩
              · rintro (rfl | hvx); exacts [hv (Or.inr hadj.symm), hv (Or.inl hvx.symm)]
              · rintro (rfl | hvy); exacts [hv (Or.inl hadj), hv (Or.inr hvy.symm)]
            rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Finset.card_union_of_disjoint (hdisj_adj hadj), H.card_neighborFinset_eq_degree,
              H.card_neighborFinset_eq_degree]
  have hbound : ∀ p ∈ D, H.degree p.1 + H.degree p.2 ≤ Fintype.card V := fun ⟨x, y⟩ hp ↦ by
    have hcard_u := Finset.card_le_card
      (Finset.subset_univ (H.neighborFinset x ∪ H.neighborFinset y))
    rwa [Finset.card_univ, Finset.card_union_of_disjoint (hdisj_adj (Finset.mem_filter.mp hp).2),
      H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hcard_u
  have hsum1 : ∑ p ∈ D, H.degree p.1 = ∑ x : V, H.degree x ^ 2 := by
    simp only [D, ← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter, ← H.neighborFinset_eq_filter]
    exact (Finset.sum_congr rfl fun _ _ ↦ (rfl : _ = H.degree x)).trans
      (by rw [Finset.sum_const, smul_eq_mul, H.card_neighborFinset_eq_degree, sq])
  have hsum2 : ∑ p ∈ D, H.degree p.2 = ∑ y : V, H.degree y ^ 2 := by
    simp only [D, ← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcomm : (Finset.univ.filter fun x : V ↦ H.Adj x y) = H.neighborFinset y := by
      ext x; simp [adj_comm]
    rw [← Finset.sum_filter, hcomm]
    exact (Finset.sum_congr rfl fun _ _ ↦ (rfl : _ = H.degree y)).trans
      (by rw [Finset.sum_const, smul_eq_mul, H.card_neighborFinset_eq_degree, sq])
  have hadd : ∑ p ∈ D, (Fintype.card V - (H.degree p.1 + H.degree p.2)) +
      ∑ p ∈ D, (H.degree p.1 + H.degree p.2) = ∑ _p ∈ D, Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ Nat.sub_add_cancel (hbound p hp)
  rw [Finset.sum_add_distrib, hsum1, hsum2, ← two_mul, Finset.sum_const, smul_eq_mul,
    mul_comm #D, ← H.two_mul_card_edgeFinset] at hadd
  rwa [hlhs]

/-- Exact double-counting identity for residual edge counts across closed-neighborhood deletions in
a finite triangle-free simple graph. -/
theorem sum_two_mul_card_edgeFinset_induce_compl_closedNeighbor_eq {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.CliqueFree 3) :
    ∑ v : V, 2 *
        #(H.induce ((Finset.univ \ insert v (H.neighborFinset v) : Finset V) : Set V)).edgeFinset =
      Fintype.card V * (2 * #H.edgeFinset) - 2 * ∑ x : V, H.degree x ^ 2 :=
  Nat.eq_sub_of_add_eq (sum_two_mul_card_edgeFinset_induce_compl_closedNeighbor_add_eq hH)

end ClosedNeighborhoodDeletion

private lemma indepNum_ge_shearer_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V = n → H.CliqueFree 3 →
        (Fintype.card V : ℝ) *
          shearerPhi ((2 * (#H.edgeFinset : ℝ)) / (Fintype.card V : ℝ)) ≤ (H.indepNum : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ H _ hcard hH
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [hcard]
    · have : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ hn_pos)
      have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
      let dbar : ℝ := (2 * (#H.edgeFinset : ℝ)) / (n : ℝ)
      have hdbar : 0 ≤ dbar := by positivity
      have hdbar_mul : (n : ℝ) * dbar = 2 * (#H.edgeFinset : ℝ) := mul_div_cancel₀ _ hn_r.ne'
      let s : V → Finset V := fun v ↦ Finset.univ \ insert v (H.neighborFinset v)
      have hv_bound : ∀ v : V,
          1 + (#(s v) : ℝ) * shearerPhi dbar +
            shearerPhiDeriv dbar *
              (2 * (#(H.induce (s v : Set V)).edgeFinset : ℝ) - (#(s v) : ℝ) * dbar) ≤
            (H.indepNum : ℝ) := fun v ↦ by
        have hcard_sv : Fintype.card (s v : Set V) = #(s v) := by simp
        have hsv_lt : Fintype.card (s v : Set V) < n :=
          hcard_sv.trans_lt ((Finset.card_lt_univ_of_notMem (by simp [s] : v ∉ s v)).trans_eq hcard)
        have hcf_v : (H.induce (s v : Set V)).CliqueFree 3 :=
          (H.cliqueFree_induce_iff (s v : Set V) 3).mpr hH.cliqueFreeOn
        have hlin := shearerPhi_linear_induce_le H (s v) hdbar
          (ih (Fintype.card (s v : Set V)) hsv_lt (H.induce (s v : Set V)) rfl hcf_v)
        have hind_step : ((H.induce (s v : Set V)).indepNum : ℝ) + 1 ≤ (H.indepNum : ℝ) := by
          exact_mod_cast H.indepNum_induce_compl_closedNeighbor_add_one_le v
        linarith
      have hsum_v := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ ↦ hv_bound v
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hcard] at hsum_v
      have hsum_nv : (∑ v : V, (#(s v) : ℝ)) = (n : ℝ) * ((n : ℝ) - 1 - dbar) := by
        have h2e_le : 2 * #H.edgeFinset ≤ Fintype.card V * (Fintype.card V - 1) := by
          have hchoose := H.card_edgeFinset_le_card_choose_two
          rw [Nat.choose_two_right] at hchoose
          have hdiv := Nat.mul_div_le (Fintype.card V * (Fintype.card V - 1)) 2; omega
        rw [← Nat.cast_sum, H.sum_card_compl_closedNeighbor_eq, Nat.cast_sub h2e_le, Nat.cast_mul,
          Nat.cast_sub (Nat.succ_le_of_lt (hcard ▸ hn_pos)), Nat.cast_one, Nat.cast_mul,
          Nat.cast_ofNat, hcard, ← hdbar_mul]; ring
      have hsum_2ev : 2 * (∑ v : V, (#(H.induce (s v : Set V)).edgeFinset : ℝ)) ≤
          (n : ℝ) ^ 2 * dbar - 2 * (n : ℝ) * dbar ^ 2 := by
        have hadd_r : (∑ v : V, 2 * (#(H.induce (s v : Set V)).edgeFinset : ℝ)) +
            2 * ∑ x : V, (H.degree x : ℝ) ^ 2 = (n : ℝ) * (2 * (#H.edgeFinset : ℝ)) := by
          have hnat := sum_two_mul_card_edgeFinset_induce_compl_closedNeighbor_add_eq hH
          rw [hcard] at hnat; exact_mod_cast hnat
        rw [← Finset.mul_sum, ← hdbar_mul] at hadd_r
        have h0 : 0 ≤ ∑ x : V, ((H.degree x : ℝ) - dbar) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
          ← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat,
          ← hdbar_mul] at h0
        nlinarith
      have hderiv_nonpos := shearerPhiDeriv_nonpos hdbar
      have hdiff_ineq := mul_le_mul_of_nonneg_left (shearerPhi_diff_ineq hdbar) hn_r.le
      rw [hsum_nv] at hsum_v
      have hlin_term : -(n : ℝ) * dbar * (dbar - 1) * shearerPhiDeriv dbar ≤
          shearerPhiDeriv dbar *
            (2 * (∑ v : V, (#(H.induce (s v : Set V)).edgeFinset : ℝ)) -
              (n : ℝ) * ((n : ℝ) - 1 - dbar) * dbar) := by nlinarith [hsum_2ev]
      have hstep : (n : ℝ) * ((n : ℝ) * shearerPhi dbar) ≤ (n : ℝ) * (H.indepNum : ℝ) :=
        calc (n : ℝ) * ((n : ℝ) * shearerPhi dbar)
            ≤ (n : ℝ) * ((n : ℝ) * shearerPhi dbar) + ((n : ℝ) * 1 - (n : ℝ) *
                ((dbar + 1) * shearerPhi dbar + dbar * (dbar - 1) * shearerPhiDeriv dbar)) :=
              le_add_of_nonneg_right (sub_nonneg.mpr hdiff_ineq)
          _ = (n : ℝ) * 1 + (n : ℝ) * ((n : ℝ) - 1 - dbar) * shearerPhi dbar +
                (-(n : ℝ) * dbar * (dbar - 1) * shearerPhiDeriv dbar) := by ring
          _ ≤ (n : ℝ) * (H.indepNum : ℝ) := (add_le_add le_rfl hlin_term).trans hsum_v
      rw [hcard]; change (n : ℝ) * shearerPhi dbar ≤ (H.indepNum : ℝ)
      exact le_of_mul_le_mul_left hstep hn_r

/-- **Shearer's triangle-free independence bound** (simplified potential form). Every finite
triangle-free simple graph `H` on `V` with average degree $\bar{d} = 2 e(H) / |V|$ satisfies
$\frac{2}{3} |V| \frac{\ln(\bar{d} + 2)}{\bar{d} + 1} \le \alpha(H)$. -/
theorem indepNum_ge_shearer_of_cliqueFree_three {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.CliqueFree 3) :
    (2 / 3 : ℝ) * (Fintype.card V : ℝ) *
      Real.log ((2 * (#H.edgeFinset : ℝ)) / (Fintype.card V : ℝ) + 2) /
      ((2 * (#H.edgeFinset : ℝ)) / (Fintype.card V : ℝ) + 1) ≤ (H.indepNum : ℝ) := by
  have h := indepNum_ge_shearer_aux (Fintype.card V) H rfl hH; unfold shearerPhi at h
  linarith [show (2 / 3 : ℝ) * (Fintype.card V : ℝ) *
      Real.log ((2 * (#H.edgeFinset : ℝ)) / (Fintype.card V : ℝ) + 2) /
      ((2 * (#H.edgeFinset : ℝ)) / (Fintype.card V : ℝ) + 1) =
    (Fintype.card V : ℝ) * ((2 / 3 : ℝ) *
      Real.log ((2 * (#H.edgeFinset : ℝ)) / (Fintype.card V : ℝ) + 2) /
      ((2 * (#H.edgeFinset : ℝ)) / (Fintype.card V : ℝ) + 1)) by ring]

/-- Degree-bound corollary of Shearer's triangle-free bound when `∀ v, H.degree v ≤ Δ`. -/
theorem indepNum_ge_shearer_degree_bound_of_cliqueFree_three {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {Δ : ℕ} (hH : H.CliqueFree 3)
    (hdeg : ∀ v, H.degree v ≤ Δ) :
    (2 / 3 : ℝ) * (Fintype.card V : ℝ) * Real.log ((Δ : ℝ) + 2) / ((Δ : ℝ) + 1) ≤
      (H.indepNum : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · have hdbar_le : (2 * (#H.edgeFinset : ℝ)) / (Fintype.card V : ℝ) ≤ (Δ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hsum : 2 * #H.edgeFinset ≤ Fintype.card V * Δ := by
        rw [← H.sum_degrees_eq_twice_card_edges]
        exact (Finset.sum_le_sum fun v _ ↦ hdeg v).trans
          (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
      have hr : (2 * (#H.edgeFinset : ℝ)) ≤ (Fintype.card V : ℝ) * (Δ : ℝ) := by
        exact_mod_cast hsum
      linarith
    have hanti := antitoneOn_shearerPhi
      (by positivity : (0 : ℝ) ≤ (2 * (#H.edgeFinset : ℝ)) / (Fintype.card V : ℝ))
      (Nat.cast_nonneg Δ) hdbar_le
    have hmul := mul_le_mul_of_nonneg_left hanti (Nat.cast_nonneg (Fintype.card V))
    have heq : (2 / 3 : ℝ) * (Fintype.card V : ℝ) * Real.log ((Δ : ℝ) + 2) / ((Δ : ℝ) + 1) =
        (Fintype.card V : ℝ) * shearerPhi (Δ : ℝ) := by unfold shearerPhi; ring
    exact heq ▸ hmul.trans (indepNum_ge_shearer_aux (Fintype.card V) H rfl hH)

/-- Maximum-degree specialization of Shearer's triangle-free bound. -/
theorem indepNum_ge_shearer_maxDegree_of_cliqueFree_three {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.CliqueFree 3) :
    (2 / 3 : ℝ) * (Fintype.card V : ℝ) * Real.log ((H.maxDegree : ℝ) + 2) /
      ((H.maxDegree : ℝ) + 1) ≤ (H.indepNum : ℝ) :=
  indepNum_ge_shearer_degree_bound_of_cliqueFree_three hH H.degree_le_maxDegree

/-! ### 3. Ajtai–Komlós–Szemerédi and Bollobás Locally Sparse Bound -/

private def bernoulliWeight {α : Type*} (N : ℕ) (p : ℝ) (W : Finset α) : ℝ :=
  p ^ W.card * (1 - p) ^ (N - W.card)

private lemma bernoulliWeight_nonneg {α : Type*} {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W : Finset α) : 0 ≤ bernoulliWeight N p W := by
  unfold bernoulliWeight; have : 0 ≤ 1 - p := by linarith
  positivity

private lemma sum_powerset_bernoulli {α : Type*} (S : Finset α) (p : ℝ) :
    ∑ B ∈ S.powerset, p ^ B.card * (1 - p) ^ (S.card - B.card) = 1 := by
  rw [Finset.sum_powerset]
  have hinner : ∀ k ∈ Finset.range (S.card + 1),
      (∑ B ∈ S.powersetCard k, p ^ B.card * (1 - p) ^ (S.card - B.card)) =
        p ^ k * (1 - p) ^ (S.card - k) * (S.card.choose k : ℝ) := fun k _ ↦ by
    have hcongr : ∑ B ∈ S.powersetCard k, p ^ B.card * (1 - p) ^ (S.card - B.card) =
        ∑ _B ∈ S.powersetCard k, p ^ k * (1 - p) ^ (S.card - k) :=
      Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_powersetCard.mp hB).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, ← add_pow, add_sub_cancel, one_pow]

private lemma sum_bernoulliWeight_superset {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    (p : ℝ) :
    ∑ W ∈ Finset.univ.filter (fun W : Finset V ↦ A ⊆ W),
      bernoulliWeight (Fintype.card V) p W = p ^ A.card := by
  let S : Finset V := Finset.univ \ A
  have hS_card : S.card = Fintype.card V - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  have hbij : ∑ W ∈ Finset.univ.filter (fun W : Finset V ↦ A ⊆ W),
      bernoulliWeight (Fintype.card V) p W =
      ∑ B ∈ S.powerset, p ^ A.card * (p ^ B.card * (1 - p) ^ (S.card - B.card)) := by
    refine Finset.sum_bij (fun W _ ↦ W \ A)
      (fun W _ ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ W) Finset.Subset.rfl))
      (fun W₁ hW₁ W₂ hW₂ heq ↦ by
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW₁).2, heq,
          Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW₂).2])
      (fun B hB ↦ ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left
          ((Finset.disjoint_sdiff (s := A) (t := Finset.univ)).mono_right
            (Finset.mem_powerset.mp hB))⟩) fun W hW ↦ ?_
    have hW_card : W.card = A.card + (W \ A).card := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW).2,
        Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    have hA_le : A.card ≤ Fintype.card V := by
      simpa using Finset.card_le_card (Finset.subset_univ A)
    unfold bernoulliWeight
    rw [hW_card, hS_card, pow_add,
      show Fintype.card V - (A.card + (W \ A).card) = Fintype.card V - A.card - (W \ A).card by
        omega]; ring
  rw [hbij, ← Finset.mul_sum, sum_powerset_bernoulli, mul_one]

private lemma sum_bernoulliWeight_eq_one {V : Type*} [Fintype V] (p : ℝ) :
    ∑ W : Finset V, bernoulliWeight (Fintype.card V) p W = 1 := by
  classical
  have hfilt : (Finset.univ.filter fun W : Finset V ↦ ∅ ⊆ W) = Finset.univ := by ext W; simp
  simpa [hfilt] using sum_bernoulliWeight_superset (∅ : Finset V) p

private lemma sum_count_superset_mul_bernoulliWeight {ι V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset ι) (f : ι → Finset V) {k : ℕ} (hk : ∀ i ∈ S, #(f i) = k) (p : ℝ) :
    ∑ W : Finset V, (#(S.filter fun i ↦ f i ⊆ W) : ℝ) * bernoulliWeight (Fintype.card V) p W =
      (#S : ℝ) * p ^ k := by
  have hW_eq : ∀ W : Finset V,
      (#(S.filter fun i ↦ f i ⊆ W) : ℝ) * bernoulliWeight (Fintype.card V) p W =
        ∑ i ∈ S, if f i ⊆ W then bernoulliWeight (Fintype.card V) p W else 0 := fun W ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hW_eq]; rw [Finset.sum_comm]
  have hinner : ∀ i ∈ S,
      (∑ W : Finset V, if f i ⊆ W then bernoulliWeight (Fintype.card V) p W else 0) = p ^ k :=
    fun i hi ↦ by rw [← Finset.sum_filter, sum_bernoulliWeight_superset, hk i hi]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

private lemma sum_card_mul_bernoulliWeight {V : Type*} [Fintype V] (p : ℝ) :
    ∑ W : Finset V, (W.card : ℝ) * bernoulliWeight (Fintype.card V) p W =
      (Fintype.card V : ℝ) * p := by
  classical
  have h := sum_count_superset_mul_bernoulliWeight (Finset.univ : Finset V) singleton
    (k := 1) (fun _ _ ↦ Finset.card_singleton _) p
  have hcard : ∀ W : Finset V, #(Finset.univ.filter fun v : V ↦ ({v} : Finset V) ⊆ W) = #W :=
    fun W ↦ by simp [Finset.singleton_subset_iff]
  simpa [hcard] using h

private lemma sum_two_mul_edge_mul_bernoulliWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) :
    ∑ W : Finset V,
        (2 * (#(G.induce (W : Set V)).edgeFinset : ℝ)) * bernoulliWeight (Fintype.card V) p W =
      (2 * (#G.edgeFinset : ℝ)) * p ^ 2 := by
  classical
  let D : Finset (V × V) := Finset.univ.filter fun q : V × V ↦ G.Adj q.1 q.2
  have h := sum_count_superset_mul_bernoulliWeight D (fun q ↦ ({q.1, q.2} : Finset V)) (k := 2)
    (fun q hq ↦ Finset.card_pair (G.ne_of_adj (Finset.mem_filter.mp hq).2)) p
  have hcard : ∀ W : Finset V, (#(D.filter fun q ↦ ({q.1, q.2} : Finset V) ⊆ W) : ℝ) =
      2 * (#(G.induce (W : Set V)).edgeFinset : ℝ) := fun W ↦ by
    suffices #(D.filter fun q ↦ ({q.1, q.2} : Finset V) ⊆ W) =
        2 * #(G.induce (W : Set V)).edgeFinset by exact_mod_cast this
    rw [two_mul_card_edgeFinset_induce]; congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, D, Finset.mem_univ, true_and,
      Finset.insert_subset_iff, Finset.singleton_subset_iff]; tauto
  have hD : (#D : ℝ) = 2 * (#G.edgeFinset : ℝ) := by exact_mod_cast G.two_mul_card_edgeFinset.symm
  simpa only [hcard, hD] using h

private lemma indepNum_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (U : Finset V) :
    (G.induce (U : Set V)).indepNum ≤ G.indepNum := by
  obtain ⟨I', hI'_indep, hI'_card⟩ := (G.induce (U : Set V)).exists_isNIndepSet_indepNum
  let I : Finset V := I'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI_indep : G.IsIndepSet (I : Set V) := fun a ha b hb hab hadj ↦ by
    simp only [I, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨w, hw, rfl⟩ := hb
    exact hI'_indep hu hw (fun h ↦ hab (congrArg Subtype.val h)) hadj
  simpa [I, hI'_card] using hI_indep.card_le_indepNum

private lemma bollobas_algebraic_bound {N Δ t₃ T e2 α : ℝ} (hN : 0 < N) (hΔ : 0 < Δ)
    (ht₃ : t₃ ≤ T) (hVT : N ≤ T) (he2 : e2 ≤ N * Δ) (hα0 : 0 ≤ α)
    (hmom : ∀ {p z₀ : ℝ}, 0 ≤ p → p ≤ 1 → 0 < z₀ →
      (shearerPhi z₀ - z₀ * shearerPhiDeriv z₀) * (N * p - t₃ * p ^ 3) +
        shearerPhiDeriv z₀ * (e2 * p ^ 2) ≤ α) :
    N / (10 * Δ) * (Real.log Δ - (1 / 2 : ℝ) * Real.log (T / N)) ≤ α := by
  let r : ℝ := T / N
  have hr_ge_one : 1 ≤ r := (one_le_div hN).mpr hVT
  have hr_pos : 0 < r := by positivity
  have hsqr_ge_one : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr_ge_one
  have hsqr_pos : 0 < Real.sqrt r := by positivity
  let K : ℝ := Δ / Real.sqrt r
  have hK_pos : 0 < K := by positivity
  have hlogK : Real.log K = Real.log Δ - (1 / 2 : ℝ) * Real.log r := by
    dsimp only [K]; rw [Real.log_div hΔ.ne' hsqr_pos.ne', Real.log_sqrt hr_pos.le]; ring
  change N / (10 * Δ) * (Real.log Δ - (1 / 2 : ℝ) * Real.log r) ≤ α; rw [← hlogK]
  by_cases hK_le : K ≤ 1
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos hK_pos.le hK_le)).trans hα0
  · push Not at hK_le
    let p : ℝ := (2 / 3 : ℝ) / Real.sqrt r
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 / 3) zero_lt_one hsqr_ge_one]
    let z₀ : ℝ := (6 / 5 : ℝ) * K
    have hz₀_pos : 0 < z₀ := by positivity
    let c₀ : ℝ := shearerPhi z₀ - z₀ * shearerPhiDeriv z₀
    have hφ_pos := shearerPhi_pos hz₀_pos.le
    have hφ'_neg := shearerPhiDeriv_neg hz₀_pos.le
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; nlinarith
    have hsum_W := hmom (by positivity : 0 ≤ p) hp1 hz₀_pos
    have hp_sq : p ^ 2 = (4 / 9 : ℝ) / r := by
      dsimp only [p]; rw [div_pow, Real.sq_sqrt hr_pos.le]; norm_num
    have hp_cube : p ^ 3 = (8 / 27 : ℝ) / (r * Real.sqrt r) := by
      rw [show p ^ 3 = p ^ 2 * p by ring, hp_sq]; dsimp only [p]; ring
    have hT_eq : T = r * N := (div_mul_cancel₀ T hN.ne').symm
    have hmom1 : (10 / 27 : ℝ) * (N / Real.sqrt r) ≤ N * p - t₃ * p ^ 3 := by
      have htri := mul_le_mul_of_nonneg_right (hT_eq ▸ ht₃) (by positivity : 0 ≤ p ^ 3)
      have hcalc : N * p - r * N * p ^ 3 = (10 / 27 : ℝ) * (N / Real.sqrt r) := by
        rw [hp_cube]; dsimp only [p]; field_simp; ring
      linarith
    have hmom2 : e2 * p ^ 2 ≤ (12 / 27 : ℝ) * K * (N / Real.sqrt r) := by
      have h1 := mul_le_mul_of_nonneg_right he2 (by positivity : 0 ≤ p ^ 2)
      have h2 : N * Δ * p ^ 2 = (12 / 27 : ℝ) * K * (N / Real.sqrt r) := by
        rw [hp_sq]; dsimp only [K]; have hsq := Real.mul_self_sqrt hr_pos.le
        field_simp; nlinarith [hsq]
      linarith
    have hcancel : (10 / 27 : ℝ) * (N / Real.sqrt r) * shearerPhi z₀ ≤ α := by
      have h1 := mul_le_mul_of_nonneg_left hmom1 hc₀_pos.le
      have h2 : shearerPhiDeriv z₀ * ((12 / 27 : ℝ) * K * (N / Real.sqrt r)) ≤
          shearerPhiDeriv z₀ * (e2 * p ^ 2) := by nlinarith [hmom2, hφ'_neg]
      have hid : c₀ * ((10 / 27 : ℝ) * (N / Real.sqrt r)) +
          shearerPhiDeriv z₀ * ((12 / 27 : ℝ) * K * (N / Real.sqrt r)) =
          (10 / 27 : ℝ) * (N / Real.sqrt r) * shearerPhi z₀ := by dsimp only [c₀, z₀]; ring
      dsimp only [c₀] at h1 hid; linarith
    rw [show N / Real.sqrt r = N * K / Δ by dsimp only [K]; field_simp] at hcancel
    unfold shearerPhi at hcancel
    have hlog_gt : Real.log K ≤ Real.log (z₀ + 2) :=
      Real.log_le_log hK_pos (by dsimp only [z₀]; linarith)
    have hlogK_pos : 0 < Real.log K := Real.log_pos hK_le
    have hrat_le : (1 : ℝ) / 10 ≤ (10 / 27 : ℝ) * K * (2 / 3 : ℝ) / (z₀ + 1) := by
      rw [le_div_iff₀ (by positivity)]; dsimp only [z₀]; linarith
    refine (?_ : N / (10 * Δ) * Real.log K ≤ _).trans hcancel
    calc N / (10 * Δ) * Real.log K = (N / Δ) * ((1 / 10 : ℝ) * Real.log K) := by ring
      _ ≤ (N / Δ) * (((10 / 27 : ℝ) * K * (2 / 3 : ℝ) / (z₀ + 1)) * Real.log (z₀ + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hrat_le hlog_gt hlogK_pos.le (by positivity))
            (by positivity)
      _ = (10 / 27 : ℝ) * (N * K / Δ) * ((2 / 3 : ℝ) * Real.log (z₀ + 2) / (z₀ + 1)) := by ring

section BollobasLocallySparse

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Deterministic triangle-deletion alteration.** Deleting at most one vertex per `3`-clique in
`W` produces `U ⊆ W` with `(G.induce U).CliqueFree 3`,
`#W ≤ #U + #((G.cliqueFinset 3).filter (· ⊆ W))`, and
`#(G.induce U).edgeFinset ≤ #(G.induce W).edgeFinset`. -/
theorem exists_cliqueFree_three_subset_of_finset (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) :
    ∃ U ⊆ W, (G.induce (U : Set V)).CliqueFree 3 ∧
      W.card ≤ U.card + #((G.cliqueFinset 3).filter (· ⊆ W)) ∧
      #(G.induce (U : Set V)).edgeFinset ≤ #(G.induce (W : Set V)).edgeFinset := by
  suffices haux : ∀ (k : ℕ) (W : Finset V), #((G.cliqueFinset 3).filter (· ⊆ W)) ≤ k →
      ∃ U ⊆ W, (G.induce (U : Set V)).CliqueFree 3 ∧ W.card ≤ U.card + k by
    obtain ⟨U, hUW, hcf, hcard⟩ := haux _ W le_rfl
    refine ⟨U, hUW, hcf, hcard, Nat.le_of_mul_le_mul_left ?_ zero_lt_two⟩
    rw [two_mul_card_edgeFinset_induce, two_mul_card_edgeFinset_induce]
    exact Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.product_subset_product hUW hUW))
  intro k; induction k with
  | zero =>
    intro W hk
    refine ⟨W, Finset.Subset.rfl, (G.cliqueFree_induce_iff _ _).mpr fun C hCW hC3 ↦ ?_, by omega⟩
    have hmem : C ∈ (G.cliqueFinset 3).filter (· ⊆ W) :=
      Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr hC3, Finset.coe_subset.mp hCW⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hk)] at hmem; exact Finset.notMem_empty C hmem
  | succ k ih =>
    intro W hk
    by_cases h0 : #((G.cliqueFinset 3).filter (· ⊆ W)) = 0
    · obtain ⟨U, hUW, hcf, hcard⟩ := ih W (by omega); exact ⟨U, hUW, hcf, by omega⟩
    · obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      rw [Finset.mem_filter, mem_cliqueFinset_iff] at hC
      obtain ⟨v, hvC⟩ := Finset.card_pos.mp (by rw [hC.1.card_eq]; omega)
      let W' : Finset V := W.erase v
      have hssub : (G.cliqueFinset 3).filter (· ⊆ W') ⊂ (G.cliqueFinset 3).filter (· ⊆ W) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun C' hC' ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hC').1,
            (Finset.mem_filter.mp hC').2.trans (Finset.erase_subset v W)⟩, fun heq ↦ ?_⟩
        have hC_mem : C ∈ (G.cliqueFinset 3).filter (· ⊆ W) :=
          Finset.mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr hC.1, hC.2⟩
        rw [← heq, Finset.mem_filter] at hC_mem; exact (Finset.notMem_erase v W) (hC_mem.2 hvC)
      obtain ⟨U, hUW', hcf, hcard⟩ := ih W' (by have := Finset.card_lt_card hssub; omega)
      have hw_card : #W' + 1 = #W := Finset.card_erase_add_one (hC.2 hvC)
      exact ⟨U, hUW'.trans (Finset.erase_subset v W), hcf, by omega⟩

/-- **Bollobás's locally sparse independence bound** (*Random Graphs*, Lemma 12.16). If `1 ≤ Δ`,
`∀ v, G.degree v ≤ Δ`, `#(G.cliqueFinset 3) ≤ T`, and `|V| ≤ T`, then
`(|V| / (10 * Δ)) * (Real.log Δ - (1 / 2) * Real.log (T / |V|)) ≤ G.indepNum`. -/
theorem indepNum_ge_of_cliqueFinset_three_le {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    {T : ℝ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hT : (#(G.cliqueFinset 3) : ℝ) ≤ T)
    (hVT : (Fintype.card V : ℝ) ≤ T) :
    (Fintype.card V : ℝ) / (10 * (Δ : ℝ)) *
      (Real.log (Δ : ℝ) - (1 / 2 : ℝ) * Real.log (T / (Fintype.card V : ℝ))) ≤
      (G.indepNum : ℝ) := by
  let N : ℕ := Fintype.card V
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · simp [N] at hN0; simp [hN0]
  · have h2e_bound : 2 * (#G.edgeFinset : ℝ) ≤ (N : ℝ) * (Δ : ℝ) := by
      have hnat : 2 * #G.edgeFinset ≤ N * Δ := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        exact (Finset.sum_le_sum fun v _ ↦ hdeg v).trans
          (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
      exact_mod_cast hnat
    refine bollobas_algebraic_bound (by positivity) (by positivity) hT hVT h2e_bound
      (Nat.cast_nonneg _) fun {p z₀} hp0 hp1 hz₀_pos ↦ ?_
    let c₀ : ℝ := shearerPhi z₀ - z₀ * shearerPhiDeriv z₀
    have hφ_pos := shearerPhi_pos hz₀_pos.le
    have hφ'_neg := shearerPhiDeriv_neg hz₀_pos.le
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; nlinarith
    have hW_bound : ∀ W : Finset V, c₀ * ((W.card : ℝ) * bernoulliWeight N p W) -
        c₀ * ((#((G.cliqueFinset 3).filter (· ⊆ W)) : ℝ) * bernoulliWeight N p W) +
        shearerPhiDeriv z₀ * ((2 * (#(G.induce (W : Set V)).edgeFinset : ℝ)) *
          bernoulliWeight N p W) ≤ (G.indepNum : ℝ) * bernoulliWeight N p W := fun W ↦ by
      have hμ := bernoulliWeight_nonneg (N := N) hp0 hp1 W
      suffices c₀ * ((W.card : ℝ) - (#((G.cliqueFinset 3).filter (· ⊆ W)) : ℝ)) +
          shearerPhiDeriv z₀ * (2 * (#(G.induce (W : Set V)).edgeFinset : ℝ)) ≤ (G.indepNum : ℝ) by
        have hmul := mul_le_mul_of_nonneg_right this hμ; linarith
      obtain ⟨U, _, hU_cf, hU_card, hU_edge⟩ := G.exists_cliqueFree_three_subset_of_finset W
      have hlin := shearerPhi_linear_induce_le G U hz₀_pos.le
        (indepNum_ge_shearer_aux (Fintype.card (U : Set V)) (G.induce (U : Set V)) rfl hU_cf)
      have hcard_r : (W.card : ℝ) ≤ (U.card : ℝ) + (#((G.cliqueFinset 3).filter (· ⊆ W)) : ℝ) := by
        exact_mod_cast hU_card
      have hedge_r : (#(G.induce (U : Set V)).edgeFinset : ℝ) ≤
          (#(G.induce (W : Set V)).edgeFinset : ℝ) := by exact_mod_cast hU_edge
      have hind_le : ((G.induce (U : Set V)).indepNum : ℝ) ≤ (G.indepNum : ℝ) := by
        exact_mod_cast indepNum_induce_le G U
      dsimp only [c₀] at *; nlinarith
    have hsum_W := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset V))) fun W _ ↦ hW_bound W
    have htri_sum := sum_count_superset_mul_bernoulliWeight (G.cliqueFinset 3) (fun C ↦ C)
      (k := 3) (fun _ hC ↦ (G.mem_cliqueFinset_iff.mp hC).card_eq) p
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_W
    dsimp only [N] at hsum_W ⊢
    rw [sum_card_mul_bernoulliWeight, htri_sum, sum_two_mul_edge_mul_bernoulliWeight,
      sum_bernoulliWeight_eq_one, mul_one] at hsum_W
    dsimp only [c₀] at hsum_W; linarith

/-- Maximum-degree specialization of Bollobás's locally sparse independence bound. -/
theorem indepNum_ge_maxDegree_of_cliqueFinset_three_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : ℝ} (hΔ : 1 ≤ G.maxDegree) (hT : (#(G.cliqueFinset 3) : ℝ) ≤ T)
    (hVT : (Fintype.card V : ℝ) ≤ T) :
    (Fintype.card V : ℝ) / (10 * (G.maxDegree : ℝ)) *
      (Real.log (G.maxDegree : ℝ) - (1 / 2 : ℝ) * Real.log (T / (Fintype.card V : ℝ))) ≤
      (G.indepNum : ℝ) :=
  indepNum_ge_of_cliqueFinset_three_le hΔ G.degree_le_maxDegree hT hVT

/-- Unconditional clamped Bollobás bound with `T = max #(G.cliqueFinset 3) |V|` when
`1 ≤ G.maxDegree`. -/
theorem indepNum_ge_bollobas_max {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    (Fintype.card V : ℝ) / (10 * (G.maxDegree : ℝ)) *
      (Real.log (G.maxDegree : ℝ) - (1 / 2 : ℝ) *
        Real.log ((max #(G.cliqueFinset 3) (Fintype.card V) : ℕ) / (Fintype.card V : ℝ))) ≤
      (G.indepNum : ℝ) :=
  indepNum_ge_maxDegree_of_cliqueFinset_three_le hΔ
    (by exact_mod_cast le_max_left #(G.cliqueFinset 3) (Fintype.card V))
    (by exact_mod_cast le_max_right #(G.cliqueFinset 3) (Fintype.card V))

/-- Unclamped specialization of Bollobás's bound when `|V| ≤ #(G.cliqueFinset 3)` and
`1 ≤ G.maxDegree`. -/
theorem indepNum_ge_bollobas_of_card_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : 1 ≤ G.maxDegree) (hcard : Fintype.card V ≤ #(G.cliqueFinset 3)) :
    (Fintype.card V : ℝ) / (10 * (G.maxDegree : ℝ)) *
      (Real.log (G.maxDegree : ℝ) -
        (1 / 2 : ℝ) * Real.log ((#(G.cliqueFinset 3) : ℝ) / (Fintype.card V : ℝ))) ≤
      (G.indepNum : ℝ) :=
  indepNum_ge_maxDegree_of_cliqueFinset_three_le hΔ le_rfl (by exact_mod_cast hcard)

end BollobasLocallySparse

/-! ### 4. Sharpness of the Triangle-Floor Condition `|V| ≤ T` -/

/-- The **triangle-with-tail graph** $G_L$ on `Fin (L + 3)`: `{0, 1, 2}` is a `3`-clique and
`2, 3, ..., L + 2` is an attached path of length `L`. -/
def triangleTailGraph (L : ℕ) : SimpleGraph (Fin (L + 3)) where
  Adj u v := u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨
    (2 ≤ u.1 ∧ v.1 = u.1 + 1) ∨ (2 ≤ v.1 ∧ u.1 = v.1 + 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h3 ↦ Or.inl ⟨h3.2, h3.1⟩) (Or.inr ·.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem triangleTailGraph_def (L : ℕ) :
    (triangleTailGraph L).Adj = fun u v : Fin (L + 3) ↦ u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨
      (2 ≤ u.1 ∧ v.1 = u.1 + 1) ∨ (2 ≤ v.1 ∧ u.1 = v.1 + 1)) := rfl

@[simp, grind =]
theorem triangleTailGraph_adj {L : ℕ} (u v : Fin (L + 3)) :
    (triangleTailGraph L).Adj u v ↔ u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨
      (2 ≤ u.1 ∧ v.1 = u.1 + 1) ∨ (2 ≤ v.1 ∧ u.1 = v.1 + 1)) := Iff.rfl

/-- Canonical `DecidableRel` instance for adjacency in `triangleTailGraph L`. -/
instance instDecidableRelTriangleTailGraphAdj (L : ℕ) : DecidableRel (triangleTailGraph L).Adj :=
  fun u v ↦ decidable_of_iff _ (triangleTailGraph_adj u v).symm

/-- Every triangle-with-tail graph `triangleTailGraph L` is connected. -/
theorem connected_triangleTailGraph (L : ℕ) : (triangleTailGraph L).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let v₀ : Fin (L + 3) := ⟨0, by omega⟩
  refine ⟨v₀, fun w ↦ ?_⟩
  have hreach : ∀ (k : ℕ) (hk : k < L + 3), (triangleTailGraph L).Reachable v₀ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ih =>
      intro hk; rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · exact Adj.reachable ((triangleTailGraph_adj _ _).mpr
          ⟨by intro h; have := congrArg Fin.val h; simp [v₀] at this,
            Or.inl ⟨by simp [v₀], by simp; omega⟩⟩)
      · exact (ih (by omega)).trans (Adj.reachable ((triangleTailGraph_adj _ _).mpr
          ⟨by intro h; have := congrArg Fin.val h; simp at this, Or.inr (Or.inl ⟨hk2, rfl⟩)⟩))
  exact hreach w.1 w.2

private lemma card_triple_le_three {α : Type*} [DecidableEq α] (a b c : α) :
    #({a, b, c} : Finset α) ≤ 3 :=
  (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

/-- For every `L ≥ 1`, `triangleTailGraph L` has maximum degree `3` (attained at vertex `2`). -/
theorem maxDegree_triangleTailGraph {L : ℕ} (hL : 1 ≤ L) :
    (triangleTailGraph L).maxDegree = 3 := by
  let G := triangleTailGraph L
  apply le_antisymm
  · refine G.maxDegree_le_of_forall_degree_le 3 fun u ↦ ?_
    rcases lt_trichotomy u.1 2 with hu2 | hu2 | hu2
    · refine (Finset.card_le_card (t := ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset _))
        fun v hv ↦ ?_).trans (card_triple_le_three _ _ _)
      rw [mem_neighborFinset, triangleTailGraph_adj] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · refine (Finset.card_le_card (t := ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩} : Finset _))
        fun v hv ↦ ?_).trans (card_triple_le_three _ _ _)
      rw [mem_neighborFinset, triangleTailGraph_adj] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · have himg : (G.neighborFinset u).image Fin.val ⊆ ({u.1 - 1, u.1 + 1} : Finset ℕ) :=
        fun x hx ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
          rw [mem_neighborFinset, triangleTailGraph_adj] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      rw [← G.card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card himg).trans ((Finset.card_insert_le _ _).trans (by simp))
  · let u₂ : Fin (L + 3) := ⟨2, by omega⟩
    let S : Finset (Fin (L + 3)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩}
    have hsub : S ⊆ G.neighborFinset u₂ := fun w hw ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset, triangleTailGraph_adj]
      rcases hw with rfl | rfl | rfl
      · exact ⟨Fin.ne_of_val_ne (by simp [u₂]), Or.inl ⟨by simp [u₂], by simp⟩⟩
      · exact ⟨Fin.ne_of_val_ne (by simp [u₂]), Or.inl ⟨by simp [u₂], by simp⟩⟩
      · exact ⟨Fin.ne_of_val_ne (by simp [u₂]), Or.inr (Or.inl ⟨by simp [u₂], rfl⟩)⟩
    have hcard3 : #S = 3 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [Fin.ext_iff]
    exact (hcard3 ▸ Finset.card_le_card hsub).trans (G.degree_le_maxDegree u₂)

/-- Every `triangleTailGraph L` contains exactly `1` triangle (`{0, 1, 2}`). -/
theorem card_cliqueFinset_three_triangleTailGraph (L : ℕ) :
    #((triangleTailGraph L).cliqueFinset 3) = 1 := by
  let G := triangleTailGraph L
  let T₀ : Finset (Fin (L + 3)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  have hT₀_card : #T₀ = 3 := by
    dsimp only [T₀]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [Fin.ext_iff]
  have hT₀_clique : G.IsNClique 3 T₀ := ⟨fun a ha b hb hab ↦ by
    simp only [T₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rw [triangleTailGraph_adj]; refine ⟨hab, Or.inl ⟨?_, ?_⟩⟩
    · rcases ha with rfl | rfl | rfl <;> simp
    · rcases hb with rfl | rfl | rfl <;> simp, hT₀_card⟩
  have heq : G.cliqueFinset 3 = {T₀} := by
    ext C; rw [Finset.mem_singleton, mem_cliqueFinset_iff]
    refine ⟨fun hC ↦ ?_, fun h ↦ h ▸ hT₀_clique⟩
    have hC_ne : C.Nonempty := Finset.card_pos.mp (by rw [hC.card_eq]; omega)
    let m : Fin (L + 3) := C.max' hC_ne
    have hm_mem : m ∈ C := Finset.max'_mem C hC_ne
    have hm_lt3 : m.1 < 3 := by
      by_contra! hm3
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
        (by rw [Finset.card_erase_of_mem hm_mem, hC.card_eq]; omega : 1 < #(C.erase m))
      rw [Finset.mem_erase] at ha hb
      have ha_lt :=
        Nat.lt_of_le_of_ne (Fin.le_def.mp (Finset.le_max' C a ha.2)) (Fin.val_ne_of_ne ha.1)
      have hb_lt :=
        Nat.lt_of_le_of_ne (Fin.le_def.mp (Finset.le_max' C b hb.2)) (Fin.val_ne_of_ne hb.1)
      have hadj_a := (triangleTailGraph_adj m a).mp (hC.isClique hm_mem ha.2 ha.1.symm)
      have hadj_b := (triangleTailGraph_adj m b).mp (hC.isClique hm_mem hb.2 hb.1.symm)
      exact hab (Fin.ext (by omega))
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hC.card_eq, hT₀_card])
    have hx_lt3 : x.1 < 3 := Nat.lt_of_le_of_lt (Fin.le_def.mp (Finset.le_max' C x hx)) hm_lt3
    simp only [T₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [heq, Finset.card_singleton]

/-- **Sharpness of the triangle-floor hypothesis `|V| ≤ T`.** On `triangleTailGraph (2 ^ 90)`,
evaluating Bollobás's expression directly at `T = #(cliqueFinset 3) = 1` without clamping `|V| ≤ T`
yields a value strictly larger than `|V| ≥ indepNum`. -/
theorem indepNum_triangleTailGraph_lt_unclamped_bollobas :
    ((triangleTailGraph (2 ^ 90)).indepNum : ℝ) < (Fintype.card (Fin (2 ^ 90 + 3)) : ℝ) /
      (10 * ((triangleTailGraph (2 ^ 90)).maxDegree : ℝ)) *
      (Real.log ((triangleTailGraph (2 ^ 90)).maxDegree : ℝ) - (1 / 2 : ℝ) *
        Real.log ((#((triangleTailGraph (2 ^ 90)).cliqueFinset 3) : ℝ) /
          (Fintype.card (Fin (2 ^ 90 + 3)) : ℝ))) := by
  let G := triangleTailGraph (2 ^ 90)
  have hmax : G.maxDegree = 3 := maxDegree_triangleTailGraph (Nat.one_le_pow 90 2 zero_lt_two)
  have htri : #(G.cliqueFinset 3) = 1 := card_cliqueFinset_three_triangleTailGraph (2 ^ 90)
  obtain ⟨I, _, hI_card⟩ := G.exists_isNIndepSet_indepNum
  have hind_le : G.indepNum ≤ Fintype.card (Fin (2 ^ 90 + 3)) := by
    rw [← hI_card, ← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ I)
  have hind_r : (G.indepNum : ℝ) ≤ (Fintype.card (Fin (2 ^ 90 + 3)) : ℝ) := by
    exact_mod_cast hind_le
  let N : ℝ := (Fintype.card (Fin (2 ^ 90 + 3)) : ℝ)
  have hN_eq : N = (2 : ℝ) ^ 90 + 3 := by dsimp only [N]; rw [Fintype.card_fin]; push_cast; ring
  have hN_gt_pow : (2 : ℝ) ^ 90 < N := by linarith
  have hlogN : 90 * Real.log 2 < Real.log N := by
    have h := Real.log_lt_log (by positivity) hN_gt_pow; rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog_inv : Real.log ((1 : ℝ) / N) = -Real.log N := by rw [one_div, Real.log_inv]
  change (G.indepNum : ℝ) < N / (10 * (G.maxDegree : ℝ)) *
    (Real.log (G.maxDegree : ℝ) - (1 / 2 : ℝ) * Real.log ((#(G.cliqueFinset 3) : ℝ) / N))
  rw [hmax, htri, Nat.cast_ofNat, Nat.cast_one, hlog_inv]
  have hfactor : (30 : ℝ) < Real.log 3 - (1 / 2 : ℝ) * (-Real.log N) := by
    linarith [Real.log_two_gt_d9]
  have hpos : 0 < N / 30 := by positivity
  exact hind_r.trans_lt (by linarith [mul_lt_mul_of_pos_left hfactor hpos])

end SimpleGraph
