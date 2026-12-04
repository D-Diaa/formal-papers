module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Graph Cut Discrepancy and the Erdős--Goldberg--Pach--Spencer Theorem

This module develops ordered edge counts, empirical edge densities, the Rademacher fourth-moment
Khintchine inequality over linear forms, and the Erdős--Goldberg--Pach--Spencer / Scott--Bollobás
graph cut discrepancy theorem for finite simple graphs, together with non-vacuity and sharpness
witnesses.

## Main declarations

- `SimpleGraph.orderedEdgeCount`, `SimpleGraph.orderedEdgeCount_def`,
  `SimpleGraph.orderedEdgeCount_nonneg`, `SimpleGraph.orderedEdgeCount_univ_eq_two_mul_card`,
  `SimpleGraph.orderedEdgeCount_eq_two_mul_card_induce`: ordered adjacent-pair count on a finite
  vertex subset and its exact relation to induced edge cardinality.
- `SimpleGraph.empiricalEdgeDensity`, `SimpleGraph.empiricalEdgeDensity_def`,
  `SimpleGraph.empiricalEdgeDensity_nonneg`, `SimpleGraph.empiricalEdgeDensity_le_one`,
  `SimpleGraph.empiricalEdgeDensity_eq_card_div_choose`: empirical edge density of a finite simple
  graph and its $[0, 1]$ bounds.
- `Discrepancy.rademacherSign`, `Discrepancy.sum_rademacher_linear_sq`,
  `Discrepancy.sum_rademacher_linear_pow_four_le`, `Discrepancy.sum_abs_rademacher_linear_ge`:
  Rademacher sign function, exact second-moment isometry, fourth-moment Khintchine upper bound, and
  $L^1$ lower bound.
- `SimpleGraph.exists_finset_abs_orderedEdgeCount_sub_ge`,
  `SimpleGraph.exists_finset_abs_orderedEdgeCount_sub_ge_of_two_div_le`,
  `SimpleGraph.exists_finset_abs_orderedEdgeCount_sub_sq_ge`,
  `SimpleGraph.exists_finset_abs_orderedEdgeCount_sub_ge_fintype`,
  `SimpleGraph.exists_finset_abs_orderedEdgeCount_sub_sq_ge_fintype`: Erdős--Goldberg--Pach--
  Spencer / Scott--Bollobás cut discrepancy theorem on `Fin N` and arbitrary `[Fintype V]`, in both
  falling-factorial and squared-size forms.
- `SimpleGraph.cycleGraph_four_cut_discrepancy_witness`,
  `SimpleGraph.completeBipartiteGraph_two_two_cut_discrepancy_witness`,
  `SimpleGraph.exists_balanced_eight_two_div_witness`, `SimpleGraph.bot_fin4_sharpness`,
  `SimpleGraph.exists_singleEdge_cut_discrepancy_refutation`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Ordered Edge Counts and Empirical Edge Density -/

section OrderedEdgeCount

variable {V : Type*}

/-- The ordered edge count $\sum_{u \in H} \sum_{v \in H} \mathbf{1}_{u \sim_G v}$ of a simple
graph $G$ on a finite vertex subset $H : \mathrm{Finset}\, V$, equal to twice the number of
undirected edges induced by $H$. -/
def orderedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : ℝ :=
  ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (1 : ℝ) else 0

/-- Definitional formula for `SimpleGraph.orderedEdgeCount`. -/
theorem orderedEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    G.orderedEdgeCount H = ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (1 : ℝ) else 0 :=
  rfl

/-- `SimpleGraph.orderedEdgeCount` is always nonnegative. -/
theorem orderedEdgeCount_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    0 ≤ G.orderedEdgeCount H := by
  rw [orderedEdgeCount_def]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs <;> norm_num

/-- The ordered edge count on the empty vertex subset vanishes. -/
@[simp, grind =]
theorem orderedEdgeCount_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.orderedEdgeCount ∅ = 0 := by
  simp [orderedEdgeCount_def]

/-- The ordered edge count of the edgeless graph vanishes on every subset. -/
@[simp, grind =]
theorem orderedEdgeCount_bot (H : Finset V) :
    (⊥ : SimpleGraph V).orderedEdgeCount H = 0 := by
  simp [orderedEdgeCount_def]

private lemma orderedEdgeCount_nat_eq_two_mul_card_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :
    (∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then 1 else 0) =
      2 * (G.induce (H : Set V)).edgeFinset.card := by
  classical
  have hdeg := (G.induce (H : Set V)).sum_degrees_eq_twice_card_edges
  have hpt : ∀ u : (H : Set V),
      (G.induce (H : Set V)).degree u =
        ∑ v : (H : Set V), if G.Adj u.1 v.1 then 1 else 0 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hpt] at hdeg
  have hbridge :
      (∑ u : (H : Set V), ∑ v : (H : Set V), if G.Adj u.1 v.1 then 1 else 0) =
        ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then 1 else 0 := by
    have hinner : ∀ u ∈ H,
        (∑ v : (H : Set V), if G.Adj u v.1 then 1 else 0) =
          ∑ v ∈ H, if G.Adj u v then 1 else 0 := by
      intro u _
      refine Finset.sum_bij (fun (v : (H : Set V)) _ ↦ v.1) (fun v _ ↦ v.2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    refine (Finset.sum_bij (fun (u : (H : Set V)) _ ↦ u.1) (fun u _ ↦ u.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
      fun u _ ↦ hinner u.1 u.2)
  rw [← hbridge, hdeg]

/-- On any finite vertex subset $H$, `SimpleGraph.orderedEdgeCount G H` equals twice the number
of edges in the induced subgraph $G[H]$. -/
theorem orderedEdgeCount_eq_two_mul_card_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :
    G.orderedEdgeCount H = 2 * ((G.induce (H : Set V)).edgeFinset.card : ℝ) := by
  rw [orderedEdgeCount_def]
  exact_mod_cast orderedEdgeCount_nat_eq_two_mul_card_induce G H

/-- On a finite vertex type $V$, `SimpleGraph.orderedEdgeCount G Finset.univ` equals twice the
number of edges of $G$. -/
theorem orderedEdgeCount_univ_eq_two_mul_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.orderedEdgeCount Finset.univ = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  rw [orderedEdgeCount_def]
  have hdeg := G.sum_degrees_eq_twice_card_edges
  have hpt : ∀ u : V, G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  have hnat : (∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0) = 2 * G.edgeFinset.card := by
    simp_rw [← hpt]
    exact hdeg
  exact_mod_cast hnat

/-- The ordered edge count on $H$ is at most $|H|(|H| - 1)$. -/
theorem orderedEdgeCount_le_card_mul_pred (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :
    G.orderedEdgeCount H ≤ (H.card : ℝ) * ((H.card : ℝ) - 1) := by
  classical
  rw [orderedEdgeCount_eq_two_mul_card_induce]
  have hle := (G.induce (H : Set V)).card_edgeFinset_le_card_choose_two
  have hcard_eq : Fintype.card (H : Set V) = H.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard_eq] at hle
  have h2 : 2 * (H.card).choose 2 = H.card * (H.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self H.card).two_dvd
  have hle' : 2 * (G.induce (H : Set V)).edgeFinset.card ≤ H.card * (H.card - 1) := by omega
  have hreal : (2 : ℝ) * ((G.induce (H : Set V)).edgeFinset.card : ℝ) ≤
      ((H.card * (H.card - 1) : ℕ) : ℝ) := by exact_mod_cast hle'
  cases hcard : H.card with
  | zero =>
      rw [hcard] at hreal
      norm_num at hreal ⊢
      linarith
  | succ k =>
      rw [hcard] at hreal
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k + 1)] at hreal
      push_cast at hreal ⊢
      linarith

/-- Ordering-count invariance under pulling back a graph along a vertex equivalence. -/
@[simp]
theorem orderedEdgeCount_comap_symm {W : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ W) (H : Finset V) :
    (G.comap e.symm).orderedEdgeCount (H.map e.toEmbedding) = G.orderedEdgeCount H := by
  rw [orderedEdgeCount_def, orderedEdgeCount_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp

/-- The empirical edge density $p(G) = e_{\mathrm{ord}}(G, V) / (|V|(|V| - 1))$ of a finite simple
graph $G$, equal to $|E(G)| / \binom{|V|}{2}$ whenever $|V| \ge 2$ (and $0$ when $|V| \le 1$). -/
noncomputable def empiricalEdgeDensity [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℝ :=
  G.orderedEdgeCount Finset.univ / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Definitional formula for `SimpleGraph.empiricalEdgeDensity`. -/
theorem empiricalEdgeDensity_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.empiricalEdgeDensity =
      G.orderedEdgeCount Finset.univ / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
  rfl

/-- The empirical edge density of the edgeless graph is $0$. -/
@[simp, grind =]
theorem empiricalEdgeDensity_bot [Fintype V] :
    (⊥ : SimpleGraph V).empiricalEdgeDensity = 0 := by
  simp [empiricalEdgeDensity_def]

/-- `SimpleGraph.empiricalEdgeDensity` is always nonnegative. -/
theorem empiricalEdgeDensity_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.empiricalEdgeDensity := by
  rw [empiricalEdgeDensity_def]
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hlt | hge
  · have hcard0 : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
    rcases hcard0 with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hden : (0 : ℝ) < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have hV : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hge
      nlinarith
    exact div_nonneg (G.orderedEdgeCount_nonneg Finset.univ) hden.le

/-- `SimpleGraph.empiricalEdgeDensity` is at most $1$. -/
theorem empiricalEdgeDensity_le_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.empiricalEdgeDensity ≤ 1 := by
  rw [empiricalEdgeDensity_def]
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hlt | hge
  · have hcard0 : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
    rcases hcard0 with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hden : (0 : ℝ) < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have hV : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hge
      nlinarith
    have hle := G.orderedEdgeCount_le_card_mul_pred Finset.univ
    rw [Finset.card_univ] at hle
    exact (div_le_one hden).mpr hle

/-- For $|V| \ge 2$, the empirical edge density equals $|E(G)| / \binom{|V|}{2}$. -/
theorem empiricalEdgeDensity_eq_card_div_choose [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    G.empiricalEdgeDensity = (G.edgeFinset.card : ℝ) / ((Fintype.card V).choose 2 : ℝ) := by
  rw [empiricalEdgeDensity_def, orderedEdgeCount_univ_eq_two_mul_card]
  have h2 : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
  have h2r : (2 : ℝ) * ((Fintype.card V).choose 2 : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hcast : ((2 * (Fintype.card V).choose 2 : ℕ) : ℝ) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    have h1 : 1 ≤ Fintype.card V := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1] at hcast
    push_cast at hcast ⊢
    linarith
  rw [← h2r]
  have hpos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hV
  field_simp [hpos.ne']

/-- For $|V| \ge 2$, the empirical edge density of the complete graph is $1$. -/
theorem empiricalEdgeDensity_top [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).empiricalEdgeDensity = 1 := by
  rw [empiricalEdgeDensity_eq_card_div_choose _ hV,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have hpos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hV
  exact div_self hpos.ne'

/-- Empirical edge density is invariant under pulling back a graph along a vertex equivalence. -/
@[simp]
theorem empiricalEdgeDensity_comap_symm {W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W) :
    (G.comap e.symm).empiricalEdgeDensity = G.empiricalEdgeDensity := by
  rw [empiricalEdgeDensity_def, empiricalEdgeDensity_def, Fintype.card_congr e]
  have huniv : (Finset.univ : Finset V).map e.toEmbedding = Finset.univ := by
    ext w
    simp
  rw [← huniv, orderedEdgeCount_comap_symm]

end OrderedEdgeCount

end SimpleGraph

namespace Discrepancy

/-! ### 2. Rademacher Fourth-Moment Khintchine Inequality -/

section RademacherKhintchine

/-- The Rademacher sign function $\mathrm{Bool} \to \mathbb{R}$, sending `true` to $1$ and `false`
to $-1$. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional formula for `Discrepancy.rademacherSign`. -/
theorem rademacherSign_def (b : Bool) : rademacherSign b = if b then 1 else -1 := rfl

/-- Evaluation of `Discrepancy.rademacherSign` on `true`. -/
@[simp, grind =]
theorem rademacherSign_true : rademacherSign true = 1 := rfl

/-- Evaluation of `Discrepancy.rademacherSign` on `false`. -/
@[simp, grind =]
theorem rademacherSign_false : rademacherSign false = -1 := rfl

/-- Every Rademacher sign squares to $1$. -/
@[simp, grind =]
theorem rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Every Rademacher sign has absolute value $1$. -/
@[simp, grind =]
theorem abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by
  cases b <;> norm_num

/-- Summing `Discrepancy.rademacherSign` over `Bool` gives $0$. -/
theorem sum_rademacherSign_bool : ∑ b : Bool, rademacherSign b = 0 := by
  rw [Fintype.sum_bool]
  norm_num

private def boolConsEquiv (N : ℕ) : (Bool × (Fin N → Bool)) ≃ (Fin (N + 1) → Bool) where
  toFun p := Fin.cons (α := fun _ ↦ Bool) p.1 p.2
  invFun χ := (χ 0, fun j ↦ χ j.succ)
  left_inv p := by
    ext i
    · rfl
    · simp
  right_inv χ := by
    ext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl

private lemma sum_linear_rademacher_cons {N : ℕ} (a : Fin (N + 1) → ℝ) (b : Bool)
    (χ' : Fin N → Bool) :
    (∑ j : Fin (N + 1), a j * rademacherSign (Fin.cons (α := fun _ ↦ Bool) b χ' j)) =
      a 0 * rademacherSign b + ∑ j : Fin N, a j.succ * rademacherSign (χ' j) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Exact Rademacher second-moment identity for linear forms on `Fin N → Bool`:
$\sum_{\chi} (\sum_{j} a_j \sigma(\chi_j))^2 = 2^N \sum_{j} a_j^2$. -/
theorem sum_rademacher_linear_sq {N : ℕ} (a : Fin N → ℝ) :
    ∑ χ : Fin N → Bool, (∑ j : Fin N, a j * rademacherSign (χ j)) ^ 2 =
      (2 ^ N : ℝ) * ∑ j : Fin N, a j ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [← Equiv.sum_comp (boolConsEquiv N), Fintype.sum_prod_type]
      simp only [boolConsEquiv, Equiv.coe_fn_mk, sum_linear_rademacher_cons]
      have hpair : ∀ χ' : Fin N → Bool,
          (∑ b : Bool,
            (a 0 * rademacherSign b + ∑ j : Fin N, a j.succ * rademacherSign (χ' j)) ^ 2) =
          2 * (∑ j : Fin N, a j.succ * rademacherSign (χ' j)) ^ 2 + 2 * a 0 ^ 2 := by
        intro χ'
        rw [Fintype.sum_bool, rademacherSign_true, rademacherSign_false]
        ring
      rw [Finset.sum_comm]
      simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum, ih (fun j ↦ a j.succ),
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [Fin.sum_univ_succ]
      ring

/-- Rademacher fourth-moment Khintchine inequality for linear forms on `Fin N → Bool`:
$\sum_{\chi} (\sum_{j} a_j \sigma(\chi_j))^4 \le 3 \cdot 2^N (\sum_{j} a_j^2)^2$. -/
theorem sum_rademacher_linear_pow_four_le {N : ℕ} (a : Fin N → ℝ) :
    ∑ χ : Fin N → Bool, (∑ j : Fin N, a j * rademacherSign (χ j)) ^ 4 ≤
      3 * (2 ^ N : ℝ) * (∑ j : Fin N, a j ^ 2) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [← Equiv.sum_comp (boolConsEquiv N), Fintype.sum_prod_type]
      simp only [boolConsEquiv, Equiv.coe_fn_mk, sum_linear_rademacher_cons]
      have hpair : ∀ χ' : Fin N → Bool,
          (∑ b : Bool,
            (a 0 * rademacherSign b + ∑ j : Fin N, a j.succ * rademacherSign (χ' j)) ^ 4) =
          2 * (∑ j : Fin N, a j.succ * rademacherSign (χ' j)) ^ 4 +
            12 * a 0 ^ 2 * (∑ j : Fin N, a j.succ * rademacherSign (χ' j)) ^ 2 +
            2 * a 0 ^ 4 := by
        intro χ'
        rw [Fintype.sum_bool, rademacherSign_true, rademacherSign_false]
        ring
      rw [Finset.sum_comm]
      simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h4 := ih (fun j ↦ a j.succ)
      have h2 := sum_rademacher_linear_sq (fun j ↦ a j.succ)
      have hcard : ∑ _χ' : Fin N → Bool, a 0 ^ 4 = (2 ^ N : ℝ) * a 0 ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
      have hpow : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := pow_succ' 2 N
      rw [h2, hcard, Fin.sum_univ_succ, hpow]
      have ha4 : (0 : ℝ) ≤ (2 ^ N : ℝ) * a 0 ^ 4 := by positivity
      nlinarith

/-- Khintchine $L^1$--$L^2$ lower bound for Rademacher linear forms on `Fin N → Bool`:
$\frac{2^N}{\sqrt{3}} \sqrt{\sum_j a_j^2} \le \sum_\chi \lvert \sum_j a_j \sigma(\chi_j) \rvert$. -/
theorem sum_abs_rademacher_linear_ge {N : ℕ} (a : Fin N → ℝ) :
    ((2 ^ N : ℝ) / Real.sqrt 3) * Real.sqrt (∑ j : Fin N, a j ^ 2) ≤
      ∑ χ : Fin N → Bool, |∑ j : Fin N, a j * rademacherSign (χ j)| := by
  set Y : (Fin N → Bool) → ℝ := fun χ ↦ ∑ j : Fin N, a j * rademacherSign (χ j)
  set A : ℝ := ∑ j : Fin N, a j ^ 2
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set S1 : ℝ := ∑ χ : Fin N → Bool, |Y χ|
  set S2 : ℝ := ∑ χ : Fin N → Bool, Y χ ^ 2
  set S3 : ℝ := ∑ χ : Fin N → Bool, |Y χ| ^ 3
  set S4 : ℝ := ∑ χ : Fin N → Bool, Y χ ^ 4
  have hS1_nonneg : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · rw [← hA0, Real.sqrt_zero, mul_zero]
    exact hS1_nonneg
  · have hS2_eq : S2 = (2 ^ N : ℝ) * A := sum_rademacher_linear_sq a
    have hS4_le : S4 ≤ 3 * (2 ^ N : ℝ) * A ^ 2 := sum_rademacher_linear_pow_four_le a
    have hS2_pos : 0 < S2 := by rw [hS2_eq]; positivity
    have hcs1 : S2 ^ 2 ≤ S1 * S3 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
        (fun χ ↦ Real.sqrt |Y χ|) (fun χ ↦ |Y χ| * Real.sqrt |Y χ|)
      have hlhs : (∑ χ : Fin N → Bool, Real.sqrt |Y χ| * (|Y χ| * Real.sqrt |Y χ|)) = S2 :=
        Finset.sum_congr rfl fun χ _ ↦ by
          calc Real.sqrt |Y χ| * (|Y χ| * Real.sqrt |Y χ|)
              = |Y χ| * (Real.sqrt |Y χ|) ^ 2 := by ring
            _ = |Y χ| * |Y χ| := by rw [Real.sq_sqrt (abs_nonneg _)]
            _ = Y χ ^ 2 := by rw [← sq, sq_abs]
      have hf2 : (∑ χ : Fin N → Bool, (Real.sqrt |Y χ|) ^ 2) = S1 :=
        Finset.sum_congr rfl fun χ _ ↦ Real.sq_sqrt (abs_nonneg _)
      have hg2 : (∑ χ : Fin N → Bool, (|Y χ| * Real.sqrt |Y χ|) ^ 2) = S3 :=
        Finset.sum_congr rfl fun χ _ ↦ by
          calc (|Y χ| * Real.sqrt |Y χ|) ^ 2 = |Y χ| ^ 2 * (Real.sqrt |Y χ|) ^ 2 := by ring
            _ = |Y χ| ^ 2 * |Y χ| := by rw [Real.sq_sqrt (abs_nonneg _)]
            _ = |Y χ| ^ 3 := by ring
      rwa [hlhs, hf2, hg2] at h
    have hcs2 : S3 ^ 2 ≤ S2 * S4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
        (fun χ ↦ |Y χ|) (fun χ ↦ Y χ ^ 2)
      have hlhs : (∑ χ : Fin N → Bool, |Y χ| * Y χ ^ 2) = S3 :=
        Finset.sum_congr rfl fun χ _ ↦ by rw [← sq_abs (Y χ)]; ring
      have hf2 : (∑ χ : Fin N → Bool, |Y χ| ^ 2) = S2 :=
        Finset.sum_congr rfl fun χ _ ↦ sq_abs (Y χ)
      have hg2 : (∑ χ : Fin N → Bool, (Y χ ^ 2) ^ 2) = S4 :=
        Finset.sum_congr rfl fun χ _ ↦ by ring
      rwa [hlhs, hf2, hg2] at h
    have hpow4 : S2 ^ 4 ≤ S1 ^ 2 * S2 * S4 := by
      have hS1_sq_nonneg : 0 ≤ S1 ^ 2 := sq_nonneg _
      calc S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
        _ ≤ (S1 * S3) ^ 2 := by gcongr
        _ = S1 ^ 2 * S3 ^ 2 := by ring
        _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left hcs2 hS1_sq_nonneg
        _ = S1 ^ 2 * S2 * S4 := by ring
    have hpow3 : S2 ^ 3 ≤ S1 ^ 2 * S4 := by
      refine le_of_mul_le_mul_right ?_ hS2_pos
      linarith [show S2 ^ 3 * S2 = S2 ^ 4 by ring,
        show S1 ^ 2 * S4 * S2 = S1 ^ 2 * S2 * S4 by ring]
    have hS1_sq_ge : (((2 ^ N : ℝ) / Real.sqrt 3) * Real.sqrt A) ^ 2 ≤ S1 ^ 2 := by
      have hlhs_sq : (((2 ^ N : ℝ) / Real.sqrt 3) * Real.sqrt A) ^ 2 =
          ((2 ^ N : ℝ) ^ 2 * A) / 3 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hA_nonneg]
        ring
      rw [hlhs_sq, div_le_iff₀ (by norm_num)]
      have hmul : ((2 ^ N : ℝ) ^ 2 * A) * (3 * (2 ^ N : ℝ) * A ^ 2) ≤
          (S1 ^ 2 * 3) * (3 * (2 ^ N : ℝ) * A ^ 2) := by
        calc ((2 ^ N : ℝ) ^ 2 * A) * (3 * (2 ^ N : ℝ) * A ^ 2)
            = 3 * ((2 ^ N : ℝ) * A) ^ 3 := by ring
          _ = 3 * S2 ^ 3 := by rw [hS2_eq]
          _ ≤ 3 * (S1 ^ 2 * S4) := by linarith
          _ ≤ 3 * (S1 ^ 2 * (3 * (2 ^ N : ℝ) * A ^ 2)) := by gcongr
          _ = (S1 ^ 2 * 3) * (3 * (2 ^ N : ℝ) * A ^ 2) := by ring
      exact le_of_mul_le_mul_right hmul (by positivity)
    exact nonneg_le_nonneg_of_sq_le_sq hS1_nonneg (by simpa only [sq] using hS1_sq_ge)

end RademacherKhintchine

end Discrepancy

namespace SimpleGraph

/-! ### 3. Erdős--Goldberg--Pach--Spencer / Scott--Bollobás Graph Cut Discrepancy -/

section GraphCutDiscrepancy

private noncomputable def centeredAdjMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) : ℝ :=
  if i = j then 0 else (if G.Adj i j then (1 : ℝ) else 0) - G.empiricalEdgeDensity

private lemma centeredAdjMatrix_symm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) :
    centeredAdjMatrix G i j = centeredAdjMatrix G j i := by
  simp only [centeredAdjMatrix, eq_comm, G.adj_comm]

private noncomputable def cutForm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S : Finset (Fin N)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, centeredAdjMatrix G i j

private noncomputable def bilinCutForm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S T : Finset (Fin N)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, centeredAdjMatrix G i j

private noncomputable def rowSum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin N) : ℝ :=
  ∑ j : Fin N, centeredAdjMatrix G i j

private noncomputable def rowNormSq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin N) : ℝ :=
  ∑ j : Fin N, (centeredAdjMatrix G i j) ^ 2

private lemma cutForm_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S : Finset (Fin N)) :
    cutForm G S =
      G.orderedEdgeCount S - G.empiricalEdgeDensity * (S.card : ℝ) * ((S.card : ℝ) - 1) := by
  set p : ℝ := G.empiricalEdgeDensity
  have hpt : ∀ i j : Fin N,
      centeredAdjMatrix G i j =
        (if G.Adj i j then (1 : ℝ) else 0) - (if i = j then 0 else p) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [centeredAdjMatrix]
    · simp [centeredAdjMatrix, hij, p]
  have hinner : ∀ i ∈ S, (∑ j ∈ S, if i = j then (0 : ℝ) else p) = p * ((S.card : ℝ) - 1) := by
    intro i hi
    have hpt2 : ∀ j : Fin N,
        (if i = j then (0 : ℝ) else p) = p - (if i = j then p else 0) := fun j ↦ by
      split_ifs <;> ring
    simp_rw [hpt2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq, hi]
    simp only [↓reduceIte]
    ring
  rw [cutForm]
  simp_rw [hpt, Finset.sum_sub_distrib]
  rw [← orderedEdgeCount_def, Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma cutForm_univ {N : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    cutForm G Finset.univ = 0 := by
  rw [cutForm_eq, Finset.card_univ, Fintype.card_fin, empiricalEdgeDensity_def, Fintype.card_fin]
  have hden : ((N : ℝ) * ((N : ℝ) - 1)) ≠ 0 := by
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  rw [mul_assoc, div_mul_cancel₀ _ hden, sub_self]

private lemma sum_rowSum {N : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∑ i : Fin N, rowSum G i = 0 := by
  simpa only [rowSum, cutForm] using cutForm_univ hN G

private lemma centeredAdjMatrix_sq_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) :
    (centeredAdjMatrix G i j) ^ 2 =
      (1 - 2 * G.empiricalEdgeDensity) * centeredAdjMatrix G i j +
        if i = j then 0 else G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) := by
  by_cases hij : i = j
  · simp [centeredAdjMatrix, hij]
  · by_cases hadj : G.Adj i j <;> simp only [centeredAdjMatrix, hij, ↓reduceIte, hadj] <;> ring

private lemma rowNormSq_sub_eq {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (i : Fin N) :
    rowNormSq G i -
        ((N : ℝ) - 1) * G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) =
      (1 - 2 * G.empiricalEdgeDensity) * rowSum G i := by
  have hpt : ∀ j : Fin N,
      (if i = j then (0 : ℝ) else G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) =
        G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) -
          if i = j then G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) else 0 :=
    fun j ↦ by split_ifs <;> ring
  have hrow : rowNormSq G i =
      (1 - 2 * G.empiricalEdgeDensity) * rowSum G i +
        ((N : ℝ) - 1) * G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) := by
    rw [rowNormSq, rowSum]
    simp_rw [centeredAdjMatrix_sq_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  linarith

private lemma sum_rowNormSq_eq {N : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    ∑ i : Fin N, rowNormSq G i =
      (N : ℝ) * ((N : ℝ) - 1) * G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) := by
  have hpt : ∀ i : Fin N,
      rowNormSq G i =
        (1 - 2 * G.empiricalEdgeDensity) * rowSum G i +
          ((N : ℝ) - 1) * G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) := fun i ↦ by
    linarith [rowNormSq_sub_eq G i]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rowSum hN G, mul_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma two_mul_sum_pos_eq_sum_abs {N : ℕ} (f : Fin N → ℝ)
    (hf : ∑ i : Fin N, f i = 0) :
    2 * ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < f i), f i = ∑ i : Fin N, |f i| := by
  rw [Finset.sum_filter]
  have hpt : ∀ i : Fin N, (if 0 < f i then 2 * f i else 0) - f i = |f i| := fun i ↦ by
    split_ifs with hi
    · rw [abs_of_pos hi]; ring
    · rw [abs_of_nonpos (not_lt.mp hi)]; ring
  calc 2 * ∑ i : Fin N, (if 0 < f i then f i else 0)
      = (∑ i : Fin N, if 0 < f i then 2 * f i else 0) - ∑ i : Fin N, f i := by
          rw [Finset.mul_sum, hf, sub_zero]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ i : Fin N, ((if 0 < f i then 2 * f i else 0) - f i) :=
          (Finset.sum_sub_distrib _ _).symm
    _ = ∑ i : Fin N, |f i| := Finset.sum_congr rfl fun i _ ↦ hpt i

private lemma sum_filter_pos_eq_half_sum_abs_add_sum {N : ℕ} (y : Fin N → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < y i), y i =
      (1 / 2 : ℝ) * (∑ i : Fin N, |y i|) + (1 / 2 : ℝ) * (∑ i : Fin N, y i) := by
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [abs_of_pos hi]; ring
  · rw [abs_of_nonpos (not_lt.mp hi)]; ring

private lemma cutForm_sub_compl {N : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (S : Finset (Fin N)) :
    cutForm G S - cutForm G Sᶜ = 2 * bilinCutForm G S Finset.univ := by
  have huniv : cutForm G Finset.univ =
      cutForm G S + bilinCutForm G S Sᶜ + bilinCutForm G Sᶜ S + cutForm G Sᶜ := by
    have hsplit : ∀ A : Finset (Fin N), ∀ f : Fin N → ℝ,
        ∑ i : Fin N, f i = (∑ i ∈ A, f i) + ∑ i ∈ Aᶜ, f i :=
      fun A f ↦ (Finset.sum_add_sum_compl A f).symm
    rw [cutForm, hsplit S]
    have h1 : ∀ i ∈ S, (∑ j : Fin N, centeredAdjMatrix G i j) =
        (∑ j ∈ S, centeredAdjMatrix G i j) + ∑ j ∈ Sᶜ, centeredAdjMatrix G i j :=
      fun i _ ↦ hsplit S _
    have h2 : ∀ i ∈ Sᶜ, (∑ j : Fin N, centeredAdjMatrix G i j) =
        (∑ j ∈ S, centeredAdjMatrix G i j) + ∑ j ∈ Sᶜ, centeredAdjMatrix G i j :=
      fun i _ ↦ hsplit S _
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [cutForm, bilinCutForm]
    ring
  have hsymm : bilinCutForm G Sᶜ S = bilinCutForm G S Sᶜ := by
    rw [bilinCutForm, bilinCutForm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ centeredAdjMatrix_symm G _ _
  have hbil : bilinCutForm G S Finset.univ = cutForm G S + bilinCutForm G S Sᶜ := by
    rw [bilinCutForm, cutForm, bilinCutForm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_sum_compl S (centeredAdjMatrix G i)).symm
  have h0 := cutForm_univ hN G
  linarith

private lemma cutForm_polarization {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S T : Finset (Fin N)) :
    cutForm G (S ∪ T) + cutForm G (S ∩ T) - cutForm G (S \ T) - cutForm G (T \ S) =
      2 * bilinCutForm G S T := by
  let χ : Finset (Fin N) → Fin N → ℝ := fun A i ↦ if i ∈ A then 1 else 0
  have hsum_ind : ∀ A B : Finset (Fin N),
      (∑ i ∈ A, ∑ j ∈ B, centeredAdjMatrix G i j) =
        ∑ i : Fin N, ∑ j : Fin N, χ A i * χ B j * centeredAdjMatrix G i j := by
    intro A B
    have hinner : ∀ i : Fin N,
        (∑ j ∈ B, centeredAdjMatrix G i j) = ∑ j : Fin N, χ B j * centeredAdjMatrix G i j := by
      intro i
      simp_rw [χ, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    calc ∑ i ∈ A, ∑ j ∈ B, centeredAdjMatrix G i j
        = ∑ i : Fin N, if i ∈ A then ∑ j ∈ B, centeredAdjMatrix G i j else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : Fin N, χ A i * ∑ j ∈ B, centeredAdjMatrix G i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [χ]; split_ifs <;> simp
      _ = ∑ i : Fin N, ∑ j : Fin N, χ A i * χ B j * centeredAdjMatrix G i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hinner i, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcup : ∀ x : Fin N, χ (S ∪ T) x = χ S x + χ T x - χ (S ∩ T) x := fun x ↦ by
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [χ, hxS, hxT]
  have hsdiffST : ∀ x : Fin N, χ (S \ T) x = χ S x - χ (S ∩ T) x := fun x ↦ by
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [χ, hxS, hxT]
  have hsdiffTS : ∀ x : Fin N, χ (T \ S) x = χ T x - χ (S ∩ T) x := fun x ↦ by
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [χ, hxS, hxT]
  have hcap : ∀ x : Fin N, χ (S ∩ T) x = χ S x * χ T x := fun x ↦ by
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [χ, hxS, hxT]
  change (∑ i ∈ S ∪ T, ∑ j ∈ S ∪ T, centeredAdjMatrix G i j) +
      (∑ i ∈ S ∩ T, ∑ j ∈ S ∩ T, centeredAdjMatrix G i j) -
      (∑ i ∈ S \ T, ∑ j ∈ S \ T, centeredAdjMatrix G i j) -
      (∑ i ∈ T \ S, ∑ j ∈ T \ S, centeredAdjMatrix G i j) =
      2 * ∑ i ∈ S, ∑ j ∈ T, centeredAdjMatrix G i j
  rw [hsum_ind, hsum_ind, hsum_ind, hsum_ind, hsum_ind]
  have hcoeff : ∀ i j : Fin N,
      χ (S ∪ T) i * χ (S ∪ T) j + χ (S ∩ T) i * χ (S ∩ T) j -
        χ (S \ T) i * χ (S \ T) j - χ (T \ S) i * χ (T \ S) j =
      χ S i * χ T j + χ T i * χ S j := fun i j ↦ by
    rw [hcup i, hcup j, hsdiffST i, hsdiffST j, hsdiffTS i, hsdiffTS j, hcap i, hcap j]
    ring
  have hcombine :
      (∑ i : Fin N, ∑ j : Fin N, χ (S ∪ T) i * χ (S ∪ T) j * centeredAdjMatrix G i j) +
        (∑ i : Fin N, ∑ j : Fin N, χ (S ∩ T) i * χ (S ∩ T) j * centeredAdjMatrix G i j) -
        (∑ i : Fin N, ∑ j : Fin N, χ (S \ T) i * χ (S \ T) j * centeredAdjMatrix G i j) -
        (∑ i : Fin N, ∑ j : Fin N, χ (T \ S) i * χ (T \ S) j * centeredAdjMatrix G i j) =
      ∑ i : Fin N, ∑ j : Fin N, (χ S i * χ T j + χ T i * χ S j) * centeredAdjMatrix G i j := by
    simp_rw [← hcoeff, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcombine]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin N, ∑ j : Fin N, χ T i * χ S j * centeredAdjMatrix G i j) =
        ∑ i : Fin N, ∑ j : Fin N, χ S i * χ T j * centeredAdjMatrix G i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [centeredAdjMatrix_symm G j i]
    ring
  rw [hswap]
  ring

private lemma rpow_three_halves_eq_mul_sqrt {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
  have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private lemma case_one_cut {N : ℕ} (hN2 : 2 ≤ N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {σ : ℝ} (hσ_nn : 0 ≤ σ)
    (hcase1 : (1 / 16 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤ ∑ i : Fin N, |rowSum G i|) :
    ∃ H : Finset (Fin N),
      (1 / (32 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤ |cutForm G H| := by
  set S : Finset (Fin N) := Finset.univ.filter (fun i ↦ 0 < rowSum G i)
  have hdiff : cutForm G S - cutForm G Sᶜ = ∑ i : Fin N, |rowSum G i| := by
    rw [cutForm_sub_compl hN2 G S]
    have hbil : bilinCutForm G S Finset.univ = ∑ i ∈ S, rowSum G i := rfl
    rw [hbil, two_mul_sum_pos_eq_sum_abs (rowSum G) (sum_rowSum hN2 G)]
  have hbound : (1 / 16 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
      |cutForm G S| + |cutForm G Sᶜ| := by
    have htri : |cutForm G S - cutForm G Sᶜ| ≤ |cutForm G S| + |cutForm G Sᶜ| := abs_sub _ _
    rw [hdiff] at htri
    linarith [le_abs_self (∑ i : Fin N, |rowSum G i|)]
  have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hconst : (1 / (32 * Real.sqrt 3)) ≤ (1 / 32 : ℝ) := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  have htarget : (1 / (32 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
      (1 / 32 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) := by
    have hmul_nonneg : 0 ≤ σ * ((N : ℝ) * Real.sqrt (N : ℝ)) := by positivity
    calc (1 / (32 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ))
        = (1 / (32 * Real.sqrt 3)) * (σ * ((N : ℝ) * Real.sqrt (N : ℝ))) := by ring
      _ ≤ (1 / 32 : ℝ) * (σ * ((N : ℝ) * Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hconst hmul_nonneg
      _ = (1 / 32 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) := by ring
  by_cases hS : (1 / 32 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤ |cutForm G S|
  · exact ⟨S, htarget.trans hS⟩
  · exact ⟨Sᶜ, htarget.trans (by linarith)⟩

private lemma case_two_row_norm_sum {N : ℕ} (hN : 4 ≤ N) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj]
    (hp : 1 / (2 * (N : ℝ)) ≤ G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity))
    (hcase2 : ∑ i : Fin N, |rowSum G i| <
      (1 / 16 : ℝ) * Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
        ((N : ℝ) * Real.sqrt (N : ℝ))) :
    (1 / 4 : ℝ) * Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
        ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
      ∑ i : Fin N, Real.sqrt (rowNormSq G i) := by
  have hN2 : 2 ≤ N := by omega
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set p : ℝ := G.empiricalEdgeDensity
  have hp0 : 0 ≤ p := G.empiricalEdgeDensity_nonneg
  have hp1 : p ≤ 1 := G.empiricalEdgeDensity_le_one
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_sq : σ ^ 2 = p * (1 - p) := Real.sq_sqrt (by nlinarith)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hp)
  set G1 : Finset (Fin N) :=
    Finset.univ.filter (fun i ↦ rowNormSq G i ≤ 2 * ((N : ℝ) - 1) * p * (1 - p))
  set G2 : Finset (Fin N) :=
    Finset.univ.filter (fun i ↦ ¬(rowNormSq G i ≤ 2 * ((N : ℝ) - 1) * p * (1 - p)))
  have hG2_pt : ∀ i ∈ G2, rowNormSq G i ≤ 2 * |rowSum G i| := by
    intro i hi
    have hgt : 2 * ((N : ℝ) - 1) * p * (1 - p) < rowNormSq G i := by
      simpa [G2] using (Finset.mem_filter.mp hi).2
    have hdiff := rowNormSq_sub_eq G i
    have habs : |(1 - 2 * p) * rowSum G i| ≤ |rowSum G i| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hle : rowNormSq G i - ((N : ℝ) - 1) * p * (1 - p) ≤ |rowSum G i| := by
      rw [hdiff]; exact (le_abs_self _).trans habs
    linarith
  have hG2_sum : ∑ i ∈ G2, rowNormSq G i ≤ 2 * ∑ i : Fin N, |rowSum G i| := by
    calc ∑ i ∈ G2, rowNormSq G i ≤ ∑ i ∈ G2, 2 * |rowSum G i| :=
          Finset.sum_le_sum fun i hi ↦ hG2_pt i hi
      _ = 2 * ∑ i ∈ G2, |rowSum G i| := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ i : Fin N, |rowSum G i| :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (rowSum G i)) (by norm_num)
  have hsqrtN_le : Real.sqrt (N : ℝ) ≤ Real.sqrt 2 * (N : ℝ) * σ := by
    have hsq_le : (N : ℝ) ≤ (Real.sqrt 2 * (N : ℝ) * σ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hσ_sq]
      have hmul : 1 ≤ 2 * (N : ℝ) * (p * (1 - p)) :=
        (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mp hp
      calc (N : ℝ) = (N : ℝ) * 1 := by ring
        _ ≤ (N : ℝ) * (2 * (N : ℝ) * (p * (1 - p))) := by gcongr
        _ = 2 * (N : ℝ) ^ 2 * (p * (1 - p)) := by ring
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((Real.sqrt 2 * (N : ℝ) * σ) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt 2 * (N : ℝ) * σ := Real.sqrt_sq (by positivity)
  have hG2_upper : ∑ i ∈ G2, rowNormSq G i ≤ (Real.sqrt 2 / 8) * (N : ℝ) ^ 2 * σ ^ 2 := by
    have h1 : ∑ i ∈ G2, rowNormSq G i ≤ (1 / 8 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) := by
      linarith
    calc ∑ i ∈ G2, rowNormSq G i ≤ (1 / 8 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) := h1
      _ ≤ (1 / 8 : ℝ) * σ * ((N : ℝ) * (Real.sqrt 2 * (N : ℝ) * σ)) := by gcongr
      _ = (Real.sqrt 2 / 8) * (N : ℝ) ^ 2 * σ ^ 2 := by ring
  have htotal : (3 / 4 : ℝ) * (N : ℝ) ^ 2 * σ ^ 2 ≤ ∑ i : Fin N, rowNormSq G i := by
    rw [sum_rowNormSq_eq hN2 G]
    have hNm1 : (3 / 4 : ℝ) * (N : ℝ) ≤ (N : ℝ) - 1 := by linarith
    have hsig : G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) = σ ^ 2 := hσ_sq.symm
    calc (3 / 4 : ℝ) * (N : ℝ) ^ 2 * σ ^ 2
        = (N : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) * σ ^ 2 := by ring
      _ ≤ (N : ℝ) * ((N : ℝ) - 1) * σ ^ 2 := by gcongr
      _ = (N : ℝ) * ((N : ℝ) - 1) * G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) := by
          rw [← hsig]; ring
  have hG1_G2 : ∑ i ∈ G1, rowNormSq G i + ∑ i ∈ G2, rowNormSq G i = ∑ i : Fin N, rowNormSq G i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hG1_sq : (3 / 4 - Real.sqrt 2 / 8) * (N : ℝ) ^ 2 * σ ^ 2 ≤ ∑ i ∈ G1, rowNormSq G i := by
    linarith
  have hG1_pt : ∀ i ∈ G1,
      rowNormSq G i ≤ Real.sqrt (2 * (N : ℝ)) * σ * Real.sqrt (rowNormSq G i) := by
    intro i hi
    have hle : rowNormSq G i ≤ 2 * ((N : ℝ) - 1) * p * (1 - p) := (Finset.mem_filter.mp hi).2
    have hnn : 0 ≤ rowNormSq G i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle2 : rowNormSq G i ≤ 2 * (N : ℝ) * σ ^ 2 := by
      rw [hσ_sq]
      have hNp : (N : ℝ) - 1 ≤ (N : ℝ) := by linarith
      have hpp : 0 ≤ p * (1 - p) := by nlinarith
      calc rowNormSq G i ≤ 2 * ((N : ℝ) - 1) * (p * (1 - p)) := by linarith
        _ ≤ 2 * (N : ℝ) * (p * (1 - p)) := by gcongr
    have hsqrt_le : Real.sqrt (rowNormSq G i) ≤ Real.sqrt (2 * (N : ℝ)) * σ := by
      calc Real.sqrt (rowNormSq G i) ≤ Real.sqrt (2 * (N : ℝ) * σ ^ 2) := Real.sqrt_le_sqrt hle2
        _ = Real.sqrt (2 * (N : ℝ)) * Real.sqrt (σ ^ 2) := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * (N : ℝ)) * σ := by rw [Real.sqrt_sq hσ_nn]
    calc rowNormSq G i = Real.sqrt (rowNormSq G i) * Real.sqrt (rowNormSq G i) :=
          (Real.mul_self_sqrt hnn).symm
      _ ≤ (Real.sqrt (2 * (N : ℝ)) * σ) * Real.sqrt (rowNormSq G i) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
  have hG1_sum_sq_le :
      ∑ i ∈ G1, rowNormSq G i ≤
        Real.sqrt (2 * (N : ℝ)) * σ * ∑ i ∈ G1, Real.sqrt (rowNormSq G i) := by
    calc ∑ i ∈ G1, rowNormSq G i
        ≤ ∑ i ∈ G1, Real.sqrt (2 * (N : ℝ)) * σ * Real.sqrt (rowNormSq G i) :=
          Finset.sum_le_sum fun i hi ↦ hG1_pt i hi
      _ = Real.sqrt (2 * (N : ℝ)) * σ * ∑ i ∈ G1, Real.sqrt (rowNormSq G i) :=
          (Finset.mul_sum _ _ _).symm
  have hpos_fac : 0 < Real.sqrt (2 * (N : ℝ)) * σ := by positivity
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmul_lhs :
      (Real.sqrt (2 * (N : ℝ)) * σ) * ((1 / 4 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ))) =
        (Real.sqrt 2 / 4) * (N : ℝ) ^ 2 * σ ^ 2 := by
    rw [Real.sqrt_mul (by norm_num)]
    calc (Real.sqrt 2 * Real.sqrt (N : ℝ) * σ) * ((1 / 4 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)))
        = (Real.sqrt 2 / 4) * (N : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * σ ^ 2 := by ring
      _ = (Real.sqrt 2 / 4) * (N : ℝ) ^ 2 * σ ^ 2 := by
          rw [Real.mul_self_sqrt (by positivity)]; ring
  have hcoeff_cmp : (Real.sqrt 2 / 4) * (N : ℝ) ^ 2 * σ ^ 2 ≤
      (3 / 4 - Real.sqrt 2 / 8) * (N : ℝ) ^ 2 * σ ^ 2 := by
    have h1 : Real.sqrt 2 / 4 ≤ 3 / 4 - Real.sqrt 2 / 8 := by linarith
    have hN2_nn : 0 ≤ (N : ℝ) ^ 2 * σ ^ 2 := by positivity
    nlinarith
  have hG1_ge : (1 / 4 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
      ∑ i ∈ G1, Real.sqrt (rowNormSq G i) := by
    refine le_of_mul_le_mul_left ?_ hpos_fac
    linarith
  exact hG1_ge.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.sqrt_nonneg _)

private lemma case_two_rademacher_cut {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {σ : ℝ}
    (hsum_si : (1 / 4 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
      ∑ i : Fin N, Real.sqrt (rowNormSq G i)) :
    ∃ H : Finset (Fin N),
      (1 / (32 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤ |cutForm G H| := by
  let y : (Fin N → Bool) → Fin N → ℝ :=
    fun χ i ↦ ∑ j : Fin N, centeredAdjMatrix G i j * Discrepancy.rademacherSign (χ j)
  let Sχ : (Fin N → Bool) → Finset (Fin N) := fun χ ↦ Finset.univ.filter (fun i ↦ 0 < y χ i)
  have havg_sum :
      (2 ^ N : ℝ) * ((1 / (8 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ))) ≤
        ∑ χ : Fin N → Bool, ∑ i ∈ Sχ χ, y χ i := by
    have hSχ_eq : ∀ χ : Fin N → Bool,
        ∑ i ∈ Sχ χ, y χ i =
          (1 / 2 : ℝ) * (∑ i : Fin N, |y χ i|) + (1 / 2 : ℝ) * (∑ i : Fin N, y χ i) :=
      fun χ ↦ sum_filter_pos_eq_half_sum_abs_add_sum (y χ)
    simp_rw [hSχ_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero : ∑ χ : Fin N → Bool, ∑ i : Fin N, y χ i = 0 := by
      have hy_swap : (∑ χ : Fin N → Bool, ∑ i : Fin N, y χ i) =
          ∑ i : Fin N, ∑ j : Fin N, centeredAdjMatrix G i j *
            ∑ χ : Fin N → Bool, Discrepancy.rademacherSign (χ j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [y]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      have hcol_zero : ∀ j : Fin N, ∑ χ : Fin N → Bool, Discrepancy.rademacherSign (χ j) = 0 := by
        intro j
        let flip : (Fin N → Bool) ≃ (Fin N → Bool) :=
          { toFun := fun χ ↦ Function.update χ j (!(χ j))
            invFun := fun χ ↦ Function.update χ j (!(χ j))
            left_inv := fun χ ↦ by ext k; by_cases hk : k = j <;> simp [hk]
            right_inv := fun χ ↦ by ext k; by_cases hk : k = j <;> simp [hk] }
        have hneg : (∑ χ : Fin N → Bool, Discrepancy.rademacherSign (χ j)) =
            -(∑ χ : Fin N → Bool, Discrepancy.rademacherSign (χ j)) := by
          conv_lhs => rw [← Equiv.sum_comp flip]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          have hfj : flip χ j = !(χ j) := by simp [flip]
          rw [hfj]
          cases χ j <;> norm_num
        linarith
      rw [hy_swap]
      simp_rw [hcol_zero, mul_zero, Finset.sum_const_zero]
    rw [hzero, mul_zero, add_zero, Finset.sum_comm]
    have hkhin : ∀ i : Fin N,
        ((2 ^ N : ℝ) / Real.sqrt 3) * Real.sqrt (rowNormSq G i) ≤
          ∑ χ : Fin N → Bool, |y χ i| := fun i ↦
      Discrepancy.sum_abs_rademacher_linear_ge (fun j ↦ centeredAdjMatrix G i j)
    calc (2 ^ N : ℝ) * ((1 / (8 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)))
        = (1 / 2 : ℝ) * (((2 ^ N : ℝ) / Real.sqrt 3) *
            ((1 / 4 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)))) := by ring
      _ ≤ (1 / 2 : ℝ) * (((2 ^ N : ℝ) / Real.sqrt 3) *
            ∑ i : Fin N, Real.sqrt (rowNormSq G i)) := by gcongr
      _ = (1 / 2 : ℝ) * ∑ i : Fin N, ((2 ^ N : ℝ) / Real.sqrt 3) * Real.sqrt (rowNormSq G i) := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ χ : Fin N → Bool, |y χ i| := by
          gcongr with i; exact hkhin i
  obtain ⟨χ, -, hχ⟩ : ∃ χ ∈ (Finset.univ : Finset (Fin N → Bool)),
      (1 / (8 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤ ∑ i ∈ Sχ χ, y χ i := by
    by_contra! hno
    have hsum_lt : (∑ χ : Fin N → Bool, ∑ i ∈ Sχ χ, y χ i) <
        ∑ _χ : Fin N → Bool, (1 / (8 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun χ hmem ↦ hno χ hmem
    have hconst_sum :
        (∑ _χ : Fin N → Bool, (1 / (8 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ))) =
          (2 ^ N : ℝ) * ((1 / (8 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    linarith
  set S : Finset (Fin N) := Sχ χ
  set Hp : Finset (Fin N) := Finset.univ.filter (fun j ↦ χ j = true)
  set Hm : Finset (Fin N) := Finset.univ.filter (fun j ↦ χ j = false)
  have hdecomp : ∑ i ∈ S, y χ i = bilinCutForm G S Hp - bilinCutForm G S Hm := by
    have hinner : ∀ i ∈ S, y χ i =
        (∑ j ∈ Hp, centeredAdjMatrix G i j) - ∑ j ∈ Hm, centeredAdjMatrix G i j := by
      intro i _
      dsimp only [y]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
        (fun j ↦ χ j = true) (fun j ↦ centeredAdjMatrix G i j * Discrepancy.rademacherSign (χ j))
      have hHp : (∑ j ∈ Hp, centeredAdjMatrix G i j * Discrepancy.rademacherSign (χ j)) =
          ∑ j ∈ Hp, centeredAdjMatrix G i j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [(Finset.mem_filter.mp hj).2, Discrepancy.rademacherSign_true, mul_one]
      have hHm_set : Finset.univ.filter (fun j ↦ ¬(χ j = true)) = Hm := by ext j; simp [Hm]
      have hHm : (∑ j ∈ Hm, centeredAdjMatrix G i j * Discrepancy.rademacherSign (χ j)) =
          -∑ j ∈ Hm, centeredAdjMatrix G i j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [(Finset.mem_filter.mp hj).2, Discrepancy.rademacherSign_false, mul_neg_one]
      rw [← hsplit, hHp, hHm_set, hHm]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
    rfl
  have hbil_bound : (1 / (8 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
      |bilinCutForm G S Hp| + |bilinCutForm G S Hm| := by
    have htri : |bilinCutForm G S Hp - bilinCutForm G S Hm| ≤
        |bilinCutForm G S Hp| + |bilinCutForm G S Hm| := abs_sub _ _
    rw [← hdecomp] at htri
    linarith [le_abs_self (∑ i ∈ S, y χ i)]
  have h8_16 : (1 / (8 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) =
      2 * ((1 / (16 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ))) := by ring
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin N),
      (1 / (16 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤ |bilinCutForm G S T| := by
    by_cases hHp : (1 / (16 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
        |bilinCutForm G S Hp|
    · exact ⟨Hp, hHp⟩
    · exact ⟨Hm, by linarith⟩
  have hpol := cutForm_polarization G S T
  have hfour : (1 / (8 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤
      |cutForm G (S ∪ T)| + |cutForm G (S ∩ T)| + |cutForm G (S \ T)| + |cutForm G (T \ S)| := by
    have htri : |2 * bilinCutForm G S T| ≤
        |cutForm G (S ∪ T)| + |cutForm G (S ∩ T)| + |cutForm G (S \ T)| + |cutForm G (T \ S)| := by
      rw [← hpol]
      linarith [abs_sub (cutForm G (S ∪ T) + cutForm G (S ∩ T) - cutForm G (S \ T))
        (cutForm G (T \ S)),
        abs_sub (cutForm G (S ∪ T) + cutForm G (S ∩ T)) (cutForm G (S \ T)),
        abs_add_le (cutForm G (S ∪ T)) (cutForm G (S ∩ T))]
    have h2bil : |2 * bilinCutForm G S T| = 2 * |bilinCutForm G S T| := by
      rw [abs_mul, abs_of_pos (by norm_num)]
    linarith
  set target : ℝ := (1 / (32 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ))
  have h4eq : 4 * target = (1 / (8 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) := by
    dsimp [target]; ring
  by_cases h1 : target ≤ |cutForm G (S ∪ T)|
  · exact ⟨S ∪ T, h1⟩
  · by_cases h2 : target ≤ |cutForm G (S ∩ T)|
    · exact ⟨S ∩ T, h2⟩
    · by_cases h3 : target ≤ |cutForm G (S \ T)|
      · exact ⟨S \ T, h3⟩
      · exact ⟨T \ S, by linarith⟩

/-- **Erdős--Goldberg--Pach--Spencer / Scott--Bollobás Graph Cut Discrepancy Theorem**:
for every simple graph $G$ on $N \ge 4$ vertices whose empirical edge density $p$ satisfies
$1 / (2N) \le p(1 - p)$, there exists a vertex subset $H \subseteq \mathrm{Fin}\, N$ with
$$\frac{1}{32\sqrt{3}} \sqrt{p(1 - p)}\, N^{3/2} \le
  \bigl\lvert e_{\mathrm{ord}}(G, H) - p |H| (|H| - 1) \bigr\rvert.$$ -/
theorem exists_finset_abs_orderedEdgeCount_sub_ge {N : ℕ} (hN : 4 ≤ N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hp : 1 / (2 * (N : ℝ)) ≤ G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) :
    ∃ H : Finset (Fin N),
      (1 / (32 * Real.sqrt 3)) *
          Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
          (N : ℝ) ^ (3 / 2 : ℝ) ≤
        |G.orderedEdgeCount H -
          G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)| := by
  have hN2 : 2 ≤ N := by omega
  have hN0 : 0 < N := by omega
  set σ : ℝ := Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity))
  have hrpow : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) :=
    rpow_three_halves_eq_mul_sqrt hN0
  rw [hrpow]
  obtain ⟨H, hH⟩ : ∃ H : Finset (Fin N),
      (1 / (32 * Real.sqrt 3)) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤ |cutForm G H| := by
    by_cases hcase1 : (1 / 16 : ℝ) * σ * ((N : ℝ) * Real.sqrt (N : ℝ)) ≤ ∑ i : Fin N, |rowSum G i|
    · exact case_one_cut hN2 G (Real.sqrt_nonneg _) hcase1
    · exact case_two_rademacher_cut G (case_two_row_norm_sum hN G hp (lt_of_not_ge hcase1))
  exact ⟨H, by rw [← cutForm_eq]; exact hH⟩

/-- Variant of `SimpleGraph.exists_finset_abs_orderedEdgeCount_sub_ge` under the stronger
density hypothesis $2 / N \le p(1 - p)$. -/
theorem exists_finset_abs_orderedEdgeCount_sub_ge_of_two_div_le {N : ℕ} (hN : 4 ≤ N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hp : 2 / (N : ℝ) ≤ G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) :
    ∃ H : Finset (Fin N),
      (1 / (32 * Real.sqrt 3)) *
          Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
          (N : ℝ) ^ (3 / 2 : ℝ) ≤
        |G.orderedEdgeCount H -
          G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)| := by
  have h12 : 1 / (2 * (N : ℝ)) ≤ 2 / (N : ℝ) := by
    have hpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hpos]
    linarith
  exact exists_finset_abs_orderedEdgeCount_sub_ge hN G (h12.trans hp)

private lemma abs_orderedEdgeCount_sub_sq_ge_of_sub_mul_pred {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) {B : ℝ}
    (hH : B ≤ |G.orderedEdgeCount H -
      G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)|) :
    B - G.empiricalEdgeDensity * (Fintype.card V : ℝ) ≤
      |G.orderedEdgeCount H - G.empiricalEdgeDensity * (H.card : ℝ) ^ 2| := by
  have hid : G.orderedEdgeCount H - G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1) =
      (G.orderedEdgeCount H - G.empiricalEdgeDensity * (H.card : ℝ) ^ 2) +
        G.empiricalEdgeDensity * (H.card : ℝ) := by ring
  have htri : |G.orderedEdgeCount H - G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)| ≤
      |G.orderedEdgeCount H - G.empiricalEdgeDensity * (H.card : ℝ) ^ 2| +
        |G.empiricalEdgeDensity * (H.card : ℝ)| := by
    rw [hid]; exact abs_add_le _ _
  have habs_pH : |G.empiricalEdgeDensity * (H.card : ℝ)| ≤
      G.empiricalEdgeDensity * (Fintype.card V : ℝ) := by
    have hp_nn : 0 ≤ G.empiricalEdgeDensity := G.empiricalEdgeDensity_nonneg
    have hHN : (H.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ H
    rw [abs_of_nonneg (mul_nonneg hp_nn (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left hHN hp_nn
  linarith

/-- Squared-size corollary of `SimpleGraph.exists_finset_abs_orderedEdgeCount_sub_ge`:
there exists $H \subseteq \mathrm{Fin}\, N$ with
$$\frac{1}{32\sqrt{3}} \sqrt{p(1 - p)}\, N^{3/2} - p N \le
  \bigl\lvert e_{\mathrm{ord}}(G, H) - p |H|^2 \bigr\rvert.$$ -/
theorem exists_finset_abs_orderedEdgeCount_sub_sq_ge {N : ℕ} (hN : 4 ≤ N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hp : 1 / (2 * (N : ℝ)) ≤ G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) :
    ∃ H : Finset (Fin N),
      (1 / (32 * Real.sqrt 3)) *
          Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
          (N : ℝ) ^ (3 / 2 : ℝ) - G.empiricalEdgeDensity * (N : ℝ) ≤
        |G.orderedEdgeCount H - G.empiricalEdgeDensity * (H.card : ℝ) ^ 2| := by
  obtain ⟨H, hH⟩ := exists_finset_abs_orderedEdgeCount_sub_ge hN G hp
  refine ⟨H, ?_⟩
  simpa only [Fintype.card_fin] using abs_orderedEdgeCount_sub_sq_ge_of_sub_mul_pred G H hH

/-- Arbitrary finite vertex type version of
`SimpleGraph.exists_finset_abs_orderedEdgeCount_sub_ge`. -/
theorem exists_finset_abs_orderedEdgeCount_sub_ge_fintype {V : Type*} [Fintype V]
    (hV : 4 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp : 1 / (2 * (Fintype.card V : ℝ)) ≤
      G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) :
    ∃ H : Finset V,
      (1 / (32 * Real.sqrt 3)) *
          Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
          (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ≤
        |G.orderedEdgeCount H -
          G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)| := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have hdens : G'.empiricalEdgeDensity = G.empiricalEdgeDensity :=
    empiricalEdgeDensity_comap_symm G e
  have hp' : 1 / (2 * (Fintype.card V : ℝ)) ≤
      G'.empiricalEdgeDensity * (1 - G'.empiricalEdgeDensity) := by
    rw [hdens]; exact hp
  obtain ⟨H', hH'⟩ := exists_finset_abs_orderedEdgeCount_sub_ge hV G' hp'
  refine ⟨H'.map e.symm.toEmbedding, ?_⟩
  have hcount : G.orderedEdgeCount (H'.map e.symm.toEmbedding) = G'.orderedEdgeCount H' := by
    have hcomap := orderedEdgeCount_comap_symm G e (H'.map e.symm.toEmbedding)
    have hmap : (H'.map e.symm.toEmbedding).map e.toEmbedding = H' := by
      ext x; simp
    rw [hmap] at hcomap
    exact hcomap.symm
  rw [hcount, Finset.card_map, ← hdens]
  exact hH'

/-- Arbitrary finite vertex type version of
`SimpleGraph.exists_finset_abs_orderedEdgeCount_sub_sq_ge`. -/
theorem exists_finset_abs_orderedEdgeCount_sub_sq_ge_fintype {V : Type*} [Fintype V]
    (hV : 4 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp : 1 / (2 * (Fintype.card V : ℝ)) ≤
      G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) :
    ∃ H : Finset V,
      (1 / (32 * Real.sqrt 3)) *
          Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
          (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) -
        G.empiricalEdgeDensity * (Fintype.card V : ℝ) ≤
        |G.orderedEdgeCount H - G.empiricalEdgeDensity * (H.card : ℝ) ^ 2| := by
  obtain ⟨H, hH⟩ := exists_finset_abs_orderedEdgeCount_sub_ge_fintype hV G hp
  exact ⟨H, abs_orderedEdgeCount_sub_sq_ge_of_sub_mul_pred G H hH⟩

end GraphCutDiscrepancy

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 4`: the 4-cycle `SimpleGraph.cycleGraph 4` has empirical
edge density $2/3$, satisfies $1 / (2 \cdot 4) \le p(1 - p) = 2/9$, and exhibits strictly positive
cut discrepancy $4/3$ on the independent pair $\{0, 2\}$ alongside the theorem bound. -/
theorem cycleGraph_four_cut_discrepancy_witness :
    (cycleGraph 4).empiricalEdgeDensity = 2 / 3 ∧
      1 / (2 * (4 : ℝ)) ≤
        (cycleGraph 4).empiricalEdgeDensity * (1 - (cycleGraph 4).empiricalEdgeDensity) ∧
      (0 : ℝ) < |(cycleGraph 4).orderedEdgeCount {0, 2} -
        (cycleGraph 4).empiricalEdgeDensity * (({0, 2} : Finset (Fin 4)).card : ℝ) *
          ((({0, 2} : Finset (Fin 4)).card : ℝ) - 1)| ∧
      ∃ H : Finset (Fin 4),
        (1 / (32 * Real.sqrt 3)) *
            Real.sqrt ((cycleGraph 4).empiricalEdgeDensity *
              (1 - (cycleGraph 4).empiricalEdgeDensity)) *
            (4 : ℝ) ^ (3 / 2 : ℝ) ≤
          |(cycleGraph 4).orderedEdgeCount H -
            (cycleGraph 4).empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)| := by
  have huniv : (cycleGraph 4).orderedEdgeCount Finset.univ = 8 := by
    rw [orderedEdgeCount_def]
    have hnat : (∑ u : Fin 4, ∑ v : Fin 4, if (cycleGraph 4).Adj u v then 1 else 0) = 8 := by
      decide
    exact_mod_cast hnat
  have hdens : (cycleGraph 4).empiricalEdgeDensity = 2 / 3 := by
    rw [empiricalEdgeDensity_def, huniv, Fintype.card_fin]
    norm_num
  have hcond : 1 / (2 * (4 : ℝ)) ≤
      (cycleGraph 4).empiricalEdgeDensity * (1 - (cycleGraph 4).empiricalEdgeDensity) := by
    rw [hdens]; norm_num
  have h02 : (cycleGraph 4).orderedEdgeCount {0, 2} = 0 := by
    rw [orderedEdgeCount_def]
    have hnat : (∑ u ∈ ({0, 2} : Finset (Fin 4)),
        ∑ v ∈ ({0, 2} : Finset (Fin 4)), if (cycleGraph 4).Adj u v then 1 else 0) = 0 := by
      decide
    exact_mod_cast hnat
  have hcard02 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
  refine ⟨hdens, hcond, ?_,
    exists_finset_abs_orderedEdgeCount_sub_ge (by omega) (cycleGraph 4) hcond⟩
  rw [h02, hdens, hcard02]
  norm_num

private instance instDecidableK22 : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))

/-- Positive non-vacuity witness for the general `[Fintype V]` theorem on $K_{2,2}$
(`SimpleGraph.completeBipartiteGraph (Fin 2) (Fin 2)`): empirical edge density $2/3$ and strictly
positive discrepancy $4/3$ on the left part. -/
theorem completeBipartiteGraph_two_two_cut_discrepancy_witness :
    ∀ [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj],
      (completeBipartiteGraph (Fin 2) (Fin 2)).empiricalEdgeDensity = 2 / 3 ∧
        1 / (2 * (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ)) ≤
          (completeBipartiteGraph (Fin 2) (Fin 2)).empiricalEdgeDensity *
            (1 - (completeBipartiteGraph (Fin 2) (Fin 2)).empiricalEdgeDensity) ∧
        (0 : ℝ) < |(completeBipartiteGraph (Fin 2) (Fin 2)).orderedEdgeCount
          {Sum.inl 0, Sum.inl 1} -
          (completeBipartiteGraph (Fin 2) (Fin 2)).empiricalEdgeDensity *
            (({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 2)).card : ℝ) *
            ((({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 2)).card : ℝ) - 1)| := by
  intro dec
  have hdec : dec = instDecidableK22 := Subsingleton.elim _ _
  subst hdec
  let K := completeBipartiteGraph (Fin 2) (Fin 2)
  have huniv : K.orderedEdgeCount Finset.univ = 8 := by
    rw [orderedEdgeCount_def]
    have hnat : (∑ u : Fin 2 ⊕ Fin 2, ∑ v : Fin 2 ⊕ Fin 2, if K.Adj u v then 1 else 0) = 8 := by
      decide
    exact_mod_cast hnat
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  have hdens : K.empiricalEdgeDensity = 2 / 3 := by
    rw [empiricalEdgeDensity_def, huniv, hcard]
    norm_num
  have hcond : 1 / (2 * (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ)) ≤
      K.empiricalEdgeDensity * (1 - K.empiricalEdgeDensity) := by
    rw [hdens, hcard]; norm_num
  have hleft : K.orderedEdgeCount {Sum.inl 0, Sum.inl 1} = 0 := by
    rw [orderedEdgeCount_def]
    have hnat : (∑ u ∈ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 2)),
        ∑ v ∈ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 2)),
          if K.Adj u v then 1 else 0) = 0 := by decide
    exact_mod_cast hnat
  have hcardL : ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 2)).card = 2 := by decide
  refine ⟨hdens, hcond, ?_⟩
  rw [hleft, hdens, hcardL]
  norm_num

private def balancedEightGraph : SimpleGraph (Fin 8) where
  Adj i j :=
    (i.val < 4 ∧ j.val < 4 ∧ i ≠ j) ∨
    (4 ≤ i.val ∧ 4 ≤ j.val ∧ i ≠ j) ∨
    (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
    (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl ⟨h1.2.1, h1.1, h1.2.2.symm⟩
    · exact Or.inr (Or.inl ⟨h2.2.1, h2.1, h2.2.2.symm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.2, h3.1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5.2, h5.1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6.2, h6.1⟩))))⟩
  loopless := ⟨fun i h ↦ by
    rcases h with h1 | h2 | h3 | h4 | h5 | h6
    · exact h1.2.2 rfl
    · exact h2.2.2 rfl
    · exact absurd (h3.1.symm.trans h3.2) (by decide)
    · exact absurd (h4.1.symm.trans h4.2) (by decide)
    · exact absurd (h5.1.symm.trans h5.2) (by decide)
    · exact absurd (h6.1.symm.trans h6.2) (by decide)⟩

private instance instDecidableBalancedEight : DecidableRel balancedEightGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (
    (i.val < 4 ∧ j.val < 4 ∧ i ≠ j) ∨
    (4 ≤ i.val ∧ 4 ≤ j.val ∧ i ≠ j) ∨
    (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
    (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1)))

/-- Positive witness for the $2/N$ regime on `Fin 8`: there exists a $14$-edge graph on $8$
vertices with empirical edge density $1/2$, satisfying $2 / 8 \le p(1 - p) = 1/4$, and achieving
strictly positive cut discrepancy $6$ on a $4$-vertex subset alongside the theorem bound. -/
theorem exists_balanced_eight_two_div_witness :
    ∃ G : SimpleGraph (Fin 8), ∀ [DecidableRel G.Adj],
      G.empiricalEdgeDensity = 1 / 2 ∧
        2 / (8 : ℝ) ≤ G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) ∧
        ∃ H : Finset (Fin 8),
          0 < |G.orderedEdgeCount H -
            G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)| ∧
          (1 / (32 * Real.sqrt 3)) *
              Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
              (8 : ℝ) ^ (3 / 2 : ℝ) ≤
            |G.orderedEdgeCount H -
              G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)| := by
  refine ⟨balancedEightGraph, ?_⟩
  intro dec
  have hdec : dec = instDecidableBalancedEight := Subsingleton.elim _ _
  subst hdec
  have huniv : balancedEightGraph.orderedEdgeCount Finset.univ = 28 := by
    rw [orderedEdgeCount_def]
    have hnat : (∑ u : Fin 8, ∑ v : Fin 8, if balancedEightGraph.Adj u v then 1 else 0) = 28 := by
      decide
    exact_mod_cast hnat
  have hdens : balancedEightGraph.empiricalEdgeDensity = 1 / 2 := by
    rw [empiricalEdgeDensity_def, huniv, Fintype.card_fin]; norm_num
  have hcond : 2 / (8 : ℝ) ≤
      balancedEightGraph.empiricalEdgeDensity * (1 - balancedEightGraph.empiricalEdgeDensity) := by
    rw [hdens]; norm_num
  let H0 : Finset (Fin 8) := {0, 1, 2, 3}
  have hcount : balancedEightGraph.orderedEdgeCount H0 = 12 := by
    rw [orderedEdgeCount_def]
    have hnat : (∑ u ∈ H0, ∑ v ∈ H0, if balancedEightGraph.Adj u v then 1 else 0) = 12 := by
      decide
    exact_mod_cast hnat
  have hcard : H0.card = 4 := by decide
  have hdisc : |balancedEightGraph.orderedEdgeCount H0 -
      balancedEightGraph.empiricalEdgeDensity * (H0.card : ℝ) * ((H0.card : ℝ) - 1)| = 6 := by
    rw [hcount, hdens, hcard]; norm_num
  refine ⟨hdens, hcond, H0, by rw [hdisc]; norm_num, ?_⟩
  have h8 : (8 : ℝ) ^ (3 / 2 : ℝ) = 8 * Real.sqrt 8 := by
    simpa using rpow_three_halves_eq_mul_sqrt (N := 8) (by norm_num)
  rw [hdisc, hdens, h8]
  have hsqrt8 : Real.sqrt 8 ≤ 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_prod : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hsqrt_prod]
  have hdiv : (1 : ℝ) / (32 * Real.sqrt 3) ≤ 1 / 32 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  calc (1 / (32 * Real.sqrt 3)) * (1 / 2) * (8 * Real.sqrt 8)
      ≤ (1 / 32 : ℝ) * (1 / 2) * (8 * 3) := by gcongr
    _ ≤ 6 := by norm_num

/-- Degenerate boundary witness on `Fin 4`: the edgeless graph `⊥` has empirical edge density $0$
and identically zero cut discrepancy across all vertex subsets $H$. -/
theorem bot_fin4_sharpness :
    (⊥ : SimpleGraph (Fin 4)).empiricalEdgeDensity = 0 ∧
      ∀ H : Finset (Fin 4),
        |(⊥ : SimpleGraph (Fin 4)).orderedEdgeCount H -
          (⊥ : SimpleGraph (Fin 4)).empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)| =
          0 := by
  refine ⟨empiricalEdgeDensity_bot, fun H ↦ ?_⟩
  simp

private def singleEdgeGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj i j := (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)
  symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega⟩

private instance instDecidableSingleEdge (N : ℕ) : DecidableRel (singleEdgeGraph N).Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)))

/-- Density-threshold sharpness witness: for the single-edge graph on $N = 16384$ vertices
(where $p(1 - p) < 1/(2N)$), every subset $H$ has cut discrepancy at most $2$, whereas the
$\frac{1}{32\sqrt{3}}\sqrt{p(1-p)}\, N^{3/2}$ lower bound exceeds $2$. Thus a density lower bound of
order $1/N$ cannot be omitted. -/
theorem exists_singleEdge_cut_discrepancy_refutation :
    ∃ G : SimpleGraph (Fin 16384), ∀ [DecidableRel G.Adj],
      ¬ ∃ H : Finset (Fin 16384),
        (1 / (32 * Real.sqrt 3)) *
            Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
            (16384 : ℝ) ^ (3 / 2 : ℝ) ≤
          |G.orderedEdgeCount H -
            G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)| := by
  refine ⟨singleEdgeGraph 16384, ?_⟩
  intro dec
  have hdec : dec = instDecidableSingleEdge 16384 := Subsingleton.elim _ _
  subst hdec
  let G := singleEdgeGraph 16384
  have hadj_iff : ∀ u v : Fin 16384, G.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    intro u v
    simp only [G, singleEdgeGraph, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  have huniv_nat : (∑ u : Fin 16384, ∑ v : Fin 16384, if G.Adj u v then 1 else 0) = 2 := by
    have h0 : (∑ v : Fin 16384, if G.Adj 0 v then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (1 : Fin 16384)]
      · simp [hadj_iff]
      · intro v _ hv
        simp [hadj_iff, hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : (∑ v : Fin 16384, if G.Adj 1 v then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin 16384)]
      · simp [hadj_iff]
      · intro v _ hv
        simp [hadj_iff, hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hother : ∀ u : Fin 16384, u ≠ 0 → u ≠ 1 →
        (∑ v : Fin 16384, if G.Adj u v then 1 else 0) = 0 := by
      intro u hu0 hu1
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      simp [hadj_iff, hu0, hu1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 16384)), h0]
    have h1mem : (1 : Fin 16384) ∈ Finset.univ.erase (0 : Fin 16384) :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase 0) _ h1mem, h1]
    have hrest : ∑ u ∈ (Finset.univ.erase 0).erase (1 : Fin 16384),
        (∑ v : Fin 16384, if G.Adj u v then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      exact hother u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        (Finset.mem_erase.mp hu).1
    rw [hrest]
    norm_num
  have huniv : G.orderedEdgeCount Finset.univ = 2 := by
    rw [orderedEdgeCount_def]; exact_mod_cast huniv_nat
  have hp_eq : G.empiricalEdgeDensity = 2 / (16384 * 16383) := by
    rw [empiricalEdgeDensity_def, huniv, Fintype.card_fin]; norm_num
  have hdisc_le : ∀ H : Finset (Fin 16384),
      |G.orderedEdgeCount H - G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)| ≤ 2 := by
    intro H
    have hcount_nn : 0 ≤ G.orderedEdgeCount H := G.orderedEdgeCount_nonneg H
    have hcount_le : G.orderedEdgeCount H ≤ 2 := by
      rw [orderedEdgeCount_def, ← huniv, orderedEdgeCount_def]
      refine (Finset.sum_le_univ_sum_of_nonneg (f := fun u ↦
          ∑ v ∈ H, if G.Adj u v then (1 : ℝ) else 0)
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)).trans ?_
      refine Finset.sum_le_sum fun _ _ ↦ ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> norm_num
    have hterm_nn : 0 ≤ G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1) := by
      have hp_nn : 0 ≤ G.empiricalEdgeDensity := G.empiricalEdgeDensity_nonneg
      cases hcard : H.card with
      | zero => simp
      | succ k =>
          push_cast
          have hk0 : (0 : ℝ) ≤ k := by positivity
          exact mul_nonneg (mul_nonneg hp_nn (by positivity)) (by linarith)
    have hterm_le : G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1) ≤ 2 := by
      have hcard_le : H.card ≤ 16384 := (Finset.card_le_univ H).trans_eq (Fintype.card_fin 16384)
      have hp_nn : 0 ≤ G.empiricalEdgeDensity := G.empiricalEdgeDensity_nonneg
      calc G.empiricalEdgeDensity * (H.card : ℝ) * ((H.card : ℝ) - 1)
          ≤ G.empiricalEdgeDensity * 16384 * (16384 - 1) := by
            cases hcard : H.card with
            | zero => rw [hp_eq]; norm_num
            | succ k =>
                have hcr : ((k + 1 : ℕ) : ℝ) ≤ 16384 := by exact_mod_cast hcard ▸ hcard_le
                push_cast at hcr ⊢
                exact mul_le_mul (mul_le_mul_of_nonneg_left hcr hp_nn) (by linarith)
                  (by linarith [show (0 : ℝ) ≤ k by positivity]) (by positivity)
        _ = 2 := by rw [hp_eq]; norm_num
    rw [abs_le]
    constructor <;> linarith
  have hlb_gt : 2 < (1 / (32 * Real.sqrt 3)) *
      Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
      (16384 : ℝ) ^ (3 / 2 : ℝ) := by
    have hp_lb : (1 / (16384 : ℝ) ^ 2) ≤ G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity) := by
      rw [hp_eq]; norm_num
    have hsqrt_lb : (1 / 16384 : ℝ) ≤
        Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) := by
      calc (1 / 16384 : ℝ) = Real.sqrt ((1 / (16384 : ℝ)) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) := by
            refine Real.sqrt_le_sqrt ?_
            linarith [show (1 / (16384 : ℝ)) ^ 2 = 1 / (16384 : ℝ) ^ 2 by ring]
    have hrpow_val : ((16384 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = 16384 * 128 := by
      rw [rpow_three_halves_eq_mul_sqrt (N := 16384) (by norm_num)]
      have hsq : Real.sqrt ((16384 : ℕ) : ℝ) = 128 := by
        rw [show ((16384 : ℕ) : ℝ) = 128 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      norm_num
    change 2 < (1 / (32 * Real.sqrt 3)) *
      Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
      ((16384 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
    rw [hrpow_val]
    have hprod_lb : 4 / Real.sqrt 3 ≤
        (1 / (32 * Real.sqrt 3)) *
          Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) * (16384 * 128) := by
      calc 4 / Real.sqrt 3 = (1 / (32 * Real.sqrt 3)) * (1 / 16384) * (16384 * 128) := by ring
        _ ≤ (1 / (32 * Real.sqrt 3)) *
              Real.sqrt (G.empiricalEdgeDensity * (1 - G.empiricalEdgeDensity)) *
              (16384 * 128) := by gcongr
    have h4_gt : 2 < 4 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (by positivity)]
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num)
        (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    linarith
  rintro ⟨H, hH⟩
  linarith [hdisc_le H]

end Witnesses

end SimpleGraph
