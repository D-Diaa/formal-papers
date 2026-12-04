module

public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Degree-Threshold Bounds for the Rainbow Connection Number

This module establishes probabilistic-counting degree and common-neighbor upper bounds for the
rainbow connection number $\mathrm{rc}(G)$ (`SimpleGraph.rainbowConnectionNumber`) of finite simple
graphs (`SimpleGraph V`), built on `PaperLib.Combinatorics.EdgeColoring.RainbowBounds` and
Mathlib's `SimpleGraph.EdgeLabeling`, `SimpleGraph.minDegree`, and `SimpleGraph.edist`:

1. **Common-neighbor $2$-rainbow-connectedness**: if every pair of distinct non-adjacent vertices
   in an $n$-vertex graph $G$ has at least $2 \log_2 n$ common neighbors, then $G$ is
   $2$-rainbow-connected (`SimpleGraph.exists_edgeLabeling_fin_two_isRainbow_of_commonNeighbors`,
   `SimpleGraph.isKRainbowConnected_two_of_forall_commonNeighbors`).
2. **Caro--Lev--Roditty--Tuza--Yuster minimum-degree bound (2008)**: any finite graph $G$ on $n$
   vertices with $\delta(G) \ge n / 2 + \log_2 n$ is $2$-rainbow-connected
   (`SimpleGraph.isKRainbowConnected_two_of_minDegree_ge_half_add_log`,
   `SimpleGraph.rainbowConnectionNumber_le_two_of_minDegree_ge_half_add_log`).
3. **Chakraborty--Fisher--Matsliah--Yuster diameter-$2$ bound (2009)**: there exists an absolute
   constant $C > 0$ (explicitly $C = 20$) such that every finite graph of diameter at most $2$ on
   $n$ vertices with $\delta(G) \ge C \log_2 n$ is $3$-rainbow-connected
   (`SimpleGraph.isKRainbowConnected_three_of_edist_le_two_of_minDegree_ge_log`).
4. **Concrete finite witnesses**: explicit evaluations and separations on $K_4$, $K_{3,3}$, $C_5$,
   and intended-domain graphs satisfying the logarithmic minimum-degree thresholds.

## Main declarations

- `SimpleGraph.exists_edgeLabeling_fin_two_isRainbow_of_commonNeighbors`
- `SimpleGraph.isKRainbowConnected_two_of_forall_commonNeighbors`
- `SimpleGraph.rainbowConnectionNumber_le_two_of_forall_commonNeighbors`
- `SimpleGraph.isKRainbowConnected_two_of_minDegree_ge_half_add_log`
- `SimpleGraph.rainbowConnectionNumber_le_two_of_minDegree_ge_half_add_log`
- `SimpleGraph.isKRainbowConnected_three_of_edist_le_two_of_minDegree_ge_twenty_log`
- `SimpleGraph.rainbowConnectionNumber_le_three_of_edist_le_two_of_minDegree_ge_twenty_log`
- `SimpleGraph.isKRainbowConnected_three_of_edist_le_two_of_minDegree_ge_log`
- `SimpleGraph.rainbowDegreeBounds_witness_top_fin_four`,
  `SimpleGraph.rainbowConnectionNumber_top_fin_four`,
  `SimpleGraph.isKRainbowConnected_top_fin_four_two`,
  `SimpleGraph.isKRainbowConnected_top_fin_four_three`
- `SimpleGraph.not_isKRainbowConnected_completeBipartiteGraph_fin_three_one`,
  `SimpleGraph.isKRainbowConnected_completeBipartiteGraph_fin_three_two`,
  `SimpleGraph.rainbowConnectionNumber_completeBipartiteGraph_fin_three`,
  `SimpleGraph.witness_completeBipartiteGraph_fin_three`
- `SimpleGraph.not_isKRainbowConnected_cycleGraph_five_two`,
  `SimpleGraph.isKRainbowConnected_cycleGraph_five_three`,
  `SimpleGraph.rainbowConnectionNumber_cycleGraph_five`, `SimpleGraph.witness_cycleGraph_five`
- `SimpleGraph.exists_nontrivial_minDegree_half_add_log_witness`
- `SimpleGraph.exists_nontrivial_edist_two_minDegree_twenty_log_witness`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Finite-Counting Avoidance and Common-Neighbor Bounds -/

section CountingHelpers

private lemma card_top_edgeFinset_lt_sq {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).edgeFinset.card < (Fintype.card V) ^ 2 := by
  rw [card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right, sq]
  have h1 : Fintype.card V * (Fintype.card V - 1) < Fintype.card V * Fintype.card V :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) Nat.one_pos) (by omega)
  exact (Nat.div_le_self _ 2).trans_lt h1

private lemma sq_le_two_pow_of_two_mul_logb_le {n m : ℕ} (hn : 2 ≤ n)
    (hm : 2 * Real.logb 2 n ≤ (m : ℝ)) : n ^ 2 ≤ 2 ^ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow : (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) ≤ (2 : ℝ) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
  have hlhs : (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) = ((n ^ 2 : ℕ) : ℝ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_cast
  have hrhs : (2 : ℝ) ^ (m : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    norm_cast
  rw [hlhs, hrhs] at hpow
  exact_mod_cast hpow

private lemma exists_edgeLabeling_not_mem_of_card_mul_sq_le {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 0 < k)
    (hn : 2 ≤ Fintype.card V) (bad : Sym2 V → Finset (G.EdgeLabeling (Fin k)))
    (hbad : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      (bad e).card * (Fintype.card V) ^ 2 ≤ k ^ Fintype.card G.edgeSet) :
    ∃ c : G.EdgeLabeling (Fin k), ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, c ∉ bad e := by
  classical
  let P := (⊤ : SimpleGraph V).edgeFinset
  let n := Fintype.card V
  let M := Fintype.card G.edgeSet
  have hsum_mul : (P.biUnion bad).card * n ^ 2 ≤ P.card * k ^ M := by
    calc
      (P.biUnion bad).card * n ^ 2 ≤ (∑ e ∈ P, (bad e).card) * n ^ 2 :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ e ∈ P, (bad e).card * n ^ 2 := Finset.sum_mul P _ _
      _ ≤ ∑ _e ∈ P, k ^ M := Finset.sum_le_sum hbad
      _ = P.card * k ^ M := by simp
  have hlt : (P.biUnion bad).card * n ^ 2 < k ^ M * n ^ 2 := by
    calc
      (P.biUnion bad).card * n ^ 2 ≤ P.card * k ^ M := hsum_mul
      _ < n ^ 2 * k ^ M :=
        Nat.mul_lt_mul_of_pos_right (card_top_edgeFinset_lt_sq hn) (pow_pos hk M)
      _ = k ^ M * n ^ 2 := Nat.mul_comm _ _
  have hcard_lt : (P.biUnion bad).card < Fintype.card (G.EdgeLabeling (Fin k)) := by
    have hcard_el : Fintype.card (G.EdgeLabeling (Fin k)) = k ^ M := by
      change Fintype.card (G.edgeSet → Fin k) = k ^ M
      rw [Fintype.card_fun, Fintype.card_fin]
    rw [hcard_el]
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hne : (Finset.univ \ P.biUnion bad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    exact Nat.sub_pos_of_lt hcard_lt
  obtain ⟨c, hc⟩ := hne
  rw [Finset.mem_sdiff] at hc
  refine ⟨c, fun e he hc_mem ↦ hc.2 (Finset.mem_biUnion.mpr ⟨e, he, hc_mem⟩)⟩

private lemma commonNeighbor_edges_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (huv : u ≠ v) (S : Finset V) (hS : ∀ w ∈ S, G.Adj u w ∧ G.Adj w v) :
    let f₁ : ↥S → G.edgeSet := fun w ↦ ⟨s(u, w.1), (hS w.1 w.2).1⟩
    let f₂ : ↥S → G.edgeSet := fun w ↦ ⟨s(w.1, v), (hS w.1 w.2).2⟩
    Function.Injective f₁ ∧ Function.Injective f₂ ∧
      Disjoint (Finset.univ.image f₁) (Finset.univ.image f₂) := by
  intro f₁ f₂
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ w₂ h
    have heq : s(u, w₁.1) = s(u, w₂.1) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hww⟩ | ⟨huw, _⟩
    · exact Subtype.ext hww
    · exact ((G.ne_of_adj (hS w₂.1 w₂.2).1) huw).elim
  · intro w₁ w₂ h
    have heq : s(w₁.1, v) = s(w₂.1, v) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hww, _⟩ | ⟨hwv, _⟩
    · exact Subtype.ext hww
    · exact ((G.ne_of_adj (hS w₁.1 w₁.2).2) hwv).elim
  · rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    obtain ⟨w₁, _, rfl⟩ := he₁
    obtain ⟨w₂, _, h2⟩ := he₂
    have heq : s(w₂.1, v) = s(u, w₁.1) := congrArg Subtype.val h2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hwu, _⟩ | ⟨_, hwv⟩
    · exact ((G.ne_of_adj (hS w₂.1 w₂.2).1) hwu.symm).elim
    · exact (huv hwv.symm).elim

private lemma card_bad_commonNeighbor_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {u v : V} (huv : u ≠ v)
    (S : Finset V) (hS : ∀ w ∈ S, G.Adj u w ∧ G.Adj w v) :
    ((Finset.univ : Finset (G.EdgeLabeling (Fin k))).filter fun c ↦
      ∀ w : ↥S, c ⟨s(u, w.1), (hS w.1 w.2).1⟩ = c ⟨s(w.1, v), (hS w.1 w.2).2⟩).card ≤
      k ^ (Fintype.card G.edgeSet - S.card) := by
  let f₁ : ↥S → G.edgeSet := fun w ↦ ⟨s(u, w.1), (hS w.1 w.2).1⟩
  let f₂ : ↥S → G.edgeSet := fun w ↦ ⟨s(w.1, v), (hS w.1 w.2).2⟩
  obtain ⟨hf₁, hf₂, hdisj⟩ := commonNeighbor_edges_disjoint huv S hS
  let T : Finset G.edgeSet := Finset.univ.image f₁ ∪ Finset.univ.image f₂
  have hT_card : T.card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁,
      Finset.card_image_of_injective _ hf₂, Finset.card_univ, Fintype.card_coe, two_mul]
  have hT_le : 2 * S.card ≤ Fintype.card G.edgeSet := by
    rw [← hT_card, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ T)
  let bad := (Finset.univ : Finset (G.EdgeLabeling (Fin k))).filter fun c ↦
    ∀ w : ↥S, c (f₁ w) = c (f₂ w)
  let φ : ↥bad → ({e : G.edgeSet // e ∉ T} → Fin k) × (↥S → Fin k) :=
    fun c ↦ (fun e ↦ c.1 e.1, fun w ↦ c.1 (f₁ w))
  have hφ : Function.Injective φ := by
    intro c₁ c₂ h
    have hrest : ∀ e : G.edgeSet, e ∉ T → c₁.1 e = c₂.1 e := fun e he ↦
      congrFun (congrArg Prod.fst h) ⟨e, he⟩
    have hf₁_eq : ∀ w : ↥S, c₁.1 (f₁ w) = c₂.1 (f₁ w) := fun w ↦
      congrFun (congrArg Prod.snd h) w
    apply Subtype.ext
    funext e
    by_cases he : e ∈ T
    · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at he
      rcases he with ⟨w, _, rfl⟩ | ⟨w, _, rfl⟩
      · exact hf₁_eq w
      · have hc₁ := (Finset.mem_filter.mp c₁.2).2 w
        have hc₂ := (Finset.mem_filter.mp c₂.2).2 w
        rw [← hc₁, ← hc₂]
        exact hf₁_eq w
    · exact hrest e he
  have hcard_target :
      Fintype.card (({e : G.edgeSet // e ∉ T} → Fin k) × (↥S → Fin k)) =
        k ^ (Fintype.card G.edgeSet - S.card) := by
    have hcard_compl :
        Fintype.card {e : G.edgeSet // e ∉ T} = Fintype.card G.edgeSet - 2 * S.card := by
      rw [← hT_card, Fintype.card_subtype_compl, Fintype.card_coe]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      hcard_compl, Fintype.card_coe, ← pow_add]
    congr 1
    omega
  rw [← Fintype.card_coe, ← hcard_target]
  exact Fintype.card_le_of_injective φ hφ

end CountingHelpers

section CommonNeighborTwoColor

/-- Probabilistic-counting common-neighbor lemma for `Fin 2`: every finite simple graph `G` admits
an edge labeling `c : G.EdgeLabeling (Fin 2)` such that every pair `u, v : V` with at least
`2 * Real.logb 2 (Fintype.card V)` common neighbors admits a rainbow path from `u` to `v` (and a
bichromatic `2`-edge path when `u ≠ v` and `¬ G.Adj u v`). -/
theorem exists_edgeLabeling_fin_two_isRainbow_of_commonNeighbors {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : G.EdgeLabeling (Fin 2), ∀ u v : V,
      2 * Real.logb 2 (Fintype.card V) ≤ ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) →
        (u ≠ v → ¬ G.Adj u v →
          ∃ w : V, ∃ h₁ : G.Adj u w, ∃ h₂ : G.Adj w v, c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩) ∧
        (∃ p : G.Walk u v, p.IsPath ∧ p.IsRainbow c) := by
  by_cases hn : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
    refine ⟨fun _ ↦ 0, fun u v _ ↦ ⟨fun huv ↦ (huv (Subsingleton.elim u v)).elim, ?_⟩⟩
    obtain rfl : u = v := Subsingleton.elim u v
    exact ⟨Walk.nil, Walk.IsPath.nil, Walk.isRainbow_nil _⟩
  have hn2 : 2 ≤ Fintype.card V := by omega
  let bad : Sym2 V → Finset (G.EdgeLabeling (Fin 2)) := fun e ↦
    let u := e.out.1
    let v := e.out.2
    if h : u ≠ v ∧ ¬ G.Adj u v ∧
        2 * Real.logb 2 (Fintype.card V) ≤ ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) then
      Finset.univ.filter fun c ↦
        ∀ w : ↥(G.neighborFinset u ∩ G.neighborFinset v),
          c ⟨s(u, w.1), (G.mem_neighborFinset u w.1).mp (Finset.mem_inter.mp w.2).1⟩ =
          c ⟨s(w.1, v), ((G.mem_neighborFinset v w.1).mp (Finset.mem_inter.mp w.2).2).symm⟩
    else ∅
  have hbad : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      (bad e).card * (Fintype.card V) ^ 2 ≤ 2 ^ Fintype.card G.edgeSet := by
    intro e _
    dsimp only [bad]
    split_ifs with h
    · obtain ⟨huv, _, hlog⟩ := h
      set S := G.neighborFinset e.out.1 ∩ G.neighborFinset e.out.2
      have hS : ∀ w ∈ S, G.Adj e.out.1 w ∧ G.Adj w e.out.2 := fun w hw ↦
        ⟨(G.mem_neighborFinset _ w).mp (Finset.mem_inter.mp hw).1,
         ((G.mem_neighborFinset _ w).mp (Finset.mem_inter.mp hw).2).symm⟩
      have hcard_le : ((Finset.univ : Finset (G.EdgeLabeling (Fin 2))).filter fun c ↦
          ∀ w : ↥S, c ⟨s(e.out.1, w.1), (hS w.1 w.2).1⟩ =
            c ⟨s(w.1, e.out.2), (hS w.1 w.2).2⟩).card ≤ 2 ^ (Fintype.card G.edgeSet - S.card) :=
        card_bad_commonNeighbor_le G 2 huv S hS
      have h2m_le : 2 * S.card ≤ Fintype.card G.edgeSet := by
        obtain ⟨hf₁, hf₂, hdisj⟩ := commonNeighbor_edges_disjoint huv S hS
        let f₁ : ↥S → G.edgeSet := fun w ↦ ⟨s(e.out.1, w.1), (hS w.1 w.2).1⟩
        let f₂ : ↥S → G.edgeSet := fun w ↦ ⟨s(w.1, e.out.2), (hS w.1 w.2).2⟩
        have hT_card : (Finset.univ.image f₁ ∪ Finset.univ.image f₂).card = 2 * S.card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁,
            Finset.card_image_of_injective _ hf₂, Finset.card_univ, Fintype.card_coe, two_mul]
        rw [← hT_card, ← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
      have hm_le : S.card ≤ Fintype.card G.edgeSet := by omega
      have hsq : (Fintype.card V) ^ 2 ≤ 2 ^ S.card := sq_le_two_pow_of_two_mul_logb_le hn2 hlog
      calc
        _ * (Fintype.card V) ^ 2 ≤ 2 ^ (Fintype.card G.edgeSet - S.card) * 2 ^ S.card :=
          Nat.mul_le_mul hcard_le hsq
        _ = 2 ^ Fintype.card G.edgeSet := by
          rw [← pow_add, Nat.sub_add_cancel hm_le]
    · simp
  obtain ⟨c, hc⟩ := exists_edgeLabeling_not_mem_of_card_mul_sq_le G 2 (by decide) hn2 bad hbad
  refine ⟨c, fun u v hlog ↦ ?_⟩
  have htwo : u ≠ v → ¬ G.Adj u v →
      ∃ w : V, ∃ h₁ : G.Adj u w, ∃ h₂ : G.Adj w v, c ⟨s(u, w), h₁⟩ ≠ c ⟨s(w, v), h₂⟩ := by
    intro huv hnadj
    have he_mem : s(u, v) ∈ (⊤ : SimpleGraph V).edgeFinset := by
      simp [huv]
    have hc_not : c ∉ bad s(u, v) := hc s(u, v) he_mem
    dsimp only [bad] at hc_not
    have h_out : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := s(u, v).out_eq
    generalize s(u, v).out.1 = a at h_out hc_not
    generalize s(u, v).out.2 = b at h_out hc_not
    rw [Sym2.eq_iff] at h_out
    rcases h_out with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hcond : a ≠ b ∧ ¬ G.Adj a b ∧
          2 * Real.logb 2 (Fintype.card V) ≤ ((G.neighborFinset a ∩ G.neighborFinset b).card : ℝ) :=
        ⟨huv, hnadj, hlog⟩
      split_ifs at hc_not
      rw [Finset.mem_filter] at hc_not
      push Not at hc_not
      obtain ⟨w, hw⟩ := hc_not (Finset.mem_univ c)
      exact ⟨w.1, (G.mem_neighborFinset a w.1).mp (Finset.mem_inter.mp w.2).1,
        ((G.mem_neighborFinset b w.1).mp (Finset.mem_inter.mp w.2).2).symm, hw⟩
    · have hcond : a ≠ b ∧ ¬ G.Adj a b ∧
          2 * Real.logb 2 (Fintype.card V) ≤ ((G.neighborFinset a ∩ G.neighborFinset b).card : ℝ) :=
        ⟨huv.symm, fun hadj ↦ hnadj hadj.symm, by rwa [Finset.inter_comm]⟩
      split_ifs at hc_not
      rw [Finset.mem_filter] at hc_not
      push Not at hc_not
      obtain ⟨w, hw⟩ := hc_not (Finset.mem_univ c)
      have hw₁ : G.Adj b w.1 := (G.mem_neighborFinset b w.1).mp (Finset.mem_inter.mp w.2).2
      have hw₂ : G.Adj w.1 a :=
        ((G.mem_neighborFinset a w.1).mp (Finset.mem_inter.mp w.2).1).symm
      refine ⟨w.1, hw₁, hw₂, fun heq ↦ hw ?_⟩
      simpa [Sym2.eq_swap] using heq.symm
  refine ⟨htwo, ?_⟩
  by_cases huv : u = v
  · subst huv
    exact ⟨Walk.nil, Walk.IsPath.nil, Walk.isRainbow_nil c⟩
  · by_cases hadj : G.Adj u v
    · refine ⟨hadj.toWalk, ?_, Walk.isRainbow_toWalk hadj c⟩
      simp [Adj.toWalk, Walk.isPath_def, huv]
    · obtain ⟨w, h₁, h₂, hne⟩ := htwo huv hadj
      refine ⟨Walk.cons h₁ h₂.toWalk, ?_, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ c).mpr hne⟩
      simp [Walk.isPath_def, Adj.toWalk, huv, G.ne_of_adj h₁, G.ne_of_adj h₂]

/-- If every pair of distinct non-adjacent vertices of `G` has at least
`2 * Real.logb 2 (Fintype.card V)` common neighbors, then `G` is `2`-rainbow-connected. -/
theorem isKRainbowConnected_two_of_forall_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      2 * Real.logb 2 (Fintype.card V) ≤ ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ)) :
    G.IsKRainbowConnected 2 := by
  obtain ⟨c, hc⟩ := exists_edgeLabeling_fin_two_isRainbow_of_commonNeighbors G
  refine ⟨c, fun u v huv ↦ ?_⟩
  by_cases hadj : G.Adj u v
  · exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj c⟩
  · obtain ⟨p, _, hp⟩ := (hc u v (h huv hadj)).2
    exact ⟨p, hp⟩

/-- If every pair of distinct non-adjacent vertices of `G` has at least
`2 * Real.logb 2 (Fintype.card V)` common neighbors, then `G.rainbowConnectionNumber ≤ 2`. -/
theorem rainbowConnectionNumber_le_two_of_forall_commonNeighbors {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      2 * Real.logb 2 (Fintype.card V) ≤ ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ)) :
    G.rainbowConnectionNumber ≤ 2 :=
  (isKRainbowConnected_two_of_forall_commonNeighbors G h).rainbowConnectionNumber_le

end CommonNeighborTwoColor

/-! ### Caro--Lev--Roditty--Tuza--Yuster Minimum-Degree Bound -/

section MinDegreeTwoColor

/-- **Caro--Lev--Roditty--Tuza--Yuster (2008)**: if a finite graph `G` on `n` vertices satisfies
`n / 2 + log₂ n ≤ G.minDegree`, then `G` is `2`-rainbow-connected. -/
theorem isKRainbowConnected_two_of_minDegree_ge_half_add_log {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : (Fintype.card V : ℝ) / 2 + Real.logb 2 (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    G.IsKRainbowConnected 2 := by
  classical
  refine isKRainbowConnected_two_of_forall_commonNeighbors G fun u v _ _ ↦ ?_
  have hcard_union :
      (G.neighborFinset u ∪ G.neighborFinset v).card +
        (G.neighborFinset u ∩ G.neighborFinset v).card = G.degree u + G.degree v := by
    rw [Finset.card_union_add_card_inter, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree]
  have hle_univ : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V :=
    (Finset.card_le_univ _).trans_eq rfl
  have hnat :
      2 * G.minDegree ≤ Fintype.card V + (G.neighborFinset u ∩ G.neighborFinset v).card := by
    have hdu := G.minDegree_le_degree u
    have hdv := G.minDegree_le_degree v
    omega
  have hreal : (2 : ℝ) * (G.minDegree : ℝ) ≤
      (Fintype.card V : ℝ) + ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Caro--Lev--Roditty--Tuza--Yuster (2008)**: if a finite graph `G` on `n` vertices satisfies
`n / 2 + log₂ n ≤ G.minDegree`, then `G.rainbowConnectionNumber ≤ 2`. -/
theorem rainbowConnectionNumber_le_two_of_minDegree_ge_half_add_log {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : (Fintype.card V : ℝ) / 2 + Real.logb 2 (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    G.rainbowConnectionNumber ≤ 2 :=
  (isKRainbowConnected_two_of_minDegree_ge_half_add_log G hdeg).rainbowConnectionNumber_le

end MinDegreeTwoColor

/-! ### Chakraborty--Fisher--Matsliah--Yuster Diameter-$2$ Bound -/

section DiameterTwoThreeColor

private lemma sq_le_three_pow_of_ten_mul_logb_le {n m : ℕ} (hn : 2 ≤ n)
    (hm : 10 * Real.logb 2 n ≤ (m : ℝ)) : n ^ 2 ≤ 3 ^ m := by
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hm2 : 2 * Real.logb 2 (n : ℝ) ≤ (m : ℝ) := by linarith
  exact (sq_le_two_pow_of_two_mul_logb_le hn hm2).trans (Nat.pow_le_pow_left (by decide) m)

private lemma seven_pow_mul_sq_le_nine_pow {n k : ℕ} (hn : 2 ≤ n)
    (hk : 10 * Real.logb 2 n ≤ (k : ℝ)) : 7 ^ k * n ^ 2 ≤ 9 ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hr_pow : (9 / 7 : ℝ) ^ (10 * Real.logb 2 (n : ℝ)) ≤ (9 / 7 : ℝ) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
  have h4_le : (4 : ℝ) ≤ (9 / 7 : ℝ) ^ (10 : ℕ) := by norm_num
  have h4_pow : (4 : ℝ) ^ Real.logb 2 (n : ℝ) ≤
      ((9 / 7 : ℝ) ^ (10 : ℕ)) ^ Real.logb 2 (n : ℝ) :=
    Real.rpow_le_rpow (by norm_num) h4_le hlog
  have hlhs : (4 : ℝ) ^ Real.logb 2 (n : ℝ) = ((n ^ 2 : ℕ) : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_cast
  have hrhs1 : ((9 / 7 : ℝ) ^ (10 : ℕ)) ^ Real.logb 2 (n : ℝ) =
      (9 / 7 : ℝ) ^ (10 * Real.logb 2 (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_cast
  have hrhs2 : (9 / 7 : ℝ) ^ (k : ℝ) = (9 : ℝ) ^ k / (7 : ℝ) ^ k := by
    rw [Real.rpow_natCast, div_pow]
  have hdiv : ((n ^ 2 : ℕ) : ℝ) ≤ (9 : ℝ) ^ k / (7 : ℝ) ^ k := by
    linarith [hlhs, hrhs1, hrhs2, h4_pow, hr_pow]
  have hmul : ((n ^ 2 : ℕ) : ℝ) * (7 : ℝ) ^ k ≤ (9 : ℝ) ^ k :=
    (le_div_iff₀ (by positivity)).mp hdiv
  push_cast at hmul
  have hreal : ((7 ^ k * n ^ 2 : ℕ) : ℝ) ≤ ((9 ^ k : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

private lemma exists_commonNeighbor_of_edist_le_two {V : Type*} {G : SimpleGraph V}
    (hedist : ∀ u v : V, G.edist u v ≤ 2) {x v : V} (hxv : x ≠ v) (hnadj : ¬ G.Adj x v) :
    ∃ y : V, G.Adj x y ∧ G.Adj y v := by
  have hle : G.edist x v ≤ 2 := hedist x v
  have heq2 : G.edist x v = 2 := by
    have h0 : G.edist x v ≠ 0 := edist_eq_zero_iff.not.mpr hxv
    have h1 : G.edist x v ≠ 1 := edist_eq_one_iff_adj.not.mpr hnadj
    cases h : G.edist x v with
    | top => simp [h] at hle
    | coe k =>
      rw [h] at hle h0 h1
      norm_cast at hle h0 h1 ⊢
      omega
  obtain ⟨y, hy⟩ := (edist_eq_two_iff.mp heq2).2.2
  rw [mem_commonNeighbors] at hy
  exact ⟨y, hy.1, hy.2.symm⟩

private noncomputable def chooseMid {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hedist : ∀ u v : V, G.edist u v ≤ 2) (v x : V) : V :=
  if h : x ≠ v ∧ ¬ G.Adj x v then
    Classical.choose (exists_commonNeighbor_of_edist_le_two hedist h.1 h.2)
  else x

private lemma chooseMid_spec {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hedist : ∀ u v : V, G.edist u v ≤ 2) {v x : V} (hxv : x ≠ v) (hnadj : ¬ G.Adj x v) :
    G.Adj x (chooseMid G hedist v x) ∧ G.Adj (chooseMid G hedist v x) v := by
  have h : x ≠ v ∧ ¬ G.Adj x v := ⟨hxv, hnadj⟩
  dsimp only [chooseMid]
  split_ifs
  exact Classical.choose_spec (exists_commonNeighbor_of_edist_le_two hedist h.1 h.2)

private lemma threeWalk_edges_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (X : Finset V)
    (hX : ∀ x ∈ X, G.Adj u x ∧ ¬ G.Adj v x) (y : ↥X → V)
    (hy : ∀ x : ↥X, G.Adj x.1 (y x) ∧ G.Adj (y x) v) :
    let f₁ : ↥X → G.edgeSet := fun x ↦ ⟨s(u, x.1), (hX x.1 x.2).1⟩
    let f₂ : ↥X → G.edgeSet := fun x ↦ ⟨s(x.1, y x), (hy x).1⟩
    let f₃ : ↥X → G.edgeSet := fun x ↦ ⟨s(y x, v), (hy x).2⟩
    let T : Finset G.edgeSet := Finset.univ.image f₁ ∪ Finset.univ.image f₂
    Function.Injective f₁ ∧ Function.Injective f₂ ∧
      Disjoint (Finset.univ.image f₁) (Finset.univ.image f₂) ∧
      (∀ x : ↥X, f₃ x ∉ T) := by
  intro f₁ f₂ f₃ T
  have hne_v : ∀ x : ↥X, x.1 ≠ v := fun x hxv ↦
    hnadj (hxv ▸ (hX x.1 x.2).1)
  have hy_not_mem : ∀ x : ↥X, y x ∉ X := fun x hyx ↦
    (hX (y x) hyx).2 (hy x).2.symm
  have hy_ne_u : ∀ x : ↥X, y x ≠ u := fun x hyu ↦
    hnadj (hyu ▸ (hy x).2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ h
    have heq : s(u, x₁.1) = s(u, x₂.1) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hxx⟩ | ⟨hux, _⟩
    · exact Subtype.ext hxx
    · exact ((G.ne_of_adj (hX x₂.1 x₂.2).1) hux).elim
  · intro x₁ x₂ h
    have heq : s(x₁.1, y x₁) = s(x₂.1, y x₂) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hxx, _⟩ | ⟨hxy, _⟩
    · exact Subtype.ext hxx
    · exact (hy_not_mem x₂ (hxy ▸ x₁.2)).elim
  · rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    obtain ⟨x₁, _, rfl⟩ := he₁
    obtain ⟨x₂, _, h2⟩ := he₂
    have heq : s(x₂.1, y x₂) = s(u, x₁.1) := congrArg Subtype.val h2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hxu, _⟩ | ⟨_, hyu⟩
    · exact ((G.ne_of_adj (hX x₂.1 x₂.2).1) hxu.symm).elim
    · exact (hy_ne_u x₂ hyu).elim
  · intro x hmem
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨x₁, _, hx₁⟩ | ⟨x₁, _, hx₁⟩
    · have heq : s(u, x₁.1) = s(y x, v) := congrArg Subtype.val hx₁
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨huy, hvx⟩ | ⟨huv', _⟩
      · exact (hy_ne_u x huy.symm).elim
      · exact (huv huv').elim
    · have heq : s(x₁.1, y x₁) = s(y x, v) := congrArg Subtype.val hx₁
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hvy⟩ | ⟨hxv', _⟩
      · exact ((G.ne_of_adj (hy x₁).2) hvy).elim
      · exact (hne_v x₁ hxv').elim

private lemma card_badTriple_fin_three (a : Fin 3) :
    Fintype.card { p : Fin 3 × Fin 3 // p.1 = p.2 ∨ p.1 = a ∨ p.2 = a } = 7 := by
  fin_cases a <;> decide

private lemma card_bad_threeWalk_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (X : Finset V) (hX : ∀ x ∈ X, G.Adj u x ∧ ¬ G.Adj v x) (y : ↥X → V)
    (hy : ∀ x : ↥X, G.Adj x.1 (y x) ∧ G.Adj (y x) v) :
    ((Finset.univ : Finset (G.EdgeLabeling (Fin 3))).filter fun c ↦
      ∀ x : ↥X,
        c ⟨s(u, x.1), (hX x.1 x.2).1⟩ = c ⟨s(x.1, y x), (hy x).1⟩ ∨
        c ⟨s(u, x.1), (hX x.1 x.2).1⟩ = c ⟨s(y x, v), (hy x).2⟩ ∨
        c ⟨s(x.1, y x), (hy x).1⟩ = c ⟨s(y x, v), (hy x).2⟩).card ≤
      3 ^ (Fintype.card G.edgeSet - 2 * X.card) * 7 ^ X.card := by
  let f₁ : ↥X → G.edgeSet := fun x ↦ ⟨s(u, x.1), (hX x.1 x.2).1⟩
  let f₂ : ↥X → G.edgeSet := fun x ↦ ⟨s(x.1, y x), (hy x).1⟩
  let f₃ : ↥X → G.edgeSet := fun x ↦ ⟨s(y x, v), (hy x).2⟩
  let T : Finset G.edgeSet := Finset.univ.image f₁ ∪ Finset.univ.image f₂
  obtain ⟨hf₁, hf₂, hdisj, hf₃⟩ := threeWalk_edges_disjoint huv hnadj X hX y hy
  have hT_card : T.card = 2 * X.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁,
      Finset.card_image_of_injective _ hf₂, Finset.card_univ, Fintype.card_coe, two_mul]
  let bad := (Finset.univ : Finset (G.EdgeLabeling (Fin 3))).filter fun c ↦
    ∀ x : ↥X, c (f₁ x) = c (f₂ x) ∨ c (f₁ x) = c (f₃ x) ∨ c (f₂ x) = c (f₃ x)
  let Target := Σ cR : ({e : G.edgeSet // e ∉ T} → Fin 3),
    ((x : ↥X) → { p : Fin 3 × Fin 3 //
      p.1 = p.2 ∨ p.1 = cR ⟨f₃ x, hf₃ x⟩ ∨ p.2 = cR ⟨f₃ x, hf₃ x⟩ })
  let φ : ↥bad → Target :=
    fun c ↦ ⟨fun e ↦ c.1 e.1, fun x ↦ ⟨(c.1 (f₁ x), c.1 (f₂ x)), (Finset.mem_filter.mp c.2).2 x⟩⟩
  let extract : Target → (↥X → Fin 3 × Fin 3) := fun s x ↦ (s.2 x).1
  have hφ : Function.Injective φ := by
    intro c₁ c₂ h
    have hrest : ∀ e : G.edgeSet, e ∉ T → c₁.1 e = c₂.1 e := fun e he ↦
      congrFun (congrArg Sigma.fst h) ⟨e, he⟩
    have hpair : ∀ x : ↥X, (c₁.1 (f₁ x), c₁.1 (f₂ x)) = (c₂.1 (f₁ x), c₂.1 (f₂ x)) := fun x ↦
      congrFun (congrArg extract h) x
    apply Subtype.ext
    funext e
    by_cases he : e ∈ T
    · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at he
      rcases he with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
      · exact congrArg Prod.fst (hpair x)
      · exact congrArg Prod.snd (hpair x)
    · exact hrest e he
  have hcard_target :
      Fintype.card Target = 3 ^ (Fintype.card G.edgeSet - 2 * X.card) * 7 ^ X.card := by
    have hcard_compl :
        Fintype.card {e : G.edgeSet // e ∉ T} = Fintype.card G.edgeSet - 2 * X.card := by
      rw [← hT_card, Fintype.card_subtype_compl, Fintype.card_coe]
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_pi, card_badTriple_fin_three, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
      Fintype.card_fin, hcard_compl]
  rw [← Fintype.card_coe, ← hcard_target]
  exact Fintype.card_le_of_injective φ hφ

/-- **Chakraborty--Fisher--Matsliah--Yuster (2009)** with explicit constant `C = 20`: every
finite graph `G` of diameter at most `2` (`∀ u v, G.edist u v ≤ 2`) on `n` vertices with
`20 * log₂ n ≤ G.minDegree` is `3`-rainbow-connected. -/
theorem isKRainbowConnected_three_of_edist_le_two_of_minDegree_ge_twenty_log {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedist : ∀ u v : V, G.edist u v ≤ 2)
    (hdeg : 20 * Real.logb 2 (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    G.IsKRainbowConnected 3 := by
  classical
  by_cases hn : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
    exact isKRainbowConnected_of_subsingleton G 3
  have hn2 : 2 ≤ Fintype.card V := by omega
  let bad : Sym2 V → Finset (G.EdgeLabeling (Fin 3)) := fun e ↦
    let a := e.out.1
    let b := e.out.2
    if h : a ≠ b ∧ ¬ G.Adj a b then
      if G.degree a ≤ 2 * (G.neighborFinset a ∩ G.neighborFinset b).card then
        Finset.univ.filter fun c ↦
          ∀ w : ↥(G.neighborFinset a ∩ G.neighborFinset b),
            c ⟨s(a, w.1), (G.mem_neighborFinset a w.1).mp (Finset.mem_inter.mp w.2).1⟩ =
            c ⟨s(w.1, b), ((G.mem_neighborFinset b w.1).mp (Finset.mem_inter.mp w.2).2).symm⟩
      else
        let X := G.neighborFinset a \ G.neighborFinset b
        Finset.univ.filter fun c ↦
          ∀ x : ↥X,
            let hx1 := (G.mem_neighborFinset a x.1).mp (Finset.mem_sdiff.mp x.2).1
            let hx2 := fun hadj ↦
              (Finset.mem_sdiff.mp x.2).2 ((G.mem_neighborFinset b x.1).mpr hadj)
            let hxb : x.1 ≠ b := fun hxeq ↦ h.2 (hxeq ▸ hx1)
            let hy := chooseMid_spec hedist hxb (fun hadj ↦ hx2 hadj.symm)
            c ⟨s(a, x.1), hx1⟩ = c ⟨s(x.1, chooseMid G hedist b x.1), hy.1⟩ ∨
            c ⟨s(a, x.1), hx1⟩ = c ⟨s(chooseMid G hedist b x.1, b), hy.2⟩ ∨
            c ⟨s(x.1, chooseMid G hedist b x.1), hy.1⟩ = c ⟨s(chooseMid G hedist b x.1, b), hy.2⟩
    else ∅
  have hbad : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      (bad e).card * (Fintype.card V) ^ 2 ≤ 3 ^ Fintype.card G.edgeSet := by
    intro e _
    dsimp only [bad]
    split_ifs with h hcase
    · set S := G.neighborFinset e.out.1 ∩ G.neighborFinset e.out.2
      have hS : ∀ w ∈ S, G.Adj e.out.1 w ∧ G.Adj w e.out.2 := fun w hw ↦
        ⟨(G.mem_neighborFinset _ w).mp (Finset.mem_inter.mp hw).1,
         ((G.mem_neighborFinset _ w).mp (Finset.mem_inter.mp hw).2).symm⟩
      have hcard_le := card_bad_commonNeighbor_le G 3 h.1 S hS
      have h2m_le : 2 * S.card ≤ Fintype.card G.edgeSet := by
        obtain ⟨hf₁, hf₂, hdisj⟩ := commonNeighbor_edges_disjoint h.1 S hS
        let f₁ : ↥S → G.edgeSet := fun w ↦ ⟨s(e.out.1, w.1), (hS w.1 w.2).1⟩
        let f₂ : ↥S → G.edgeSet := fun w ↦ ⟨s(w.1, e.out.2), (hS w.1 w.2).2⟩
        have hT_card : (Finset.univ.image f₁ ∪ Finset.univ.image f₂).card = 2 * S.card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁,
            Finset.card_image_of_injective _ hf₂, Finset.card_univ, Fintype.card_coe, two_mul]
        rw [← hT_card, ← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
      have hm_le : S.card ≤ Fintype.card G.edgeSet := by omega
      have hmin : (G.minDegree : ℝ) ≤ (G.degree e.out.1 : ℝ) :=
        Nat.cast_le.mpr (G.minDegree_le_degree e.out.1)
      have hcase_r : (G.degree e.out.1 : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hcase
      have hlog : 10 * Real.logb 2 (Fintype.card V) ≤ (S.card : ℝ) := by linarith
      have hsq : (Fintype.card V) ^ 2 ≤ 3 ^ S.card :=
        sq_le_three_pow_of_ten_mul_logb_le hn2 hlog
      calc
        _ * (Fintype.card V) ^ 2 ≤ 3 ^ (Fintype.card G.edgeSet - S.card) * 3 ^ S.card :=
          Nat.mul_le_mul hcard_le hsq
        _ = 3 ^ Fintype.card G.edgeSet := by rw [← pow_add, Nat.sub_add_cancel hm_le]
    · set X := G.neighborFinset e.out.1 \ G.neighborFinset e.out.2
      have hX : ∀ x ∈ X, G.Adj e.out.1 x ∧ ¬ G.Adj e.out.2 x := fun x hx ↦
        ⟨(G.mem_neighborFinset _ x).mp (Finset.mem_sdiff.mp hx).1,
         fun hadj ↦ (Finset.mem_sdiff.mp hx).2 ((G.mem_neighborFinset _ x).mpr hadj)⟩
      let y : ↥X → V := fun x ↦ chooseMid G hedist e.out.2 x.1
      have hy : ∀ x : ↥X, G.Adj x.1 (y x) ∧ G.Adj (y x) e.out.2 := fun x ↦
        chooseMid_spec hedist (fun hxeq ↦ h.2 (hxeq ▸ (hX x.1 x.2).1))
          (fun hadj ↦ (hX x.1 x.2).2 hadj.symm)
      have hcard_le := card_bad_threeWalk_le G h.1 h.2 X hX y hy
      have h2k_le : 2 * X.card ≤ Fintype.card G.edgeSet := by
        obtain ⟨hf₁, hf₂, hdisj, _⟩ := threeWalk_edges_disjoint h.1 h.2 X hX y hy
        let f₁ : ↥X → G.edgeSet := fun x ↦ ⟨s(e.out.1, x.1), (hX x.1 x.2).1⟩
        let f₂ : ↥X → G.edgeSet := fun x ↦ ⟨s(x.1, y x), (hy x).1⟩
        have hT_card : (Finset.univ.image f₁ ∪ Finset.univ.image f₂).card = 2 * X.card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁,
            Finset.card_image_of_injective _ hf₂, Finset.card_univ, Fintype.card_coe, two_mul]
        rw [← hT_card, ← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
      have hpart : (G.neighborFinset e.out.1 ∩ G.neighborFinset e.out.2).card + X.card =
          G.degree e.out.1 := by
        rw [Finset.card_inter_add_card_sdiff, card_neighborFinset_eq_degree]
      have hdeg_le : G.degree e.out.1 ≤ 2 * X.card := by omega
      have hmin : (G.minDegree : ℝ) ≤ (G.degree e.out.1 : ℝ) :=
        Nat.cast_le.mpr (G.minDegree_le_degree e.out.1)
      have hdeg_r : (G.degree e.out.1 : ℝ) ≤ 2 * (X.card : ℝ) := by exact_mod_cast hdeg_le
      have hlog : 10 * Real.logb 2 (Fintype.card V) ≤ (X.card : ℝ) := by linarith
      have hsq := seven_pow_mul_sq_le_nine_pow hn2 hlog
      calc
        _ * (Fintype.card V) ^ 2 ≤
            (3 ^ (Fintype.card G.edgeSet - 2 * X.card) * 7 ^ X.card) * (Fintype.card V) ^ 2 :=
          Nat.mul_le_mul_right _ hcard_le
        _ = 3 ^ (Fintype.card G.edgeSet - 2 * X.card) * (7 ^ X.card * (Fintype.card V) ^ 2) :=
          Nat.mul_assoc _ _ _
        _ ≤ 3 ^ (Fintype.card G.edgeSet - 2 * X.card) * 9 ^ X.card :=
          Nat.mul_le_mul_left _ hsq
        _ = 3 ^ (Fintype.card G.edgeSet - 2 * X.card) * 3 ^ (2 * X.card) := by
          rw [pow_mul]
          norm_num
        _ = 3 ^ Fintype.card G.edgeSet := by
          rw [← pow_add, Nat.sub_add_cancel h2k_le]
    · simp
  obtain ⟨c, hc⟩ := exists_edgeLabeling_not_mem_of_card_mul_sq_le G 3 (by decide) hn2 bad hbad
  refine ⟨c, fun u v huv ↦ ?_⟩
  by_cases hadj : G.Adj u v
  · exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj c⟩
  have he_mem : s(u, v) ∈ (⊤ : SimpleGraph V).edgeFinset := by simp [huv]
  have hc_not : c ∉ bad s(u, v) := hc s(u, v) he_mem
  dsimp only [bad] at hc_not
  have h_out : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := s(u, v).out_eq
  generalize s(u, v).out.1 = a at h_out hc_not
  generalize s(u, v).out.2 = b at h_out hc_not
  have hab : a ≠ b ∧ ¬ G.Adj a b := by
    rw [Sym2.eq_iff] at h_out
    rcases h_out with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨huv, hadj⟩
    · exact ⟨huv.symm, fun h ↦ hadj h.symm⟩
  have hex_walk : ∃ p : G.Walk a b, p.IsRainbow c := by
    split_ifs at hc_not
    · rw [Finset.mem_filter] at hc_not
      push Not at hc_not
      obtain ⟨w, hw⟩ := hc_not (Finset.mem_univ c)
      have hw1 : G.Adj a w.1 := (G.mem_neighborFinset a w.1).mp (Finset.mem_inter.mp w.2).1
      have hw2 : G.Adj w.1 b := ((G.mem_neighborFinset b w.1).mp (Finset.mem_inter.mp w.2).2).symm
      exact ⟨Walk.cons hw1 hw2.toWalk, (Walk.isRainbow_cons_toWalk_iff hw1 hw2 c).mpr hw⟩
    · rw [Finset.mem_filter] at hc_not
      push Not at hc_not
      obtain ⟨x, hx12, hx13, hx23⟩ := hc_not (Finset.mem_univ c)
      have ha : G.Adj a x.1 := (G.mem_neighborFinset a x.1).mp (Finset.mem_sdiff.mp x.2).1
      have hnb : ¬ G.Adj b x.1 := fun hadj' ↦
        (Finset.mem_sdiff.mp x.2).2 ((G.mem_neighborFinset b x.1).mpr hadj')
      have hxb : x.1 ≠ b := fun hxeq ↦ hab.2 (hxeq ▸ ha)
      have hy := chooseMid_spec hedist hxb (fun hadj' ↦ hnb hadj'.symm)
      refine ⟨Walk.cons ha (Walk.cons hy.1 hy.2.toWalk), ?_⟩
      change ([c ⟨s(a, x.1), ha⟩, c ⟨s(x.1, chooseMid G hedist b x.1), hy.1⟩,
        c ⟨s(chooseMid G hedist b x.1, b), hy.2⟩]).Nodup
      simp [hx12, hx13, hx23]
  obtain ⟨p, hp⟩ := hex_walk
  rw [Sym2.eq_iff] at h_out
  rcases h_out with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p, hp⟩
  · exact ⟨p.reverse, hp.reverse⟩

/-- **Chakraborty--Fisher--Matsliah--Yuster (2009)** with explicit constant `C = 20` on
`G.rainbowConnectionNumber`: every finite graph `G` of diameter at most `2` on `n` vertices with
`20 * log₂ n ≤ G.minDegree` satisfies `G.rainbowConnectionNumber ≤ 3`. -/
theorem rainbowConnectionNumber_le_three_of_edist_le_two_of_minDegree_ge_twenty_log {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedist : ∀ u v : V, G.edist u v ≤ 2)
    (hdeg : 20 * Real.logb 2 (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    G.rainbowConnectionNumber ≤ 3 :=
  (isKRainbowConnected_three_of_edist_le_two_of_minDegree_ge_twenty_log G hedist
    hdeg).rainbowConnectionNumber_le

/-- **Chakraborty--Fisher--Matsliah--Yuster (2009)**: there exists a constant `C > 0` such that
every finite graph `G` of diameter at most `2` (`∀ u v, G.edist u v ≤ 2`) on `n` vertices with
`C * log₂ n ≤ G.minDegree` is `3`-rainbow-connected. -/
theorem isKRainbowConnected_three_of_edist_le_two_of_minDegree_ge_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u v : V, G.edist u v ≤ 2) →
      C * Real.logb 2 (Fintype.card V) ≤ (G.minDegree : ℝ) →
      G.IsKRainbowConnected 3 :=
  ⟨20, by norm_num, fun G _ hedist hdeg ↦
    isKRainbowConnected_three_of_edist_le_two_of_minDegree_ge_twenty_log G hedist hdeg⟩

end DiameterTwoThreeColor

/-! ### Concrete Witnesses on $K_4$, $K_{3,3}$, $C_5$, and Threshold Graphs -/

section Witnesses

/-- `K₄` (`⊤ : SimpleGraph (Fin 4)`) has diameter at most `2`, minimum degree `3`, and rainbow
connection number `1`. -/
theorem rainbowDegreeBounds_witness_top_fin_four :
    (∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).edist u v ≤ 2) ∧
      (⊤ : SimpleGraph (Fin 4)).minDegree = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).rainbowConnectionNumber = 1 := by
  refine ⟨fun u v ↦ ?_, by simp [minDegree_top], rainbowConnectionNumber_top_of_nontrivial⟩
  by_cases huv : u = v
  · simp [huv]
  · simp [edist_top_of_ne huv]

/-- `K₄` has rainbow connection number `1`. -/
theorem rainbowConnectionNumber_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).rainbowConnectionNumber = 1 :=
  rainbowConnectionNumber_top_of_nontrivial

/-- `K₄` is `2`-rainbow-connected. -/
theorem isKRainbowConnected_top_fin_four_two :
    (⊤ : SimpleGraph (Fin 4)).IsKRainbowConnected 2 :=
  (isKRainbowConnected_one_iff.mpr rfl).mono (by decide)

/-- `K₄` is `3`-rainbow-connected. -/
theorem isKRainbowConnected_top_fin_four_three :
    (⊤ : SimpleGraph (Fin 4)).IsKRainbowConnected 3 :=
  (isKRainbowConnected_one_iff.mpr rfl).mono (by decide)

private lemma edist_completeBipartiteGraph_le_two {n : ℕ} (hn : 0 < n)
    (u v : Fin n ⊕ Fin n) :
    (completeBipartiteGraph (Fin n) (Fin n)).edist u v ≤ 2 := by
  let G := completeBipartiteGraph (Fin n) (Fin n)
  let z : Fin n := ⟨0, hn⟩
  rcases u with a | a <;> rcases v with b | b
  · have h₁ : G.Adj (Sum.inl a) (Sum.inr z) := by simp [G]
    have h₂ : G.Adj (Sum.inr z) (Sum.inl b) := by simp [G]
    exact (Walk.cons h₁ h₂.toWalk).edist_le
  · have h : G.Adj (Sum.inl a) (Sum.inr b) := by simp [G]
    exact h.toWalk.edist_le.trans (by simp)
  · have h : G.Adj (Sum.inr a) (Sum.inl b) := by simp [G]
    exact h.toWalk.edist_le.trans (by simp)
  · have h₁ : G.Adj (Sum.inr a) (Sum.inl z) := by simp [G]
    have h₂ : G.Adj (Sum.inl z) (Sum.inr b) := by simp [G]
    exact (Walk.cons h₁ h₂.toWalk).edist_le

private lemma minDegree_completeBipartiteGraph_self (n : ℕ) [NeZero n]
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin n) (Fin n)).minDegree = n := by
  let G := completeBipartiteGraph (Fin n) (Fin n)
  have hreg : G.IsRegularOfDegree n := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    rcases v with a | a
    · have hset : G.neighborFinset (Sum.inl a) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        rcases x with b | b <;> simp [G]
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have hset : G.neighborFinset (Sum.inr a) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x
        rcases x with b | b <;> simp [G]
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact hreg.minDegree_eq

/-- `K_{3,3}` is not `1`-rainbow-connected since it is not complete. -/
theorem not_isKRainbowConnected_completeBipartiteGraph_fin_three_one :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsKRainbowConnected 1 := by
  rw [isKRainbowConnected_one_iff]
  intro htop
  have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inl 1) := by
    rw [htop]
    decide
  simp at hadj

private def completeBipartiteTwoColoring (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk
    (fun u v _ ↦ match u, v with
      | Sum.inl i, Sum.inr j => if i = j then 1 else 0
      | Sum.inr j, Sum.inl i => if i = j then 1 else 0
      | _, _ => 0)
    (by
      intro u v _
      rcases u with i | i <;> rcases v with j | j <;> simp)

private lemma isRainbowConnectedColoring_completeBipartiteTwoColoring (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin n)).IsRainbowConnectedColoring
      (completeBipartiteTwoColoring n) := by
  let G := completeBipartiteGraph (Fin n) (Fin n)
  intro u v huv
  rcases u with a | a <;> rcases v with b | b
  · have hab : a ≠ b := fun h ↦ huv (congrArg Sum.inl h)
    have h₁ : G.Adj (Sum.inl a) (Sum.inr a) := by simp [G]
    have h₂ : G.Adj (Sum.inr a) (Sum.inl b) := by simp [G]
    refine ⟨Walk.cons h₁ h₂.toWalk, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
    change (completeBipartiteTwoColoring n).get (Sum.inl a) (Sum.inr a) h₁ ≠
      (completeBipartiteTwoColoring n).get (Sum.inr a) (Sum.inl b) h₂
    simp [completeBipartiteTwoColoring, EdgeLabeling.get_mk, hab.symm]
  · have h : G.Adj (Sum.inl a) (Sum.inr b) := by simp [G]
    exact ⟨h.toWalk, Walk.isRainbow_toWalk h _⟩
  · have h : G.Adj (Sum.inr a) (Sum.inl b) := by simp [G]
    exact ⟨h.toWalk, Walk.isRainbow_toWalk h _⟩
  · have hab : a ≠ b := fun h ↦ huv (congrArg Sum.inr h)
    have h₁ : G.Adj (Sum.inr a) (Sum.inl a) := by simp [G]
    have h₂ : G.Adj (Sum.inl a) (Sum.inr b) := by simp [G]
    refine ⟨Walk.cons h₁ h₂.toWalk, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
    change (completeBipartiteTwoColoring n).get (Sum.inr a) (Sum.inl a) h₁ ≠
      (completeBipartiteTwoColoring n).get (Sum.inl a) (Sum.inr b) h₂
    simp [completeBipartiteTwoColoring, EdgeLabeling.get_mk, hab]

/-- `K_{3,3}` is `2`-rainbow-connected via an explicit `Fin 2`-edge coloring. -/
theorem isKRainbowConnected_completeBipartiteGraph_fin_three_two :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsKRainbowConnected 2 :=
  ⟨completeBipartiteTwoColoring 3, isRainbowConnectedColoring_completeBipartiteTwoColoring 3⟩

/-- Exact rainbow connection number of `K_{3,3}`:
`(completeBipartiteGraph (Fin 3) (Fin 3)).rainbowConnectionNumber = 2`. -/
theorem rainbowConnectionNumber_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).rainbowConnectionNumber = 2 := by
  rw [show (2 : ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 by rfl, rainbowConnectionNumber_eq_add_one_iff]
  exact ⟨isKRainbowConnected_completeBipartiteGraph_fin_three_two,
    not_isKRainbowConnected_completeBipartiteGraph_fin_three_one⟩

/-- `K_{3,3}` (`completeBipartiteGraph (Fin 3) (Fin 3)`) has diameter at most `2`, minimum degree
`3`, and rainbow connection number `2`. -/
theorem witness_completeBipartiteGraph_fin_three
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    (∀ u v : Fin 3 ⊕ Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).edist u v ≤ 2) ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).minDegree = 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).rainbowConnectionNumber = 2 :=
  ⟨edist_completeBipartiteGraph_le_two (by decide), minDegree_completeBipartiteGraph_self 3,
    rainbowConnectionNumber_completeBipartiteGraph_fin_three⟩

private lemma cycleFive_adj_val_ne_of_fin_two {c : (cycleGraph 5).EdgeLabeling (Fin 2)}
    (hc : (cycleGraph 5).IsRainbowConnectedColoring c) {u m v : Fin 5}
    (huv : u ≠ v) (hnadj : ¬ (cycleGraph 5).Adj u v)
    (huniq : ∀ z : Fin 5, (cycleGraph 5).Adj u z → (cycleGraph 5).Adj z v → z = m)
    (h₁ : (cycleGraph 5).Adj u m) (h₂ : (cycleGraph 5).Adj m v) :
    (c ⟨s(u, m), h₁⟩).val ≠ (c ⟨s(m, v), h₂⟩).val := by
  obtain ⟨w, hw1, hw2, hne⟩ := hc.exists_common_adj_of_fin_two huv hnadj
  obtain rfl := (huniq w hw1 hw2).symm
  exact fun h ↦ hne (Fin.ext h)

/-- `C₅` is not `2`-rainbow-connected: every non-adjacent pair has a unique $2$-edge path, forcing
a proper $2$-coloring of the $5$-cycle of edges. -/
theorem not_isKRainbowConnected_cycleGraph_five_two : ¬ (cycleGraph 5).IsKRainbowConnected 2 := by
  rintro ⟨c, hc⟩
  have h01 : (cycleGraph 5).Adj 0 1 := by decide
  have h12 : (cycleGraph 5).Adj 1 2 := by decide
  have h23 : (cycleGraph 5).Adj 2 3 := by decide
  have h34 : (cycleGraph 5).Adj 3 4 := by decide
  have h40 : (cycleGraph 5).Adj 4 0 := by decide
  have v01 := cycleFive_adj_val_ne_of_fin_two hc (u := 0) (m := 1) (v := 2)
    (by decide) (by decide) (by decide) h01 h12
  have v12 := cycleFive_adj_val_ne_of_fin_two hc (u := 1) (m := 2) (v := 3)
    (by decide) (by decide) (by decide) h12 h23
  have v23 := cycleFive_adj_val_ne_of_fin_two hc (u := 2) (m := 3) (v := 4)
    (by decide) (by decide) (by decide) h23 h34
  have v34 := cycleFive_adj_val_ne_of_fin_two hc (u := 3) (m := 4) (v := 0)
    (by decide) (by decide) (by decide) h34 h40
  have v40 := cycleFive_adj_val_ne_of_fin_two hc (u := 4) (m := 0) (v := 1)
    (by decide) (by decide) (by decide) h40 h01
  omega

private def cycleFiveSym2Coloring : Sym2 (Fin 5) → Fin 3 :=
  Sym2.lift
    ⟨fun i j ↦
      let m := min i.val j.val
      let M := max i.val j.val
      if m = 0 ∧ M = 4 then 1 else ⟨m % 3, by omega⟩,
      by
        intro i j
        simp [min_comm, max_comm]⟩

/-- `C₅` is `3`-rainbow-connected via an explicit `Fin 3`-edge coloring. -/
theorem isKRainbowConnected_cycleGraph_five_three : (cycleGraph 5).IsKRainbowConnected 3 := by
  rw [isKRainbowConnected_iff_exists_sym2 (by decide)]
  refine ⟨cycleFiveSym2Coloring, fun u v huv ↦ ?_⟩
  by_cases hadj : (cycleGraph 5).Adj u v
  · exact ⟨hadj.toWalk, Walk.isRainbow_toWalk hadj _⟩
  have h2 : ∃ w : Fin 5, ∃ h₁ : (cycleGraph 5).Adj u w, ∃ h₂ : (cycleGraph 5).Adj w v,
      cycleFiveSym2Coloring s(u, w) ≠ cycleFiveSym2Coloring s(w, v) := by
    revert u v huv hadj
    decide
  obtain ⟨w, h₁, h₂, hne⟩ := h2
  exact ⟨Walk.cons h₁ h₂.toWalk, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr (by simpa using hne)⟩

/-- Exact rainbow connection number of `C₅`: `(cycleGraph 5).rainbowConnectionNumber = 3`. -/
theorem rainbowConnectionNumber_cycleGraph_five : (cycleGraph 5).rainbowConnectionNumber = 3 := by
  rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl, rainbowConnectionNumber_eq_add_one_iff]
  exact ⟨isKRainbowConnected_cycleGraph_five_three, not_isKRainbowConnected_cycleGraph_five_two⟩

/-- `C₅` (`cycleGraph 5`) has diameter at most `2`, minimum degree `2`, and rainbow connection
number `3`. -/
theorem witness_cycleGraph_five :
    (∀ u v : Fin 5, (cycleGraph 5).edist u v ≤ 2) ∧
      (cycleGraph 5).minDegree = 2 ∧
      (cycleGraph 5).rainbowConnectionNumber = 3 := by
  refine ⟨fun u v ↦ ?_, ?_, rainbowConnectionNumber_cycleGraph_five⟩
  · have hwalk : u = v ∨ (cycleGraph 5).Adj u v ∨
        ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj w v := by
      fin_cases u <;> fin_cases v <;> decide
    rcases hwalk with rfl | hadj | ⟨w, h₁, h₂⟩
    · simp
    · exact hadj.toWalk.edist_le.trans (by simp)
    · exact (Walk.cons h₁ h₂.toWalk).edist_le
  · have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
    exact hreg.minDegree_eq

/-- Intended-domain witness for `isKRainbowConnected_two_of_minDegree_ge_half_add_log`: `K₈`
satisfies `8 / 2 + log₂ 8 ≤ (⊤ : SimpleGraph (Fin 8)).minDegree` and is `2`-rainbow-connected. -/
theorem exists_nontrivial_minDegree_half_add_log_witness :
    Nontrivial (Fin 8) ∧
      (Fintype.card (Fin 8) : ℝ) / 2 + Real.logb 2 (Fintype.card (Fin 8)) ≤
        ((⊤ : SimpleGraph (Fin 8)).minDegree : ℝ) ∧
      (⊤ : SimpleGraph (Fin 8)).IsKRainbowConnected 2 := by
  have hlog : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  have hdeg : (Fintype.card (Fin 8) : ℝ) / 2 + Real.logb 2 (Fintype.card (Fin 8)) ≤
      ((⊤ : SimpleGraph (Fin 8)).minDegree : ℝ) := by
    simp only [Fintype.card_fin, minDegree_top]
    norm_num [hlog]
  exact ⟨inferInstance, hdeg, isKRainbowConnected_two_of_minDegree_ge_half_add_log _ hdeg⟩

/-- Intended-domain witness for `isKRainbowConnected_three_of_edist_le_two_of_minDegree_ge_log`:
the non-complete graph `K_{256, 256}` has diameter at most `2`, satisfies
`20 * log₂ 512 ≤ minDegree`, and is `3`-rainbow-connected. -/
theorem exists_nontrivial_edist_two_minDegree_twenty_log_witness :
    let G := completeBipartiteGraph (Fin 256) (Fin 256)
    ∃ (_ : DecidableRel G.Adj),
      Nontrivial (Fin 256 ⊕ Fin 256) ∧ G ≠ ⊤ ∧
        (∀ u v, G.edist u v ≤ 2) ∧
        20 * Real.logb 2 (Fintype.card (Fin 256 ⊕ Fin 256)) ≤ (G.minDegree : ℝ) ∧
        G.IsKRainbowConnected 3 := by
  intro G
  let inst : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))
  have hne_top : G ≠ ⊤ := by
    intro htop
    have hadj : G.Adj (Sum.inl 0) (Sum.inl 1) := by
      rw [htop]
      simp
    simp [G] at hadj
  have hedist : ∀ u v, G.edist u v ≤ 2 := edist_completeBipartiteGraph_le_two (by decide)
  have hlog : Real.logb 2 (512 : ℝ) = 9 := by
    rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, ← Real.rpow_natCast,
      Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  have hdeg : 20 * Real.logb 2 (Fintype.card (Fin 256 ⊕ Fin 256)) ≤ (G.minDegree : ℝ) := by
    have hcard : Fintype.card (Fin 256 ⊕ Fin 256) = 512 := by simp
    have hm : G.minDegree = 256 := @minDegree_completeBipartiteGraph_self 256 ⟨by decide⟩ inst
    rw [hcard, hm]
    norm_num [hlog]
  exact ⟨inst, inferInstance, hne_top, hedist, hdeg,
    @isKRainbowConnected_three_of_edist_le_two_of_minDegree_ge_twenty_log
      (Fin 256 ⊕ Fin 256) inferInstance G inst hedist hdeg⟩

end Witnesses

end SimpleGraph
