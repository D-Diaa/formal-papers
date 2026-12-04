module

public import PaperLib.Combinatorics.ExpanderRouting.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Residual Escape Flows and Short Vertex-Disjoint Hub Paths on Edge Expanders

This module proves the deterministic **Short-Path Residual Escape Lemma**
(`SimpleGraph.IsEdgeExpander.exists_short_escape_paths`) on general-degree finite
`β`-edge-expanders (`0 < β`, `2 ≤ Fintype.card V`) from standard Lean axioms:

- For any vertex subset `B₀ : Finset V` satisfying `4 * #B₀ ≤ Fintype.card V`, forward residual
  breadth-first balls around any unsaturated source in an integral flow of arc capacity
  `c₀ = ⌈4 / β⌉₊` expand by a factor of at least `1 + β / (4 * G.maxDegree)` per step while their
  cardinality is at most `Fintype.card V / 2`, exceeding `Fintype.card V / 2` within
  `R = ⌈16 * G.maxDegree * log |V| / β⌉₊` hops and therefore intersecting any target set in `B₀ᶜ`
  of size `< #B₀`'s complement.
- Minimizing total flow weight `∑ x, ∑ y, f x y` among integral escape flows of capacity `⌈4 / β⌉₊`
  eliminates antiparallel arcs and directed positive-flow cycles, decomposing the minimum-weight
  flow into `#B₀` simple paths `E : ∀ b : B₀, G.Path b.1 (hub b)` to distinct hubs `hub b ∉ B₀`
  with hop length at most `⌈16 * G.maxDegree * log |V| / β⌉₊` and undirected edge congestion at
  most `⌈4 / β⌉₊`.

## Main declarations

- **Residual escape routing**:
  `SimpleGraph.IsEdgeExpander.exists_short_escape_paths`.
-/

public section

open Finset
open scoped BigOperators

namespace SimpleGraph

/-! ### Residual Breadth-First Expansion and Short Integral Escape Paths -/

section ResidualEscape

private def IsEscapeFlow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S_src T : Finset V) (c₀ : ℕ) (f : V → V → ℕ) : Prop :=
  (∀ x y : V, f x y ≠ 0 → G.Adj x y) ∧
  (∀ x y : V, f x y ≤ c₀) ∧
  Disjoint S_src T ∧
  ∀ v : V, (∑ y : V, (f v y : ℤ)) - (∑ x : V, (f x v : ℤ)) =
    (if v ∈ S_src then 1 else 0) - (if v ∈ T then 1 else 0)

private def flowWeight {V : Type*} [Fintype V] (f : V → V → ℕ) : ℕ :=
  ∑ x : V, ∑ y : V, f x y

private lemma card_eq_of_isEscapeFlow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S_src T : Finset V} {c₀ : ℕ} {f : V → V → ℕ}
    (hf : IsEscapeFlow G S_src T c₀ f) :
    #T = #S_src := by
  have hsum : ∑ v : V, ((∑ y : V, (f v y : ℤ)) - (∑ x : V, (f x v : ℤ))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun v x ↦ (f x v : ℤ)), sub_self]
  have hrhs : ∑ v : V, ((if v ∈ S_src then (1 : ℤ) else 0) - (if v ∈ T then 1 else 0)) =
      (#S_src : ℤ) - (#T : ℤ) := by
    rw [Finset.sum_sub_distrib]
    simp
  have heq : ∑ v : V, ((∑ y : V, (f v y : ℤ)) - (∑ x : V, (f x v : ℤ))) =
      ∑ v : V, ((if v ∈ S_src then (1 : ℤ) else 0) - (if v ∈ T then 1 else 0)) :=
    Finset.sum_congr rfl fun v _ ↦ hf.2.2.2 v
  rw [hsum, hrhs] at heq
  omega

private def resAdj {V : Type*} (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ (0 < f y x ∨ f x y < c₀)

private noncomputable def resStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (S : Finset V) : Finset V :=
  by
    classical
    exact S ∪ univ.filter fun y : V ↦ ∃ x ∈ S, resAdj G c₀ f x y

private noncomputable def resBall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x₀ : V) : ℕ → Finset V
  | 0 => {x₀}
  | t + 1 => resStep G c₀ f (resBall G c₀ f x₀ t)

private lemma subset_resStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (S : Finset V) :
    S ⊆ resStep G c₀ f S := by
  classical
  dsimp only [resStep]
  exact Finset.subset_union_left

private lemma resBall_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x₀ : V) {a b : ℕ} (hab : a ≤ b) :
    resBall G c₀ f x₀ a ⊆ resBall G c₀ f x₀ b := by
  induction hab with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans (subset_resStep G c₀ f _)

private lemma mem_resBall_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x₀ y : V) :
    y ∈ resBall G c₀ f x₀ 0 ↔ y = x₀ := by
  simp [resBall]

private lemma self_mem_resBall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x₀ : V) (t : ℕ) :
    x₀ ∈ resBall G c₀ f x₀ t :=
  resBall_mono G c₀ f x₀ (Nat.zero_le t) (by simp [resBall])

private lemma exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have habs : |x / 2| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hquad := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
  nlinarith

private lemma card_resStep_ge_of_le_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V)
    {S_src T : Finset V} {c₀ : ℕ} (hc₀ : 4 / β ≤ (c₀ : ℝ)) {f : V → V → ℕ}
    (hf : IsEscapeFlow G S_src T c₀ f)
    {S : Finset V} (hS_pos : 0 < #S) (hS_half : 2 * #S ≤ Fintype.card V) :
    (1 + β / (4 * (G.maxDegree : ℝ))) * (#S : ℝ) ≤ (#(resStep G c₀ f S) : ℝ) := by
  classical
  let N : Finset V := (univ \ S).filter fun y : V ↦ ∃ x ∈ S, resAdj G c₀ f x y
  have hdisj : Disjoint S N :=
    Finset.disjoint_left.mpr fun x hxS hxN ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxN).1).2 hxS
  have hres_eq : resStep G c₀ f S = S ∪ N := by
    ext y
    simp only [resStep, N, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    by_cases hy : y ∈ S <;> simp [hy]
  have hcard_union : #(resStep G c₀ f S) = #S + #N := by
    rw [hres_eq, Finset.card_union_of_disjoint hdisj]
  have hdiv_le : (∑ x ∈ S, ((∑ y : V, (f x y : ℤ)) - (∑ y : V, (f y x : ℤ)))) ≤ (#S : ℤ) := by
    calc
      ∑ x ∈ S, ((∑ y : V, (f x y : ℤ)) - (∑ y : V, (f y x : ℤ)))
        = ∑ x ∈ S, ((if x ∈ S_src then (1 : ℤ) else 0) - (if x ∈ T then 1 else 0)) :=
          Finset.sum_congr rfl fun x _ ↦ hf.2.2.2 x
      _ ≤ ∑ _x ∈ S, (1 : ℤ) := Finset.sum_le_sum fun x _ ↦ by split_ifs <;> omega
      _ = (#S : ℤ) := by simp
  have hcancel_S : (∑ x ∈ S, ((∑ y : V, (f x y : ℤ)) - (∑ y : V, (f y x : ℤ)))) =
      (∑ x ∈ S, ∑ y ∈ Sᶜ, (f x y : ℤ)) - (∑ x ∈ S, ∑ y ∈ Sᶜ, (f y x : ℤ)) := by
    have hsplit1 : ∀ x : V, (∑ y : V, (f x y : ℤ)) =
        (∑ y ∈ S, (f x y : ℤ)) + ∑ y ∈ Sᶜ, (f x y : ℤ) := fun x ↦
      (Finset.sum_add_sum_compl S (fun y ↦ (f x y : ℤ))).symm
    have hsplit2 : ∀ x : V, (∑ y : V, (f y x : ℤ)) =
        (∑ y ∈ S, (f y x : ℤ)) + ∑ y ∈ Sᶜ, (f y x : ℤ) := fun x ↦
      (Finset.sum_add_sum_compl S (fun y ↦ (f y x : ℤ))).symm
    simp_rw [hsplit1, hsplit2]
    have hin : ∑ x ∈ S, ∑ y ∈ S, (f y x : ℤ) = ∑ x ∈ S, ∑ y ∈ S, (f x y : ℤ) := Finset.sum_comm
    linarith [Finset.sum_add_distrib (s := S) (f := fun x ↦ ∑ y ∈ S, (f x y : ℤ))
      (g := fun x ↦ ∑ y ∈ Sᶜ, (f x y : ℤ)),
      Finset.sum_add_distrib (s := S) (f := fun x ↦ ∑ y ∈ S, (f y x : ℤ))
      (g := fun x ↦ ∑ y ∈ Sᶜ, (f y x : ℤ)),
      Finset.sum_sub_distrib (s := S)
      (f := fun x ↦ (∑ y ∈ S, (f x y : ℤ)) + ∑ y ∈ Sᶜ, (f x y : ℤ))
      (g := fun x ↦ (∑ y ∈ S, (f y x : ℤ)) + ∑ y ∈ Sᶜ, (f y x : ℤ))]
  let P_all : Finset (V × V) := (S ×ˢ Sᶜ).filter fun p ↦ G.Adj p.1 p.2
  let P_open : Finset (V × V) := P_all.filter fun p ↦ p.2 ∈ N
  let P_blk : Finset (V × V) := P_all.filter fun p ↦ p.2 ∉ N
  have hP_card_add : #P_open + #P_blk = #P_all := Finset.card_filter_add_card_filter_not _
  have hP_all_card : #P_all = #(G.edgeBoundaryFinset S) := by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
    have hbij : #P_all = ∑ x ∈ S, #(G.neighborFinset x \ S) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
        cases h; rfl) ?_
      · rintro ⟨x, y⟩ hp
        simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
        simp only [Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset]
        exact ⟨hp.1.1, hp.2, hp.1.2⟩
      · rintro ⟨x, y⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset] at hp
        refine ⟨(x, y), ?_, rfl⟩
        simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
        exact ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩
    exact hbij
  have hblk_prop : ∀ p ∈ P_blk, f p.1 p.2 = c₀ ∧ f p.2 p.1 = 0 := fun ⟨x, y⟩ hp ↦ by
    simp only [P_blk, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    have hnres : ¬ resAdj G c₀ f x y := fun hr ↦
      hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hp.1.1.2⟩, x, hp.1.1.1,
        hr⟩)
    simp only [resAdj, hp.1.2, true_and, not_or, not_lt, Nat.le_zero] at hnres
    exact ⟨le_antisymm (hf.2.1 x y) hnres.2, hnres.1⟩
  have hout_ge : c₀ * #P_blk ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, f x y := by
    rw [← Finset.sum_product']
    calc
      c₀ * #P_blk = ∑ p ∈ P_blk, f p.1 p.2 := by
        rw [Finset.sum_congr rfl fun p hp ↦ (hblk_prop p hp).1, Finset.sum_const, smul_eq_mul,
          mul_comm]
      _ ≤ ∑ p ∈ S ×ˢ Sᶜ, f p.1 p.2 :=
        Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hin_le : ∑ x ∈ S, ∑ y ∈ Sᶜ, f y x ≤ c₀ * #P_open := by
    rw [← Finset.sum_product']
    have hzero_out : ∀ p ∈ (S ×ˢ Sᶜ) \ P_open, f p.2 p.1 = 0 := fun ⟨x, y⟩ hp ↦ by
      rw [Finset.mem_sdiff] at hp
      by_cases hadj : G.Adj x y
      · have hblk : (x, y) ∈ P_blk := by
          simp only [P_blk, P_all, Finset.mem_filter]
          exact ⟨⟨hp.1, hadj⟩, fun hyN ↦ hp.2 (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hp.1, hadj⟩, hyN⟩)⟩
        exact (hblk_prop (x, y) hblk).2
      · by_contra hne
        exact hadj (hf.1 y x hne).symm
    have hsub : P_open ⊆ S ×ˢ Sᶜ := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero hzero_out, zero_add]
    calc
      ∑ p ∈ P_open, f p.2 p.1 ≤ ∑ _p ∈ P_open, c₀ := Finset.sum_le_sum fun p _ ↦ hf.2.1 p.2 p.1
      _ = c₀ * #P_open := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hflow_ineq : c₀ * #(G.edgeBoundaryFinset S) ≤ #S + 2 * c₀ * #P_open := by
    have h1 : (c₀ : ℤ) * (#P_blk : ℤ) - (c₀ : ℤ) * (#P_open : ℤ) ≤ (#S : ℤ) := by
      have ho : (c₀ * #P_blk : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (f x y : ℤ) := by exact_mod_cast hout_ge
      have hi : ∑ x ∈ S, ∑ y ∈ Sᶜ, (f y x : ℤ) ≤ (c₀ * #P_open : ℤ) := by exact_mod_cast hin_le
      linarith [hdiv_le, hcancel_S]
    have hbd : (#P_open : ℤ) + (#P_blk : ℤ) = (#(G.edgeBoundaryFinset S) : ℤ) := by
      exact_mod_cast hP_card_add.trans hP_all_card
    have hgoal : (c₀ : ℤ) * (#(G.edgeBoundaryFinset S) : ℤ) ≤
        (#S : ℤ) + 2 * (c₀ : ℤ) * (#P_open : ℤ) := by nlinarith
    exact_mod_cast hgoal
  have hopen_le_deg : #P_open ≤ G.maxDegree * #N := by
    have hfib : #P_open ≤ ∑ y ∈ N, #(G.neighborFinset y) := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.2, p.1⟩) (fun ⟨x, y⟩ hp ↦ ?_)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      obtain ⟨hp_all, hyN⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨_, hadj⟩ := Finset.mem_filter.mp hp_all
      exact Finset.mem_coe.mpr
        (Finset.mem_sigma.mpr ⟨hyN, (G.mem_neighborFinset y x).mpr hadj.symm⟩)
    refine hfib.trans ?_
    calc
      ∑ y ∈ N, #(G.neighborFinset y) = ∑ y ∈ N, G.degree y :=
        Finset.sum_congr rfl fun y _ ↦ G.card_neighborFinset_eq_degree y
      _ ≤ ∑ _y ∈ N, G.maxDegree := Finset.sum_le_sum fun y _ ↦ G.degree_le_maxDegree y
      _ = G.maxDegree * #N := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hΔ_ge : β ≤ (G.maxDegree : ℝ) := hexp.le_maxDegree hn
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := hβ.trans_le hΔ_ge
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := (div_pos (by norm_num) hβ).trans_le hc₀
  have hc₀β : 4 ≤ (c₀ : ℝ) * β := (div_le_iff₀ hβ).mp hc₀
  have hexp_S : β * (#S : ℝ) ≤ (#(G.edgeBoundaryFinset S) : ℝ) :=
    (isEdgeExpander_iff.mp hexp) S hS_pos hS_half
  have hflow_real : (c₀ : ℝ) * (#(G.edgeBoundaryFinset S) : ℝ) ≤
      (#S : ℝ) + 2 * (c₀ : ℝ) * (#P_open : ℝ) := by exact_mod_cast hflow_ineq
  have hopen_real : (β / 4) * (#S : ℝ) ≤ (#P_open : ℝ) := by
    have hmul : (c₀ : ℝ) * (β * (#S : ℝ)) ≤ (#S : ℝ) + 2 * (c₀ : ℝ) * (#P_open : ℝ) :=
      (mul_le_mul_of_nonneg_left hexp_S hc₀_pos.le).trans hflow_real
    have h3 : ((c₀ : ℝ) * β / 2) * (#S : ℝ) ≤ 2 * (c₀ : ℝ) * (#P_open : ℝ) := by
      have hS_nn : (0 : ℝ) ≤ (#S : ℝ) := Nat.cast_nonneg _
      nlinarith
    nlinarith
  have hN_real : (β / (4 * (G.maxDegree : ℝ))) * (#S : ℝ) ≤ (#N : ℝ) := by
    have hdeg_real : (#P_open : ℝ) ≤ (G.maxDegree : ℝ) * (#N : ℝ) := by exact_mod_cast hopen_le_deg
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [hcard_union, Nat.cast_add]
  linarith

private lemma two_mul_card_resBall_gt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V)
    {S_src T : Finset V} {c₀ : ℕ} (hc₀ : 4 / β ≤ (c₀ : ℝ)) {f : V → V → ℕ}
    (hf : IsEscapeFlow G S_src T c₀ f) (x₀ : V) :
    let R : ℕ := ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊
    Fintype.card V < 2 * #(resBall G c₀ f x₀ R) := by
  intro R
  by_contra hle
  push Not at hle
  have hΔ_ge : β ≤ (G.maxDegree : ℝ) := hexp.le_maxDegree hn
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := hβ.trans_le hΔ_ge
  let x : ℝ := β / (4 * (G.maxDegree : ℝ))
  have hx0 : 0 < x := div_pos hβ (by positivity)
  have hx1 : x ≤ 1 := by
    dsimp only [x]
    rw [div_le_one (by positivity)]
    linarith
  have hind : ∀ t ≤ R, (1 + x) ^ t ≤ (#(resBall G c₀ f x₀ t) : ℝ) := by
    intro t ht
    induction t with
    | zero => simp [resBall]
    | succ k ih =>
      have hkR : k ≤ R := Nat.le_of_succ_le ht
      have hsub := resBall_mono G c₀ f x₀ hkR
      have hk_half : 2 * #(resBall G c₀ f x₀ k) ≤ Fintype.card V :=
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hle
      have hk_pos : 0 < #(resBall G c₀ f x₀ k) :=
        Finset.card_pos.mpr ⟨x₀, self_mem_resBall G c₀ f x₀ k⟩
      have hstep := card_resStep_ge_of_le_half hexp hβ hn hc₀ hf hk_pos hk_half
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih hkR) (by linarith)).trans hstep
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn2 : (2 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hlog_pos : 0 < Real.log nR := Real.log_pos (by linarith)
  have hR_ge : 16 * (G.maxDegree : ℝ) * Real.log nR / β ≤ (R : ℝ) :=
    Nat.le_ceil _
  have hprod_ge : 2 * Real.log nR ≤ (R : ℝ) * (x / 2) := by
    have h1 : (16 * (G.maxDegree : ℝ) * Real.log nR / β) * (x / 2) = 2 * Real.log nR := by
      dsimp only [x]
      field_simp [hβ.ne', hΔ_pos.ne']
      ring
    nlinarith [mul_le_mul_of_nonneg_right hR_ge (show 0 ≤ x / 2 by linarith)]
  have hexp_pow : nR ^ 2 ≤ (1 + x) ^ R := by
    calc
      nR ^ 2 = Real.exp (2 * Real.log nR) := by
        rw [two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
      _ ≤ Real.exp ((R : ℝ) * (x / 2)) := Real.exp_le_exp.mpr hprod_ge
      _ = (Real.exp (x / 2)) ^ R := by rw [← Real.exp_nat_mul]
      _ ≤ (1 + x) ^ R := pow_le_pow_left₀ (Real.exp_pos _).le (exp_half_le_one_add hx0.le hx1) R
  have hcard_le : (#(resBall G c₀ f x₀ R) : ℝ) ≤ nR := by
    dsimp only [nR]
    exact_mod_cast Finset.card_le_univ _
  have hcomb : nR ^ 2 ≤ nR := hexp_pow.trans ((hind R le_rfl).trans hcard_le)
  nlinarith

private def augArc {V : Type*} [DecidableEq V]
    (f : V → V → ℕ) (u v : V) : V → V → ℕ :=
  fun x y ↦
    if 0 < f v u then
      if x = v ∧ y = u then f v u - 1 else f x y
    else
      if x = u ∧ y = v then f u v + 1 else f x y

private lemma augArc_apply_of_sym2_ne {V : Type*} [DecidableEq V]
    (f : V → V → ℕ) {u v x y : V} (hne : s(x, y) ≠ s(u, v)) :
    augArc f u v x y = f x y := by
  have h1 : ¬ (x = v ∧ y = u) := fun ⟨rfl, rfl⟩ ↦ hne Sym2.eq_swap
  have h2 : ¬ (x = u ∧ y = v) := fun ⟨rfl, rfl⟩ ↦ hne rfl
  simp [augArc, h1, h2]

private lemma resAdj_augArc_iff_of_sym2_ne {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) {u v a b : V} (hne : s(a, b) ≠ s(u, v)) :
    resAdj G c₀ (augArc f u v) a b ↔ resAdj G c₀ f a b := by
  have hne' : s(b, a) ≠ s(u, v) := by rwa [Sym2.eq_swap]
  simp only [resAdj, augArc_apply_of_sym2_ne f hne, augArc_apply_of_sym2_ne f hne']

private lemma sum_sum_ite_and_eq_one {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    (∑ x : V, ∑ y : V, if x = u ∧ y = v then 1 else 0) = 1 := by
  have hinner : ∀ x : V, (∑ y : V, if x = u ∧ y = v then 1 else 0) = if x = u then 1 else 0 :=
    fun x ↦ by by_cases hxu : x = u <;> simp [hxu]
  simp [hinner]

private lemma augArc_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c₀ : ℕ} {f : V → V → ℕ} {u v : V}
    (hf_adj : ∀ x y, f x y ≠ 0 → G.Adj x y) (hf_cap : ∀ x y, f x y ≤ c₀)
    (hres : resAdj G c₀ f u v) :
    (∀ x y, augArc f u v x y ≠ 0 → G.Adj x y) ∧
    (∀ x y, augArc f u v x y ≤ c₀) ∧
    flowWeight (augArc f u v) ≤ flowWeight f + 1 ∧
    ∀ w : V, (∑ y : V, (augArc f u v w y : ℤ)) - (∑ x : V, (augArc f u v x w : ℤ)) =
      ((∑ y : V, (f w y : ℤ)) - (∑ x : V, (f x w : ℤ))) +
        (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
  obtain ⟨huv_adj, hdisp⟩ := hres
  by_cases hvu_pos : 0 < f v u
  · refine ⟨fun x y hne ↦ ?_, fun x y ↦ ?_, ?_, fun w ↦ ?_⟩
    · simp only [augArc, hvu_pos, ↓reduceIte] at hne
      split_ifs at hne with hxy
      · exact hxy.1 ▸ hxy.2 ▸ huv_adj.symm
      · exact hf_adj x y hne
    · simp only [augArc, hvu_pos, ↓reduceIte]
      split_ifs with hxy
      · exact (Nat.sub_le _ _).trans (hf_cap v u)
      · exact hf_cap x y
    · dsimp only [flowWeight]
      refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_).trans
        (Nat.le_succ _)
      simp only [augArc, hvu_pos, ↓reduceIte]
      split_ifs with hxy
      · obtain ⟨rfl, rfl⟩ := hxy; omega
      · exact le_rfl
    · have hout : (∑ y : V, (augArc f u v w y : ℤ)) =
          (∑ y : V, (f w y : ℤ)) - (if w = v then 1 else 0) := by
        have hterm : ∀ y : V, (augArc f u v w y : ℤ) =
            (f w y : ℤ) - (if w = v ∧ y = u then 1 else 0) := fun y ↦ by
          simp only [augArc, hvu_pos, ↓reduceIte]
          split_ifs with hwy
          · obtain ⟨rfl, rfl⟩ := hwy
            omega
          · simp
        simp_rw [hterm, Finset.sum_sub_distrib]
        congr 1
        by_cases hwv : w = v <;> simp [hwv]
      have hin : (∑ x : V, (augArc f u v x w : ℤ)) =
          (∑ x : V, (f x w : ℤ)) - (if w = u then 1 else 0) := by
        have hterm : ∀ x : V, (augArc f u v x w : ℤ) =
            (f x w : ℤ) - (if x = v ∧ w = u then 1 else 0) := fun x ↦ by
          simp only [augArc, hvu_pos, ↓reduceIte]
          split_ifs with hxw
          · obtain ⟨rfl, rfl⟩ := hxw
            omega
          · simp
        simp_rw [hterm, Finset.sum_sub_distrib]
        congr 1
        by_cases hwu : w = u <;> simp [hwu]
      rw [hout, hin]
      ring
  · have huv_lt : f u v < c₀ := hdisp.resolve_left hvu_pos
    refine ⟨fun x y hne ↦ ?_, fun x y ↦ ?_, ?_, fun w ↦ ?_⟩
    · simp only [augArc, hvu_pos, ↓reduceIte] at hne
      split_ifs at hne with hxy
      · exact hxy.1 ▸ hxy.2 ▸ huv_adj
      · exact hf_adj x y hne
    · simp only [augArc, hvu_pos, ↓reduceIte]
      split_ifs with hxy
      · omega
      · exact hf_cap x y
    · have hterm : ∀ x y : V, augArc f u v x y =
          f x y + (if x = u ∧ y = v then 1 else 0) := fun x y ↦ by
        simp only [augArc, hvu_pos, ↓reduceIte]
        split_ifs with hxy
        · obtain ⟨rfl, rfl⟩ := hxy; rfl
        · omega
      have hsum_eq : flowWeight (augArc f u v) = flowWeight f + 1 := by
        dsimp only [flowWeight]
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [sum_sum_ite_and_eq_one u v]
      omega
    · have hout : (∑ y : V, (augArc f u v w y : ℤ)) =
          (∑ y : V, (f w y : ℤ)) + (if w = u then 1 else 0) := by
        have hterm : ∀ y : V, (augArc f u v w y : ℤ) =
            (f w y : ℤ) + (if w = u ∧ y = v then 1 else 0) := fun y ↦ by
          simp only [augArc, hvu_pos, ↓reduceIte]
          split_ifs with hwy
          · obtain ⟨rfl, rfl⟩ := hwy; push_cast; rfl
          · simp
        simp_rw [hterm, Finset.sum_add_distrib]; congr 1
        by_cases hwu : w = u <;> simp [hwu]
      have hin : (∑ x : V, (augArc f u v x w : ℤ)) =
          (∑ x : V, (f x w : ℤ)) + (if w = v then 1 else 0) := by
        have hterm : ∀ x : V, (augArc f u v x w : ℤ) =
            (f x w : ℤ) + (if x = u ∧ w = v then 1 else 0) := fun x ↦ by
          simp only [augArc, hvu_pos, ↓reduceIte]
          split_ifs with hxw
          · obtain ⟨rfl, rfl⟩ := hxw; push_cast; rfl
          · simp
        simp_rw [hterm, Finset.sum_add_distrib]; congr 1
        by_cases hwv : w = v <;> simp [hwv]
      rw [hout, hin]; ring

private def augChain {V : Type*} [DecidableEq V] (f : V → V → ℕ) : List V → (V → V → ℕ)
  | [] => f
  | [_] => f
  | u :: v :: rest => augChain (augArc f u v) (v :: rest)

private lemma chain_sym2_ne_of_notMem {V : Type*} {u v : V} {L : List V}
    (hnotMem : u ∉ L) {a b : V} (ha : a ∈ L) (hb : b ∈ L) :
    s(a, b) ≠ s(u, v) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact hnotMem ha
  · exact hnotMem hb

private lemma isChain_imp_of_mem {α : Type*} {R S : α → α → Prop} :
    ∀ {L : List α}, L.IsChain R → (∀ x ∈ L, ∀ y ∈ L, R x y → S x y) → L.IsChain S
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: rs, hc, himp => by
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hc
    exact List.isChain_cons_cons.mpr
      ⟨himp a (List.mem_cons_self) b (List.mem_cons_of_mem a List.mem_cons_self) hab,
        isChain_imp_of_mem hrest fun x hx y hy ↦
          himp x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩

private lemma augChain_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c₀ : ℕ} :
    ∀ (L : List V) (f : V → V → ℕ) (u z : V),
      L ≠ [] → L.head? = some u → L.getLast? = some z →
      L.Nodup → L.IsChain (resAdj G c₀ f) →
      (∀ x y, f x y ≠ 0 → G.Adj x y) → (∀ x y, f x y ≤ c₀) →
      (∀ x y, augChain f L x y ≠ 0 → G.Adj x y) ∧
      (∀ x y, augChain f L x y ≤ c₀) ∧
      flowWeight (augChain f L) ≤ flowWeight f + (L.length - 1) ∧
      ∀ w : V, (∑ y : V, (augChain f L w y : ℤ)) - (∑ x : V, (augChain f L x w : ℤ)) =
        ((∑ y : V, (f w y : ℤ)) - (∑ x : V, (f x w : ℤ))) +
          (if w = u then 1 else 0) - (if w = z then 1 else 0)
  | [], _, _, _, hne, _, _, _, _, _, _ => (hne rfl).elim
  | [a], f, u, z, _, hhead, hlast, _, _, hf_adj, hf_cap => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    refine ⟨hf_adj, hf_cap, by simp [augChain], fun w ↦ by simp [augChain]⟩
  | a :: b :: rest, f, u, z, _, hhead, hlast, hnodup, hchain, hf_adj, hf_cap => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlast' : (b :: rest).getLast? = some z := by simpa using hlast
    obtain ⟨ha_notMem, hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨hadj1, hcap1, hw1, hdiv1⟩ := augArc_props hf_adj hf_cap hab
    have hchain_aug : (b :: rest).IsChain (resAdj G c₀ (augArc f a b)) :=
      isChain_imp_of_mem hchain' fun x hx y hy hres ↦
        (resAdj_augArc_iff_of_sym2_ne G c₀ f
          (chain_sym2_ne_of_notMem ha_notMem hx hy)).mpr hres
    obtain ⟨hadj2, hcap2, hw2, hdiv2⟩ := augChain_props (b :: rest) (augArc f a b) b z
      (List.cons_ne_nil b rest) rfl hlast' hnodup' hchain_aug hadj1 hcap1
    refine ⟨hadj2, hcap2, ?_, fun w ↦ ?_⟩
    · dsimp only [augChain]
      simp only [List.length_cons, Nat.add_sub_cancel] at hw2 ⊢
      omega
    · dsimp only [augChain]
      rw [hdiv2 w, hdiv1 w]
      ring

private lemma exists_nodup_resChain_of_mem_resBall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x₀ : V) :
    ∀ {t : ℕ} {z : V}, z ∈ resBall G c₀ f x₀ t →
      ∃ L : List V, L ≠ [] ∧ L.head? = some x₀ ∧ L.getLast? = some z ∧
        L.Nodup ∧ L.IsChain (resAdj G c₀ f) ∧ L.length - 1 ≤ t := by
  classical
  intro t z hz
  let h_ex : ∃ s : ℕ, z ∈ resBall G c₀ f x₀ s := ⟨t, hz⟩
  let s₀ := Nat.find h_ex
  have hs₀_le : s₀ ≤ t := Nat.find_min' h_ex hz
  have hs₀_mem : z ∈ resBall G c₀ f x₀ s₀ := Nat.find_spec h_ex
  have hs₀_min : ∀ r < s₀, z ∉ resBall G c₀ f x₀ r := fun r hr ↦ Nat.find_min h_ex hr
  suffices ∀ (k : ℕ) (y : V), y ∈ resBall G c₀ f x₀ k →
      (∀ r < k, y ∉ resBall G c₀ f x₀ r) →
      ∃ L : List V, L ≠ [] ∧ L.head? = some x₀ ∧ L.getLast? = some y ∧
        L.Nodup ∧ L.IsChain (resAdj G c₀ f) ∧ L.length = k + 1 ∧
        ∀ w ∈ L, w ∈ resBall G c₀ f x₀ k by
    obtain ⟨L, h1, h2, h3, h4, h5, hlen, -⟩ := this s₀ z hs₀_mem hs₀_min
    exact ⟨L, h1, h2, h3, h4, h5, by omega⟩
  intro k
  induction k with
  | zero =>
    intro y hy _
    rw [mem_resBall_zero] at hy
    rcases hy with rfl
    refine ⟨[y], List.cons_ne_nil _ _, rfl, rfl, List.nodup_singleton y,
      List.isChain_singleton _, rfl, fun w hw ↦ ?_⟩
    simp only [List.mem_singleton] at hw
    rcases hw with rfl
    exact self_mem_resBall G c₀ f w 0
  | succ m ih =>
    intro y hy hy_min
    have hy_not : y ∉ resBall G c₀ f x₀ m := hy_min m (Nat.lt_succ_self m)
    simp only [resBall, resStep, Finset.mem_union, hy_not, false_or, Finset.mem_filter,
      Finset.mem_univ, true_and] at hy
    obtain ⟨x, hx_mem, hxy⟩ := hy
    let hx_ex : ∃ r : ℕ, x ∈ resBall G c₀ f x₀ r := ⟨m, hx_mem⟩
    let r₀ := Nat.find hx_ex
    have hr₀_le : r₀ ≤ m := Nat.find_min' hx_ex hx_mem
    have hr₀_eq : r₀ = m := by
      by_contra hne
      have hr₀_lt : r₀ < m := lt_of_le_of_ne hr₀_le hne
      have hy_r1 : y ∈ resBall G c₀ f x₀ (r₀ + 1) := by
        simp only [resBall, resStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨x, Nat.find_spec hx_ex, hxy⟩
      exact hy_min (r₀ + 1) (by omega) hy_r1
    have hx_min : ∀ r < m, x ∉ resBall G c₀ f x₀ r := by
      rw [← hr₀_eq]
      exact fun r hr ↦ Nat.find_min hx_ex hr
    obtain ⟨L, hne, hhead, hlast, hnodup, hchain, hlen, hmem⟩ := ih x hx_mem hx_min
    have hy_notMem_L : y ∉ L := fun hyL ↦ hy_not (hmem y hyL)
    refine ⟨L ++ [y], List.append_ne_nil_of_left_ne_nil hne _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [List.head?_append_of_ne_nil _ hne]
    · simp
    · exact hnodup.append (List.nodup_singleton y)
        (List.disjoint_singleton.mpr hy_notMem_L)
    · rw [List.isChain_append]
      refine ⟨hchain, List.isChain_singleton _, fun a ha b hb ↦ ?_⟩
      rw [hlast, Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha; subst hb; exact hxy
    · rw [List.length_append, hlen, List.length_singleton]
    · intro w hw
      rcases List.mem_append.mp hw with hwL | hwy
      · exact resBall_mono G c₀ f x₀ (Nat.le_succ m) (hmem w hwL)
      · simp only [List.mem_singleton] at hwy
        subst hwy
        simp only [resBall, resStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨x, hx_mem, hxy⟩

private lemma exists_augmented_escapeFlow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V)
    {B₀ S_src T : Finset V} (hS_sub : S_src ⊆ B₀) (hT_sub : T ⊆ B₀ᶜ)
    (hB₀ : 4 * #B₀ ≤ Fintype.card V)
    {c₀ : ℕ} (hc₀ : 4 / β ≤ (c₀ : ℝ)) {f : V → V → ℕ}
    (hf : IsEscapeFlow G S_src T c₀ f)
    {b : V} (hbB : b ∈ B₀) (hbS : b ∉ S_src) :
    let R : ℕ := ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊
    ∃ z ∈ B₀ᶜ \ T, ∃ f' : V → V → ℕ,
      IsEscapeFlow G (insert b S_src) (insert z T) c₀ f' ∧
      flowWeight f' ≤ flowWeight f + R := by
  intro R
  have hball_gt : Fintype.card V < 2 * #(resBall G c₀ f b R) :=
    two_mul_card_resBall_gt hexp hβ hn hc₀ hf b
  let free : Finset V := B₀ᶜ \ T
  have hT_card : #T = #S_src := card_eq_of_isEscapeFlow hf
  have hS_lt_B₀ : #S_src < #B₀ := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, fun hEq ↦ hbS (hEq ▸ hbB)⟩)
  have hfree_card : Fintype.card V ≤ 2 * #free := by
    have h1 : #free = #(B₀ᶜ) - #T := by
      dsimp only [free]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub]
    have h2 : #(B₀ᶜ) = Fintype.card V - #B₀ := Finset.card_compl B₀
    omega
  have hinter_ne : (resBall G c₀ f b R ∩ free).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (resBall G c₀ f b R) free :=
      Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hunion : #(resBall G c₀ f b R ∪ free) = #(resBall G c₀ f b R) + #free :=
      Finset.card_union_of_disjoint hdisj
    have hle_univ : #(resBall G c₀ f b R ∪ free) ≤ Fintype.card V := Finset.card_le_univ _
    omega
  obtain ⟨z, hz_inter⟩ := hinter_ne
  obtain ⟨hz_ball, hz_free⟩ := Finset.mem_inter.mp hz_inter
  obtain ⟨hz_notB, hz_notT⟩ := Finset.mem_sdiff.mp hz_free
  rw [Finset.mem_compl] at hz_notB
  obtain ⟨L, hne, hhead, hlast, hnodup, hchain, hlen⟩ :=
    exists_nodup_resChain_of_mem_resBall G c₀ f b hz_ball
  obtain ⟨hadj', hcap', hw', hdiv'⟩ :=
    augChain_props L f b z hne hhead hlast hnodup hchain hf.1 hf.2.1
  refine ⟨z, hz_free, augChain f L, ⟨hadj', hcap', ?_, fun w ↦ ?_⟩, by omega⟩
  · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨fun hb_ins ↦ ?_,
      ⟨fun hzS ↦ hz_notB (hS_sub hzS), hf.2.2.1⟩⟩
    rcases Finset.mem_insert.mp hb_ins with rfl | hbT
    · exact hz_notB hbB
    · exact (Finset.mem_compl.mp (hT_sub hbT)) hbB
  · rw [hdiv' w, hf.2.2.2 w]
    have hbz : b ≠ z := fun h ↦ hz_notB (h ▸ hbB)
    have hz_notS : z ∉ S_src := fun hzS ↦ hz_notB (hS_sub hzS)
    by_cases hwb : w = b
    · rw [hwb]
      simp only [Finset.mem_insert_self, Finset.mem_insert, hbS, hbz, false_or, ↓reduceIte]
      ring
    · by_cases hwz : w = z
      · rw [hwz]
        simp [hz_notS, hz_notT]
      · simp [hwb, hwz]

private lemma exists_any_escapeFlow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V)
    {B₀ : Finset V} (hB₀ : 4 * #B₀ ≤ Fintype.card V)
    {c₀ : ℕ} (hc₀ : 4 / β ≤ (c₀ : ℝ)) :
    ∀ S_src : Finset V, S_src ⊆ B₀ →
      ∃ T ⊆ B₀ᶜ, ∃ f : V → V → ℕ, IsEscapeFlow G S_src T c₀ f := by
  intro S_src
  induction S_src using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, Finset.empty_subset _, fun _ _ ↦ 0,
      fun _ _ h ↦ (h rfl).elim, fun _ _ ↦ Nat.zero_le _, disjoint_empty_left _, fun _ ↦ by simp⟩
  | @insert b S hb ih =>
    intro hsub
    obtain ⟨T, hT_sub, f, hf⟩ := ih ((Finset.subset_insert b S).trans hsub)
    obtain ⟨z, hz_free, f', hf', -⟩ := exists_augmented_escapeFlow hexp hβ hn
      ((Finset.subset_insert b S).trans hsub) hT_sub hB₀ hc₀ hf
      (hsub (Finset.mem_insert_self b S)) hb
    exact ⟨insert z T, Finset.insert_subset (Finset.mem_sdiff.mp hz_free).1 hT_sub, f', hf'⟩

private def chainToWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (u v : V), L ≠ [] → L.head? = some u → L.getLast? = some v →
      L.IsChain G.Adj → G.Walk u v
  | [], _, _, hne, _, _, _ => (hne rfl).elim
  | [a], u, v, _, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact Walk.nil.copy hhead hlast
  | a :: b :: rest, u, v, _, hhead, hlast, hchain => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
    have hlast' : (b :: rest).getLast? = some v := by simpa using hlast
    exact (Walk.cons hab (chainToWalk (b :: rest) b v (List.cons_ne_nil b rest) rfl hlast'
      hchain')).copy hhead rfl

private lemma support_chainToWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (u v : V) (hne : L ≠ []) (hhead : L.head? = some u)
      (hlast : L.getLast? = some v) (hchain : L.IsChain G.Adj),
      (chainToWalk L u v hne hhead hlast hchain).support = L
  | [], _, _, hne, _, _, _ => (hne rfl).elim
  | [a], u, v, _, hhead, hlast, _ => by
    dsimp only [chainToWalk]
    rw [Walk.support_copy, Walk.support_nil]
  | a :: b :: rest, u, v, _, hhead, hlast, hchain => by
    dsimp only [chainToWalk]
    rw [Walk.support_copy, Walk.support_cons,
      support_chainToWalk (b :: rest) b v _ rfl _ (List.isChain_cons_cons.mp hchain).2]

private def walkDirArcCount {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → V → V → ℕ
  | _, _, Walk.nil, _, _ => 0
  | a, _, @Walk.cons _ _ _ b _ _ q, x, y =>
    (if x = a ∧ y = b then 1 else 0) + walkDirArcCount q x y

private lemma sum_walkDirArcCount_eq_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), flowWeight (walkDirArcCount p) = p.length
  | _, _, Walk.nil => by simp [flowWeight, walkDirArcCount]
  | _, _, @Walk.cons _ _ a b _ _ q => by
    have ih := sum_walkDirArcCount_eq_length q
    dsimp only [flowWeight, walkDirArcCount] at ih ⊢
    simp_rw [Finset.sum_add_distrib]
    rw [sum_sum_ite_and_eq_one a b, ih, Walk.length_cons, add_comm]

private lemma count_edges_eq_walkDirArcCount_add {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {x y : V}, x ≠ y →
      p.edges.count s(x, y) = walkDirArcCount p x y + walkDirArcCount p y x
  | _, _, Walk.nil, _, _, _ => rfl
  | _, _, @Walk.cons _ _ a b _ _ q, x, y, hxy => by
    rw [Walk.edges_cons]
    dsimp only [walkDirArcCount]
    have ih := count_edges_eq_walkDirArcCount_add q hxy
    by_cases h1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := h1
      have h2 : ¬ (y = x ∧ x = y) := fun ⟨hyx, _⟩ ↦ hxy hyx.symm
      rw [List.count_cons_self]
      simp only [true_and, h2, ↓reduceIte]
      omega
    · by_cases h2 : y = a ∧ x = b
      · obtain ⟨rfl, rfl⟩ := h2
        have hhead_eq : s(y, x) = s(x, y) := Sym2.eq_swap
        rw [hhead_eq, List.count_cons_self]
        simp only [h1, true_and, ↓reduceIte]
        omega
      · have hne : s(a, b) ≠ s(x, y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1 ⟨rfl, rfl⟩
          · exact h2 ⟨rfl, rfl⟩
        rw [List.count_cons_of_ne hne]
        simp only [h1, h2, ↓reduceIte, zero_add]
        exact ih

private lemma div_walkDirArcCount {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (w : V),
      (∑ y : V, (walkDirArcCount p w y : ℤ)) - (∑ x : V, (walkDirArcCount p x w : ℤ)) =
        (if w = u then 1 else 0) - (if w = v then 1 else 0)
  | _, _, Walk.nil, w => by simp [walkDirArcCount]
  | _, c, @Walk.cons _ _ a b _ _ q, w => by
    dsimp only [walkDirArcCount]
    push_cast
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ y : V, if w = a ∧ y = b then (1 : ℤ) else 0) = if w = a then 1 else 0 := by
      by_cases hwa : w = a <;> simp [hwa]
    have h2 : (∑ x : V, if x = a ∧ w = b then (1 : ℤ) else 0) = if w = b then 1 else 0 := by
      by_cases hwb : w = b <;> simp [hwb]
    have ih := div_walkDirArcCount q w
    linarith

private lemma walkDirArcCount_chainToWalk_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {f : V → V → ℕ} :
    ∀ (L : List V) (u v : V) (hne : L ≠ []) (hhead : L.head? = some u)
      (hlast : L.getLast? = some v) (_hnodup : L.Nodup) (hchain : L.IsChain G.Adj),
      L.IsChain (fun a b ↦ 0 < f a b) →
      ∀ x y : V, walkDirArcCount (chainToWalk L u v hne hhead hlast hchain) x y ≤ f x y
  | [], _, _, hne, _, _, _, _, _, _, _ => (hne rfl).elim
  | [a], u, v, _, hhead, hlast, _, _, _, x, y => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    exact Nat.zero_le _
  | a :: b :: rest, u, v, _, hhead, hlast, hnodup, hchain, hpos, x, y => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨ha_notMem, hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hab_adj, hchain'⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨hab_pos, hpos'⟩ := List.isChain_cons_cons.mp hpos
    have hlast' : (b :: rest).getLast? = some v := by simpa using hlast
    let q := chainToWalk (b :: rest) b v (List.cons_ne_nil b rest) rfl hlast' hchain'
    have hwalk_eq : chainToWalk (a :: b :: rest) a v (List.cons_ne_nil _ _) rfl hlast hchain =
        Walk.cons hab_adj q := rfl
    rw [hwalk_eq]
    dsimp only [walkDirArcCount]
    have ih := walkDirArcCount_chainToWalk_le (b :: rest) b v (List.cons_ne_nil b rest) rfl
      hlast' hnodup' hchain' hpos' x y
    by_cases hxy : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := hxy
      have hq_zero : walkDirArcCount q x y = 0 := by
        have hsupp := support_chainToWalk (y :: rest) y v (List.cons_ne_nil y rest) rfl
          hlast' hchain'
        have hx_not_supp : x ∉ q.support := by rwa [hsupp]
        by_contra hne0
        have hmem_fst : ∀ {s t : V} (w : G.Walk s t) {x' y' : V},
            walkDirArcCount w x' y' ≠ 0 → x' ∈ w.support := by
          intro s t w
          induction w with
          | nil => intro _ _ h; exact (h rfl).elim
          | @cons s₁ s₂ s₃ _ w' ihw =>
            intro x' y' h
            dsimp only [walkDirArcCount] at h
            rw [Walk.support_cons, List.mem_cons]
            by_cases hx1 : x' = s₁ ∧ y' = s₂
            · exact Or.inl hx1.1
            · simp only [hx1, ↓reduceIte, zero_add] at h
              exact Or.inr (ihw h)
        exact hx_not_supp (hmem_fst q hne0)
      rw [hq_zero]
      simp only [and_self, ↓reduceIte, add_zero]
      exact hab_pos
    · simp only [hxy, ↓reduceIte, zero_add]
      exact ih

private def cycleIndicator {V : Type*} [DecidableEq V] : List V → V → V → ℕ
  | [], _, _ => 0
  | [_], _, _ => 0
  | a :: b :: rest, x, y => (if x = a ∧ y = b then 1 else 0) + cycleIndicator (b :: rest) x y

private lemma cycleIndicator_le_of_nodup_append_head {V : Type*} [DecidableEq V]
    {f : V → V → ℕ} :
    ∀ (L : List V) (u : V), L.Nodup → (L ++ [u]).IsChain (fun a b ↦ 0 < f a b) →
      ∀ x y : V, cycleIndicator (L ++ [u]) x y ≤ f x y
  | [], _, _, _, _, _ => Nat.zero_le _
  | [a], u, _, hchain, x, y => by
    obtain ⟨hau, _⟩ := List.isChain_cons_cons.mp hchain
    dsimp only [List.singleton_append, cycleIndicator]
    by_cases hxy : x = a ∧ y = u
    · obtain ⟨rfl, rfl⟩ := hxy
      simp only [and_self, ↓reduceIte, add_zero]
      exact hau
    · simp [hxy]
  | a :: b :: rest, u, hnodup, hchain, x, y => by
    obtain ⟨ha_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    simp only [List.cons_append] at hchain ⊢
    obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
    dsimp only [cycleIndicator]
    have ih := cycleIndicator_le_of_nodup_append_head (b :: rest) u hnodup' hchain' x y
    by_cases hxy : x = a ∧ y = b
    · rcases hxy with ⟨rfl, rfl⟩
      have hzero : ∀ (M : List V), x ∉ M → ∀ z : V, cycleIndicator (M ++ [z]) x y = 0 := by
        intro M hnot z
        induction M with
        | nil => rfl
        | cons m ms ihm =>
          simp only [List.mem_cons, not_or] at hnot
          obtain ⟨hxm, hxms⟩ := hnot
          cases ms with
          | nil =>
            dsimp only [List.singleton_append, cycleIndicator]
            simp [hxm]
          | cons m₂ ms' =>
            have ihm' := ihm hxms
            simp only [List.cons_append] at ihm' ⊢
            dsimp only [cycleIndicator]
            rw [ihm']
            simp [hxm]
      have h0 := hzero (y :: rest) ha_not u
      simp only [List.cons_append] at h0
      rw [h0]
      simp only [and_self, ↓reduceIte, add_zero]
      exact hab
    · simp only [hxy, ↓reduceIte, zero_add]
      exact ih

private lemma div_cycleIndicator {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (u : V) (rest : List V) (v w : V),
      (∑ y : V, (cycleIndicator ((u :: rest) ++ [v]) w y : ℤ)) -
        (∑ x : V, (cycleIndicator ((u :: rest) ++ [v]) x w : ℤ)) =
        (if w = u then 1 else 0) - (if w = v then 1 else 0)
  | u, [], v, w => by
    dsimp only [List.singleton_append, cycleIndicator]
    push_cast
    have h1 : (∑ y : V, ((if w = u ∧ y = v then (1 : ℤ) else 0) + 0)) =
        if w = u then 1 else 0 := by
      by_cases hwu : w = u <;> simp [hwu]
    have h2 : (∑ x : V, ((if x = u ∧ w = v then (1 : ℤ) else 0) + 0)) =
        if w = v then 1 else 0 := by
      by_cases hwv : w = v <;> simp [hwv]
    rw [h1, h2]
  | u, b :: rs, v, w => by
    simp only [List.cons_append]
    dsimp only [cycleIndicator]
    push_cast
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ y : V, if w = u ∧ y = b then (1 : ℤ) else 0) = if w = u then 1 else 0 := by
      by_cases hwu : w = u <;> simp [hwu]
    have h2 : (∑ x : V, if x = u ∧ w = b then (1 : ℤ) else 0) = if w = b then 1 else 0 := by
      by_cases hwb : w = b <;> simp [hwb]
    have ih := div_cycleIndicator b rs v w
    simp only [List.cons_append] at ih
    linarith

private lemma flowWeight_cycleIndicator_pos {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (rest : List V) (v : V) :
    1 ≤ flowWeight (cycleIndicator ((u :: rest) ++ [v])) := by
  dsimp only [flowWeight]
  cases rest with
  | nil =>
    dsimp only [List.singleton_append, cycleIndicator]
    simp_rw [Nat.add_zero]
    rw [sum_sum_ite_and_eq_one u v]
  | cons b rs =>
    simp only [List.cons_append]
    dsimp only [cycleIndicator]
    simp_rw [Finset.sum_add_distrib]
    rw [sum_sum_ite_and_eq_one u b]
    omega

private lemma antisymm_and_acyclic_of_min_flowWeight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {B₀ T : Finset V} {c₀ : ℕ} {f : V → V → ℕ}
    (hT_sub : T ⊆ B₀ᶜ) (hf : IsEscapeFlow G B₀ T c₀ f)
    (hmin : ∀ T' ⊆ B₀ᶜ, ∀ f' : V → V → ℕ, IsEscapeFlow G B₀ T' c₀ f' →
      flowWeight f ≤ flowWeight f') :
    (∀ x y : V, f x y = 0 ∨ f y x = 0) ∧
    ∀ (u : V) (rest : List V), (u :: rest).Nodup →
      ((u :: rest) ++ [u]).IsChain (fun a b ↦ 0 < f a b) → False := by
  refine ⟨fun u v ↦ ?_, fun u rest hnodup hchain ↦ ?_⟩
  · by_contra hboth
    push Not at hboth
    obtain ⟨huv0, hvu0⟩ := hboth
    have huv_pos : 0 < f u v := Nat.pos_of_ne_zero huv0
    have hvu_pos : 0 < f v u := Nat.pos_of_ne_zero hvu0
    have huv_adj : G.Adj u v := hf.1 u v huv0
    have huv_ne : u ≠ v := G.ne_of_adj huv_adj
    let δ : V → V → ℕ := fun x y ↦ if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0
    have hδ_le : ∀ x y : V, δ x y ≤ f x y := fun x y ↦ by
      dsimp only [δ]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · exact Nat.zero_le _
    let f' : V → V → ℕ := fun x y ↦ f x y - δ x y
    have hf'_valid : IsEscapeFlow G B₀ T c₀ f' := by
      refine ⟨fun x y hne ↦ hf.1 x y fun h0 ↦ hne (by simp [f', h0]),
        fun x y ↦ (Nat.sub_le _ _).trans (hf.2.1 x y), hf.2.2.1, fun w ↦ ?_⟩
      have hcast : ∀ x y : V, (f' x y : ℤ) = (f x y : ℤ) - (δ x y : ℤ) :=
        fun x y ↦ Int.ofNat_sub (hδ_le x y)
      simp_rw [hcast, Finset.sum_sub_distrib]
      have hδ_out : (∑ y : V, (δ w y : ℤ)) = if w = u ∨ w = v then 1 else 0 := by
        dsimp only [δ]
        by_cases hwu : w = u
        · subst hwu; simp [huv_ne]
        · by_cases hwv : w = v
          · subst hwv; simp [huv_ne.symm]
          · simp [hwu, hwv]
      have hδ_in : (∑ x : V, (δ x w : ℤ)) = if w = u ∨ w = v then 1 else 0 := by
        dsimp only [δ]
        by_cases hwu : w = u
        · subst hwu; simp [huv_ne]
        · by_cases hwv : w = v
          · subst hwv; simp [huv_ne.symm]
          · simp [hwu, hwv]
      linarith [hf.2.2.2 w]
    have hw_add : flowWeight f' + flowWeight δ = flowWeight f := by
      dsimp only [flowWeight]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ Nat.sub_add_cancel (hδ_le x y)
    have hδ_pos : 1 ≤ flowWeight δ := by
      dsimp only [flowWeight]
      have hle1 : δ u v ≤ ∑ y : V, δ u y :=
        Finset.single_le_sum (f := fun y ↦ δ u y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      have hle2 : (∑ y : V, δ u y) ≤ ∑ x : V, ∑ y : V, δ x y :=
        Finset.single_le_sum (f := fun x ↦ ∑ y : V, δ x y)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
      have hδuv : δ u v = 1 := by simp [δ]
      omega
    have hmin_le := hmin T hT_sub f' hf'_valid
    omega
  · let c : V → V → ℕ := cycleIndicator ((u :: rest) ++ [u])
    have hc_le : ∀ x y : V, c x y ≤ f x y :=
      cycleIndicator_le_of_nodup_append_head (u :: rest) u hnodup hchain
    let f' : V → V → ℕ := fun x y ↦ f x y - c x y
    have hf'_valid : IsEscapeFlow G B₀ T c₀ f' := by
      refine ⟨fun x y hne ↦ hf.1 x y fun h0 ↦ hne (by simp [f', h0]),
        fun x y ↦ (Nat.sub_le _ _).trans (hf.2.1 x y), hf.2.2.1, fun w ↦ ?_⟩
      have hcast : ∀ x y : V, (f' x y : ℤ) = (f x y : ℤ) - (c x y : ℤ) :=
        fun x y ↦ Int.ofNat_sub (hc_le x y)
      simp_rw [hcast, Finset.sum_sub_distrib]
      have hc_div := div_cycleIndicator u rest u w
      dsimp only [c]
      linarith [hf.2.2.2 w]
    have hw_add : flowWeight f' + flowWeight c = flowWeight f := by
      dsimp only [flowWeight]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ Nat.sub_add_cancel (hc_le x y)
    have hc_pos : 1 ≤ flowWeight c := flowWeight_cycleIndicator_pos u rest u
    have hmin_le := hmin T hT_sub f' hf'_valid
    omega

private lemma extendPosChain_spec {V : Type*} [Fintype V]
    (f : V → V → ℕ) (b : V) :
    ∀ (fuel : ℕ) (L : List V),
      L ≠ [] → L.head? = some b → L.Nodup →
      L.IsChain (fun x y ↦ 0 < f x y) →
      Fintype.card V + 1 ≤ fuel + L.length →
      ∃ (L' : List V) (z : V),
        L' ≠ [] ∧ L'.head? = some b ∧ L'.getLast? = some z ∧ L'.Nodup ∧
        L'.IsChain (fun x y ↦ 0 < f x y) ∧
        ∀ y : V, y ∉ L' → f z y = 0
  | 0, L, _, _, hnodup, _, hcard => by
    have hle : L.length ≤ Fintype.card V := hnodup.length_le_card
    omega
  | fuel + 1, L, hne, hhead, hnodup, hchain, hcard => by
    classical
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hne)
    by_cases h : ∃ y : V, y ∉ L ∧ 0 < f z y
    · obtain ⟨y, hy_notMem, hzy_pos⟩ := h
      have hne' : L ++ [y] ≠ [] := List.append_ne_nil_of_left_ne_nil hne _
      have hhead' : (L ++ [y]).head? = some b := by rwa [List.head?_append_of_ne_nil _ hne]
      have hnodup' : (L ++ [y]).Nodup :=
        hnodup.append (List.nodup_singleton y) (List.disjoint_singleton.mpr hy_notMem)
      have hchain' : (L ++ [y]).IsChain (fun a c ↦ 0 < f a c) := by
        rw [List.isChain_append]
        refine ⟨hchain, List.isChain_singleton _, fun u hu w hw ↦ ?_⟩
        rw [hz, Option.mem_def, Option.some.injEq] at hu
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        subst hu; subst hw; exact hzy_pos
      have hcard' : Fintype.card V + 1 ≤ fuel + (L ++ [y]).length := by
        rw [List.length_append, List.length_singleton]
        omega
      exact extendPosChain_spec f b fuel (L ++ [y]) hne' hhead' hnodup' hchain' hcard'
    · refine ⟨L, z, hne, hhead, hz, hnodup, hchain, fun y hy ↦ ?_⟩
      by_contra hne0
      exact h ⟨y, hy, Nat.pos_of_ne_zero hne0⟩

private lemma chain_exists_prev_pos {V : Type*} (f : V → V → ℕ) (z : V) :
    ∀ (M : List V), 2 ≤ M.length → M.getLast? = some z →
      M.IsChain (fun a c ↦ 0 < f a c) → ∃ prev : V, 0 < f prev z
  | [], hlen, _, _ => by simp at hlen
  | [_], hlen, _, _ => by simp at hlen
  | [m₁, _], _, hl, hc => by
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact ⟨m₁, (List.isChain_cons_cons.mp hc).1⟩
  | _ :: m₂ :: m₃ :: ms, _, hl, hc =>
    chain_exists_prev_pos f z (m₂ :: m₃ :: ms) (by simp) (by simpa using hl)
      (List.isChain_cons_cons.mp hc).2

private lemma deadEnd_all_zero_of_acyclic {V : Type*} {f : V → V → ℕ} {L : List V} {z : V}
    (hlast : L.getLast? = some z) (hnodup : L.Nodup)
    (hchain : L.IsChain (fun a c ↦ 0 < f a c)) (hdead : ∀ y : V, y ∉ L → f z y = 0)
    (hacyc : ∀ (u : V) (rest : List V), (u :: rest).Nodup →
      ((u :: rest) ++ [u]).IsChain (fun a c ↦ 0 < f a c) → False)
    (w : V) : f z w = 0 := by
  by_cases hwL : w ∈ L
  · by_contra hzw0
    obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hwL
    have hnodup_suf : (w :: suf).Nodup := (List.nodup_append.mp hnodup).2.1
    have hchain_suf : (w :: suf).IsChain (fun a c ↦ 0 < f a c) :=
      (List.isChain_append.mp hchain).2.1
    have hlast_suf : (w :: suf).getLast? = some z := by simpa using hlast
    have hzw_pos : 0 < f z w := Nat.pos_of_ne_zero hzw0
    have hcyc : ((w :: suf) ++ [w]).IsChain (fun a c ↦ 0 < f a c) := by
      rw [List.isChain_append]
      refine ⟨hchain_suf, List.isChain_singleton _, fun a ha c hc ↦ ?_⟩
      rw [hlast_suf, Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
      subst ha; subst hc; exact hzw_pos
    exact hacyc w suf hnodup_suf hcyc
  · exact hdead w hwL

private lemma decompose_acyclic_escapeFlow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c₀ : ℕ} :
    ∀ (S_src T : Finset V) (f : V → V → ℕ),
      IsEscapeFlow G S_src T c₀ f →
      (∀ (u : V) (rest : List V), (u :: rest).Nodup →
        ((u :: rest) ++ [u]).IsChain (fun a b ↦ 0 < f a b) → False) →
      ∃ (hub : S_src → V) (E : ∀ b : S_src, G.Path b.1 (hub b)),
        Function.Injective hub ∧
        Finset.univ.image hub = T ∧
        ∀ x y : V, f x y = ∑ b : S_src, walkDirArcCount (E b).1 x y := by
  classical
  intro S_src
  induction S_src using Finset.induction_on with
  | empty =>
    intro T f hf hacyc
    have hT_card : #T = 0 := by simpa using card_eq_of_isEscapeFlow hf
    have hT_empty : T = ∅ := Finset.card_eq_zero.mp hT_card
    subst hT_empty
    have hf_zero : ∀ x y : V, f x y = 0 := by
      intro x y
      by_contra hne0
      obtain ⟨L', z, hne, hhead, hlast, hnodup, hchain, hdead⟩ :=
        extendPosChain_spec f y (Fintype.card V) [y] (List.cons_ne_nil _ _) rfl
          (List.nodup_singleton y) (List.isChain_singleton _) (by simp)
      have hall_zero : ∀ w : V, f z w = 0 :=
        deadEnd_all_zero_of_acyclic hlast hnodup hchain hdead hacyc
      have hdiv_z := hf.2.2.2 z
      simp only [Finset.notMem_empty, ↓reduceIte, sub_self, hall_zero, Nat.cast_zero,
        Finset.sum_const_zero, zero_sub, neg_eq_zero] at hdiv_z
      have hin_zero : ∀ u : V, f u z = 0 := by
        have hsum_nat : ∑ u : V, f u z = 0 := by exact_mod_cast hdiv_z
        exact fun u ↦ (Finset.sum_eq_zero_iff.mp hsum_nat) u (Finset.mem_univ u)
      cases L' with
      | nil => exact hne rfl
      | cons first rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          exact absurd (hin_zero x) hne0
        | cons snd rs =>
          obtain ⟨prev, hprev_pos⟩ :=
            chain_exists_prev_pos f z (first :: snd :: rs) (by simp) hlast hchain
          exact absurd (hin_zero prev) (ne_of_gt hprev_pos)
    refine ⟨fun b ↦ (Finset.notMem_empty b.1 b.2).elim,
      fun b ↦ (Finset.notMem_empty b.1 b.2).elim,
      fun b ↦ (Finset.notMem_empty b.1 b.2).elim, by simp, fun x y ↦ ?_⟩
    simp [hf_zero x y]
  | @insert b S hb ih =>
    intro T f hf hacyc
    obtain ⟨L, z, hne, hhead, hlast, hnodup, hchain, hdead⟩ :=
      extendPosChain_spec f b (Fintype.card V) [b] (List.cons_ne_nil _ _) rfl
        (List.nodup_singleton b) (List.isChain_singleton _) (by simp)
    have hall_zero : ∀ w : V, f z w = 0 :=
      deadEnd_all_zero_of_acyclic hlast hnodup hchain hdead hacyc
    have hb_mem : b ∈ insert b S := Finset.mem_insert_self b S
    have hb_notT : b ∉ T := Finset.disjoint_left.mp hf.2.2.1 hb_mem
    have hzb_ne : z ≠ b := by
      intro rfl
      have hdiv_b := hf.2.2.2 z
      simp only [hb_mem, hb_notT, ↓reduceIte, sub_zero, hall_zero, Nat.cast_zero,
        Finset.sum_const_zero, zero_sub] at hdiv_b
      have hnonneg : (0 : ℤ) ≤ ∑ x : V, (f x z : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    have hin_pos : ∃ prev : V, 0 < f prev z := by
      cases L with
      | nil => exact (hne rfl).elim
      | cons first rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact (hzb_ne hlast.symm).elim
        | cons snd rs =>
          exact chain_exists_prev_pos f z (first :: snd :: rs) (by simp) hlast hchain
    obtain ⟨prev, hprev_pos⟩ := hin_pos
    have hz_mem_T : z ∈ T := by
      by_contra hz_notT
      have hdiv_z := hf.2.2.2 z
      have hin_ge1 : (1 : ℤ) ≤ ∑ x : V, (f x z : ℤ) := by
        have hle := Finset.single_le_sum (f := fun x ↦ (f x z : ℤ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ prev)
        have hp : (1 : ℤ) ≤ (f prev z : ℤ) := by exact_mod_cast hprev_pos
        linarith
      simp only [hall_zero, Nat.cast_zero, Finset.sum_const_zero, zero_sub, hz_notT,
        ↓reduceIte, sub_zero] at hdiv_z
      by_cases hzS : z ∈ insert b S <;> simp [hzS] at hdiv_z <;> linarith
    have hz_not_ins : z ∉ insert b S :=
      Finset.disjoint_right.mp hf.2.2.1 hz_mem_T
    have hchain_adj : L.IsChain G.Adj :=
      hchain.imp fun x y hxy ↦ hf.1 x y (ne_of_gt hxy)
    let W_b : G.Walk b z := chainToWalk L b z hne hhead hlast hchain_adj
    have hW_isPath : W_b.IsPath :=
      Walk.IsPath.mk' ((support_chainToWalk L b z hne hhead hlast hchain_adj).symm ▸ hnodup)
    let P_b : G.Path b z := ⟨W_b, hW_isPath⟩
    have hW_le : ∀ x y : V, walkDirArcCount W_b x y ≤ f x y :=
      walkDirArcCount_chainToWalk_le L b z hne hhead hlast hnodup hchain_adj hchain
    let f_rem : V → V → ℕ := fun x y ↦ f x y - walkDirArcCount W_b x y
    have hf_rem_valid : IsEscapeFlow G S (T.erase z) c₀ f_rem := by
      refine ⟨fun x y hne' ↦ hf.1 x y fun h0 ↦ hne' (by simp [f_rem, h0]),
        fun x y ↦ (Nat.sub_le _ _).trans (hf.2.1 x y),
        hf.2.2.1.mono (Finset.subset_insert b S) (Finset.erase_subset z T), fun w ↦ ?_⟩
      have hcast : ∀ x y : V, (f_rem x y : ℤ) = (f x y : ℤ) - (walkDirArcCount W_b x y : ℤ) :=
        fun x y ↦ Int.ofNat_sub (hW_le x y)
      simp_rw [hcast, Finset.sum_sub_distrib]
      have hdiv_w := hf.2.2.2 w
      have hdiv_P := div_walkDirArcCount W_b w
      by_cases hwb : w = b
      · rcases hwb with rfl
        have hrhs : (if w ∈ S then (1 : ℤ) else 0) - (if w ∈ T.erase z then 1 else 0) = 0 := by
          simp [hb, hb_notT]
        have h1 : (if w ∈ insert w S then (1 : ℤ) else 0) - (if w ∈ T then 1 else 0) = 1 := by
          simp [hb_notT]
        have h2 : (if w = w then (1 : ℤ) else 0) - (if w = z then 1 else 0) = 1 := by
          simp [hzb_ne.symm]
        linarith
      · by_cases hwz : w = z
        · rcases hwz with rfl
          have hz_notS : w ∉ S := fun hwS ↦ hz_not_ins (Finset.mem_insert_of_mem hwS)
          have hrhs : (if w ∈ S then (1 : ℤ) else 0) - (if w ∈ T.erase w then 1 else 0) = 0 := by
            simp [hz_notS]
          have h1 : (if w ∈ insert b S then (1 : ℤ) else 0) - (if w ∈ T then 1 else 0) = -1 := by
            simp [hz_not_ins, hz_mem_T]
          have h2 : (if w = b then (1 : ℤ) else 0) - (if w = w then 1 else 0) = -1 := by
            simp [hwb]
          linarith
        · have hrhs : (if w ∈ S then (1 : ℤ) else 0) - (if w ∈ T.erase z then 1 else 0) =
              (if w ∈ insert b S then 1 else 0) - (if w ∈ T then 1 else 0) := by
            simp [hwb, hwz]
          have h2 : (if w = b then (1 : ℤ) else 0) - (if w = z then 1 else 0) = 0 := by
            simp [hwb, hwz]
          linarith
    have hacyc_rem : ∀ (u : V) (rest : List V), (u :: rest).Nodup →
        ((u :: rest) ++ [u]).IsChain (fun a c ↦ 0 < f_rem a c) → False :=
      fun u rest hnd hch ↦ hacyc u rest hnd
        (hch.imp fun x y hxy ↦ lt_of_lt_of_le hxy (Nat.sub_le _ _))
    obtain ⟨hub₀, E₀, hhub₀_inj, hhub₀_img, hf_rem_eq⟩ :=
      ih (T.erase z) f_rem hf_rem_valid hacyc_rem
    let hub : (x : ↑(insert b S)) → V := fun x ↦
      if hxb : x.1 = b then z else hub₀ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxb⟩
    let E : (x : ↑(insert b S)) → G.Path x.1 (hub x) := fun x ↦
      if hxb : x.1 = b then
        ⟨P_b.1.copy hxb.symm (by simp [hub, hxb]), (Walk.isPath_copy _ _ _).mpr P_b.2⟩
      else
        ⟨(E₀ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxb⟩).1.copy rfl
          (by simp [hub, hxb]),
          (Walk.isPath_copy _ _ _).mpr
            (E₀ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxb⟩).2⟩
    have hhub_not_z : ∀ y : S, hub₀ y ≠ z := fun y hy_eq ↦ by
      have hmem : hub₀ y ∈ T.erase z :=
        hhub₀_img ▸ Finset.mem_image_of_mem hub₀ (Finset.mem_univ y)
      exact (Finset.mem_erase.mp hmem).1 hy_eq
    refine ⟨hub, E, ?_, ?_, fun x y ↦ ?_⟩
    · intro x₁ x₂ hx_eq
      dsimp only [hub] at hx_eq
      by_cases h1 : x₁.1 = b <;> by_cases h2 : x₂.1 = b
      · exact Subtype.ext (h1.trans h2.symm)
      · simp only [h1, h2, ↓reduceDIte] at hx_eq
        exact (hhub_not_z _ hx_eq.symm).elim
      · simp only [h1, h2, ↓reduceDIte] at hx_eq
        exact (hhub_not_z _ hx_eq).elim
      · simp only [h1, h2, ↓reduceDIte] at hx_eq
        exact Subtype.ext (congrArg (Subtype.val : S → V) (hhub₀_inj hx_eq))
    · ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        dsimp only [hub]
        split_ifs with hxb
        · exact hz_mem_T
        · have hmem : hub₀ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxb⟩ ∈ T.erase z :=
            hhub₀_img ▸ Finset.mem_image_of_mem hub₀ (Finset.mem_univ _)
          exact Finset.erase_subset z T hmem
      · intro hwT
        by_cases hwz : w = z
        · exact ⟨⟨b, hb_mem⟩, by simp [hub, hwz]⟩
        · have hw_er : w ∈ T.erase z := Finset.mem_erase.mpr ⟨hwz, hwT⟩
          rw [← hhub₀_img, Finset.mem_image] at hw_er
          obtain ⟨y, -, rfl⟩ := hw_er
          have hyb : y.1 ≠ b := fun hyb ↦ hb (hyb ▸ y.2)
          exact ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩, by simp [hub, hyb]⟩
    · have hwalk_copy_arc : ∀ {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (hu : u₁ = u₂) (hv : v₁ = v₂),
          walkDirArcCount (p.copy hu hv) x y = walkDirArcCount p x y := by
        intro u₁ v₁ u₂ v₂ p hu hv
        subst hu; subst hv; rfl
      have hsum_sub : ∀ (T' : Finset V) (g : ↑T' → ℕ),
          (∑ a : ↑T', g a) = ∑ v ∈ T', if hv : v ∈ T' then g ⟨v, hv⟩ else 0 := fun T' g ↦
        Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ a.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun a _ ↦ by simp [a.2])
      have hsum_split : (∑ a : ↑(insert b S), walkDirArcCount (E a).1 x y) =
          walkDirArcCount W_b x y + ∑ a : S, walkDirArcCount (E₀ a).1 x y := by
        rw [hsum_sub (insert b S), Finset.sum_insert hb, hsum_sub S]
        congr 1
        · simp only [hb_mem, ↓reduceDIte]
          dsimp only [E]
          simp only [↓reduceDIte, hwalk_copy_arc]
          rfl
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hv_ins : v ∈ insert b S := Finset.mem_insert_of_mem hv
          have hvb : v ≠ b := fun h ↦ hb (h ▸ hv)
          simp only [hv_ins, hv, ↓reduceDIte]
          dsimp only [E]
          simp only [hvb, ↓reduceDIte, hwalk_copy_arc]
      rw [hsum_split, ← hf_rem_eq x y]
      exact (Nat.add_sub_of_le (hW_le x y)).symm

/-- **Short-Path Residual Escape Lemma**: on any finite `β`-edge-expander `G` (`0 < β`) with
`2 ≤ Fintype.card V`, every vertex subset `B₀ : Finset V` satisfying `4 * #B₀ ≤ Fintype.card V`
admits an injective hub assignment `hub : B₀ → V` into `B₀ᶜ` (`∀ b : B₀, hub b ∉ B₀`) and simple
paths `E : ∀ b : B₀, G.Path b.1 (hub b)` such that every path `E b` has hop length at most
`⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊` and every edge `e : Sym2 V` is
traversed at most `⌈4 / β⌉₊` times across all paths `E b`. -/
theorem IsEdgeExpander.exists_short_escape_paths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) {B₀ : Finset V} (hB₀ : 4 * #B₀ ≤ Fintype.card V) :
    ∃ (hub : B₀ → V) (E : ∀ b : B₀, G.Path b.1 (hub b)),
      Function.Injective hub ∧
      (∀ b : B₀, hub b ∉ B₀) ∧
      (∀ b : B₀, (E b).1.length ≤
        ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊) ∧
      ∀ e : Sym2 V, (∑ b : B₀, (E b).1.edges.count e) ≤ ⌈4 / β⌉₊ := by
  classical
  let c₀ : ℕ := ⌈4 / β⌉₊
  let R : ℕ := ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊
  have hc₀ : 4 / β ≤ (c₀ : ℝ) := Nat.le_ceil _
  obtain ⟨T₀, hT₀, f₀, hf₀⟩ := exists_any_escapeFlow hexp hβ hn hB₀ hc₀ B₀ Subset.rfl
  let P_wt : ℕ → Prop :=
    fun w ↦ ∃ T ⊆ B₀ᶜ, ∃ f : V → V → ℕ, IsEscapeFlow G B₀ T c₀ f ∧ flowWeight f = w
  have hex_wt : ∃ w : ℕ, P_wt w := ⟨flowWeight f₀, T₀, hT₀, f₀, hf₀, rfl⟩
  obtain ⟨T, hT_sub, f, hf, hfw⟩ := Nat.find_spec hex_wt
  have hmin : ∀ T' ⊆ B₀ᶜ, ∀ f' : V → V → ℕ, IsEscapeFlow G B₀ T' c₀ f' →
      flowWeight f ≤ flowWeight f' :=
    fun T' hT' f' hf' ↦ hfw ▸ Nat.find_min' hex_wt ⟨T', hT', f', hf', rfl⟩
  obtain ⟨hantisymm, hacyc⟩ := antisymm_and_acyclic_of_min_flowWeight hT_sub hf hmin
  obtain ⟨hub, E, hhub_inj, hhub_img, hf_eq⟩ := decompose_acyclic_escapeFlow B₀ T f hf hacyc
  have hhub_mem_T : ∀ b : B₀, hub b ∈ T :=
    fun b ↦ hhub_img ▸ Finset.mem_image_of_mem hub (Finset.mem_univ b)
  have hhub_notB : ∀ b : B₀, hub b ∉ B₀ :=
    fun b ↦ Finset.mem_compl.mp (hT_sub (hhub_mem_T b))
  refine ⟨hub, E, hhub_inj, hhub_notB, fun b₀ ↦ ?_, fun e ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hW_le : ∀ x y : V, walkDirArcCount (E b₀).1 x y ≤ f x y := fun x y ↦ by
      rw [hf_eq x y]
      exact Finset.single_le_sum (f := fun b : B₀ ↦ walkDirArcCount (E b).1 x y)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b₀)
    let f_rem : V → V → ℕ := fun x y ↦ f x y - walkDirArcCount (E b₀).1 x y
    have hb₀_notT : b₀.1 ∉ T := Finset.disjoint_left.mp hf.2.2.1 b₀.2
    have hb₀_ne_hub : b₀.1 ≠ hub b₀ := fun h ↦ hhub_notB b₀ (h ▸ b₀.2)
    have hf_rem : IsEscapeFlow G (B₀.erase b₀.1) (T.erase (hub b₀)) c₀ f_rem := by
      refine ⟨fun x y hne ↦ hf.1 x y fun h0 ↦ hne (by simp [f_rem, h0]),
        fun x y ↦ (Nat.sub_le _ _).trans (hf.2.1 x y),
        hf.2.2.1.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _), fun w ↦ ?_⟩
      have hcast : ∀ x y : V,
          (f_rem x y : ℤ) = (f x y : ℤ) - (walkDirArcCount (E b₀).1 x y : ℤ) :=
        fun x y ↦ Int.ofNat_sub (hW_le x y)
      simp_rw [hcast, Finset.sum_sub_distrib]
      have hdiv_w := hf.2.2.2 w
      have hdiv_P := div_walkDirArcCount (E b₀).1 w
      by_cases hwb : w = b₀.1
      · rw [hwb] at hdiv_w hdiv_P ⊢
        have hrhs : (if b₀.1 ∈ B₀.erase b₀.1 then (1 : ℤ) else 0) -
            (if b₀.1 ∈ T.erase (hub b₀) then 1 else 0) = 0 := by
          simp [hb₀_notT]
        have h1 : (if b₀.1 ∈ B₀ then (1 : ℤ) else 0) - (if b₀.1 ∈ T then 1 else 0) = 1 := by
          simp [b₀.2, hb₀_notT]
        have h2 : (if b₀.1 = b₀.1 then (1 : ℤ) else 0) - (if b₀.1 = hub b₀ then 1 else 0) = 1 := by
          simp [hb₀_ne_hub]
        linarith
      · by_cases hwz : w = hub b₀
        · rw [hwz] at hdiv_w hdiv_P hwb ⊢
          have hrhs : (if hub b₀ ∈ B₀.erase b₀.1 then (1 : ℤ) else 0) -
              (if hub b₀ ∈ T.erase (hub b₀) then 1 else 0) = 0 := by
            simp [hhub_notB b₀]
          have h1 : (if hub b₀ ∈ B₀ then (1 : ℤ) else 0) - (if hub b₀ ∈ T then 1 else 0) = -1 := by
            simp [hhub_notB b₀, hhub_mem_T b₀]
          have h2 : (if hub b₀ = b₀.1 then (1 : ℤ) else 0) -
              (if hub b₀ = hub b₀ then 1 else 0) = -1 := by
            simp [hwb]
          linarith
        · have hrhs : (if w ∈ B₀.erase b₀.1 then (1 : ℤ) else 0) -
              (if w ∈ T.erase (hub b₀) then 1 else 0) =
              (if w ∈ B₀ then 1 else 0) - (if w ∈ T then 1 else 0) := by
            simp [hwb, hwz]
          have h2 : (if w = b₀.1 then (1 : ℤ) else 0) - (if w = hub b₀ then 1 else 0) = 0 := by
            simp [hwb, hwz]
          linarith
    have hw_split : flowWeight f_rem + (E b₀).1.length = flowWeight f := by
      rw [← sum_walkDirArcCount_eq_length (E b₀).1]
      dsimp only [flowWeight]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ Nat.sub_add_cancel (hW_le x y)
    obtain ⟨z, hz_free, f', hf'_ins, hw'⟩ := exists_augmented_escapeFlow hexp hβ hn
      (Finset.erase_subset b₀.1 B₀) ((Finset.erase_subset (hub b₀) T).trans hT_sub) hB₀ hc₀ hf_rem
      b₀.2 (Finset.notMem_erase b₀.1 B₀)
    rw [Finset.insert_erase b₀.2] at hf'_ins
    have hT'_sub : insert z (T.erase (hub b₀)) ⊆ B₀ᶜ :=
      Finset.insert_subset (Finset.mem_sdiff.mp hz_free).1
        ((Finset.erase_subset (hub b₀) T).trans hT_sub)
    have hmin_le := hmin _ hT'_sub f' hf'_ins
    omega
  · induction e using Sym2.inductionOn with
    | _ x y =>
      by_cases hxy : x = y
      · subst hxy
        have hzero : ∀ b : B₀, (E b).1.edges.count s(x, x) = 0 := fun b ↦
          List.count_eq_zero.mpr fun hmem ↦
            G.loopless.irrefl x (G.mem_edgeSet.mp (Walk.edges_subset_edgeSet _ hmem))
        simp [hzero]
      · have hcnt : ∀ b : B₀, (E b).1.edges.count s(x, y) =
            walkDirArcCount (E b).1 x y + walkDirArcCount (E b).1 y x :=
          fun b ↦ count_edges_eq_walkDirArcCount_add (E b).1 hxy
        simp_rw [hcnt]
        rw [Finset.sum_add_distrib, ← hf_eq x y, ← hf_eq y x]
        rcases hantisymm x y with h0 | h0
        · rw [h0, zero_add]
          exact hf.2.1 y x
        · rw [h0, add_zero]
          exact hf.2.1 x y

end ResidualEscape

end SimpleGraph



