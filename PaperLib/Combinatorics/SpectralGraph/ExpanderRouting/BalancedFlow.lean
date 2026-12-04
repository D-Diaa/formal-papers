module

public import PaperLib.Combinatorics.ExpanderRouting.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Short-Path Balanced Integral Flows on Edge Expanders

This module proves the deterministic **Short-Path Balanced Integral Flow Lemma**
(`PaperLib.ExpanderRouting.exists_short_balanced_paths`) on general-degree finite
`β`-edge-expanders (`0 < β`, `2 ≤ Fintype.card V`) under standard Lean axioms, together with its
three routing corollaries used in the Broder--Frieze--Upfal sparse-demand expander routing proof:

- **Balanced integral flow routing** (`PaperLib.ExpanderRouting.exists_short_balanced_paths`):
  given any finite commodity family `src, dst : ι → V` whose source and target vertex multiplicities
  are each bounded by `M` (`1 ≤ M`), a minimum-weight integral flow of arc capacity `⌈4 * M / β⌉₊`
  has two-sided residual breadth-first balls that each exceed `|V| / 2` within
  `R₀ = ⌈16 * G.maxDegree * log |V| / β⌉₊` hops, hence intersect to yield an augmenting residual
  path of length at most `2 * R₀`. Eliminating antiparallel arcs and directed cycles decomposes the
  minimum-weight flow into a bijection `π : Equiv.Perm ι` and simple paths
  `P i : G.Path (src i) (dst (π i))` of hop length at most `2 * R₀` and undirected edge congestion
  at most `⌈4 * M / β⌉₊`.
- **Expander diameter** (`PaperLib.ExpanderRouting.exists_short_path_of_le`): any two vertices
  are connected by a simple path of hop length at most `2 * R₀`.
- **Balanced matching paths** (`PaperLib.ExpanderRouting.exists_short_matching_paths_to_finset`):
  routes any `K` terminals `a : Fin K → V` of vertex multiplicity at most `s` (`1 ≤ s`) to a
  prescribed target set `R : Finset V` of size `K` via a bijection `x : Fin K → V` onto `R` with
  hop length at most `2 * R₀` and edge congestion at most `⌈4 * s / β⌉₊`.
- **Uniform-target multi-path routing**
  (`PaperLib.ExpanderRouting.exists_short_uniform_target_paths`): routes each terminal `a i` to
  `n = |V|` endpoints so that every vertex receives exactly `K` endpoints across all `i : Fin K`,
  with hop length at most `2 * R₀` and total edge count at most `⌈4 * n * s / β⌉₊`.

## Main declarations

- `PaperLib.ExpanderRouting.exists_short_balanced_paths`
- `PaperLib.ExpanderRouting.exists_short_path_of_le`
- `PaperLib.ExpanderRouting.exists_short_matching_paths_to_finset`
- `PaperLib.ExpanderRouting.exists_short_uniform_target_paths`
-/

public section

open Finset SimpleGraph
open scoped BigOperators

namespace PaperLib.ExpanderRouting

section BalancedFlow

private def IsBalancedFlow {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A R : V → ℕ) (c₀ : ℕ) (f : V → V → ℕ) : Prop :=
  (∀ x y : V, f x y ≠ 0 → G.Adj x y) ∧
  (∀ x y : V, f x y ≤ c₀) ∧
  ∀ v : V, (∑ y : V, (f v y : ℤ)) - (∑ x : V, (f x v : ℤ)) = (A v : ℤ) - (R v : ℤ)

private def bFlowWeight {V : Type*} [Fintype V] (f : V → V → ℕ) : ℕ :=
  ∑ x : V, ∑ y : V, f x y

private lemma isBalancedFlow_rev {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A R : V → ℕ} {c₀ : ℕ} {f : V → V → ℕ}
    (hf : IsBalancedFlow G A R c₀ f) :
    IsBalancedFlow G R A c₀ (fun x y ↦ f y x) := by
  refine ⟨fun x y hne ↦ (hf.1 y x hne).symm, fun x y ↦ hf.2.1 y x, fun v ↦ ?_⟩
  have hv := hf.2.2 v
  linarith

private def bResAdj {V : Type*} (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ (0 < f y x ∨ f x y < c₀)

private lemma bResAdj_rev_iff {V : Type*} (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ)
    (x y : V) :
    bResAdj G c₀ (fun a b ↦ f b a) x y ↔ bResAdj G c₀ f y x := by
  simp only [bResAdj, G.adj_comm]

private noncomputable def bResStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (S : Finset V) : Finset V := by
  classical
  exact S ∪ univ.filter fun y : V ↦ ∃ x ∈ S, bResAdj G c₀ f x y

private noncomputable def bResBall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x₀ : V) : ℕ → Finset V
  | 0 => {x₀}
  | t + 1 => bResStep G c₀ f (bResBall G c₀ f x₀ t)

private lemma subset_bResStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (S : Finset V) :
    S ⊆ bResStep G c₀ f S := by
  classical
  dsimp only [bResStep]
  exact Finset.subset_union_left

private lemma bResBall_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x₀ : V) {a b : ℕ} (hab : a ≤ b) :
    bResBall G c₀ f x₀ a ⊆ bResBall G c₀ f x₀ b := by
  induction hab with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans (subset_bResStep G c₀ f _)

private lemma mem_bResBall_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x₀ y : V) :
    y ∈ bResBall G c₀ f x₀ 0 ↔ y = x₀ := by
  simp [bResBall]

private lemma self_mem_bResBall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x₀ : V) (t : ℕ) :
    x₀ ∈ bResBall G c₀ f x₀ t :=
  bResBall_mono G c₀ f x₀ (Nat.zero_le t) (by simp [bResBall])

private lemma bExp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have habs : |x / 2| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hquad := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
  nlinarith

private lemma card_bResStep_ge_of_le_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) {M : ℕ} (hM : 1 ≤ M)
    {A R : V → ℕ} (hA : ∀ v : V, A v ≤ M)
    {c₀ : ℕ} (hc₀ : 4 * (M : ℝ) / β ≤ (c₀ : ℝ)) {f : V → V → ℕ}
    (hf : IsBalancedFlow G A R c₀ f)
    {S : Finset V} (hS_pos : 0 < #S) (hS_half : 2 * #S ≤ Fintype.card V) :
    (1 + β / (4 * (G.maxDegree : ℝ))) * (#S : ℝ) ≤ (#(bResStep G c₀ f S) : ℝ) := by
  classical
  let N : Finset V := (univ \ S).filter fun y : V ↦ ∃ x ∈ S, bResAdj G c₀ f x y
  have hdisj : Disjoint S N :=
    Finset.disjoint_left.mpr fun x hxS hxN ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxN).1).2 hxS
  have hres_eq : bResStep G c₀ f S = S ∪ N := by
    ext y
    simp only [bResStep, N, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    by_cases hy : y ∈ S <;> simp [hy]
  have hcard_union : #(bResStep G c₀ f S) = #S + #N := by
    rw [hres_eq, Finset.card_union_of_disjoint hdisj]
  have hdiv_le :
      (∑ x ∈ S, ((∑ y : V, (f x y : ℤ)) - (∑ y : V, (f y x : ℤ)))) ≤ (M : ℤ) * (#S : ℤ) := by
    calc
      ∑ x ∈ S, ((∑ y : V, (f x y : ℤ)) - (∑ y : V, (f y x : ℤ)))
        = ∑ x ∈ S, ((A x : ℤ) - (R x : ℤ)) := Finset.sum_congr rfl fun x _ ↦ hf.2.2 x
      _ ≤ ∑ _x ∈ S, (M : ℤ) := Finset.sum_le_sum fun x _ ↦ by
          have := hA x; omega
      _ = (M : ℤ) * (#S : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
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
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, ← Finset.card_sigma]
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
  have hblk_prop : ∀ p ∈ P_blk, f p.1 p.2 = c₀ ∧ f p.2 p.1 = 0 := fun ⟨x, y⟩ hp ↦ by
    simp only [P_blk, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    have hnres : ¬ bResAdj G c₀ f x y := fun hr ↦
      hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hp.1.1.2⟩, x, hp.1.1.1,
        hr⟩)
    simp only [bResAdj, hp.1.2, true_and, not_or, not_lt, Nat.le_zero] at hnres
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
  have hflow_ineq : c₀ * #(G.edgeBoundaryFinset S) ≤ M * #S + 2 * c₀ * #P_open := by
    have h1 : (c₀ : ℤ) * (#P_blk : ℤ) - (c₀ : ℤ) * (#P_open : ℤ) ≤ (M : ℤ) * (#S : ℤ) := by
      have ho : (c₀ * #P_blk : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (f x y : ℤ) := by exact_mod_cast hout_ge
      have hi : ∑ x ∈ S, ∑ y ∈ Sᶜ, (f y x : ℤ) ≤ (c₀ * #P_open : ℤ) := by exact_mod_cast hin_le
      linarith [hdiv_le, hcancel_S]
    have hbd : (#P_open : ℤ) + (#P_blk : ℤ) = (#(G.edgeBoundaryFinset S) : ℤ) := by
      exact_mod_cast hP_card_add.trans hP_all_card
    have hgoal : (c₀ : ℤ) * (#(G.edgeBoundaryFinset S) : ℤ) ≤
        (M : ℤ) * (#S : ℤ) + 2 * (c₀ : ℤ) * (#P_open : ℤ) := by nlinarith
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
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := (div_pos (by positivity) hβ).trans_le hc₀
  have hc₀β : 4 * (M : ℝ) ≤ (c₀ : ℝ) * β := (div_le_iff₀ hβ).mp hc₀
  have hexp_S : β * (#S : ℝ) ≤ (#(G.edgeBoundaryFinset S) : ℝ) :=
    (isEdgeExpander_iff.mp hexp) S hS_pos hS_half
  have hflow_real : (c₀ : ℝ) * (#(G.edgeBoundaryFinset S) : ℝ) ≤
      (M : ℝ) * (#S : ℝ) + 2 * (c₀ : ℝ) * (#P_open : ℝ) := by exact_mod_cast hflow_ineq
  have hopen_real : (β / 4) * (#S : ℝ) ≤ (#P_open : ℝ) := by
    have hmul : (c₀ : ℝ) * (β * (#S : ℝ)) ≤
        (M : ℝ) * (#S : ℝ) + 2 * (c₀ : ℝ) * (#P_open : ℝ) :=
      (mul_le_mul_of_nonneg_left hexp_S hc₀_pos.le).trans hflow_real
    have hS_nn : (0 : ℝ) ≤ (#S : ℝ) := Nat.cast_nonneg _
    have h3 : ((c₀ : ℝ) * β / 2) * (#S : ℝ) ≤ 2 * (c₀ : ℝ) * (#P_open : ℝ) := by nlinarith
    nlinarith
  have hN_real : (β / (4 * (G.maxDegree : ℝ))) * (#S : ℝ) ≤ (#N : ℝ) := by
    have hdeg_real : (#P_open : ℝ) ≤ (G.maxDegree : ℝ) * (#N : ℝ) := by exact_mod_cast hopen_le_deg
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [hcard_union, Nat.cast_add]
  linarith

private lemma two_mul_card_bResBall_gt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) {M : ℕ} (hM : 1 ≤ M)
    {A R : V → ℕ} (hA : ∀ v : V, A v ≤ M)
    {c₀ : ℕ} (hc₀ : 4 * (M : ℝ) / β ≤ (c₀ : ℝ)) {f : V → V → ℕ}
    (hf : IsBalancedFlow G A R c₀ f) (x₀ : V) :
    let R₀ : ℕ := ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊
    Fintype.card V < 2 * #(bResBall G c₀ f x₀ R₀) := by
  intro R₀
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
  have hind : ∀ t ≤ R₀, (1 + x) ^ t ≤ (#(bResBall G c₀ f x₀ t) : ℝ) := by
    intro t ht
    induction t with
    | zero => simp [bResBall]
    | succ k ih =>
      have hkR : k ≤ R₀ := Nat.le_of_succ_le ht
      have hsub := bResBall_mono G c₀ f x₀ hkR
      have hk_half : 2 * #(bResBall G c₀ f x₀ k) ≤ Fintype.card V :=
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hle
      have hk_pos : 0 < #(bResBall G c₀ f x₀ k) :=
        Finset.card_pos.mpr ⟨x₀, self_mem_bResBall G c₀ f x₀ k⟩
      have hstep := card_bResStep_ge_of_le_half hexp hβ hn hM hA hc₀ hf hk_pos hk_half
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih hkR) (by linarith)).trans hstep
  let nR : ℝ := (Fintype.card V : ℝ)
  have hn2 : (2 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hR_ge : 16 * (G.maxDegree : ℝ) * Real.log nR / β ≤ (R₀ : ℝ) := Nat.le_ceil _
  have hprod_ge : 2 * Real.log nR ≤ (R₀ : ℝ) * (x / 2) := by
    have h1 : (16 * (G.maxDegree : ℝ) * Real.log nR / β) * (x / 2) = 2 * Real.log nR := by
      dsimp only [x]
      field_simp [hβ.ne', hΔ_pos.ne']
      ring
    nlinarith [mul_le_mul_of_nonneg_right hR_ge (show 0 ≤ x / 2 by linarith)]
  have hexp_pow : nR ^ 2 ≤ (1 + x) ^ R₀ := by
    calc
      nR ^ 2 = Real.exp (2 * Real.log nR) := by
        rw [two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
      _ ≤ Real.exp ((R₀ : ℝ) * (x / 2)) := Real.exp_le_exp.mpr hprod_ge
      _ = (Real.exp (x / 2)) ^ R₀ := by rw [← Real.exp_nat_mul]
      _ ≤ (1 + x) ^ R₀ := pow_le_pow_left₀ (Real.exp_pos _).le (bExp_half_le_one_add hx0.le hx1) R₀
  have hcard_le : (#(bResBall G c₀ f x₀ R₀) : ℝ) ≤ nR := by
    dsimp only [nR]
    exact_mod_cast Finset.card_le_univ _
  have hcomb : nR ^ 2 ≤ nR := hexp_pow.trans ((hind R₀ le_rfl).trans hcard_le)
  nlinarith

private def bAugArc {V : Type*} [DecidableEq V] (f : V → V → ℕ) (u v : V) : V → V → ℕ :=
  fun x y ↦
    if 0 < f v u then
      if x = v ∧ y = u then f v u - 1 else f x y
    else
      if x = u ∧ y = v then f u v + 1 else f x y

private lemma bAugArc_apply_of_sym2_ne {V : Type*} [DecidableEq V]
    (f : V → V → ℕ) {u v x y : V} (hne : s(x, y) ≠ s(u, v)) :
    bAugArc f u v x y = f x y := by
  have h1 : ¬ (x = v ∧ y = u) := fun ⟨rfl, rfl⟩ ↦ hne Sym2.eq_swap
  have h2 : ¬ (x = u ∧ y = v) := fun ⟨rfl, rfl⟩ ↦ hne rfl
  simp [bAugArc, h1, h2]

private lemma bResAdj_augArc_iff_of_sym2_ne {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) {u v a b : V} (hne : s(a, b) ≠ s(u, v)) :
    bResAdj G c₀ (bAugArc f u v) a b ↔ bResAdj G c₀ f a b := by
  have hne' : s(b, a) ≠ s(u, v) := by rwa [Sym2.eq_swap]
  simp only [bResAdj, bAugArc_apply_of_sym2_ne f hne, bAugArc_apply_of_sym2_ne f hne']

private lemma bSum_sum_ite_and_eq_one {V : Type*} [Fintype V] [DecidableEq V] (u v : V) :
    (∑ x : V, ∑ y : V, if x = u ∧ y = v then 1 else 0) = 1 := by
  have hinner : ∀ x : V, (∑ y : V, if x = u ∧ y = v then 1 else 0) = if x = u then 1 else 0 :=
    fun x ↦ by by_cases hxu : x = u <;> simp [hxu]
  simp [hinner]

private lemma bAugArc_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c₀ : ℕ} {f : V → V → ℕ} {u v : V}
    (hf_adj : ∀ x y, f x y ≠ 0 → G.Adj x y) (hf_cap : ∀ x y, f x y ≤ c₀)
    (hres : bResAdj G c₀ f u v) :
    (∀ x y, bAugArc f u v x y ≠ 0 → G.Adj x y) ∧
    (∀ x y, bAugArc f u v x y ≤ c₀) ∧
    bFlowWeight (bAugArc f u v) ≤ bFlowWeight f + 1 ∧
    ∀ w : V, (∑ y : V, (bAugArc f u v w y : ℤ)) - (∑ x : V, (bAugArc f u v x w : ℤ)) =
      ((∑ y : V, (f w y : ℤ)) - (∑ x : V, (f x w : ℤ))) +
        (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
  obtain ⟨huv_adj, hdisp⟩ := hres
  by_cases hvu_pos : 0 < f v u
  · refine ⟨fun x y hne ↦ ?_, fun x y ↦ ?_, ?_, fun w ↦ ?_⟩
    · simp only [bAugArc, hvu_pos, ↓reduceIte] at hne
      split_ifs at hne with hxy
      · exact hxy.1 ▸ hxy.2 ▸ huv_adj.symm
      · exact hf_adj x y hne
    · simp only [bAugArc, hvu_pos, ↓reduceIte]
      split_ifs with hxy
      · exact (Nat.sub_le _ _).trans (hf_cap v u)
      · exact hf_cap x y
    · refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_).trans (Nat.le_succ _)
      simp only [bAugArc, hvu_pos, ↓reduceIte]
      split_ifs with hxy
      · obtain ⟨rfl, rfl⟩ := hxy; omega
      · exact le_rfl
    · have hout : (∑ y : V, (bAugArc f u v w y : ℤ)) =
          (∑ y : V, (f w y : ℤ)) - (if w = v then 1 else 0) := by
        have ht : ∀ y : V, (bAugArc f u v w y : ℤ) =
            (f w y : ℤ) - (if w = v ∧ y = u then 1 else 0) := fun y ↦ by
          simp only [bAugArc, hvu_pos, ↓reduceIte]
          split_ifs with hwy
          · obtain ⟨rfl, rfl⟩ := hwy; omega
          · simp
        simp_rw [ht, Finset.sum_sub_distrib]; congr 1; by_cases hwv : w = v <;> simp [hwv]
      have hin : (∑ x : V, (bAugArc f u v x w : ℤ)) =
          (∑ x : V, (f x w : ℤ)) - (if w = u then 1 else 0) := by
        have ht : ∀ x : V, (bAugArc f u v x w : ℤ) =
            (f x w : ℤ) - (if x = v ∧ w = u then 1 else 0) := fun x ↦ by
          simp only [bAugArc, hvu_pos, ↓reduceIte]
          split_ifs with hxw
          · obtain ⟨rfl, rfl⟩ := hxw; omega
          · simp
        simp_rw [ht, Finset.sum_sub_distrib]; congr 1; by_cases hwu : w = u <;> simp [hwu]
      rw [hout, hin]; ring
  · have huv_lt : f u v < c₀ := hdisp.resolve_left hvu_pos
    refine ⟨fun x y hne ↦ ?_, fun x y ↦ ?_, ?_, fun w ↦ ?_⟩
    · simp only [bAugArc, hvu_pos, ↓reduceIte] at hne
      split_ifs at hne with hxy
      · exact hxy.1 ▸ hxy.2 ▸ huv_adj
      · exact hf_adj x y hne
    · simp only [bAugArc, hvu_pos, ↓reduceIte]
      split_ifs with hxy
      · omega
      · exact hf_cap x y
    · have ht : ∀ x y : V, bAugArc f u v x y = f x y + (if x = u ∧ y = v then 1 else 0) :=
        fun x y ↦ by simp only [bAugArc, hvu_pos, ↓reduceIte]; split_ifs with hxy <;> [
          (obtain ⟨rfl, rfl⟩ := hxy; rfl); omega]
      have hsum_eq : bFlowWeight (bAugArc f u v) = bFlowWeight f + 1 := by
        dsimp only [bFlowWeight]; simp_rw [ht, Finset.sum_add_distrib]
        rw [bSum_sum_ite_and_eq_one u v]
      omega
    · have hout : (∑ y : V, (bAugArc f u v w y : ℤ)) =
          (∑ y : V, (f w y : ℤ)) + (if w = u then 1 else 0) := by
        have ht : ∀ y : V, (bAugArc f u v w y : ℤ) =
            (f w y : ℤ) + (if w = u ∧ y = v then 1 else 0) := fun y ↦ by
          simp only [bAugArc, hvu_pos, ↓reduceIte]
          split_ifs with hwy
          · obtain ⟨rfl, rfl⟩ := hwy; push_cast; rfl
          · simp
        simp_rw [ht, Finset.sum_add_distrib]; congr 1; by_cases hwu : w = u <;> simp [hwu]
      have hin : (∑ x : V, (bAugArc f u v x w : ℤ)) =
          (∑ x : V, (f x w : ℤ)) + (if w = v then 1 else 0) := by
        have ht : ∀ x : V, (bAugArc f u v x w : ℤ) =
            (f x w : ℤ) + (if x = u ∧ w = v then 1 else 0) := fun x ↦ by
          simp only [bAugArc, hvu_pos, ↓reduceIte]
          split_ifs with hxw
          · obtain ⟨rfl, rfl⟩ := hxw; push_cast; rfl
          · simp
        simp_rw [ht, Finset.sum_add_distrib]; congr 1; by_cases hwv : w = v <;> simp [hwv]
      rw [hout, hin]; ring

private def bAugChain {V : Type*} [DecidableEq V] (f : V → V → ℕ) : List V → (V → V → ℕ)
  | [] => f
  | [_] => f
  | u :: v :: rest => bAugChain (bAugArc f u v) (v :: rest)

private lemma bChain_sym2_ne_of_notMem {V : Type*} {u v : V} {L : List V}
    (hnotMem : u ∉ L) {a b : V} (ha : a ∈ L) (hb : b ∈ L) :
    s(a, b) ≠ s(u, v) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact hnotMem ha
  · exact hnotMem hb

private lemma bIsChain_imp_of_mem {α : Type*} {R S : α → α → Prop} :
    ∀ {L : List α}, L.IsChain R → (∀ x ∈ L, ∀ y ∈ L, R x y → S x y) → L.IsChain S
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: rs, hc, himp => by
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hc
    exact List.isChain_cons_cons.mpr
      ⟨himp a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self) hab,
        bIsChain_imp_of_mem hrest fun x hx y hy ↦
          himp x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩

private lemma bAugChain_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c₀ : ℕ} :
    ∀ (L : List V) (f : V → V → ℕ) (u z : V),
      L ≠ [] → L.head? = some u → L.getLast? = some z →
      L.Nodup → L.IsChain (bResAdj G c₀ f) →
      (∀ x y, f x y ≠ 0 → G.Adj x y) → (∀ x y, f x y ≤ c₀) →
      (∀ x y, bAugChain f L x y ≠ 0 → G.Adj x y) ∧
      (∀ x y, bAugChain f L x y ≤ c₀) ∧
      bFlowWeight (bAugChain f L) ≤ bFlowWeight f + (L.length - 1) ∧
      ∀ w : V, (∑ y : V, (bAugChain f L w y : ℤ)) - (∑ x : V, (bAugChain f L x w : ℤ)) =
        ((∑ y : V, (f w y : ℤ)) - (∑ x : V, (f x w : ℤ))) +
          (if w = u then 1 else 0) - (if w = z then 1 else 0)
  | [], _, _, _, hne, _, _, _, _, _, _ => (hne rfl).elim
  | [a], f, u, z, _, hhead, hlast, _, _, hf_adj, hf_cap => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    exact ⟨hf_adj, hf_cap, by simp [bAugChain], fun w ↦ by simp [bAugChain]⟩
  | a :: b :: rest, f, u, z, _, hhead, hlast, hnodup, hchain, hf_adj, hf_cap => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlast' : (b :: rest).getLast? = some z := by simpa using hlast
    obtain ⟨ha_notMem, hnodup'⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨hadj1, hcap1, hw1, hdiv1⟩ := bAugArc_props hf_adj hf_cap hab
    have hchain_aug : (b :: rest).IsChain (bResAdj G c₀ (bAugArc f a b)) :=
      bIsChain_imp_of_mem hchain' fun x hx y hy hres ↦
        (bResAdj_augArc_iff_of_sym2_ne G c₀ f
          (bChain_sym2_ne_of_notMem ha_notMem hx hy)).mpr hres
    obtain ⟨hadj2, hcap2, hw2, hdiv2⟩ := bAugChain_props (b :: rest) (bAugArc f a b) b z
      (List.cons_ne_nil b rest) rfl hlast' hnodup' hchain_aug hadj1 hcap1
    refine ⟨hadj2, hcap2, ?_, fun w ↦ ?_⟩
    · dsimp only [bAugChain]
      simp only [List.length_cons, Nat.add_sub_cancel] at hw2 ⊢
      omega
    · dsimp only [bAugChain]
      rw [hdiv2 w, hdiv1 w]
      ring

private lemma exists_nodup_bResChain_of_mem_bResBall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c₀ : ℕ) (f : V → V → ℕ) (x₀ : V) :
    ∀ {t : ℕ} {z : V}, z ∈ bResBall G c₀ f x₀ t →
      ∃ L : List V, L ≠ [] ∧ L.head? = some x₀ ∧ L.getLast? = some z ∧
        L.Nodup ∧ L.IsChain (bResAdj G c₀ f) ∧ L.length - 1 ≤ t := by
  classical
  intro t z hz
  let h_ex : ∃ s : ℕ, z ∈ bResBall G c₀ f x₀ s := ⟨t, hz⟩
  let s₀ := Nat.find h_ex
  have hs₀_le : s₀ ≤ t := Nat.find_min' h_ex hz
  have hs₀_mem : z ∈ bResBall G c₀ f x₀ s₀ := Nat.find_spec h_ex
  have hs₀_min : ∀ r < s₀, z ∉ bResBall G c₀ f x₀ r := fun r hr ↦ Nat.find_min h_ex hr
  suffices ∀ (k : ℕ) (y : V), y ∈ bResBall G c₀ f x₀ k →
      (∀ r < k, y ∉ bResBall G c₀ f x₀ r) →
      ∃ L : List V, L ≠ [] ∧ L.head? = some x₀ ∧ L.getLast? = some y ∧
        L.Nodup ∧ L.IsChain (bResAdj G c₀ f) ∧ L.length = k + 1 ∧
        ∀ w ∈ L, w ∈ bResBall G c₀ f x₀ k by
    obtain ⟨L, h1, h2, h3, h4, h5, hlen, -⟩ := this s₀ z hs₀_mem hs₀_min
    exact ⟨L, h1, h2, h3, h4, h5, by omega⟩
  intro k
  induction k with
  | zero =>
    intro y hy _
    rw [mem_bResBall_zero] at hy
    rcases hy with rfl
    refine ⟨[y], List.cons_ne_nil _ _, rfl, rfl, List.nodup_singleton y,
      List.isChain_singleton _, rfl, fun w hw ↦ ?_⟩
    simp only [List.mem_singleton] at hw
    rcases hw with rfl
    exact self_mem_bResBall G c₀ f w 0
  | succ m ih =>
    intro y hy hy_min
    have hy_not : y ∉ bResBall G c₀ f x₀ m := hy_min m (Nat.lt_succ_self m)
    simp only [bResBall, bResStep, Finset.mem_union, hy_not, false_or, Finset.mem_filter,
      Finset.mem_univ, true_and] at hy
    obtain ⟨x, hx_mem, hxy⟩ := hy
    let hx_ex : ∃ r : ℕ, x ∈ bResBall G c₀ f x₀ r := ⟨m, hx_mem⟩
    let r₀ := Nat.find hx_ex
    have hr₀_le : r₀ ≤ m := Nat.find_min' hx_ex hx_mem
    have hr₀_eq : r₀ = m := by
      by_contra hne
      have hr₀_lt : r₀ < m := lt_of_le_of_ne hr₀_le hne
      have hy_r1 : y ∈ bResBall G c₀ f x₀ (r₀ + 1) := by
        simp only [bResBall, bResStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact Or.inr ⟨x, Nat.find_spec hx_ex, hxy⟩
      exact hy_min (r₀ + 1) (by omega) hy_r1
    have hx_min : ∀ r < m, x ∉ bResBall G c₀ f x₀ r := by
      rw [← hr₀_eq]
      exact fun r hr ↦ Nat.find_min hx_ex hr
    obtain ⟨L, hne, hhead, hlast, hnodup, hchain, hlen, hmem⟩ := ih x hx_mem hx_min
    have hy_notMem_L : y ∉ L := fun hyL ↦ hy_not (hmem y hyL)
    refine ⟨L ++ [y], List.append_ne_nil_of_left_ne_nil hne _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [List.head?_append_of_ne_nil _ hne]
    · simp
    · exact hnodup.append (List.nodup_singleton y) (List.disjoint_singleton.mpr hy_notMem_L)
    · rw [List.isChain_append]
      refine ⟨hchain, List.isChain_singleton _, fun a ha b hb ↦ ?_⟩
      rw [hlast, Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha; subst hb; exact hxy
    · rw [List.length_append, hlen, List.length_singleton]
    · intro w hw
      rcases List.mem_append.mp hw with hwL | hwy
      · exact bResBall_mono G c₀ f x₀ (Nat.le_succ m) (hmem w hwL)
      · simp only [List.mem_singleton] at hwy
        subst hwy
        simp only [bResBall, bResStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact Or.inr ⟨x, hx_mem, hxy⟩

private lemma exists_nodup_subchain {α : Type*} {R : α → α → Prop} :
    ∀ (L : List α) (u z : α), L ≠ [] → L.head? = some u → L.getLast? = some z → L.IsChain R →
      ∃ M : List α, M ≠ [] ∧ M.head? = some u ∧ M.getLast? = some z ∧
        M.Nodup ∧ M.IsChain R ∧ M.length ≤ L.length
  | [], _, _, hne, _, _, _ => (hne rfl).elim
  | [a], u, z, _, hhead, hlast, hchain =>
    ⟨[a], List.cons_ne_nil _ _, hhead, hlast, List.nodup_singleton a, hchain, le_rfl⟩
  | a :: b :: rest, u, z, _, hhead, hlast, hchain => by
    classical
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
    have hlast' : (b :: rest).getLast? = some z := by simpa using hlast
    obtain ⟨M, hMne, hMhead, hMlast, hMnodup, hMchain, hMlen⟩ :=
      exists_nodup_subchain (b :: rest) b z (List.cons_ne_nil _ _) rfl hlast' hchain'
    by_cases haM : a ∈ M
    · obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp haM
      refine ⟨a :: suf, List.cons_ne_nil _ _, rfl, by simpa using hMlast,
        (List.nodup_append.mp hMnodup).2.1, (List.isChain_append.mp hMchain).2.1, ?_⟩
      simp only [List.length_append, List.length_cons] at hMlen ⊢
      omega
    · refine ⟨a :: M, List.cons_ne_nil _ _, rfl, ?_, List.nodup_cons.mpr ⟨haM, hMnodup⟩, ?_, ?_⟩
      · cases M with
        | nil => exact (hMne rfl).elim
        | cons m ms => simpa using hMlast
      · cases M with
        | nil => exact (hMne rfl).elim
        | cons m ms =>
          simp only [List.head?_cons, Option.some.injEq] at hMhead
          subst hMhead
          exact List.isChain_cons_cons.mpr ⟨hab, hMchain⟩
      · simp only [List.length_cons] at hMlen ⊢
        omega

private lemma exists_augmented_balancedFlow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) {M : ℕ} (hM : 1 ≤ M)
    {A R : V → ℕ} (hA : ∀ v : V, A v ≤ M) (hR : ∀ v : V, R v ≤ M)
    {c₀ : ℕ} (hc₀ : 4 * (M : ℝ) / β ≤ (c₀ : ℝ)) {f : V → V → ℕ}
    (hf : IsBalancedFlow G A R c₀ f) (b z : V) :
    let R₀ : ℕ := ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊
    ∃ f' : V → V → ℕ,
      IsBalancedFlow G (fun v ↦ A v + if v = b then 1 else 0)
        (fun v ↦ R v + if v = z then 1 else 0) c₀ f' ∧
      bFlowWeight f' ≤ bFlowWeight f + 2 * R₀ := by
  intro R₀
  let fRev : V → V → ℕ := fun x y ↦ f y x
  have hfRev : IsBalancedFlow G R A c₀ fRev := isBalancedFlow_rev hf
  have hB1 : Fintype.card V < 2 * #(bResBall G c₀ f b R₀) :=
    two_mul_card_bResBall_gt hexp hβ hn hM hA hc₀ hf b
  have hB2 : Fintype.card V < 2 * #(bResBall G c₀ fRev z R₀) :=
    two_mul_card_bResBall_gt hexp hβ hn hM hR hc₀ hfRev z
  have hinter : (bResBall G c₀ f b R₀ ∩ bResBall G c₀ fRev z R₀).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (bResBall G c₀ f b R₀) (bResBall G c₀ fRev z R₀) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle : #(bResBall G c₀ f b R₀ ∪ bResBall G c₀ fRev z R₀) ≤ Fintype.card V :=
      Finset.card_le_univ _
    omega
  obtain ⟨m, hm⟩ := hinter
  obtain ⟨hm1, hm2⟩ := Finset.mem_inter.mp hm
  obtain ⟨L₁, hne1, hhead1, hlast1, _, hchain1, hlen1⟩ :=
    exists_nodup_bResChain_of_mem_bResBall G c₀ f b hm1
  obtain ⟨L₂, hne2, hhead2, hlast2, _, hchain2, hlen2⟩ :=
    exists_nodup_bResChain_of_mem_bResBall G c₀ fRev z hm2
  have hrev_chain : L₂.reverse.IsChain (bResAdj G c₀ f) := by
    rw [List.isChain_reverse]
    exact hchain2.imp fun x y hxy ↦ (bResAdj_rev_iff G c₀ f x y).mp hxy
  have hrev_head : L₂.reverse.head? = some m := by
    rw [List.head?_reverse]; exact hlast2
  have hrev_last : L₂.reverse.getLast? = some z := by
    rw [List.getLast?_reverse]; exact hhead2
  have hrev_ne : L₂.reverse ≠ [] := by simp [hne2]
  cases hrev_eq : L₂.reverse with
  | nil => exact (hrev_ne hrev_eq).elim
  | cons m' tail₂ =>
    rw [hrev_eq] at hrev_head hrev_last hrev_chain
    simp only [List.head?_cons, Option.some.injEq] at hrev_head
    subst hrev_head
    let Ljoin : List V := L₁ ++ tail₂
    have hjoin_ne : Ljoin ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    have hjoin_head : Ljoin.head? = some b := by
      dsimp only [Ljoin]; rwa [List.head?_append_of_ne_nil _ hne1]
    have hjoin_last : Ljoin.getLast? = some z := by
      dsimp only [Ljoin]
      cases tail₂ with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hrev_last
        subst hrev_last
        simpa using hlast1
      | cons t ts =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil t ts)]
        simpa using hrev_last
    have hjoin_chain : Ljoin.IsChain (bResAdj G c₀ f) := by
      dsimp only [Ljoin]
      rw [List.isChain_append]
      cases tail₂ with
      | nil => exact ⟨hchain1, List.isChain_nil, by simp⟩
      | cons t ts =>
        obtain ⟨hmt, hts⟩ := List.isChain_cons_cons.mp hrev_chain
        refine ⟨hchain1, hts, fun u hu v hv ↦ ?_⟩
        rw [hlast1, Option.mem_def, Option.some.injEq] at hu
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        subst hu; subst hv; exact hmt
    have hjoin_len : Ljoin.length - 1 ≤ 2 * R₀ := by
      have hL2len : tail₂.length = L₂.length - 1 := by
        have := congrArg List.length hrev_eq
        simp only [List.length_reverse, List.length_cons] at this
        omega
      have hL1pos : 1 ≤ L₁.length := List.length_pos_of_ne_nil hne1
      dsimp only [Ljoin]
      rw [List.length_append]
      omega
    obtain ⟨L, hne, hhead, hlast, hnodup, hchain, hLle⟩ :=
      exists_nodup_subchain Ljoin b z hjoin_ne hjoin_head hjoin_last hjoin_chain
    obtain ⟨hadj', hcap', hw', hdiv'⟩ :=
      bAugChain_props L f b z hne hhead hlast hnodup hchain hf.1 hf.2.1
    refine ⟨bAugChain f L, ⟨hadj', hcap', fun w ↦ ?_⟩, by omega⟩
    rw [hdiv' w, hf.2.2 w]
    push_cast
    by_cases hwb : w = b <;> by_cases hwz : w = z <;> simp [hwb, hwz] <;> ring

private lemma exists_any_balancedFlow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) {M : ℕ} (hM : 1 ≤ M)
    {c₀ : ℕ} (hc₀ : 4 * (M : ℝ) / β ≤ (c₀ : ℝ)) :
    ∀ (N : ℕ) (A R : V → ℕ),
      (∑ v : V, A v) = N → (∑ v : V, R v) = N →
      (∀ v : V, A v ≤ M) → (∀ v : V, R v ≤ M) →
      ∃ f : V → V → ℕ, IsBalancedFlow G A R c₀ f := by
  intro N
  induction N with
  | zero =>
    intro A R hA_sum hR_sum _ _
    have hA0 : ∀ v : V, A v = 0 := fun v ↦ (Finset.sum_eq_zero_iff.mp hA_sum) v (Finset.mem_univ v)
    have hR0 : ∀ v : V, R v = 0 := fun v ↦ (Finset.sum_eq_zero_iff.mp hR_sum) v (Finset.mem_univ v)
    exact ⟨fun _ _ ↦ 0, fun _ _ h ↦ (h rfl).elim, fun _ _ ↦ Nat.zero_le _,
      fun v ↦ by simp [hA0 v, hR0 v]⟩
  | succ k ih =>
    intro A R hA_sum hR_sum hA_le hR_le
    have hdec : ∀ (X : V → ℕ), (∑ v : V, X v) = k + 1 →
        ∃ b : V, (∀ v : V, (X v - if v = b then 1 else 0) + (if v = b then 1 else 0) = X v) ∧
          (∑ v : V, (X v - if v = b then 1 else 0)) = k := fun X hX ↦ by
      have hne : ∃ b : V, 0 < X b := by
        by_contra hall; push Not at hall
        have hz : ∑ v : V, X v = 0 := Finset.sum_eq_zero fun v _ ↦ Nat.le_zero.mp (hall v); omega
      obtain ⟨b, hb⟩ := hne
      have heq : ∀ v : V, (X v - if v = b then 1 else 0) + (if v = b then 1 else 0) = X v :=
        fun v ↦ by split_ifs with h <;> [subst h; skip] <;> omega
      refine ⟨b, heq, ?_⟩
      have h1 : (∑ v : V, (X v - if v = b then 1 else 0)) + (∑ v : V, if v = b then 1 else 0) =
          ∑ v : V, X v := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ heq v
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1; omega
    obtain ⟨b, hA'_eq, hA'_sum⟩ := hdec A hA_sum
    obtain ⟨z, hR'_eq, hR'_sum⟩ := hdec R hR_sum
    obtain ⟨f, hf⟩ := ih (fun v ↦ A v - if v = b then 1 else 0)
      (fun v ↦ R v - if v = z then 1 else 0) hA'_sum hR'_sum
      (fun v ↦ (Nat.sub_le _ _).trans (hA_le v)) (fun v ↦ (Nat.sub_le _ _).trans (hR_le v))
    obtain ⟨f', hf', -⟩ := exists_augmented_balancedFlow hexp hβ hn hM
      (fun v ↦ (Nat.sub_le _ _).trans (hA_le v)) (fun v ↦ (Nat.sub_le _ _).trans (hR_le v))
      hc₀ hf b z
    refine ⟨f', hf'.1, hf'.2.1, fun v ↦ ?_⟩
    have hv := hf'.2.2 v; dsimp only at hv; rw [hA'_eq v, hR'_eq v] at hv; exact hv

private def bChainToWalk {V : Type*} {G : SimpleGraph V} :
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
    exact (Walk.cons hab (bChainToWalk (b :: rest) b v (List.cons_ne_nil b rest) rfl hlast'
      hchain')).copy hhead rfl

private lemma support_bChainToWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (u v : V) (hne : L ≠ []) (hhead : L.head? = some u)
      (hlast : L.getLast? = some v) (hchain : L.IsChain G.Adj),
      (bChainToWalk L u v hne hhead hlast hchain).support = L
  | [], _, _, hne, _, _, _ => (hne rfl).elim
  | [a], u, v, _, hhead, hlast, _ => by
    dsimp only [bChainToWalk]
    rw [Walk.support_copy, Walk.support_nil]
  | a :: b :: rest, u, v, _, hhead, hlast, hchain => by
    dsimp only [bChainToWalk]
    rw [Walk.support_copy, Walk.support_cons,
      support_bChainToWalk (b :: rest) b v _ rfl _ (List.isChain_cons_cons.mp hchain).2]

private def bWalkDirArcCount {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → V → V → ℕ
  | _, _, Walk.nil, _, _ => 0
  | a, _, @Walk.cons _ _ _ b _ _ q, x, y =>
    (if x = a ∧ y = b then 1 else 0) + bWalkDirArcCount q x y

private lemma sum_bWalkDirArcCount_eq_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), bFlowWeight (bWalkDirArcCount p) = p.length
  | _, _, Walk.nil => by simp [bFlowWeight, bWalkDirArcCount]
  | _, _, @Walk.cons _ _ a b _ _ q => by
    have ih := sum_bWalkDirArcCount_eq_length q
    dsimp only [bFlowWeight, bWalkDirArcCount] at ih ⊢
    simp_rw [Finset.sum_add_distrib]
    rw [bSum_sum_ite_and_eq_one a b, ih, Walk.length_cons, add_comm]

private lemma count_edges_eq_bWalkDirArcCount_add {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {x y : V}, x ≠ y →
      p.edges.count s(x, y) = bWalkDirArcCount p x y + bWalkDirArcCount p y x
  | _, _, Walk.nil, _, _, _ => rfl
  | _, _, @Walk.cons _ _ a b _ _ q, x, y, hxy => by
    rw [Walk.edges_cons]
    dsimp only [bWalkDirArcCount]
    have ih := count_edges_eq_bWalkDirArcCount_add q hxy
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

private lemma div_bWalkDirArcCount {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (w : V),
      (∑ y : V, (bWalkDirArcCount p w y : ℤ)) - (∑ x : V, (bWalkDirArcCount p x w : ℤ)) =
        (if w = u then 1 else 0) - (if w = v then 1 else 0)
  | _, _, Walk.nil, w => by simp [bWalkDirArcCount]
  | _, c, @Walk.cons _ _ a b _ _ q, w => by
    dsimp only [bWalkDirArcCount]
    push_cast
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ y : V, if w = a ∧ y = b then (1 : ℤ) else 0) = if w = a then 1 else 0 := by
      by_cases hwa : w = a <;> simp [hwa]
    have h2 : (∑ x : V, if x = a ∧ w = b then (1 : ℤ) else 0) = if w = b then 1 else 0 := by
      by_cases hwb : w = b <;> simp [hwb]
    have ih := div_bWalkDirArcCount q w
    linarith

private lemma bWalkDirArcCount_chainToWalk_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {f : V → V → ℕ} :
    ∀ (L : List V) (u v : V) (hne : L ≠ []) (hhead : L.head? = some u)
      (hlast : L.getLast? = some v) (_hnodup : L.Nodup) (hchain : L.IsChain G.Adj),
      L.IsChain (fun a b ↦ 0 < f a b) →
      ∀ x y : V, bWalkDirArcCount (bChainToWalk L u v hne hhead hlast hchain) x y ≤ f x y
  | [], _, _, hne, _, _, _, _, _, _, _ => (hne rfl).elim
  | [a], u, v, _, hhead, hlast, _, _, _, _, _ => by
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
    let q := bChainToWalk (b :: rest) b v (List.cons_ne_nil b rest) rfl hlast' hchain'
    have hwalk_eq : bChainToWalk (a :: b :: rest) a v (List.cons_ne_nil _ _) rfl hlast hchain =
        Walk.cons hab_adj q := rfl
    rw [hwalk_eq]
    dsimp only [bWalkDirArcCount]
    have ih := bWalkDirArcCount_chainToWalk_le (b :: rest) b v (List.cons_ne_nil b rest) rfl
      hlast' hnodup' hchain' hpos' x y
    by_cases hxy : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := hxy
      have hq_zero : bWalkDirArcCount q x y = 0 := by
        have hsupp := support_bChainToWalk (y :: rest) y v (List.cons_ne_nil y rest) rfl
          hlast' hchain'
        have hx_not_supp : x ∉ q.support := by rwa [hsupp]
        by_contra hne0
        have hmem_fst : ∀ {s t : V} (w : G.Walk s t) {x' y' : V},
            bWalkDirArcCount w x' y' ≠ 0 → x' ∈ w.support := by
          intro s t w
          induction w with
          | nil => intro _ _ h; exact (h rfl).elim
          | @cons s₁ s₂ s₃ _ w' ihw =>
            intro x' y' h
            dsimp only [bWalkDirArcCount] at h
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

private def bCycleIndicator {V : Type*} [DecidableEq V] : List V → V → V → ℕ
  | [], _, _ => 0
  | [_], _, _ => 0
  | a :: b :: rest, x, y => (if x = a ∧ y = b then 1 else 0) + bCycleIndicator (b :: rest) x y

private lemma bCycleIndicator_le_of_nodup_append_head {V : Type*} [DecidableEq V]
    {f : V → V → ℕ} :
    ∀ (L : List V) (u : V), L.Nodup → (L ++ [u]).IsChain (fun a b ↦ 0 < f a b) →
      ∀ x y : V, bCycleIndicator (L ++ [u]) x y ≤ f x y
  | [], _, _, _, _, _ => Nat.zero_le _
  | [a], u, _, hchain, x, y => by
    obtain ⟨hau, _⟩ := List.isChain_cons_cons.mp hchain
    dsimp only [List.singleton_append, bCycleIndicator]
    by_cases hxy : x = a ∧ y = u
    · obtain ⟨rfl, rfl⟩ := hxy; simp only [and_self, ↓reduceIte, add_zero]; exact hau
    · simp [hxy]
  | a :: b :: rest, u, hnodup, hchain, x, y => by
    obtain ⟨ha_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    simp only [List.cons_append] at hchain ⊢
    obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
    dsimp only [bCycleIndicator]
    have ih := bCycleIndicator_le_of_nodup_append_head (b :: rest) u hnodup' hchain' x y
    by_cases hxy : x = a ∧ y = b
    · rcases hxy with ⟨rfl, rfl⟩
      have hzero : ∀ (M : List V), x ∉ M → ∀ z : V, bCycleIndicator (M ++ [z]) x y = 0 := by
        intro M hnot z
        induction M with
        | nil => rfl
        | cons m ms ihm =>
          obtain ⟨hxm, hxms⟩ := not_or.mp (mt List.mem_cons.mpr hnot)
          cases ms with
          | nil => dsimp only [List.singleton_append, bCycleIndicator]; simp [hxm]
          | cons m₂ ms' =>
            have ihm' := ihm hxms; simp only [List.cons_append] at ihm' ⊢
            dsimp only [bCycleIndicator]; rw [ihm']; simp [hxm]
      have h0 := hzero (y :: rest) ha_not u
      simp only [List.cons_append] at h0
      rw [h0]; simp only [and_self, ↓reduceIte, add_zero]; exact hab
    · simp only [hxy, ↓reduceIte, zero_add]; exact ih

private lemma div_bCycleIndicator {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (u : V) (rest : List V) (v w : V),
      (∑ y : V, (bCycleIndicator ((u :: rest) ++ [v]) w y : ℤ)) -
        (∑ x : V, (bCycleIndicator ((u :: rest) ++ [v]) x w : ℤ)) =
        (if w = u then 1 else 0) - (if w = v then 1 else 0)
  | u, [], v, w => by
    dsimp only [List.singleton_append, bCycleIndicator]; push_cast
    have h1 : (∑ y : V, ((if w = u ∧ y = v then (1 : ℤ) else 0) + 0)) =
        if w = u then 1 else 0 := by by_cases hwu : w = u <;> simp [hwu]
    have h2 : (∑ x : V, ((if x = u ∧ w = v then (1 : ℤ) else 0) + 0)) =
        if w = v then 1 else 0 := by by_cases hwv : w = v <;> simp [hwv]
    rw [h1, h2]
  | u, b :: rs, v, w => by
    simp only [List.cons_append]; dsimp only [bCycleIndicator]
    push_cast; simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ y : V, if w = u ∧ y = b then (1 : ℤ) else 0) = if w = u then 1 else 0 := by
      by_cases hwu : w = u <;> simp [hwu]
    have h2 : (∑ x : V, if x = u ∧ w = b then (1 : ℤ) else 0) = if w = b then 1 else 0 := by
      by_cases hwb : w = b <;> simp [hwb]
    have ih := div_bCycleIndicator b rs v w
    simp only [List.cons_append] at ih; linarith

private lemma bFlowWeight_cycleIndicator_pos {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (rest : List V) (v : V) :
    1 ≤ bFlowWeight (bCycleIndicator ((u :: rest) ++ [v])) := by
  dsimp only [bFlowWeight]
  cases rest with
  | nil =>
    dsimp only [List.singleton_append, bCycleIndicator]; simp_rw [Nat.add_zero]
    rw [bSum_sum_ite_and_eq_one u v]
  | cons b rs =>
    simp only [List.cons_append]; dsimp only [bCycleIndicator]
    simp_rw [Finset.sum_add_distrib]; rw [bSum_sum_ite_and_eq_one u b]; omega

private lemma antisymm_and_acyclic_of_min_bFlowWeight {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A R : V → ℕ} {c₀ : ℕ} {f : V → V → ℕ}
    (hf : IsBalancedFlow G A R c₀ f)
    (hmin : ∀ f' : V → V → ℕ, IsBalancedFlow G A R c₀ f' → bFlowWeight f ≤ bFlowWeight f') :
    (∀ x y : V, f x y = 0 ∨ f y x = 0) ∧
    ∀ (u : V) (rest : List V), (u :: rest).Nodup →
      ((u :: rest) ++ [u]).IsChain (fun a b ↦ 0 < f a b) → False := by
  classical
  have hacyc : ∀ (u : V) (rest : List V), (u :: rest).Nodup →
      ((u :: rest) ++ [u]).IsChain (fun a b ↦ 0 < f a b) → False := fun u rest hnodup hchain ↦ by
    let c : V → V → ℕ := bCycleIndicator ((u :: rest) ++ [u])
    have hc_le : ∀ x y : V, c x y ≤ f x y :=
      bCycleIndicator_le_of_nodup_append_head (u :: rest) u hnodup hchain
    let f' : V → V → ℕ := fun x y ↦ f x y - c x y
    have hf'_valid : IsBalancedFlow G A R c₀ f' := by
      refine ⟨fun x y hne ↦ hf.1 x y fun h0 ↦ hne (by simp [f', h0]),
        fun x y ↦ (Nat.sub_le _ _).trans (hf.2.1 x y), fun w ↦ ?_⟩
      have hcast : ∀ x y : V, (f' x y : ℤ) = (f x y : ℤ) - (c x y : ℤ) :=
        fun x y ↦ Int.ofNat_sub (hc_le x y)
      simp_rw [hcast, Finset.sum_sub_distrib]
      have hc_div := div_bCycleIndicator u rest u w
      dsimp only [c]; linarith [hf.2.2 w]
    have hw_add : bFlowWeight f' + bFlowWeight c = bFlowWeight f := by
      dsimp only [bFlowWeight]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ Nat.sub_add_cancel (hc_le x y)
    have hc_pos : 1 ≤ bFlowWeight c := bFlowWeight_cycleIndicator_pos u rest u
    have hmin_le := hmin f' hf'_valid
    omega
  refine ⟨fun u v ↦ ?_, hacyc⟩
  by_contra hboth
  push Not at hboth
  have huv_ne : u ≠ v := G.ne_of_adj (hf.1 u v hboth.1)
  exact hacyc u [v] (by simp [huv_ne]) (by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    exact ⟨Nat.pos_of_ne_zero hboth.1, Nat.pos_of_ne_zero hboth.2⟩)

private lemma bExtendPosChain_spec {V : Type*} [Fintype V] (f : V → V → ℕ) (b : V) :
    ∀ (fuel : ℕ) (L : List V),
      L ≠ [] → L.head? = some b → L.Nodup → L.IsChain (fun x y ↦ 0 < f x y) →
      Fintype.card V + 1 ≤ fuel + L.length →
      ∃ (L' : List V) (z : V),
        L' ≠ [] ∧ L'.head? = some b ∧ L'.getLast? = some z ∧ L'.Nodup ∧
        L'.IsChain (fun x y ↦ 0 < f x y) ∧ ∀ y : V, y ∉ L' → f z y = 0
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
        rw [List.length_append, List.length_singleton]; omega
      exact bExtendPosChain_spec f b fuel (L ++ [y]) hne' hhead' hnodup' hchain' hcard'
    · refine ⟨L, z, hne, hhead, hz, hnodup, hchain, fun y hy ↦ ?_⟩
      by_contra hne0
      exact h ⟨y, hy, Nat.pos_of_ne_zero hne0⟩

private lemma bChain_exists_prev_pos {V : Type*} (f : V → V → ℕ) (z : V) :
    ∀ (M : List V), 2 ≤ M.length → M.getLast? = some z →
      M.IsChain (fun a c ↦ 0 < f a c) → ∃ prev : V, 0 < f prev z
  | [], hlen, _, _ => by simp at hlen
  | [_], hlen, _, _ => by simp at hlen
  | [m₁, _], _, hl, hc => by
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact ⟨m₁, (List.isChain_cons_cons.mp hc).1⟩
  | _ :: m₂ :: m₃ :: ms, _, hl, hc =>
    bChain_exists_prev_pos f z (m₂ :: m₃ :: ms) (by simp) (by simpa using hl)
      (List.isChain_cons_cons.mp hc).2

private lemma bDeadEnd_all_zero_of_acyclic {V : Type*} {f : V → V → ℕ} {L : List V} {z : V}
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

private lemma decompose_acyclic_balancedFlow {V ι : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c₀ : ℕ} (src dst : ι → V) :
    ∀ (k : ℕ) (I₁ I₂ : Finset ι) (f : V → V → ℕ),
      #I₁ = k → #I₂ = k →
      IsBalancedFlow G (fun v ↦ #(I₁.filter fun i ↦ src i = v))
        (fun v ↦ #(I₂.filter fun j ↦ dst j = v)) c₀ f →
      (∀ (u : V) (rest : List V), (u :: rest).Nodup →
        ((u :: rest) ++ [u]).IsChain (fun a b ↦ 0 < f a b) → False) →
      ∃ (σ : I₁ ≃ I₂) (P : ∀ i : I₁, G.Path (src i.1) (dst (σ i).1)),
        ∀ x y : V, f x y = ∑ i : I₁, bWalkDirArcCount (P i).1 x y := by
  classical
  intro k
  induction k with
  | zero =>
    intro I₁ I₂ f h1 h2 hf hacyc
    have hI1 : I₁ = ∅ := Finset.card_eq_zero.mp h1
    have hI2 : I₂ = ∅ := Finset.card_eq_zero.mp h2
    subst hI1; subst hI2
    have hf_zero : ∀ x y : V, f x y = 0 := by
      intro x y
      by_contra hne0
      obtain ⟨L', z, hne, hhead, hlast, hnodup, hchain, hdead⟩ :=
        bExtendPosChain_spec f y (Fintype.card V) [y] (List.cons_ne_nil _ _) rfl
          (List.nodup_singleton y) (List.isChain_singleton _) (by simp)
      have hall_zero : ∀ w : V, f z w = 0 :=
        bDeadEnd_all_zero_of_acyclic hlast hnodup hchain hdead hacyc
      have hdiv_z := hf.2.2 z
      simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, sub_self, hall_zero,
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
            bChain_exists_prev_pos f z (first :: snd :: rs) (by simp) hlast hchain
          exact absurd (hin_zero prev) (ne_of_gt hprev_pos)
    refine ⟨Equiv.refl _, fun i ↦ (Finset.notMem_empty i.1 i.2).elim, fun x y ↦ ?_⟩
    simp [hf_zero x y]
  | succ m ih =>
    intro I₁ I₂ f h1 h2 hf hacyc
    have hcard_erase : ∀ {S : Finset ι} {g : ι → V} {a : ι} (ha : a ∈ S) (w : V),
        (#((S.erase a).filter fun i ↦ g i = w) : ℤ) =
          (#(S.filter fun i ↦ g i = w) : ℤ) - if w = g a then 1 else 0 := by
      intro S g a ha w
      by_cases hwg : w = g a
      · subst hwg
        have hmem : a ∈ S.filter fun i ↦ g i = g a := Finset.mem_filter.mpr ⟨ha, rfl⟩
        have heq : (S.erase a).filter (fun i ↦ g i = g a) =
            (S.filter fun i ↦ g i = g a).erase a := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem hmem]
        have hpos : 1 ≤ #(S.filter fun i ↦ g i = g a) := Finset.card_pos.mpr ⟨a, hmem⟩
        simp only [↓reduceIte]; omega
      · have heq : (S.erase a).filter (fun i ↦ g i = w) = S.filter fun i ↦ g i = w := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hi⟩, hg⟩ ↦ ⟨hi, hg⟩,
            fun ⟨hi, hg⟩ ↦ ⟨⟨fun hia ↦ hwg (hia ▸ hg).symm, hi⟩, hg⟩⟩
        rw [heq]; simp [hwg]
    have hstep : ∃ (i₀ : ι) (j₀ : ι) (hi₀ : i₀ ∈ I₁) (hj₀ : j₀ ∈ I₂)
        (P₀ : G.Path (src i₀) (dst j₀)),
        ∀ x y : V, bWalkDirArcCount P₀.1 x y ≤ f x y := by
      by_cases hmatch : ∃ i₀ ∈ I₁, ∃ j₀ ∈ I₂, src i₀ = dst j₀
      · obtain ⟨i₀, hi₀, j₀, hj₀, heq⟩ := hmatch
        have hnil0 : ∀ {u v : V} (h : u = v) (x y : V),
            bWalkDirArcCount (Walk.nil.copy rfl h : G.Walk u v) x y = 0 := by
          rintro u _ rfl _ _; rfl
        exact ⟨i₀, j₀, hi₀, hj₀,
          ⟨Walk.nil.copy rfl heq, (Walk.isPath_copy _ _ _).mpr Walk.IsPath.nil⟩,
          fun x y ↦ by rw [hnil0 heq x y]; exact Nat.zero_le _⟩
      · push Not at hmatch
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < #I₁)
        let b := src i₀
        obtain ⟨L, z, hne, hhead, hlast, hnodup, hchain, hdead⟩ :=
          bExtendPosChain_spec f b (Fintype.card V) [b] (List.cons_ne_nil _ _) rfl
            (List.nodup_singleton b) (List.isChain_singleton _) (by simp)
        have hall_zero : ∀ w : V, f z w = 0 :=
          bDeadEnd_all_zero_of_acyclic hlast hnodup hchain hdead hacyc
        have hb_src_pos : 0 < #(I₁.filter fun i ↦ src i = b) :=
          Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, rfl⟩⟩
        have hb_dst_zero : #(I₂.filter fun j ↦ dst j = b) = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hdj
          exact hmatch i₀ hi₀ j hj hdj.symm
        have hzb_ne : z ≠ b := by
          intro hzb
          have hdiv := hf.2.2 b
          have hall_b : ∀ w : V, f b w = 0 := fun w ↦ hzb ▸ hall_zero w
          simp only [hall_b, Nat.cast_zero, Finset.sum_const_zero, zero_sub,
            hb_dst_zero, sub_zero] at hdiv
          have hnonneg : (0 : ℤ) ≤ ∑ x : V, (f x b : ℤ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          have hb1 : (1 : ℤ) ≤ (#(I₁.filter fun i ↦ src i = b) : ℤ) := by
            exact_mod_cast hb_src_pos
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
              exact bChain_exists_prev_pos f z (b :: snd :: rs) (by simp) hlast hchain
        obtain ⟨prev, hprev_pos⟩ := hin_pos
        have hz_dst_pos : 0 < #(I₂.filter fun j ↦ dst j = z) := by
          have hdiv := hf.2.2 z
          have hin_ge1 : (1 : ℤ) ≤ ∑ x : V, (f x z : ℤ) := by
            have hle := Finset.single_le_sum (f := fun x ↦ (f x z : ℤ))
              (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ prev)
            have hp : (1 : ℤ) ≤ (f prev z : ℤ) := by exact_mod_cast hprev_pos
            linarith
          simp only [hall_zero, Nat.cast_zero, Finset.sum_const_zero, zero_sub] at hdiv
          have hsrc_nn : (0 : ℤ) ≤ (#(I₁.filter fun i ↦ src i = z) : ℤ) := Nat.cast_nonneg _
          omega
        obtain ⟨j₀, hj₀_mem⟩ := Finset.card_pos.mp hz_dst_pos
        obtain ⟨hj₀, hdj₀⟩ := Finset.mem_filter.mp hj₀_mem
        have hchain_adj : L.IsChain G.Adj := hchain.imp fun x y hxy ↦ hf.1 x y (ne_of_gt hxy)
        let W₀ : G.Walk (src i₀) (dst j₀) :=
          (bChainToWalk L b z hne hhead hlast hchain_adj).copy rfl hdj₀.symm
        have hW₀_path : W₀.IsPath :=
          (Walk.isPath_copy _ _ _).mpr (Walk.IsPath.mk'
            ((support_bChainToWalk L b z hne hhead hlast hchain_adj).symm ▸ hnodup))
        have hW₀_le : ∀ x y : V, bWalkDirArcCount W₀ x y ≤ f x y := fun x y ↦ by
          have hcopy : bWalkDirArcCount W₀ x y =
              bWalkDirArcCount (bChainToWalk L b z hne hhead hlast hchain_adj) x y := by
            dsimp only [W₀]; cases hdj₀; rfl
          rw [hcopy]
          exact bWalkDirArcCount_chainToWalk_le L b z hne hhead hlast hnodup hchain_adj hchain x y
        exact ⟨i₀, j₀, hi₀, hj₀, ⟨W₀, hW₀_path⟩, hW₀_le⟩
    obtain ⟨i₀, j₀, hi₀, hj₀, P₀, hP₀_le⟩ := hstep
    let f_rem : V → V → ℕ := fun x y ↦ f x y - bWalkDirArcCount P₀.1 x y
    have hf_rem : IsBalancedFlow G (fun v ↦ #((I₁.erase i₀).filter fun i ↦ src i = v))
        (fun v ↦ #((I₂.erase j₀).filter fun j ↦ dst j = v)) c₀ f_rem := by
      refine ⟨fun x y hne ↦ hf.1 x y fun h0 ↦ hne (by simp [f_rem, h0]),
        fun x y ↦ (Nat.sub_le _ _).trans (hf.2.1 x y), fun w ↦ ?_⟩
      have hcast : ∀ x y : V, (f_rem x y : ℤ) = (f x y : ℤ) - (bWalkDirArcCount P₀.1 x y : ℤ) :=
        fun x y ↦ Int.ofNat_sub (hP₀_le x y)
      simp_rw [hcast, Finset.sum_sub_distrib]
      have hdiv_w := hf.2.2 w; have hdiv_P := div_bWalkDirArcCount P₀.1 w
      rw [hcard_erase hi₀ w, hcard_erase hj₀ w]; linarith
    have hacyc_rem : ∀ (u : V) (rest : List V), (u :: rest).Nodup →
        ((u :: rest) ++ [u]).IsChain (fun a c ↦ 0 < f_rem a c) → False :=
      fun u rest hnd hch ↦ hacyc u rest hnd
        (hch.imp fun x y hxy ↦ lt_of_lt_of_le hxy (Nat.sub_le _ _))
    have h1' : #(I₁.erase i₀) = m := by rw [Finset.card_erase_of_mem hi₀]; omega
    have h2' : #(I₂.erase j₀) = m := by rw [Finset.card_erase_of_mem hj₀]; omega
    obtain ⟨σ₀, P_rem, hf_rem_eq⟩ := ih (I₁.erase i₀) (I₂.erase j₀) f_rem h1' h2' hf_rem hacyc_rem
    let σ_toFun : I₁ → I₂ := fun i ↦
      if hi : i.1 = i₀ then ⟨j₀, hj₀⟩
      else ⟨(σ₀ ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩).1,
        Finset.erase_subset j₀ I₂ (σ₀ ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩).2⟩
    let σ_invFun : I₂ → I₁ := fun j ↦
      if hj : j.1 = j₀ then ⟨i₀, hi₀⟩
      else ⟨(σ₀.symm ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩).1,
        Finset.erase_subset i₀ I₁ (σ₀.symm ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩).2⟩
    have hσ_left : Function.LeftInverse σ_invFun σ_toFun := fun i ↦ by
      dsimp only [σ_toFun, σ_invFun]
      by_cases hi : i.1 = i₀
      · simp [hi, Subtype.ext_iff]
      · simp only [hi, ↓reduceDIte]
        have hne_j : (σ₀ ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩).1 ≠ j₀ :=
          (Finset.mem_erase.mp (σ₀ ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩).2).1
        simp only [hne_j, ↓reduceDIte]
        exact Subtype.ext (by simp)
    have hσ_right : Function.RightInverse σ_invFun σ_toFun := fun j ↦ by
      dsimp only [σ_toFun, σ_invFun]
      by_cases hj : j.1 = j₀
      · simp [hj, Subtype.ext_iff]
      · simp only [hj, ↓reduceDIte]
        have hne_i : (σ₀.symm ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩).1 ≠ i₀ :=
          (Finset.mem_erase.mp (σ₀.symm ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩).2).1
        simp only [hne_i, ↓reduceDIte]
        exact Subtype.ext (by simp)
    let σ : I₁ ≃ I₂ := ⟨σ_toFun, σ_invFun, hσ_left, hσ_right⟩
    let P : ∀ i : I₁, G.Path (src i.1) (dst (σ i).1) := fun i ↦
      if hi : i.1 = i₀ then
        ⟨P₀.1.copy (congrArg src hi.symm) (by simp [σ, σ_toFun, hi]),
          (Walk.isPath_copy _ _ _).mpr P₀.2⟩
      else
        ⟨(P_rem ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩).1.copy rfl (by simp [σ, σ_toFun, hi]),
          (Walk.isPath_copy _ _ _).mpr (P_rem ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩).2⟩
    refine ⟨σ, P, fun x y ↦ ?_⟩
    have hwalk_copy_arc : ∀ {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (hu : u₁ = u₂) (hv : v₁ = v₂),
        bWalkDirArcCount (p.copy hu hv) x y = bWalkDirArcCount p x y := by
      intro _ _ _ _ p hu hv; subst hu; subst hv; rfl
    have hsum_sub : ∀ (S : Finset ι) (g : S → ℕ),
        (∑ a : S, g a) = ∑ i ∈ S, if hi : i ∈ S then g ⟨i, hi⟩ else 0 := fun S g ↦
      Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ a.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) (fun a _ ↦ by simp [a.2])
    have hsum_split : (∑ i : I₁, bWalkDirArcCount (P i).1 x y) =
        bWalkDirArcCount P₀.1 x y + ∑ i : I₁.erase i₀, bWalkDirArcCount (P_rem i).1 x y := by
      rw [hsum_sub I₁, ← Finset.add_sum_erase I₁ _ hi₀, hsum_sub (I₁.erase i₀)]
      congr 1
      · simp only [hi₀, ↓reduceDIte]
        dsimp only [P]
        simp only [↓reduceDIte, hwalk_copy_arc]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hine, hiI⟩ := Finset.mem_erase.mp hi
        simp only [hi, hiI, ↓reduceDIte]
        dsimp only [P]
        simp only [hine, ↓reduceDIte, hwalk_copy_arc]
    rw [hsum_split, ← hf_rem_eq x y]
    exact (Nat.add_sub_of_le (hP₀_le x y)).symm

/-- **Short-Path Balanced Integral Flow Lemma**: on any finite `β`-edge-expander `G` (`0 < β`) with
`2 ≤ Fintype.card V`, every finite commodity family `src, dst : ι → V` whose source and target
vertex multiplicities are each at most `M` (`1 ≤ M`) admits a permutation `π : Equiv.Perm ι` and
simple paths `P i : G.Path (src i) (dst (π i))` of hop length at most
`2 * ⌈16 * G.maxDegree * log |V| / β⌉₊` and undirected edge congestion at most `⌈4 * M / β⌉₊`. -/
theorem exists_short_balanced_paths {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) {M : ℕ} (hM : 1 ≤ M)
    (src dst : ι → V)
    (hsrc : ∀ v : V, #(univ.filter fun i : ι ↦ src i = v) ≤ M)
    (hdst : ∀ v : V, #(univ.filter fun i : ι ↦ dst i = v) ≤ M) :
    ∃ (π : Equiv.Perm ι) (P : ∀ i : ι, G.Path (src i) (dst (π i))),
      (∀ i : ι, (P i).1.length ≤
        2 * ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊) ∧
      ∀ e : Sym2 V, (∑ i : ι, (P i).1.edges.count e) ≤ ⌈4 * (M : ℝ) / β⌉₊ := by
  classical
  let c₀ : ℕ := ⌈4 * (M : ℝ) / β⌉₊
  let R₀ : ℕ := ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊
  have hc₀ : 4 * (M : ℝ) / β ≤ (c₀ : ℝ) := Nat.le_ceil _
  let A : V → ℕ := fun v ↦ #(univ.filter fun i : ι ↦ src i = v)
  let R : V → ℕ := fun v ↦ #(univ.filter fun i : ι ↦ dst i = v)
  have hA_sum : ∑ v : V, A v = Fintype.card ι := by
    dsimp only [A]
    rw [← Finset.card_eq_sum_card_fiberwise (f := src) (t := univ) fun _ _ ↦ Finset.mem_univ _]
    rfl
  have hR_sum : ∑ v : V, R v = Fintype.card ι := by
    dsimp only [R]
    rw [← Finset.card_eq_sum_card_fiberwise (f := dst) (t := univ) fun _ _ ↦ Finset.mem_univ _]
    rfl
  obtain ⟨f₀, hf₀⟩ := exists_any_balancedFlow hexp hβ hn hM hc₀ (Fintype.card ι) A R
    hA_sum hR_sum hsrc hdst
  let P_wt : ℕ → Prop := fun w ↦ ∃ f : V → V → ℕ, IsBalancedFlow G A R c₀ f ∧ bFlowWeight f = w
  have hex_wt : ∃ w : ℕ, P_wt w := ⟨bFlowWeight f₀, f₀, hf₀, rfl⟩
  obtain ⟨f, hf, hfw⟩ := Nat.find_spec hex_wt
  have hmin : ∀ f' : V → V → ℕ, IsBalancedFlow G A R c₀ f' → bFlowWeight f ≤ bFlowWeight f' :=
    fun f' hf' ↦ hfw ▸ Nat.find_min' hex_wt ⟨f', hf', rfl⟩
  obtain ⟨hantisymm, hacyc⟩ := antisymm_and_acyclic_of_min_bFlowWeight hf hmin
  obtain ⟨σ, P_sub, hf_eq⟩ := decompose_acyclic_balancedFlow src dst (Fintype.card ι)
    (univ : Finset ι) (univ : Finset ι) f rfl rfl hf hacyc
  let e_univ : ι ≃ (univ : Finset ι) := (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  let π : Equiv.Perm ι := (e_univ.trans σ).trans e_univ.symm
  let P : ∀ i : ι, G.Path (src i) (dst (π i)) := fun i ↦ P_sub ⟨i, Finset.mem_univ i⟩
  have hf_eq' : ∀ x y : V, f x y = ∑ i : ι, bWalkDirArcCount (P i).1 x y := fun x y ↦ by
    rw [hf_eq x y]
    exact (Fintype.sum_equiv e_univ (fun i ↦ bWalkDirArcCount (P i).1 x y)
      (fun i ↦ bWalkDirArcCount (P_sub i).1 x y) fun _ ↦ rfl).symm
  refine ⟨π, P, fun i₀ ↦ ?_, fun e ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hW_le : ∀ x y : V, bWalkDirArcCount (P i₀).1 x y ≤ f x y := fun x y ↦ by
      rw [hf_eq' x y]
      exact Finset.single_le_sum (f := fun i : ι ↦ bWalkDirArcCount (P i).1 x y)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    let f_rem : V → V → ℕ := fun x y ↦ f x y - bWalkDirArcCount (P i₀).1 x y
    let A' : V → ℕ := fun v ↦ A v - if v = src i₀ then 1 else 0
    let R' : V → ℕ := fun v ↦ R v - if v = dst (π i₀) then 1 else 0
    have hA_pos : 1 ≤ A (src i₀) :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hR_pos : 1 ≤ R (dst (π i₀)) :=
      Finset.card_pos.mpr ⟨π i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hA'_add : ∀ v : V, A' v + (if v = src i₀ then 1 else 0) = A v := fun v ↦ by
      dsimp only [A']; split_ifs with h <;> [rw [h]; skip] <;> omega
    have hR'_add : ∀ v : V, R' v + (if v = dst (π i₀) then 1 else 0) = R v := fun v ↦ by
      dsimp only [R']; split_ifs with h <;> [rw [h]; skip] <;> omega
    have hf_rem : IsBalancedFlow G A' R' c₀ f_rem := by
      refine ⟨fun x y hne ↦ hf.1 x y fun h0 ↦ hne (by simp [f_rem, h0]),
        fun x y ↦ (Nat.sub_le _ _).trans (hf.2.1 x y), fun w ↦ ?_⟩
      have hcast : ∀ x y : V,
          (f_rem x y : ℤ) = (f x y : ℤ) - (bWalkDirArcCount (P i₀).1 x y : ℤ) :=
        fun x y ↦ Int.ofNat_sub (hW_le x y)
      simp_rw [hcast, Finset.sum_sub_distrib]
      have hdiv_w := hf.2.2 w
      have hdiv_P := div_bWalkDirArcCount (P i₀).1 w
      have h1 : (A' w : ℤ) + (if w = src i₀ then 1 else 0) = (A w : ℤ) := by
        exact_mod_cast hA'_add w
      have h2 : (R' w : ℤ) + (if w = dst (π i₀) then 1 else 0) = (R w : ℤ) := by
        exact_mod_cast hR'_add w
      linarith
    have hw_split : bFlowWeight f_rem + (P i₀).1.length = bFlowWeight f := by
      rw [← sum_bWalkDirArcCount_eq_length (P i₀).1]
      dsimp only [bFlowWeight]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ Nat.sub_add_cancel (hW_le x y)
    obtain ⟨f', hf'_aug, hw'⟩ := exists_augmented_balancedFlow hexp hβ hn hM
      (fun v ↦ (Nat.sub_le _ _).trans (hsrc v))
      (fun v ↦ (Nat.sub_le _ _).trans (hdst v)) hc₀ hf_rem (src i₀) (dst (π i₀))
    have hf'_valid : IsBalancedFlow G A R c₀ f' := by
      refine ⟨hf'_aug.1, hf'_aug.2.1, fun w ↦ ?_⟩
      have hv := hf'_aug.2.2 w
      dsimp only at hv
      have h1 : (#(univ.filter fun i : ι ↦ src i = w) - if w = src i₀ then 1 else 0) +
          (if w = src i₀ then 1 else 0) = A w := hA'_add w
      have h2 : (#(univ.filter fun i : ι ↦ dst i = w) - if w = dst (π i₀) then 1 else 0) +
          (if w = dst (π i₀) then 1 else 0) = R w := hR'_add w
      rw [h1, h2] at hv; exact hv
    have hmin_le := hmin f' hf'_valid
    omega
  · induction e using Sym2.inductionOn with
    | _ x y =>
      by_cases hxy : x = y
      · subst hxy
        have hzero : ∀ i : ι, (P i).1.edges.count s(x, x) = 0 := fun i ↦
          List.count_eq_zero.mpr fun hmem ↦
            G.loopless.irrefl x (G.mem_edgeSet.mp (Walk.edges_subset_edgeSet _ hmem))
        simp [hzero]
      · have hcnt : ∀ i : ι, (P i).1.edges.count s(x, y) =
            bWalkDirArcCount (P i).1 x y + bWalkDirArcCount (P i).1 y x :=
          fun i ↦ count_edges_eq_bWalkDirArcCount_add (P i).1 hxy
        simp_rw [hcnt]
        rw [Finset.sum_add_distrib, ← hf_eq' x y, ← hf_eq' y x]
        rcases hantisymm x y with h0 | h0
        · rw [h0, zero_add]; exact hf.2.1 y x
        · rw [h0, add_zero]; exact hf.2.1 x y

/-- **Short-Path Expander Diameter**: on any finite `β`-edge-expander `G` (`0 < β`, `2 ≤ |V|`),
every pair of vertices `u, v : V` is connected by a simple path of hop length at most
`2 * ⌈16 * G.maxDegree * log |V| / β⌉₊`. -/
theorem exists_short_path_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) (u v : V) :
    ∃ p : G.Path u v,
      p.1.length ≤ 2 * ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊ := by
  obtain ⟨π, P, hlen, -⟩ := exists_short_balanced_paths hexp hβ hn (le_refl 1)
    (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
    (fun _ ↦ (Finset.card_filter_le _ _).trans (by simp))
    (fun _ ↦ (Finset.card_filter_le _ _).trans (by simp))
  exact ⟨P 0, hlen 0⟩

/-- **Balanced Matching Paths to a Target Finset**: on any finite `β`-edge-expander `G` (`0 < β`,
`2 ≤ |V|`), given `a : Fin K → V` with vertex multiplicity at most `s` (`1 ≤ s`) and any target
subset `R : Finset V` with `#R = K`, there exist an injective assignment `x : Fin K → V` with
`univ.image x = R` and simple paths `P i : G.Path (a i) (x i)` of hop length at most
`2 * ⌈16 * G.maxDegree * log |V| / β⌉₊` and undirected edge congestion at most `⌈4 * s / β⌉₊`. -/
theorem exists_short_matching_paths_to_finset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) {K s : ℕ} (hs : 1 ≤ s)
    (a : Fin K → V) (ha : ∀ v : V, #(univ.filter fun i : Fin K ↦ a i = v) ≤ s)
    {R : Finset V} (hR : #R = K) :
    ∃ (x : Fin K → V) (P : ∀ i : Fin K, G.Path (a i) (x i)),
      Function.Injective x ∧
      univ.image x = R ∧
      (∀ i : Fin K, (P i).1.length ≤
        2 * ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊) ∧
      ∀ e : Sym2 V, (∑ i : Fin K, (P i).1.edges.count e) ≤ ⌈4 * (s : ℝ) / β⌉₊ := by
  let eR : Fin K ≃ R := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hR)).symm
  let dst : Fin K → V := fun i ↦ (eR i).1
  have hdst_inj : Function.Injective dst := fun i j h ↦ eR.injective (Subtype.ext h)
  have hdst_le : ∀ v : V, #(univ.filter fun i : Fin K ↦ dst i = v) ≤ s := fun v ↦ by
    have hle1 : #(univ.filter fun i : Fin K ↦ dst i = v) ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj ↦
        hdst_inj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    omega
  obtain ⟨π, P, hlen, hcong⟩ := exists_short_balanced_paths hexp hβ hn hs a dst ha hdst_le
  refine ⟨fun i ↦ dst (π i), P, hdst_inj.comp π.injective, ?_, hlen, hcong⟩
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eR (π i)).2,
    fun hv ↦ ⟨π.symm (eR.symm ⟨v, hv⟩), by simp [dst]⟩⟩

/-- **Uniform-Target Short Multi-Path Routing**: on any finite `β`-edge-expander `G` (`0 < β`,
`2 ≤ |V|`), given `a : Fin K → V` with vertex multiplicity at most `s` (`1 ≤ s`) and
`K ≤ Fintype.card V * s`, there exist endpoints `target : Fin K → V → V` and simple paths
`P i u : G.Path (a i) (target i u)` such that every vertex receives exactly `K` endpoints across
all `(i, u) : Fin K × V`, every path has hop length at most
`2 * ⌈16 * G.maxDegree * log |V| / β⌉₊`, and every edge is traversed at most
`⌈4 * (Fintype.card V * s : ℝ) / β⌉₊` times in total. -/
theorem exists_short_uniform_target_paths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hβ : 0 < β) (hn : 2 ≤ Fintype.card V) {K s : ℕ} (hs : 1 ≤ s)
    (a : Fin K → V) (ha : ∀ v : V, #(univ.filter fun i : Fin K ↦ a i = v) ≤ s)
    (hK_le : K ≤ Fintype.card V * s) :
    ∃ (target : Fin K → V → V) (P : ∀ (i : Fin K) (u : V), G.Path (a i) (target i u)),
      (∀ v : V, #(univ.filter fun p : Fin K × V ↦ target p.1 p.2 = v) = K) ∧
      (∀ (i : Fin K) (u : V), (P i u).1.length ≤
        2 * ⌈16 * (G.maxDegree : ℝ) * Real.log (Fintype.card V : ℝ) / β⌉₊) ∧
      ∀ e : Sym2 V,
        (∑ i : Fin K, ∑ u : V, (P i u).1.edges.count e) ≤
          ⌈4 * ((Fintype.card V * s : ℕ) : ℝ) / β⌉₊ := by
  let M : ℕ := Fintype.card V * s
  have hM : 1 ≤ M := Nat.mul_pos (by omega) hs
  let src : Fin K × V → V := fun p ↦ a p.1
  let dst : Fin K × V → V := fun p ↦ p.2
  have hdst_card : ∀ v : V, #(univ.filter fun p : Fin K × V ↦ dst p = v) = K := fun v ↦ by
    have heq : (univ.filter fun p : Fin K × V ↦ dst p = v) =
        (univ : Finset (Fin K)) ×ˢ ({v} : Finset V) := by ext ⟨i, u⟩; simp [dst, eq_comm]
    rw [heq, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ,
      Fintype.card_fin]
  have hsrc : ∀ v : V, #(univ.filter fun p : Fin K × V ↦ src p = v) ≤ M := fun v ↦ by
    have heq : (univ.filter fun p : Fin K × V ↦ src p = v) =
        (univ.filter fun i : Fin K ↦ a i = v) ×ˢ (univ : Finset V) := by ext ⟨i, u⟩; simp [src]
    rw [heq, Finset.card_product, Finset.card_univ, mul_comm]
    exact Nat.mul_le_mul_left _ (ha v)
  obtain ⟨π, P, hlen, hcong⟩ :=
    exists_short_balanced_paths hexp hβ hn hM src dst hsrc fun v ↦ (hdst_card v).le.trans hK_le
  refine ⟨fun i u ↦ dst (π (i, u)), fun i u ↦ P (i, u), fun v ↦ ?_,
    fun i u ↦ hlen (i, u), fun e ↦ ?_⟩
  · trans #(univ.filter fun q : Fin K × V ↦ dst q = v)
    · exact Finset.card_bij (fun p _ ↦ π p)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun q hq ↦ ⟨π.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hq).2⟩, π.apply_symm_apply q⟩)
    · exact hdst_card v
  · rw [← Fintype.sum_prod_type']; exact hcong e

end BalancedFlow

end PaperLib.ExpanderRouting
