module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ArcTransitiveGraph.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.ArcTransitiveGraph.NormalQuotient
public import PaperLib.Meta.Megatheorem
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.GroupTheory.FiniteSimpleGroup.TutteCubic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# $s$-Arc-Transitive Simple Graphs, Praeger's Normal Quotient Theorem, and Tutte–Weiss Bounds

Re-exports the $s$-arc-transitive graph, normal quotient, and Praeger reduction theory (under
standard Lean axioms) from `ArcTransitiveGraph.Basic` and `ArcTransitiveGraph.NormalQuotient`,
establishes base-case witnesses ($K_4$, $K_{3,3}$, $K_5$) and a valency-sharpness
counterexample ($C_4$), proves Tutte's cubic bound (1947, 1959) under standard Lean axioms,
and states Weiss's (1981) `megatheorem` together with its `@[megatheorem_corollary]`
consequences.

## Main declarations

- Re-exported from `ArcTransitiveGraph.Basic`: `SimpleGraph.IsSArc`, `SimpleGraph.SArc`,
  `SimpleGraph.IsGroupSArcTransitive`, `SimpleGraph.IsSArcTransitive`,
  `SimpleGraph.natCard_sArc_eq_of_isRegularOfDegree`, `SimpleGraph.normalQuotient`,
  `MulAction.IsBiQuasiprimitive`.
- Re-exported from `ArcTransitiveGraph.NormalQuotient`:
  `SimpleGraph.not_adj_of_orbitRelQuotient_eq`,
  `SimpleGraph.existsUnique_adj_of_normalQuotient_adj`,
  `SimpleGraph.neighborSetEquivNormalQuotient`, `SimpleGraph.connected_normalQuotient`,
  `SimpleGraph.isRegularOfDegree_normalQuotient`,
  `SimpleGraph.eq_one_of_smul_eq_normalQuotientActionKer`,
  `SimpleGraph.isGroupSArcTransitive_normalQuotient`,
  `SimpleGraph.exists_normalQuotient_quasiprimitive_or_bipartite`.
- Base cases & sharpness: `PaperLib.SimpleGraph.decidableRelCompleteBipartiteGraphAdj`,
  `PaperLib.SimpleGraph.isSArcTransitive_two_completeGraph_fin_add_three`,
  `PaperLib.SimpleGraph.tutte_baseCase_completeGraph_fin_four`,
  `PaperLib.SimpleGraph.tutte_baseCase_completeBipartiteGraph_fin_three`,
  `PaperLib.SimpleGraph.weiss_baseCase_completeGraph_fin_five`,
  `PaperLib.SimpleGraph.isSArcTransitive_cycleGraph_four`,
  `PaperLib.SimpleGraph.tutte_weiss_sharpness_cycleGraph_four`.
- Tutte bound (standard Lean axioms): `PaperLib.SimpleGraph.TutteCubicArcBound`,
  `PaperLib.SimpleGraph.tutteCubicArcBound_iff`, `PaperLib.SimpleGraph.tutte_cubic_sArc_bound`,
  `PaperLib.SimpleGraph.tutteCubicArcBound`,
  `PaperLib.SimpleGraph.le_five_of_isSArcTransitive_cubic`,
  `PaperLib.SimpleGraph.natCard_stabilizer_vert_dvd_forty_eight_of_cubic`.
- Weiss megatheorem & corollaries: `PaperLib.SimpleGraph.WeissSArcBound`,
  `PaperLib.SimpleGraph.weissSArcBound_iff`, `PaperLib.SimpleGraph.weiss_sArc_bound`,
  `PaperLib.SimpleGraph.weissSArcBound`,
  `PaperLib.SimpleGraph.le_seven_of_isGroupSArcTransitive`,
  `PaperLib.SimpleGraph.le_seven_of_isSArcTransitive`,
  `PaperLib.SimpleGraph.weiss_bound_and_praeger_quasiprimitive_reduction`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

/-- Explicit decidability witness for adjacency in `completeBipartiteGraph V W`. -/
@[expose, instance_reducible]
def decidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

private lemma stabilizer_eq_bot_of_isPretransitive {G α : Type*} [Group G] [MulAction G α]
    [MulAction.IsPretransitive G α] {a₀ : α} (h₀ : MulAction.stabilizer G a₀ = ⊥) (a : α) :
    MulAction.stabilizer G a = ⊥ := by
  obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G a₀ a
  rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
  have hconj : k⁻¹ * g * k = 1 := Subgroup.mem_bot.mp <| h₀ ▸ (by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hg, inv_smul_smul])
  simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using
    congrArg (fun x ↦ k * x * k⁻¹) hconj

private lemma exists_perm_fin_add_three_of_pairwise_ne {n : ℕ} {a b c : Fin (n + 3)}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ σ : Equiv.Perm (Fin (n + 3)), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  have h01 : (0 : Fin (n + 3)) ≠ 1 := by simp
  have h02 : (0 : Fin (n + 3)) ≠ 2 := by rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_two]; omega
  have h12 : (1 : Fin (n + 3)) ≠ 2 := by rw [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_two]; omega
  let σ₁ := Equiv.swap (0 : Fin (n + 3)) a
  have hb1 : σ₁.symm b ≠ 0 := fun hEq ↦ hab.symm (by
    have h := congrArg σ₁ hEq; rw [σ₁.apply_symm_apply] at h; dsimp only [σ₁] at h
    rwa [Equiv.swap_apply_left] at h)
  let σ₂ := Equiv.swap (1 : Fin (n + 3)) (σ₁.symm b); let c₂ : Fin (n + 3) := (σ₁ * σ₂).symm c
  have hc0 : c₂ ≠ 0 := fun hEq ↦ hac.symm (by
    have h := congrArg (σ₁ * σ₂) hEq; rw [(σ₁ * σ₂).apply_symm_apply, Equiv.Perm.mul_apply] at h
    dsimp only [σ₁, σ₂] at h
    rwa [Equiv.swap_apply_of_ne_of_ne h01 hb1.symm, Equiv.swap_apply_left] at h)
  have hc1 : c₂ ≠ 1 := fun hEq ↦ hbc.symm (by
    have h := congrArg (σ₁ * σ₂) hEq; rw [(σ₁ * σ₂).apply_symm_apply, Equiv.Perm.mul_apply] at h
    dsimp only [σ₂] at h; rwa [Equiv.swap_apply_left, σ₁.apply_symm_apply] at h)
  refine ⟨σ₁ * σ₂ * Equiv.swap 2 c₂, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, σ₁, σ₂]
    rw [Equiv.swap_apply_of_ne_of_ne h02 hc0.symm,
      Equiv.swap_apply_of_ne_of_ne h01 hb1.symm, Equiv.swap_apply_left]
  · simp only [Equiv.Perm.mul_apply, σ₂]
    rw [Equiv.swap_apply_of_ne_of_ne h12 hc1.symm, Equiv.swap_apply_left, σ₁.apply_symm_apply]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, c₂, Equiv.apply_symm_apply]

/-- Every complete graph $K_{n + 3}$ on `Fin (n + 3)` is $2$-arc-transitive. -/
theorem isSArcTransitive_two_completeGraph_fin_add_three (n : ℕ) :
    (completeGraph (Fin (n + 3))).IsSArcTransitive 2 := by
  let γ₀ : (completeGraph (Fin (n + 3))).SArc 2 := SArc.mk (fun i ↦ ⟨i.val, by omega⟩)
    ⟨fun i ↦ by simp only [top_adj, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega,
      fun i j hij ↦ by simp only [ne_eq, Fin.ext_iff]; omega⟩
  refine ⟨by omega, ⟨γ₀⟩, ⟨fun u v ↦ ⟨⟨Iso.completeGraph (Equiv.swap u v), trivial⟩,
    Equiv.swap_apply_left u v⟩⟩, (MulAction.isPretransitive_iff_base γ₀).mpr fun γ ↦ ?_⟩
  obtain ⟨σ, h0, h1, h2⟩ := exists_perm_fin_add_three_of_pairwise_ne
    (γ.adj_castSucc_succ 0) (γ.adj_castSucc_succ 1) (γ.ne_of_val_add_two_eq rfl)
  exact ⟨⟨Iso.completeGraph σ, trivial⟩, SArc.ext fun i ↦ match i with
    | 0 => h0 | 1 => h1 | 2 => h2⟩

private lemma connected_completeGraph_fin_succ (n : ℕ) :
    (completeGraph (Fin (n + 1))).Connected := Connected.mk fun u v ↦
  if h : u = v then h ▸ Reachable.refl u else ((top_adj u v).mpr h).reachable

/-- Base-case witness 1 (Tutte & Weiss, under standard Lean axioms): $K_4$ is connected,
$3$-regular, $2$-arc-transitive, not $3$-arc-transitive, with trivial $2$-arc stabilizers
and $|G_v| = 6$. -/
theorem tutte_baseCase_completeGraph_fin_four :
    (completeGraph (Fin 4)).Connected ∧ (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (completeGraph (Fin 4)).IsSArcTransitive 2 ∧ ¬ (completeGraph (Fin 4)).IsSArcTransitive 3 ∧
      (∀ γ : (completeGraph (Fin 4)).SArc 2,
        MulAction.stabilizer (⊤ : Subgroup (completeGraph (Fin 4) ≃g completeGraph (Fin 4))) γ =
          ⊥) ∧
      (∀ v : Fin 4, Nat.card (MulAction.stabilizer
        (⊤ : Subgroup (completeGraph (Fin 4) ≃g completeGraph (Fin 4))) v) = 6) := by
  have hreg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    rw [complete_graph_degree, Fintype.card_fin]
  have h2 := isSArcTransitive_two_completeGraph_fin_add_three 1
  have hnot3 : ¬ (completeGraph (Fin 4)).IsSArcTransitive 3 := fun h ↦ by
    obtain ⟨g, hg⟩ := h.2.2.2.exists_smul_eq
      (SArc.mk (fun i : Fin 4 ↦ if i = 3 then 0 else i)
        ⟨by decide, fun i j hij ↦ by revert i j hij; decide⟩)
      (SArc.mk id ⟨by decide, fun i j hij ↦ by revert i j hij; decide⟩)
    have h0 : g.1 0 = 0 := DFunLike.congr_fun hg 0; have h3 : g.1 0 = 3 := DFunLike.congr_fun hg 3
    exact absurd (h0.symm.trans h3) (by decide)
  let γ₀ : (completeGraph (Fin 4)).SArc 2 :=
    ⟨Fin.castSucc, ⟨by decide, fun i j hij ↦ by revert i j hij; decide⟩⟩
  have hstab0 : MulAction.stabilizer
      (⊤ : Subgroup (completeGraph (Fin 4) ≃g completeGraph (Fin 4))) γ₀ = ⊥ := by
    rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
    have h0 : g.1 0 = 0 := DFunLike.congr_fun hg 0; have h1 : g.1 1 = 1 := DFunLike.congr_fun hg 1
    have h2' : g.1 2 = 2 := DFunLike.congr_fun hg 2
    have h3' : g.1 3 = 3 := by
      have hne : g.1 3 ≠ 0 ∧ g.1 3 ≠ 1 ∧ g.1 3 ≠ 2 :=
        ⟨h0 ▸ g.1.injective.ne (by decide), h1 ▸ g.1.injective.ne (by decide),
          h2' ▸ g.1.injective.ne (by decide)⟩
      revert hne; generalize g.1 3 = y; revert y; decide
    exact Subtype.ext (RelIso.ext fun x ↦ match x with | 0 => h0 | 1 => h1 | 2 => h2' | 3 => h3')
  have := h2.2.2.2; have hstab := stabilizer_eq_bot_of_isPretransitive hstab0
  exact ⟨connected_completeGraph_fin_succ 3, hreg, h2, hnot3, hstab, fun v ↦
    natCard_stabilizer_vert_eq_three_mul_two_pow hreg h2
      (fun g γ hg ↦ Subgroup.mem_bot.mp (hstab γ ▸ hg)) v⟩

section

attribute [local instance] decidableRelCompleteBipartiteGraphAdj

/-- Base-case witness 2 (Tutte & Weiss, under standard Lean axioms): $K_{3,3}$ on
`Fin 3 ⊕ Fin 3` is connected, $3$-regular, $3$-arc-transitive, not $4$-arc-transitive, with
trivial $3$-arc stabilizers and $|G_v| = 12$. -/
theorem tutte_baseCase_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsSArcTransitive 3 ∧
      ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsSArcTransitive 4 ∧
      (∀ γ : (completeBipartiteGraph (Fin 3) (Fin 3)).SArc 3,
        MulAction.stabilizer (⊤ : Subgroup (completeBipartiteGraph (Fin 3) (Fin 3) ≃g
          completeBipartiteGraph (Fin 3) (Fin 3))) γ = ⊥) ∧
      (∀ v : Fin 3 ⊕ Fin 3, Nat.card (MulAction.stabilizer
        (⊤ : Subgroup (completeBipartiteGraph (Fin 3) (Fin 3) ≃g
          completeBipartiteGraph (Fin 3) (Fin 3))) v) = 12) := by
  let Γ := completeBipartiteGraph (Fin 3) (Fin 3)
  have hconn : Γ.Connected := Connected.mk fun u v ↦ match u, v with
    | .inl _, .inl _ => (Adj.reachable (Or.inl ⟨rfl, rfl⟩ : Γ.Adj (.inl _) (.inr 0))).trans
        (Adj.reachable (Or.inr ⟨rfl, rfl⟩ : Γ.Adj (.inr 0) (.inl _)))
    | .inl _, .inr _ => Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    | .inr _, .inl _ => Adj.reachable (Or.inr ⟨rfl, rfl⟩)
    | .inr _, .inr _ => (Adj.reachable (Or.inr ⟨rfl, rfl⟩ : Γ.Adj (.inr _) (.inl 0))).trans
        (Adj.reachable (Or.inl ⟨rfl, rfl⟩ : Γ.Adj (.inl 0) (.inr _)))
  have hreg : Γ.IsRegularOfDegree 3 := fun v ↦ by
    rw [← Γ.card_neighborSet_eq_degree]; cases v with
    | inl _ => refine (Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦ match x with
        | .inl _ => False.elim (by simp [Γ] at hx) | .inr j => j,
        fun j ↦ ⟨.inr j, Or.inl ⟨rfl, rfl⟩⟩,
        fun ⟨x, hx⟩ ↦ by cases x with | inl _ => simp [Γ] at hx | inr _ => rfl,
        fun _ ↦ rfl⟩).trans (Fintype.card_fin 3)
    | inr _ => refine (Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦ match x with
        | .inl i => i | .inr _ => False.elim (by simp [Γ] at hx),
        fun i ↦ ⟨.inl i, Or.inr ⟨rfl, rfl⟩⟩,
        fun ⟨x, hx⟩ ↦ by cases x with | inl _ => rfl | inr _ => simp [Γ] at hx,
        fun _ ↦ rfl⟩).trans (Fintype.card_fin 3)
  let swapParts : Γ ≃g Γ :=
    ⟨Equiv.sumComm (Fin 3) (Fin 3), by intro u v; cases u <;> cases v <;> simp [Γ]⟩
  let congrAut (σ τ : Equiv.Perm (Fin 3)) : Γ ≃g Γ :=
    ⟨Equiv.sumCongr σ τ, by intro u v; cases u <;> cases v <;> simp [Γ]⟩
  have hex_perm2 : ∀ {a b : Fin 3}, a ≠ b → ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b := by
    intro a b hab
    have hne : a ≠ -(a + b) ∧ b ≠ -(a + b) := by revert hab; fin_cases a <;> fin_cases b <;> decide
    obtain ⟨σ, h0, h1, _⟩ := exists_perm_fin_add_three_of_pairwise_ne (n := 0) hab hne.2 hne.1
    exact ⟨σ, h0, h1⟩
  let f₀ : Fin 4 → Fin 3 ⊕ Fin 3 := fun i ↦ if (i : ℕ) = 0 then .inl 0 else
    if (i : ℕ) = 1 then .inr 0 else if (i : ℕ) = 2 then .inl 1 else .inr 1
  let γ₀ : Γ.SArc 3 := ⟨f₀, ⟨by decide, fun i j hij ↦ by revert i j hij; decide⟩⟩
  have h3 : Γ.IsSArcTransitive 3 := by
    refine ⟨by omega, ⟨γ₀⟩, ⟨fun u v ↦ match u, v with
      | .inl i, .inl j => ⟨⟨congrAut (Equiv.swap i j) 1, trivial⟩, by simp [congrAut]⟩
      | .inl i, .inr j =>
        ⟨⟨(congrAut (Equiv.swap i j) 1).trans swapParts, trivial⟩, by simp [congrAut, swapParts]⟩
      | .inr i, .inl j =>
        ⟨⟨swapParts.trans (congrAut (Equiv.swap i j) 1), trivial⟩, by simp [congrAut, swapParts]⟩
      | .inr i, .inr j => ⟨⟨congrAut 1 (Equiv.swap i j), trivial⟩, by simp [congrAut]⟩⟩,
      (MulAction.isPretransitive_iff_base γ₀).mpr fun γ ↦ ?_⟩
    have hcase : ∀ (δ : Γ.SArc 3) (a₀ : Fin 3), δ 0 = .inl a₀ →
        ∃ φ : Γ ≃g Γ, φ • γ₀ = δ := fun δ a₀ h0 ↦ by
      have h01 : Γ.Adj (δ 0) (δ 1) := δ.adj_castSucc_succ 0
      have h12 : Γ.Adj (δ 1) (δ 2) := δ.adj_castSucc_succ 1
      have h23 : Γ.Adj (δ 2) (δ 3) := δ.adj_castSucc_succ 2
      have hne02 := δ.ne_of_val_add_two_eq (i := 0) (j := 2) rfl
      have hne13 := δ.ne_of_val_add_two_eq (i := 1) (j := 3) rfl
      rcases h1 : δ 1 with _ | b₀
      · rw [h0, h1] at h01; simp [Γ] at h01
      · rcases h2 : δ 2 with a₁ | _
        · rcases h3' : δ 3 with _ | b₁
          · rw [h2, h3'] at h23; simp [Γ] at h23
          · obtain ⟨σ, hσ0, hσ1⟩ := hex_perm2 (fun h : a₀ = a₁ ↦ hne02 (by rw [h0, h2, h]))
            obtain ⟨τ, hτ0, hτ1⟩ := hex_perm2 (fun h : b₀ = b₁ ↦ hne13 (by rw [h1, h3', h]))
            exact ⟨congrAut σ τ, SArc.ext fun i ↦ match i with
              | 0 => h0.symm ▸ congrArg Sum.inl hσ0 | 1 => h1.symm ▸ congrArg Sum.inr hτ0
              | 2 => h2.symm ▸ congrArg Sum.inl hσ1 | 3 => h3'.symm ▸ congrArg Sum.inr hτ1⟩
        · rw [h1, h2] at h12; simp [Γ] at h12
    rcases h0 : γ 0 with a₀ | b₀
    · obtain ⟨φ, hφ⟩ := hcase γ a₀ h0; exact ⟨⟨φ, trivial⟩, hφ⟩
    · obtain ⟨φ, hφ⟩ := hcase (swapParts • γ) b₀ (by simp [swapParts, h0])
      refine ⟨⟨swapParts * φ, trivial⟩, ?_⟩
      change swapParts • (φ • γ₀) = γ; rw [hφ]
      exact SArc.ext fun i ↦ by
        change Equiv.sumComm _ _ (Equiv.sumComm _ _ (γ i)) = γ i; cases γ i <;> rfl
  have hnot4 : ¬ Γ.IsSArcTransitive 4 := fun h ↦ by
    let g₁ : Fin 5 → Fin 3 ⊕ Fin 3 := fun i ↦ if (i : ℕ) = 0 then .inl 0 else
      if (i : ℕ) = 1 then .inr 0 else if (i : ℕ) = 2 then .inl 1 else
      if (i : ℕ) = 3 then .inr 1 else .inl 0
    let g₂ : Fin 5 → Fin 3 ⊕ Fin 3 := fun i ↦ if (i : ℕ) = 0 then .inl 0 else
      if (i : ℕ) = 1 then .inr 0 else if (i : ℕ) = 2 then .inl 1 else
      if (i : ℕ) = 3 then .inr 1 else .inl 2
    obtain ⟨g, hg⟩ := h.2.2.2.exists_smul_eq
      ⟨g₁, ⟨by decide, fun i j hij ↦ by revert i j hij; decide⟩⟩
      ⟨g₂, ⟨by decide, fun i j hij ↦ by revert i j hij; decide⟩⟩
    have h0 : g.1 (.inl 0) = .inl 0 := DFunLike.congr_fun hg 0
    have h4 : g.1 (.inl 0) = .inl 2 := DFunLike.congr_fun hg 4
    exact absurd (h0.symm.trans h4) (by decide)
  have hstab0 : MulAction.stabilizer (⊤ : Subgroup (Γ ≃g Γ)) γ₀ = ⊥ := by
    rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
    have h0 : g.1 (.inl 0) = .inl 0 := DFunLike.congr_fun hg 0
    have h1 : g.1 (.inr 0) = .inr 0 := DFunLike.congr_fun hg 1
    have h2 : g.1 (.inl 1) = .inl 1 := DFunLike.congr_fun hg 2
    have h3' : g.1 (.inr 1) = .inr 1 := DFunLike.congr_fun hg 3
    have hinl2 : g.1 (.inl 2) = .inl 2 := by
      have hadj : Γ.Adj (g.1 (.inl 2)) (.inr 0) := h1 ▸ g.1.map_rel_iff.mpr (Or.inl ⟨rfl, rfl⟩)
      have hne0 : g.1 (.inl 2) ≠ .inl 0 := h0 ▸ g.1.injective.ne (by decide)
      have hne1 : g.1 (.inl 2) ≠ .inl 1 := h2 ▸ g.1.injective.ne (by decide)
      rcases hx : g.1 (.inl 2) with a | _
      · rw [hx] at hne0 hne1; fin_cases a <;> simp_all
      · rw [hx] at hadj; simp [Γ] at hadj
    have hinr2 : g.1 (.inr 2) = .inr 2 := by
      have hadj : Γ.Adj (.inl 0) (g.1 (.inr 2)) := h0 ▸ g.1.map_rel_iff.mpr (Or.inl ⟨rfl, rfl⟩)
      have hne0 : g.1 (.inr 2) ≠ .inr 0 := h1 ▸ g.1.injective.ne (by decide)
      have hne1 : g.1 (.inr 2) ≠ .inr 1 := h3' ▸ g.1.injective.ne (by decide)
      rcases hx : g.1 (.inr 2) with _ | b
      · rw [hx] at hadj; simp [Γ] at hadj
      · rw [hx] at hne0 hne1; fin_cases b <;> simp_all
    exact Subtype.ext (RelIso.ext fun x ↦ match x with
      | .inl 0 => h0 | .inl 1 => h2 | .inl 2 => hinl2
      | .inr 0 => h1 | .inr 1 => h3' | .inr 2 => hinr2)
  have := h3.2.2.2; have hstab := stabilizer_eq_bot_of_isPretransitive hstab0
  exact ⟨hconn, hreg, h3, hnot4, hstab, fun v ↦
    natCard_stabilizer_vert_eq_three_mul_two_pow hreg h3
      (fun g γ hg ↦ Subgroup.mem_bot.mp (hstab γ ▸ hg)) v⟩

end

/-- Base-case witness 3 (Weiss at $d = 4$, under standard Lean axioms): $K_5$ is connected,
$4$-regular, and $2$-arc-transitive. -/
theorem weiss_baseCase_completeGraph_fin_five :
    (completeGraph (Fin 5)).Connected ∧ (completeGraph (Fin 5)).IsRegularOfDegree 4 ∧
      (completeGraph (Fin 5)).IsSArcTransitive 2 :=
  ⟨connected_completeGraph_fin_succ 4, fun v ↦ by rw [complete_graph_degree, Fintype.card_fin],
    isSArcTransitive_two_completeGraph_fin_add_three 2⟩

/-- The $4$-cycle `cycleGraph 4` is $s$-arc-transitive for every $s \ge 1$. -/
theorem isSArcTransitive_cycleGraph_four {s : ℕ} (hs : 1 ≤ s) :
    (cycleGraph 4).IsSArcTransitive s := by
  let rot (k : Fin 4) : cycleGraph 4 ≃g cycleGraph 4 := ⟨Equiv.addRight k, fun {_ _} ↦ by
    simp only [Equiv.coe_addRight, cycleGraph_adj, add_sub_add_right_eq_sub]⟩
  let refl : cycleGraph 4 ≃g cycleGraph 4 := ⟨Equiv.neg (Fin 4), fun {_ _} ↦ by
    simp only [Equiv.neg_apply, cycleGraph_adj, neg_sub_neg, or_comm]⟩
  let ofN (m : ℕ) : Fin 4 := Fin.ofNat 4 m
  have hofN_succ : ∀ m : ℕ, ofN (m + 1) = ofN m + 1 := fun m ↦ by
    ext; simp only [ofN, Fin.val_ofNat, Fin.val_add, Fin.val_one]; omega
  let γ₀ : (cycleGraph 4).SArc s := SArc.mk (fun i ↦ ofN i.val)
    ⟨fun i ↦ by rw [cycleGraph_adj]; right; simp [hofN_succ],
      fun i j hij hEq ↦ by
        have h : ofN j.val - ofN i.val = 0 := sub_eq_zero.mpr hEq.symm
        rw [← hij, hofN_succ, hofN_succ, add_assoc, add_sub_cancel_left] at h
        exact absurd h (by decide)⟩
  have hstep : ∀ (δ : (cycleGraph 4).SArc s), δ ⟨1, by omega⟩ = δ 0 + 1 →
      ∀ i : Fin (s + 1), δ i = δ 0 + ofN i.val := by
    intro δ h1 ⟨m, hm⟩; induction m using Nat.strong_induction_on with
    | ind m ih => match m with
      | 0 => simp only [ofN, Fin.ofNat_zero, add_zero]; rfl
      | 1 => exact h1
      | m + 2 =>
        have hp1 := ih (m + 1) (by omega) (by omega); have hp2 := ih m (by omega) (by omega)
        have hadj : (cycleGraph 4).Adj (δ ⟨m + 1, by omega⟩) (δ ⟨m + 2, hm⟩) :=
          δ.adj_castSucc_succ ⟨m + 1, by omega⟩
        have hne := δ.ne_of_val_add_two_eq (i := ⟨m, by omega⟩) (j := ⟨m + 2, hm⟩) rfl
        rw [cycleGraph_adj] at hadj; rcases hadj with hsub | hsub
        · exfalso; rw [hp1, hofN_succ, ← add_assoc] at hsub
          have h' : δ 0 + ofN m + 1 = 1 + δ ⟨m + 2, hm⟩ := sub_eq_iff_eq_add.mp hsub
          rw [add_comm (1 : Fin 4)] at h'; exact hne (hp2.trans (add_right_cancel h'))
        · rw [hp1] at hsub; have h' := eq_add_of_sub_eq hsub
          rw [h', add_comm (1 : Fin 4), add_assoc]
          exact congrArg (δ 0 + ·) (hofN_succ (m + 1)).symm
  refine ⟨hs, ⟨γ₀⟩, ⟨fun u v ↦ ⟨⟨rot (v - u), trivial⟩, add_sub_cancel u v⟩⟩,
    (MulAction.isPretransitive_iff_base γ₀).mpr fun γ ↦ ?_⟩
  have h01 : (cycleGraph 4).Adj (γ 0) (γ ⟨1, by omega⟩) := γ.adj_castSucc_succ ⟨0, by omega⟩
  rw [cycleGraph_adj] at h01; rcases h01 with hneg | hpos
  · have h1r : (refl • γ) ⟨1, by omega⟩ = (refl • γ) 0 + 1 := by
      change -(γ ⟨1, by omega⟩) = -(γ 0) + 1
      rw [add_comm (-(γ 0)) 1]; exact eq_add_of_sub_eq (by rw [neg_sub_neg]; exact hneg)
    refine ⟨⟨refl * rot ((refl • γ) 0), trivial⟩, SArc.ext fun i ↦ ?_⟩
    have hi : -(γ i) = -(γ 0) + ofN i.val := hstep (refl • γ) h1r i
    change -(ofN i.val + -(γ 0)) = γ i; rw [add_comm, ← hi, neg_neg]
  · have h1p : γ ⟨1, by omega⟩ = γ 0 + 1 := by rw [add_comm (γ 0) 1]; exact eq_add_of_sub_eq hpos
    refine ⟨⟨rot (γ 0), trivial⟩, SArc.ext fun i ↦ ?_⟩
    change ofN i.val + γ 0 = γ i; rw [add_comm, ← hstep γ h1p i]

/-- **Hypothesis-Sharpness Counterexample (Tutte & Weiss, under standard Lean axioms)**:
`cycleGraph 4` is finite, connected, $2$-regular ($d = 2 < 3$), and $s$-arc-transitive for
$s = 6$ and $s = 8$. -/
theorem tutte_weiss_sharpness_cycleGraph_four :
    (cycleGraph 4).Connected ∧ (cycleGraph 4).IsRegularOfDegree 2 ∧
      (cycleGraph 4).IsSArcTransitive 6 ∧ (cycleGraph 4).IsSArcTransitive 8 ∧
      ¬ (6 ≤ 5) ∧ ¬ (8 ≤ 7) :=
  ⟨connected_cycleGraph_add_one, fun _ ↦ cycleGraph_degree_three_le,
    isSArcTransitive_cycleGraph_four (by omega), isSArcTransitive_cycleGraph_four (by omega),
    by omega, by omega⟩

/-! ### 2. Tutte's Cubic Bound (Standard Lean Axioms) and Weiss's Megatheorem -/

/-- **Tutte's Cubic $s$-Arc Bound** ($d = 3$): $s \le 5$, $|G_v| = 3 \cdot 2^{s - 1}$ under
semiregularity on $s$-arcs, and $|G_v| \mid 48$. -/
@[expose] def TutteCubicArcBound.{u} : Prop :=
  ∀ (V : Type u) [Finite V] (Γ : SimpleGraph V) [Γ.LocallyFinite] (G : Subgroup (Γ ≃g Γ)) (s : ℕ),
    Γ.Connected → Γ.IsRegularOfDegree 3 → Γ.IsGroupSArcTransitive G s →
      s ≤ 5 ∧ (∀ v : V, (∀ (g : G) (γ : Γ.SArc s), g • γ = γ → g = 1) →
          Nat.card (MulAction.stabilizer G v) = 3 * 2 ^ (s - 1)) ∧
      ∀ v : V, Nat.card (MulAction.stabilizer G v) ∣ 48

/-- Characterization unfolding `PaperLib.SimpleGraph.TutteCubicArcBound`. -/
@[grind =]
lemma tutteCubicArcBound_iff.{u} : TutteCubicArcBound.{u} ↔
    ∀ (V : Type u) [Finite V] (Γ : SimpleGraph V) [Γ.LocallyFinite] (G : Subgroup (Γ ≃g Γ))
      (s : ℕ), Γ.Connected → Γ.IsRegularOfDegree 3 → Γ.IsGroupSArcTransitive G s →
        s ≤ 5 ∧ (∀ v : V, (∀ (g : G) (γ : Γ.SArc s), g • γ = γ → g = 1) →
            Nat.card (MulAction.stabilizer G v) = 3 * 2 ^ (s - 1)) ∧
        ∀ v : V, Nat.card (MulAction.stabilizer G v) ∣ 48 := Iff.rfl

/-- **Weiss's Theorem on $s$-Arc-Transitive Graphs**: for $d \ge 3$, $s \le 7$, and $s = 7$ implies
$d = 3^f + 1$ for some $f \ge 1$. -/
@[expose] def WeissSArcBound.{u} : Prop :=
  ∀ (V : Type u) [Finite V] (Γ : SimpleGraph V) [Γ.LocallyFinite] (G : Subgroup (Γ ≃g Γ))
    (d s : ℕ), 3 ≤ d → Γ.Connected → Γ.IsRegularOfDegree d → Γ.IsGroupSArcTransitive G s →
      s ≤ 7 ∧ (s = 7 → ∃ f : ℕ, 1 ≤ f ∧ d = 3 ^ f + 1)

/-- Characterization unfolding `PaperLib.SimpleGraph.WeissSArcBound`. -/
@[grind =]
lemma weissSArcBound_iff.{u} : WeissSArcBound.{u} ↔
    ∀ (V : Type u) [Finite V] (Γ : SimpleGraph V) [Γ.LocallyFinite] (G : Subgroup (Γ ≃g Γ))
      (d s : ℕ), 3 ≤ d → Γ.Connected → Γ.IsRegularOfDegree d → Γ.IsGroupSArcTransitive G s →
        s ≤ 7 ∧ (s = 7 → ∃ f : ℕ, 1 ≤ f ∧ d = 3 ^ f + 1) := Iff.rfl

section
variable {V : Type*}
variable {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)}

/-- **Tutte's Cubic $s$-Arc Bound** (Tutte, 1947, 1959): $s \le 5$ and there exists
$s \le t \le 5$ such that $\Gamma$ is $(G, t)$-arc-transitive with trivial $t$-arc stabilizers. -/
theorem tutte_cubic_sArc_bound.{u} {V : Type u} [Finite V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {s : ℕ} (hconn : Γ.Connected)
    (hreg : Γ.IsRegularOfDegree 3) (hG : Γ.IsGroupSArcTransitive G s) :
    s ≤ 5 ∧ ∃ t : ℕ, s ≤ t ∧ t ≤ 5 ∧ Γ.IsGroupSArcTransitive G t ∧
      ∀ γ : Γ.SArc t, MulAction.stabilizer G γ = ⊥ := by
  classical
  have : Nonempty V := hconn.nonempty
  have : Finite (Γ ≃g Γ) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite G := Subtype.finite
  have hbound : ∀ k : ℕ, Γ.IsGroupSArcTransitive G k → k ≤ Nat.card G := fun k hGk ↦ by
    obtain ⟨γ⟩ := hGk.2.1; have := hGk.2.2.2
    have h1 : Nat.card G = Nat.card (Γ.SArc k) * Nat.card (MulAction.stabilizer G γ) := by
      rw [← MulAction.index_stabilizer_of_transitive (G := G) (x := γ)]
      exact Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G γ)
    rw [natCard_sArc_eq_of_isRegularOfDegree hGk.1 hreg] at h1
    have h2 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
    have h3 : 3 * 2 ^ (k - 1) ≤ Nat.card G := h1 ▸ (Nat.le_mul_of_pos_left _ Nat.card_pos).trans
      (Nat.le_mul_of_pos_right _ Nat.card_pos)
    omega
  let t : ℕ := Nat.findGreatest (fun k ↦ Γ.IsGroupSArcTransitive G k) (Nat.card G)
  have hst : s ≤ t := Nat.le_findGreatest (hbound s hG) hG
  have hGt : Γ.IsGroupSArcTransitive G t := Nat.findGreatest_spec (hbound s hG) hG
  have hnotGt1 : ¬ Γ.IsGroupSArcTransitive G (t + 1) := fun h ↦
    Nat.findGreatest_is_greatest (Nat.lt_succ_self t) (hbound (t + 1) h) h
  have htrans : ∀ γ₁ γ₂ : Fin (t + 1) → V, Γ.IsSArc t γ₁ → Γ.IsSArc t γ₂ →
      ∃ g : G, ∀ i : Fin (t + 1), g.1 (γ₁ i) = γ₂ i := fun γ₁ γ₂ h₁ h₂ ↦ by
    obtain ⟨g, hg⟩ := hGt.2.2.2.exists_smul_eq (SArc.mk γ₁ h₁) (SArc.mk γ₂ h₂)
    exact ⟨g, fun i ↦ congrArg (fun δ : Γ.SArc t ↦ δ i) hg⟩
  have hnot : ¬ ∀ γ₁ γ₂ : Fin (t + 2) → V, Γ.IsSArc (t + 1) γ₁ → Γ.IsSArc (t + 1) γ₂ →
      ∃ g : G, ∀ i : Fin (t + 2), g.1 (γ₁ i) = γ₂ i := fun h ↦ hnotGt1 <| by
    have hne : Nonempty (Γ.SArc (t + 1)) := (Nat.card_pos_iff.mp <| by
      rw [natCard_sArc_eq_of_isRegularOfDegree (by omega : 1 ≤ t + 1) hreg]
      exact Nat.mul_pos Nat.card_pos (Nat.mul_pos (by omega) (pow_pos (by omega) t))).1
    exact ⟨by omega, hne, hGt.2.2.1, ⟨fun γ₁ γ₂ ↦
      let ⟨g, hg⟩ := h γ₁.1 γ₂.1 γ₁.2 γ₂.2; ⟨g, SArc.ext hg⟩⟩⟩
  have hstab : ∀ γ : Γ.SArc t, MulAction.stabilizer G γ = ⊥ := fun γ ↦
    eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr <|
      tutte_cubic_stabilizer_eq_bot_of_max hGt.1 hconn hreg htrans hnot γ.1 γ.2 g
        fun i ↦ congrArg (fun δ : Γ.SArc t ↦ δ i) hg
  have htrans1 : ∀ u₁ v₁ u₂ v₂ : V, Γ.Adj u₁ v₁ → Γ.Adj u₂ v₂ →
      ∃ g : G, g.1 u₁ = u₂ ∧ g.1 v₁ = v₂ := fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ by
    let mk1 : ∀ u v : V, Γ.Adj u v → Γ.SArc 1 := fun u v h ↦
      SArc.mk (fun i ↦ if (i : ℕ) = 0 then u else v)
        ⟨fun i ↦ match i with | ⟨0, _⟩ => h, fun _ _ hij ↦ by omega⟩
    obtain ⟨g, hg⟩ := (hGt.mono le_rfl hGt.1).2.2.2.exists_smul_eq (mk1 u₁ v₁ h₁) (mk1 u₂ v₂ h₂)
    exact ⟨g, congrArg (fun δ : Γ.SArc 1 ↦ δ 0) hg, congrArg (fun δ : Γ.SArc 1 ↦ δ 1) hg⟩
  have hcard_v : ∀ v : V, Nat.card (MulAction.stabilizer G v) = 3 * 2 ^ (t - 1) :=
    natCard_stabilizer_vert_eq_three_mul_two_pow hreg hGt
      fun g γ hg ↦ Subgroup.mem_bot.mp (hstab γ ▸ hg)
  have hcard : ∀ k : ℕ, 1 ≤ k → k ≤ t → ∀ γ : Fin (k + 1) → V, Γ.IsSArc k γ →
      Nat.card {g : G // ∀ i : Fin (k + 1), g.1 (γ i) = γ i} = 2 ^ (t - k) :=
    fun k hk1 hkt γ hγ ↦ by
      let γ' : Γ.SArc k := SArc.mk γ hγ
      have hmul := natCard_stabilizer_vert_eq_mul_stabilizer_sArc hreg (hGt.mono hk1 hkt) (γ 0) γ'
      rw [hcard_v (γ 0), show 3 * 2 ^ (t - 1) = 3 * 2 ^ (k - 1) * 2 ^ (t - k) by
        rw [mul_assoc, ← pow_add, show k - 1 + (t - k) = t - 1 by omega]] at hmul
      have hsc := Nat.mul_left_cancel (Nat.mul_pos (by omega) (pow_pos (by omega) _)) hmul.symm
      rw [Nat.card_congr (Equiv.subtypeEquivRight (p := fun g : G ↦ ∀ i, g.1 (γ i) = γ i)
        (q := (· ∈ MulAction.stabilizer G γ')) fun g ↦
          ⟨fun h ↦ MulAction.mem_stabilizer_iff.mpr (SArc.ext h),
            fun hg i ↦ congrArg (fun δ : Γ.SArc k ↦ δ i) hg⟩), hsc]
  have ht5 : t ≤ 5 := tutte_cubic_semiregular_le_five hconn hreg htrans htrans1 hcard hcard_v
  exact ⟨by omega, t, hst, ht5, hGt, hstab⟩

/-- **Weiss's Theorem on $s$-Arc-Transitive Graphs** (R. Weiss, *The nonexistence of 8-transitive
graphs*, *Combinatorica* **1** (1981), 309–311): for $d \ge 3$, $s \le 7$ and $s = 7$ implies
$d = 3^f + 1$ for some $f \ge 1$. -/
megatheorem weiss_sArc_bound.{u} {V : Type u} [Finite V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {d s : ℕ} (hd : 3 ≤ d) (hconn : Γ.Connected)
    (hreg : Γ.IsRegularOfDegree d) (hG : Γ.IsGroupSArcTransitive G s) :
    s ≤ 7 ∧ (s = 7 → ∃ f : ℕ, 1 ≤ f ∧ d = 3 ^ f + 1)

end

/-- In any finite connected $3$-regular $(G, s)$-arc-transitive graph, $|G_v| \mid 48$. -/
theorem natCard_stabilizer_vert_dvd_forty_eight_of_cubic.{u} {V : Type u} [Finite V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {s : ℕ}
    (hconn : Γ.Connected) (hreg : Γ.IsRegularOfDegree 3) (hG : Γ.IsGroupSArcTransitive G s)
    (v : V) : Nat.card (MulAction.stabilizer G v) ∣ 48 := by
  obtain ⟨_, t, _, ht5, hGt, hstab⟩ := tutte_cubic_sArc_bound hconn hreg hG
  rw [natCard_stabilizer_vert_eq_three_mul_two_pow hreg hGt
    (fun g γ hg ↦ Subgroup.mem_bot.mp (hstab γ ▸ hg)) v]
  have h1 : 1 ≤ t := hGt.1
  exact show 3 * 2 ^ (t - 1) ∣ 3 * 2 ^ 4 from
    Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (by omega))

/-- Unconditional bridge from `tutte_cubic_sArc_bound` to `TutteCubicArcBound`. -/
theorem tutteCubicArcBound.{u} : TutteCubicArcBound.{u} :=
  fun _ _ _ _ _ _ hconn hreg hG ↦ ⟨(tutte_cubic_sArc_bound hconn hreg hG).1,
    fun v hsemi ↦ natCard_stabilizer_vert_eq_three_mul_two_pow hreg hG hsemi v,
    fun v ↦ natCard_stabilizer_vert_dvd_forty_eight_of_cubic hconn hreg hG v⟩

/-- Bridge from `weiss_sArc_bound` to `WeissSArcBound`. -/
@[megatheorem_corollary]
theorem weissSArcBound.{u} : WeissSArcBound.{u} :=
  fun _ _ _ _ _ _ _ hd hconn hreg hG ↦ weiss_sArc_bound hd hconn hreg hG

/-- Every finite connected $3$-regular $s$-arc-transitive simple graph satisfies $s \le 5$. -/
theorem le_five_of_isSArcTransitive_cubic.{u} {V : Type u} [Finite V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {s : ℕ} (hconn : Γ.Connected) (hreg : Γ.IsRegularOfDegree 3)
    (h : Γ.IsSArcTransitive s) : s ≤ 5 := (tutte_cubic_sArc_bound hconn hreg h).1

/-- Every finite connected $d$-regular ($d \ge 3$) $(G, s)$-arc-transitive graph has $s \le 7$. -/
@[megatheorem_corollary]
theorem le_seven_of_isGroupSArcTransitive.{u} {V : Type u} [Finite V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {d s : ℕ} (hd : 3 ≤ d) (hconn : Γ.Connected)
    (hreg : Γ.IsRegularOfDegree d) (hG : Γ.IsGroupSArcTransitive G s) : s ≤ 7 :=
  (weiss_sArc_bound hd hconn hreg hG).1

/-- Every finite connected $d$-regular ($d \ge 3$) $s$-arc-transitive graph has $s \le 7$. -/
@[megatheorem_corollary]
theorem le_seven_of_isSArcTransitive.{u} {V : Type u} [Finite V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {d s : ℕ} (hd : 3 ≤ d) (hconn : Γ.Connected)
    (hreg : Γ.IsRegularOfDegree d) (h : Γ.IsSArcTransitive s) : s ≤ 7 :=
  (weiss_sArc_bound hd hconn hreg h).1

attribute [local instance] SimpleGraph.normalQuotientLocallyFinite

/-- **Weiss Bound + Praeger Quasiprimitive / Bi-Quasiprimitive Reduction**: every finite connected
$d$-regular ($d \ge 3$) $(G, s)$-arc-transitive graph ($s \ge 2$) has $2 \le s \le 7$ and a maximal
normal quotient $\Gamma_K$ ($|V / K| \ge 3$) that is quasiprimitive or bipartite bi-quasiprimitive.
-/
@[megatheorem_corollary]
theorem weiss_bound_and_praeger_quasiprimitive_reduction.{u} {V : Type u} [Finite V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {d s : ℕ} (hd : 3 ≤ d)
    (hs : 2 ≤ s) (hconn : Γ.Connected) (hreg : Γ.IsRegularOfDegree d)
    (hG : Γ.IsGroupSArcTransitive G s) :
    (2 ≤ s ∧ s ≤ 7) ∧
    (∃ K : Subgroup G, Maximal
      (fun N : Subgroup G ↦ N.Normal ∧ 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) K) ∧
    ∀ (K : Subgroup G) [K.Normal], Maximal
        (fun N : Subgroup G ↦ N.Normal ∧ 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) K →
      3 ≤ Nat.card (MulAction.orbitRel.Quotient K V) ∧ Γ.normalQuotientActionKer K = K ∧
      (Γ.normalQuotient K).Connected ∧ (Γ.normalQuotient K).IsRegularOfDegree d ∧
      (Γ.normalQuotient K).IsGroupSArcTransitive (Γ.normalQuotientAutSubgroup K) s ∧
      FaithfulSMul (Γ.normalQuotientAutSubgroup K) (MulAction.orbitRel.Quotient K V) ∧
      (MulAction.IsQuasiPreprimitive
          (Γ.normalQuotientAutSubgroup K) (MulAction.orbitRel.Quotient K V) ∨
        ((Γ.normalQuotient K).IsBipartite ∧ MulAction.IsBiQuasiprimitive
          (Γ.normalQuotientAutSubgroup K) (MulAction.orbitRel.Quotient K V))) :=
  ⟨⟨hs, (weiss_sArc_bound hd hconn hreg hG).1⟩,
    exists_normalQuotient_quasiprimitive_or_bipartite hd hs hconn hreg hG⟩

end PaperLib.SimpleGraph
