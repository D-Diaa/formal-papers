module

public import PaperLib.Combinatorics.GraphMinor.BiconnectedPathwidth
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Omnivore
public import PaperLib.Meta.Megatheorem

/-!
# Seymour's Conjecture on Biconnected Graphs of Large Pathwidth (Huynh–Joret–Micek–Wood)

This module formalizes the Huynh–Joret–Micek–Wood theorem resolving Seymour's conjecture on
$2$-connected graphs of large pathwidth (`megatheorem`), together with base cases, sharpness of
all three hypotheses under standard Lean axioms, and universe-polymorphic corollaries for
`SimpleGraph.biconnectedPathwidth`:

1. **Base case and hypothesis sharpness under standard Lean axioms**:
   - `pathwidth_le_one_of_isBiconnected_of_not_isMinor_completeGraph_fin3`: excluding $K_3$ on
     finite biconnected graphs forces pathwidth at most `1`.
   - `not_exists_bound_pathwidth_dropping_isBiconnected`: `completeTernaryTree k` excludes $K_3$
     (which is both an apex forest and outerplanar) yet has unbounded pathwidth when
     biconnectedness is omitted.
   - `not_exists_bound_pathwidth_dropping_isOuterplanar`: `outerplanarDualTriangulation m` is
     biconnected and excludes the apex forest $K_{2,3}$ and non-outerplanar $K_4$, yet has
     unbounded pathwidth.
   - `not_exists_bound_pathwidth_dropping_isApexForest`: `apexCompleteTernaryTree k` is
     biconnected and excludes non-apex-forest $K_4$ and outerplanar $K_3 \oplus K_3$, yet has
     unbounded pathwidth.
2. **Huynh–Joret–Micek–Wood Theorem (`megatheorem`) and corollaries**:
   - `PaperLib.SimpleGraph.exists_pathwidth_bound_isBiconnected_fin` (`megatheorem`,
     Huynh–Joret–Micek–Wood 2020, *Combinatorica* **40**, 839–868, Theorem 1.3).
   - `@[megatheorem_corollary]` consequences:
     `PaperLib.SimpleGraph.exists_pathwidth_bound_of_isBiconnected_of_not_isMinor`,
     `PaperLib.SimpleGraph.exists_biconnectedPathwidth_bound_of_not_isMinor`, and
     `PaperLib.SimpleGraph.exists_biconnectedPathwidth_bound_of_not_isMinor_omnivores`.

## Main declarations

* `PaperLib.SimpleGraph.pathwidth_le_one_of_isBiconnected_of_not_isMinor_completeGraph_fin3`,
  `PaperLib.SimpleGraph.not_exists_bound_pathwidth_dropping_isBiconnected`,
  `PaperLib.SimpleGraph.not_exists_bound_pathwidth_dropping_isOuterplanar`,
  `PaperLib.SimpleGraph.not_exists_bound_pathwidth_dropping_isApexForest`.
* `PaperLib.SimpleGraph.exists_pathwidth_bound_isBiconnected_fin` (`megatheorem`).
* `PaperLib.SimpleGraph.exists_pathwidth_bound_of_isBiconnected_of_not_isMinor`,
  `PaperLib.SimpleGraph.exists_biconnectedPathwidth_bound_of_not_isMinor`,
  `PaperLib.SimpleGraph.exists_biconnectedPathwidth_bound_of_not_isMinor_omnivores`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u₁ u₂ v

/-! ### Section 1: Base Case and Sharpness Under Standard Lean Axioms -/

section BaseAndSharpness

/-- Base case $H_1 = H_2 = K_3$: every finite biconnected simple graph excluding
`completeGraph (Fin 3)` as a minor is acyclic, hence has at most `2` vertices and pathwidth at
most `1`. -/
theorem pathwidth_le_one_of_isBiconnected_of_not_isMinor_completeGraph_fin3 {V : Type v}
    [Finite V] {G : SimpleGraph V} (hbi : G.IsBiconnected)
    (hmin : ¬ IsMinor (completeGraph (Fin 3)) G) : G.pathwidth ≤ 1 := by
  have hacyc : G.IsAcyclic := isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr hmin
  rw [← hbi.biconnectedPathwidth_eq_pathwidth]
  exact hacyc.biconnectedPathwidth_le_one

/-- Sharpness of `IsBiconnected`: `completeGraph (Fin 3)` is both an apex forest and outerplanar,
yet `completeTernaryTree k` excludes `completeGraph (Fin 3)` as a minor and has unbounded
pathwidth. -/
theorem not_exists_bound_pathwidth_dropping_isBiconnected (M : ℕ) :
    (completeGraph (Fin 3)).IsApexForest ∧
    (completeGraph (Fin 3)).IsOuterplanar ∧
    ∃ k : ℕ, ¬ IsMinor (completeGraph (Fin 3)) (completeTernaryTree k) ∧
      M ≤ (completeTernaryTree k).pathwidth := by
  refine ⟨isApexForest_of_card_le_three _ (by decide), ?_, ?_⟩
  · refine ⟨fun h ↦ absurd h.card_le (by decide), fun h ↦ absurd h.card_le (by decide)⟩
  · obtain ⟨k, hk⟩ := exists_le_pathwidth_completeTernaryTree M
    exact ⟨k, isAcyclic_iff_not_isMinor_completeGraph_fin3.mp (isAcyclic_completeTernaryTree k),
      hk⟩

/-- Sharpness of `IsOuterplanar`: $K_{2,3}$ is an apex forest while $K_4$ is not outerplanar, and
`outerplanarDualTriangulation m` is biconnected, excludes both $K_{2,3}$ and $K_4$, and has
unbounded pathwidth. -/
theorem not_exists_bound_pathwidth_dropping_isOuterplanar (M : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsApexForest ∧
    ¬ (completeGraph (Fin 4)).IsOuterplanar ∧
    ∃ m : ℕ, (outerplanarDualTriangulation m).IsBiconnected ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) (outerplanarDualTriangulation m) ∧
      ¬ IsMinor (completeGraph (Fin 4)) (outerplanarDualTriangulation m) ∧
      M ≤ (outerplanarDualTriangulation m).pathwidth := by
  have hK23 : (completeBipartiteGraph (Fin 2) (Fin 3)).IsApexForest :=
    apexCompleteTernaryTreeOneIso.isApexForest_iff.mp (isApexForest_apexCompleteTernaryTree 1)
  obtain ⟨m, hm⟩ := exists_le_pathwidth_outerplanarDualTriangulation M
  have hop := isOuterplanar_outerplanarDualTriangulation m
  exact ⟨hK23, not_isOuterplanar_completeGraph_fin4, m,
    isBiconnected_outerplanarDualTriangulation m, hop.2, hop.1, hm⟩

private lemma isOuterplanar_sum_completeGraph_fin3 :
    (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).IsOuterplanar := by
  have hconn_K23 : (completeBipartiteGraph (Fin 2) (Fin 3)).Connected := by
    refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨.inl 0⟩
    have h0 : ∀ z : Fin 2 ⊕ Fin 3,
        (completeBipartiteGraph (Fin 2) (Fin 3)).Reachable (.inl 0) z := by
      rintro (i | j)
      · fin_cases i
        · exact .rfl
        · exact (Adj.reachable (v := .inr 0) (by simp [completeBipartiteGraph])).trans
            (Adj.reachable (by simp [completeBipartiteGraph]))
      · exact Adj.reachable (by simp [completeBipartiteGraph])
    exact (h0 x).symm.trans (h0 y)
  have hno_sum : ∀ {U : Type} [Fintype U] {H : SimpleGraph U},
      H.Connected → 3 < Fintype.card U →
      ¬ IsMinor H (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) := by
    intro U _ H hH hgt ⟨B, hB⟩
    obtain ⟨w₀⟩ := hH.nonempty
    have hU : ((completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).induce
        (⋃ w ∈ (Set.univ : Set U), B w)).Connected :=
      hB.connected_biUnion (@Connected.mk _ _
        (fun x y ↦ ((hH.preconnected x.1 y.1).some.induce _ fun _ _ ↦ trivial).reachable)
        ⟨⟨w₀, Set.mem_univ w₀⟩⟩)
    have hside : ∀ {a b : Fin 3 ⊕ Fin 3},
        (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).Reachable a b → a.isLeft = b.isLeft := by
      rintro a b ⟨p⟩; induction p with
      | nil => rfl
      | @cons x y _ hadj _ ih =>
        refine (?_ : x.isLeft = y.isLeft).trans ih
        rcases x with x | x <;> rcases y with y | y
        exacts [rfl, (not_adj_sum_inl_inr x y hadj).elim,
          (not_adj_sum_inl_inr y x hadj.symm).elim, rfl]
    choose f hf using fun w ↦ hB.nonempty w
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) (hf a) (hab ▸ hf b)
    have hreach : ∀ w : U,
        (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).Reachable (f w₀) (f w) := fun w ↦ by
      obtain ⟨p⟩ := hU.preconnected ⟨f w₀, Set.mem_biUnion trivial (hf w₀)⟩
        ⟨f w, Set.mem_biUnion trivial (hf w)⟩
      exact (p.map (Embedding.induce _).toHom).reachable
    rcases h0 : f w₀ with a₀ | b₀
    · have hl : ∀ w, ∃ i : Fin 3, f w = .inl i := fun w ↦ by
        have h := hside (hreach w); rw [h0] at h
        cases hfw : f w with | inl i => exact ⟨i, rfl⟩ | inr _ => simp [hfw] at h
      choose g hg using hl
      have hinj : Function.Injective g := fun w₁ w₂ heq ↦
        hf_inj ((hg w₁).trans ((congrArg Sum.inl heq).trans (hg w₂).symm))
      have hle := Fintype.card_le_of_injective g hinj
      simp only [Fintype.card_fin] at hle; omega
    · have hr : ∀ w, ∃ i : Fin 3, f w = .inr i := fun w ↦ by
        have h := hside (hreach w); rw [h0] at h
        cases hfw : f w with | inr i => exact ⟨i, rfl⟩ | inl _ => simp [hfw] at h
      choose g hg using hr
      have hinj : Function.Injective g := fun w₁ w₂ heq ↦
        hf_inj ((hg w₁).trans ((congrArg Sum.inr heq).trans (hg w₂).symm))
      have hle := Fintype.card_le_of_injective g hinj
      simp only [Fintype.card_fin] at hle; omega
  exact ⟨hno_sum ⟨fun i j ↦ if h : i = j then h ▸ .rfl else Adj.reachable h⟩ (by decide),
    hno_sum hconn_K23 (by decide)⟩

/-- Sharpness of `IsApexForest`: $K_4$ is not an apex forest while $K_3 \oplus K_3$ is outerplanar,
and `apexCompleteTernaryTree k` is biconnected, excludes both $K_4$ and $K_3 \oplus K_3$, and has
unbounded pathwidth. -/
theorem not_exists_bound_pathwidth_dropping_isApexForest (M : ℕ) :
    ¬ (completeGraph (Fin 4)).IsApexForest ∧
    (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).IsOuterplanar ∧
    ∃ k : ℕ, (apexCompleteTernaryTree k).IsBiconnected ∧
      ¬ IsMinor (completeGraph (Fin 4)) (apexCompleteTernaryTree k) ∧
      ¬ IsMinor (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) (apexCompleteTernaryTree k) ∧
      M ≤ (apexCompleteTernaryTree k).pathwidth := by
  obtain ⟨k, hk⟩ := exists_le_biconnectedPathwidth_apexCompleteTernaryTree M
  have hbi := isBiconnected_apexCompleteTernaryTree k
  have haf := isApexForest_apexCompleteTernaryTree k
  rw [hbi.biconnectedPathwidth_eq_pathwidth] at hk
  exact ⟨not_isApexForest_completeGraph_fin4, isOuterplanar_sum_completeGraph_fin3, k, hbi,
    fun h ↦ not_isApexForest_completeGraph_fin4 (haf.of_isMinor h),
    fun h ↦ not_isApexForest_sum_completeGraph_fin3 (haf.of_isMinor h), hk⟩

end BaseAndSharpness

/-! ### Section 2: Huynh–Joret–Micek–Wood Theorem and Biconnected Pathwidth Corollaries -/

section SeymourPathwidthTheorem

/-- **Huynh–Joret–Micek–Wood Theorem (Seymour's Biconnected Pathwidth Conjecture)**:
for every finite apex forest `H₁` on `Fin m₁` and every finite outerplanar graph `H₂` on `Fin m₂`,
there exists a constant `c : ℕ` such that every finite biconnected simple graph `G` on `Fin n`
excluding both `H₁` and `H₂` as minors has pathwidth at most `c`.

Citation: Tony Huynh, Gwenaël Joret, Piotr Micek, and David R. Wood, *Seymour's conjecture on
$2$-connected graphs of large pathwidth*, *Combinatorica* **40** (2020), no. 6, 839–868,
Theorem 1.3. -/
megatheorem exists_pathwidth_bound_isBiconnected_fin {m₁ m₂ : ℕ}
    {H₁ : SimpleGraph (Fin m₁)} {H₂ : SimpleGraph (Fin m₂)}
    (hH₁ : H₁.IsApexForest) (hH₂ : H₂.IsOuterplanar) :
    ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsBiconnected → ¬ IsMinor H₁ G → ¬ IsMinor H₂ G → G.pathwidth ≤ c

/-- Universe-polymorphic Huynh–Joret–Micek–Wood bound across arbitrary finite vertex types. -/
@[megatheorem_corollary]
theorem exists_pathwidth_bound_of_isBiconnected_of_not_isMinor
    {W₁ : Type u₁} {W₂ : Type u₂} [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hH₁ : H₁.IsApexForest) (hH₂ : H₂.IsOuterplanar) :
    ∃ c : ℕ, ∀ {V : Type v} [Finite V] (G : SimpleGraph V),
      G.IsBiconnected → ¬ IsMinor H₁ G → ¬ IsMinor H₂ G → G.pathwidth ≤ c := by
  let e₁ : H₁.comap (Finite.equivFin W₁).symm ≃g H₁ := Iso.comap (Finite.equivFin W₁).symm H₁
  let e₂ : H₂.comap (Finite.equivFin W₂).symm ≃g H₂ := Iso.comap (Finite.equivFin W₂).symm H₂
  obtain ⟨c, hc⟩ := exists_pathwidth_bound_isBiconnected_fin
    (e₁.isApexForest_iff.mpr hH₁) (e₂.isOuterplanar_iff.mpr hH₂)
  refine ⟨c, fun {V} _ G hbi h1 h2 ↦ ?_⟩
  let eG : G.comap (Finite.equivFin V).symm ≃g G := Iso.comap (Finite.equivFin V).symm G
  rw [← eG.pathwidth_eq]
  exact hc _ _ (eG.isBiconnected_iff.mp hbi)
    (fun h ↦ h1 ((e₁.isMinor_congr_left.trans eG.isMinor_congr_right).mp h))
    (fun h ↦ h2 ((e₂.isMinor_congr_left.trans eG.isMinor_congr_right).mp h))

/-- Excluding a finite apex forest `H₁` and a finite outerplanar graph `H₂` bounds
`SimpleGraph.biconnectedPathwidth` across all finite simple graphs `G`. -/
@[megatheorem_corollary]
theorem exists_biconnectedPathwidth_bound_of_not_isMinor
    {W₁ : Type u₁} {W₂ : Type u₂} [Finite W₁] [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hH₁ : H₁.IsApexForest) (hH₂ : H₂.IsOuterplanar) :
    ∃ c : ℕ, ∀ {V : Type v} [Finite V] (G : SimpleGraph V),
      ¬ IsMinor H₁ G → ¬ IsMinor H₂ G → G.biconnectedPathwidth ≤ c := by
  obtain ⟨c, hc⟩ := exists_pathwidth_bound_of_isBiconnected_of_not_isMinor.{u₁, u₂, v} hH₁ hH₂
  refine ⟨c, fun {V} _ G h1 h2 ↦ biconnectedPathwidth_le_iff.mpr
    (hasBiconnectedPathwidthLe_iff.mpr fun S hS ↦
      pathwidth_le_iff.mp (hc (G.induce S) hS
        (fun h ↦ h1 (h.trans (isMinor_induce G S)))
        (fun h ↦ h2 (h.trans (isMinor_induce G S)))))⟩

/-- Excluding both `apexCompleteTernaryTree k` and `outerplanarDualTriangulation k` as minors
uniformly bounds `SimpleGraph.biconnectedPathwidth` on all finite simple graphs. -/
@[megatheorem_corollary]
theorem exists_biconnectedPathwidth_bound_of_not_isMinor_omnivores (k : ℕ) :
    ∃ c : ℕ, ∀ {V : Type v} [Finite V] (G : SimpleGraph V),
      ¬ IsMinor (apexCompleteTernaryTree k) G →
      ¬ IsMinor (outerplanarDualTriangulation k) G →
      G.biconnectedPathwidth ≤ c :=
  exists_biconnectedPathwidth_bound_of_not_isMinor
    (isApexForest_apexCompleteTernaryTree k) (isOuterplanar_outerplanarDualTriangulation k)

end SeymourPathwidthTheorem

end PaperLib.SimpleGraph
