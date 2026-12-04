module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.FarrellCodegree

/-!
# Strongly Regular Graph 4-Vertex Counting Identities

This module establishes edge, triangle, and 4-vertex induced-subgraph counting identities for
strongly regular graphs `G.IsSRGWith n k ℓ μ`:

- `2 * |E(G)| = n * k`.
- `6 * t(K_3, G) = n * k * ℓ`.
- `2 * (2 * t_{\mathrm{ind}}(C_4, G) + t_{\mathrm{ind}}(K_4^-, G)) =
    n * (n - 1 - k) * \binom{\mu}{2}`.
- `2 * (6 * t_{\mathrm{ind}}(K_4, G) + t_{\mathrm{ind}}(K_4^-, G)) = n * k * \binom{\ell}{2}`.
- `2 * (2 * t_{\mathrm{ind}}(C_4, G) - 6 * t_{\mathrm{ind}}(K_4, G)) =
    n * (n - 1 - k) * \binom{\mu}{2} - n * k * \binom{\ell}{2}` (in `ℤ`).

## Main declarations

- `SimpleGraph.IsSRGWith.two_mul_card_edgeFinset`
- `SimpleGraph.IsSRGWith.six_mul_card_cliqueFinset_three`
- `SimpleGraph.IsSRGWith.six_mul_inducedSubgraphCopyCount_top_three`
- `SimpleGraph.IsSRGWith.two_mul_two_mul_cycleGraph_four_add_diamondGraph`
- `SimpleGraph.IsSRGWith.two_mul_six_mul_top_four_add_diamondGraph`
- `SimpleGraph.IsSRGWith.two_mul_two_mul_cycleGraph_four_sub_six_mul_top_four`
-/

public section

open Finset Function

namespace SimpleGraph

namespace IsSRGWith

private lemma injective_fin3_subtype {V : Type*} {p : V → Prop} (f : Fin 3 → {x : V // p x})
    (h01 : (f 0).1 ≠ (f 1).1) (h02 : (f 0).1 ≠ (f 2).1) (h12 : (f 1).1 ≠ (f 2).1) :
    Function.Injective f := by
  intro i j hij
  have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd hval h01 | exact absurd hval h02 | exact absurd hval h12
    | exact absurd hval.symm h01 | exact absurd hval.symm h02 | exact absurd hval.symm h12

private lemma injective_fin4_subtype {V : Type*} {p : V → Prop} (f : Fin 4 → {x : V // p x})
    (h01 : (f 0).1 ≠ (f 1).1) (h02 : (f 0).1 ≠ (f 2).1) (h03 : (f 0).1 ≠ (f 3).1)
    (h12 : (f 1).1 ≠ (f 2).1) (h13 : (f 1).1 ≠ (f 3).1) (h23 : (f 2).1 ≠ (f 3).1) :
    Function.Injective f := by
  intro i j hij
  have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd hval h01 | exact absurd hval h02 | exact absurd hval h03
    | exact absurd hval h12 | exact absurd hval h13 | exact absurd hval h23
    | exact absurd hval.symm h01 | exact absurd hval.symm h02 | exact absurd hval.symm h03
    | exact absurd hval.symm h12 | exact absurd hval.symm h13 | exact absurd hval.symm h23

private lemma map_attach_symm_map {V : Type*} {Q : Finset V} {G : SimpleGraph V}
    {H : SimpleGraph (Fin 4)} (φ : H ≃g G.induce (Q : Set V))
    (P : Finset V) (hPQ : ∀ z ∈ P, z ∈ Q) :
    (P.attach.map ⟨fun (z : P) ↦ φ.symm ⟨z.1, hPQ z.1 z.2⟩, fun _ _ h ↦
        Subtype.ext (Subtype.mk.inj (φ.symm.injective h))⟩).map
      ⟨fun w ↦ (φ w).1, fun _ _ h ↦ φ.injective (Subtype.ext h)⟩ = P := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_map.mp hw
    change (φ (φ.symm ⟨a, hPQ a ha⟩)).1 ∈ P
    rwa [congrArg Subtype.val (φ.apply_symm_apply ⟨a, hPQ a ha⟩)]
  · refine Finset.mem_map.mpr ⟨φ.symm ⟨z, hPQ z hz⟩,
      Finset.mem_map.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩,
      congrArg Subtype.val (φ.apply_symm_apply ⟨z, hPQ z hz⟩)⟩

private lemma attach_map_symm_map {V : Type*} {Q : Finset V} {G : SimpleGraph V}
    {H : SimpleGraph (Fin 4)} (φ : H ≃g G.induce (Q : Set V))
    (P' : Finset (Fin 4))
    (hPQ : ∀ z ∈ P'.map ⟨fun w ↦ (φ w).1, fun _ _ h ↦ φ.injective (Subtype.ext h)⟩,
      z ∈ Q) :
    (P'.map ⟨fun w ↦ (φ w).1, fun _ _ h ↦ φ.injective (Subtype.ext h)⟩).attach.map
      ⟨fun z ↦ φ.symm ⟨z.1, hPQ z.1 z.2⟩, fun _ _ h ↦
        Subtype.ext (Subtype.mk.inj (φ.symm.injective h))⟩ = P' := by
  ext w
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨⟨z, hz⟩, -, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨w', hw', hzw'⟩ := Finset.mem_map.mp hz
    change φ.symm ⟨z, hPQ z hz⟩ ∈ P'
    have heq : (⟨z, hPQ z hz⟩ : Q) = φ w' := Subtype.ext hzw'.symm
    rwa [heq, φ.symm_apply_apply]
  · refine Finset.mem_map.mpr ⟨⟨(φ w).1, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    exact φ.symm_apply_apply w

/-- In a strongly regular graph `IsSRGWith n k ℓ μ`, `2 * |E(G)| = n * k`. -/
theorem two_mul_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) :
    2 * #G.edgeFinset = n * k := by
  rw [← sum_degrees_eq_twice_card_edges]
  simp [h.regular.degree_eq, h.card]

/-- In a strongly regular graph `IsSRGWith n k ℓ μ`, `6 * #(G.cliqueFinset 3) = n * k * ℓ`. -/
theorem six_mul_card_cliqueFinset_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) :
    6 * #(G.cliqueFinset 3) = n * k * ℓ := by
  classical
  let Tri := Σ T : G.cliqueFinset 3, (Fin 3 ≃ T.1)
  let DartNb := Σ d : G.Dart, G.commonNeighbors d.fst d.snd
  have heqv : Tri ≃ DartNb :=
    { toFun := fun ⟨T, φ⟩ ↦ by
        have hcl := (G.mem_cliqueFinset_iff.mp T.2).isClique
        have h01 : G.Adj (φ 0).1 (φ 1).1 :=
          hcl (φ 0).2 (φ 1).2 (fun heq ↦ absurd (φ.injective (Subtype.ext heq)) (by decide))
        have h02 : G.Adj (φ 0).1 (φ 2).1 :=
          hcl (φ 0).2 (φ 2).2 (fun heq ↦ absurd (φ.injective (Subtype.ext heq)) (by decide))
        have h12 : G.Adj (φ 1).1 (φ 2).1 :=
          hcl (φ 1).2 (φ 2).2 (fun heq ↦ absurd (φ.injective (Subtype.ext heq)) (by decide))
        exact ⟨⟨(φ 0, φ 1), h01⟩, ⟨φ 2, h02, h12⟩⟩
      invFun := fun ⟨d, w⟩ ↦ by
        have hw1 : G.Adj d.fst w.1 := w.2.1
        have hw2 : G.Adj d.snd w.1 := w.2.2
        let T : Finset V := {d.fst, d.snd, w.1}
        have hne12 : d.fst ≠ d.snd := d.adj.ne
        have hne1w : d.fst ≠ w.1 := hw1.ne
        have hne2w : d.snd ≠ w.1 := hw2.ne
        have hTcard : #T = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne2w]
          simp [hne12, hne1w]
        have hTcl : G.IsNClique 3 T := by
          refine ⟨fun x hx y hy hxy ↦ ?_, hTcard⟩
          simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first
            | exact False.elim (hxy rfl)
            | exact d.adj
            | exact d.adj.symm
            | exact hw1
            | exact hw1.symm
            | exact hw2
            | exact hw2.symm
        let f : Fin 3 → T := ![⟨d.fst, by simp [T]⟩, ⟨d.snd, by simp [T]⟩, ⟨w.1, by simp [T]⟩]
        have hf_inj : Function.Injective f := injective_fin3_subtype f hne12 hne1w hne2w
        have hf_bij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hf_inj, by rw [Fintype.card_fin, Fintype.card_coe, hTcard]⟩
        exact ⟨⟨T, G.mem_cliqueFinset_iff.mpr hTcl⟩, Equiv.ofBijective f hf_bij⟩
      left_inv := fun ⟨T, φ⟩ ↦ by
        have hsub : ({(φ 0).1, (φ 1).1, (φ 2).1} : Finset V) = T.1 := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact (φ _).2
          · have hcard : #({(φ 0).1, (φ 1).1, (φ 2).1} : Finset V) = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair]
              · intro heq; exact absurd (φ.injective (Subtype.ext heq)) (by decide)
              · intro heq
                simp only [Finset.mem_insert, Finset.mem_singleton] at heq
                rcases heq with heq | heq <;>
                  exact absurd (φ.injective (Subtype.ext heq)) (by decide)
            rw [hcard, (G.mem_cliqueFinset_iff.mp T.2).card_eq]
        have hmk : ∀ (T' : G.cliqueFinset 3), T' = T → ∀ (ψ : Fin 3 ≃ T'.1),
            (∀ i, (ψ i).1 = (φ i).1) → (⟨T', ψ⟩ : Tri) = ⟨T, φ⟩ := by
          rintro T' rfl ψ hψ; congr 1; ext i; exact hψ i
        refine hmk _ (Subtype.ext hsub) _ fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨d, w⟩ ↦ by
        ext <;> rfl }
  have hTri : Fintype.card Tri = 6 * #(G.cliqueFinset 3) := by
    have hconst : ∀ T : G.cliqueFinset 3, Fintype.card (Fin 3 ≃ T.1) = 6 := fun T ↦ by
      let e : Fin 3 ≃ T.1 := Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_coe, (G.mem_cliqueFinset_iff.mp T.2).card_eq])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin 3)) e.symm),
        show Fintype.card (Fin 3 ≃ Fin 3) = Fintype.card (Equiv.Perm (Fin 3)) from rfl,
        Fintype.card_perm, Fintype.card_fin]
      decide
    rw [Fintype.card_sigma]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      mul_comm]
  have hDartNb : Fintype.card DartNb = n * k * ℓ := by
    rw [Fintype.card_sigma]
    have hconst : ∀ d : G.Dart, Fintype.card (G.commonNeighbors d.fst d.snd) = ℓ :=
      fun d ↦ h.of_adj d.fst d.snd d.adj
    rw [Finset.sum_congr rfl fun d _ ↦ hconst d, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      G.dart_card_eq_twice_card_edges, h.two_mul_card_edgeFinset]
  rw [← hTri, ← hDartNb, Fintype.card_congr heqv]

/-- In a strongly regular graph `IsSRGWith n k ℓ μ`,
`6 * G.inducedSubgraphCopyCount K_3 = n * k * ℓ`. -/
theorem six_mul_inducedSubgraphCopyCount_top_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) :
    6 * G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 3)) = n * k * ℓ := by
  classical
  rw [← card_cliqueFinset_eq_inducedSubgraphCopyCount_top]
  exact h.six_mul_card_cliqueFinset_three

private lemma srg_card_nonAdjPair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) :
    Fintype.card {p : V × V // p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2} = n * (n - 1 - k) := by
  have hfib : ∀ u : V, Fintype.card {v : V // u ≠ v ∧ ¬ G.Adj u v} = n - 1 - k := by
    intro u
    rw [Fintype.card_subtype]
    have hdisj : Disjoint ({u} ∪ G.neighborFinset u)
        (Finset.univ.filter fun v : V ↦ u ≠ v ∧ ¬ G.Adj u v) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_union, Finset.mem_singleton, mem_neighborFinset] at hv₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₂
      rcases hv₁ with rfl | hadj
      · exact hv₂.1 rfl
      · exact hv₂.2 hadj
    have hunion : ({u} ∪ G.neighborFinset u) ∪
        (Finset.univ.filter fun v : V ↦ u ≠ v ∧ ¬ G.Adj u v) = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_singleton, mem_neighborFinset, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      by_cases huv : u = v
      · exact Or.inl (Or.inl huv.symm)
      · by_cases hadj : G.Adj u v
        · exact Or.inl (Or.inr hadj)
        · exact Or.inr ⟨huv, hadj⟩
    have hcard_un := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, h.card, Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro v hv₁ hv₂; simp_all [mem_neighborFinset]),
      Finset.card_singleton, card_neighborFinset_eq_degree, h.regular u] at hcard_un
    omega
  have heqv : {p : V × V // p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2} ≃
      Σ u : V, {v : V // u ≠ v ∧ ¬ G.Adj u v} :=
    { toFun := fun ⟨⟨u, v⟩, hp⟩ ↦ ⟨u, ⟨v, hp⟩⟩
      invFun := fun ⟨u, ⟨v, hv⟩⟩ ↦ ⟨⟨u, v⟩, hv⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr heqv, Fintype.card_sigma]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, h.card, smul_eq_mul]

private lemma card_fin4_nonAdjPair_commonNeighbors :
    let H := cycleGraph 4
    Fintype.card {x : (Σ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2},
      (H.commonNeighbors p.1.1 p.1.2).toFinset.powersetCard 2) //
      ({x.1.1.1, x.1.1.2} ∪ x.2.1 : Finset (Fin 4)) = Finset.univ} = 4 := by
  decide

private lemma card_fin4_nonAdjPair_commonNeighbors_diamond :
    let H := diamondGraph
    Fintype.card {x : (Σ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2},
      (H.commonNeighbors p.1.1 p.1.2).toFinset.powersetCard 2) //
      ({x.1.1.1, x.1.1.2} ∪ x.2.1 : Finset (Fin 4)) = Finset.univ} = 2 := by
  decide

private lemma card_fin4_adjDart_commonNeighbors_top :
    let H := (⊤ : SimpleGraph (Fin 4))
    Fintype.card {x : (Σ d : H.Dart, (H.commonNeighbors d.fst d.snd).toFinset.powersetCard 2) //
      ({x.1.fst, x.1.snd} ∪ x.2.1 : Finset (Fin 4)) = Finset.univ} = 12 := by
  decide

private lemma card_fin4_adjDart_commonNeighbors_diamond :
    let H := diamondGraph
    Fintype.card {x : (Σ d : H.Dart, (H.commonNeighbors d.fst d.snd).toFinset.powersetCard 2) //
      ({x.1.fst, x.1.snd} ∪ x.2.1 : Finset (Fin 4)) = Finset.univ} = 2 := by
  decide

private lemma iso_cycle4_or_diamond_of_nonAdj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v x y : V} (huv : u ≠ v) (hna : ¬ G.Adj u v) (hxy : x ≠ y)
    (hux : G.Adj u x) (hvx : G.Adj v x) (huy : G.Adj u y) (hvy : G.Adj v y) :
    let Q : Finset V := {u, v, x, y}
    Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)) ∨
      Nonempty (diamondGraph ≃g G.induce (Q : Set V)) := by
  intro Q
  have hux_ne : u ≠ x := hux.ne
  have huy_ne : u ≠ y := huy.ne
  have hvx_ne : v ≠ x := hvx.ne
  have hvy_ne : v ≠ y := hvy.ne
  have hcard : #Q = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy]
    · simp [hvx_ne, hvy_ne]
    · simp [huv, hux_ne, huy_ne]
  by_cases hadj : G.Adj x y
  · right
    let f : Fin 4 → Q :=
      ![⟨u, by simp [Q]⟩, ⟨x, by simp [Q]⟩, ⟨y, by simp [Q]⟩, ⟨v, by simp [Q]⟩]
    have hinj : Function.Injective f :=
      injective_fin4_subtype f hux_ne huy_ne huv hxy hvx_ne.symm hvy_ne.symm
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
    refine ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    fin_cases a <;> fin_cases b <;>
      simp [f, diamondGraph_adj, hux, hux.symm, huy, huy.symm,
        hvx, hvx.symm, hvy, hvy.symm, hadj, hadj.symm, hna, G.adj_comm]
  · left
    let f : Fin 4 → Q :=
      ![⟨u, by simp [Q]⟩, ⟨x, by simp [Q]⟩, ⟨v, by simp [Q]⟩, ⟨y, by simp [Q]⟩]
    have hinj : Function.Injective f :=
      injective_fin4_subtype f hux_ne huv huy_ne hvx_ne.symm hxy hvy_ne
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
    refine ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    fin_cases a <;> fin_cases b <;>
      simp [f, cycleGraph_adj, (by decide : (-2 : Fin 4) ≠ 1), (by decide : (-3 : Fin 4) = 1),
        hux, hux.symm, huy, huy.symm, hvx, hvx.symm, hvy, hvy.symm, hna, hadj, G.adj_comm]

private lemma iso_top4_or_diamond_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v x y : V} (huv : G.Adj u v) (hxy : x ≠ y)
    (hux : G.Adj u x) (hvx : G.Adj v x) (huy : G.Adj u y) (hvy : G.Adj v y) :
    let Q : Finset V := {u, v, x, y}
    Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q : Set V)) ∨
      Nonempty (diamondGraph ≃g G.induce (Q : Set V)) := by
  intro Q
  have huv_ne : u ≠ v := huv.ne
  have hux_ne : u ≠ x := hux.ne
  have huy_ne : u ≠ y := huy.ne
  have hvx_ne : v ≠ x := hvx.ne
  have hvy_ne : v ≠ y := hvy.ne
  have hcard : #Q = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy]
    · simp [hvx_ne, hvy_ne]
    · simp [huv_ne, hux_ne, huy_ne]
  by_cases hadj : G.Adj x y
  · left
    let f : Fin 4 → Q :=
      ![⟨u, by simp [Q]⟩, ⟨v, by simp [Q]⟩, ⟨x, by simp [Q]⟩, ⟨y, by simp [Q]⟩]
    have hinj : Function.Injective f :=
      injective_fin4_subtype f huv_ne hux_ne huy_ne hvx_ne hvy_ne hxy
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
    refine ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    fin_cases a <;> fin_cases b <;>
      simp [f, huv, huv.symm, hux, hux.symm, huy, huy.symm,
        hvx, hvx.symm, hvy, hvy.symm, hadj, hadj.symm]
  · right
    let f : Fin 4 → Q :=
      ![⟨x, by simp [Q]⟩, ⟨u, by simp [Q]⟩, ⟨v, by simp [Q]⟩, ⟨y, by simp [Q]⟩]
    have hinj : Function.Injective f :=
      injective_fin4_subtype f hux_ne.symm hvx_ne.symm hxy huv_ne huy_ne hvy_ne
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
    refine ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    fin_cases a <;> fin_cases b <;>
      simp [f, diamondGraph_adj, huv, huv.symm, hux, hux.symm, huy, huy.symm,
        hvx, hvx.symm, hvy, hvy.symm, hadj, G.adj_comm]

/-- In a strongly regular graph `IsSRGWith n k ℓ μ`,
`2 * (2 * t_{\mathrm{ind}}(C_4, G) + t_{\mathrm{ind}}(K_4^-, G)) =
  n * (n - 1 - k) * \binom{\mu}{2}`. -/
theorem two_mul_two_mul_cycleGraph_four_add_diamondGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) :
    2 * (2 * G.inducedSubgraphCopyCount (cycleGraph 4) +
        G.inducedSubgraphCopyCount diamondGraph) = n * (n - 1 - k) * μ.choose 2 := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let NonAdj := {p : V × V // p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2}
  let Cfg := Σ p : NonAdj, (G.commonNeighbors p.1.1 p.1.2).toFinset.powersetCard 2
  have hCfg : Fintype.card Cfg = n * (n - 1 - k) * μ.choose 2 := by
    rw [Fintype.card_sigma]
    have hfib : ∀ p : NonAdj,
        Fintype.card ((G.commonNeighbors p.1.1 p.1.2).toFinset.powersetCard 2) = μ.choose 2 := by
      intro p
      rw [Fintype.card_coe, Finset.card_powersetCard, Set.toFinset_card,
        h.of_not_adj p.2.1 p.2.2]
    rw [Finset.sum_congr rfl fun p _ ↦ hfib p, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      srg_card_nonAdjPair h]
  let vset (c : Cfg) : (Finset.univ : Finset V).powersetCard 4 := by
    refine ⟨{c.1.1.1, c.1.1.2} ∪ c.2.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
    obtain ⟨x, y, hxy, hc2⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp c.2.2).2
    have hx_mem : x ∈ (G.commonNeighbors c.1.1.1 c.1.1.2).toFinset :=
      (Finset.mem_powersetCard.mp c.2.2).1 (by rw [hc2]; simp)
    have hy_mem : y ∈ (G.commonNeighbors c.1.1.1 c.1.1.2).toFinset :=
      (Finset.mem_powersetCard.mp c.2.2).1 (by rw [hc2]; simp)
    rw [Set.mem_toFinset, mem_commonNeighbors] at hx_mem hy_mem
    have hdisj : Disjoint ({c.1.1.1, c.1.1.2} : Finset V) {x, y} := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
      · exact G.loopless.irrefl _ hx_mem.1
      · exact G.loopless.irrefl _ hy_mem.1
      · exact G.loopless.irrefl _ hx_mem.2
      · exact G.loopless.irrefl _ hy_mem.2
    rw [hc2, Finset.card_union_of_disjoint hdisj, Finset.card_pair c.1.2.1, Finset.card_pair hxy]
  have hfib_card : ∀ Q : (Finset.univ : Finset V).powersetCard 4,
      Fintype.card {c : Cfg // vset c = Q} =
        if Nonempty (cycleGraph 4 ≃g G.induce (Q.1 : Set V)) then 4
        else if Nonempty (diamondGraph ≃g G.induce (Q.1 : Set V)) then 2
        else 0 := by
    intro Q
    let fibIso {H : SimpleGraph (Fin 4)} [DecidableRel H.Adj]
        (φ : H ≃g G.induce (Q.1 : Set V)) :
        {c : Cfg // vset c = Q} ≃
          {x : (Σ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2},
            (H.commonNeighbors p.1.1 p.1.2).toFinset.powersetCard 2) //
            ({x.1.1.1, x.1.1.2} ∪ x.2.1 : Finset (Fin 4)) = Finset.univ} := by
      have hsub_u : ∀ {c : Cfg}, vset c = Q → c.1.1.1 ∈ Q.1 := fun hc ↦ by
        rw [← congrArg Subtype.val hc]
        exact Finset.mem_union_left _ (by simp)
      have hsub_v : ∀ {c : Cfg}, vset c = Q → c.1.1.2 ∈ Q.1 := fun hc ↦ by
        rw [← congrArg Subtype.val hc]
        exact Finset.mem_union_left _ (by simp)
      have hsub_P : ∀ {c : Cfg}, vset c = Q → ∀ z ∈ c.2.1, z ∈ Q.1 := fun hc z hz ↦ by
        rw [← congrArg Subtype.val hc]
        exact Finset.mem_union_right _ hz
      refine
        { toFun := fun ⟨c, hc⟩ ↦ ?_
          invFun := fun ⟨x, hx⟩ ↦ ?_
          left_inv := fun ⟨c, hc⟩ ↦ ?_
          right_inv := fun ⟨x, hx⟩ ↦ ?_ }
      · let a := φ.symm ⟨c.1.1.1, hsub_u hc⟩
        let b := φ.symm ⟨c.1.1.2, hsub_v hc⟩
        have hab_ne : a ≠ b := fun heq ↦ c.1.2.1 (congrArg Subtype.val (φ.symm.injective heq))
        have hab_na : ¬ H.Adj a b := fun hadj ↦ c.1.2.2 (φ.symm.map_rel_iff.mp hadj)
        let P' : Finset (Fin 4) := c.2.1.attach.map
          ⟨fun (z : c.2.1) ↦ φ.symm ⟨z.1, hsub_P hc z.1 z.2⟩, fun z₁ z₂ h ↦
            Subtype.ext (Subtype.mk.inj (φ.symm.injective h))⟩
        have hP'sub : P' ⊆ (H.commonNeighbors a b).toFinset := by
          intro w hw
          obtain ⟨⟨z, hz⟩, -, rfl⟩ := Finset.mem_map.mp hw
          have hz_nb := (Finset.mem_powersetCard.mp c.2.2).1 hz
          rw [Set.mem_toFinset, mem_commonNeighbors] at hz_nb ⊢
          exact ⟨φ.symm.map_rel_iff.mpr hz_nb.1, φ.symm.map_rel_iff.mpr hz_nb.2⟩
        have hP'card : #P' = 2 := by
          rw [Finset.card_map, Finset.card_attach, (Finset.mem_powersetCard.mp c.2.2).2]
        refine ⟨⟨⟨(a, b), hab_ne, hab_na⟩, ⟨P', Finset.mem_powersetCard.mpr ⟨hP'sub, hP'card⟩⟩⟩, ?_⟩
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
          iff_true]
        have hwQ : (φ w).1 ∈ (vset c).1 := by
          rw [congrArg Subtype.val hc]
          exact (φ w).2
        rcases Finset.mem_union.mp hwQ with h12 | hP
        · rcases Finset.mem_insert.mp h12 with heq | heq
          · exact Or.inl (Or.inl (φ.eq_symm_apply.mpr (Subtype.ext heq)))
          · rw [Finset.mem_singleton] at heq
            exact Or.inl (Or.inr (φ.eq_symm_apply.mpr (Subtype.ext heq)))
        · right
          exact Finset.mem_map.mpr ⟨⟨(φ w).1, hP⟩, Finset.mem_attach _ _, φ.symm_apply_apply w⟩
      · let u := (φ x.1.1.1).1
        let v := (φ x.1.1.2).1
        have huv_ne : u ≠ v := fun heq ↦
          x.1.2.1 (φ.injective (Subtype.ext heq))
        have huv_na : ¬ G.Adj u v := fun hadj ↦
          x.1.2.2 (φ.map_rel_iff.mp hadj)
        let P : Finset V := x.2.1.map ⟨fun w ↦ (φ w).1, fun w₁ w₂ h ↦
          φ.injective (Subtype.ext h)⟩
        have hPsub : P ⊆ (G.commonNeighbors u v).toFinset := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
          have hw_nb := (Finset.mem_powersetCard.mp x.2.2).1 hw
          rw [Set.mem_toFinset, mem_commonNeighbors] at hw_nb ⊢
          exact ⟨φ.map_rel_iff.mpr hw_nb.1, φ.map_rel_iff.mpr hw_nb.2⟩
        have hPcard : #P = 2 := by
          rw [Finset.card_map, (Finset.mem_powersetCard.mp x.2.2).2]
        refine ⟨⟨⟨(u, v), huv_ne, huv_na⟩, ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub, hPcard⟩⟩⟩, ?_⟩
        apply Subtype.ext
        ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · rcases Finset.mem_union.mp hz with h12 | hP
          · rcases Finset.mem_insert.mp h12 with rfl | h2
            · exact (φ _).2
            · rw [Finset.mem_singleton.mp h2]; exact (φ _).2
          · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hP
            exact (φ w).2
        · have hw := Finset.mem_univ (φ.symm ⟨z, hz⟩)
          rw [← hx] at hw
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with (heq | heq) | hwP
          · refine Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl ?_))
            simpa [u] using congrArg (fun t ↦ (φ t).1) heq
          · refine Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inr
              (Finset.mem_singleton.mpr ?_)))
            simpa [v] using congrArg (fun t ↦ (φ t).1) heq
          · refine Finset.mem_union_right _ (Finset.mem_map.mpr
              ⟨φ.symm ⟨z, hz⟩, hwP, ?_⟩)
            exact congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)
      · apply Subtype.ext
        refine Sigma.subtype_ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
        · exact congrArg Subtype.val (φ.apply_symm_apply ⟨c.1.1.1, hsub_u hc⟩)
        · exact congrArg Subtype.val (φ.apply_symm_apply ⟨c.1.1.2, hsub_v hc⟩)
        · exact map_attach_symm_map φ c.2.1 (hsub_P hc)
      · apply Subtype.ext
        refine Sigma.subtype_ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
        · exact φ.symm_apply_apply x.1.1.1
        · exact φ.symm_apply_apply x.1.1.2
        · exact attach_map_symm_map φ x.2.1 fun z hz ↦ by
            obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
            exact (φ w).2
    by_cases hC4 : Nonempty (cycleGraph 4 ≃g G.induce (Q.1 : Set V))
    · simp only [hC4, ↓reduceIte]
      obtain ⟨φ⟩ := hC4
      rw [Fintype.card_congr (fibIso φ)]
      exact card_fin4_nonAdjPair_commonNeighbors
    · by_cases hD4 : Nonempty (diamondGraph ≃g G.induce (Q.1 : Set V))
      · simp only [hC4, ↓reduceIte, hD4]
        obtain ⟨φ⟩ := hD4
        rw [Fintype.card_congr (fibIso φ)]
        exact card_fin4_nonAdjPair_commonNeighbors_diamond
      · simp only [hC4, ↓reduceIte, hD4]
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
        obtain ⟨x, y, hxy, hc2⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp c.2.2).2
        have hx_mem : x ∈ (G.commonNeighbors c.1.1.1 c.1.1.2).toFinset :=
          (Finset.mem_powersetCard.mp c.2.2).1 (by rw [hc2]; simp)
        have hy_mem : y ∈ (G.commonNeighbors c.1.1.1 c.1.1.2).toFinset :=
          (Finset.mem_powersetCard.mp c.2.2).1 (by rw [hc2]; simp)
        rw [Set.mem_toFinset, mem_commonNeighbors] at hx_mem hy_mem
        have hQ_eq : ({c.1.1.1, c.1.1.2, x, y} : Finset V) = Q.1 := by
          rw [← congrArg Subtype.val hc]
          dsimp only [vset]
          rw [hc2]
          ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rcases iso_cycle4_or_diamond_of_nonAdj c.1.2.1 c.1.2.2 hxy
            hx_mem.1 hx_mem.2 hy_mem.1 hy_mem.2 with h1 | h2
        · rw [hQ_eq] at h1; exact hC4 h1
        · rw [hQ_eq] at h2; exact hD4 h2
  have hsum_fib : Fintype.card Cfg =
      ∑ Q : (Finset.univ : Finset V).powersetCard 4, Fintype.card {c : Cfg // vset c = Q} := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv vset).symm, Fintype.card_sigma]
  rw [hCfg] at hsum_fib
  rw [hsum_fib]
  simp_rw [hfib_card]
  have hdisj : Disjoint
      (((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
        Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)))
      (((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
        Nonempty (diamondGraph ≃g G.induce (Q : Set V))) := by
    rw [Finset.disjoint_left]
    intro Q hQ₁ hQ₂
    obtain ⟨φ₁⟩ := (Finset.mem_filter.mp hQ₁).2
    obtain ⟨φ₂⟩ := (Finset.mem_filter.mp hQ₂).2
    have hiso := φ₁.trans φ₂.symm
    have h1 : Fintype.card (cycleGraph 4).edgeSet = Fintype.card diamondGraph.edgeSet :=
      Fintype.card_congr
        { toFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map hiso e,
            Sym2.ind (fun _ _ h ↦ by simpa [mem_edgeSet] using hiso.map_rel_iff.mpr h) e he⟩
          invFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map hiso.symm e,
            Sym2.ind (fun _ _ h ↦ by simpa [mem_edgeSet] using hiso.symm.map_rel_iff.mpr h) e he⟩
          left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
          right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) }
    have hc4 : Fintype.card (cycleGraph 4).edgeSet = 4 := by decide
    have hd4 : Fintype.card diamondGraph.edgeSet = 5 := by decide
    omega
  have hC4_card : G.inducedSubgraphCopyCount (cycleGraph 4) =
      #(((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
        Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V))) := by
    rw [inducedSubgraphCopyCount_eq_card_finset]
    refine congrArg Finset.card (Finset.ext fun Q ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, iff_and_self]
    rintro ⟨φ⟩
    have hcard := Fintype.card_congr φ.toEquiv
    simpa [Fintype.card_fin] using hcard.symm
  have hD4_card : G.inducedSubgraphCopyCount diamondGraph =
      #(((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
        Nonempty (diamondGraph ≃g G.induce (Q : Set V))) := by
    rw [inducedSubgraphCopyCount_eq_card_finset]
    refine congrArg Finset.card (Finset.ext fun Q ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, iff_and_self]
    rintro ⟨φ⟩
    have hcard := Fintype.card_congr φ.toEquiv
    simpa [Fintype.card_fin] using hcard.symm
  have hsplit : (∑ Q : (Finset.univ : Finset V).powersetCard 4,
      if Nonempty (cycleGraph 4 ≃g G.induce (Q.1 : Set V)) then 4
      else if Nonempty (diamondGraph ≃g G.induce (Q.1 : Set V)) then 2
      else 0) =
      4 * #(((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
          Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V))) +
        2 * #(((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
          Nonempty (diamondGraph ≃g G.induce (Q : Set V))) := by
    rw [Finset.sum_coe_sort ((Finset.univ : Finset V).powersetCard 4)
      (fun (Q : Finset V) ↦
        if Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)) then 4
        else if Nonempty (diamondGraph ≃g G.induce (Q : Set V)) then 2
        else 0)]
    have hadd : ∀ Q ∈ (Finset.univ : Finset V).powersetCard 4,
        (if Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)) then 4
        else if Nonempty (diamondGraph ≃g G.induce (Q : Set V)) then 2
        else 0) =
          (if Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)) then 4 else 0) +
          (if Nonempty (diamondGraph ≃g G.induce (Q : Set V)) then 2 else 0) := by
      intro Q hQ
      by_cases h1 : Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V))
      · have h2 : ¬ Nonempty (diamondGraph ≃g G.induce (Q : Set V)) := fun h2 ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hQ, h1⟩)
            (Finset.mem_filter.mpr ⟨hQ, h2⟩)
        simp [h1, h2]
      · simp [h1]
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      mul_comm _ 4, mul_comm _ 2]
  rw [hsplit, ← hC4_card, ← hD4_card]
  omega

/-- In a strongly regular graph `IsSRGWith n k ℓ μ`,
`2 * (6 * t_{\mathrm{ind}}(K_4, G) + t_{\mathrm{ind}}(K_4^-, G)) = n * k * \binom{\ell}{2}`. -/
theorem two_mul_six_mul_top_four_add_diamondGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) :
    2 * (6 * G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 4)) +
        G.inducedSubgraphCopyCount diamondGraph) = n * k * ℓ.choose 2 := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let Cfg := Σ d : G.Dart, (G.commonNeighbors d.fst d.snd).toFinset.powersetCard 2
  have hCfg : Fintype.card Cfg = n * k * ℓ.choose 2 := by
    rw [Fintype.card_sigma]
    have hfib : ∀ d : G.Dart,
        Fintype.card ((G.commonNeighbors d.fst d.snd).toFinset.powersetCard 2) = ℓ.choose 2 := by
      intro d
      rw [Fintype.card_coe, Finset.card_powersetCard, Set.toFinset_card,
        h.of_adj d.fst d.snd d.adj]
    rw [Finset.sum_congr rfl fun d _ ↦ hfib d, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      G.dart_card_eq_twice_card_edges, h.two_mul_card_edgeFinset]
  let vset (c : Cfg) : (Finset.univ : Finset V).powersetCard 4 := by
    refine ⟨{c.1.fst, c.1.snd} ∪ c.2.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
    obtain ⟨x, y, hxy, hc2⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp c.2.2).2
    have hx_mem : x ∈ (G.commonNeighbors c.1.fst c.1.snd).toFinset :=
      (Finset.mem_powersetCard.mp c.2.2).1 (by rw [hc2]; simp)
    have hy_mem : y ∈ (G.commonNeighbors c.1.fst c.1.snd).toFinset :=
      (Finset.mem_powersetCard.mp c.2.2).1 (by rw [hc2]; simp)
    rw [Set.mem_toFinset, mem_commonNeighbors] at hx_mem hy_mem
    have hdisj : Disjoint ({c.1.fst, c.1.snd} : Finset V) {x, y} := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
      · exact G.loopless.irrefl _ hx_mem.1
      · exact G.loopless.irrefl _ hy_mem.1
      · exact G.loopless.irrefl _ hx_mem.2
      · exact G.loopless.irrefl _ hy_mem.2
    rw [hc2, Finset.card_union_of_disjoint hdisj, Finset.card_pair c.1.adj.ne, Finset.card_pair hxy]
  have hfib_card : ∀ Q : (Finset.univ : Finset V).powersetCard 4,
      Fintype.card {c : Cfg // vset c = Q} =
        if Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q.1 : Set V)) then 12
        else if Nonempty (diamondGraph ≃g G.induce (Q.1 : Set V)) then 2
        else 0 := by
    intro Q
    let fibIso {H : SimpleGraph (Fin 4)} [DecidableRel H.Adj]
        (φ : H ≃g G.induce (Q.1 : Set V)) :
        {c : Cfg // vset c = Q} ≃
          {x : (Σ d : H.Dart, (H.commonNeighbors d.fst d.snd).toFinset.powersetCard 2) //
            ({x.1.fst, x.1.snd} ∪ x.2.1 : Finset (Fin 4)) = Finset.univ} := by
      have hsub_u : ∀ {c : Cfg}, vset c = Q → c.1.fst ∈ Q.1 := fun hc ↦ by
        rw [← congrArg Subtype.val hc]
        exact Finset.mem_union_left _ (by simp)
      have hsub_v : ∀ {c : Cfg}, vset c = Q → c.1.snd ∈ Q.1 := fun hc ↦ by
        rw [← congrArg Subtype.val hc]
        exact Finset.mem_union_left _ (by simp)
      have hsub_P : ∀ {c : Cfg}, vset c = Q → ∀ z ∈ c.2.1, z ∈ Q.1 := fun hc z hz ↦ by
        rw [← congrArg Subtype.val hc]
        exact Finset.mem_union_right _ hz
      refine
        { toFun := fun ⟨c, hc⟩ ↦ ?_
          invFun := fun ⟨x, hx⟩ ↦ ?_
          left_inv := fun ⟨c, hc⟩ ↦ ?_
          right_inv := fun ⟨x, hx⟩ ↦ ?_ }
      · let a := φ.symm ⟨c.1.fst, hsub_u hc⟩
        let b := φ.symm ⟨c.1.snd, hsub_v hc⟩
        have hab : H.Adj a b := φ.symm.map_rel_iff.mpr c.1.adj
        let P' : Finset (Fin 4) := c.2.1.attach.map
          ⟨fun (z : c.2.1) ↦ φ.symm ⟨z.1, hsub_P hc z.1 z.2⟩, fun z₁ z₂ h ↦
            Subtype.ext (Subtype.mk.inj (φ.symm.injective h))⟩
        have hP'sub : P' ⊆ (H.commonNeighbors a b).toFinset := by
          intro w hw
          obtain ⟨⟨z, hz⟩, -, rfl⟩ := Finset.mem_map.mp hw
          have hz_nb := (Finset.mem_powersetCard.mp c.2.2).1 hz
          rw [Set.mem_toFinset, mem_commonNeighbors] at hz_nb ⊢
          exact ⟨φ.symm.map_rel_iff.mpr hz_nb.1, φ.symm.map_rel_iff.mpr hz_nb.2⟩
        have hP'card : #P' = 2 := by
          rw [Finset.card_map, Finset.card_attach, (Finset.mem_powersetCard.mp c.2.2).2]
        refine ⟨⟨⟨(a, b), hab⟩, ⟨P', Finset.mem_powersetCard.mpr ⟨hP'sub, hP'card⟩⟩⟩, ?_⟩
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
          iff_true]
        have hwQ : (φ w).1 ∈ (vset c).1 := by
          rw [congrArg Subtype.val hc]
          exact (φ w).2
        rcases Finset.mem_union.mp hwQ with h12 | hP
        · rcases Finset.mem_insert.mp h12 with heq | heq
          · exact Or.inl (Or.inl (φ.eq_symm_apply.mpr (Subtype.ext heq)))
          · rw [Finset.mem_singleton] at heq
            exact Or.inl (Or.inr (φ.eq_symm_apply.mpr (Subtype.ext heq)))
        · right
          exact Finset.mem_map.mpr ⟨⟨(φ w).1, hP⟩, Finset.mem_attach _ _, φ.symm_apply_apply w⟩
      · let u := (φ x.1.fst).1
        let v := (φ x.1.snd).1
        have huv : G.Adj u v := φ.map_rel_iff.mpr x.1.adj
        let P : Finset V := x.2.1.map ⟨fun w ↦ (φ w).1, fun w₁ w₂ h ↦
          φ.injective (Subtype.ext h)⟩
        have hPsub : P ⊆ (G.commonNeighbors u v).toFinset := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
          have hw_nb := (Finset.mem_powersetCard.mp x.2.2).1 hw
          rw [Set.mem_toFinset, mem_commonNeighbors] at hw_nb ⊢
          exact ⟨φ.map_rel_iff.mpr hw_nb.1, φ.map_rel_iff.mpr hw_nb.2⟩
        have hPcard : #P = 2 := by
          rw [Finset.card_map, (Finset.mem_powersetCard.mp x.2.2).2]
        refine ⟨⟨⟨(u, v), huv⟩, ⟨P, Finset.mem_powersetCard.mpr ⟨hPsub, hPcard⟩⟩⟩, ?_⟩
        apply Subtype.ext
        ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · rcases Finset.mem_union.mp hz with h12 | hP
          · rcases Finset.mem_insert.mp h12 with rfl | h2
            · exact (φ _).2
            · rw [Finset.mem_singleton.mp h2]; exact (φ _).2
          · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hP
            exact (φ w).2
        · have hw := Finset.mem_univ (φ.symm ⟨z, hz⟩)
          rw [← hx] at hw
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with (heq | heq) | hwP
          · refine Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl ?_))
            simpa [u] using congrArg (fun t ↦ (φ t).1) heq
          · refine Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inr
              (Finset.mem_singleton.mpr ?_)))
            simpa [v] using congrArg (fun t ↦ (φ t).1) heq
          · refine Finset.mem_union_right _ (Finset.mem_map.mpr
              ⟨φ.symm ⟨z, hz⟩, hwP, ?_⟩)
            exact congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)
      · apply Subtype.ext
        refine Sigma.subtype_ext (Dart.ext _ _ (Prod.ext ?_ ?_)) ?_
        · exact congrArg Subtype.val (φ.apply_symm_apply ⟨c.1.fst, hsub_u hc⟩)
        · exact congrArg Subtype.val (φ.apply_symm_apply ⟨c.1.snd, hsub_v hc⟩)
        · exact map_attach_symm_map φ c.2.1 (hsub_P hc)
      · apply Subtype.ext
        refine Sigma.subtype_ext (Dart.ext _ _ (Prod.ext ?_ ?_)) ?_
        · exact φ.symm_apply_apply x.1.fst
        · exact φ.symm_apply_apply x.1.snd
        · exact attach_map_symm_map φ x.2.1 fun z hz ↦ by
            obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
            exact (φ w).2
    by_cases hK4 : Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q.1 : Set V))
    · simp only [hK4, ↓reduceIte]
      obtain ⟨φ⟩ := hK4
      rw [Fintype.card_congr (fibIso φ)]
      exact card_fin4_adjDart_commonNeighbors_top
    · by_cases hD4 : Nonempty (diamondGraph ≃g G.induce (Q.1 : Set V))
      · simp only [hK4, ↓reduceIte, hD4]
        obtain ⟨φ⟩ := hD4
        rw [Fintype.card_congr (fibIso φ)]
        exact card_fin4_adjDart_commonNeighbors_diamond
      · simp only [hK4, ↓reduceIte, hD4]
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
        obtain ⟨x, y, hxy, hc2⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp c.2.2).2
        have hx_mem : x ∈ (G.commonNeighbors c.1.fst c.1.snd).toFinset :=
          (Finset.mem_powersetCard.mp c.2.2).1 (by rw [hc2]; simp)
        have hy_mem : y ∈ (G.commonNeighbors c.1.fst c.1.snd).toFinset :=
          (Finset.mem_powersetCard.mp c.2.2).1 (by rw [hc2]; simp)
        rw [Set.mem_toFinset, mem_commonNeighbors] at hx_mem hy_mem
        have hQ_eq : ({c.1.fst, c.1.snd, x, y} : Finset V) = Q.1 := by
          rw [← congrArg Subtype.val hc]
          dsimp only [vset]
          rw [hc2]
          ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rcases iso_top4_or_diamond_of_adj c.1.adj hxy
            hx_mem.1 hx_mem.2 hy_mem.1 hy_mem.2 with h1 | h2
        · rw [hQ_eq] at h1; exact hK4 h1
        · rw [hQ_eq] at h2; exact hD4 h2
  have hsum_fib : Fintype.card Cfg =
      ∑ Q : (Finset.univ : Finset V).powersetCard 4, Fintype.card {c : Cfg // vset c = Q} := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv vset).symm, Fintype.card_sigma]
  rw [hCfg] at hsum_fib
  rw [hsum_fib]
  simp_rw [hfib_card]
  have hdisj : Disjoint
      (((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
        Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q : Set V)))
      (((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
        Nonempty (diamondGraph ≃g G.induce (Q : Set V))) := by
    rw [Finset.disjoint_left]
    intro Q hQ₁ hQ₂
    obtain ⟨φ₁⟩ := (Finset.mem_filter.mp hQ₁).2
    obtain ⟨φ₂⟩ := (Finset.mem_filter.mp hQ₂).2
    have hiso := φ₁.trans φ₂.symm
    have h1 : Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = Fintype.card diamondGraph.edgeSet :=
      Fintype.card_congr
        { toFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map hiso e,
            Sym2.ind (fun _ _ h ↦ by simpa [mem_edgeSet] using hiso.map_rel_iff.mpr h) e he⟩
          invFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map hiso.symm e,
            Sym2.ind (fun _ _ h ↦ by simpa [mem_edgeSet] using hiso.symm.map_rel_iff.mpr h) e he⟩
          left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
          right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) }
    have hk4 : Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by decide
    have hd4 : Fintype.card diamondGraph.edgeSet = 5 := by decide
    omega
  have hK4_card : G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 4)) =
      #(((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
        Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q : Set V))) := by
    rw [inducedSubgraphCopyCount_eq_card_finset]
    refine congrArg Finset.card (Finset.ext fun Q ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, iff_and_self]
    rintro ⟨φ⟩
    have hcard := Fintype.card_congr φ.toEquiv
    simpa [Fintype.card_fin] using hcard.symm
  have hD4_card : G.inducedSubgraphCopyCount diamondGraph =
      #(((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
        Nonempty (diamondGraph ≃g G.induce (Q : Set V))) := by
    rw [inducedSubgraphCopyCount_eq_card_finset]
    refine congrArg Finset.card (Finset.ext fun Q ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, iff_and_self]
    rintro ⟨φ⟩
    have hcard := Fintype.card_congr φ.toEquiv
    simpa [Fintype.card_fin] using hcard.symm
  have hsplit : (∑ Q : (Finset.univ : Finset V).powersetCard 4,
      if Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q.1 : Set V)) then 12
      else if Nonempty (diamondGraph ≃g G.induce (Q.1 : Set V)) then 2
      else 0) =
      12 * #(((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
          Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q : Set V))) +
        2 * #(((Finset.univ : Finset V).powersetCard 4).filter fun (Q : Finset V) ↦
          Nonempty (diamondGraph ≃g G.induce (Q : Set V))) := by
    rw [Finset.sum_coe_sort ((Finset.univ : Finset V).powersetCard 4)
      (fun (Q : Finset V) ↦
        if Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q : Set V)) then 12
        else if Nonempty (diamondGraph ≃g G.induce (Q : Set V)) then 2
        else 0)]
    have hadd : ∀ Q ∈ (Finset.univ : Finset V).powersetCard 4,
        (if Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q : Set V)) then 12
        else if Nonempty (diamondGraph ≃g G.induce (Q : Set V)) then 2
        else 0) =
          (if Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q : Set V)) then 12 else 0) +
          (if Nonempty (diamondGraph ≃g G.induce (Q : Set V)) then 2 else 0) := by
      intro Q hQ
      by_cases h1 : Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q : Set V))
      · have h2 : ¬ Nonempty (diamondGraph ≃g G.induce (Q : Set V)) := fun h2 ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hQ, h1⟩)
            (Finset.mem_filter.mpr ⟨hQ, h2⟩)
        simp [h1, h2]
      · simp [h1]
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      mul_comm _ 12, mul_comm _ 2]
  rw [hsplit, ← hK4_card, ← hD4_card]
  omega

/-- Eliminating `diamondGraph` between the two 4-vertex counting identities gives
`2 * (2 * t_{\mathrm{ind}}(C_4, G) - 6 * t_{\mathrm{ind}}(K_4, G)) =
  n * (n - 1 - k) * \binom{\mu}{2} - n * k * \binom{\ell}{2}` in `ℤ`. -/
theorem two_mul_two_mul_cycleGraph_four_sub_six_mul_top_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) :
    2 * (2 * (G.inducedSubgraphCopyCount (cycleGraph 4) : ℤ) -
        6 * (G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 4)) : ℤ)) =
      (n : ℤ) * ((n : ℤ) - 1 - k) * (μ.choose 2 : ℤ) - (n : ℤ) * k * (ℓ.choose 2 : ℤ) := by
  classical
  have h1 := congrArg (Nat.cast (R := ℤ)) h.two_mul_two_mul_cycleGraph_four_add_diamondGraph
  have h2 := congrArg (Nat.cast (R := ℤ)) h.two_mul_six_mul_top_four_add_diamondGraph
  push_cast at h1 h2
  rcases isEmpty_or_nonempty V with hem | ⟨⟨v₀⟩⟩
  · have hn0 : n = 0 := by rw [← h.card]; exact Fintype.card_eq_zero
    subst hn0
    simp only [Nat.cast_zero, zero_sub, zero_mul, sub_zero] at h1 h2 ⊢
    omega
  · have hk_lt : k + 1 ≤ n := by
      rw [← h.card]
      have hdeg := h.regular v₀
      rw [← card_neighborFinset_eq_degree] at hdeg
      have hle : #(insert v₀ (G.neighborFinset v₀)) ≤ #(Finset.univ : Finset V) :=
        Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀), hdeg,
        Finset.card_univ] at hle
      omega
    have hsub : ((n - 1 - k : ℕ) : ℤ) = (n : ℤ) - 1 - k := by omega
    rw [hsub] at h1
    linarith

end IsSRGWith

end SimpleGraph
