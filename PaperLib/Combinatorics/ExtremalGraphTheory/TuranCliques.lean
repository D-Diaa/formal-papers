/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.TrianglePacking.ZykovSymmetrization
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Turán Clique Numbers and Erdős's Generalized Turán Theorem for Cliques

Exact clique-counting formulas for complete joins and complete multipartite graphs, recursive and
averaging bounds for the Turán clique number `turanCliqueNumber t k r`, and Erdős's generalized
Turán theorem (1962) with uniqueness.

## Main declarations

* `SimpleGraph.copyCount_top_eq_card_cliqueFinset`,
  `SimpleGraph.copyCount_top_fin_eq_card_cliqueFinset`,
  `SimpleGraph.card_cliqueFinset_join`, `SimpleGraph.card_cliqueFinset_bot_join`,
  `SimpleGraph.card_cliqueFinset_top_join`,
  `SimpleGraph.card_cliqueFinset_completeMultipartiteGraphFin`.
* `SimpleGraph.turanCliqueNumber` (`_def`, `_zero`, `_one`, `_zero_parts`, `_one_parts`,
  `_eq_zero_of_lt`, `_eq_zero_of_card_lt`, `_eq_choose_of_le`, `_pos_iff`,
  `_pos_iff_eq_zero_or`, `_eq_add_mul`, `_succ`, `_mono_left`, `_strictMonoOn_left`,
  `_mul_sub_le`, `choose_mul_natDiv_pow_le_turanCliqueNumber`,
  `turanCliqueNumber_le_choose_mul_div_pow`), `SimpleGraph.turanGraphIsoJoin`.
* `SimpleGraph.CliqueFree.card_cliqueFinset_le_turanCliqueNumber`,
  `SimpleGraph.erdos_clique_turan`, `SimpleGraph.generalizedExtremalNumber_top_top`.
* Non-vacuity and sharpness witnesses on `Fin 5` and `Fin 4`.
-/

public section

open Finset Fintype

namespace SimpleGraph

/-! ### Complete-Graph Copy Counts and Join Clique Counting -/

section JoinCliques

/-- Unlabelled copies of `⊤ : SimpleGraph W` in a finite graph `G` are counted by the
`(Fintype.card W)`-cliques of `G`. -/
private theorem copyCount_top_eq_card_cliqueFinset {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    G.copyCount (⊤ : SimpleGraph W) = #(G.cliqueFinset (Fintype.card W)) := by
  classical
  have haut :
      Nat.card ((⊤ : SimpleGraph W) ≃g (⊤ : SimpleGraph W)) = (Fintype.card W).factorial := by
    let e : ((⊤ : SimpleGraph W) ≃g (⊤ : SimpleGraph W)) ≃ Equiv.Perm W :=
      { toFun := fun σ ↦ σ.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm]
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph W)
  rw [labelledCopyCount_top, haut] at horb
  exact (Nat.mul_left_cancel (Nat.factorial_pos _) horb).symm

/-- `Fin`-indexed specialization of `SimpleGraph.copyCount_top_eq_card_cliqueFinset`. -/
theorem copyCount_top_fin_eq_card_cliqueFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (r : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin r)) = #(G.cliqueFinset r) := by
  simpa only [Fintype.card_fin] using copyCount_top_eq_card_cliqueFinset (W := Fin r) G

private lemma card_cliqueFinset_congr_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (r : ℕ) :
    #(G.cliqueFinset r) = #(H.cliqueFinset r) := by
  rw [← copyCount_top_fin_eq_card_cliqueFinset, ← copyCount_top_fin_eq_card_cliqueFinset,
    copyCount_iso_congr e .refl]

private lemma card_cliqueFinset_congr_dec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) (r : ℕ) :
    @Finset.card _ (@cliqueFinset _ G _ _ d₁ r) = @Finset.card _ (@cliqueFinset _ G _ _ d₂ r) := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂; rfl

private lemma card_cliqueFinset_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj]
    (h : G₁ = G₂) (r : ℕ) : #(G₁.cliqueFinset r) = #(G₂.cliqueFinset r) := by
  subst h; exact card_cliqueFinset_congr_dec G₁ d₁ d₂ r

/-- The number of `r`-cliques in the complete join `G.join H` splits as a convolution over
clique sizes in `G` and `H`. -/
theorem card_cliqueFinset_join {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (r : ℕ) :
    #((G.join H).cliqueFinset r) =
      ∑ j ∈ Finset.range (r + 1), #(G.cliqueFinset j) * #(H.cliqueFinset (r - j)) := by
  have hsigma :
      #((Finset.range (r + 1)).sigma fun j ↦ G.cliqueFinset j ×ˢ H.cliqueFinset (r - j)) =
        ∑ j ∈ Finset.range (r + 1), #(G.cliqueFinset j) * #(H.cliqueFinset (r - j)) := by
    rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun j _ ↦ Finset.card_product _ _
  rw [← hsigma]; symm
  let inlE : V ↪ V ⊕ W := ⟨Sum.inl, Sum.inl_injective⟩
  let inrE : W ↪ V ⊕ W := ⟨Sum.inr, Sum.inr_injective⟩
  let f : (Σ _ : ℕ, Finset V × Finset W) → Finset (V ⊕ W) :=
    fun p ↦ p.2.1.map inlE ∪ p.2.2.map inrE
  have hdisj (A : Finset V) (B : Finset W) : Disjoint (A.map inlE) (B.map inrE) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦ by
      rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  refine Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_
  · rintro ⟨j, A, B⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_cliqueFinset_iff] at hp
    rw [mem_cliqueFinset_iff, isNClique_iff, Finset.card_union_of_disjoint (hdisj A B),
      Finset.card_map, Finset.card_map, hp.2.1.card_eq, hp.2.2.card_eq]
    refine ⟨fun x hx y hy hxy ↦ ?_, by omega⟩
    simp only [f, Finset.coe_union, Set.mem_union, Finset.coe_map, Set.mem_image,
      Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact join_adj_inl.mpr (hp.2.1.isClique ha hb fun h ↦ hxy (by rw [h]))
    · exact join_adj_inl_inr a b
    · exact join_adj_inr_inl a b
    · exact join_adj_inr.mpr (hp.2.2.isClique ha hb fun h ↦ hxy (by rw [h]))
  · rintro ⟨j₁, A₁, B₁⟩ hp₁ ⟨j₂, A₂, B₂⟩ hp₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_cliqueFinset_iff]
      at hp₁ hp₂
    have hA : A₁ = A₂ := by ext v; simpa [f, inlE, inrE] using congrArg (Sum.inl v ∈ ·) hEq
    have hB : B₁ = B₂ := by ext w; simpa [f, inlE, inrE] using congrArg (Sum.inr w ∈ ·) hEq
    have hj : j₁ = j₂ := by rw [← hp₁.2.1.card_eq, ← hp₂.2.1.card_eq, hA]
    subst hj; subst hA; subst hB; rfl
  · intro s hs; rw [mem_cliqueFinset_iff] at hs
    let A : Finset V := s.preimage Sum.inl Sum.inl_injective.injOn
    let B : Finset W := s.preimage Sum.inr Sum.inr_injective.injOn
    have hsEq : f ⟨#A, A, B⟩ = s := by ext x; cases x <;> simp [f, A, B, inlE, inrE]
    have hcard : #A + #B = r := by
      have := congrArg Finset.card hsEq
      rwa [Finset.card_union_of_disjoint (hdisj A B), Finset.card_map, Finset.card_map,
        hs.card_eq] at this
    refine ⟨⟨#A, A, B⟩, ?_, hsEq⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_cliqueFinset_iff]
    exact ⟨by omega, ⟨fun a ha b hb hab ↦ join_adj_inl.mp
      (hs.isClique (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)
        (Sum.inl_injective.ne hab)), rfl⟩,
      ⟨fun a ha b hb hab ↦ join_adj_inr.mp
        (hs.isClique (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)
          (Sum.inr_injective.ne hab)), by omega⟩⟩

/-- For `1 ≤ r`, the `r`-cliques of `(⊥ : SimpleGraph V).join H` are the `r`-cliques of `H`
together with pairs `(v, K)` of `v : V` and an `(r - 1)`-clique `K` of `H`. -/
theorem card_cliqueFinset_bot_join {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ} (hr : 1 ≤ r) :
    #(((⊥ : SimpleGraph V).join H).cliqueFinset r) =
      #(H.cliqueFinset r) + Fintype.card V * #(H.cliqueFinset (r - 1)) := by
  rw [card_cliqueFinset_join]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : ∑ j ∈ Finset.range m, #((⊥ : SimpleGraph V).cliqueFinset (j + 2)) *
      #(H.cliqueFinset (m + 1 - (j + 2))) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [(cliqueFree_bot (α := V) (by omega : 2 ≤ j + 2)).cliqueFinset, Finset.card_empty, zero_mul]
  have h0 : #((⊥ : SimpleGraph V).cliqueFinset 0) = 1 := by
    rw [show (⊥ : SimpleGraph V).cliqueFinset 0 = {∅} by ext s; simp [mem_cliqueFinset_iff],
      Finset.card_singleton]
  have h1 : #((⊥ : SimpleGraph V).cliqueFinset 1) = Fintype.card V := by
    rw [show (⊥ : SimpleGraph V).cliqueFinset 1 =
      (Finset.univ : Finset V).map ⟨singleton, Finset.singleton_injective⟩ by
        ext s; simp [mem_cliqueFinset_iff, eq_comm], Finset.card_map, Finset.card_univ]
  rw [hzero, zero_add, h0, one_mul, h1]; simp [add_comm]

/-- The `r`-cliques of `(⊤ : SimpleGraph V).join H` are counted by Vandermonde convolution with
binomial coefficients `(Fintype.card V).choose j`. -/
theorem card_cliqueFinset_top_join {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (r : ℕ) :
    #(((⊤ : SimpleGraph V).join H).cliqueFinset r) =
      ∑ j ∈ Finset.range (r + 1), (Fintype.card V).choose j * #(H.cliqueFinset (r - j)) := by
  rw [card_cliqueFinset_join]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htop : (⊤ : SimpleGraph V).cliqueFinset j = Finset.univ.powersetCard j := by
    ext s; simp [mem_cliqueFinset_iff, isNClique_iff]
  rw [htop, Finset.card_powersetCard, Finset.card_univ]

/-- Exact formula for the number of `r`-cliques in `completeMultipartiteGraphFin p` as the
`r`-th elementary symmetric polynomial in the part sizes `p`. -/
theorem card_cliqueFinset_completeMultipartiteGraphFin {k : ℕ} (p : Fin k → ℕ) (r : ℕ) :
    #((completeMultipartiteGraphFin p).cliqueFinset r) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ S, p i := by
  let P := {S : Finset (Fin k) // S ∈ (Finset.univ : Finset (Fin k)).powersetCard r}
  have hsum :
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ S, p i =
        Fintype.card (Σ S : P, ∀ i : S.1, Fin (p i.1)) := by
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin k)).powersetCard r)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Fintype.card_pi, ← Finset.prod_coe_sort S.1]; simp
  rw [hsum]; symm
  let C := ((completeMultipartiteGraphFin p).cliqueFinset r : Set (Finset (Σ i, Fin (p i))))
  rw [← Fintype.card_coe]
  refine Fintype.card_of_bijective (β := C)
    (f := fun x : Σ S : P, ∀ i : S.1, Fin (p i.1) ↦
      ⟨x.1.1.attach.image fun i ↦ ⟨i.1, x.2 i⟩, by
        rw [Finset.mem_coe, mem_cliqueFinset_iff, isNClique_iff]
        have hinj : Function.Injective (fun i : x.1.1 ↦ (⟨i.1, x.2 i⟩ : Σ j, Fin (p j))) :=
          fun a b h ↦ Subtype.ext (congrArg Sigma.fst h)
        refine ⟨fun u hu v hv huv ↦ ?_, by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
            (Finset.mem_powersetCard.mp x.1.2).2]⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨b, _, rfl⟩
        exact completeMultipartiteGraphFin_adj.mpr fun hfst ↦ huv (by
          have hab : a = b := Subtype.ext hfst; subst hab; rfl)⟩)
    ⟨?_, ?_⟩
  · rintro ⟨⟨S₁, hS₁⟩, f₁⟩ ⟨⟨S₂, hS₂⟩, f₂⟩ hEq
    have hset : S₁.attach.image (fun i ↦ (⟨i.1, f₁ i⟩ : Σ j, Fin (p j))) =
        S₂.attach.image (fun i ↦ (⟨i.1, f₂ i⟩ : Σ j, Fin (p j))) := congrArg Subtype.val hEq
    have hS : S₁ = S₂ := by ext j; simpa using congrArg (fun K ↦ j ∈ K.image Sigma.fst) hset
    subst hS; congr 1; funext ⟨j, hj⟩
    have hmem : (⟨j, f₁ ⟨j, hj⟩⟩ : Σ i, Fin (p i)) ∈
        S₁.attach.image (fun i ↦ (⟨i.1, f₂ i⟩ : Σ i, Fin (p i))) :=
      hset ▸ Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨⟨j', hj'⟩, _, hjEq⟩
    have hjj' : j' = j := congrArg Sigma.fst hjEq; subst hjj'
    exact eq_of_heq (Sigma.mk.inj_iff.mp hjEq).2.symm
  · rintro ⟨K, hK⟩
    rw [Finset.mem_coe, mem_cliqueFinset_iff] at hK
    let S : Finset (Fin k) := K.image Sigma.fst
    have hinj : Set.InjOn Sigma.fst (K : Set (Σ i : Fin k, Fin (p i))) := fun x hx y hy hfst ↦ by
      by_contra hne; exact hK.isClique hx hy hne hfst
    have hS_mem : S ∈ (Finset.univ : Finset (Fin k)).powersetCard r :=
      Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_image_of_injOn hinj).trans hK.card_eq⟩
    have hex : ∀ i : S, ∃ j : Fin (p i.1), (⟨i.1, j⟩ : Σ l, Fin (p l)) ∈ K := fun ⟨i, hi⟩ ↦ by
      rcases Finset.mem_image.mp hi with ⟨⟨_, j⟩, hmem, rfl⟩; exact ⟨j, hmem⟩
    let f : ∀ i : S, Fin (p i.1) := fun i ↦ (hex i).choose
    refine ⟨⟨⟨S, hS_mem⟩, f⟩, Subtype.ext ?_⟩
    ext ⟨i, j⟩
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun ⟨i', hi', hEq⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · have hiEq : i' = i := congrArg Sigma.fst hEq; subst hiEq
      have hjEq : f ⟨i', hi'⟩ = j := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      exact hjEq ▸ (hex ⟨i', hi'⟩).choose_spec
    · have hiS : i ∈ S := Finset.mem_image.mpr ⟨⟨i, j⟩, hmem, rfl⟩
      exact ⟨i, hiS, hinj (hex ⟨i, hiS⟩).choose_spec hmem rfl⟩

end JoinCliques

/-! ### Turán Clique Numbers and Structural Join Isomorphism -/

section TuranCliqueNumbers

/-- The Turán clique number `turanCliqueNumber t k r`: the number of `r`-cliques in the `k`-partite
Turán graph `turanGraph t k` on `t` vertices. -/
def turanCliqueNumber (t k r : ℕ) : ℕ := #((turanGraph t k).cliqueFinset r)

/-- Unfolding lemma for `SimpleGraph.turanCliqueNumber`. -/
theorem turanCliqueNumber_def (t k r : ℕ) :
    turanCliqueNumber t k r = #((turanGraph t k).cliqueFinset r) := by rfl

/-- Every Turán graph has exactly one `0`-clique (the empty vertex set). -/
@[simp, grind =]
theorem turanCliqueNumber_zero (t k : ℕ) : turanCliqueNumber t k 0 = 1 := by
  have h : (turanGraph t k).cliqueFinset 0 = {∅} := by ext s; simp [mem_cliqueFinset_iff]
  rw [turanCliqueNumber_def, h, Finset.card_singleton]

/-- Every vertex is a `1`-clique, so `turanCliqueNumber t k 1 = t`. -/
@[simp, grind =]
theorem turanCliqueNumber_one (t k : ℕ) : turanCliqueNumber t k 1 = t := by
  have h : (turanGraph t k).cliqueFinset 1 =
      (Finset.univ : Finset (Fin t)).map ⟨singleton, Finset.singleton_injective⟩ := by
    ext s; simp [mem_cliqueFinset_iff, eq_comm]
  rw [turanCliqueNumber_def, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For `k = 0`, `turanGraph t 0 = ⊤`, so `turanCliqueNumber t 0 r = t.choose r`. -/
@[simp, grind =]
theorem turanCliqueNumber_zero_parts (t r : ℕ) : turanCliqueNumber t 0 r = t.choose r := by
  have h : (turanGraph t 0).cliqueFinset r = Finset.univ.powersetCard r := by
    ext s; simp [mem_cliqueFinset_iff, isNClique_iff]
  rw [turanCliqueNumber_def, h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `k = 1`, `turanGraph t 1 = ⊥`, so `turanCliqueNumber t 1 r` vanishes for `2 ≤ r`. -/
@[simp, grind =]
theorem turanCliqueNumber_one_parts (t r : ℕ) :
    turanCliqueNumber t 1 r = if r = 0 then 1 else if r = 1 then t else 0 := by
  rcases r with _ | _ | r
  · simp
  · simp
  · rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega),
      turanCliqueNumber_def]
    have h : (turanGraph t 1).cliqueFinset (r + 2) = ∅ :=
      cliqueFinset_eq_empty_iff.mpr fun s hs ↦
        cliqueFree_bot (by omega : 2 ≤ r + 2) s (by simpa only [turanGraph_one] using hs)
    rw [h, Finset.card_empty]

/-- When `1 ≤ k` and `k < r`, `turanGraph t k` is `(k + 1)`-cliquefree, hence `turanCliqueNumber`
vanishes. -/
theorem turanCliqueNumber_eq_zero_of_lt {t k r : ℕ} (hk : 1 ≤ k) (hkr : k < r) :
    turanCliqueNumber t k r = 0 := by
  rw [turanCliqueNumber_def,
    ((turanGraph_cliqueFree (n := t) hk).mono (by omega : k + 1 ≤ r)).cliqueFinset,
    Finset.card_empty]

/-- When `t < r`, no graph on `t` vertices contains an `r`-clique, so
`turanCliqueNumber t k r = 0`. -/
theorem turanCliqueNumber_eq_zero_of_card_lt (t k r : ℕ) (htr : t < r) :
    turanCliqueNumber t k r = 0 := by
  rw [turanCliqueNumber_def,
    (cliqueFree_of_card_lt (α := Fin t) (by simpa using htr)).cliqueFinset, Finset.card_empty]

/-- When `t ≤ k`, `turanGraph t k = ⊤`, so `turanCliqueNumber t k r = t.choose r`. -/
theorem turanCliqueNumber_eq_choose_of_le {t k r : ℕ} (htk : t ≤ k) :
    turanCliqueNumber t k r = t.choose r := by
  have h : (turanGraph t k).cliqueFinset r = Finset.univ.powersetCard r := by
    ext s; simp [mem_cliqueFinset_iff, turanGraph_eq_top.mpr (.inr htk), isNClique_iff]
  rw [turanCliqueNumber_def, h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma exists_turan_clique_of_le {t k r : ℕ} (hrt : r ≤ t) (hrk : r ≤ k) :
    0 < turanCliqueNumber t k r := by
  rw [turanCliqueNumber_def, Finset.card_pos]
  let s : Finset (Fin t) := (Finset.range r).attach.image fun i ↦ ⟨i.1,
    (Finset.mem_range.mp i.2).trans_le hrt⟩
  refine ⟨s, mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦ ?_, ?_⟩⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨j, _, rfl⟩
    have hij : i.1 ≠ j.1 := fun h ↦ hab (Fin.ext h)
    rw [turanGraph_adj, Nat.mod_eq_of_lt ((Finset.mem_range.mp i.2).trans_le hrk),
      Nat.mod_eq_of_lt ((Finset.mem_range.mp j.2).trans_le hrk)]
    exact hij
  · have hinj : Function.Injective (fun i : Finset.range r ↦
        (⟨i.1, (Finset.mem_range.mp i.2).trans_le hrt⟩ : Fin t)) :=
      fun a b h ↦ Subtype.ext (Fin.mk.inj h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range]

/-- For `1 ≤ k`, `turanCliqueNumber t k r` is positive iff `r = 0` or `r ≤ min t k`. -/
theorem turanCliqueNumber_pos_iff {t k r : ℕ} (hk : 1 ≤ k) :
    0 < turanCliqueNumber t k r ↔ r = 0 ∨ (r ≤ t ∧ r ≤ k) := by
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · by_cases hr0 : r = 0
    · exact Or.inl hr0
    · refine Or.inr ⟨?_, ?_⟩ <;> by_contra! hlt
      · rw [turanCliqueNumber_eq_zero_of_card_lt t k r hlt] at hpos; exact lt_irrefl 0 hpos
      · rw [turanCliqueNumber_eq_zero_of_lt hk hlt] at hpos; exact lt_irrefl 0 hpos
  · rintro (rfl | ⟨hrt, hrk⟩)
    · simp
    · exact exists_turan_clique_of_le hrt hrk

/-- Unrestricted positivity characterization of `turanCliqueNumber t k r` including `k = 0`. -/
theorem turanCliqueNumber_pos_iff_eq_zero_or (t k r : ℕ) :
    0 < turanCliqueNumber t k r ↔ r = 0 ∨ (r ≤ t ∧ (k = 0 ∨ r ≤ k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [turanCliqueNumber_zero_parts]
    refine ⟨fun h ↦ ?_, fun h ↦ Nat.choose_pos (by omega)⟩
    by_contra! hne; exact absurd (Nat.choose_eq_zero_of_lt (by omega : t < r)) h.ne'
  · rw [turanCliqueNumber_pos_iff hk]; simp [hk.ne']

private lemma sub_div_eq_mul_pred_add_mod {t k : ℕ} (hk : 1 ≤ k) :
    t - t / k = (t / k) * (k - 1) + t % k := by
  rcases k with _ | m
  · omega
  · have ht : t = (t / (m + 1)) * (m + 1) + t % (m + 1) := by linarith [Nat.div_add_mod t (m + 1)]
    rw [Nat.mul_succ] at ht; simp only [add_tsub_cancel_right]; omega

private lemma turan_join_inl_lt {v t k : ℕ} (hvt : v < t) (hmod : v % k = t % k) :
    v / k < t / k := by
  have hv : v = (v / k) * k + v % k := by linarith [Nat.div_add_mod v k]
  have ht : t = (t / k) * k + t % k := by linarith [Nat.div_add_mod t k]
  nlinarith

private lemma turan_join_inr_lt {v t k : ℕ} (hk : 1 ≤ k) (hvt : v < t) (hne : v % k ≠ t % k) :
    (v / k) * (k - 1) + (if v % k < t % k then v % k else v % k - 1) < t - t / k := by
  have hv_decomp : v = (v / k) * k + v % k := by linarith [Nat.div_add_mod v k]
  have ht_decomp : t = (t / k) * k + t % k := by linarith [Nat.div_add_mod t k]
  have hv_mod : v % k < k := Nat.mod_lt v hk
  have ht_mod : t % k < k := Nat.mod_lt t hk
  have hrem_lt : (if v % k < t % k then v % k else v % k - 1) < k - 1 := by split_ifs <;> omega
  rw [sub_div_eq_mul_pred_add_mod hk]
  rcases eq_or_lt_of_le (Nat.div_le_div_right hvt.le) with hdiv | hdiv
  · rw [hdiv] at hv_decomp; have hlt : v % k < t % k := by omega
    rw [ite_eq_left hlt, hdiv]; omega
  · have hmul : (v / k + 1) * (k - 1) ≤ (t / k) * (k - 1) := Nat.mul_le_mul_right _ hdiv
    rw [Nat.add_mul, one_mul] at hmul; omega

private lemma turan_join_inv_inl_lt {i t k : ℕ} (hk : 1 ≤ k) (hi : i < t / k) :
    i * k + t % k < t := by
  have ht : t = (t / k) * k + t % k := by linarith [Nat.div_add_mod t k]
  have hmul : (i + 1) * k ≤ (t / k) * k := Nat.mul_le_mul_right k hi
  have hmod : t % k < k := Nat.mod_lt t hk
  nlinarith

private lemma turan_join_inv_inr_lt {j t k : ℕ} (hk : 1 ≤ k) (hj : j < t - t / k) :
    (j / (k - 1)) * k +
      (if j % (k - 1) < t % k then j % (k - 1) else j % (k - 1) + 1) < t := by
  have hk2 : 2 ≤ k := by
    by_contra! hk1; have hk_eq : k = 1 := by omega
    rw [hk_eq, Nat.div_one, Nat.sub_self] at hj; omega
  have hk1_pos : 0 < k - 1 := by omega
  have ht : t = (t / k) * k + t % k := by linarith [Nat.div_add_mod t k]
  rw [sub_div_eq_mul_pred_add_mod hk] at hj
  have hj_decomp : j = (j / (k - 1)) * (k - 1) + j % (k - 1) := by
    linarith [Nat.div_add_mod j (k - 1)]
  have hrem_lt : j % (k - 1) < k - 1 := Nat.mod_lt j hk1_pos
  have ht_mod : t % k < k := Nat.mod_lt t hk
  have hq_lt : j / (k - 1) < t / k + 1 := by
    have hmul : (j / (k - 1)) * (k - 1) < (t / k + 1) * (k - 1) := by
      rw [Nat.add_mul, one_mul]; omega
    exact (Nat.mul_lt_mul_right hk1_pos).mp hmul
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq_lt) with hq | hq
  · have hmul : (j / (k - 1) + 1) * k ≤ (t / k) * k := Nat.mul_le_mul_right k hq
    rw [Nat.add_mul, one_mul] at hmul
    have hrem : (if j % (k - 1) < t % k then j % (k - 1) else j % (k - 1) + 1) < k := by
      split_ifs <;> omega
    omega
  · rw [hq] at hj_decomp; have hlt : j % (k - 1) < t % k := by omega
    rw [hq, ite_eq_left hlt]; nlinarith

/-- Structural join decomposition of `turanGraph t k` (`1 ≤ k`): the residue class `v % k = t % k`
forms an independent set of size `t / k` joined completely to `turanGraph (t - t / k) (k - 1)`. -/
def turanGraphIsoJoin (t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    turanGraph t k ≃g
      (⊥ : SimpleGraph (Fin (t / k))).join (turanGraph (t - t / k) (k - 1)) where
  toFun v :=
    if h : v.1 % k = t % k then .inl ⟨v.1 / k, turan_join_inl_lt v.2 h⟩
    else .inr ⟨(v.1 / k) * (k - 1) + (if v.1 % k < t % k then v.1 % k else v.1 % k - 1),
      turan_join_inr_lt hk v.2 h⟩
  invFun
    | .inl i => ⟨i.1 * k + t % k, turan_join_inv_inl_lt hk i.2⟩
    | .inr j => ⟨(j.1 / (k - 1)) * k +
        (if j.1 % (k - 1) < t % k then j.1 % (k - 1) else j.1 % (k - 1) + 1),
        turan_join_inv_inr_lt hk j.2⟩
  left_inv v := by
    by_cases h : v.1 % k = t % k
    · simp only [dite_eq_left h]; ext; dsimp only; rw [← h]; linarith [Nat.div_add_mod v.1 k]
    · simp only [dite_eq_right h]
      have hv_lt := Nat.mod_lt v.1 hk
      have ht_lt := Nat.mod_lt t hk
      have hk2 : 2 ≤ k := by omega
      have hk1_pos : 0 < k - 1 := by omega
      have hrem_lt : (if v.1 % k < t % k then v.1 % k else v.1 % k - 1) < k - 1 := by
        split_ifs <;> omega
      have hdiv : ((v.1 / k) * (k - 1) +
          (if v.1 % k < t % k then v.1 % k else v.1 % k - 1)) / (k - 1) = v.1 / k := by
        rw [add_comm, Nat.add_mul_div_right _ _ hk1_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
      have hmod : ((v.1 / k) * (k - 1) +
          (if v.1 % k < t % k then v.1 % k else v.1 % k - 1)) % (k - 1) =
          if v.1 % k < t % k then v.1 % k else v.1 % k - 1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      ext; dsimp only; rw [hdiv, hmod]
      have hv_decomp : v.1 = (v.1 / k) * k + v.1 % k := by linarith [Nat.div_add_mod v.1 k]
      split_ifs <;> omega
  right_inv
    | .inl i => by
      have hmod : (i.1 * k + t % k) % k = t % k := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
      have hdiv : (i.1 * k + t % k) / k = i.1 := by
        rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (Nat.mod_lt t hk), zero_add]
      simp only [dite_eq_left hmod, Sum.inl.injEq]; ext; exact hdiv
    | .inr j => by
      have hk2 : 2 ≤ k := by
        by_contra! hk1; have hk_eq : k = 1 := by omega
        let jv : ℕ := j.1; have hj' : jv < t - t / k := j.2
        rw [hk_eq, Nat.div_one, Nat.sub_self] at hj'; omega
      have hk1_pos : 0 < k - 1 := by omega
      let q := j.1 / (k - 1); let r' := j.1 % (k - 1)
      let r := if r' < t % k then r' else r' + 1
      have hr'_lt : r' < k - 1 := Nat.mod_lt j.1 hk1_pos
      have hr_lt : r < k := by dsimp [r]; split_ifs <;> omega
      have hr_ne : r ≠ t % k := by dsimp [r]; split_ifs <;> omega
      have hmod : (q * k + r) % k = r := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      have hdiv : (q * k + r) / k = q := by
        rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr_lt, zero_add]
      have hmod_ne : (q * k + r) % k ≠ t % k := by rw [hmod]; exact hr_ne
      have hr_back : (if r < t % k then r else r - 1) = r' := by dsimp [r]; split_ifs <;> omega
      change (if h : (q * k + r) % k = t % k then _ else _) = Sum.inr j
      rw [dite_eq_right hmod_ne]; congr 1; ext
      change ((q * k + r) / k) * (k - 1) +
        (if (q * k + r) % k < t % k then (q * k + r) % k else (q * k + r) % k - 1) = j.1
      rw [hdiv, hmod, hr_back]; dsimp only [q, r']; rw [mul_comm]; exact Nat.div_add_mod j.1 (k - 1)
  map_rel_iff' {u v} := by
    by_cases hu : u.1 % k = t % k <;> by_cases hv : v.1 % k = t % k
    · simp [hu, hv, turanGraph_adj]
    · simp [hu, hv, turanGraph_adj, Ne.symm]
    · simp [hu, hv, turanGraph_adj]
    · simp only [Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, join_adj_inr, turanGraph_adj]
      have ht_lt := Nat.mod_lt t hk
      have hru : (if u.1 % k < t % k then u.1 % k else u.1 % k - 1) < k - 1 := by
        have := Nat.mod_lt u.1 hk; split_ifs <;> omega
      have hrv : (if v.1 % k < t % k then v.1 % k else v.1 % k - 1) < k - 1 := by
        have := Nat.mod_lt v.1 hk; split_ifs <;> omega
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hru, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hrv]
      refine not_iff_not.mpr ⟨fun h ↦ by split_ifs at h <;> omega, fun h ↦ by rw [h]⟩

/-- Evaluation of `SimpleGraph.turanGraphIsoJoin` when `v % k = t % k`. -/
@[simp, grind =]
theorem turanGraphIsoJoin_apply_eq {t k : ℕ} (hk : 1 ≤ k) {v : Fin t} (hv : v.1 % k = t % k) :
    (turanGraphIsoJoin t hk v).isLeft = true := by
  change (if h : v.1 % k = t % k then Sum.inl _ else Sum.inr _).isLeft = true; simp [hv]

/-- Evaluation of `SimpleGraph.turanGraphIsoJoin` when `v % k ≠ t % k`. -/
@[simp, grind =]
theorem turanGraphIsoJoin_apply_ne {t k : ℕ} (hk : 1 ≤ k) {v : Fin t} (hv : v.1 % k ≠ t % k) :
    (turanGraphIsoJoin t hk v).isRight = true := by
  change (if h : v.1 % k = t % k then Sum.inl _ else Sum.inr _).isRight = true; simp [hv]

/-- Turán clique number recursion splitting off the part of size `t / k`. -/
theorem turanCliqueNumber_eq_add_mul (t : ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    turanCliqueNumber t k r = turanCliqueNumber (t - t / k) (k - 1) r +
      (t / k) * turanCliqueNumber (t - t / k) (k - 1) (r - 1) := by
  rw [turanCliqueNumber_def, card_cliqueFinset_congr_iso (turanGraphIsoJoin t hk) r,
    card_cliqueFinset_bot_join _ hr, Fintype.card_fin]; rfl

/-- Vertex-addition recurrence for `turanCliqueNumber`. -/
theorem turanCliqueNumber_succ (t : ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    turanCliqueNumber (t + 1) k r =
      turanCliqueNumber t k r + turanCliqueNumber (t - t / k) (k - 1) (r - 1) := by
  let last : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  have hpart : #((turanGraph (t + 1) k).cliqueFinset r) =
      #(((turanGraph (t + 1) k).cliqueFinset r).filter (last ∉ ·)) +
        #(((turanGraph (t + 1) k).cliqueFinset r).filter (last ∈ ·)) :=
    (Finset.card_filter_add_card_filter_not (last ∈ ·)).symm.trans (add_comm _ _)
  have hnot :
      #(((turanGraph (t + 1) k).cliqueFinset r).filter (last ∉ ·)) = turanCliqueNumber t k r := by
    rw [turanCliqueNumber_def]; symm
    let emb : Fin t ↪ Fin (t + 1) := Fin.castSuccEmb
    refine Finset.card_bij (fun s _ ↦ s.map emb) ?_ (fun _ _ _ _ h ↦ Finset.map_injective emb h) ?_
    · intro s hs; rw [mem_cliqueFinset_iff] at hs
      refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦ ?_, by
        rw [Finset.card_map, hs.card_eq]⟩, fun hmem ↦ by
        rcases Finset.mem_map.mp hmem with ⟨a, _, haEq⟩
        have := congrArg Fin.val haEq; dsimp [emb, last] at this; omega⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
      exact hs.isClique ha' hb' (fun h ↦ hab (by rw [h]))
    · intro s hs; rw [Finset.mem_filter, mem_cliqueFinset_iff] at hs
      let s' : Finset (Fin t) := s.preimage emb emb.injective.injOn
      have hmap : s'.map emb = s := by
        ext ⟨i, hi⟩; simp only [s', Finset.mem_map, Finset.mem_preimage]
        refine ⟨fun ⟨⟨j, _⟩, hj, hEq⟩ ↦ ?_, fun himem ↦ ?_⟩
        · obtain rfl : j = i := congrArg Fin.val hEq; exact hj
        · have hi_lt : i < t := by
            by_contra! hge
            exact hs.2 ((Fin.ext (by dsimp [last]; omega) : (⟨i, hi⟩ : Fin (t + 1)) = last) ▸ himem)
          exact ⟨⟨i, hi_lt⟩, himem, rfl⟩
      refine ⟨s', mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦ ?_, ?_⟩, hmap⟩
      · simp only [s', Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at ha hb
        exact hs.1.isClique ha hb (emb.injective.ne hab)
      · rw [← Finset.card_map emb, hmap, hs.1.card_eq]
  have hmem : #(((turanGraph (t + 1) k).cliqueFinset r).filter (last ∈ ·)) =
      turanCliqueNumber (t - t / k) (k - 1) (r - 1) := by
    change (turanGraph (t + 1) k).vertexCliqueCount r last = _
    rw [vertexCliqueCount_eq_card_cliqueFinset_induce _ hr last, turanCliqueNumber_def]
    have hv_lt (v : Fin (t + 1)) (hv : v ∈ (turanGraph (t + 1) k).neighborSet last) : v.1 < t := by
      have hne : last.1 % k ≠ v.1 % k := hv
      by_contra! hge; exact hne (by rw [(by omega : v.1 = t)])
    let e : turanGraph (t - t / k) (k - 1) ≃g
        (turanGraph (t + 1) k).induce ((turanGraph (t + 1) k).neighborSet last) :=
      { toFun := fun j ↦
          let v : Fin t := (turanGraphIsoJoin t hk).symm (.inr j)
          ⟨v.castSucc, fun hEq ↦ by
            have hv_eq : v.1 % k = t % k := hEq.symm
            have hleft := turanGraphIsoJoin_apply_eq hk hv_eq
            rw [(turanGraphIsoJoin t hk).apply_symm_apply (.inr j)] at hleft; cases hleft⟩
        invFun := fun ⟨v, hv⟩ ↦
          match h : turanGraphIsoJoin t hk ⟨v.1, hv_lt v hv⟩ with
          | .inl _ => False.elim (by
              let v' : Fin t := ⟨v.1, hv_lt v hv⟩
              have hne : v'.1 % k ≠ t % k := fun heq ↦ (hv : last.1 % k ≠ v.1 % k) heq.symm
              have := turanGraphIsoJoin_apply_ne hk hne; simp [v', h] at this)
          | .inr j => j
        left_inv := fun j ↦ by
          dsimp only; set v : Fin t := (turanGraphIsoJoin t hk).symm (.inr j)
          split
          · next a hm =>
            have hveq : (⟨v.castSucc.1, _⟩ : Fin t) = v := Fin.ext rfl
            rw [hveq, (turanGraphIsoJoin t hk).apply_symm_apply] at hm; cases hm
          · next j' hm =>
            have hveq : (⟨v.castSucc.1, _⟩ : Fin t) = v := Fin.ext rfl
            rw [hveq, (turanGraphIsoJoin t hk).apply_symm_apply] at hm
            exact (Sum.inr.inj hm).symm
        right_inv := fun ⟨v, hv⟩ ↦ by
          ext; dsimp only
          let v' : Fin t := ⟨v.1, hv_lt v hv⟩
          have hne : v'.1 % k ≠ t % k := fun heq ↦ (hv : last.1 % k ≠ v.1 % k) heq.symm
          have hright := turanGraphIsoJoin_apply_ne hk hne
          split
          · next a hm => simp [v', hm] at hright
          · next j hm =>
            have hinj := congrArg (turanGraphIsoJoin t hk).symm hm
            rw [(turanGraphIsoJoin t hk).symm_apply_apply] at hinj
            change ((turanGraphIsoJoin t hk).symm (Sum.inr j)).1 = v.1
            exact congrArg Fin.val hinj.symm
        map_rel_iff' := fun {a b} ↦ by
          have hadj :=
            (turanGraphIsoJoin t hk).symm.map_rel_iff (a := Sum.inr a) (b := Sum.inr b)
          simpa [turanGraph_adj] using hadj }
    exact (card_cliqueFinset_congr_iso e (r - 1)).symm
  rw [turanCliqueNumber_def, hpart, hnot, hmem]

/-- `turanCliqueNumber t k r` is monotone in the number of vertices `t`. -/
@[gcongr, mono]
theorem turanCliqueNumber_mono_left {t₁ t₂ k r : ℕ} (ht : t₁ ≤ t₂) :
    turanCliqueNumber t₁ k r ≤ turanCliqueNumber t₂ k r := by
  rw [turanCliqueNumber_def, turanCliqueNumber_def]
  let emb : Fin t₁ ↪ Fin t₂ := Fin.castLEEmb ht
  refine Finset.card_le_card_of_injOn (fun s ↦ s.map emb) ?_ fun _ _ _ _ h ↦
    Finset.map_injective emb h
  intro s hs; rw [Finset.mem_coe, mem_cliqueFinset_iff] at hs ⊢
  refine ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_map, hs.card_eq]⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
  exact hs.isClique ha' hb' (fun h ↦ hab (by rw [h]))

/-- For `1 ≤ r ≤ k`, `turanCliqueNumber t k r` is strictly monotone in `t ≥ r - 1`. -/
theorem turanCliqueNumber_strictMonoOn_left {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    StrictMonoOn (fun t ↦ turanCliqueNumber t k r) (Set.Ici (r - 1)) := by
  intro t₁ ht₁ t₂ _ hlt
  have hstep : ∀ t, r - 1 ≤ t → turanCliqueNumber t k r < turanCliqueNumber (t + 1) k r := by
    intro t ht; rw [turanCliqueNumber_succ t (by omega : 1 ≤ k) hr]
    suffices hpos : 0 < turanCliqueNumber (t - t / k) (k - 1) (r - 1) by omega
    rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ r) with rfl | hr2
    · simp
    · rw [turanCliqueNumber_pos_iff (by omega : 1 ≤ k - 1)]; right; refine ⟨?_, by omega⟩
      by_cases htk : t < k
      · rw [Nat.div_eq_of_lt htk, Nat.sub_zero]; exact ht
      · have hpos_div : 1 ≤ t / k := Nat.div_pos (Nat.le_of_not_lt htk) (by omega)
        rw [sub_div_eq_mul_pred_add_mod (by omega : 1 ≤ k)]
        have hmul : k - 1 ≤ (t / k) * (k - 1) := by
          simpa only [one_mul] using Nat.mul_le_mul_right (k - 1) hpos_div
        omega
  exact lt_of_lt_of_le (hstep t₁ ht₁) (turanCliqueNumber_mono_left hlt)

/-- Floor-averaging Maclaurin lower bound:
`k.choose r * (t / k) ^ r ≤ turanCliqueNumber t k r`. -/
theorem choose_mul_natDiv_pow_le_turanCliqueNumber (t k r : ℕ) :
    k.choose r * (t / k) ^ r ≤ turanCliqueNumber t k r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · simp [Nat.choose_eq_zero_of_lt hr]
  · refine le_trans ?_ (turanCliqueNumber_mono_left (Nat.mul_div_le t k))
    have hiso : turanGraph (k * (t / k)) k ≃g
        completeMultipartiteGraphFin (fun _ : Fin k ↦ t / k) :=
      completeEquipartiteGraph.turanGraph.symm.trans
        completeEquipartiteGraph.completeMultipartiteGraph
    rw [turanCliqueNumber_def, card_cliqueFinset_congr_iso hiso r,
      card_cliqueFinset_completeMultipartiteGraphFin]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
        (∏ _ ∈ S, (t / k)) = (t / k) ^ r := fun S hS ↦ by
      rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma sigma_fin_ext {I : Type*} {f : I → ℕ} {x y : Σ i : I, Fin (f i)}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨i, a, ha⟩; rcases y with ⟨j, b, hb⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

private noncomputable def turanGraphIsoCompleteMultipartite (t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    turanGraph t k ≃g
      completeMultipartiteGraphFin (fun i : Fin k ↦ t / k + if i.1 < t % k then 1 else 0) where
  toFun v := ⟨⟨v.1 % k, Nat.mod_lt v.1 hk⟩, ⟨v.1 / k, by
    have ht : t = (t / k) * k + t % k := by linarith [Nat.div_add_mod t k]
    have hv : v.1 = (v.1 / k) * k + v.1 % k := by linarith [Nat.div_add_mod v.1 k]
    dsimp only; split_ifs with h
    · have := Nat.div_le_div_right v.2.le (c := k); omega
    · by_contra! hge
      have hmul : (t / k) * k ≤ (v.1 / k) * k := Nat.mul_le_mul_right k hge; omega⟩⟩
  invFun x := ⟨x.2.1 * k + x.1.1, by
    have ht : t = (t / k) * k + t % k := by linarith [Nat.div_add_mod t k]
    have hx := x.2.2; split_ifs at hx with h
    · have : x.2.1 ≤ t / k := by omega
      nlinarith
    · have hmul : (x.2.1 + 1) * k ≤ (t / k) * k := Nat.mul_le_mul_right k hx
      rw [Nat.add_mul, one_mul] at hmul; have := x.1.2; omega⟩
  left_inv v := by ext; dsimp only; linarith [Nat.div_add_mod v.1 k]
  right_inv x := sigma_fin_ext
    (Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.1.2]))
    (by dsimp only; rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt x.1.2, zero_add])
  map_rel_iff' {u v} := by
    simp only [completeMultipartiteGraphFin_adj, turanGraph_adj, ne_eq, Fin.ext_iff]; rfl

private lemma sum_update_two {M : Type*} [AddCommMonoid M] {k : ℕ} (f : Fin k → M)
    {a b : Fin k} (hab : a ≠ b) (u v : M) :
    ∑ i, Function.update (Function.update f a u) b v i + (f a + f b) = ∑ i, f i + (u + v) := by
  let f' := Function.update (Function.update f a u) b v
  have ha : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
  rw [← Finset.sum_erase_add _ f' (Finset.mem_univ b),
    ← Finset.sum_erase_add _ f (Finset.mem_univ b),
    ← Finset.sum_erase_add _ f' ha, ← Finset.sum_erase_add _ f ha]
  have hr : ∑ i ∈ (Finset.univ.erase b).erase a, f' i =
      ∑ i ∈ (Finset.univ.erase b).erase a, f i := Finset.sum_congr rfl fun i hi ↦ by
    simp [f', Finset.ne_of_mem_erase hi, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)]
  simp only [f', Function.update_self, Function.update_of_ne hab] at hr ⊢
  rw [hr]; ac_rfl

private def elemSym {R : Type*} [CommSemiring R] {k : ℕ} (x : Fin k → R) (r : ℕ) : R :=
  ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, ∏ i ∈ S, x i

private lemma elemSym_update_sub_eq {R : Type*} [CommRing R] {k r : ℕ} (x : Fin k → R)
    {a b : Fin k} (hab : a ≠ b) {u v : R} (hsum : u + v = x a + x b) :
    elemSym (Function.update (Function.update x a u) b v) r - elemSym x r =
      if 2 ≤ r then (u * v - x a * x b) *
        ∑ T ∈ ((Finset.univ.erase a).erase b).powersetCard (r - 2), ∏ i ∈ T, x i else 0 := by
  let x' := Function.update (Function.update x a u) b v
  have hx'a : x' a = u := by simp [x', hab]
  have hx'b : x' b = v := by simp [x']
  have hx'o : ∀ i, i ≠ a → i ≠ b → x' i = x i := fun i hia hib ↦ by simp [x', hia, hib]
  let P := (Finset.univ : Finset (Fin k)).powersetCard r
  let P1 := P.filter fun S ↦ a ∉ S ∧ b ∉ S
  let P2 := P.filter fun S ↦ a ∈ S ∧ b ∉ S
  let P3 := P.filter fun S ↦ a ∉ S ∧ b ∈ S
  let P4 := P.filter fun S ↦ a ∈ S ∧ b ∈ S
  have hsplit (f : Fin k → R) : elemSym f r = (∑ S ∈ P1, ∏ i ∈ S, f i) +
      (∑ S ∈ P2, ∏ i ∈ S, f i) + (∑ S ∈ P3, ∏ i ∈ S, f i) + (∑ S ∈ P4, ∏ i ∈ S, f i) := by
    have h12 : P = P1 ∪ P2 ∪ P3 ∪ P4 := by
      ext S; simp only [P1, P2, P3, P4, Finset.mem_union, Finset.mem_filter]; tauto
    have d12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun S h1 h2 ↦
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have d123 : Disjoint (P1 ∪ P2) P3 := Finset.disjoint_left.mpr fun S h1 h3 ↦ by
      rcases Finset.mem_union.mp h1 with h | h <;>
        exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp h3).2.2
    have d1234 : Disjoint ((P1 ∪ P2) ∪ P3) P4 := Finset.disjoint_left.mpr fun S h1 h4 ↦ by
      rcases Finset.mem_union.mp h1 with h12' | h3
      · rcases Finset.mem_union.mp h12' with h1' | h2'
        · exact (Finset.mem_filter.mp h1').2.1 (Finset.mem_filter.mp h4).2.1
        · exact (Finset.mem_filter.mp h2').2.2 (Finset.mem_filter.mp h4).2.2
      · exact (Finset.mem_filter.mp h3).2.1 (Finset.mem_filter.mp h4).2.1
    change ∑ S ∈ P, ∏ i ∈ S, f i = _
    rw [h12, Finset.sum_union d1234, Finset.sum_union d123, Finset.sum_union d12]
  have hP1 : ∑ S ∈ P1, ∏ i ∈ S, x' i = ∑ S ∈ P1, ∏ i ∈ S, x i :=
    Finset.sum_congr rfl fun S hS ↦ Finset.prod_congr rfl fun i hi ↦
      hx'o i (fun h ↦ (Finset.mem_filter.mp hS).2.1 (h ▸ hi))
        (fun h ↦ (Finset.mem_filter.mp hS).2.2 (h ▸ hi))
  have hP23_bij (f : Fin k → R) :
      ∑ S ∈ P3, ∏ i ∈ S, f i = ∑ S ∈ P2, ∏ i ∈ insert b (S.erase a), f i := by
    symm; refine Finset.sum_bij (fun S _ ↦ insert b (S.erase a)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSP, haS, hbS⟩
      rw [Finset.mem_powersetCard] at hSP
      have hpos : 1 ≤ #S := Finset.card_pos.mpr ⟨a, haS⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (fun h ↦ hbS (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem haS]; omega⟩, by simp [hab], Finset.mem_insert_self _ _⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ := (Finset.mem_filter.mp hS₁).2.1; have hb₁ := (Finset.mem_filter.mp hS₁).2.2
      have ha₂ := (Finset.mem_filter.mp hS₂).2.1; have hb₂ := (Finset.mem_filter.mp hS₂).2.2
      have := congrArg (fun S ↦ insert a (S.erase b)) hEq
      rwa [Finset.erase_insert (fun h ↦ hb₁ (Finset.mem_of_mem_erase h)), Finset.insert_erase ha₁,
        Finset.erase_insert (fun h ↦ hb₂ (Finset.mem_of_mem_erase h)),
        Finset.insert_erase ha₂] at this
    · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSP, haS, hbS⟩
      rw [Finset.mem_powersetCard] at hSP
      have hpos : 1 ≤ #S := Finset.card_pos.mpr ⟨b, hbS⟩
      refine ⟨insert a (S.erase b), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem (fun h ↦ haS
          (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hbS]; omega⟩,
        Finset.mem_insert_self _ _, by simp [hab.symm]⟩,
        by rw [Finset.erase_insert (fun h ↦ haS (Finset.mem_of_mem_erase h)),
          Finset.insert_erase hbS]⟩
  have hP23 : (∑ S ∈ P2, ∏ i ∈ S, x' i) + (∑ S ∈ P3, ∏ i ∈ S, x' i) =
      (∑ S ∈ P2, ∏ i ∈ S, x i) + (∑ S ∈ P3, ∏ i ∈ S, x i) := by
    rw [hP23_bij x', hP23_bij x, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have haS := (Finset.mem_filter.mp hS).2.1; have hbS := (Finset.mem_filter.mp hS).2.2
    have hb_not : b ∉ S.erase a := fun h ↦ hbS (Finset.mem_of_mem_erase h)
    have hprod : ∏ i ∈ S.erase a, x' i = ∏ i ∈ S.erase a, x i :=
      Finset.prod_congr rfl fun i hi ↦ hx'o i (Finset.ne_of_mem_erase hi) (fun h ↦ hb_not (h ▸ hi))
    rw [← Finset.mul_prod_erase S x' haS, Finset.prod_insert hb_not,
      ← Finset.mul_prod_erase S x haS, Finset.prod_insert hb_not, hprod, hx'a, hx'b,
      ← add_mul, ← add_mul, hsum]
  have hP4_diff : ∑ S ∈ P4, ∏ i ∈ S, x' i - ∑ S ∈ P4, ∏ i ∈ S, x i =
      if 2 ≤ r then (u * v - x a * x b) *
        ∑ T ∈ ((Finset.univ.erase a).erase b).powersetCard (r - 2), ∏ i ∈ T, x i else 0 := by
    by_cases hr2 : 2 ≤ r
    · simp only [hr2, ↓reduceIte]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_bij (fun S _ ↦ (S.erase a).erase b) ?_ ?_ ?_ ?_
      · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSP, haS, hbS⟩
        rw [Finset.mem_powersetCard] at hSP ⊢
        refine ⟨fun i hi ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hi,
          Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi),
            Finset.mem_univ _⟩⟩, ?_⟩
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbS⟩),
          Finset.card_erase_of_mem haS, hSP.2]; omega
      · intro S₁ hS₁ S₂ hS₂ hEq
        have ha₁ := (Finset.mem_filter.mp hS₁).2.1; have hb₁ := (Finset.mem_filter.mp hS₁).2.2
        have ha₂ := (Finset.mem_filter.mp hS₂).2.1; have hb₂ := (Finset.mem_filter.mp hS₂).2.2
        have := congrArg (fun T ↦ insert a (insert b T)) hEq
        rwa [Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb₁⟩), Finset.insert_erase ha₁,
          Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb₂⟩),
          Finset.insert_erase ha₂] at this
      · intro T hT; rw [Finset.mem_powersetCard] at hT
        have haT : a ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT.1 h))).1 rfl
        have hbT : b ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert a (insert b T), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem (by simp [hab, haT]),
            Finset.card_insert_of_notMem hbT, hT.2]; omega⟩, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
          by rw [Finset.erase_insert (by simp [hab, haT]), Finset.erase_insert hbT]⟩
      · intro S hS; have haS := (Finset.mem_filter.mp hS).2.1
        have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, (Finset.mem_filter.mp hS).2.2⟩
        have hprod : ∏ i ∈ (S.erase a).erase b, x' i = ∏ i ∈ (S.erase a).erase b, x i :=
          Finset.prod_congr rfl fun i hi ↦
            hx'o i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
        rw [← Finset.mul_prod_erase S x' haS, ← Finset.mul_prod_erase (S.erase a) x' hb_er,
          ← Finset.mul_prod_erase S x haS, ← Finset.mul_prod_erase (S.erase a) x hb_er,
          hprod, hx'a, hx'b]; ring
    · simp only [hr2, ↓reduceIte]
      have hP4_empty : P4 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
        rcases Finset.mem_filter.mp hS with ⟨hSP, haS, hbS⟩
        have hcard := (Finset.mem_powersetCard.mp hSP).2
        have hsub : {a, b} ⊆ S :=
          Finset.insert_subset haS (Finset.singleton_subset_iff.mpr hbS)
        have h2 : 2 ≤ #S := Finset.card_pair hab ▸ Finset.card_le_card hsub
        omega
      simp [hP4_empty]
  rw [hsplit x', hsplit x, hP1, add_assoc (∑ S ∈ P1, _), add_assoc (∑ S ∈ P1, _), hP23,
    ← hP4_diff]
  ring

private lemma elemSym_real_le_const {k r : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    elemSym x r ≤ (k.choose r : ℝ) * ((∑ i, x i) / (k : ℝ)) ^ r := by
  let μ := (∑ i, x i) / (k : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hconst : elemSym (fun _ : Fin k ↦ μ) r = (k.choose r : ℝ) * μ ^ r := by
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
        (∏ _ ∈ S, μ) = μ ^ r := fun S hS ↦ by
      rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    rw [elemSym, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hconst]
  suffices hmain : ∀ m : ℕ, ∀ y : Fin k → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = ∑ i, x i →
      #(Finset.univ.filter fun i ↦ y i ≠ μ) ≤ m → elemSym y r ≤ elemSym (fun _ : Fin k ↦ μ) r from
    hmain k x hx rfl ((Finset.card_le_univ _).trans (by simp))
  intro m; induction m with
  | zero =>
    intro y _ _ hm
    refine (?_ : y = fun _ ↦ μ) ▸ le_rfl
    funext i; by_contra hne
    have : 0 < #(Finset.univ.filter fun j ↦ y j ≠ μ) :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
    omega
  | succ m ih =>
    intro y hy hsum hm
    by_cases hall : ∀ i, y i = μ
    · rw [show y = fun _ ↦ μ from funext hall]
    · have hsum_diff : ∑ i : Fin k, (y i - μ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsum]
        dsimp [μ]; rw [mul_div_cancel₀ _ hk_pos.ne', sub_self]
      have ha : ∃ a : Fin k, y a < μ := by
        by_contra! hge; obtain ⟨b, hb⟩ := not_forall.mp hall
        have := Finset.sum_lt_sum (fun i _ ↦ sub_nonneg.mpr (hge i))
          ⟨b, Finset.mem_univ b, sub_pos.mpr (lt_of_le_of_ne (hge b) (Ne.symm hb))⟩
        simp only [Finset.sum_const_zero] at this; linarith
      have hb : ∃ b : Fin k, μ < y b := by
        by_contra! hle; obtain ⟨a, ha'⟩ := ha
        have := Finset.sum_lt_sum (fun i _ ↦ sub_nonpos.mpr (hle i))
          ⟨a, Finset.mem_univ a, sub_neg.mpr ha'⟩
        simp only [Finset.sum_const_zero] at this; linarith
      obtain ⟨a, ha⟩ := ha; obtain ⟨b, hb⟩ := hb
      have hab : a ≠ b := fun h ↦ by subst h; linarith
      let y' := Function.update (Function.update y a μ) b (y a + y b - μ)
      have hy' : ∀ i, 0 ≤ y' i := fun i ↦ by
        by_cases hi1 : i = a
        · subst hi1; simp only [y', Function.update_of_ne hab, Function.update_self]
          exact div_nonneg (Finset.sum_nonneg fun j _ ↦ hx j) hk_pos.le
        · by_cases hi2 : i = b
          · subst hi2; simp only [y', Function.update_self]; linarith [hy a]
          · simp [y', hi1, hi2, hy i]
      have hsum' : ∑ i, y' i = ∑ i, x i := by
        dsimp only [y']; linarith [sum_update_two y hab μ (y a + y b - μ)]
      have hcard' : #(Finset.univ.filter fun i ↦ y' i ≠ μ) ≤ m := by
        have hsub : (Finset.univ.filter fun i ↦ y' i ≠ μ) ⊂
            (Finset.univ.filter fun i ↦ y i ≠ μ) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.ne⟩, ?_⟩; simp [y', hab]
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_cases hia : i = a
            · subst hia; simp [y', hab] at hi
            · by_cases hib : i = b
              · subst hib; exact hb.ne'
              · simpa [y', hia, hib] using hi
        have := Finset.card_lt_card hsub; omega
      have hstep : elemSym y r ≤ elemSym y' r := by
        have hdiff := elemSym_update_sub_eq y hab (show μ + (y a + y b - μ) = y a + y b by ring)
          (r := r)
        change elemSym y' r - elemSym y r = _ at hdiff
        have hnn : 0 ≤ elemSym y' r - elemSym y r := by
          rw [hdiff]; split_ifs
          · exact mul_nonneg (by nlinarith) (Finset.sum_nonneg fun T _ ↦
              Finset.prod_nonneg fun i _ ↦ hy i)
          · exact le_rfl
        linarith
      exact hstep.trans (ih y' hy' hsum' hcard')

/-- Maclaurin / real-averaging upper bound on `turanCliqueNumber t k r`:
`(turanCliqueNumber t k r : ℝ) ≤ (k.choose r : ℝ) * ((t : ℝ) / (k : ℝ)) ^ r`. -/
theorem turanCliqueNumber_le_choose_mul_div_pow (t : ℕ) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (turanCliqueNumber t k r : ℝ) ≤ (k.choose r : ℝ) * ((t : ℝ) / (k : ℝ)) ^ r := by
  let p : Fin k → ℕ := fun i ↦ t / k + if i.1 < t % k then 1 else 0
  have hsum : ∑ i : Fin k, (p i : ℝ) = (t : ℝ) := by
    have hnat : ∑ i : Fin k, p i = t := by
      simp only [p, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have hfilt : ∑ i : Fin k, (if i.1 < t % k then 1 else 0) = t % k := by
        rw [← Finset.card_filter]
        have hbij : Finset.univ.filter (fun i : Fin k ↦ i.1 < t % k) =
            (Finset.range (t % k)).attach.image
              fun j ↦ ⟨j.1, (Finset.mem_range.mp j.2).trans (Nat.mod_lt t hk)⟩ := by
          ext ⟨i, hi⟩; simp [Fin.ext_iff]
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Finset.card_range]
      rw [hfilt, Nat.div_add_mod]
    exact_mod_cast hnat
  have hcast : (turanCliqueNumber t k r : ℝ) = elemSym (fun i ↦ (p i : ℝ)) r := by
    rw [turanCliqueNumber_def,
      card_cliqueFinset_congr_iso (turanGraphIsoCompleteMultipartite t hk) r,
      card_cliqueFinset_completeMultipartiteGraphFin, elemSym]
    dsimp only [p]; push_cast; rfl
  rw [hcast, ← hsum]
  exact elemSym_real_le_const hk (fun i ↦ (p i : ℝ)) (fun i ↦ Nat.cast_nonneg _)

end TuranCliqueNumbers

/-! ### Erdős's Generalized Turán Theorem (1962) -/

section ErdosCliqueTuran

private lemma isCompleteMultipartite_of_edgeMinimalOptimal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ} (hG : G.CliqueFree (k + 1))
    (hmax : ∀ H : SimpleGraph V, ∀ [DecidableRel H.Adj], H.CliqueFree (k + 1) →
      #(H.cliqueFinset r) ≤ #(G.cliqueFinset r))
    (hmin : ∀ e ∈ G.edgeFinset, ∀ [DecidableRel (G.deleteEdges {e}).Adj],
      #((G.deleteEdges {e}).cliqueFinset r) < #(G.cliqueFinset r)) :
    G.IsCompleteMultipartite := by
  classical
  by_contra hnc
  obtain ⟨v, w₁, w₂, hp⟩ := not_isCompleteMultipartite_iff_exists_isPathGraph3Compl.mp hnc
  let c₁ := G.vertexCliqueCount r w₁; let c₂ := G.vertexCliqueCount r w₂
  let cv := G.vertexCliqueCount r v
  have hstep1 : ∀ (u₁ u₂ : V), G.IsPathGraph3Compl v u₁ u₂ →
      G.vertexCliqueCount r u₁ ≤ cv := fun u₁ u₂ hpu ↦ by
    by_contra! hlt
    let G' := G.replaceVertex u₁ v
    have hshift := card_cliqueFinset_zykovSymmetrize_sub_eq (R := ℤ)
      (isIndepTwinSet_singleton G v) (fun h ↦ hpu.not_adj_fst h.symm) r
    rw [card_cliqueFinset_eq_of_eq (G.zykovSymmetrize_singleton_eq_replaceVertex u₁ v) r] at hshift
    have hle := hmax G' (hG.replaceVertex u₁ v)
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at hshift
    have hltZ : (cv : ℤ) < G.vertexCliqueCount r u₁ := by exact_mod_cast hlt
    have hleZ : (#(G'.cliqueFinset r) : ℤ) ≤ #(G.cliqueFinset r) := by exact_mod_cast hle
    linarith
  have hc₁ : c₁ ≤ cv := hstep1 w₁ w₂ hp
  have hc₂ : c₂ ≤ cv := hstep1 w₂ w₁ hp.symm
  let G₁ := G.replaceVertex v w₁
  have hfree₁ : G₁.CliqueFree (k + 1) := hG.replaceVertex v w₁
  have hexK : ∃ K ∈ G.cliqueFinset r, w₁ ∈ K ∧ w₂ ∈ K := by
    have hlt := hmin s(w₁, w₂) (mem_edgeFinset.mpr hp.adj)
    by_contra! hno
    have hsub : G.cliqueFinset r ⊆ (G.deleteEdges {s(w₁, w₂)}).cliqueFinset r := by
      intro K hK; rw [mem_cliqueFinset_iff] at hK ⊢
      refine ⟨fun x hx y hy hxy ↦ ?_, hK.card_eq⟩
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨hK.isClique hx hy hxy, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hno K (mem_cliqueFinset_iff.mpr hK) hx hy
      · exact hno K (mem_cliqueFinset_iff.mpr hK) hy hx
    exact (Finset.card_le_card hsub).not_gt hlt
  obtain ⟨K₀, hK₀_mem, hK₀_w1, hK₀_w2⟩ := hexK
  have hw₁₂ : w₁ ≠ w₂ := hp.fst_ne_snd
  have hvw₁ : v ≠ w₁ := hp.ne_fst
  have hnadj₁ : ¬ G₁.Adj w₁ w₂ := by
    rw [G.adj_replaceVertex_iff_of_ne_right v hw₁₂.symm]; exact hp.not_adj_snd
  have hvc_w2 : G₁.vertexCliqueCount r w₂ < c₂ := by
    dsimp only [c₂]; rw [vertexCliqueCount_def, vertexCliqueCount_def]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨K₀,
      Finset.mem_filter.mpr ⟨hK₀_mem, hK₀_w2⟩, fun hmem ↦ ?_⟩)
    · intro K hK; rw [Finset.mem_filter, mem_cliqueFinset_iff] at hK ⊢
      have hw1_not : w₁ ∉ K := fun hw1 ↦ hnadj₁ (hK.1.isClique hw1 hK.2 hw₁₂)
      refine ⟨⟨fun x hx y hy hxy ↦ ?_, hK.1.card_eq⟩, hK.2⟩
      exact (G.adj_replaceVertex_iff_of_ne v (fun h ↦ by subst h; exact hw1_not hx)
        (fun h ↦ by subst h; exact hw1_not hy)).mp (hK.1.isClique hx hy hxy)
    · rw [Finset.mem_filter, mem_cliqueFinset_iff] at hmem
      exact hnadj₁ (hmem.1.isClique hK₀_w1 hK₀_w2 hw₁₂)
  have hvc_v : cv ≤ G₁.vertexCliqueCount r v := by
    dsimp only [cv]; rw [vertexCliqueCount_def, vertexCliqueCount_def]
    refine Finset.card_le_card fun K hK ↦ ?_
    rw [Finset.mem_filter, mem_cliqueFinset_iff] at hK ⊢
    have hw1_not : w₁ ∉ K := fun hw1 ↦ hp.not_adj_fst (hK.1.isClique hK.2 hw1 hvw₁)
    refine ⟨⟨fun x hx y hy hxy ↦ ?_, hK.1.card_eq⟩, hK.2⟩
    exact (G.adj_replaceVertex_iff_of_ne v (fun h ↦ by subst h; exact hw1_not hx)
      (fun h ↦ by subst h; exact hw1_not hy)).mpr (hK.1.isClique hx hy hxy)
  have hshift₁ := card_cliqueFinset_zykovSymmetrize_sub_eq (R := ℤ)
    (isIndepTwinSet_singleton G w₁) hp.not_adj_fst r
  rw [card_cliqueFinset_eq_of_eq (G.zykovSymmetrize_singleton_eq_replaceVertex v w₁) r] at hshift₁
  let G₂ := G₁.replaceVertex v w₂
  have hnadj₁_vw2 : ¬ G₁.Adj v w₂ := by
    rw [G.adj_replaceVertex_iff_of_ne v hvw₁ hw₁₂.symm]; exact hp.not_adj_snd
  have hshift₂ := card_cliqueFinset_zykovSymmetrize_sub_eq (R := ℤ)
    (isIndepTwinSet_singleton G₁ w₂) hnadj₁_vw2 r
  rw [card_cliqueFinset_eq_of_eq (G₁.zykovSymmetrize_singleton_eq_replaceVertex v w₂) r] at hshift₂
  have hle₂ : (#(G₂.cliqueFinset r) : ℤ) ≤ #(G.cliqueFinset r) := by
    exact_mod_cast hmax G₂ (hfree₁.replaceVertex v w₂)
  simp only [Finset.card_singleton, Nat.cast_one, one_mul] at hshift₁ hshift₂
  have hc1Z : (c₁ : ℤ) ≤ cv := by exact_mod_cast hc₁
  have hw2Z : (G₁.vertexCliqueCount r w₂ : ℤ) < G₁.vertexCliqueCount r v := by
    exact_mod_cast hvc_w2.trans_le (hc₂.trans hvc_v)
  linarith

private lemma iso_completeMultipartiteGraphFin_of_isCompleteMultipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hcomp : G.IsCompleteMultipartite) (hfree : G.CliqueFree (k + 1)) :
    ∃ p : Fin k → ℕ, (∑ i, p i = Fintype.card V) ∧
      Nonempty (G ≃g completeMultipartiteGraphFin p) := by
  classical
  let Q := Quotient hcomp.setoid; let m := Fintype.card Q; let eQ : Q ≃ Fin m := Fintype.equivFin Q
  let C (c : Q) := {x : V // hcomp.setoid.r c.out x}
  let qQ : Q → ℕ := fun c ↦ Fintype.card (C c)
  let q : Fin m → ℕ := fun i ↦ qQ (eQ.symm i)
  have hq_pos : ∀ i : Fin m, 1 ≤ q i := fun i ↦
    Fintype.card_pos_iff.mpr ⟨⟨(eQ.symm i).out, hcomp.setoid.refl _⟩⟩
  let eFibQ : ∀ c : Q, C c ≃ Fin (qQ c) := fun c ↦ Fintype.equivFin (C c)
  let e1a : completeMultipartiteGraph C ≃g completeMultipartiteGraph (fun c ↦ Fin (qQ c)) :=
    { toFun := fun ⟨c, x⟩ ↦ ⟨c, eFibQ c x⟩
      invFun := fun ⟨c, y⟩ ↦ ⟨c, (eFibQ c).symm y⟩
      left_inv := fun ⟨c, x⟩ ↦ by simp
      right_inv := fun ⟨c, y⟩ ↦ by simp
      map_rel_iff' := fun {u v} ↦ by simp [completeMultipartiteGraph] }
  let e1b : completeMultipartiteGraph (fun c ↦ Fin (qQ c)) ≃g completeMultipartiteGraphFin q :=
    { toFun := fun ⟨c, y⟩ ↦ ⟨eQ c, ⟨y.1, by simpa only [q, eQ.symm_apply_apply] using y.2⟩⟩
      invFun := fun ⟨i, z⟩ ↦ ⟨eQ.symm i, z⟩
      left_inv := fun ⟨c, y⟩ ↦ sigma_fin_ext (eQ.symm_apply_apply c) rfl
      right_inv := fun ⟨i, z⟩ ↦ sigma_fin_ext (eQ.apply_symm_apply i) rfl
      map_rel_iff' := fun {u v} ↦ by simp [completeMultipartiteGraph] }
  have hiso_q : G ≃g completeMultipartiteGraphFin q := hcomp.iso.trans (e1a.trans e1b)
  have hmk : m ≤ k := by
    by_contra! hm
    exact completeMultipartiteGraph.not_cliqueFree_of_le_card (fun i ↦ Fin (q i))
      (fun i ↦ ⟨0, hq_pos i⟩) (by simp; omega : k + 1 ≤ Fintype.card (Fin m))
      (hfree.comap hiso_q.symm.isContained)
  let p : Fin k → ℕ := fun i ↦ if hi : i.1 < m then q ⟨i.1, hi⟩ else 0
  let e2 : completeMultipartiteGraphFin q ≃g completeMultipartiteGraphFin p :=
    { toFun := fun ⟨i, y⟩ ↦ ⟨⟨i.1, i.2.trans_le hmk⟩, ⟨y.1, by simp [p, i.2, y.2]⟩⟩
      invFun := fun ⟨i, y⟩ ↦
        if hi : i.1 < m then ⟨⟨i.1, hi⟩, ⟨y.1, by simpa [p, hi] using y.2⟩⟩
        else False.elim (Fin.elim0 (by simpa [p, hi] using y))
      left_inv := fun ⟨i, y⟩ ↦ by dsimp only; rw [dite_eq_left i.2]
      right_inv := fun ⟨i, y⟩ ↦ by
        have hi : i.1 < m := by
          by_contra! hge; exact Fin.elim0 ((by simp [p, not_lt.mpr hge] : p i = 0) ▸ y)
        dsimp only; rw [dite_eq_left hi]
      map_rel_iff' := fun {u v} ↦ by simp [Fin.ext_iff] }
  refine ⟨p, ?_, ⟨hiso_q.trans e2⟩⟩
  have hcard := Fintype.card_congr (hiso_q.trans e2).symm.toEquiv
  simpa [Fintype.card_sigma, Fintype.card_fin] using hcard

private lemma elemSym_nat_balance_step {k r : ℕ} {p : Fin k → ℕ} {i j : Fin k}
    (hij_le : p i + 2 ≤ p j) :
    let p' := Function.update (Function.update p i (p i + 1)) j (p j - 1)
    elemSym p r ≤ elemSym p' r ∧
      ((2 ≤ r ∧ r ≤ #(Finset.univ.filter fun ℓ ↦ 0 < p ℓ)) → elemSym p r < elemSym p' r) := by
  intro p'
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hsum : ((p i + 1 : ℕ) : ℤ) + ((p j - 1 : ℕ) : ℤ) = (p i : ℤ) + (p j : ℤ) := by omega
  have hdiff := elemSym_update_sub_eq (fun ℓ ↦ (p ℓ : ℤ)) hij hsum (r := r)
  have hcast (f : Fin k → ℕ) : ((elemSym f r : ℕ) : ℤ) = elemSym (fun ℓ ↦ (f ℓ : ℤ)) r := by
    simp [elemSym]
  have hupd : (fun ℓ ↦ (p' ℓ : ℤ)) = Function.update (Function.update (fun ℓ ↦ (p ℓ : ℤ))
      i ((p i + 1 : ℕ) : ℤ)) j ((p j - 1 : ℕ) : ℤ) := by
    funext ℓ; by_cases hi : ℓ = i <;> by_cases hj : ℓ = j <;> simp [p', hi, hj, hij]
  rw [← hupd, ← hcast p', ← hcast p] at hdiff
  have hmul_pos : (0 : ℤ) < ((p i + 1 : ℕ) : ℤ) * ((p j - 1 : ℕ) : ℤ) - (p i : ℤ) * (p j : ℤ) := by
    zify [show 1 ≤ p j by omega]; nlinarith
  refine ⟨by
    have hnn : (0 : ℤ) ≤ ((elemSym p' r : ℕ) : ℤ) - ((elemSym p r : ℕ) : ℤ) := by
      rw [hdiff]; split_ifs
      · exact mul_nonneg hmul_pos.le (Finset.sum_nonneg fun T _ ↦ Finset.prod_nonneg
          fun _ _ ↦ Int.natCast_nonneg _)
      · exact le_rfl
    omega, fun ⟨hr2, hpos_card⟩ ↦ ?_⟩
  simp only [hr2, ↓reduceIte] at hdiff
  let Pos := ((Finset.univ.filter fun ℓ : Fin k ↦ 0 < p ℓ).erase i).erase j
  have hPos_ge : r - 2 ≤ #Pos := by
    have h1 : #(Finset.univ.filter fun ℓ : Fin k ↦ 0 < p ℓ) - 1 ≤
        #((Finset.univ.filter fun ℓ : Fin k ↦ 0 < p ℓ).erase i) := Finset.pred_card_le_card_erase
    have h2 : #((Finset.univ.filter fun ℓ : Fin k ↦ 0 < p ℓ).erase i) - 1 ≤ #Pos :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hPos_ge
  have hT_mem : T ∈ ((Finset.univ.erase i).erase j).powersetCard (r - 2) :=
    Finset.mem_powersetCard.mpr ⟨fun ℓ hℓ ↦ Finset.mem_erase.mpr
      ⟨Finset.ne_of_mem_erase (hT_sub hℓ), Finset.mem_erase.mpr
        ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hT_sub hℓ)), Finset.mem_univ _⟩⟩, hT_card⟩
  have hT_pos : (0 : ℤ) < ∏ ℓ ∈ T, (p ℓ : ℤ) := Finset.prod_pos fun ℓ hℓ ↦
    Int.natCast_pos.mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (hT_sub hℓ)))).2
  have hsum_pos : (0 : ℤ) <
      ∑ S ∈ ((Finset.univ.erase i).erase j).powersetCard (r - 2), ∏ ℓ ∈ S, (p ℓ : ℤ) :=
    Finset.sum_pos' (fun S _ ↦ Finset.prod_nonneg fun _ _ ↦ Int.natCast_nonneg _)
      ⟨T, hT_mem, hT_pos⟩
  have hltZ : (0 : ℤ) < ((elemSym p' r : ℕ) : ℤ) - ((elemSym p r : ℕ) : ℤ) := by
    rw [hdiff]; exact mul_pos hmul_pos hsum_pos
  omega

private lemma iso_turanGraph_of_balanced {n k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (hsum : ∑ i, p i = n) (hbal : ∀ i j : Fin k, p i ≤ p j + 1) :
    Nonempty (completeMultipartiteGraphFin p ≃g turanGraph n k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let q : Fin k → ℕ := fun i ↦ n / k + if i.1 < n % k then 1 else 0
  let m := Finset.univ.inf' Finset.univ_nonempty p
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
  let A := Finset.univ.filter fun i : Fin k ↦ p i = m + 1
  have hp_val : ∀ i, p i = m + if i ∈ A then 1 else 0 := fun i ↦ by
    have := Finset.inf'_le p (Finset.mem_univ i); have := hi₀.symm ▸ hbal i i₀
    by_cases hi : i ∈ A
    · simp [hi, (Finset.mem_filter.mp hi).2]
    · have : p i ≠ m + 1 := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp [hi]; omega
  have hA_sum : k * m + #A = n := by
    rw [← hsum]
    calc k * m + #A = ∑ _i : Fin k, m + ∑ i : Fin k, (if i ∈ A then 1 else 0) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ = ∑ i : Fin k, p i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (hp_val i).symm
  have hm_eq : m = n / k ∧ #A = n % k := by
    by_cases hAk : #A = k
    · have : i₀ ∈ A := (Finset.eq_univ_of_card A (by simpa using hAk)) ▸ Finset.mem_univ i₀
      have : p i₀ = m + 1 := (Finset.mem_filter.mp this).2
      omega
    · have hA_lt : #A < k := lt_of_le_of_ne ((Finset.card_le_univ _).trans (by simp)) hAk
      exact ⟨by rw [← hA_sum, add_comm, mul_comm k m, Nat.add_mul_div_right _ _ hk,
        Nat.div_eq_of_lt hA_lt, zero_add],
        by rw [← hA_sum, mul_comm k m, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hA_lt]⟩
  let B := Finset.univ.filter fun i : Fin k ↦ i.1 < n % k
  have hB_card : #B = n % k := by
    have hbij : B = (Finset.range (n % k)).attach.image
        fun j ↦ ⟨j.1, (Finset.mem_range.mp j.2).trans (Nat.mod_lt n hk)⟩ := by
      ext ⟨i, hi⟩; simp [B, Fin.ext_iff]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
      Finset.card_attach, Finset.card_range]
  have hAB : #A = #B := hm_eq.2.trans hB_card.symm
  have hAcBc : #Aᶜ = #Bᶜ := by rw [Finset.card_compl, Finset.card_compl, hAB]
  let eA : A ≃ B := Finset.equivOfCardEq hAB
  let eAc : (Aᶜ : Finset (Fin k)) ≃ (Bᶜ : Finset (Fin k)) := Finset.equivOfCardEq hAcBc
  let π : Fin k ≃ Fin k :=
    { toFun := fun i ↦ if hi : i ∈ A then (eA ⟨i, hi⟩).1 else (eAc ⟨i, by simp [hi]⟩).1
      invFun := fun j ↦ if hj : j ∈ B then (eA.symm ⟨j, hj⟩).1 else (eAc.symm ⟨j, by simp [hj]⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ A
        · simp [hi, (eA ⟨i, hi⟩).2]
        · simp [hi, Finset.mem_compl.mp (eAc ⟨i, by simp [hi]⟩).2]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ B
        · simp [hj, (eA.symm ⟨j, hj⟩).2]
        · simp [hj, Finset.mem_compl.mp (eAc.symm ⟨j, by simp [hj]⟩).2] }
  have hπ_def (i : Fin k) :
      π i = if hi : i ∈ A then (eA ⟨i, hi⟩).1 else (eAc ⟨i, by simp [hi]⟩).1 := rfl
  have hpi : ∀ i : Fin k, p i = q (π i) := fun i ↦ by
    rw [hp_val i, hm_eq.1]
    by_cases hi : i ∈ A
    · have hmem : π i ∈ B := by rw [hπ_def, dite_eq_left hi]; exact (eA ⟨i, hi⟩).2
      simp [hi, q, (Finset.mem_filter.mp hmem).2]
    · have hj : π i ∉ B := by
        rw [hπ_def, dite_eq_right hi]; exact Finset.mem_compl.mp (eAc ⟨i, by simp [hi]⟩).2
      have hj' : ¬ (π i).1 < n % k := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hi, q, hj']
  let iso_pq : completeMultipartiteGraphFin p ≃g completeMultipartiteGraphFin q :=
    { toFun := fun ⟨i, x⟩ ↦ ⟨π i, ⟨x.1, by rw [← hpi]; exact x.2⟩⟩
      invFun := fun ⟨j, y⟩ ↦ ⟨π.symm j, ⟨y.1, by rw [hpi, π.apply_symm_apply]; exact y.2⟩⟩
      left_inv := fun ⟨i, x⟩ ↦ sigma_fin_ext (π.symm_apply_apply i) rfl
      right_inv := fun ⟨j, y⟩ ↦ sigma_fin_ext (π.apply_symm_apply j) rfl
      map_rel_iff' := fun {u v} ↦ by simp }
  exact ⟨iso_pq.trans (turanGraphIsoCompleteMultipartite n hk).symm⟩

private lemma elemSym_nat_le_turanCliqueNumber {n k r : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (hsum : ∑ i, p i = n) : elemSym p r ≤ turanCliqueNumber n k r := by
  suffices hmain : ∀ m : ℕ, ∀ q : Fin k → ℕ, ∑ i, q i = n → ∑ i, (q i) ^ 2 ≤ m →
      elemSym q r ≤ turanCliqueNumber n k r from hmain (∑ i, (p i) ^ 2) p hsum le_rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro q hq_sum hq_sq
    by_cases hbal : ∀ i j : Fin k, q i ≤ q j + 1
    · obtain ⟨iso⟩ := iso_turanGraph_of_balanced hk q hq_sum hbal
      rw [turanCliqueNumber_def, ← card_cliqueFinset_congr_iso iso r,
        card_cliqueFinset_completeMultipartiteGraphFin]; rfl
    · push Not at hbal; obtain ⟨j, i, hij_lt⟩ := hbal
      have hij_le : q i + 2 ≤ q j := by omega
      have hij : i ≠ j := fun h ↦ by subst h; omega
      let q' := Function.update (Function.update q i (q i + 1)) j (q j - 1)
      have hq'_sum : ∑ ℓ, q' ℓ = n := by
        dsimp only [q']; have := sum_update_two q hij (q i + 1) (q j - 1); omega
      have hq'_sq : ∑ ℓ, (q' ℓ) ^ 2 < ∑ ℓ, (q ℓ) ^ 2 := by
        have hfn : (fun ℓ ↦ (q' ℓ) ^ 2) = Function.update
            (Function.update (fun ℓ ↦ (q ℓ) ^ 2) i ((q i + 1) ^ 2)) j ((q j - 1) ^ 2) := by
          funext ℓ; by_cases h1 : ℓ = i <;> by_cases h2 : ℓ = j <;> simp [q', h1, h2, hij]
        have hsum2 := sum_update_two (fun ℓ ↦ (q ℓ) ^ 2) hij ((q i + 1) ^ 2) ((q j - 1) ^ 2)
        rw [← hfn] at hsum2; dsimp only at hsum2
        have hlt : (q i + 1) ^ 2 + (q j - 1) ^ 2 < (q i) ^ 2 + (q j) ^ 2 := by
          zify [show 1 ≤ q j by omega]; nlinarith
        omega
      exact (elemSym_nat_balance_step hij_le).1.trans
        (ih (∑ ℓ, (q' ℓ) ^ 2) (hq'_sq.trans_le hq_sq) q' hq'_sum le_rfl)

/-- **Erdős's Generalized Turán Theorem (upper bound)**: every `(k + 1)`-cliquefree finite simple
graph `G` has at most `turanCliqueNumber (Fintype.card V) k r` cliques of size `r`. -/
theorem CliqueFree.card_cliqueFinset_le_turanCliqueNumber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.CliqueFree (k + 1)) (r : ℕ) :
    #(G.cliqueFinset r) ≤ turanCliqueNumber (Fintype.card V) k r := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [turanCliqueNumber_zero_parts]; exact card_cliqueFinset_le
  · let cands := (Finset.univ : Finset (SimpleGraph V)).filter (·.CliqueFree (k + 1))
    have hcands_ne : cands.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩⟩
    let M := cands.sup fun H ↦ #(H.cliqueFinset r)
    obtain ⟨H₀, hH₀_mem, hH₀_eq⟩ :=
      Finset.exists_mem_eq_sup cands hcands_ne (fun H ↦ #(H.cliqueFinset r))
    let opt := cands.filter fun H ↦ #(H.cliqueFinset r) = M
    have hopt_ne : opt.Nonempty := ⟨H₀, Finset.mem_filter.mpr ⟨hH₀_mem, hH₀_eq.symm⟩⟩
    obtain ⟨H, hH_mem, hH_min⟩ := Finset.exists_min_image opt (fun K ↦ #K.edgeFinset) hopt_ne
    have hH_opt := Finset.mem_filter.mp hH_mem
    have hH_free : H.CliqueFree (k + 1) := (Finset.mem_filter.mp hH_opt.1).2
    have hH_max : ∀ K : SimpleGraph V, ∀ [DecidableRel K.Adj], K.CliqueFree (k + 1) →
        #(K.cliqueFinset r) ≤ #(H.cliqueFinset r) := fun K dK hK ↦ by
      rw [hH_opt.2, card_cliqueFinset_congr_dec K dK _ r]
      exact Finset.le_sup (s := cands) (f := fun J ↦ #(J.cliqueFinset r))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩)
    have hH_min' : ∀ e ∈ H.edgeFinset, ∀ [DecidableRel (H.deleteEdges {e}).Adj],
        #((H.deleteEdges {e}).cliqueFinset r) < #(H.cliqueFinset r) := fun e he dH' ↦ by
      let H' := H.deleteEdges {e}
      have hH'_free : H'.CliqueFree (k + 1) := hH_free.anti (deleteEdges_le _)
      refine lt_of_le_of_ne (hH_max H' hH'_free) fun heq ↦ ?_
      have hH'_opt : H' ∈ opt := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ H', hH'_free⟩,
          by rw [card_cliqueFinset_congr_dec H' _ dH' r, heq, hH_opt.2]⟩
      have hcard_lt : #H'.edgeFinset < #H.edgeFinset := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨e, he, by simp [H']⟩)
        intro x hx; simp only [H', mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff] at hx ⊢
        exact hx.1
      exact (hH_min H' hH'_opt).not_gt (by convert hcard_lt)
    have hcomp := isCompleteMultipartite_of_edgeMinimalOptimal hH_free hH_max hH_min'
    obtain ⟨p, hsum, ⟨hiso⟩⟩ :=
      iso_completeMultipartiteGraphFin_of_isCompleteMultipartite hcomp hH_free
    calc #(G.cliqueFinset r) ≤ #(H.cliqueFinset r) := hH_max G hG
      _ = #((completeMultipartiteGraphFin p).cliqueFinset r) := card_cliqueFinset_congr_iso hiso r
      _ = elemSym p r := card_cliqueFinset_completeMultipartiteGraphFin p r
      _ ≤ turanCliqueNumber (Fintype.card V) k r := elemSym_nat_le_turanCliqueNumber hk p hsum

/-- Double-counting deletion inequality:
`(t + 1 - r) * turanCliqueNumber (t + 1) k r ≤ (t + 1) * turanCliqueNumber t k r`
for `r ≤ t + 1`. -/
theorem turanCliqueNumber_mul_sub_le (t k r : ℕ) (hr : r ≤ t + 1) :
    (t + 1 - r) * turanCliqueNumber (t + 1) k r ≤ (t + 1) * turanCliqueNumber t k r := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [turanCliqueNumber_zero_parts, turanCliqueNumber_zero_parts]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have h3 : (t + 1) * (t + 1).choose (r' + 1) =
          (r' + 1) * (t + 1).choose (r' + 1) + (t + 1) * t.choose (r' + 1) :=
        calc (t + 1) * (t + 1).choose (r' + 1)
            = (t + 1) * (t.choose r' + t.choose (r' + 1)) := by rw [Nat.choose_succ_succ]
          _ = (t + 1) * t.choose r' + (t + 1) * t.choose (r' + 1) := mul_add _ _ _
          _ = (r' + 1) * (t + 1).choose (r' + 1) + (t + 1) * t.choose (r' + 1) := by
              rw [Nat.add_one_mul_choose_eq, mul_comm]
      have h4 : (t + 1 - (r' + 1)) * (t + 1).choose (r' + 1) = (t + 1) * t.choose (r' + 1) := by
        zify [hr]; linarith [show ((t + 1 : ℕ) : ℤ) * ((t + 1).choose (r' + 1) : ℤ) =
          ((r' + 1 : ℕ) : ℤ) * ((t + 1).choose (r' + 1) : ℤ) +
            ((t + 1 : ℕ) : ℤ) * (t.choose (r' + 1) : ℤ) by exact_mod_cast h3]
      exact h4.le
  · let G := turanGraph (t + 1) k
    have hdc : (t + 1 - r) * #(G.cliqueFinset r) =
        ∑ v : Fin (t + 1), #((G.cliqueFinset r).filter (v ∉ ·)) := by
      have hcard_s : ∀ s ∈ G.cliqueFinset r,
          #{v : Fin (t + 1) | v ∉ s} = t + 1 - r := fun s hs ↦ by
        have hcomp : #{v : Fin (t + 1) | v ∉ s} = #sᶜ := by
          congr 1; ext v; simp [Finset.mem_compl]
        rw [hcomp, Finset.card_compl, Fintype.card_fin, (mem_cliqueFinset_iff.mp hs).card_eq]
      calc (t + 1 - r) * #(G.cliqueFinset r)
          = ∑ _s ∈ G.cliqueFinset r, (t + 1 - r) := by simp [smul_eq_mul, mul_comm]
        _ = ∑ s ∈ G.cliqueFinset r, #{v : Fin (t + 1) | v ∉ s} :=
            (Finset.sum_congr rfl hcard_s).symm
        _ = ∑ s ∈ G.cliqueFinset r, ∑ v : Fin (t + 1), if v ∉ s then 1 else 0 := by
            simp [Finset.card_filter]
        _ = ∑ v : Fin (t + 1), ∑ s ∈ G.cliqueFinset r, if v ∉ s then 1 else 0 := Finset.sum_comm
        _ = ∑ v : Fin (t + 1), #((G.cliqueFinset r).filter (v ∉ ·)) := by
            simp [Finset.card_filter]
    have hterm : ∀ v : Fin (t + 1),
        #((G.cliqueFinset r).filter (v ∉ ·)) ≤ turanCliqueNumber t k r := fun v ↦ by
      have hbij : #((G.cliqueFinset r).filter (v ∉ ·)) =
          #((G.induce ({v}ᶜ : Set (Fin (t + 1)))).cliqueFinset r) := by
        symm
        refine Finset.card_bij (fun s _ ↦ s.map (.subtype _)) ?_
          (fun _ _ _ _ h ↦ Finset.map_injective (.subtype _) h) ?_
        · intro s hs; rw [mem_cliqueFinset_iff, isNClique_induce_iff] at hs
          refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hs, fun hmem ↦ ?_⟩
          rcases Finset.mem_map.mp hmem with ⟨w, _, hw⟩
          exact w.2 (by simpa using hw)
        · intro s hs; rw [Finset.mem_filter, mem_cliqueFinset_iff] at hs
          let s' : Finset ({x : Fin (t + 1) // x ∈ ({v}ᶜ : Set (Fin (t + 1)))}) :=
            s.subtype (· ∈ ({v}ᶜ : Set (Fin (t + 1))))
          have hsub : ∀ x ∈ s, x ∈ ({v}ᶜ : Set (Fin (t + 1))) := fun x hx hxv ↦
            hs.2 (hxv ▸ hx)
          have hmap : s'.map (.subtype _) = s := by
            rw [Finset.subtype_map, Finset.filter_eq_self.mpr hsub]
          exact ⟨s',
            mem_cliqueFinset_iff.mpr ((isNClique_induce_iff _ s' r).mpr (hmap ▸ hs.1)), hmap⟩
      have hfree_ind : (G.induce ({v}ᶜ : Set (Fin (t + 1)))).CliqueFree (k + 1) :=
        (turanGraph_cliqueFree (n := t + 1) hk).comap (Embedding.induce _).isContained
      have hcard_v : Fintype.card ({v}ᶜ : Set (Fin (t + 1))) = t := by
        rw [Fintype.card_compl_set, Fintype.card_fin]; simp
      rw [hbij]; simpa only [hcard_v] using hfree_ind.card_cliqueFinset_le_turanCliqueNumber r
    rw [turanCliqueNumber_def, hdc]
    calc ∑ v : Fin (t + 1), #((G.cliqueFinset r).filter (v ∉ ·))
        ≤ ∑ _v : Fin (t + 1), turanCliqueNumber t k r := Finset.sum_le_sum fun v _ ↦ hterm v
      _ = (t + 1) * turanCliqueNumber t k r := by simp [smul_eq_mul]

/-- **Erdős's Generalized Turán Theorem (1962)** with full uniqueness characterization:
for `2 ≤ r ≤ k ≤ |V|`, any `K_{k+1}`-free graph `G` has at most `turanCliqueNumber |V| k r`
`r`-cliques, with equality if and only if `G ≃g turanGraph |V| k`. -/
theorem erdos_clique_turan {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (hkV : k ≤ Fintype.card V)
    (hG : G.CliqueFree (k + 1)) :
    #(G.cliqueFinset r) ≤ turanCliqueNumber (Fintype.card V) k r ∧
      (#(G.cliqueFinset r) = turanCliqueNumber (Fintype.card V) k r ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) k)) := by
  classical
  have hk : 1 ≤ k := by omega
  refine ⟨hG.card_cliqueFinset_le_turanCliqueNumber r, ⟨?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj], #H.edgeFinset ≤ m →
        H.CliqueFree (k + 1) → #(H.cliqueFinset r) = turanCliqueNumber (Fintype.card V) k r →
        Nonempty (H ≃g turanGraph (Fintype.card V) k) from
      fun heq ↦ hmain #G.edgeFinset G le_rfl hG heq
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro H dH hm Hfree Hcard
      by_cases hmin : ∀ e ∈ H.edgeFinset, ∀ [DecidableRel (H.deleteEdges {e}).Adj],
          #((H.deleteEdges {e}).cliqueFinset r) < #(H.cliqueFinset r)
      · have Hmax : ∀ K : SimpleGraph V, ∀ [DecidableRel K.Adj], K.CliqueFree (k + 1) →
            #(K.cliqueFinset r) ≤ #(H.cliqueFinset r) := fun K _ hK ↦
          (hK.card_cliqueFinset_le_turanCliqueNumber r).trans_eq Hcard.symm
        have hcomp := isCompleteMultipartite_of_edgeMinimalOptimal Hfree Hmax hmin
        obtain ⟨p, hsum, ⟨hiso⟩⟩ :=
          iso_completeMultipartiteGraphFin_of_isCompleteMultipartite hcomp Hfree
        have helem : elemSym p r = turanCliqueNumber (Fintype.card V) k r := by
          rw [elemSym, ← card_cliqueFinset_completeMultipartiteGraphFin,
            ← card_cliqueFinset_congr_iso hiso r, Hcard]
        have hbal : ∀ i j : Fin k, p i ≤ p j + 1 := by
          by_contra! hnb
          obtain ⟨j, i, hij_lt⟩ := hnb
          have hij_le : p i + 2 ≤ p j := by omega
          have hpos_turan : 0 < turanCliqueNumber (Fintype.card V) k r :=
            (turanCliqueNumber_pos_iff hk).mpr (Or.inr ⟨hrk.trans hkV, hrk⟩)
          have hpos_parts : r ≤ #(Finset.univ.filter fun ℓ : Fin k ↦ 0 < p ℓ) := by
            by_contra! hlt_parts
            have hzero : elemSym p r = 0 := Finset.sum_eq_zero fun S hS ↦ by
              have hS_not : ¬ S ⊆ Finset.univ.filter fun ℓ : Fin k ↦ 0 < p ℓ := fun hsub ↦ by
                have := Finset.card_le_card hsub
                rw [(Finset.mem_powersetCard.mp hS).2] at this; omega
              rw [Finset.not_subset] at hS_not
              obtain ⟨ℓ₀, hℓ₀S, hℓ₀_not⟩ := hS_not
              have h0 : p ℓ₀ = 0 := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hℓ₀_not; omega
              exact Finset.prod_eq_zero hℓ₀S h0
            omega
          let p' := Function.update (Function.update p i (p i + 1)) j (p j - 1)
          have hij : i ≠ j := fun h ↦ by subst h; omega
          have hp'_sum : ∑ ℓ, p' ℓ = Fintype.card V := by
            have := sum_update_two p hij (p i + 1) (p j - 1); dsimp only [p']; omega
          have hlt : elemSym p r < elemSym p' r :=
            (elemSym_nat_balance_step hij_le).2 ⟨hr, hpos_parts⟩
          have hle := elemSym_nat_le_turanCliqueNumber (r := r) hk p' hp'_sum
          omega
        obtain ⟨hiso_t⟩ := iso_turanGraph_of_balanced hk p hsum hbal
        exact ⟨hiso.trans hiso_t⟩
      · push Not at hmin
        obtain ⟨e, he, dH', hge⟩ := hmin
        let H' := H.deleteEdges {e}
        have hH'_free : H'.CliqueFree (k + 1) := Hfree.anti (deleteEdges_le _)
        have hH'_le : #(H'.cliqueFinset r) ≤ #(H.cliqueFinset r) :=
          (hH'_free.card_cliqueFinset_le_turanCliqueNumber r).trans_eq Hcard.symm
        have hH'_eq : ∀ [DecidableRel H'.Adj],
            #(H'.cliqueFinset r) = turanCliqueNumber (Fintype.card V) k r := by
          intro _; rw [card_cliqueFinset_congr_dec H' _ _ r, ← Hcard]
          exact le_antisymm hH'_le (by rwa [card_cliqueFinset_congr_dec H' _ dH' r])
        have hcard_lt : #H'.edgeFinset < #H.edgeFinset := by
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨e, he, by simp [H']⟩)
          intro x hx; simp only [H', mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff] at hx ⊢
          exact hx.1
        have hlt_all : ∀ [DecidableRel H'.Adj], #H'.edgeFinset < #H.edgeFinset := by
          intro _; convert hcard_lt
        obtain ⟨iso⟩ := ih _ (hlt_all.trans_le hm) H' le_rfl hH'_free hH'_eq
        exact absurd ((isTuranMaximal_of_iso iso hk).2 Hfree) hlt_all.not_ge
  · rw [turanCliqueNumber_def]; exact card_cliqueFinset_congr_iso e r

/-- Generalized Turán number for cliques: `ex(n, K_r, K_{k+1}) = turanCliqueNumber n k r` for all
`n, k, r` with `1 ≤ k`. -/
theorem generalizedExtremalNumber_top_top (n k r : ℕ) (hk : 1 ≤ k) :
    generalizedExtremalNumber n (⊤ : SimpleGraph (Fin r)) (⊤ : SimpleGraph (Fin (k + 1))) =
      turanCliqueNumber n k r := by
  refine le_antisymm ?_ ?_
  · rw [generalizedExtremalNumber_le_iff_of_card_eq (Fintype.card_fin n)]
    intro G hfree
    have hcf : G.CliqueFree (k + 1) := by
      rw [← Fintype.card_fin (k + 1)]; exact cliqueFree_card_iff_free_top.mpr hfree
    classical
    rw [copyCount_top_fin_eq_card_cliqueFinset]
    simpa only [Fintype.card_fin] using hcf.card_cliqueFinset_le_turanCliqueNumber r
  · have hcf : (turanGraph n k).CliqueFree (k + 1) := turanGraph_cliqueFree hk
    have hfree : (⊤ : SimpleGraph (Fin (k + 1))).Free (turanGraph n k) := by
      rw [← cliqueFree_card_iff_free_top, Fintype.card_fin]; exact hcf
    rw [turanCliqueNumber_def, ← copyCount_top_fin_eq_card_cliqueFinset]
    exact copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hfree

end ErdosCliqueTuran

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete Turán clique count witness: `T_3(5) ≅ K_{2,2,1}` contains `4` triangles. -/
theorem turanCliqueNumber_five_three_three : turanCliqueNumber 5 3 3 = 4 := by
  rw [turanCliqueNumber_def]; decide

/-- Non-vacuity witness on the `[Nontrivial]` carrier `Fin 5`: `turanGraph 5 3` is `K_4`-free and
achieves the extremal equality `#((turanGraph 5 3).cliqueFinset 3) = 4`. -/
theorem erdos_clique_turan_fin_five_witness :
    Nontrivial (Fin 5) ∧ (turanGraph 5 3).CliqueFree 4 ∧ #((turanGraph 5 3).cliqueFinset 3) = 4 :=
  ⟨inferInstance, turanGraph_cliqueFree (by decide), turanCliqueNumber_five_three_three⟩

/-- Strict-suboptimality and non-isomorphism witness on `Fin 5`: the unbalanced `K_4`-free graph
`K_{3,1,1}` has `3 < 4` triangles and is therefore not isomorphic to `turanGraph 5 3`. -/
theorem unbalanced_fin_five_suboptimal_witness :
    let G := completeMultipartiteGraphFin ![3, 1, 1]
    G.CliqueFree 4 ∧ #(G.cliqueFinset 3) = 3 ∧
      #(G.cliqueFinset 3) < turanCliqueNumber 5 3 3 ∧ IsEmpty (G ≃g turanGraph 5 3) := by
  intro G
  have hfree : G.CliqueFree 4 := cliqueFree_completeMultipartiteGraph _ (by decide)
  have hcnt : #(G.cliqueFinset 3) = 3 := by
    rw [card_cliqueFinset_completeMultipartiteGraphFin]; decide
  have hlt : #(G.cliqueFinset 3) < turanCliqueNumber 5 3 3 := by
    rw [hcnt, turanCliqueNumber_five_three_three]; decide
  refine ⟨hfree, hcnt, hlt, ⟨fun e ↦ ?_⟩⟩
  have heq := card_cliqueFinset_congr_iso e 3
  rw [← turanCliqueNumber_def, hcnt, turanCliqueNumber_five_three_three] at heq
  exact absurd heq (by decide)

/-- Sharpness witness for `2 ≤ r` in `erdos_clique_turan`: for `r = 1`, `⊥ : SimpleGraph (Fin 4)`
is `K_3`-free and attains `turanCliqueNumber 4 2 1 = 4` `1`-cliques, yet is not isomorphic to
`turanGraph 4 2`. -/
theorem erdos_clique_turan_r_one_sharpness_witness :
    (⊥ : SimpleGraph (Fin 4)).CliqueFree 3 ∧
      #((⊥ : SimpleGraph (Fin 4)).cliqueFinset 1) = turanCliqueNumber 4 2 1 ∧
      IsEmpty ((⊥ : SimpleGraph (Fin 4)) ≃g turanGraph 4 2) := by
  refine ⟨cliqueFree_bot (by decide), by rw [turanCliqueNumber_one]; decide, ⟨fun e ↦ ?_⟩⟩
  have h1 : (⊥ : SimpleGraph (Fin 4)).Adj (e.symm 0) (e.symm 1) := by
    rw [e.symm.map_adj_iff]; decide
  exact h1

end Witnesses

end SimpleGraph
