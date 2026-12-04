/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteFactor
public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteCleanup
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Adaptive Link-Graph Factor Covering

Proves `SimpleGraph.exists_link_factor_cover`: decomposes all remaining `A`–`B` edges `R` by
adaptively selecting spanning `K_{r-1}`-factors in the link graph of each `x ∈ A` via
`SimpleGraph.exists_many_edgeDisjoint_clique_factors` and
`SimpleGraph.exists_adaptive_path_of_mgf`, avoiding all edges inside `C ⊆ B` and maintaining
link-graph degrees and `B`–`C` degree loss bounds.
-/

namespace SimpleGraph

section LinkHelpers

private lemma exp_one_sub_one_le_two : Real.exp 1 - 1 ≤ 2 := by
  linarith [Real.exp_one_lt_d9]


/-- Lifted `(r - 1)`-partite factor graph in `Fin r × Fin n` from a spanning `K_{r-1}`-factor `π`
on the link graph of a vertex `x`. -/
private def liftedFactor {r n d : ℕ}
    (eVert : Fin (r - 1) → Fin d → Fin r × Fin n)
    (π : Fin (r - 1) → Equiv.Perm (Fin d)) : SimpleGraph (Fin r × Fin n) where
  Adj u v := u ≠ v ∧ ∃ (a b : Fin (r - 1)) (q : Fin d),
    a ≠ b ∧ u = eVert a (π a q) ∧ v = eVert b (π b q)
  symm := ⟨fun _ _ ⟨hne, a, b, q, hab, hu, hv⟩ ↦
    ⟨hne.symm, b, a, q, hab.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Star subgraph of `R` consisting of all edges of `R` incident to `x`. -/
private def starSubgraph {V : Type*} (R : SimpleGraph V) (x : V) : SimpleGraph V where
  Adj u v := R.Adj u v ∧ (u = x ∨ v = x)
  symm := ⟨fun _ _ ⟨h, hxy⟩ ↦ ⟨h.symm, hxy.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ R.loopless.irrefl _ h⟩

/-- Lifted `r`-clique obtained by adjoining `x` to the `q`-th `(r - 1)`-clique of `π`. -/
private def liftedClique {r n d : ℕ} (x : Fin r × Fin n)
    (eVert : Fin (r - 1) → Fin d → Fin r × Fin n)
    (π : Fin (r - 1) → Equiv.Perm (Fin d)) (q : Fin d) : Finset (Fin r × Fin n) :=
  insert x (Finset.univ.image fun a : Fin (r - 1) ↦ eVert a (π a q))

/-- Decomposition of `starSubgraph R x ⊔ liftedFactor eVert π` into `d` pairwise edge-disjoint
`r`-cliques `liftedClique x eVert π q`. -/
private lemma star_sup_liftedFactor_hasPureCliqueDecomp {r n d : ℕ} (hr : 3 ≤ r)
    (R : SimpleGraph (Fin r × Fin n)) [DecidableRel R.Adj]
    (hR_mp : ∀ u v, R.Adj u v → u.1 ≠ v.1)
    (x : Fin r × Fin n) (ePart : Fin (r - 1) ≃ {j : Fin r // j ∈ Finset.univ.erase x.1})
    (eVert : Fin (r - 1) → Fin d → Fin r × Fin n)
    (hmem : ∀ a p, eVert a p ∈ R.crossNeighbors (multipartitePart r n (ePart a).1) x)
    (hinj : ∀ a, Function.Injective (eVert a))
    (hsurj : ∀ a w, w ∈ R.crossNeighbors (multipartitePart r n (ePart a).1) x →
      ∃ p, eVert a p = w)
    (π : Fin (r - 1) → Equiv.Perm (Fin d)) :
    (starSubgraph R x ⊔ liftedFactor eVert π).HasPureCliqueDecomp r := by
  classical
  have hfst : ∀ a p, (eVert a p).1 = (ePart a).1 := fun a p ↦
    mem_multipartitePart_iff.mp ((mem_crossNeighbors_iff _ _ _ _).mp (hmem a p)).1
  have hne_x : ∀ a p, eVert a p ≠ x := fun a p heq ↦
    (Finset.mem_erase.mp (ePart a).2).1 ((hfst a p).symm.trans (congrArg Prod.fst heq))
  have hEq : starSubgraph R x ⊔ liftedFactor eVert π =
      Finset.univ.sup fun q : Fin d ↦ cliqueGraph (liftedClique x eVert π q) := by
    ext u v
    rw [sup_adj, finsetSup_adj]
    simp only [Finset.mem_univ, true_and, cliqueGraph_adj, liftedClique,
      Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (⟨hRuv, rfl | rfl⟩ | ⟨hne, a, b, q, _, rfl, rfl⟩)
      · have hvx : v.1 ∈ Finset.univ.erase u.1 :=
          Finset.mem_erase.mpr ⟨(hR_mp u v hRuv).symm, Finset.mem_univ _⟩
        let b : Fin (r - 1) := ePart.symm ⟨v.1, hvx⟩
        have hbv : (ePart b).1 = v.1 := by simp [b]
        have hv_mem : v ∈ R.crossNeighbors (multipartitePart r n (ePart b).1) u :=
          (mem_crossNeighbors_iff _ _ _ _).mpr ⟨mem_multipartitePart_iff.mpr hbv.symm, hRuv⟩
        rcases hsurj b v hv_mem with ⟨p, hp⟩
        refine ⟨(π b).symm p, R.ne_of_adj hRuv, Or.inl rfl,
          Or.inr ⟨b, by simp [hp]⟩⟩
      · have hux : u.1 ∈ Finset.univ.erase v.1 :=
          Finset.mem_erase.mpr ⟨hR_mp u v hRuv, Finset.mem_univ _⟩
        let a : Fin (r - 1) := ePart.symm ⟨u.1, hux⟩
        have hau : (ePart a).1 = u.1 := by simp [a]
        have hu_mem : u ∈ R.crossNeighbors (multipartitePart r n (ePart a).1) v :=
          (mem_crossNeighbors_iff _ _ _ _).mpr
            ⟨mem_multipartitePart_iff.mpr hau.symm, hRuv.symm⟩
        rcases hsurj a u hu_mem with ⟨p, hp⟩
        refine ⟨(π a).symm p, R.ne_of_adj hRuv, Or.inr ⟨a, by simp [hp]⟩,
          Or.inl rfl⟩
      · exact ⟨q, hne, Or.inr ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩⟩
    · rintro ⟨q, hne, rfl | ⟨a, rfl⟩, rfl | ⟨b, rfl⟩⟩
      · exact (hne rfl).elim
      · exact Or.inl ⟨((mem_crossNeighbors_iff _ _ _ _).mp (hmem b (π b q))).2, Or.inl rfl⟩
      · exact Or.inl
          ⟨((mem_crossNeighbors_iff _ _ _ _).mp (hmem a (π a q))).2.symm, Or.inr rfl⟩
      · have hab : a ≠ b := fun h ↦ by subst h; exact hne rfl
        exact Or.inr ⟨hne, a, b, q, hab, rfl, rfl⟩
  rw [hEq]
  refine hasPureCliqueDecomp_finsetSup Finset.univ
    (fun q ↦ cliqueGraph (liftedClique x eVert π q)) ?_ ?_
  · intro q _
    refine hasPureCliqueDecomp_cliqueGraph ?_
    have hx_not : x ∉ Finset.univ.image (fun a : Fin (r - 1) ↦ eVert a (π a q)) := by
      intro hx
      rcases Finset.mem_image.mp hx with ⟨a, _, ha⟩
      exact hne_x a (π a q) ha
    rw [liftedClique, Finset.card_insert_of_notMem hx_not,
      Finset.card_image_of_injective _ fun a b hab ↦
        ePart.injective (Subtype.ext ((hfst a _).symm.trans
          ((congrArg Prod.fst hab).trans (hfst b _)))),
      Finset.card_univ, Fintype.card_fin]
    omega
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_iff_not_adj]
    intro u v ⟨⟨huv, hu1, hv1⟩, ⟨_, hu2, hv2⟩⟩
    have hmatch : ∀ w, w ≠ x → w ∈ liftedClique x eVert π q₁ →
        w ∈ liftedClique x eVert π q₂ → False := fun w hwx hw1 hw2 ↦ by
      rcases Finset.mem_insert.mp hw1 with rfl | hw1'
      · exact hwx rfl
      · rcases Finset.mem_insert.mp hw2 with rfl | hw2'
        · exact hwx rfl
        · rcases Finset.mem_image.mp hw1' with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hw2' with ⟨b, _, hb⟩
          have hab : a = b := ePart.injective (Subtype.ext ((hfst a _).symm.trans
            ((congrArg Prod.fst hb.symm).trans (hfst b _))))
          subst hab
          exact hne ((π a).injective (hinj a hb.symm))
    by_cases hux : u = x
    · exact hmatch v (fun hvx ↦ huv (hux.trans hvx.symm)) hv1 hv2
    · exact hmatch u hux hu1 hu2

private lemma crossNeighbors_bot_eq_empty {V : Type*} (S : Finset V) (v : V)
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).crossNeighbors S v = ∅ := by
  ext w; simp [mem_crossNeighbors_iff]

/-- Cross-neighborhood increment when adjoining one of `T` pairwise edge-disjoint lifted factors
`liftedFactor eVert (π k)` to a disjoint graph `H`:
every factor increments `crossNeighbors S v` by `0` or `1`, the increment is `0` unless
`R.Adj x v` and `c ∉ {x.1, v.1}`, and the sum of increments over `k : Fin T` is bounded by both
`T` and `(S ∩ R.crossNeighbors (multipartitePart r n c) x).card`. -/
private lemma liftedFactor_crossNeighbors_step {r n d T : ℕ}
    (R H : SimpleGraph (Fin r × Fin n)) [DecidableRel R.Adj]
    (dH : DecidableRel H.Adj)
    (x : Fin r × Fin n) (ePart : Fin (r - 1) ≃ {j : Fin r // j ∈ Finset.univ.erase x.1})
    (eVert : Fin (r - 1) → Fin d → Fin r × Fin n)
    (hmem : ∀ a p, eVert a p ∈ R.crossNeighbors (multipartitePart r n (ePart a).1) x)
    (hinj : ∀ a, Function.Injective (eVert a))
    (hsurj : ∀ a w, w ∈ R.crossNeighbors (multipartitePart r n (ePart a).1) x →
      ∃ p, eVert a p = w)
    (π : Fin T → Fin (r - 1) → Equiv.Perm (Fin d))
    (hdisjH : ∀ k : Fin T, Disjoint (liftedFactor eVert (π k)) H)
    (hdisjπ : ∀ k₁ k₂ : Fin T, k₁ ≠ k₂ →
      Disjoint (factorGraph (π k₁)) (factorGraph (π k₂)))
    (v : Fin r × Fin n) (c : Fin r) (S : Finset (Fin r × Fin n))
    (hS : S ⊆ multipartitePart r n c)
    (dU : ∀ k : Fin T, DecidableRel (H ⊔ liftedFactor eVert (π k)).Adj) :
    (∀ k : Fin T,
      (@SimpleGraph.crossNeighbors _ H dH S v).card ≤
        (@SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v).card ∧
      (@SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v).card ≤
        (@SimpleGraph.crossNeighbors _ H dH S v).card + 1) ∧
    (∀ k : Fin T,
      ¬ (R.Adj x v ∧ c ≠ x.1 ∧ c ≠ v.1) →
      (@SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v).card =
        (@SimpleGraph.crossNeighbors _ H dH S v).card) ∧
    (∑ k : Fin T,
        (((@SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v).card : ℝ) -
          ((@SimpleGraph.crossNeighbors _ H dH S v).card : ℝ)) ≤
        ((S ∩ R.crossNeighbors (multipartitePart r n c) x).card : ℝ)) := by
  have hfst : ∀ a p, (eVert a p).1 = (ePart a).1 := fun a p ↦
    mem_multipartitePart_iff.mp ((mem_crossNeighbors_iff _ _ _ _).mp (hmem a p)).1
  have hadj_iff : ∀ (k : Fin T) (w : Fin r × Fin n),
      (liftedFactor eVert (π k)).Adj v w → w ∈ S →
        R.Adj x v ∧ c ≠ x.1 ∧ c ≠ v.1 ∧
          w ∈ R.crossNeighbors (multipartitePart r n c) x := fun k w hvw hwS ↦ by
    rcases hvw with ⟨_, a, b, q, hab, hv, hw⟩
    have hRv : R.Adj x v := hv ▸ ((mem_crossNeighbors_iff _ _ _ _).mp (hmem a (π k a q))).2
    have hwc : w.1 = c := mem_multipartitePart_iff.mp (hS hwS)
    have hbc : (ePart b).1 = c := (hfst b _).symm.trans ((congrArg Prod.fst hw.symm).trans hwc)
    have hcx : c ≠ x.1 := hbc ▸ (Finset.mem_erase.mp (ePart b).2).1
    have hcv : c ≠ v.1 := by
      intro h
      apply hab
      refine ePart.injective (Subtype.ext ?_)
      calc (ePart a).1 = v.1 := (hfst a _).symm.trans (congrArg Prod.fst hv.symm)
        _ = c := h.symm
        _ = (ePart b).1 := hbc.symm
    refine ⟨hRv, hcx, hcv, (mem_crossNeighbors_iff _ _ _ _).mpr
      ⟨hS hwS, hw ▸ ((mem_crossNeighbors_iff _ _ _ _).mp (hmem b (π k b q))).2⟩⟩
  have hzero : ∀ (k : Fin T),
      ¬ (R.Adj x v ∧ c ≠ x.1 ∧ c ≠ v.1) →
      @SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v =
        @SimpleGraph.crossNeighbors _ H dH S v := by
    intro k hnot
    ext w
    simp only [mem_crossNeighbors_iff, sup_adj]
    constructor
    · rintro ⟨hwS, hH | hF⟩
      · exact ⟨hwS, hH⟩
      · exact (hnot ⟨(hadj_iff k w hF hwS).1, (hadj_iff k w hF hwS).2.1,
          (hadj_iff k w hF hwS).2.2.1⟩).elim
    · rintro ⟨hwS, hH⟩; exact ⟨hwS, Or.inl hH⟩
  by_cases hcond : R.Adj x v ∧ c ≠ x.1 ∧ c ≠ v.1
  · rcases hcond with ⟨hRv, hcx, hcv⟩
    by_cases hvx' : v.1 ∈ Finset.univ.erase x.1
    · let a : Fin (r - 1) := ePart.symm ⟨v.1, hvx'⟩
      let b : Fin (r - 1) := ePart.symm ⟨c, Finset.mem_erase.mpr ⟨hcx, Finset.mem_univ _⟩⟩
      have hav : (ePart a).1 = v.1 := by simp [a]
      have hbc : (ePart b).1 = c := by simp [b]
      have hab : a ≠ b := fun h ↦
        hcv (hbc.symm.trans ((congrArg (fun i ↦ (ePart i).1) h.symm).trans hav))
      have hv_mem : v ∈ R.crossNeighbors (multipartitePart r n (ePart a).1) x :=
        (mem_crossNeighbors_iff _ _ _ _).mpr ⟨mem_multipartitePart_iff.mpr hav.symm, hRv⟩
      rcases hsurj a v hv_mem with ⟨p, hp⟩
      let w : Fin T → Fin r × Fin n := fun k ↦ eVert b (π k b ((π k a).symm p))
      have hw_mem : ∀ k : Fin T, w k ∈ R.crossNeighbors (multipartitePart r n c) x :=
        fun k ↦ by
        have hm := hmem b (π k b ((π k a).symm p))
        rw [hbc] at hm; exact hm
      have hw_adj : ∀ k : Fin T, (liftedFactor eVert (π k)).Adj v (w k) := fun k ↦ by
        refine ⟨fun heq ↦ hcv ((mem_multipartitePart_iff.mp
          ((mem_crossNeighbors_iff _ _ _ _).mp (hw_mem k)).1).symm.trans
            (congrArg Prod.fst heq.symm)),
          a, b, (π k a).symm p, hab, ?_, rfl⟩
        simp [hp]
      have hw_uniq : ∀ (k : Fin T) (y : Fin r × Fin n),
          y ∈ S → (liftedFactor eVert (π k)).Adj v y → y = w k := fun k y hyS hvy ↦ by
        rcases hvy with ⟨_, a', b', q', _, hv', hy'⟩
        have ha' : a' = a := ePart.injective (Subtype.ext
          ((hfst a' _).symm.trans ((congrArg Prod.fst hv'.symm).trans hav.symm)))
        have hb' : b' = b := ePart.injective (Subtype.ext
          ((hfst b' _).symm.trans ((congrArg Prod.fst hy'.symm).trans
            ((mem_multipartitePart_iff.mp (hS hyS)).trans hbc.symm))))
        subst ha'; subst hb'
        have hq' : π k a q' = p := hinj a (hv'.symm.trans hp.symm)
        have hq : q' = (π k a).symm p := by rw [← hq']; simp
        rw [hy', hq]
      have hcard_k : ∀ k : Fin T,
          (@SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v).card =
            (@SimpleGraph.crossNeighbors _ H dH S v).card + if w k ∈ S then 1 else 0 :=
        fun k ↦ by
        by_cases hwk : w k ∈ S
        · have hnotH : w k ∉ @SimpleGraph.crossNeighbors _ H dH S v := fun hmemH ↦
            disjoint_iff_not_adj.mp (hdisjH k) v (w k)
              ⟨hw_adj k, ((@mem_crossNeighbors_iff _ H dH S v (w k)).mp hmemH).2⟩
          have hEq : @SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v =
              insert (w k) (@SimpleGraph.crossNeighbors _ H dH S v) := by
            ext y
            simp only [mem_crossNeighbors_iff, sup_adj, Finset.mem_insert]
            constructor
            · rintro ⟨hyS, hH | hF⟩
              · exact Or.inr ⟨hyS, hH⟩
              · exact Or.inl (hw_uniq k y hyS hF)
            · rintro (rfl | ⟨hyS, hH⟩)
              · exact ⟨hwk, Or.inr (hw_adj k)⟩
              · exact ⟨hyS, Or.inl hH⟩
          rw [hEq, Finset.card_insert_of_notMem hnotH]
          simp only [hwk, ↓reduceIte]
        · have hEq : @SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v =
              @SimpleGraph.crossNeighbors _ H dH S v := by
            ext y
            simp only [mem_crossNeighbors_iff, sup_adj]
            constructor
            · rintro ⟨hyS, hH | hF⟩
              · exact ⟨hyS, hH⟩
              · exact (hwk ((hw_uniq k y hyS hF) ▸ hyS)).elim
            · rintro ⟨hyS, hH⟩; exact ⟨hyS, Or.inl hH⟩
          rw [hEq]
          simp only [hwk, ↓reduceIte, add_zero]
      have hw_inj : Function.Injective w := fun k₁ k₂ heq ↦ by
        by_contra hne
        have hperm : π k₁ b ((π k₁ a).symm p) = π k₂ b ((π k₂ a).symm p) := hinj b heq
        let q' := π k₁ b ((π k₁ a).symm p)
        have h1 : (factorGraph (π k₁)).Adj (a, p) (b, q') := ⟨hab, by simp [q']⟩
        have h2 : (factorGraph (π k₂)).Adj (a, p) (b, q') := ⟨hab, by simp [q', hperm]⟩
        exact disjoint_iff_not_adj.mp (hdisjπ k₁ k₂ hne) (a, p) (b, q') ⟨h1, h2⟩
      refine ⟨fun k ↦ by rw [hcard_k k]; split_ifs <;> omega,
        fun k hnot ↦ (hnot ⟨hRv, hcx, hcv⟩).elim, ?_⟩
      have hsum : ∑ k : Fin T,
            (((@SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v).card : ℝ) -
              ((@SimpleGraph.crossNeighbors _ H dH S v).card : ℝ)) =
          ((Finset.univ.filter fun k : Fin T ↦ w k ∈ S).card : ℝ) := by
        have hpt : ∀ k : Fin T,
            (((@SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v).card : ℝ) -
              ((@SimpleGraph.crossNeighbors _ H dH S v).card : ℝ)) =
            if w k ∈ S then (1 : ℝ) else 0 := fun k ↦ by
          rw [hcard_k k]; split_ifs <;> push_cast <;> ring
        simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum]
      exact_mod_cast Finset.card_le_card_of_injOn w
        (fun k hk ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hk).2, hw_mem k⟩)
        (fun k₁ _ k₂ _ h ↦ hw_inj h)
    · have hzero' : ∀ k : Fin T,
          @SimpleGraph.crossNeighbors _ (H ⊔ liftedFactor eVert (π k)) (dU k) S v =
            @SimpleGraph.crossNeighbors _ H dH S v :=
        fun k ↦ by
        ext y
        simp only [mem_crossNeighbors_iff, sup_adj]
        constructor
        · rintro ⟨hyS, hH | ⟨_, a, _, q, _, hv, _⟩⟩
          · exact ⟨hyS, hH⟩
          · exact (hvx' ((hfst a (π k a q)).symm.trans (congrArg Prod.fst hv.symm) ▸
              (ePart a).2)).elim
        · rintro ⟨hyS, hH⟩; exact ⟨hyS, Or.inl hH⟩
      refine ⟨fun k ↦ by rw [hzero' k]; omega,
        fun k _ ↦ by rw [hzero' k], ?_⟩
      simp_rw [hzero', sub_self, Finset.sum_const_zero]
      exact Nat.cast_nonneg _
  · refine ⟨fun k ↦ by rw [hzero k hcond]; omega,
      fun k _ ↦ by rw [hzero k hcond], ?_⟩
    simp_rw [hzero _ hcond, sub_self, Finset.sum_const_zero]
    exact Nat.cast_nonneg _

end LinkHelpers

public section


/-- **Adaptive link-graph factor cover (`D_AB`)**: covers all edges of an `A`–`B` bipartite graph
`R` (with equal cross-degrees at every `x ∈ A`) by edge-disjoint `r`-cliques whose `B`-edges lie
in `deleteInside G_B C` (avoiding all `C`-internal edges), keeping `B`-degree loss deterministic
at most `(r - 1) * Δ_B` and `B`–`C` degree loss strictly below `B_3`. -/
theorem exists_link_factor_cover {r : ℕ} (hr : 3 ≤ r) {α : ℝ} (hα : 0 < α) :
    ∃ N_fac : ℕ, ∀ {n : ℕ} (B C : Finset (Fin r × Fin n)), C ⊆ B →
      let A := Finset.univ \ B
      ∀ (R G_B : SimpleGraph (Fin r × Fin n)) [DecidableRel R.Adj] [DecidableRel G_B.Adj],
        (∀ u v, R.Adj u v → u.1 ≠ v.1) →
        (∀ u v, R.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
        (∀ x ∈ A, ∀ j k : Fin r, j ≠ x.1 → k ≠ x.1 →
          R.crossDegree (multipartitePart r n j) x = R.crossDegree (multipartitePart r n k) x) →
        (∀ u v, G_B.Adj u v → u.1 ≠ v.1) →
        (∀ u v, G_B.Adj u v → u ∈ B ∧ v ∈ B) →
        ∀ {d_lo T Δ_B codeg_max Δ_C : ℕ} {B_1 B_3 : ℝ},
          N_fac ≤ d_lo → 1 ≤ T → (T : ℝ) ≤ (α / 2) * (d_lo : ℝ) →
          (∀ x ∈ A, ∀ j : Fin r, j ≠ x.1 →
            d_lo ≤ R.crossDegree (multipartitePart r n j) x) →
          (∀ v ∈ B, ∀ a : Fin r, a ≠ v.1 →
            R.crossDegree (multipartitePart r n a) v ≤ Δ_B) →
          (∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → ∀ c : Fin r, c ≠ x.1 → c ≠ x'.1 →
            (R.crossNeighbors (multipartitePart r n c) x ∩
              R.crossNeighbors (multipartitePart r n c) x').card ≤ codeg_max) →
          (∀ x ∈ A, ∀ c : Fin r, c ≠ x.1 →
            (R.crossNeighbors (C ∩ multipartitePart r n c) x).card ≤ Δ_C) →
          (∀ x ∈ A, ∀ v ∈ B, R.Adj x v → ∀ c : Fin r, c ≠ x.1 → c ≠ v.1 →
            (1 - 1 / (r : ℝ) + α) * (R.crossDegree (multipartitePart r n c) x : ℝ) + B_1 ≤
              (((deleteInside G_B C).crossNeighbors
                (R.crossNeighbors (multipartitePart r n c) x) v).card : ℝ)) →
          ((r : ℝ) ^ 3 * (n : ℝ) ^ 2) *
            Real.exp (2 * (1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) *
              (codeg_max : ℝ) / (T : ℝ)) -
              B_1) < 1 / 2 →
          (C.Nonempty → ((r : ℝ) ^ 2 * (n : ℝ)) *
            Real.exp (2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_C : ℝ) / (T : ℝ)) - B_3) <
              1 / 2) →
          ∃ D_AB : SimpleGraph (Fin r × Fin n),
            D_AB ≤ R ⊔ deleteInside G_B C ∧
            R ≤ D_AB ∧
            D_AB.HasPureCliqueDecomp r ∧
            (∀ u ∈ A, ∀ v ∈ A, ¬ D_AB.Adj u v) ∧
            (∀ u ∈ C, ∀ v ∈ C, ¬ D_AB.Adj u v) ∧
            (∀ [DecidableRel D_AB.Adj], ∀ v ∈ B, ∀ c : Fin r, c ≠ v.1 →
              D_AB.crossDegree (B ∩ multipartitePart r n c) v ≤ (r - 1) * Δ_B) ∧
            (∀ [DecidableRel D_AB.Adj], ∀ v ∈ B, ∀ c : Fin r, c ≠ v.1 →
              C.Nonempty → (D_AB.crossDegree (C ∩ multipartitePart r n c) v : ℝ) < B_3) := by
  classical
  obtain ⟨N_fac, hfac⟩ := exists_many_edgeDisjoint_clique_factors (k := r - 1) (by omega) hα
  refine ⟨N_fac, ?_⟩
  intro n B C hCB A R G_B _ _ hR_mp hR_bip hR_divA hG_mp hG_supp
    d_lo T Δ_B codeg_max Δ_C B_1 B_3 hd_lo_N hT_pos hT_le hd_lo hR_degB hR_codeg
    hR_C hG_link hpot1 hpot3
  let G' : SimpleGraph (Fin r × Fin n) := deleteInside G_B C
  let M : ℕ := A.card
  let eA : Fin M ≃ A := A.equivFin.symm
  let xA : Fin M → Fin r × Fin n := fun t ↦ (eA t).1
  have hxA : ∀ t : Fin M, xA t ∈ A := fun t ↦ (eA t).2
  let ePart : ∀ t : Fin M, Fin (r - 1) ≃ {j : Fin r // j ∈ Finset.univ.erase (xA t).1} :=
    fun t ↦ (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin])).symm
  have hpart_ne : ∀ (t : Fin M) (a : Fin (r - 1)), (ePart t a).1 ≠ (xA t).1 := fun t a ↦
    (Finset.mem_erase.mp (ePart t a).2).1
  let dA : Fin M → ℕ := fun t ↦
    R.crossDegree (multipartitePart r n (ePart t ⟨0, by omega⟩).1) (xA t)
  have hdA_eq : ∀ (t : Fin M) (j : Fin r), j ≠ (xA t).1 →
      R.crossDegree (multipartitePart r n j) (xA t) = dA t := fun t j hj ↦
    hR_divA (xA t) (hxA t) j (ePart t ⟨0, by omega⟩).1 hj (hpart_ne t ⟨0, by omega⟩)
  let eVert : ∀ (t : Fin M) (a : Fin (r - 1)),
      Fin (dA t) ≃ {w // w ∈ R.crossNeighbors (multipartitePart r n (ePart t a).1) (xA t)} :=
    fun t a ↦ (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, ← crossDegree_def]
      exact hdA_eq t (ePart t a).1 (hpart_ne t a))).symm
  let eV : ∀ (t : Fin M), Fin (r - 1) → Fin (dA t) → Fin r × Fin n :=
    fun t a p ↦ (eVert t a p).1
  have heV_mem : ∀ t a p,
      eV t a p ∈ R.crossNeighbors (multipartitePart r n (ePart t a).1) (xA t) :=
    fun t a p ↦ (eVert t a p).2
  have heV_inj : ∀ t a, Function.Injective (eV t a) := fun t a p₁ p₂ h ↦
    (eVert t a).injective (Subtype.ext h)
  have heV_surj : ∀ t a w,
      w ∈ R.crossNeighbors (multipartitePart r n (ePart t a).1) (xA t) →
        ∃ p, eV t a p = w := fun t a w hw ↦ ⟨(eVert t a).symm ⟨w, hw⟩, by simp [eV]⟩
  let ι := ((Fin r × Fin n) × (Fin r × Fin n) × Fin r) ⊕ ((Fin r × Fin n) × Fin r)
  let J1 : Finset ((Fin r × Fin n) × (Fin r × Fin n) × Fin r) :=
    (A ×ˢ (B ×ˢ (Finset.univ : Finset (Fin r)))).filter fun ⟨x', v, c⟩ ↦
      R.Adj x' v ∧ c ≠ x'.1 ∧ c ≠ v.1
  let J3 : Finset ((Fin r × Fin n) × Fin r) :=
    if C.Nonempty then
      (B ×ˢ (Finset.univ : Finset (Fin r))).filter fun ⟨v, c⟩ ↦ c ≠ v.1
    else ∅
  let J : Finset ι :=
    J1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ J3.map ⟨Sum.inr, Sum.inr_injective⟩
  let S := SimpleGraph (Fin r × Fin n) × ℕ
  let Φ : ι → S → ℝ := fun j s ↦ match j with
    | Sum.inl (x', v, c) =>
        ((s.1.crossNeighbors (R.crossNeighbors (multipartitePart r n c) x') v).card : ℝ)
    | Sum.inr (v, c) =>
        ((s.1.crossNeighbors (C ∩ multipartitePart r n c) v).card : ℝ)
  let Bmon : ι → ℝ := fun j ↦ match j with
    | Sum.inl _ => B_1
    | Sum.inr _ => B_3
  let qmon : ι → Fin M → ℝ := fun j t ↦ match j with
    | Sum.inl (x', v, c) =>
        if xA t = x' then 1
        else if R.Adj (xA t) v ∧ c ≠ (xA t).1 then (codeg_max : ℝ) / (T : ℝ)
        else 0
    | Sum.inr (v, c) =>
        if R.Adj (xA t) v ∧ c ≠ (xA t).1 then (Δ_C : ℝ) / (T : ℝ) else 0
  have hT_rpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hgood_fac : ∀ (t : Fin M) (H : SimpleGraph (Fin r × Fin n)),
      (∀ j ∈ J, Φ j (H, 0) < Bmon j) →
      ∃ π : Fin T → Fin (r - 1) → Equiv.Perm (Fin (dA t)),
        (∀ k, liftedFactor (eV t) (π k) ≤ G' \ H) ∧
        (∀ k₁ k₂, k₁ ≠ k₂ →
          Disjoint (factorGraph (π k₁)) (factorGraph (π k₂))) := by
    intro t H hgood
    let L_G : SimpleGraph (Fin (r - 1) × Fin (dA t)) :=
      { Adj := fun p q ↦ p.1 ≠ q.1 ∧ (G' \ H).Adj (eV t p.1 p.2) (eV t q.1 q.2)
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
    have hd_ge : N_fac ≤ dA t :=
      hd_lo_N.trans
        (hd_lo (xA t) (hxA t) (ePart t ⟨0, by omega⟩).1 (hpart_ne t ⟨0, by omega⟩))
    have hd_lo_t : d_lo ≤ dA t :=
      hd_lo (xA t) (hxA t) (ePart t ⟨0, by omega⟩).1 (hpart_ne t ⟨0, by omega⟩)
    have hT_dt : (T : ℝ) ≤ (α / 2) * (dA t : ℝ) := hT_le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd_lo_t) (by positivity))
    have hmin_L : (1 - 1 / (((r - 1) + 1 : ℕ) : ℝ) + α) * (dA t : ℝ) ≤
        (L_G.multipartiteMinDegree (multipartitePart (r - 1) (dA t)) : ℝ) := by
      have hr_eq : ((r - 1) + 1 : ℕ) = r := by omega
      rw [hr_eq]
      have hmin_nat : ∀ (a b : Fin (r - 1)), a ≠ b →
          ∀ u ∈ multipartitePart (r - 1) (dA t) a,
            (1 - 1 / (r : ℝ) + α) * (dA t : ℝ) ≤
              (L_G.crossDegree (multipartitePart (r - 1) (dA t) b) u : ℝ) := by
        intro a b hab ⟨a', p⟩ hu
        rcases (mem_multipartitePart_iff.mp hu).symm with rfl
        let v := eV t a p
        let c := (ePart t b).1
        have hv_cn : v ∈ R.crossNeighbors (multipartitePart r n (ePart t a).1) (xA t) :=
          heV_mem t a p
        have hRxv : R.Adj (xA t) v := ((mem_crossNeighbors_iff _ _ _ _).mp hv_cn).2
        have hvB : v ∈ B := by
          rcases hR_bip (xA t) v hRxv with ⟨_, h⟩ | ⟨hxB, _⟩
          · exact h
          · exact ((Finset.mem_sdiff.mp (hxA t)).2 hxB).elim
        have hcx : c ≠ (xA t).1 := hpart_ne t b
        have hcv : c ≠ v.1 := by
          rw [mem_multipartitePart_iff.mp ((mem_crossNeighbors_iff _ _ _ _).mp hv_cn).1]
          exact fun h ↦ hab ((ePart t).injective (Subtype.ext h.symm))
        have hj1 : Sum.inl (xA t, v, c) ∈ J := Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨(xA t, v, c), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨hxA t, Finset.mem_product.mpr ⟨hvB, Finset.mem_univ _⟩⟩,
              hRxv, hcx, hcv⟩, rfl⟩)
        have hΦlt : ((H.crossNeighbors (R.crossNeighbors (multipartitePart r n c) (xA t))
            v).card : ℝ) < B_1 := hgood _ hj1
        have hbase := hG_link (xA t) (hxA t) v hvB hRxv c hcx hcv
        rw [hdA_eq t c hcx] at hbase
        have hcard_eq : (L_G.crossNeighbors (multipartitePart (r - 1) (dA t) b) (a, p)).card =
            ((G' \ H).crossNeighbors (R.crossNeighbors (multipartitePart r n c) (xA t))
              v).card := by
          refine Finset.card_bij (fun q _ ↦ eV t b q.2) ?_ ?_ ?_
          · rintro ⟨b', q⟩ hq
            rcases (mem_crossNeighbors_iff _ _ _ _).mp hq with ⟨hqP, hne', hadj⟩
            rcases (mem_multipartitePart_iff.mp hqP).symm with rfl
            exact (mem_crossNeighbors_iff _ _ _ _).mpr ⟨heV_mem t b q, hadj⟩
          · rintro ⟨b₁, q₁⟩ h1 ⟨b₂, q₂⟩ h2 heq
            rcases (mem_multipartitePart_iff.mp
              ((mem_crossNeighbors_iff _ _ _ _).mp h1).1).symm with rfl
            rcases (mem_multipartitePart_iff.mp
              ((mem_crossNeighbors_iff _ _ _ _).mp h2).1).symm with rfl
            exact Prod.ext rfl (heV_inj t b heq)
          · intro w hw
            rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwN, hadj⟩
            rcases heV_surj t b w hwN with ⟨q, hq⟩
            refine ⟨(b, q), (mem_crossNeighbors_iff _ _ _ _).mpr
              ⟨mem_multipartitePart_iff.mpr rfl, hab, hq.symm ▸ hadj⟩, hq⟩
        have hdiff_le : (G'.crossNeighbors (R.crossNeighbors (multipartitePart r n c) (xA t))
            v).card ≤
            ((G' \ H).crossNeighbors (R.crossNeighbors (multipartitePart r n c) (xA t)) v).card +
            (H.crossNeighbors (R.crossNeighbors (multipartitePart r n c) (xA t)) v).card := by
          have hsub : G'.crossNeighbors (R.crossNeighbors (multipartitePart r n c) (xA t)) v ⊆
              (G' \ H).crossNeighbors (R.crossNeighbors (multipartitePart r n c) (xA t)) v ∪
              H.crossNeighbors (R.crossNeighbors (multipartitePart r n c) (xA t)) v := by
            intro w hw
            rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwN, hG'⟩
            by_cases hH : H.Adj v w
            · exact Finset.mem_union_right _ ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨hwN, hH⟩)
            · exact Finset.mem_union_left _
                ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨hwN, hG', hH⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hdiffR : ((G'.crossNeighbors (R.crossNeighbors (multipartitePart r n c) (xA t))
            v).card : ℝ) ≤
            ((L_G.crossNeighbors (multipartitePart (r - 1) (dA t) b) (a, p)).card : ℝ) +
            ((H.crossNeighbors (R.crossNeighbors (multipartitePart r n c) (xA t))
              v).card : ℝ) := by
          rw [hcard_eq]; exact_mod_cast hdiff_le
        rw [crossDegree_def]
        linarith only [hbase, hΦlt, hdiffR]
      have hd_pos : 1 ≤ dA t := by
        have h1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
        by_contra h0; push Not at h0
        have hd0 : dA t = 0 := by omega
        rw [hd0, Nat.cast_zero, mul_zero] at hT_dt
        linarith only [h1, hT_dt]
      exact real_le_multipartiteMinDegree_factor (by omega) hd_pos L_G hmin_nat
    obtain ⟨π, hπ_fac, hπ_disj⟩ := hfac hd_ge L_G hmin_L T hT_dt
    refine ⟨π, fun k u v huv ↦ ?_, hπ_disj⟩
    rcases huv with ⟨_, a, b, q, hab, rfl, rfl⟩
    exact (hπ_fac k q a b hab).2
  let step : Fin M → S → Finset S := fun t s ↦
    if hg : ∀ j ∈ J, Φ j (s.1, 0) < Bmon j then
      let π := (hgood_fac t s.1 hg).choose
      Finset.univ.image fun k : Fin T ↦ (s.1 ⊔ liftedFactor (eV t) (π k), k.1)
    else {s}
  have hne_step : ∀ t s, (step t s).Nonempty := fun t s ↦ by
    dsimp only [step]
    split_ifs with hg
    · exact Finset.Nonempty.image ⟨⟨0, hT_pos⟩, Finset.mem_univ _⟩ _
    · exact Finset.singleton_nonempty s
  have hΦ_fst : ∀ j (H : SimpleGraph (Fin r × Fin n)) (a b : ℕ),
      Φ j (H, a) = Φ j (H, b) := by
    intro j H a b; cases j <;> rfl
  have hinit : ∀ j ∈ J, Φ j (⊥, 0) = 0 := by
    intro j _
    rcases j with ⟨x', v, c⟩ | ⟨v, c⟩ <;>
    · dsimp only [Φ]
      rw [crossNeighbors_bot_eq_empty, Finset.card_empty, Nat.cast_zero]
  have hstep_bounds :
      (∀ j ∈ J, ∀ (t : Fin M) (s : S), ∀ s' ∈ step t s, 0 ≤ Φ j s' - Φ j s) ∧
      (∀ j ∈ J, ∀ (t : Fin M) (s : S), ∀ s' ∈ step t s, Φ j s' - Φ j s ≤ 1) ∧
      (∀ j ∈ J, ∀ (t : Fin M) (s : S),
        (∑ s' ∈ step t s, (Φ j s' - Φ j s)) ≤ ((step t s).card : ℝ) * qmon j t) := by
    have hq_nn : ∀ j t, 0 ≤ qmon j t := fun j t ↦ by
      rcases j with ⟨x', v, c⟩ | ⟨v, c⟩ <;> dsimp only [qmon] <;> split_ifs <;> positivity
    have hall : ∀ j ∈ J, ∀ (t : Fin M) (s : S),
        (∀ s' ∈ step t s, 0 ≤ Φ j s' - Φ j s ∧ Φ j s' - Φ j s ≤ 1) ∧
        (∑ s' ∈ step t s, (Φ j s' - Φ j s)) ≤ ((step t s).card : ℝ) * qmon j t := by
      intro j hj t s
      dsimp only [step]
      split_ifs with hg
      · let π := (hgood_fac t s.1 hg).choose
        have hπ_le : ∀ k, liftedFactor (eV t) (π k) ≤ G' \ s.1 :=
          (hgood_fac t s.1 hg).choose_spec.1
        have hπ_disj : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (factorGraph (π k₁)) (factorGraph (π k₂)) :=
          (hgood_fac t s.1 hg).choose_spec.2
        have hdisjH : ∀ k, Disjoint (liftedFactor (eV t) (π k)) s.1 := fun k ↦
          disjoint_iff_not_adj.mpr fun u v ⟨h1, h2⟩ ↦ (hπ_le k h1).2 h2
        let f : Fin T → S := fun k ↦ (s.1 ⊔ liftedFactor (eV t) (π k), k.1)
        have hfinj : Function.Injective f := fun k₁ k₂ h ↦ Fin.ext (congrArg Prod.snd h)
        have hcard_im : (Finset.univ.image f).card = T := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
        rcases j with ⟨x', v, c⟩ | ⟨v, c⟩
        · have hj1 : (x', v, c) ∈ J1 := by
            rcases Finset.mem_union.mp hj with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨y, hy, hyEq⟩
              exact Sum.inl.inj hyEq ▸ hy
            · rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩; exact (Sum.inr_ne_inl hEq).elim
          have hmem1 := Finset.mem_filter.mp hj1
          have hx'A : x' ∈ A := (Finset.mem_product.mp hmem1.1).1
          have hcx' : c ≠ x'.1 := hmem1.2.2.1
          have hcv : c ≠ v.1 := hmem1.2.2.2
          have hSsub : R.crossNeighbors (multipartitePart r n c) x' ⊆ multipartitePart r n c :=
            fun w hw ↦ ((mem_crossNeighbors_iff _ _ _ _).mp hw).1
          have hcn := liftedFactor_crossNeighbors_step R s.1 (Classical.decRel _) (xA t) (ePart t)
            (eV t) (heV_mem t) (heV_inj t) (heV_surj t) π hdisjH hπ_disj v c
            (R.crossNeighbors (multipartitePart r n c) x') hSsub (fun _ ↦ Classical.decRel _)
          constructor
          · intro s' hs'
            rcases Finset.mem_image.mp hs' with ⟨k, _, rfl⟩
            have hbd := hcn.1 k
            dsimp only [Φ, f]
            have h1 : ((@SimpleGraph.crossNeighbors _ s.1 (Classical.decRel _)
                (R.crossNeighbors (multipartitePart r n c) x') v).card : ℝ) ≤
                ((@SimpleGraph.crossNeighbors _ (s.1 ⊔ liftedFactor (eV t) (π k))
                  (Classical.decRel _) (R.crossNeighbors (multipartitePart r n c) x') v).card :
                  ℝ) := by exact_mod_cast hbd.1
            have h2 : ((@SimpleGraph.crossNeighbors _ (s.1 ⊔ liftedFactor (eV t) (π k))
                (Classical.decRel _) (R.crossNeighbors (multipartitePart r n c) x') v).card : ℝ) ≤
                ((@SimpleGraph.crossNeighbors _ s.1 (Classical.decRel _)
                  (R.crossNeighbors (multipartitePart r n c) x') v).card : ℝ) + 1 := by
              exact_mod_cast hbd.2
            exact ⟨by linarith only [h1], by linarith only [h2]⟩
          · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hfinj h), hcard_im]
            dsimp only [qmon, Φ, f]
            split_ifs with heq hcond
            · calc ∑ k : Fin T,
                    (((@SimpleGraph.crossNeighbors _ (s.1 ⊔ liftedFactor (eV t) (π k))
                      (Classical.decRel _) (R.crossNeighbors (multipartitePart r n c) x') v).card :
                      ℝ) -
                    ((@SimpleGraph.crossNeighbors _ s.1 (Classical.decRel _)
                      (R.crossNeighbors (multipartitePart r n c) x') v).card : ℝ))
                  ≤ ∑ _k : Fin T, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
                    have h2 : ((@SimpleGraph.crossNeighbors _ (s.1 ⊔ liftedFactor (eV t) (π k))
                        (Classical.decRel _)
                        (R.crossNeighbors (multipartitePart r n c) x') v).card : ℝ) ≤
                        ((@SimpleGraph.crossNeighbors _ s.1 (Classical.decRel _)
                          (R.crossNeighbors (multipartitePart r n c) x') v).card : ℝ) + 1 := by
                      exact_mod_cast (hcn.1 k).2
                    linarith only [h2]
                _ = (T : ℝ) * 1 := by simp
            · have hsum_le := hcn.2.2
              have hcd : (R.crossNeighbors (multipartitePart r n c) x' ∩
                  R.crossNeighbors (multipartitePart r n c) (xA t)).card ≤ codeg_max := by
                rw [Finset.inter_comm]
                exact hR_codeg (xA t) (hxA t) x' hx'A heq c hcond.2 hcx'
              have hcdR : ((R.crossNeighbors (multipartitePart r n c) x' ∩
                  R.crossNeighbors (multipartitePart r n c) (xA t)).card : ℝ) ≤
                  (codeg_max : ℝ) := by exact_mod_cast hcd
              have hmul : (T : ℝ) * ((codeg_max : ℝ) / (T : ℝ)) = (codeg_max : ℝ) :=
                mul_div_cancel₀ _ hT_rpos.ne'
              linarith only [hsum_le, hcdR, hmul]
            · have hnot : ¬ (R.Adj (xA t) v ∧ c ≠ (xA t).1 ∧ c ≠ v.1) := fun h ↦
                hcond ⟨h.1, h.2.1⟩
              have h0 : ∀ k : Fin T,
                  (((@SimpleGraph.crossNeighbors _ (s.1 ⊔ liftedFactor (eV t) (π k))
                    (Classical.decRel _)
                    (R.crossNeighbors (multipartitePart r n c) x') v).card : ℝ) -
                  ((@SimpleGraph.crossNeighbors _ s.1 (Classical.decRel _)
                    (R.crossNeighbors (multipartitePart r n c) x') v).card : ℝ)) = 0 :=
                fun k ↦ by
                rw [hcn.2.1 k hnot, sub_self]
              simp_rw [h0, Finset.sum_const_zero, mul_zero, le_refl]
        · have hj3 : (v, c) ∈ J3 := by
            rcases Finset.mem_union.mp hj with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨_, _, hEq⟩; exact (Sum.inl_ne_inr hEq).elim
            · rcases Finset.mem_map.mp h2 with ⟨y, hy, hyEq⟩
              exact Sum.inr.inj hyEq ▸ hy
          have hcv : c ≠ v.1 := by
            dsimp only [J3] at hj3
            split_ifs at hj3 with hCne
            · exact (Finset.mem_filter.mp hj3).2
            · exact (Finset.notMem_empty _ hj3).elim
          have hcn := liftedFactor_crossNeighbors_step R s.1 (Classical.decRel _) (xA t) (ePart t)
            (eV t) (heV_mem t) (heV_inj t) (heV_surj t) π hdisjH hπ_disj v c
            (C ∩ multipartitePart r n c) Finset.inter_subset_right (fun _ ↦ Classical.decRel _)
          constructor
          · intro s' hs'
            rcases Finset.mem_image.mp hs' with ⟨k, _, rfl⟩
            have hbd := hcn.1 k
            dsimp only [Φ, f]
            have h1 : ((@SimpleGraph.crossNeighbors _ s.1 (Classical.decRel _)
                (C ∩ multipartitePart r n c) v).card : ℝ) ≤
                ((@SimpleGraph.crossNeighbors _ (s.1 ⊔ liftedFactor (eV t) (π k))
                  (Classical.decRel _) (C ∩ multipartitePart r n c) v).card : ℝ) := by
              exact_mod_cast hbd.1
            have h2 : ((@SimpleGraph.crossNeighbors _ (s.1 ⊔ liftedFactor (eV t) (π k))
                (Classical.decRel _) (C ∩ multipartitePart r n c) v).card : ℝ) ≤
                ((@SimpleGraph.crossNeighbors _ s.1 (Classical.decRel _)
                  (C ∩ multipartitePart r n c) v).card : ℝ) + 1 := by
              exact_mod_cast hbd.2
            exact ⟨by linarith only [h1], by linarith only [h2]⟩
          · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hfinj h), hcard_im]
            dsimp only [qmon, Φ, f]
            split_ifs with hcond
            · have hsum_le := hcn.2.2
              have hsub_C : (C ∩ multipartitePart r n c) ∩
                  R.crossNeighbors (multipartitePart r n c) (xA t) ⊆
                  R.crossNeighbors (C ∩ multipartitePart r n c) (xA t) := fun w hw ↦ by
                rcases Finset.mem_inter.mp hw with ⟨hwCP, hwR⟩
                exact (mem_crossNeighbors_iff _ _ _ _).mpr
                  ⟨hwCP, ((mem_crossNeighbors_iff _ _ _ _).mp hwR).2⟩
              have hcd : ((C ∩ multipartitePart r n c) ∩
                  R.crossNeighbors (multipartitePart r n c) (xA t)).card ≤ Δ_C :=
                (Finset.card_le_card hsub_C).trans (hR_C (xA t) (hxA t) c hcond.2)
              have hcdR : (((C ∩ multipartitePart r n c) ∩
                  R.crossNeighbors (multipartitePart r n c) (xA t)).card : ℝ) ≤
                  (Δ_C : ℝ) := by
                exact_mod_cast hcd
              have hmul : (T : ℝ) * ((Δ_C : ℝ) / (T : ℝ)) = (Δ_C : ℝ) :=
                mul_div_cancel₀ _ hT_rpos.ne'
              linarith only [hsum_le, hcdR, hmul]
            · have hnot : ¬ (R.Adj (xA t) v ∧ c ≠ (xA t).1 ∧ c ≠ v.1) := fun h ↦
                hcond ⟨h.1, h.2.1⟩
              have h0 : ∀ k : Fin T,
                  (((@SimpleGraph.crossNeighbors _ (s.1 ⊔ liftedFactor (eV t) (π k))
                    (Classical.decRel _) (C ∩ multipartitePart r n c) v).card : ℝ) -
                  ((@SimpleGraph.crossNeighbors _ s.1 (Classical.decRel _)
                    (C ∩ multipartitePart r n c) v).card : ℝ)) = 0 :=
                fun k ↦ by
                rw [hcn.2.1 k hnot, sub_self]
              simp_rw [h0, Finset.sum_const_zero, mul_zero, le_refl]
      · refine ⟨fun s' hs' ↦ ?_, ?_⟩
        · rcases Finset.mem_singleton.mp hs' with rfl; simp
        · simp [hq_nn j t]
    exact ⟨fun j hj t s s' hs' ↦ (hall j hj t s).1 s' hs' |>.1,
      fun j hj t s s' hs' ↦ (hall j hj t s).1 s' hs' |>.2,
      fun j hj t s ↦ (hall j hj t s).2⟩
  have hcard_adj_v : ∀ v ∈ B, (Finset.univ.filter fun t : Fin M ↦ R.Adj (xA t) v).card ≤
      (r - 1) * Δ_B := fun v hvB ↦ by
    let Nv := (Finset.univ.erase v.1).biUnion fun a ↦ R.crossNeighbors (multipartitePart r n a) v
    have hcardNv : Nv.card ≤ (r - 1) * Δ_B := by
      calc Nv.card
          ≤ ∑ a ∈ Finset.univ.erase v.1,
              (R.crossNeighbors (multipartitePart r n a) v).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ Finset.univ.erase v.1, Δ_B := Finset.sum_le_sum fun a ha ↦ by
            rw [← crossDegree_def]; exact hR_degB v hvB a (Finset.mem_erase.mp ha).1
        _ = (r - 1) * Δ_B := by
            simp [Finset.card_erase_of_mem, Fintype.card_fin]
    have hmap : (Finset.univ.filter fun t : Fin M ↦ R.Adj (xA t) v).card ≤ Nv.card :=
      Finset.card_le_card_of_injOn xA
        (fun t ht ↦ by
          have hRt : R.Adj (xA t) v := (Finset.mem_filter.mp ht).2
          exact Finset.mem_biUnion.mpr ⟨(xA t).1,
            Finset.mem_erase.mpr ⟨hR_mp (xA t) v hRt, Finset.mem_univ _⟩,
            (mem_crossNeighbors_iff _ _ _ _).mpr
              ⟨mem_multipartitePart_iff.mpr rfl, hRt.symm⟩⟩)
        (fun t₁ _ t₂ _ h ↦ eA.injective (Subtype.ext h))
    exact hmap.trans hcardNv
  have hpot : ∑ j ∈ J,
      Real.exp ((Real.exp 1 - 1) * (∑ t : Fin M, qmon j t) - 1 * Bmon j) < 1 := by
    have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)]
    have he2 : Real.exp 1 - 1 ≤ 2 := exp_one_sub_one_le_two
    have hdisjJ : Disjoint (J1.map ⟨Sum.inl, Sum.inl_injective⟩)
        (J3.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
      exact Sum.inr_ne_inl h
    rw [Finset.sum_union hdisjJ, Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Bmon]
    have hsum1 : ∑ y ∈ J1,
        Real.exp ((Real.exp 1 - 1) * (∑ t : Fin M, qmon (Sum.inl y) t) - 1 * B_1) < 1 / 2 := by
      have hcardJ1 : (J1.card : ℝ) ≤ (r : ℝ) ^ 3 * (n : ℝ) ^ 2 := by
        have hsub : J1.card ≤ A.card * (B.card * r) := by
          have hle := Finset.card_filter_le (A ×ˢ (B ×ˢ (Finset.univ : Finset (Fin r))))
            (fun ⟨x', v, c⟩ ↦ R.Adj x' v ∧ c ≠ x'.1 ∧ c ≠ v.1)
          simpa [Finset.card_product, Fintype.card_fin] using hle
        have hA_le : A.card ≤ r * n := by
          calc A.card ≤ (Finset.univ : Finset (Fin r × Fin n)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = r * n := by simp [Fintype.card_prod, Fintype.card_fin]
        have hB_le : B.card ≤ r * n := by
          calc B.card ≤ (Finset.univ : Finset (Fin r × Fin n)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = r * n := by simp [Fintype.card_prod, Fintype.card_fin]
        have hnat : J1.card ≤ r ^ 3 * n ^ 2 := by
          calc J1.card ≤ A.card * (B.card * r) := hsub
            _ ≤ (r * n) * ((r * n) * r) :=
                Nat.mul_le_mul hA_le (Nat.mul_le_mul_right r hB_le)
            _ = r ^ 3 * n ^ 2 := by ring
        exact_mod_cast hnat
      have hterm1 : ∀ y ∈ J1,
          Real.exp ((Real.exp 1 - 1) * (∑ t : Fin M, qmon (Sum.inl y) t) - 1 * B_1) ≤
          Real.exp (2 * (1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ)) -
            B_1) := by
        rintro ⟨x', v, c⟩ hy
        have hvB : v ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hy).1).2).1
        have hqsum : ∑ t : Fin M, qmon (Sum.inl (x', v, c)) t ≤
            1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ) := by
          have hpt : ∀ t : Fin M, qmon (Sum.inl (x', v, c)) t ≤
              (if xA t = x' then (1 : ℝ) else 0) +
              (if R.Adj (xA t) v then (codeg_max : ℝ) / (T : ℝ) else 0) := fun t ↦ by
            have hnn : 0 ≤ (codeg_max : ℝ) / (T : ℝ) := by positivity
            dsimp only [qmon]
            split_ifs <;> first | linarith | tauto
          calc ∑ t : Fin M, qmon (Sum.inl (x', v, c)) t
              ≤ ∑ t : Fin M, ((if xA t = x' then (1 : ℝ) else 0) +
                  (if R.Adj (xA t) v then (codeg_max : ℝ) / (T : ℝ) else 0)) :=
                Finset.sum_le_sum fun t _ ↦ hpt t
            _ = ((Finset.univ.filter fun t : Fin M ↦ xA t = x').card : ℝ) +
                ((Finset.univ.filter fun t : Fin M ↦ R.Adj (xA t) v).card : ℝ) *
                  ((codeg_max : ℝ) / (T : ℝ)) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 + (((r - 1) * Δ_B : ℕ) : ℝ) * ((codeg_max : ℝ) / (T : ℝ)) := by
                have h1 : (Finset.univ.filter fun t : Fin M ↦ xA t = x').card ≤ 1 :=
                  Finset.card_le_one.mpr fun t₁ h1 t₂ h2 ↦
                    eA.injective (Subtype.ext
                      ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
                have h1R : ((Finset.univ.filter fun t : Fin M ↦ xA t = x').card : ℝ) ≤ 1 := by
                  exact_mod_cast h1
                have h2R : ((Finset.univ.filter fun t : Fin M ↦ R.Adj (xA t) v).card : ℝ) ≤
                    (((r - 1) * Δ_B : ℕ) : ℝ) := by exact_mod_cast hcard_adj_v v hvB
                have hmul := mul_le_mul_of_nonneg_right h2R (by positivity :
                  0 ≤ (codeg_max : ℝ) / (T : ℝ))
                linarith only [h1R, hmul]
            _ = 1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (codeg_max : ℝ) / (T : ℝ) := by
                push_cast; ring
        have hqnn : 0 ≤ ∑ t : Fin M, qmon (Sum.inl (x', v, c)) t :=
          Finset.sum_nonneg fun t _ ↦ by dsimp only [qmon]; split_ifs <;> positivity
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul he2 hqsum hqnn (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [hmul]
      calc ∑ y ∈ J1,
            Real.exp ((Real.exp 1 - 1) * (∑ t : Fin M, qmon (Sum.inl y) t) - 1 * B_1)
          ≤ ∑ _y ∈ J1, Real.exp
              (2 * (1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) *
                (codeg_max : ℝ) / (T : ℝ)) - B_1) :=
            Finset.sum_le_sum hterm1
        _ = (J1.card : ℝ) * Real.exp
              (2 * (1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) *
                (codeg_max : ℝ) / (T : ℝ)) - B_1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((r : ℝ) ^ 3 * (n : ℝ) ^ 2) * Real.exp
              (2 * (1 + ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) *
                (codeg_max : ℝ) / (T : ℝ)) - B_1) :=
            mul_le_mul_of_nonneg_right hcardJ1 (Real.exp_nonneg _)
        _ < 1 / 2 := hpot1
    have hsum3 : ∑ y ∈ J3,
        Real.exp ((Real.exp 1 - 1) * (∑ t : Fin M, qmon (Sum.inr y) t) - 1 * B_3) < 1 / 2 := by
      by_cases hCne : C.Nonempty
      · have hcardJ3 : (J3.card : ℝ) ≤ (r : ℝ) ^ 2 * (n : ℝ) := by
          have hsub : J3.card ≤ B.card * r := by
            dsimp only [J3]
            simp only [hCne, ↓reduceIte]
            have hle := Finset.card_filter_le (B ×ˢ (Finset.univ : Finset (Fin r)))
              (fun ⟨v, c⟩ ↦ c ≠ v.1)
            simpa [Finset.card_product, Fintype.card_fin] using hle
          have hB_le : B.card ≤ r * n := by
            calc B.card ≤ (Finset.univ : Finset (Fin r × Fin n)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = r * n := by simp [Fintype.card_prod, Fintype.card_fin]
          have hnat : J3.card ≤ r ^ 2 * n := by
            calc J3.card ≤ B.card * r := hsub
              _ ≤ (r * n) * r := Nat.mul_le_mul_right r hB_le
              _ = r ^ 2 * n := by ring
          exact_mod_cast hnat
        have hterm3 : ∀ y ∈ J3,
            Real.exp ((Real.exp 1 - 1) * (∑ t : Fin M, qmon (Sum.inr y) t) - 1 * B_3) ≤
            Real.exp (2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) *
              (Δ_C : ℝ) / (T : ℝ)) - B_3) := by
          rintro ⟨v, c⟩ hy
          have hvB : v ∈ B := by
            dsimp only [J3] at hy
            simp only [hCne, ↓reduceIte] at hy
            exact (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).1
          have hqsum : ∑ t : Fin M, qmon (Sum.inr (v, c)) t ≤
              ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_C : ℝ) / (T : ℝ) := by
            have hpt : ∀ t : Fin M, qmon (Sum.inr (v, c)) t ≤
                if R.Adj (xA t) v then (Δ_C : ℝ) / (T : ℝ) else 0 := fun t ↦ by
              have hnn : 0 ≤ (Δ_C : ℝ) / (T : ℝ) := by positivity
              dsimp only [qmon]; split_ifs <;> first | linarith | tauto
            calc ∑ t : Fin M, qmon (Sum.inr (v, c)) t
                ≤ ∑ t : Fin M, (if R.Adj (xA t) v then (Δ_C : ℝ) / (T : ℝ) else 0) :=
                  Finset.sum_le_sum fun t _ ↦ hpt t
              _ = ((Finset.univ.filter fun t : Fin M ↦ R.Adj (xA t) v).card : ℝ) *
                    ((Δ_C : ℝ) / (T : ℝ)) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              _ ≤ (((r - 1) * Δ_B : ℕ) : ℝ) * ((Δ_C : ℝ) / (T : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_adj_v v hvB) (by positivity)
              _ = ((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_C : ℝ) / (T : ℝ) := by
                  push_cast; ring
          have hqnn : 0 ≤ ∑ t : Fin M, qmon (Sum.inr (v, c)) t :=
            Finset.sum_nonneg fun t _ ↦ by dsimp only [qmon]; split_ifs <;> positivity
          refine Real.exp_le_exp.mpr ?_
          have hmul := mul_le_mul he2 hqsum hqnn (by norm_num : (0 : ℝ) ≤ 2)
          linarith only [hmul]
        calc ∑ y ∈ J3,
              Real.exp ((Real.exp 1 - 1) * (∑ t : Fin M, qmon (Sum.inr y) t) - 1 * B_3)
            ≤ ∑ _y ∈ J3, Real.exp
                (2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_C : ℝ) / (T : ℝ)) - B_3) :=
              Finset.sum_le_sum hterm3
          _ = (J3.card : ℝ) * Real.exp
                (2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_C : ℝ) / (T : ℝ)) - B_3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((r : ℝ) ^ 2 * (n : ℝ)) * Real.exp
                (2 * (((r - 1 : ℕ) : ℝ) * (Δ_B : ℝ) * (Δ_C : ℝ) / (T : ℝ)) - B_3) :=
              mul_le_mul_of_nonneg_right hcardJ3 (Real.exp_nonneg _)
          _ < 1 / 2 := hpot3 hCne
      · have hJ3_empty : J3 = ∅ := by dsimp only [J3]; simp only [hCne, ↓reduceIte]
        rw [hJ3_empty, Finset.sum_empty]; norm_num
    linarith only [hsum1, hsum3]
  obtain ⟨path, hpath0, hpath_step, hpath_good⟩ :=
    exists_adaptive_path_of_mgf M (⊥, 0) step hne_step J Φ qmon Bmon
      (zero_lt_one : (0 : ℝ) < 1) hinit hstep_bounds.1 hstep_bounds.2.1 hstep_bounds.2.2 hpot
  have hstep_fac : ∀ t : Fin M, ∃ π : Fin (r - 1) → Equiv.Perm (Fin (dA t)),
      liftedFactor (eV t) π ≤ G' \ (path t.castSucc).1 ∧
      (path t.succ).1 = (path t.castSucc).1 ⊔ liftedFactor (eV t) π := fun t ↦ by
    have hg : ∀ j ∈ J, Φ j ((path t.castSucc).1, 0) < Bmon j := fun j hj ↦ by
      rw [hΦ_fst j (path t.castSucc).1 0 (path t.castSucc).2]
      exact hpath_good j hj t.castSucc
    have hs := hpath_step t
    dsimp only [step] at hs
    split_ifs at hs
    rcases Finset.mem_image.mp hs with ⟨k, _, hkEq⟩
    exact ⟨(hgood_fac t (path t.castSucc).1 hg).choose k,
      (hgood_fac t (path t.castSucc).1 hg).choose_spec.1 k,
      (congrArg Prod.fst hkEq).symm⟩
  choose π_path hπ_le hπ_upd using hstep_fac
  have hpath_eq : ∀ k : ℕ, (hk : k ≤ M) →
      (path ⟨k, Nat.lt_succ_of_le hk⟩).1 =
        (Finset.univ.filter fun t : Fin M ↦ t.1 < k).sup fun t ↦
          liftedFactor (eV t) (π_path t) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le M)⟩ : Fin (M + 1)) = 0 := rfl
      rw [h0, hpath0]
      have hemp : Finset.univ.filter (fun t : Fin M ↦ t.1 < 0) = ∅ := by
        ext t; simp
      rw [hemp, Finset.sup_empty]
    | succ k ih =>
      intro hk
      let t₀ : Fin M := ⟨k, by omega⟩
      have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (M + 1)) = t₀.succ := rfl
      have hcast : t₀.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
      rw [hsucc, hπ_upd t₀, hcast, ih (Nat.le_of_succ_le hk)]
      have hins : Finset.univ.filter (fun t : Fin M ↦ t.1 < k + 1) =
          insert t₀ (Finset.univ.filter fun t : Fin M ↦ t.1 < k) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, t₀]
        omega
      rw [hins, Finset.sup_insert, sup_comm]
  let H_fin : SimpleGraph (Fin r × Fin n) := (path (Fin.last M)).1
  have hH_fin_eq : H_fin = Finset.univ.sup fun t : Fin M ↦ liftedFactor (eV t) (π_path t) := by
    have hlast : Fin.last M = ⟨M, Nat.lt_succ_self M⟩ := rfl
    have huniv : Finset.univ.filter (fun t : Fin M ↦ t.1 < M) = Finset.univ := by
      ext t; simp
    dsimp only [H_fin]
    rw [hlast, hpath_eq M le_rfl, huniv]
  have hH_fin_le : H_fin ≤ G' := by
    rw [hH_fin_eq]
    exact Finset.sup_le fun t _ ↦ (hπ_le t).trans sdiff_le
  have hF_disj : ∀ t₁ t₂ : Fin M, t₁ ≠ t₂ →
      Disjoint (liftedFactor (eV t₁) (π_path t₁)) (liftedFactor (eV t₂) (π_path t₂)) := by
    have hlt : ∀ t₁ t₂ : Fin M, t₁.1 < t₂.1 →
        Disjoint (liftedFactor (eV t₁) (π_path t₁))
          (liftedFactor (eV t₂) (π_path t₂)) := by
      intro t₁ t₂ h12
      have hle : liftedFactor (eV t₁) (π_path t₁) ≤ (path t₂.castSucc).1 := by
        have hcast : t₂.castSucc = ⟨t₂.1, Nat.lt_succ_of_le t₂.2.le⟩ := rfl
        rw [hcast, hpath_eq t₂.1 t₂.2.le]
        exact Finset.le_sup (f := fun t ↦ liftedFactor (eV t) (π_path t))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩)
      exact (disjoint_iff_not_adj.mpr fun u v ⟨h2, h1⟩ ↦ (hπ_le t₂ h2).2 (hle h1)).symm
    intro t₁ t₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hlt t₁ t₂ h
    · exact (hlt t₂ t₁ h).symm
  have hstar_disj : ∀ t₁ t₂ : Fin M, t₁ ≠ t₂ →
      Disjoint (starSubgraph R (xA t₁)) (starSubgraph R (xA t₂)) := by
    intro t₁ t₂ hne
    rw [disjoint_iff_not_adj]
    intro u v ⟨⟨hRuv, h1⟩, ⟨_, h2⟩⟩
    have hne_x : xA t₁ ≠ xA t₂ := fun h ↦ hne (eA.injective (Subtype.ext h))
    rcases hR_bip u v hRuv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · rcases h1 with rfl | rfl
      · rcases h2 with h | rfl
        · exact hne_x h
        · exact (Finset.mem_sdiff.mp (hxA t₂)).2 hvB
      · exact (Finset.mem_sdiff.mp (hxA t₁)).2 hvB
    · rcases h1 with rfl | rfl
      · exact (Finset.mem_sdiff.mp (hxA t₁)).2 huB
      · rcases h2 with rfl | h
        · exact (Finset.mem_sdiff.mp (hxA t₂)).2 huB
        · exact hne_x h
  have hstar_F_disj : ∀ t₁ t₂ : Fin M,
      Disjoint (starSubgraph R (xA t₁)) (liftedFactor (eV t₂) (π_path t₂)) := by
    intro t₁ t₂
    rw [disjoint_iff_not_adj]
    intro u v ⟨⟨hRuv, _⟩, hFuv⟩
    have hG'uv : G_B.Adj u v := deleteInside_le G_B C ((hπ_le t₂ hFuv).1)
    have ⟨huB, hvB⟩ := hG_supp u v hG'uv
    rcases hR_bip u v hRuv with ⟨huA, _⟩ | ⟨_, hvA⟩
    · exact (Finset.mem_sdiff.mp huA).2 huB
    · exact (Finset.mem_sdiff.mp hvA).2 hvB
  have hR_eq : R = Finset.univ.sup fun t : Fin M ↦ starSubgraph R (xA t) := by
    ext u v
    rw [finsetSup_adj]
    simp only [Finset.mem_univ, true_and, starSubgraph]
    constructor
    · intro hRuv
      rcases hR_bip u v hRuv with ⟨huA, _⟩ | ⟨_, hvA⟩
      · exact ⟨eA.symm ⟨u, huA⟩, hRuv, Or.inl (by simp [xA])⟩
      · exact ⟨eA.symm ⟨v, hvA⟩, hRuv, Or.inr (by simp [xA])⟩
    · rintro ⟨_, hRuv, _⟩; exact hRuv
  let D_AB : SimpleGraph (Fin r × Fin n) := R ⊔ H_fin
  have hD_eq : D_AB = Finset.univ.sup fun t : Fin M ↦
      starSubgraph R (xA t) ⊔ liftedFactor (eV t) (π_path t) := by
    ext u v
    dsimp only [D_AB]
    rw [sup_adj]
    conv_lhs => rw [hR_eq, hH_fin_eq]
    rw [finsetSup_adj, finsetSup_adj, finsetSup_adj]
    simp only [Finset.mem_univ, true_and, sup_adj]
    exact ⟨fun h ↦ h.elim (fun ⟨t, ht⟩ ↦ ⟨t, Or.inl ht⟩) (fun ⟨t, ht⟩ ↦ ⟨t, Or.inr ht⟩),
      fun ⟨t, ht⟩ ↦ ht.elim (fun h ↦ Or.inl ⟨t, h⟩) (fun h ↦ Or.inr ⟨t, h⟩)⟩
  refine ⟨D_AB, sup_le_sup_left hH_fin_le R, le_sup_left, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD_eq]
    refine hasPureCliqueDecomp_finsetSup Finset.univ
      (fun t ↦ starSubgraph R (xA t) ⊔ liftedFactor (eV t) (π_path t))
      (fun t _ ↦ star_sup_liftedFactor_hasPureCliqueDecomp hr R hR_mp (xA t) (ePart t) (eV t)
        (heV_mem t) (heV_inj t) (heV_surj t) (π_path t)) ?_
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    exact disjoint_sup_left.mpr
      ⟨disjoint_sup_right.mpr ⟨hstar_disj t₁ t₂ hne, hstar_F_disj t₁ t₂⟩,
        disjoint_sup_right.mpr ⟨(hstar_F_disj t₂ t₁).symm, hF_disj t₁ t₂ hne⟩⟩
  · intro u huA v hvA hD
    rcases hD with hR | hH
    · rcases hR_bip u v hR with ⟨_, hvB⟩ | ⟨huB, _⟩
      · exact (Finset.mem_sdiff.mp hvA).2 hvB
      · exact (Finset.mem_sdiff.mp huA).2 huB
    · exact (Finset.mem_sdiff.mp huA).2 (hG_supp u v (deleteInside_le G_B C (hH_fin_le hH))).1
  · intro u huC v hvC hD
    rcases hD with hR | hH
    · rcases hR_bip u v hR with ⟨huA, _⟩ | ⟨_, hvA⟩
      · exact (Finset.mem_sdiff.mp huA).2 (hCB huC)
      · exact (Finset.mem_sdiff.mp hvA).2 (hCB hvC)
    · exact (hH_fin_le hH).2 ⟨huC, hvC⟩
  · intro _ v hvB c hcv
    rw [crossDegree_def]
    have hEq_cn : D_AB.crossNeighbors (B ∩ multipartitePart r n c) v =
        H_fin.crossNeighbors (B ∩ multipartitePart r n c) v := by
      ext w
      simp only [D_AB, mem_crossNeighbors_iff, sup_adj]
      constructor
      · rintro ⟨hwBP, hR | hH⟩
        · rcases hR_bip v w hR with ⟨hvA, _⟩ | ⟨_, hwA⟩
          · exact ((Finset.mem_sdiff.mp hvA).2 hvB).elim
          · exact ((Finset.mem_sdiff.mp hwA).2 (Finset.mem_inter.mp hwBP).1).elim
        · exact ⟨hwBP, hH⟩
      · rintro ⟨hwBP, hH⟩; exact ⟨hwBP, Or.inr hH⟩
    rw [hEq_cn]
    have hstep_B : ∀ k : ℕ, (hk : k ≤ M) →
        (@SimpleGraph.crossNeighbors _ (path ⟨k, Nat.lt_succ_of_le hk⟩).1 (Classical.decRel _)
          (B ∩ multipartitePart r n c) v).card ≤
          (Finset.univ.filter fun t : Fin M ↦ t.1 < k ∧ R.Adj (xA t) v).card := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le M)⟩ : Fin (M + 1)) = 0 := rfl
        rw [h0, hpath0]
        dsimp only
        rw [crossNeighbors_bot_eq_empty, Finset.card_empty]; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        let t₀ : Fin M := ⟨k, by omega⟩
        have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (M + 1)) = t₀.succ := rfl
        have hcast : t₀.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
        rw [hsucc, hπ_upd t₀]
        have hdisj0 : Disjoint (liftedFactor (eV t₀) (π_path t₀)) (path t₀.castSucc).1 :=
          disjoint_iff_not_adj.mpr fun u w ⟨h1, h2⟩ ↦ (hπ_le t₀ h1).2 h2
        have hcn := liftedFactor_crossNeighbors_step R (path t₀.castSucc).1 (Classical.decRel _)
          (xA t₀) (ePart t₀) (eV t₀) (heV_mem t₀) (heV_inj t₀) (heV_surj t₀)
          (fun _ : Fin 1 ↦ π_path t₀) (fun _ ↦ hdisj0)
          (fun k₁ k₂ h ↦ (h (Subsingleton.elim k₁ k₂)).elim)
          v c (B ∩ multipartitePart r n c) Finset.inter_subset_right (fun _ ↦ Classical.decRel _)
        have hih := ih (Nat.le_of_succ_le hk)
        rw [← hcast] at hih
        by_cases hRt : R.Adj (xA t₀) v
        · have hins : Finset.univ.filter (fun t : Fin M ↦ t.1 < k + 1 ∧ R.Adj (xA t) v) =
              insert t₀ (Finset.univ.filter fun t : Fin M ↦ t.1 < k ∧ R.Adj (xA t) v) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, t₀]
            constructor
            · rintro ⟨hlt, hR⟩
              by_cases htk : t.1 = k
              · exact Or.inl htk
              · exact Or.inr ⟨by omega, hR⟩
            · rintro (htk | ⟨hlt, hR⟩)
              · refine ⟨by omega, ?_⟩
                have htEq : t = t₀ := Fin.ext htk
                rw [htEq]; exact hRt
              · exact ⟨by omega, hR⟩
          have hnot : t₀ ∉
              Finset.univ.filter (fun t : Fin M ↦ t.1 < k ∧ R.Adj (xA t) v) := by
            simp [t₀]
          rw [hins, Finset.card_insert_of_notMem hnot]
          exact ((hcn.1 ⟨0, by omega⟩).2).trans (Nat.add_le_add_right hih 1)
        · have hEqf : Finset.univ.filter (fun t : Fin M ↦ t.1 < k + 1 ∧ R.Adj (xA t) v) =
              Finset.univ.filter (fun t : Fin M ↦ t.1 < k ∧ R.Adj (xA t) v) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hR⟩
              refine ⟨?_, hR⟩
              by_contra hge
              have htEq : t = t₀ := Fin.ext (by dsimp only [t₀]; omega)
              rw [htEq] at hR; exact hRt hR
            · rintro ⟨hlt, hR⟩; exact ⟨by omega, hR⟩
          rw [hEqf, hcn.2.1 ⟨0, by omega⟩ (fun h ↦ hRt h.1)]
          exact hih
    have hM := hstep_B M le_rfl
    have hfilt_eq : Finset.univ.filter (fun t : Fin M ↦ t.1 < M ∧ R.Adj (xA t) v) =
        Finset.univ.filter (fun t : Fin M ↦ R.Adj (xA t) v) := by
      ext t; simp
    rw [hfilt_eq] at hM
    change (@SimpleGraph.crossNeighbors _ (path ⟨M, Nat.lt_succ_self M⟩).1 (Classical.decRel _)
      (B ∩ multipartitePart r n c) v).card ≤ (r - 1) * Δ_B
    exact hM.trans (hcard_adj_v v hvB)
  · intro _ v hvB c hcv hCne
    rw [crossDegree_def]
    have hEq_cn : D_AB.crossNeighbors (C ∩ multipartitePart r n c) v =
        H_fin.crossNeighbors (C ∩ multipartitePart r n c) v := by
      ext w
      simp only [D_AB, mem_crossNeighbors_iff, sup_adj]
      constructor
      · rintro ⟨hwCP, hR | hH⟩
        · rcases hR_bip v w hR with ⟨hvA, _⟩ | ⟨_, hwA⟩
          · exact ((Finset.mem_sdiff.mp hvA).2 hvB).elim
          · exact ((Finset.mem_sdiff.mp hwA).2 (hCB (Finset.mem_inter.mp hwCP).1)).elim
        · exact ⟨hwCP, hH⟩
      · rintro ⟨hwCP, hH⟩; exact ⟨hwCP, Or.inr hH⟩
    rw [hEq_cn]
    have hj3 : Sum.inr (v, c) ∈ J := Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨(v, c), by
        dsimp only [J3]; simp only [hCne, ↓reduceIte]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hvB, Finset.mem_univ _⟩, hcv⟩, rfl⟩)
    exact hpath_good (Sum.inr (v, c)) hj3 (Fin.last M)

end

end SimpleGraph

