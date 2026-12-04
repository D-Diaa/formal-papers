module

public import PaperLib.Combinatorics.KeyPolynomial.ThreadStep

/-!
# Left-Swap Monotonicity of the Thread-Step Operator

This module proves that the top-down thread-step operator `threadStep u S k` preserves left-swap
order `IsLeftSwap u u'` whenever all positive entries of `u` exceed `k + 1` and the support of `u`
satisfies `GaleSetLe` with `S`.

## Main declarations

- `KeyPolynomial.isLeftSwap_threadStep_of_isLeftSwapStep`: single left-swap step monotonicity of
  `threadStep u S k` in `u`.
- `KeyPolynomial.isLeftSwap_threadStep`: full left-swap chain monotonicity of `threadStep u S k`.
-/

@[expose] public section

namespace KeyPolynomial

section ThreadStepSwap

variable {n : ℕ}

private lemma sup_comp_swap (f : Fin n → ℕ) (i j : Fin n) :
    Finset.univ.sup (f ∘ Equiv.swap i j) = Finset.univ.sup f := by
  refine le_antisymm (Finset.sup_le fun _ _ ↦ Finset.le_sup (f := f) (Finset.mem_univ _))
    (Finset.sup_le fun v _ ↦ ?_)
  simpa [Function.comp_apply] using
    Finset.le_sup (f := f ∘ Equiv.swap i j) (Finset.mem_univ (Equiv.swap i j v))

/-- S-shift lemma for `threadStepAux`. -/
private lemma isLeftSwapOn_threadStepAux_shiftSet (u : Fin n → ℕ) (k L B : ℕ)
    (hu : ∀ v : Fin n, 0 < u v → k + 1 < u v) (hkB : k + 1 < B) (hLB : L < B) :
    ∀ (S : Finset (Fin n)) (p q : Fin n),
      GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < u v ∧ u v ≤ L) S →
      p ∈ S → q ∉ S → p < q →
      IsLeftSwapOn (insert q S)
        (Function.update (threadStepAux u S k L) q B)
        (Function.update (threadStepAux u (insert q (S.erase p)) k L) p B) := by
  induction L generalizing B with
  | zero =>
    intro S p q _ hpS hqS hpq
    have hstep := isLeftSwapOn_single (A := insert q S)
      (α := Function.update (threadStepAux u S k 0) q B)
      (Finset.mem_insert_of_mem hpS) (Finset.mem_insert_self q S) hpq
      (by simp [threadStepAux_zero, hpS, hpq.ne, hkB])
    have heq : Function.update (threadStepAux u S k 0) q B ∘ Equiv.swap p q =
        Function.update (threadStepAux u (insert q (S.erase p)) k 0) p B := by
      ext x; simp only [Function.comp_apply, Function.update_apply, threadStepAux_zero]
      by_cases hxp : x = p
      · subst hxp; simp
      · by_cases hxq : x = q
        · subst hxq; simp [hpq.ne, hpq.ne', hpS]
        · simp [Equiv.swap_apply_of_ne_of_ne hxp hxq, hxp, hxq]
    rwa [heq] at hstep
  | succ L ih =>
    intro S p q hgale hpS hqS hpq
    set V := Finset.univ.filter fun v : Fin n ↦ u v = L + 1
    set Vrem := Finset.univ.filter fun v : Fin n ↦ 0 < u v ∧ u v ≤ L
    have hdisj_V : Disjoint V Vrem := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion_V :
        (Finset.univ.filter fun v : Fin n ↦ 0 < u v ∧ u v ≤ L + 1) = V ∪ Vrem := by
      ext v; simp only [V, Vrem, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hunion_V] at hgale
    have hgale_V := galeSetLe_of_subset_left Finset.subset_union_left hgale
    have hgale_rem := galeSetLe_sdiff_greedyMatch hdisj_V hgale
    set S_big := insert q S
    set S' := insert q (S.erase p)
    have hS'_eq : S' = S_big.erase p := by
      ext x; simp only [S', S_big, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hpq.ne', Or.inl h1⟩)
        fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩,
        fun ⟨h1, h2⟩ ↦ h2.elim Or.inl fun h3 ↦ Or.inr ⟨h1, h3⟩⟩
    have hgale_V' : GaleSetLe V S' := fun m ↦ (hgale_V m).trans (by
      by_cases hmp : m ≤ p
      · have h1 : S'.filter (m ≤ ·) = insert q ((S.filter (m ≤ ·)).erase p) := by
          ext x; simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨h, hmx⟩ ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2, hmx⟩,
            fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ (hmp.trans hpq.le)⟩)
              fun ⟨h1, h2, h3⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, h3⟩⟩
        have hp_mem : p ∈ S.filter (m ≤ ·) := Finset.mem_filter.mpr ⟨hpS, hmp⟩
        have hq_not : q ∉ (S.filter (m ≤ ·)).erase p :=
          fun h ↦ hqS (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
        rw [h1, Finset.card_insert_of_notMem hq_not, Finset.card_erase_of_mem hp_mem]
        have := Finset.card_pos.mpr ⟨p, hp_mem⟩; omega
      · exact Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_filter.mp hx with ⟨hxS, hmx⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun h ↦ hmp (h ▸ hmx), hxS⟩), hmx⟩)
    set M := greedyMatch V S
    set M_big := greedyMatch V S_big
    set M' := greedyMatch V S'
    set S₁ := S \ M
    set S₁' := S' \ M'
    have hstep1 : (M_big = M ∧ q ∉ M_big) ∨
        (∃ q' : Fin n, q < q' ∧ q' ∈ M ∧ M_big = insert q (M.erase q')) :=
      greedyMatch_insert_set hgale_V hqS
    have hstep2 : (p ∉ M_big ∧ M' = M_big) ∨
        (p ∈ M_big ∧ ∃ r : Fin n, p < r ∧ r ∈ S_big ∧ r ∉ M_big ∧
          (∀ y : Fin n, p < y → y ∈ S_big → y ∉ M_big → r ≤ y) ∧
          M' = insert r (M_big.erase p)) := by
      have h := greedyMatch_erase_set (V := V) (S := S_big) (p := p)
        (Finset.mem_insert_of_mem hpS) (hS'_eq ▸ hgale_V')
      rwa [← hS'_eq] at h
    have hL_gt_k1 : M.Nonempty → k + 1 < L + 1 := by
      rintro ⟨x, hx⟩
      have hVne : V.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [show M = greedyMatch V S from rfl, hemp, greedyMatch_empty] at hx
        exact Finset.notMem_empty _ hx
      rcases hVne with ⟨v, hv⟩
      have h1 : u v = L + 1 := (Finset.mem_filter.mp hv).2
      have := hu v (by omega); omega
    have hLift : ∀ (M_fix : Finset (Fin n)) (g : Fin n → ℕ) (a b : Fin n) (C : ℕ),
        a ∈ S₁ → b ∉ S₁ → a < b → k + 1 < C → L < C →
        S₁' = insert b (S₁.erase a) →
        Disjoint (insert b S₁) M_fix → insert b S₁ ⊆ insert q S →
        IsLeftSwapOn (insert q S)
          (fun x ↦ if x ∈ M_fix then g x
            else Function.update (threadStepAux u S₁ k L) b C x)
          (fun x ↦ if x ∈ M_fix then g x
            else Function.update (threadStepAux u S₁' k L) a C x) := by
      intro M_fix g a b C ha hb hab hkC hLC hS₁'_eq hdisj_fix hsub_qS
      have h1 := ih C hkC hLC S₁ a b hgale_rem ha hb hab
      rw [← hS₁'_eq] at h1
      exact (h1.overwrite_disjoint hdisj_fix g).mono hsub_qS
    have hSwap_pq_simple : M' = insert q (M.erase p) → p ∈ M → S₁' = S₁ →
        IsLeftSwapOn (insert q S)
          (Function.update (threadStepAux u S k (L + 1)) q B)
          (Function.update (threadStepAux u S' k (L + 1)) p B) := by
      intro hM'_eq' hpM hS₁'_eq
      have hval_p : Function.update (threadStepAux u S k (L + 1)) q B p = L + 1 := by
        rw [Function.update_of_ne hpq.ne]; change (if p ∈ M then L + 1 else _) = L + 1; simp [hpM]
      have hval_q : Function.update (threadStepAux u S k (L + 1)) q B q = B := by simp
      have hstep := isLeftSwapOn_single (A := insert q S)
        (α := Function.update (threadStepAux u S k (L + 1)) q B)
        (Finset.mem_insert_of_mem hpS) (Finset.mem_insert_self q S) hpq
        (by rw [hval_p, hval_q]; exact hLB)
      have heq : Function.update (threadStepAux u S k (L + 1)) q B ∘ Equiv.swap p q =
          Function.update (threadStepAux u S' k (L + 1)) p B := by
        ext x; simp only [Function.comp_apply, Function.update_apply]
        by_cases hxp : x = p
        · subst hxp; simp
        · by_cases hxq : x = q
          · subst hxq; rw [Equiv.swap_apply_right]
            change (if p = x then B else if p ∈ M then L + 1 else _) =
              if x = p then B else if x ∈ M' then L + 1 else _
            simp [hpq.ne, hpq.ne', hpM, hM'_eq']
          · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
            change (if x = q then B else if x ∈ M then L + 1 else threadStepAux u S₁ k L x) =
              if x = p then B else if x ∈ M' then L + 1 else threadStepAux u S₁' k L x
            simp [hxp, hxq, hM'_eq', hS₁'_eq]
      rwa [heq] at hstep
    rcases hstep1 with ⟨hMb_eq, hqNotMb⟩ | ⟨q', hqq', hq'M, hMb_eq⟩
    · have hqNotM : q ∉ M := hMb_eq ▸ hqNotMb
      have hLhs_2a : Function.update (threadStepAux u S k (L + 1)) q B =
          fun x ↦ if x ∈ M then L + 1
            else Function.update (threadStepAux u S₁ k L) q B x := by
        ext x; by_cases hxq : x = q
        · subst hxq; simp [hqNotM]
        · rw [Function.update_of_ne hxq, Function.update_of_ne hxq]; rfl
      rcases hstep2 with ⟨hpNotMb, hM'_eq⟩ | ⟨hpMb, r, hpr, hrSbig, hrNotMb, hrMin, hM'_eq⟩
      · have hpNotM : p ∉ M := hMb_eq ▸ hpNotMb
        have hM'_eqM : M' = M := hM'_eq.trans hMb_eq
        have hpS₁ : p ∈ S₁ := Finset.mem_sdiff.mpr ⟨hpS, hpNotM⟩
        have hqNotS₁ : q ∉ S₁ := fun h ↦ hqS (Finset.mem_sdiff.mp h).1
        have hS₁'_eq : S₁' = insert q (S₁.erase p) := by
          ext x; simp only [S₁', S₁, S', hM'_eqM, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_erase]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun ⟨h3, h4⟩ ↦ Or.inr ⟨h3, h4, h2⟩,
            fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hqNotM⟩)
              fun ⟨h1, h2, h3⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, h3⟩⟩
        have hmain := hLift M (fun _ ↦ L + 1) p q B hpS₁ hqNotS₁ hpq hkB (by omega) hS₁'_eq
          (Finset.disjoint_insert_left.mpr ⟨hqNotM, disjoint_sdiff_self_left⟩)
          (Finset.insert_subset_insert q Finset.sdiff_subset)
        have hRhs : Function.update (threadStepAux u S' k (L + 1)) p B =
            fun x ↦ if x ∈ M then L + 1
              else Function.update (threadStepAux u S₁' k L) p B x := by
          ext x; by_cases hxp : x = p
          · subst hxp; simp [hpNotM]
          · rw [Function.update_of_ne hxp, Function.update_of_ne hxp]
            change (if x ∈ M' then L + 1 else threadStepAux u S₁' k L x) = _; simp [hM'_eqM]
        rwa [hLhs_2a, hRhs]
      · have hpM : p ∈ M := hMb_eq ▸ hpMb
        have hM'_eq' : M' = insert r (M.erase p) := hMb_eq ▸ hM'_eq
        have hrNotM : r ∉ M := hMb_eq ▸ hrNotMb
        have hrq : r ≤ q := hrMin q hpq (Finset.mem_insert_self q S) hqNotMb
        rcases hrq.eq_or_lt with hrq_eq | hr_lt_q
        · subst hrq_eq
          refine hSwap_pq_simple hM'_eq' hpM ?_
          ext x; simp only [S₁', S₁, S', hM'_eq', Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_erase]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ absurd (Or.inl h) h2)
            fun ⟨hxp, hxS⟩ ↦ ⟨hxS, fun hxM ↦ h2 (Or.inr ⟨hxp, hxM⟩)⟩,
            fun ⟨hxS, hxNotM⟩ ↦ ⟨Or.inr ⟨fun h ↦ hxNotM (h ▸ hpM), hxS⟩,
              fun h ↦ h.elim (fun h1 ↦ hqS (h1 ▸ hxS)) fun ⟨_, h2⟩ ↦ hxNotM h2⟩⟩
        · have hrS : r ∈ S := (Finset.mem_insert.mp hrSbig).resolve_left hr_lt_q.ne
          have hrS₁ : r ∈ S₁ := Finset.mem_sdiff.mpr ⟨hrS, hrNotM⟩
          have hqNotS₁ : q ∉ S₁ := fun h ↦ hqS (Finset.mem_sdiff.mp h).1
          have hS₁'_eq : S₁' = insert q (S₁.erase r) := by
            ext x; simp only [S₁', S₁, S', hM'_eq', Finset.mem_sdiff, Finset.mem_insert,
              Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxp, hxS⟩, hnot⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨fun h ↦ hnot (Or.inl h), hxS,
                  fun hxM ↦ hnot (Or.inr ⟨hxp, hxM⟩)⟩
            · rintro (rfl | ⟨hxr, hxS, hxNotM⟩)
              · exact ⟨Or.inl rfl, fun h ↦ h.elim hr_lt_q.ne' fun ⟨_, hM⟩ ↦ hqNotM hM⟩
              · exact ⟨Or.inr ⟨fun h ↦ hxNotM (h ▸ hpM), hxS⟩,
                  fun h ↦ h.elim hxr fun ⟨_, hM⟩ ↦ hxNotM hM⟩
          have hstep_ih := hLift M (fun _ ↦ L + 1) r q B hrS₁ hqNotS₁ hr_lt_q hkB (by omega)
            hS₁'_eq (Finset.disjoint_insert_left.mpr ⟨hqNotM, disjoint_sdiff_self_left⟩)
            (Finset.insert_subset_insert q Finset.sdiff_subset)
          let mid : Fin n → ℕ :=
            fun x ↦ if x ∈ M then L + 1 else Function.update (threadStepAux u S₁' k L) r B x
          have hswap_pr := isLeftSwapOn_single (A := insert q S) (α := mid)
            (Finset.mem_insert_of_mem hpS) (Finset.mem_insert_of_mem hrS) hpr
            (by simp [mid, hpM, hrNotM, hLB])
          have hRhs : mid ∘ Equiv.swap p r =
              Function.update (threadStepAux u S' k (L + 1)) p B := by
            ext x; simp only [Function.comp_apply, Function.update_apply, mid]
            by_cases hxp : x = p
            · subst hxp; simp [hrNotM]
            · by_cases hxr : x = r
              · subst hxr; rw [Equiv.swap_apply_right]
                change (if p ∈ M then L + 1 else _) =
                  if x = p then B else if x ∈ M' then L + 1 else _
                simp [hpM, hpr.ne', hM'_eq']
              · rw [Equiv.swap_apply_of_ne_of_ne hxp hxr]
                change (if x ∈ M then L + 1
                  else if x = r then B else threadStepAux u S₁' k L x) =
                  if x = p then B else if x ∈ M' then L + 1 else threadStepAux u S₁' k L x
                simp [hxp, hxr, hM'_eq']
          rw [hLhs_2a]; exact hstep_ih.trans (hRhs ▸ hswap_pr)
    · have hq'S : q' ∈ S := greedyMatch_subset V S hq'M
      have hq'NotS₁ : q' ∉ S₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hq'M
      have hL1_gt_k1 : k + 1 < L + 1 := hL_gt_k1 ⟨q', hq'M⟩
      have hp_ne_q' : p ≠ q' := (hpq.trans hqq').ne
      have hpMb_iff : p ∈ M_big ↔ p ∈ M := by simp [hMb_eq, hpq.ne, hp_ne_q']
      let M_fix : Finset (Fin n) := insert q (M.erase q')
      let g : Fin n → ℕ := fun x ↦ if x = q then B else L + 1
      have hdisj_fix : Disjoint (insert q' S₁) M_fix := by
        rw [Finset.disjoint_insert_left]
        refine ⟨by simp [M_fix, hqq'.ne'], Finset.disjoint_left.mpr fun x hxS₁ hxF ↦ ?_⟩
        rcases Finset.mem_insert.mp hxF with rfl | hxM
        · exact hqS (Finset.mem_sdiff.mp hxS₁).1
        · exact (Finset.mem_sdiff.mp hxS₁).2 (Finset.mem_of_mem_erase hxM)
      have hsub_q' : insert q' S₁ ⊆ insert q S :=
        Finset.insert_subset (Finset.mem_insert_of_mem hq'S)
          (Finset.sdiff_subset.trans (Finset.subset_insert q S))
      have hLhs_2b : Function.update (threadStepAux u S k (L + 1)) q B =
          fun x ↦ if x ∈ M_fix then g x
            else Function.update (threadStepAux u S₁ k L) q' (L + 1) x := by
        ext x; by_cases hxq : x = q
        · subst hxq; simp [M_fix, g]
        · by_cases hxq' : x = q'
          · subst hxq'; rw [Function.update_of_ne hxq, Function.update_self]
            change (if x ∈ M then L + 1 else _) = _; simp [M_fix, hxq, hq'M]
          · rw [Function.update_of_ne hxq, Function.update_of_ne hxq']
            change (if x ∈ M then L + 1 else threadStepAux u S₁ k L x) = _
            simp [M_fix, g, hxq, hxq']
      rcases hstep2 with ⟨hpNotMb, hM'_eq⟩ | ⟨hpMb, r, hpr, hrSbig, hrNotMb, hrMin, hM'_eq⟩
      · have hpNotM : p ∉ M := mt hpMb_iff.mpr hpNotMb
        have hM'_eq' : M' = insert q (M.erase q') := hM'_eq.trans hMb_eq
        have hpS₁ : p ∈ S₁ := Finset.mem_sdiff.mpr ⟨hpS, hpNotM⟩
        have hS₁'_eq : S₁' = insert q' (S₁.erase p) := by
          ext x; simp only [S₁', S₁, S', hM'_eq', Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hxp, hxS⟩, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · by_cases hxq' : x = q'
              · exact Or.inl hxq'
              · exact Or.inr ⟨hxp, hxS, fun hxM ↦ hnot (Or.inr ⟨hxq', hxM⟩)⟩
          · rintro (rfl | ⟨hxp, hxS, hxNotM⟩)
            · exact ⟨Or.inr ⟨hp_ne_q'.symm, hq'S⟩, by simp [hqq'.ne']⟩
            · exact ⟨Or.inr ⟨hxp, hxS⟩, fun h ↦ h.elim (fun h1 ↦ hqS (h1 ▸ hxS))
                fun ⟨_, hxM⟩ ↦ hxNotM hxM⟩
        have hstep_ih := hLift M_fix g p q' (L + 1) hpS₁ hq'NotS₁ (hpq.trans hqq') hL1_gt_k1
          (Nat.lt_succ_self L) hS₁'_eq hdisj_fix hsub_q'
        let mid : Fin n → ℕ := fun x ↦ if x ∈ M_fix then g x
          else Function.update (threadStepAux u S₁' k L) p (L + 1) x
        have hpNotFix : p ∉ M_fix := by simp [M_fix, hpq.ne, hpNotM]
        have hqFix : q ∈ M_fix := Finset.mem_insert_self q _
        have hswap_pq := isLeftSwapOn_single (A := insert q S) (α := mid)
          (Finset.mem_insert_of_mem hpS) (Finset.mem_insert_self q S) hpq
          (by
            simp only [mid, hpNotFix, ite_false, Function.update_self, hqFix, ite_true, g]
            exact hLB)
        have hRhs : mid ∘ Equiv.swap p q =
            Function.update (threadStepAux u S' k (L + 1)) p B := by
          ext x; simp only [Function.comp_apply, Function.update_apply, mid]
          by_cases hxp : x = p
          · subst hxp; simp [M_fix, g]
          · by_cases hxq : x = q
            · subst hxq; rw [Equiv.swap_apply_right]
              change (if p ∈ M_fix then g p else if p = p then L + 1 else _) =
                if x = p then B else if x ∈ M' then L + 1 else _
              simp [hpNotFix, hpq.ne', hM'_eq']
            · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
              change (if x ∈ M_fix then g x
                else if x = p then L + 1 else threadStepAux u S₁' k L x) =
                if x = p then B else if x ∈ M' then L + 1 else threadStepAux u S₁' k L x
              simp [M_fix, g, hxp, hxq, hM'_eq']
        rw [hLhs_2b]; exact hstep_ih.trans (hRhs ▸ hswap_pq)
      · have hpM : p ∈ M := hpMb_iff.mp hpMb
        have hq'NotMb : q' ∉ M_big := by simp [hMb_eq, hqq'.ne']
        have hr_le_q' : r ≤ q' :=
          hrMin q' (hpq.trans hqq') (Finset.mem_insert_of_mem hq'S) hq'NotMb
        have hr_ne_q : r ≠ q :=
          fun h ↦ hrNotMb (by rw [h, hMb_eq]; exact Finset.mem_insert_self q _)
        rcases hr_le_q'.eq_or_lt with hrq'_eq | hr_lt_q'
        · have hM'_eq' : M' = insert q (M.erase p) := by
            ext x; simp only [hM'_eq, hMb_eq, hrq'_eq, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨hxp, rfl | ⟨_, hxM⟩⟩)
              · exact Or.inr ⟨hp_ne_q'.symm, hq'M⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxp, hxM⟩
            · rintro (rfl | ⟨hxp, hxM⟩)
              · exact Or.inr ⟨hpq.ne', Or.inl rfl⟩
              · by_cases hxq' : x = q'
                · exact Or.inl hxq'
                · exact Or.inr ⟨hxp, Or.inr ⟨hxq', hxM⟩⟩
          refine hSwap_pq_simple hM'_eq' hpM ?_
          ext x; simp only [S₁', S₁, S', hM'_eq', Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_erase]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ absurd (Or.inl h) h2)
            fun ⟨hxp, hxS⟩ ↦ ⟨hxS, fun hxM ↦ h2 (Or.inr ⟨hxp, hxM⟩)⟩,
            fun ⟨hxS, hxNotM⟩ ↦ ⟨Or.inr ⟨fun h ↦ hxNotM (h ▸ hpM), hxS⟩,
              fun h ↦ h.elim (fun h1 ↦ hqS (h1 ▸ hxS)) fun ⟨_, h2⟩ ↦ hxNotM h2⟩⟩
        · have hrS : r ∈ S := (Finset.mem_insert.mp hrSbig).resolve_left hr_ne_q
          have hrNotM : r ∉ M := fun hrM ↦ hrNotMb (by
            rw [hMb_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hr_lt_q'.ne, hrM⟩))
          have hrS₁ : r ∈ S₁ := Finset.mem_sdiff.mpr ⟨hrS, hrNotM⟩
          have hM'_eq' : M' = insert r (insert q ((M.erase q').erase p)) := by
            ext x; simp only [hM'_eq, hMb_eq, Finset.mem_insert, Finset.mem_erase]
            exact ⟨fun h ↦ h.elim Or.inl fun ⟨hxp, h2⟩ ↦
                h2.elim (fun hq ↦ Or.inr (Or.inl hq))
                  fun ⟨hxq', hxM⟩ ↦ Or.inr (Or.inr ⟨hxp, hxq', hxM⟩),
              fun h ↦ h.elim Or.inl fun h2 ↦
                h2.elim (fun hq ↦ Or.inr ⟨hq ▸ hpq.ne', Or.inl hq⟩)
                  fun ⟨hxp, hxq', hxM⟩ ↦ Or.inr ⟨hxp, Or.inr ⟨hxq', hxM⟩⟩⟩
          have hS₁'_eq : S₁' = insert q' (S₁.erase r) := by
            ext x; simp only [S₁', S₁, S', hM'_eq', Finset.mem_sdiff, Finset.mem_insert,
              Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxp, hxS⟩, hnot⟩
              · exact absurd (Or.inr (Or.inl rfl)) hnot
              · by_cases hxq' : x = q'
                · exact Or.inl hxq'
                · exact Or.inr ⟨fun h ↦ hnot (Or.inl h), hxS,
                    fun hxM ↦ hnot (Or.inr (Or.inr ⟨hxp, hxq', hxM⟩))⟩
            · rintro (rfl | ⟨hxr, hxS, hxNotM⟩)
              · exact ⟨Or.inr ⟨hp_ne_q'.symm, hq'S⟩, by simp [hr_lt_q'.ne', hqq'.ne']⟩
              · exact ⟨Or.inr ⟨fun h ↦ hxNotM (h ▸ hpM), hxS⟩,
                  fun h ↦ h.elim hxr fun h2 ↦ h2.elim (fun hq ↦ hqS (hq ▸ hxS))
                    fun ⟨_, _, hxM⟩ ↦ hxNotM hxM⟩
          have hstep_ih := hLift M_fix g r q' (L + 1) hrS₁ hq'NotS₁ hr_lt_q' hL1_gt_k1
            (Nat.lt_succ_self L) hS₁'_eq hdisj_fix hsub_q'
          let mid : Fin n → ℕ := fun x ↦ if x ∈ M_fix then g x
            else Function.update (threadStepAux u S₁' k L) r (L + 1) x
          have hpFix : p ∈ M_fix :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp_ne_q', hpM⟩)
          have hqFix : q ∈ M_fix := Finset.mem_insert_self q _
          have hswap_pq := isLeftSwapOn_single (A := insert q S) (α := mid)
            (Finset.mem_insert_of_mem hpS) (Finset.mem_insert_self q S) hpq
            (by
              simp only [mid, hpFix, hqFix, ite_true, g, hpq.ne, ite_false]
              exact hLB)
          have hRhs : mid ∘ Equiv.swap p q =
              Function.update (threadStepAux u S' k (L + 1)) p B := by
            ext x; simp only [Function.comp_apply, Function.update_apply, mid]
            by_cases hxp : x = p
            · subst hxp; simp [M_fix, g]
            · by_cases hxq : x = q
              · subst hxq; rw [Equiv.swap_apply_right]
                change (if p ∈ M_fix then g p else _) =
                  if x = p then B else if x ∈ M' then L + 1 else _
                simp [hpFix, g, hpq.ne, hpq.ne', hM'_eq']
              · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
                change (if x ∈ M_fix then g x
                  else if x = r then L + 1 else threadStepAux u S₁' k L x) =
                  if x = p then B else if x ∈ M' then L + 1 else threadStepAux u S₁' k L x
                by_cases hxr : x = r
                · subst hxr; simp [M_fix, hr_ne_q, hrNotM, hxp, hM'_eq']
                · simp [M_fix, g, hxp, hxq, hxr, hM'_eq']
          rw [hLhs_2b]; exact hstep_ih.trans (hRhs ▸ hswap_pq)

/-- Single left-swap step monotonicity of `threadStep` (Lemma B): if `u` and `u'` differ by a
single left-swap step and all positive entries of `u` exceed `k + 1`, then
`IsLeftSwap (threadStep u S k) (threadStep u' S k)`. -/
theorem isLeftSwap_threadStep_of_isLeftSwapStep {u u' : Fin n → ℕ} {S : Finset (Fin n)}
    {k : ℕ} (hu : ∀ v : Fin n, 0 < u v → k + 1 < u v)
    (hgale : GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < u v) S)
    (hstep : IsLeftSwapStep u u') :
    IsLeftSwap (threadStep u S k) (threadStep u' S k) := by
  rcases hstep with ⟨i, j, hij, hlt, rfl⟩
  set a := u i
  have hsup : Finset.univ.sup (u ∘ Equiv.swap i j) = Finset.univ.sup u := sup_comp_swap u i j
  have hzero_case : ∀ (f : Fin n → ℕ) (T : Finset (Fin n)) (k0 : ℕ),
      (∀ v : Fin n, 0 < f v → k0 + 1 < f v) →
      GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < f v) T →
      f i = 0 → 0 < f j →
      IsLeftSwapOn T (threadStep f T k0) (threadStep (f ∘ Equiv.swap i j) T k0) := by
    intro f T k0 hf hgT hfi hfj
    let L := Finset.univ.sup f
    rw [threadStep_def, threadStep_def, sup_comp_swap f i j]
    have hfj_le : f j ≤ L := Finset.le_sup (f := f) (Finset.mem_univ j)
    suffices hrec : ∀ (l : ℕ) (T0 : Finset (Fin n)), f j ≤ l →
        GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < f v ∧ f v ≤ l) T0 →
        IsLeftSwapOn T0 (threadStepAux f T0 k0 l)
          (threadStepAux (f ∘ Equiv.swap i j) T0 k0 l) by
      refine hrec L T hfj_le ?_
      have hEq : (Finset.univ.filter fun v : Fin n ↦ 0 < f v ∧ f v ≤ L) =
          Finset.univ.filter fun v : Fin n ↦ 0 < f v :=
        Finset.filter_congr fun v _ ↦ and_iff_left (Finset.le_sup (f := f) (Finset.mem_univ v))
      rwa [hEq]
    intro l
    induction l with
    | zero => intro _ h0; omega
    | succ l ihl =>
      intro T0 hle hg0
      set V := Finset.univ.filter fun v : Fin n ↦ f v = l + 1
      set V' := Finset.univ.filter fun v : Fin n ↦ (f ∘ Equiv.swap i j) v = l + 1
      set Vrem := Finset.univ.filter fun v : Fin n ↦ 0 < f v ∧ f v ≤ l
      have hdisj : Disjoint V Vrem := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion :
          (Finset.univ.filter fun v : Fin n ↦ 0 < f v ∧ f v ≤ l + 1) = V ∪ Vrem := by
        ext v; simp only [V, Vrem, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      rw [hunion] at hg0
      rcases hle.eq_or_lt with hEq | hLt
      · have hV'_eq : V' = insert i (V.erase j) := by
          ext v; simp only [V', V, Function.comp_apply, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_erase]
          by_cases hvi : v = i
          · subst hvi; simp [hEq]
          · by_cases hvj : v = j
            · subst hvj; simp [hij.ne', hfi]
            · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj, hvi, hvj]
        have hjV : j ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
        have hiV : i ∉ V := by simp [V, hfi]
        have hgV := galeSetLe_of_subset_left Finset.subset_union_left hg0
        have hgrem := galeSetLe_sdiff_greedyMatch hdisj hg0
        set M := greedyMatch V T0
        set M' := greedyMatch V' T0
        have hpert : GaleSetLe V' T0 ∧ (M' = M ∨ ∃ p q : Fin n,
            p < q ∧ p ∈ T0 ∧ p ∉ M ∧ q ∈ M ∧ M' = insert p (M.erase q)) := by
          have h := greedyMatch_shiftSrc_down (S := T0) hgV hij hjV hiV
          rwa [← hV'_eq] at h
        have hcongr_rem : ∀ (S0 : Finset (Fin n)),
            threadStepAux (f ∘ Equiv.swap i j) S0 k0 l = threadStepAux f S0 k0 l := fun S0 ↦
          threadStepAux_congr_le fun v m hm hm0 ↦ by
            simp only [Function.comp_apply]
            by_cases hvi : v = i
            · subst hvi; simp only [Equiv.swap_apply_left, hfi]; omega
            · by_cases hvj : v = j
              · subst hvj; simp only [Equiv.swap_apply_right, hfi]; omega
              · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj]
        rcases hpert.2 with hMeq | ⟨p, q, hpq, hpT0, hpNotM, hqM, hM'_eq⟩
        · have heq : threadStepAux (f ∘ Equiv.swap i j) T0 k0 (l + 1) =
              threadStepAux f T0 k0 (l + 1) := by
            ext x; simp only [threadStepAux_succ, V, V', M, M'] at hMeq ⊢
            rw [hMeq, hcongr_rem]
          rw [heq]; exact isLeftSwapOn_refl _ _
        · set T₁ := T0 \ M
          have hpT₁ : p ∈ T₁ := Finset.mem_sdiff.mpr ⟨hpT0, hpNotM⟩
          have hqNotT₁ : q ∉ T₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hqM
          have hT₁'_eq : T0 \ M' = insert q (T₁.erase p) := by
            ext x; simp only [T₁, hM'_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨hxT, hnot⟩
              by_cases hxq : x = q
              · exact Or.inl hxq
              · exact Or.inr ⟨fun h ↦ hnot (Or.inl h), hxT,
                  fun hxM ↦ hnot (Or.inr ⟨hxq, hxM⟩)⟩
            · rintro (rfl | ⟨hxp, hxT, hxNotM⟩)
              · exact ⟨greedyMatch_subset _ _ hqM, by simp [hpq.ne']⟩
              · exact ⟨hxT, fun h ↦ h.elim hxp fun ⟨_, hxM⟩ ↦ hxNotM hxM⟩
          have hshift := isLeftSwapOn_threadStepAux_shiftSet f k0 l (l + 1) hf
            (hEq ▸ hf j hfj) (Nat.lt_succ_self l) T₁ p q hgrem hpT₁ hqNotT₁ hpq
          rw [← hT₁'_eq] at hshift
          have hdisj_Mq : Disjoint (insert q T₁) (M.erase q) := by
            rw [Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase q M,
              Finset.disjoint_of_subset_right (Finset.erase_subset q M) disjoint_sdiff_self_left⟩
          have hsub_T0 : insert q T₁ ⊆ T0 :=
            Finset.insert_subset (greedyMatch_subset _ _ hqM) Finset.sdiff_subset
          have hmain := (hshift.overwrite_disjoint hdisj_Mq (fun _ ↦ l + 1)).mono hsub_T0
          have hLhs : threadStepAux f T0 k0 (l + 1) =
              fun x ↦ if x ∈ M.erase q then l + 1
                else Function.update (threadStepAux f T₁ k0 l) q (l + 1) x := by
            ext x; by_cases hxq : x = q
            · subst hxq; change (if x ∈ M then l + 1 else _) = _; simp [hqM]
            · rw [Function.update_of_ne hxq]
              change (if x ∈ M then l + 1 else threadStepAux f T₁ k0 l x) = _; simp [hxq]
          have hRhs : threadStepAux (f ∘ Equiv.swap i j) T0 k0 (l + 1) =
              fun x ↦ if x ∈ M.erase q then l + 1
                else Function.update (threadStepAux f (T0 \ M') k0 l) p (l + 1) x := by
            ext x; by_cases hxp : x = p
            · subst hxp; change (if x ∈ M' then l + 1 else _) = _
              simp [hM'_eq, hpNotM]
            · rw [Function.update_of_ne hxp]
              change (if x ∈ M' then l + 1
                else threadStepAux (f ∘ Equiv.swap i j) (T0 \ M') k0 l x) = _
              simp only [hM'_eq, Finset.mem_insert, hxp, false_or, hcongr_rem]
          rwa [hLhs, hRhs]
      · have hV'_eq : V' = V := Finset.filter_congr fun v _ ↦ by
          simp only [Function.comp_apply]
          by_cases hvi : v = i
          · subst hvi; simp only [Equiv.swap_apply_left]; omega
          · by_cases hvj : v = j
            · subst hvj; simp only [Equiv.swap_apply_right, hfi]; omega
            · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj]
        have hgrem := galeSetLe_sdiff_greedyMatch hdisj hg0
        have hstep_ih := ihl (T0 \ greedyMatch V T0) (by omega) hgrem
        have hmain := (hstep_ih.overwrite_disjoint disjoint_sdiff_self_left (fun _ ↦ l + 1)).mono
          Finset.sdiff_subset
        have hLhs : threadStepAux f T0 k0 (l + 1) =
            fun x ↦ if x ∈ greedyMatch V T0 then l + 1
              else threadStepAux f (T0 \ greedyMatch V T0) k0 l x := rfl
        have hRhs : threadStepAux (f ∘ Equiv.swap i j) T0 k0 (l + 1) =
            fun x ↦ if x ∈ greedyMatch V T0 then l + 1
              else threadStepAux (f ∘ Equiv.swap i j) (T0 \ greedyMatch V T0) k0 l x := by
          ext x; simp only [threadStepAux_succ, V', hV'_eq]
        rwa [hLhs, hRhs]
  by_cases ha0 : a = 0
  · exact (hzero_case u S k hu hgale ha0 (by omega)).isLeftSwap
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    have ha_gt : k + 1 < a := hu i hapos
    set L := Finset.univ.sup u
    set Va := Finset.univ.filter fun v : Fin n ↦ a - 1 < u v ∧ u v ≤ L
    set Va' := Finset.univ.filter fun v : Fin n ↦ a - 1 < (u ∘ Equiv.swap i j) v ∧
      (u ∘ Equiv.swap i j) v ≤ L
    have hVa_eq : Va' = Va := by
      ext v; simp only [Va', Va, Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle1 : u v ≤ L := Finset.le_sup (f := u) (Finset.mem_univ v)
      have hle2 : u (Equiv.swap i j v) ≤ L := Finset.le_sup (f := u) (Finset.mem_univ _)
      simp only [hle1, hle2, and_true]
      by_cases hvi : v = i
      · subst hvi; simp only [Equiv.swap_apply_left]; omega
      · by_cases hvj : v = j
        · subst hvj; simp only [Equiv.swap_apply_right]; omega
        · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj]
    set M_ge := greedyMatch Va S
    let f : Fin n → ℕ := fun v ↦ if a < u v then u v else 0
    have hfi : f i = 0 := by simp [f, a]
    have hfj : 0 < f j := by simp only [f, hlt, ite_true]; omega
    have hf_swap : f ∘ Equiv.swap i j =
        fun v ↦ if a < (u ∘ Equiv.swap i j) v then (u ∘ Equiv.swap i j) v else 0 := by
      ext v; simp [f]
    have hf_gt : ∀ v : Fin n, 0 < f v → (a - 1) + 1 < f v := fun v hv ↦ by
      simp only [f] at hv ⊢; split_ifs at hv ⊢ with h <;> omega
    have hVa_sub : (Finset.univ.filter fun v : Fin n ↦ 0 < f v) ⊆ Va := by
      intro v hv; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      split_ifs at hv with h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega,
          Finset.le_sup (f := u) (Finset.mem_univ v)⟩
      · omega
    have hgVa : GaleSetLe Va S := galeSetLe_of_subset_left
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hv).2.1; omega⟩) hgale
    have hM_ge_gale : GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < f v) M_ge := by
      have hM_ge_eq : greedyMatch Va M_ge = M_ge :=
        greedyMatch_subset_eq subset_rfl (greedyMatch_subset _ _)
      have hcard_Va : M_ge.card = Va.card := card_greedyMatch hgVa
      have hd0 : greedyMatchDebt Va M_ge n = 0 := by
        have htot := greedyMatchDebt_add_card Va M_ge; rw [hM_ge_eq] at htot; omega
      exact galeSetLe_of_subset_left hVa_sub
        ((greedyMatchDebt_eq_zero_iff_galeSetLe Va M_ge).mp hd0)
    have hcore := hzero_case f M_ge (a - 1) hf_gt hM_ge_gale hfi hfj
    have hL_f : Finset.univ.sup f ≤ L := Finset.sup_le fun v _ ↦ by
      simp only [f]; split_ifs
      · exact Finset.le_sup (f := u) (Finset.mem_univ v)
      · exact Nat.zero_le _
    have hL_f' : Finset.univ.sup (f ∘ Equiv.swap i j) ≤ L := by
      rw [sup_comp_swap f i j]; exact hL_f
    rw [← threadStepAux_eq_of_sup_le f M_ge (a - 1) hL_f,
      ← threadStepAux_eq_of_sup_le (f ∘ Equiv.swap i j) M_ge (a - 1) hL_f'] at hcore
    have hsplit_u := threadStepAux_split_threshold u S k (a - 1) L
    have hsplit_u' := threadStepAux_split_threshold (u ∘ Equiv.swap i j) S k (a - 1) L
    have hEq_hi : ∀ (w : Fin n → ℕ),
        (Finset.univ.filter fun v : Fin n ↦ a - 1 < w v ∧ w v ≤ L) = Va →
        (∀ x ∈ M_ge, threadStepAux w S k L x =
          threadStepAux (fun v ↦ if a < w v then w v else 0) M_ge (a - 1) L x) := by
      intro w hVw x hx
      have hsp := threadStepAux_split_threshold w S k a L
      set Vgt := Finset.univ.filter fun v : Fin n ↦ a < w v ∧ w v ≤ L
      set Mgt := greedyMatch Vgt S
      have hVgt_sub : Vgt ⊆ Va := by
        rw [← hVw]; intro v hv; rcases Finset.mem_filter.mp hv with ⟨_, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩
      have hVeq : Va = Vgt ∪ (Va \ Vgt) := (Finset.union_sdiff_of_subset hVgt_sub).symm
      have hM_ge_union : M_ge = Mgt ∪ greedyMatch (Va \ Vgt) (S \ Mgt) := by
        change greedyMatch Va S = _
        conv_lhs => rw [hVeq]
        exact greedyMatch_union disjoint_sdiff_self_right
      have hMgt_sub : Mgt ⊆ M_ge := by rw [hM_ge_union]; exact Finset.subset_union_left
      have hMgt_in : greedyMatch Vgt M_ge = Mgt :=
        greedyMatch_subset_eq hMgt_sub (greedyMatch_subset _ _)
      have hsp_f := threadStepAux_split_threshold (fun v ↦ if a < w v then w v else 0) M_ge
        (a - 1) a L
      have hVgt_f : (Finset.univ.filter fun v : Fin n ↦
          a < (if a < w v then w v else 0) ∧ (if a < w v then w v else 0) ≤ L) = Vgt := by
        ext v; simp only [Vgt, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
      by_cases hxMgt : x ∈ Mgt
      · have h1 := hsp.1 x hxMgt
        have h2 := hsp_f.1 x (by rw [hVgt_f, hMgt_in]; exact hxMgt)
        rw [h1, h2]
        have hf_idem : (fun v ↦ if a < (if a < w v then w v else 0)
            then (if a < w v then w v else 0) else 0) =
            (fun v ↦ if a < w v then w v else 0) := by ext v; split_ifs <;> omega
        rw [hVgt_f, hMgt_in, hf_idem]
      · have hx_Va_diff : x ∈ greedyMatch (Va \ Vgt) (S \ Mgt) := by
          rw [hM_ge_union] at hx; exact (Finset.mem_union.mp hx).resolve_left hxMgt
        have ha_le_L : a ≤ L := Finset.le_sup (f := u) (Finset.mem_univ i)
        have hVa_diff_eq : Va \ Vgt = Finset.univ.filter fun v : Fin n ↦ w v = a := by
          ext v; rw [← hVw]
          simp only [Vgt, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hR : threadStepAux (fun v ↦ if a < w v then w v else 0) M_ge (a - 1) L x = a := by
          have h2 := hsp_f.2 x (by rw [hVgt_f, hMgt_in]; exact hxMgt)
          rw [h2, hVgt_f, hMgt_in]
          have hzero : threadStepAux (fun v ↦ if a < w v then w v else 0) (M_ge \ Mgt) (a - 1)
              (min a L) = threadStepAux 0 (M_ge \ Mgt) (a - 1) (min a L) :=
            threadStepAux_congr_le fun v l hl hl0 ↦ by
              simp only [Pi.zero_apply]; split_ifs with h <;> omega
          rw [hzero]
          have h0_eval : ∀ (m : ℕ),
              threadStepAux (0 : Fin n → ℕ) (M_ge \ Mgt) (a - 1) m x = a := by
            intro m; induction m with
            | zero => simp [threadStepAux_zero, hx, hxMgt]; omega
            | succ m ihm =>
              have hVe : (Finset.univ.filter fun _ : Fin n ↦ (0 : ℕ) = m + 1) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ Nat.succ_ne_zero m h.symm
              simpa [threadStepAux_succ, hVe] using ihm
          exact h0_eval (min a L)
        have hL_lhs : threadStepAux w S k L x = a := by
          rw [hsp.2 x hxMgt, min_eq_left ha_le_L]
          obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha0
          rw [ha', threadStepAux_succ]
          have hV_a' : (Finset.univ.filter fun v : Fin n ↦ w v = a' + 1) = Va \ Vgt := by
            rw [hVa_diff_eq, ha']
          simp only [hV_a', hx_Va_diff, ite_true]
        rw [hL_lhs, hR]
    have hEq_lo : ∀ x ∉ M_ge, threadStepAux u S k L x =
        threadStepAux (u ∘ Equiv.swap i j) S k L x := by
      intro x hx
      have h1 := hsplit_u.2 x hx
      have hx' : x ∉ greedyMatch Va' S := by rwa [hVa_eq]
      have h2 := hsplit_u'.2 x hx'
      rw [h1, h2]
      change threadStepAux u (S \ M_ge) k (min (a - 1) L) x =
        threadStepAux (u ∘ Equiv.swap i j) (S \ greedyMatch Va' S) k (min (a - 1) L) x
      rw [hVa_eq]
      have hcongr := threadStepAux_congr_le (u₁ := u) (u₂ := u ∘ Equiv.swap i j)
        (S := S \ M_ge) (k := k) (L := min (a - 1) L) fun v l hl hl0 ↦ by
        simp only [Function.comp_apply]
        by_cases hvi : v = i
        · subst hvi; simp only [Equiv.swap_apply_left]; omega
        · by_cases hvj : v = j
          · subst hvj; simp only [Equiv.swap_apply_right]; omega
          · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj]
      rw [hcongr]
    have hlift := hcore.overwrite_disjoint (M := M_geᶜ) disjoint_compl_right
      (threadStepAux u S k L)
    have hLhs : threadStep u S k =
        fun x ↦ if x ∈ M_geᶜ then threadStepAux u S k L x
          else threadStepAux f M_ge (a - 1) L x := by
      ext x; rw [threadStep_def]; by_cases hx : x ∈ M_ge
      · simp only [Finset.mem_compl, hx, not_true_eq_false, ite_false]
        exact hEq_hi u rfl x hx
      · simp only [Finset.mem_compl, hx, not_false_eq_true, ite_true]; rfl
    have hRhs : threadStep (u ∘ Equiv.swap i j) S k =
        fun x ↦ if x ∈ M_geᶜ then threadStepAux u S k L x
          else threadStepAux (f ∘ Equiv.swap i j) M_ge (a - 1) L x := by
      ext x; rw [threadStep_def, hsup]; by_cases hx : x ∈ M_ge
      · simp only [Finset.mem_compl, hx, not_true_eq_false, ite_false, hf_swap]
        exact hEq_hi (u ∘ Equiv.swap i j) hVa_eq x hx
      · simp only [Finset.mem_compl, hx, not_false_eq_true, ite_true]
        exact (hEq_lo x hx).symm
    rw [hLhs, hRhs]; exact hlift.isLeftSwap

/-- Full left-swap monotonicity of `threadStep`: if `IsLeftSwap u u'`, all positive entries of `u`
exceed `k + 1`, and `GaleSetLe {v | 0 < u v} S`, then
`IsLeftSwap (threadStep u S k) (threadStep u' S k)`. -/
theorem isLeftSwap_threadStep {u u' : Fin n → ℕ} {S : Finset (Fin n)} {k : ℕ}
    (hu : ∀ v : Fin n, 0 < u v → k + 1 < u v)
    (hgale : GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < u v) S)
    (hswap : IsLeftSwap u u') :
    IsLeftSwap (threadStep u S k) (threadStep u' S k) := by
  suffices h : (∀ v : Fin n, 0 < u' v → k + 1 < u' v) ∧
      GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < u' v) S ∧
      IsLeftSwap (threadStep u S k) (threadStep u' S k) from h.2.2
  induction hswap with
  | refl => exact ⟨hu, hgale, isLeftSwap_refl _⟩
  | @tail w w' _ hstep ih =>
    rcases ih with ⟨hw, hgw, hsw⟩
    have hsw' := isLeftSwap_threadStep_of_isLeftSwapStep hw hgw hstep
    rcases hstep with ⟨i, j, hij, hlt, rfl⟩
    refine ⟨fun v hv ↦ hw (Equiv.swap i j v) hv, ?_, hsw.trans hsw'⟩
    by_cases hwi : w i = 0
    · have hVeq : (Finset.univ.filter fun v : Fin n ↦ 0 < (w ∘ Equiv.swap i j) v) =
          insert i ((Finset.univ.filter fun v : Fin n ↦ 0 < w v).erase j) := by
        ext v; simp only [Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase]
        by_cases hvi : v = i
        · subst hvi; simp; omega
        · by_cases hvj : v = j
          · subst hvj; simp [hij.ne', hwi]
          · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj, hvi, hvj]
      rw [hVeq]
      exact (greedyMatch_shiftSrc_down hgw hij
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) (by simp [hwi])).1
    · have hVeq : (Finset.univ.filter fun v : Fin n ↦ 0 < (w ∘ Equiv.swap i j) v) =
          Finset.univ.filter fun v : Fin n ↦ 0 < w v := by
        ext v; simp only [Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hvi : v = i
        · subst hvi; simp only [Equiv.swap_apply_left]; omega
        · by_cases hvj : v = j
          · subst hvj; simp only [Equiv.swap_apply_right]; omega
          · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj]
      rwa [hVeq]

end ThreadStepSwap

end KeyPolynomial
