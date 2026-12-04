module

public import PaperLib.AlgebraicGeometry.FlagVarieties.KazhdanLusztigIdeal.Basic

/-!
# Knutson's Ascent Recursion for Type-A Kazhdan–Lusztig Ideals

This module proves the universal right-$P_s$ invariance and algebraic ascent recursion for
Kazhdan–Lusztig ideals on the Elek–Lu top Bott–Samelson chart in type $A_{n-1}$ when $v s > v$
(i.e. $\neg\,\mathrm{IsRightDescent}\,v\,s$).

## Main declarations

- `Matrix.oppSchubertMinorIdeal_mul_posRoot_pinnedSimple_of_not_isRightDescent`: universal
  right-$P_s$ invariance of `oppSchubertMinorIdeal v M` over any commutative ring $A$.
- `Matrix.kazhdanLusztigIdeal_append_singleton_of_not_isRightDescent`: appending $s$ extends
  `kazhdanLusztigIdeal R n v Q'` verbatim to the polynomial ring with one additional variable.
- `Matrix.kazhdanLusztigQuotientAlgEquivPolynomial`: canonical $R$-algebra isomorphism between
  the quotient coordinate ring for $Q' \mathbin{++} [s]$ and the univariate polynomial ring over
  the coordinate ring for $Q'$.
-/

@[expose] public section

namespace Matrix

open TauCeti TauCeti.BraidGroup

/-! ### Universal Right-$P_s$ Invariance and Ascent Recursion ($v s > v$) -/

section AscentRecursion

/-- Determinant of a submatrix with a repeated column vanishes. -/
private theorem det_submatrix_eq_zero_of_col_eq {A : Type*} [CommRing A] {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (r c : Fin k → Fin n) {a b : Fin k} (hab : a ≠ b)
    (hc : c a = c b) : (M.submatrix r c).det = 0 :=
  Matrix.det_zero_of_column_eq hab (fun i ↦ by simp [Matrix.submatrix_apply, hc])

/-- Auxiliary one-way inclusion of `oppSchubertMinorIdeal` under any column-mixing operation on
columns `{strand s, strandSucc s}` when `¬ IsRightDescent v s`. -/
private theorem oppSchubertMinorIdeal_le_of_col_mix_not_isRightDescent
    {A : Type*} [CommRing A] {n : ℕ} {v : Equiv.Perm (Fin n)} {s : Fin (n - 1)}
    (hnot : ¬ (permCoxeterSystem n).IsRightDescent v s)
    (M N : Matrix (Fin n) (Fin n) A) (α β γ δ : A)
    (hN_other : ∀ a b, b ≠ strand s → b ≠ strandSucc s → N a b = M a b)
    (hN_s : ∀ a, N a (strand s) = α * M a (strand s) + β * M a (strandSucc s))
    (hN_s1 : ∀ a, N a (strandSucc s) = γ * M a (strand s) + δ * M a (strandSucc s)) :
    oppSchubertMinorIdeal v N ≤ oppSchubertMinorIdeal v M := by
  have hlt : v (strand s) < v (strandSucc s) :=
    lt_of_le_of_ne (not_lt.mp (isRightDescent_permCoxeterSystem_iff.not.mp hnot))
      (v.injective.ne (strand_ne_strandSucc s))
  rw [oppSchubertMinorIdeal_def, Ideal.span_le]
  rintro d ⟨p, q, r, c, hr, hc, rfl⟩
  by_cases hcinj : Function.Injective c
  · by_cases hq_lt : q ≤ s.1
    · have heq : N.submatrix r c = M.submatrix r c := by
        ext i j
        have hcj : (c j).1 < s.1 := lt_of_lt_of_le (hc j) hq_lt
        have h1 : c j ≠ strand s := fun h ↦ by
          have := congrArg Fin.val h; simp only [val_strand] at this; omega
        have h2 : c j ≠ strandSucc s := fun h ↦ by
          have := congrArg Fin.val h; simp only [val_strandSucc] at this; omega
        exact hN_other _ _ h1 h2
      rw [heq]
      exact det_submatrix_mem_oppSchubertMinorIdeal v M p q r c hr hc
    · by_cases hq_eq : q = s.1 + 1
      · by_cases hs1 : ∃ j₁ : Fin (oppSchubertRank v p q + 1), c j₁ = strand s
        · obtain ⟨j₁, hj₁⟩ := hs1
          have hc_other : ∀ j : Fin (oppSchubertRank v p q + 1), j ≠ j₁ → (c j).1 < s.1 :=
            fun j hj ↦ by
              have hlt1 : (c j).1 < s.1 + 1 := hq_eq ▸ hc j
              have hne1 : (c j).1 ≠ s.1 := fun h ↦
                hj (hcinj (by rw [hj₁]; exact Fin.ext (by simp [h])))
              omega
          by_cases hp2 : (v (strandSucc s)).1 < p
          · have hp1 : (v (strand s)).1 < p := lt_trans (Fin.lt_def.mp hlt) hp2
            have hrank_eq : oppSchubertRank v p (s.1 + 1) = oppSchubertRank v p s.1 + 1 := by
              rw [oppSchubertRank_def, oppSchubertRank_def]
              have hset : (Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 + 1 ∧ (v b).1 < p) =
                  insert (strand s)
                    (Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 ∧ (v b).1 < p) := by
                ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hb, hvb⟩
                  by_cases hbs : b.1 < s.1
                  · exact Or.inr ⟨hbs, hvb⟩
                  · exact Or.inl (Fin.ext (by simp only [val_strand]; omega))
                · rintro (rfl | ⟨hb, hvb⟩)
                  · exact ⟨by simp, hp1⟩
                  · exact ⟨by omega, hvb⟩
              rw [hset, Finset.card_insert_of_notMem]
              simp [val_strand]
            have hk_eq : oppSchubertRank v p q + 1 = (oppSchubertRank v p s.1 + 1) + 1 := by
              rw [hq_eq, hrank_eq]
            let e : Fin (oppSchubertRank v p q + 1) ≃
                Fin ((oppSchubertRank v p s.1 + 1) + 1) := finCongr hk_eq
            have hdet_eq : (N.submatrix r c).det =
                (N.submatrix (r ∘ e.symm) (c ∘ e.symm)).det := by
              rw [← Matrix.det_submatrix_equiv_self e.symm (N.submatrix r c)]; rfl
            rw [hdet_eq, Matrix.det_succ_column _ (e j₁)]
            refine Submodule.sum_mem _ fun i _ ↦ ?_
            refine Ideal.mul_mem_left _ _ ?_
            have hsub : ((N.submatrix (r ∘ e.symm) (c ∘ e.symm)).submatrix
                i.succAbove (e j₁).succAbove) =
                M.submatrix ((r ∘ e.symm) ∘ i.succAbove)
                  ((c ∘ e.symm) ∘ (e j₁).succAbove) := by
              ext a b
              simp only [Matrix.submatrix_apply, Function.comp_apply]
              have hbne : e.symm ((e j₁).succAbove b) ≠ j₁ := fun h ↦ by
                have h' := congrArg e h
                simp only [Equiv.apply_symm_apply] at h'
                exact Fin.succAbove_ne (e j₁) b h'
              have hlt_s : (c (e.symm ((e j₁).succAbove b))).1 < s.1 := hc_other _ hbne
              have h1 : c (e.symm ((e j₁).succAbove b)) ≠ strand s := fun h ↦ by
                have := congrArg Fin.val h; simp only [val_strand] at this; omega
              have h2 : c (e.symm ((e j₁).succAbove b)) ≠ strandSucc s := fun h ↦ by
                have := congrArg Fin.val h; simp only [val_strandSucc] at this; omega
              exact hN_other _ _ h1 h2
            rw [hsub]
            refine det_submatrix_mem_oppSchubertMinorIdeal v M p s.1 _ _
              (fun a ↦ hr _) (fun a ↦ hc_other _ fun h ↦ ?_)
            have h' := congrArg e h
            simp only [Equiv.apply_symm_apply] at h'
            exact Fin.succAbove_ne (e j₁) a h'
          · have hrank_eq : oppSchubertRank v p (s.1 + 1) = oppSchubertRank v p (s.1 + 2) := by
              rw [oppSchubertRank_def, oppSchubertRank_def]
              congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hb, hvb⟩; exact ⟨by omega, hvb⟩
              · rintro ⟨hb, hvb⟩
                refine ⟨?_, hvb⟩
                by_contra hge
                have hbeq : b = strandSucc s := Fin.ext (by simp only [val_strandSucc]; omega)
                subst hbeq; exact hp2 hvb
            have hupd : N.submatrix r c =
                (N.submatrix r c).updateCol j₁
                  (α • (fun i ↦ M (r i) (strand s)) + β • (fun i ↦ M (r i) (strandSucc s))) := by
              ext i j; rw [Matrix.updateCol_apply]
              by_cases hj : j = j₁
              · subst hj; simp [Matrix.submatrix_apply, hj₁, hN_s]
              · simp [hj]
            rw [hupd, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
              Matrix.det_updateCol_smul]
            refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
            · have heq : (N.submatrix r c).updateCol j₁ (fun i ↦ M (r i) (strand s)) =
                  M.submatrix r c := by
                ext i j; rw [Matrix.updateCol_apply]
                by_cases hj : j = j₁
                · subst hj; simp [Matrix.submatrix_apply, hj₁]
                · have hlt_s := hc_other j hj
                  have h1 : c j ≠ strand s := fun h ↦ by
                    have := congrArg Fin.val h; simp only [val_strand] at this; omega
                  have h2 : c j ≠ strandSucc s := fun h ↦ by
                    have := congrArg Fin.val h; simp only [val_strandSucc] at this; omega
                  simp [hj, Matrix.submatrix_apply, hN_other _ _ h1 h2]
              rw [heq]
              exact det_submatrix_mem_oppSchubertMinorIdeal v M p q r c hr hc
            · let c' : Fin (oppSchubertRank v p q + 1) → Fin n :=
                Function.update c j₁ (strandSucc s)
              have heq : (N.submatrix r c).updateCol j₁ (fun i ↦ M (r i) (strandSucc s)) =
                  M.submatrix r c' := by
                ext i j; rw [Matrix.updateCol_apply]
                by_cases hj : j = j₁
                · subst hj; simp [Matrix.submatrix_apply, c']
                · have hlt_s := hc_other j hj
                  have h1 : c j ≠ strand s := fun h ↦ by
                    have := congrArg Fin.val h; simp only [val_strand] at this; omega
                  have h2 : c j ≠ strandSucc s := fun h ↦ by
                    have := congrArg Fin.val h; simp only [val_strandSucc] at this; omega
                  simp [hj, Matrix.submatrix_apply, hN_other _ _ h1 h2, c']
              rw [heq]
              refine det_submatrix_mem_oppSchubertMinorIdeal_of_gt v M p (s.1 + 2) _ ?_ r c' hr ?_
              · rw [hq_eq, hrank_eq]; omega
              · intro a; dsimp only [c']
                by_cases ha : a = j₁
                · subst ha; simp [val_strandSucc]
                · rw [Function.update_of_ne ha]; have := hc_other a ha; omega
        · have heq : N.submatrix r c = M.submatrix r c := by
            ext i j
            have h1 : c j ≠ strand s := fun h ↦ hs1 ⟨j, h⟩
            have h2 : c j ≠ strandSucc s := fun h ↦ by
              have hval := congrArg Fin.val h
              have hcj := hc j
              rw [val_strandSucc] at hval; omega
            exact hN_other _ _ h1 h2
          rw [heq]
          exact det_submatrix_mem_oppSchubertMinorIdeal v M p q r c hr hc
      · have hq_ge : s.1 + 2 ≤ q := by omega
        have hexpand_one : ∀ (c₀ : Fin (oppSchubertRank v p q + 1) → Fin n)
            (hc₀ : ∀ a, (c₀ a).1 < q)
            (P : Matrix (Fin (oppSchubertRank v p q + 1)) (Fin (oppSchubertRank v p q + 1)) A),
            (∃ j₂, (∀ i j, j ≠ j₂ → P i j = M (r i) (c₀ j)) ∧
              ∀ i, P i j₂ = γ * M (r i) (strand s) + δ * M (r i) (strandSucc s)) ∨
            (P = M.submatrix r c₀) →
            P.det ∈ oppSchubertMinorIdeal v M := by
          rintro c₀ hc₀ P (⟨j₂, hP_other, hP_j2⟩ | rfl)
          · have hupd : P = P.updateCol j₂
                (γ • (fun i ↦ M (r i) (strand s)) + δ • (fun i ↦ M (r i) (strandSucc s))) := by
              ext i j; rw [Matrix.updateCol_apply]
              by_cases hj : j = j₂
              · subst hj; simp [hP_j2]
              · simp [hj]
            rw [hupd, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
              Matrix.det_updateCol_smul]
            refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
            · let c₁ := Function.update c₀ j₂ (strand s)
              have heq : P.updateCol j₂ (fun i ↦ M (r i) (strand s)) = M.submatrix r c₁ := by
                ext i j; rw [Matrix.updateCol_apply]
                by_cases hj : j = j₂
                · subst hj; simp [Matrix.submatrix_apply, c₁]
                · simp [hj, hP_other i j hj, Matrix.submatrix_apply, c₁]
              rw [heq]
              refine det_submatrix_mem_oppSchubertMinorIdeal v M p q r c₁ hr fun a ↦ ?_
              by_cases ha : a = j₂
              · subst ha; simp [c₁, val_strand]; omega
              · simp [c₁, ha, hc₀ a]
            · let c₂ := Function.update c₀ j₂ (strandSucc s)
              have heq : P.updateCol j₂ (fun i ↦ M (r i) (strandSucc s)) = M.submatrix r c₂ := by
                ext i j; rw [Matrix.updateCol_apply]
                by_cases hj : j = j₂
                · subst hj; simp [Matrix.submatrix_apply, c₂]
                · simp [hj, hP_other i j hj, Matrix.submatrix_apply, c₂]
              rw [heq]
              refine det_submatrix_mem_oppSchubertMinorIdeal v M p q r c₂ hr fun a ↦ ?_
              by_cases ha : a = j₂
              · subst ha; simp [c₂, val_strandSucc]; omega
              · simp [c₂, ha, hc₀ a]
          · exact det_submatrix_mem_oppSchubertMinorIdeal v M p q r c₀ hr hc₀
        by_cases hs1 : ∃ j₁ : Fin (oppSchubertRank v p q + 1), c j₁ = strand s
        · obtain ⟨j₁, hj₁⟩ := hs1
          have hupd : N.submatrix r c =
              (N.submatrix r c).updateCol j₁
                (α • (fun i ↦ M (r i) (strand s)) + β • (fun i ↦ M (r i) (strandSucc s))) := by
            ext i j; rw [Matrix.updateCol_apply]
            by_cases hj : j = j₁
            · subst hj; simp [Matrix.submatrix_apply, hj₁, hN_s]
            · simp [hj]
          rw [hupd, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
            Matrix.det_updateCol_smul]
          refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
          · refine hexpand_one c hc _ ?_
            by_cases hs2 : ∃ j₂ : Fin (oppSchubertRank v p q + 1), c j₂ = strandSucc s
            · obtain ⟨j₂, hj₂⟩ := hs2
              have hjne : j₁ ≠ j₂ := fun h ↦
                strand_ne_strandSucc s (hj₁.symm.trans (h ▸ hj₂))
              refine Or.inl ⟨j₂, fun i j hj ↦ ?_, fun i ↦ ?_⟩
              · rw [Matrix.updateCol_apply]
                by_cases hj' : j = j₁
                · subst hj'; simp [hj₁]
                · have h1 : c j ≠ strand s := fun h ↦ hj' (hcinj (h.trans hj₁.symm))
                  have h2 : c j ≠ strandSucc s := fun h ↦ hj (hcinj (h.trans hj₂.symm))
                  simp [hj', Matrix.submatrix_apply, hN_other _ _ h1 h2]
              · simp [hjne.symm, Matrix.submatrix_apply, hj₂, hN_s1]
            · refine Or.inr ?_
              ext i j; rw [Matrix.updateCol_apply]
              by_cases hj' : j = j₁
              · subst hj'; simp [Matrix.submatrix_apply, hj₁]
              · have h1 : c j ≠ strand s := fun h ↦ hj' (hcinj (h.trans hj₁.symm))
                have h2 : c j ≠ strandSucc s := fun h ↦ hs2 ⟨j, h⟩
                simp [hj', Matrix.submatrix_apply, hN_other _ _ h1 h2]
          · let c' := Function.update c j₁ (strandSucc s)
            have hc' : ∀ a, (c' a).1 < q := fun a ↦ by
              by_cases ha : a = j₁
              · subst ha; simp [c', val_strandSucc]; omega
              · simp [c', ha, hc a]
            refine hexpand_one c' hc' _ ?_
            by_cases hs2 : ∃ j₂ : Fin (oppSchubertRank v p q + 1), c j₂ = strandSucc s
            · obtain ⟨j₂, hj₂⟩ := hs2
              have hjne : j₁ ≠ j₂ := fun h ↦
                strand_ne_strandSucc s (hj₁.symm.trans (h ▸ hj₂))
              refine Or.inl ⟨j₂, fun i j hj ↦ ?_, fun i ↦ ?_⟩
              · rw [Matrix.updateCol_apply]
                by_cases hj' : j = j₁
                · subst hj'; simp [c']
                · have h1 : c j ≠ strand s := fun h ↦ hj' (hcinj (h.trans hj₁.symm))
                  have h2 : c j ≠ strandSucc s := fun h ↦ hj (hcinj (h.trans hj₂.symm))
                  simp [hj', Matrix.submatrix_apply, hN_other _ _ h1 h2, c']
              · simp [hjne.symm, Matrix.submatrix_apply, hj₂, hN_s1]
            · refine Or.inr ?_
              ext i j; rw [Matrix.updateCol_apply]
              by_cases hj' : j = j₁
              · subst hj'; simp [Matrix.submatrix_apply, c']
              · have h1 : c j ≠ strand s := fun h ↦ hj' (hcinj (h.trans hj₁.symm))
                have h2 : c j ≠ strandSucc s := fun h ↦ hs2 ⟨j, h⟩
                simp [hj', Matrix.submatrix_apply, hN_other _ _ h1 h2, c']
        · refine hexpand_one c hc _ ?_
          by_cases hs2 : ∃ j₂ : Fin (oppSchubertRank v p q + 1), c j₂ = strandSucc s
          · obtain ⟨j₂, hj₂⟩ := hs2
            refine Or.inl ⟨j₂, fun i j hj ↦ ?_, fun i ↦ ?_⟩
            · have h1 : c j ≠ strand s := fun h ↦ hs1 ⟨j, h⟩
              have h2 : c j ≠ strandSucc s := fun h ↦ hj (hcinj (h.trans hj₂.symm))
              exact hN_other _ _ h1 h2
            · simp [Matrix.submatrix_apply, hj₂, hN_s1]
          · refine Or.inr ?_
            ext i j
            have h1 : c j ≠ strand s := fun h ↦ hs1 ⟨j, h⟩
            have h2 : c j ≠ strandSucc s := fun h ↦ hs2 ⟨j, h⟩
            exact hN_other _ _ h1 h2
  · unfold Function.Injective at hcinj; push Not at hcinj
    obtain ⟨a, b, hcab, hab⟩ := hcinj
    rw [det_submatrix_eq_zero_of_col_eq N r c hab hcab]
    exact Submodule.zero_mem _

/-- **Universal Right-$P_s$ Invariance (Ascent Case, $v s > v$)**: over any commutative ring $A$,
for any matrix $M \in \mathrm{M}_n(A)$, any scalar $z \in A$, and any permutation $v$ and simple
reflection $s$ with $\neg\,\mathrm{IsRightDescent}\,v\,s$, multiplying $M$ on the right by
$u_{\alpha_s}(z)\,\dot{s}$ leaves `oppSchubertMinorIdeal v M` unchanged. -/
theorem oppSchubertMinorIdeal_mul_posRoot_pinnedSimple_of_not_isRightDescent
    {A : Type*} [CommRing A] {n : ℕ} {v : Equiv.Perm (Fin n)} {s : Fin (n - 1)}
    (hnot : ¬ (permCoxeterSystem n).IsRightDescent v s)
    (M : Matrix (Fin n) (Fin n) A) (z : A) :
    oppSchubertMinorIdeal v (M * (posRootMatrix A n s z * pinnedSimpleMatrix A n s)) =
      oppSchubertMinorIdeal v M := by
  have hne : strand s ≠ strandSucc s := strand_ne_strandSucc s
  refine le_antisymm ?_ ?_
  · refine oppSchubertMinorIdeal_le_of_col_mix_not_isRightDescent hnot M
      (M * (posRootMatrix A n s z * pinnedSimpleMatrix A n s)) z 1 (-1) 0 ?_ ?_ ?_
    · intro a b hb1 hb2
      rw [mul_posRootMatrix_mul_pinnedSimpleMatrix_apply]; simp [hb1, hb2]
    · intro a
      rw [mul_posRootMatrix_mul_pinnedSimpleMatrix_apply]; simp
    · intro a
      rw [mul_posRootMatrix_mul_pinnedSimpleMatrix_apply]; simp [hne.symm]
  · refine oppSchubertMinorIdeal_le_of_col_mix_not_isRightDescent hnot
      (M * (posRootMatrix A n s z * pinnedSimpleMatrix A n s)) M 0 (-1) 1 z ?_ ?_ ?_
    · intro a b hb1 hb2
      rw [mul_posRootMatrix_mul_pinnedSimpleMatrix_apply]; simp [hb1, hb2]
    · intro a
      simp only [zero_mul, zero_add, neg_mul, one_mul,
        mul_posRootMatrix_mul_pinnedSimpleMatrix_apply, hne.symm, ↓reduceIte, neg_neg]
    · intro a
      simp only [one_mul, mul_posRootMatrix_mul_pinnedSimpleMatrix_apply, hne.symm, ↓reduceIte]
      ring

/-- **Knutson Ascent Recursion on Kazhdan–Lusztig Ideals**: when
$\neg\,\mathrm{IsRightDescent}\,v\,s$, appending $s$ to $Q'$ extends `kazhdanLusztigIdeal R n v Q'`
verbatim to the polynomial ring with one additional free indeterminate. -/
theorem kazhdanLusztigIdeal_append_singleton_of_not_isRightDescent
    (R : Type*) [CommRing R] {n : ℕ} {v : Equiv.Perm (Fin n)} {s : Fin (n - 1)}
    (hnot : ¬ (permCoxeterSystem n).IsRightDescent v s) (Q' : List (Fin (n - 1))) :
    kazhdanLusztigIdeal R n v (Q' ++ [s]) =
      Ideal.map
        ((MvPolynomial.rename (Fin.cast (by simp) ∘ Fin.castSucc) :
            MvPolynomial (Fin Q'.length) R →ₐ[R] MvPolynomial (Fin (Q' ++ [s]).length) R) :
          MvPolynomial (Fin Q'.length) R →+* MvPolynomial (Fin (Q' ++ [s]).length) R)
        (kazhdanLusztigIdeal R n v Q') := by
  let ι : Fin Q'.length → Fin (Q' ++ [s]).length := Fin.cast (by simp) ∘ Fin.castSucc
  rw [kazhdanLusztigIdeal_def, kazhdanLusztigIdeal_def, oppSchubertMinorIdeal_map]
  have hgen : genericTopChartMatrix R n (Q' ++ [s]) =
      (genericTopChartMatrix R n Q').map ((MvPolynomial.rename ι :
          MvPolynomial (Fin Q'.length) R →ₐ[R] MvPolynomial (Fin (Q' ++ [s]).length) R) :
          MvPolynomial (Fin Q'.length) R →+* MvPolynomial (Fin (Q' ++ [s]).length) R) *
        (posRootMatrix _ n s (MvPolynomial.X ⟨Q'.length, by simp⟩) *
          pinnedSimpleMatrix _ n s) := by
    rw [genericTopChartMatrix_def, topChartMatrix_append_singleton, genericTopChartMatrix_def,
      topChartMatrix_map]
    congr 1; congr 1; funext k; simp [ι]; rfl
  rw [hgen]
  exact oppSchubertMinorIdeal_mul_posRoot_pinnedSimple_of_not_isRightDescent hnot _ _

/-- **Algebraic Ascent Isomorphism**: when $\neg\,\mathrm{IsRightDescent}\,v\,s$, the coordinate
ring of the Kazhdan–Lusztig scheme for $Q' \mathbin{++} [s]$ is canonically $R$-algebra isomorphic
to the univariate polynomial ring over the coordinate ring for $Q'$. -/
noncomputable def kazhdanLusztigQuotientAlgEquivPolynomial
    (R : Type*) [CommRing R] {n : ℕ} {v : Equiv.Perm (Fin n)} {s : Fin (n - 1)}
    (hnot : ¬ (permCoxeterSystem n).IsRightDescent v s) (Q' : List (Fin (n - 1))) :
    (MvPolynomial (Fin (Q' ++ [s]).length) R ⧸ kazhdanLusztigIdeal R n v (Q' ++ [s])) ≃ₐ[R]
      Polynomial (MvPolynomial (Fin Q'.length) R ⧸ kazhdanLusztigIdeal R n v Q') := by
  let eIdx : Fin (Q' ++ [s]).length ≃ Option (Fin Q'.length) :=
    { toFun := fun k ↦ if hk : k.1 < Q'.length then some ⟨k.1, hk⟩ else none
      invFun := fun o ↦ match o with
        | none => ⟨Q'.length, by simp⟩
        | some k => ⟨k.1, by simp⟩
      left_inv := fun k ↦ by
        by_cases hk : k.1 < Q'.length
        · simp [hk]
        · have hklt : k.1 < Q'.length + 1 := by simpa using k.isLt
          simp only [hk, ↓reduceDIte]
          exact Fin.ext (show Q'.length = k.1 by omega)
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some k => simp [k.isLt] }
  let ePoly : MvPolynomial (Fin (Q' ++ [s]).length) R ≃ₐ[R]
      Polynomial (MvPolynomial (Fin Q'.length) R) :=
    (MvPolynomial.renameEquiv R eIdx).trans (MvPolynomial.optionEquivLeft R (Fin Q'.length))
  have hmap : Ideal.map (ePoly : MvPolynomial (Fin (Q' ++ [s]).length) R →+*
        Polynomial (MvPolynomial (Fin Q'.length) R))
      (kazhdanLusztigIdeal R n v (Q' ++ [s])) =
      Ideal.map (Polynomial.C : MvPolynomial (Fin Q'.length) R →+*
        Polynomial (MvPolynomial (Fin Q'.length) R))
      (kazhdanLusztigIdeal R n v Q') := by
    rw [kazhdanLusztigIdeal_append_singleton_of_not_isRightDescent R hnot Q', Ideal.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ePoly]
    · intro k
      have hsome : eIdx (Fin.cast (by simp) k.castSucc) = some k := by
        simp [eIdx, k.isLt]
      simp [ePoly, hsome]
  let e1 : (MvPolynomial (Fin (Q' ++ [s]).length) R ⧸ kazhdanLusztigIdeal R n v (Q' ++ [s])) ≃ₐ[R]
      (Polynomial (MvPolynomial (Fin Q'.length) R) ⧸
        Ideal.map (Polynomial.C : MvPolynomial (Fin Q'.length) R →+* _)
          (kazhdanLusztigIdeal R n v Q')) :=
    Ideal.quotientEquivAlg _ _ ePoly hmap.symm
  let e2Ring :=
    (Ideal.polynomialQuotientEquivQuotientPolynomial (kazhdanLusztigIdeal R n v Q')).symm
  let e2 : (Polynomial (MvPolynomial (Fin Q'.length) R) ⧸
        Ideal.map (Polynomial.C : MvPolynomial (Fin Q'.length) R →+* _)
          (kazhdanLusztigIdeal R n v Q')) ≃ₐ[R]
      Polynomial (MvPolynomial (Fin Q'.length) R ⧸ kazhdanLusztigIdeal R n v Q') :=
    AlgEquiv.ofRingEquiv (f := e2Ring) fun r ↦ by
      change e2Ring (Ideal.Quotient.mk _ (Polynomial.C (MvPolynomial.C r))) =
        Polynomial.C (Ideal.Quotient.mk _ (MvPolynomial.C r))
      simp [e2Ring]
  exact e1.trans e2

end AscentRecursion

end Matrix
