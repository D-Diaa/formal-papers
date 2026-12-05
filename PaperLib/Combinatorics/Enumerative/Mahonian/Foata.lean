module

public import PaperLib.Combinatorics.Enumerative.Mahonian.Basic
public import PaperLib.Combinatorics.Words.Standardization

/-!
# Foata's Fundamental Transformation and Joint Symmetry of Inversions and Major Index

This module formalizes Foata's second fundamental transformation (Foata 1968) on duplicate-free
words and permutations in `Equiv.Perm (Fin n)` together with the Foata–Schützenberger involution
(1978) establishing the symmetric joint distribution of `(PaperLib.Equiv.Perm.invCount,
Equiv.Perm.majorIndex)` across `Equiv.Perm (Fin n)`.

## Main declarations

* `PaperLib.List.foataAux`, `PaperLib.List.perm_foataAux`,
  `PaperLib.List.exists_cons_foataAux_of_getLast`,
  `PaperLib.List.foataAux_injective_of_getLast`, `PaperLib.List.filter_pair_foataAux_of_getLast`:
  predicate-guided block pass $\Psi_P$, rearrangement property, head-splitter property, injectivity
  on $P$-terminated nonempty words, and two-letter subword preservation.
* `PaperLib.List.wordMajorIndex`, `PaperLib.List.wordMajorIndex_def`,
  `PaperLib.List.wordMajorIndex_nil`, `PaperLib.List.wordMajorIndex_singleton`,
  `PaperLib.List.wordMajorIndex_concat`: word-level major index on linearly ordered lists and its
  right-append recurrence.
* `PaperLib.List.foataStep`, `PaperLib.List.foataWord`, `PaperLib.List.perm_foataWord`,
  `PaperLib.List.getLast_foataWord`, `PaperLib.List.wordInvCount_foataWord`,
  `PaperLib.List.foataWord_injective_of_nodup`, `PaperLib.List.filter_pair_foataWord_of_nodup`:
  Foata's stepwise and iterative word transformations, rearrangement and final-letter preservation,
  major-to-inversion identity on duplicate-free words, injectivity on duplicate-free words, and
  unseparated two-letter subword preservation.
* `PaperLib.Equiv.Perm.wordInvCount_toWord`, `PaperLib.Equiv.Perm.wordMajorIndex_toWord`: bridges
  identifying word inversion count and word major index on `σ.toWord` with
  `PaperLib.Equiv.Perm.invCount σ` and `σ.majorIndex`.
* `PaperLib.Equiv.Perm.foataPerm`, `PaperLib.Equiv.Perm.foataEquiv`,
  `PaperLib.Equiv.Perm.invCount_foataPerm`, `PaperLib.Equiv.Perm.foataPerm_last`,
  `PaperLib.Equiv.Perm.descentSet_inv_foataPerm`, `PaperLib.Equiv.Perm.descentCount_inv_foataPerm`,
  `PaperLib.Equiv.Perm.majorIndex_inv_foataPerm`: Foata's second fundamental bijection
  $\Phi : \mathfrak{S}_n \simeq \mathfrak{S}_n$, major-to-inversion identity
  $\mathrm{inv}(\Phi(\sigma)) = \mathrm{maj}(\sigma)$, last-entry preservation, and preservation
  of inverse descent set, inverse descent count, and inverse major index.
* `PaperLib.Equiv.Perm.foataSymmPerm`, `PaperLib.Equiv.Perm.foataSymmEquiv`,
  `PaperLib.Equiv.Perm.foataSymmPerm_foataSymmPerm`, `PaperLib.Equiv.Perm.invCount_foataSymmPerm`,
  `PaperLib.Equiv.Perm.majorIndex_foataSymmPerm`: the Foata–Schützenberger involution
  $\iota(\sigma) = (\Phi((\Phi^{-1}(\sigma^{-1}))^{-1}))^{-1}$ exchanging `invCount` and
  `majorIndex`.
* `PaperLib.Equiv.Perm.sum_invCount_majorIndex_comm`,
  `PaperLib.Equiv.Perm.sum_pow_invCount_mul_pow_majorIndex_comm`,
  `PaperLib.Equiv.Perm.card_filter_invCount_and_majorIndex_comm`,
  `PaperLib.Equiv.Perm.card_filter_invCount_and_majorIndex_int_comm`: monoid-sum, bivariate
  generating-polynomial, and natural- and integer-indexed joint fiberwise symmetry of
  `(invCount, majorIndex)`.

## References

* D. Foata, *On the Netto inversion number of a sequence*, Proc. Amer. Math. Soc. **19** (1968),
  236–240, `doi:10.1090/s0002-9939-1968-0223256-9`.
* D. Foata and M.-P. Schützenberger, *Major index and inversion number of permutations*, Math.
  Nachr. **83** (1978), 143–159, `doi:10.1002/mana.19780830111`.
* P. A. MacMahon, *The indices of permutations and the derivation therefrom of functions of a
  single variable associated with the permutations of any assemblage of objects*, Amer. J. Math.
  **35** (1913), 281–322, `doi:10.2307/2370312`.
-/

public section

namespace PaperLib.List

open _root_.List

/-! ### Predicate-guided Foata block pass -/

section FoataAux

variable {α : Type*}

/-- Predicate-guided single-pass Foata block transformation $\Psi_p$ on a list: on a nonempty list
whose final entry satisfies `p`, each block of `p = false` entries terminated by a `p = true` entry
has its terminating `p = true` entry rotated to the front of the block. -/
@[expose] def foataAux (p : α → Bool) : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: u =>
    match foataAux p (b :: u) with
    | [] => [a]
    | c :: w => if p a then a :: c :: w else c :: a :: w

@[simp, grind =] theorem foataAux_nil (p : α → Bool) : foataAux p ([] : List α) = [] := rfl

@[simp, grind =] theorem foataAux_singleton (p : α → Bool) (a : α) : foataAux p [a] = [a] := rfl

/-- Stepwise unfolding of `PaperLib.List.foataAux` on a list of length at least `2`. -/
theorem foataAux_cons_cons (p : α → Bool) (a b : α) (u : List α) :
    foataAux p (a :: b :: u) =
      match foataAux p (b :: u) with
      | [] => [a]
      | c :: w => if p a then a :: c :: w else c :: a :: w := rfl

private lemma foataAux_cons_of_eq_cons {p : α → Bool} {a : α} {t : List α} {c : α} {w : List α}
    (ht : t ≠ []) (hcw : foataAux p t = c :: w) :
    foataAux p (a :: t) = if p a then a :: c :: w else c :: a :: w := by
  rcases t with _ | ⟨b, u⟩
  · exact absurd rfl ht
  · rw [foataAux_cons_cons, hcw]

/-- `PaperLib.List.foataAux p u` is a multiset-preserving permutation of `u`. -/
theorem perm_foataAux (p : α → Bool) : ∀ u : List α, (foataAux p u).Perm u
  | [] => Perm.nil
  | [a] => Perm.refl [a]
  | a :: b :: u => by
    have ih := perm_foataAux p (b :: u)
    rcases h : foataAux p (b :: u) with _ | ⟨c, w⟩
    · rw [h] at ih; exact absurd ih.nil_eq.symm (cons_ne_nil b u)
    · rw [h] at ih; rw [foataAux_cons_of_eq_cons (cons_ne_nil b u) h]
      by_cases hpa : p a = true
      · rw [ite_eq_left hpa]; exact ih.cons a
      · rw [ite_eq_right hpa]; exact (Perm.swap a c w).trans (ih.cons a)

@[simp, grind =] theorem length_foataAux (p : α → Bool) (u : List α) :
    (foataAux p u).length = u.length := (perm_foataAux p u).length_eq

@[simp, grind =] theorem mem_foataAux {p : α → Bool} {u : List α} {x : α} :
    x ∈ foataAux p u ↔ x ∈ u := (perm_foataAux p u).mem_iff

@[simp, grind =] theorem foataAux_eq_nil_iff {p : α → Bool} {u : List α} :
    foataAux p u = [] ↔ u = [] := by rw [← length_eq_zero_iff, length_foataAux, length_eq_zero_iff]

/-- `PaperLib.List.foataAux p` preserves duplicate-freeness. -/
theorem nodup_foataAux {p : α → Bool} {u : List α} (hu : u.Nodup) : (foataAux p u).Nodup :=
  (perm_foataAux p u).nodup_iff.mpr hu

/-- **Head splitter lemma**: if `u` is nonempty and its last element satisfies `p`, then
`foataAux p u` begins with an element `c` satisfying `p c = true`. -/
theorem exists_cons_foataAux_of_getLast {p : α → Bool} :
    ∀ {u : List α} (hu : u ≠ []), p (u.getLast hu) = true →
      ∃ c w, foataAux p u = c :: w ∧ p c = true
  | [], hu, _ => absurd rfl hu
  | [a], _, hlast => ⟨a, [], rfl, hlast⟩
  | a :: b :: u, _, hlast => by
    have hlast' : p ((b :: u).getLast (cons_ne_nil b u)) = true := by
      simpa [getLast_cons (cons_ne_nil b u)] using hlast
    obtain ⟨c, w, hcw, hpc⟩ := exists_cons_foataAux_of_getLast (cons_ne_nil b u) hlast'
    rw [foataAux_cons_of_eq_cons (cons_ne_nil b u) hcw]
    by_cases hpa : p a = true
    · exact ⟨a, c :: w, ite_eq_left hpa, hpa⟩
    · exact ⟨c, a :: w, ite_eq_right hpa, hpc⟩

/-- **Injectivity of `foataAux` on `p`-terminated words**: if two nonempty lists `u₁, u₂` both end
with elements satisfying `p` and have `foataAux p u₁ = foataAux p u₂`, then `u₁ = u₂`. -/
theorem foataAux_injective_of_getLast {p : α → Bool} :
    ∀ {u₁ u₂ : List α} (hu₁ : u₁ ≠ []) (hu₂ : u₂ ≠ []),
      p (u₁.getLast hu₁) = true → p (u₂.getLast hu₂) = true →
      foataAux p u₁ = foataAux p u₂ → u₁ = u₂
  | [], _, hu₁, _, _, _, _ => absurd rfl hu₁
  | _, [], _, hu₂, _, _, _ => absurd rfl hu₂
  | [a₁], [a₂], _, _, _, _, heq => by simpa using heq
  | [a₁], a₂ :: b₂ :: u₂, _, _, _, _, heq => by
    have hlen := congrArg length heq; simp [length_foataAux] at hlen
  | a₁ :: b₁ :: u₁, [a₂], _, _, _, _, heq => by
    have hlen := congrArg length heq; simp [length_foataAux] at hlen
  | a₁ :: b₁ :: u₁, a₂ :: b₂ :: u₂, _, _, hlast₁, hlast₂, heq => by
    have ht₁ : p ((b₁ :: u₁).getLast (cons_ne_nil b₁ u₁)) = true := by
      simpa [getLast_cons (cons_ne_nil b₁ u₁)] using hlast₁
    have ht₂ : p ((b₂ :: u₂).getLast (cons_ne_nil b₂ u₂)) = true := by
      simpa [getLast_cons (cons_ne_nil b₂ u₂)] using hlast₂
    obtain ⟨c₁, w₁, hcw₁, hpc₁⟩ := exists_cons_foataAux_of_getLast (cons_ne_nil b₁ u₁) ht₁
    obtain ⟨c₂, w₂, hcw₂, hpc₂⟩ := exists_cons_foataAux_of_getLast (cons_ne_nil b₂ u₂) ht₂
    rw [foataAux_cons_of_eq_cons (cons_ne_nil b₁ u₁) hcw₁,
      foataAux_cons_of_eq_cons (cons_ne_nil b₂ u₂) hcw₂] at heq
    cases hpa₁ : p a₁ <;> cases hpa₂ : p a₂ <;>
      simp only [hpa₁, hpa₂, Bool.false_eq_true, ↓reduceIte, cons.injEq] at heq
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      rw [foataAux_injective_of_getLast (cons_ne_nil b₁ u₁) (cons_ne_nil b₂ u₂) ht₁ ht₂
        (hcw₁.trans hcw₂.symm)]
    · rw [heq.2.1, hpc₂] at hpa₁; cases hpa₁
    · rw [← heq.2.1, hpc₁] at hpa₂; cases hpa₂
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      rw [foataAux_injective_of_getLast (cons_ne_nil b₁ u₁) (cons_ne_nil b₂ u₂) ht₁ ht₂
        (hcw₁.trans hcw₂.symm)]

/-- **Two-letter subword preservation**: if `u ≠ []` ends with a `p`-true element and `p x₁ = p x₂`,
then `foataAux p u` preserves the relative order of all occurrences of `x₁` and `x₂`. -/
theorem filter_pair_foataAux_of_getLast [DecidableEq α] {p : α → Bool} {x₁ x₂ : α}
    (hpx : p x₁ = p x₂) :
    ∀ {u : List α} (hu : u ≠ []), p (u.getLast hu) = true →
      (foataAux p u).filter (fun z ↦ decide (z = x₁ ∨ z = x₂)) =
        u.filter (fun z ↦ decide (z = x₁ ∨ z = x₂))
  | [], hu, _ => absurd rfl hu
  | [a], _, _ => rfl
  | a :: b :: u, _, hlast => by
    let q : α → Bool := fun z ↦ decide (z = x₁ ∨ z = x₂)
    have hlast' : p ((b :: u).getLast (cons_ne_nil b u)) = true := by
      simpa [getLast_cons (cons_ne_nil b u)] using hlast
    obtain ⟨c, w, hcw, hpc⟩ := exists_cons_foataAux_of_getLast (cons_ne_nil b u) hlast'
    have ih : (c :: w).filter q = (b :: u).filter q :=
      hcw ▸ filter_pair_foataAux_of_getLast hpx (cons_ne_nil b u) hlast'
    rw [foataAux_cons_of_eq_cons (cons_ne_nil b u) hcw]
    change (if p a then a :: c :: w else c :: a :: w).filter q = (a :: b :: u).filter q
    have hswap_or :
        ∀ u : List α, p a = false → (c :: a :: u).filter q = (a :: c :: u).filter q := by
      intro u0 hpa0
      cases hqa : q a <;> cases hqc : q c <;>
        simp only [filter_cons, hqa, hqc, Bool.false_eq_true, ↓reduceIte]
      simp only [q, decide_eq_true_eq] at hqa hqc
      have hp_eq : p a = p c := by
        rcases hqa with rfl | rfl <;> rcases hqc with rfl | rfl <;> simp [hpx]
      rw [hpa0, hpc] at hp_eq; cases hp_eq
    by_cases hpa : p a = true
    · rw [ite_eq_left hpa]
      cases hqa : q a <;> simp only [filter_cons_of_pos, filter_cons_of_neg, hqa,
        Bool.false_eq_true, not_false_eq_true, ih]
    · rw [ite_eq_right hpa, hswap_or w (Bool.eq_false_iff.mpr hpa)]
      cases hqa : q a <;> simp only [filter_cons_of_pos, filter_cons_of_neg, hqa,
        Bool.false_eq_true, not_false_eq_true, ih]

end FoataAux

/-! ### Word major index and Foata's word transformation -/

section FoataWord

variable {α : Type*} [LinearOrder α]

private def wordMajorIndexAux : ℕ → List α → ℕ
  | _, [] => 0
  | _, [_] => 0
  | k, a :: b :: u => (if b < a then k + 1 else 0) + wordMajorIndexAux (k + 1) (b :: u)

private lemma wordMajorIndexAux_concat :
    ∀ (k : ℕ) (u : List α) (x : α),
      wordMajorIndexAux k (u ++ [x]) =
        wordMajorIndexAux k u +
          if h : u = [] then 0 else if x < u.getLast h then k + u.length else 0
  | _, [], _ => by simp [wordMajorIndexAux]
  | k, [a], x => by simp [wordMajorIndexAux]
  | k, a :: b :: u, x => by
    have ht : b :: u ≠ [] := cons_ne_nil b u
    have hcons : a :: b :: u ≠ [] := cons_ne_nil a (b :: u)
    change (if b < a then k + 1 else 0) + wordMajorIndexAux (k + 1) ((b :: u) ++ [x]) =
      ((if b < a then k + 1 else 0) + wordMajorIndexAux (k + 1) (b :: u)) +
        if h : a :: b :: u = [] then 0
        else if x < (a :: b :: u).getLast h then k + (a :: b :: u).length else 0
    rw [wordMajorIndexAux_concat (k + 1) (b :: u) x, dite_eq_right ht, dite_eq_right hcons,
      getLast_cons ht]
    by_cases hlt : x < (b :: u).getLast ht <;> simp only [hlt, ↓reduceIte, length_cons] <;> omega

private lemma wordMajorIndexAux_eq_sum_filter :
    ∀ (k : ℕ) (l : List α),
      wordMajorIndexAux k l =
        ∑ i ∈ Finset.univ.filter (fun i : Fin l.length ↦
            ∃ h : (i : ℕ) + 1 < l.length, l[(i : ℕ) + 1] < l[(i : ℕ)]),
          (k + (i : ℕ) + 1)
  | _, [] => by simp [wordMajorIndexAux]
  | k, [a] => by
    rw [wordMajorIndexAux, eq_comm, Finset.sum_eq_zero]
    intro i hi; obtain ⟨h, _⟩ := (Finset.mem_filter.mp hi).2; simp at h
  | k, a :: b :: u => by
    rw [wordMajorIndexAux, wordMajorIndexAux_eq_sum_filter (k + 1) (b :: u), Finset.sum_filter,
      Finset.sum_filter]
    symm
    let ec : Fin ((b :: u).length + 1) ≃ Fin (a :: b :: u).length := finCongr rfl
    rw [← ec.sum_comp, Fin.sum_univ_succ]
    congr 1
    · simp only [ec, finCongr_apply, Fin.cast_eq_self, Fin.val_zero, zero_add, getElem_cons_zero,
        getElem_cons_succ]
      by_cases hba : b < a
      · rw [ite_eq_left ⟨by simp, hba⟩, ite_eq_left hba]
      · rw [ite_eq_right (fun ⟨_, h⟩ ↦ hba h), ite_eq_right hba]
    · refine Fintype.sum_congr _ _ fun j ↦ ?_
      simp only [ec, finCongr_apply, Fin.cast_eq_self, Fin.val_succ]
      by_cases hj : ∃ h : (j : ℕ) + 1 < (b :: u).length, (b :: u)[(j : ℕ) + 1] < (b :: u)[(j : ℕ)]
      · obtain ⟨h, hlt⟩ := hj
        rw [ite_eq_left ⟨Nat.succ_lt_succ h, by simpa only [getElem_cons_succ] using hlt⟩,
          ite_eq_left ⟨h, hlt⟩]; omega
      · rw [ite_eq_right fun ⟨h, hlt⟩ ↦ hj ⟨Nat.lt_of_succ_lt_succ h,
          by simpa only [getElem_cons_succ] using hlt⟩, ite_eq_right hj]

/-- The major index $\mathrm{maj}(l) = \sum_{i : l_{i + 1} < l_i} (i + 1)$ of a finite word `l` over
a linearly ordered alphabet `α`. -/
@[expose] def wordMajorIndex (l : List α) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin l.length ↦
      ∃ h : (i : ℕ) + 1 < l.length, l[(i : ℕ) + 1] < l[(i : ℕ)]),
    ((i : ℕ) + 1)

/-- Definitional expansion of `PaperLib.List.wordMajorIndex`. -/
theorem wordMajorIndex_def (l : List α) :
    wordMajorIndex l =
      ∑ i ∈ Finset.univ.filter (fun i : Fin l.length ↦
          ∃ h : (i : ℕ) + 1 < l.length, l[(i : ℕ) + 1] < l[(i : ℕ)]),
        ((i : ℕ) + 1) := rfl

@[simp, grind =]
theorem wordMajorIndex_nil : wordMajorIndex ([] : List α) = 0 := by simp [wordMajorIndex_def]

@[simp, grind =]
theorem wordMajorIndex_singleton (a : α) : wordMajorIndex ([a] : List α) = 0 := by
  simpa only [zero_add, ← wordMajorIndex_def, wordMajorIndexAux] using
    (wordMajorIndexAux_eq_sum_filter 0 [a]).symm

/-- Right-append recurrence for `PaperLib.List.wordMajorIndex`: appending `x` to `u` adds
`u.length` when `u` is nonempty and `x < u.getLast`, and `0` otherwise. -/
theorem wordMajorIndex_concat (u : List α) (x : α) :
    wordMajorIndex (u ++ [x]) =
      wordMajorIndex u + if h : u = [] then 0 else if x < u.getLast h then u.length else 0 := by
  have h1 := wordMajorIndexAux_eq_sum_filter 0 (u ++ [x])
  have h2 := wordMajorIndexAux_eq_sum_filter 0 u
  simp only [zero_add, ← wordMajorIndex_def] at h1 h2
  rw [← h1, ← h2, wordMajorIndexAux_concat]; simp only [zero_add]

private lemma wordInvCount_swap_head {a c : α} (w : List α) :
    (c :: a :: w).wordInvCount + (if c < a then 1 else 0) =
      (a :: c :: w).wordInvCount + (if a < c then 1 else 0) := by
  rw [wordInvCount_cons, wordInvCount_cons, wordInvCount_cons, wordInvCount_cons,
    countP_cons, countP_cons]
  by_cases hac : a < c <;> by_cases hca : c < a
  · exact absurd hac (not_lt.mpr hca.le)
  · simp only [hac, hca, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [hac, hca, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [hac, hca, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma wordInvCount_concat (l : List α) (x : α) :
    (l ++ [x]).wordInvCount = l.wordInvCount + l.countP (fun y ↦ decide (x < y)) := by
  rw [wordInvCount_append, wordInvCount_singleton, add_zero]
  congr 1
  induction l with
  | nil => simp
  | cons a u ih =>
    rw [map_cons, sum_cons, ih, countP_cons, countP_cons, countP_nil, zero_add]
    by_cases hxa : x < a
    · simp only [hxa, decide_true, ↓reduceIte]; omega
    · simp only [hxa, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- First Foata inversion-shift lemma: if `u` is nonempty, avoids `x`, and has last entry `< x`,
then applying `foataAux (< x)` decreases `wordInvCount` by the count of entries `> x`. -/
theorem wordInvCount_foataAux_lt_add (x : α) :
    ∀ {u : List α} (hu : u ≠ []), (∀ y ∈ u, y ≠ x) → u.getLast hu < x →
      (foataAux (fun y ↦ decide (y < x)) u).wordInvCount +
        (u.filter (fun y ↦ decide (x < y))).length = u.wordInvCount
  | [], hu, _, _ => absurd rfl hu
  | [b], _, _, hlast => by simp [not_lt.mpr (le_of_lt (by simpa using hlast))]
  | a :: b :: u, _, hne, hlast => by
    let p : α → Bool := fun y ↦ decide (y < x)
    have ht : b :: u ≠ [] := cons_ne_nil b u
    have hlast' : (b :: u).getLast ht < x := by simpa [getLast_cons ht] using hlast
    have ih := wordInvCount_foataAux_lt_add x ht (fun y hy ↦ hne y (mem_cons_of_mem a hy)) hlast'
    obtain ⟨c, w, hcw, hpc⟩ :=
      exists_cons_foataAux_of_getLast (p := p) ht (decide_eq_true hlast')
    have hperm : (c :: w).Perm (b :: u) := hcw ▸ perm_foataAux p (b :: u)
    have hinv_acw : (a :: c :: w).wordInvCount =
        (b :: u).countP (· < a) + (c :: w).wordInvCount := by
      rw [wordInvCount_cons, hperm.countP_eq]
    have hinv_abu := wordInvCount_cons a (b :: u)
    rw [foataAux_cons_of_eq_cons ht hcw]
    rw [hcw] at ih
    by_cases hax : a < x
    · rw [ite_eq_left (decide_eq_true hax), filter_cons,
        ite_eq_right (by simp [not_lt.mpr hax.le]), hinv_acw, hinv_abu]; omega
    · have hxa : x < a := lt_of_le_of_ne (not_lt.mp hax) (hne a mem_cons_self).symm
      have hca : c < a := (of_decide_eq_true hpc).trans hxa
      have hswap := wordInvCount_swap_head (a := a) (c := c) w
      rw [ite_eq_left hca, ite_eq_right (not_lt.mpr hca.le), add_zero] at hswap
      rw [ite_eq_right (by simp [p, hax]), filter_cons, ite_eq_left (by simp [hxa]), length_cons,
        hinv_abu]; omega

/-- Second Foata inversion-shift lemma: if `u` is nonempty, avoids `x`, and has last entry `> x`,
then applying `foataAux (> x)` increases `wordInvCount` by the count of entries `< x`. -/
theorem wordInvCount_foataAux_gt (x : α) :
    ∀ {u : List α} (hu : u ≠ []), (∀ y ∈ u, y ≠ x) → x < u.getLast hu →
      (foataAux (fun y ↦ decide (x < y)) u).wordInvCount =
        u.wordInvCount + (u.filter (fun y ↦ decide (y < x))).length
  | [], hu, _, _ => absurd rfl hu
  | [b], _, _, hlast => by simp [not_lt.mpr (le_of_lt (by simpa using hlast))]
  | a :: b :: u, _, hne, hlast => by
    let p : α → Bool := fun y ↦ decide (x < y)
    have ht : b :: u ≠ [] := cons_ne_nil b u
    have hlast' : x < (b :: u).getLast ht := by simpa [getLast_cons ht] using hlast
    have ih := wordInvCount_foataAux_gt x ht (fun y hy ↦ hne y (mem_cons_of_mem a hy)) hlast'
    obtain ⟨c, w, hcw, hpc⟩ :=
      exists_cons_foataAux_of_getLast (p := p) ht (decide_eq_true hlast')
    have hperm : (c :: w).Perm (b :: u) := hcw ▸ perm_foataAux p (b :: u)
    have hinv_acw : (a :: c :: w).wordInvCount =
        (b :: u).countP (· < a) + (c :: w).wordInvCount := by
      rw [wordInvCount_cons, hperm.countP_eq]
    have hinv_abu := wordInvCount_cons a (b :: u)
    rw [foataAux_cons_of_eq_cons ht hcw]
    rw [hcw] at ih
    by_cases hxa : x < a
    · rw [ite_eq_left (decide_eq_true hxa), filter_cons,
        ite_eq_right (by simp [not_lt.mpr hxa.le]), hinv_acw, hinv_abu]; omega
    · have hax : a < x := lt_of_le_of_ne (not_lt.mp hxa) (hne a mem_cons_self)
      have hac : a < c := hax.trans (of_decide_eq_true hpc)
      have hswap := wordInvCount_swap_head (a := a) (c := c) w
      rw [ite_eq_right (not_lt.mpr hac.le), ite_eq_left hac, add_zero] at hswap
      rw [ite_eq_right (by simp [p, hxa]), filter_cons, ite_eq_left (by simp [hax]), length_cons,
        hswap, hinv_acw, hinv_abu]; omega

/-- One step $u \triangleleft x$ of Foata's second fundamental transformation on words. -/
@[expose] def foataStep (u : List α) (x : α) : List α :=
  if hu : u = [] then [x]
  else if x < u.getLast hu then foataAux (fun y ↦ decide (x < y)) u ++ [x]
  else foataAux (fun y ↦ decide (y < x)) u ++ [x]

/-- Definitional expansion of `PaperLib.List.foataStep`. -/
theorem foataStep_def (u : List α) (x : α) :
    foataStep u x =
      if hu : u = [] then [x]
      else if x < u.getLast hu then foataAux (fun y ↦ decide (x < y)) u ++ [x]
      else foataAux (fun y ↦ decide (y < x)) u ++ [x] := rfl

@[simp, grind =] theorem foataStep_nil (x : α) : foataStep ([] : List α) x = [x] := rfl

/-- `foataStep u x` is always nonempty. -/
theorem foataStep_ne_nil (u : List α) (x : α) : foataStep u x ≠ [] := by
  rw [foataStep_def]; split_ifs <;> simp

/-- `foataStep u x` is a permutation of `u ++ [x]`. -/
theorem perm_foataStep (u : List α) (x : α) : (foataStep u x).Perm (u ++ [x]) := by
  rw [foataStep_def]
  split_ifs with hu
  · subst hu; exact Perm.refl [x]
  · exact (perm_foataAux _ u).append_right [x]
  · exact (perm_foataAux _ u).append_right [x]

/-- The final element of `foataStep u x` is `x`. -/
@[simp, grind =]
theorem getLast_foataStep (u : List α) (x : α) :
    (foataStep u x).getLast (foataStep_ne_nil u x) = x := by
  apply Option.some.inj
  rw [← getLast?_eq_some_getLast, foataStep_def]
  split_ifs <;> simp

/-- Foata's second fundamental transformation $\Phi_{\mathrm{word}}$ on words over a linearly
ordered alphabet, folding `PaperLib.List.foataStep` from left to right. -/
@[expose] def foataWord (l : List α) : List α := l.foldl foataStep []

/-- Definitional expansion of `PaperLib.List.foataWord`. -/
theorem foataWord_def (l : List α) : foataWord l = l.foldl foataStep [] := rfl

@[simp, grind =] theorem foataWord_nil : foataWord ([] : List α) = [] := rfl

@[simp, grind =] theorem foataWord_singleton (a : α) : foataWord ([a] : List α) = [a] := rfl

@[simp, grind =]
theorem foataWord_concat (l : List α) (x : α) :
    foataWord (l ++ [x]) = foataStep (foataWord l) x := by
  rw [foataWord_def, foataWord_def, foldl_append, foldl_cons, foldl_nil]

/-- `foataWord l` is a multiset-preserving permutation of `l`. -/
theorem perm_foataWord (l : List α) : (foataWord l).Perm l := by
  induction l using _root_.List.reverseRecOn with
  | nil => exact Perm.nil
  | append_singleton w x ih =>
    rw [foataWord_concat]
    exact (perm_foataStep (foataWord w) x).trans (ih.append_right [x])

@[simp, grind =] theorem length_foataWord (l : List α) : (foataWord l).length = l.length :=
  (perm_foataWord l).length_eq

@[simp, grind =] theorem mem_foataWord {l : List α} {x : α} : x ∈ foataWord l ↔ x ∈ l :=
  (perm_foataWord l).mem_iff

@[simp, grind =] theorem foataWord_eq_nil_iff {l : List α} : foataWord l = [] ↔ l = [] := by
  rw [← length_eq_zero_iff, length_foataWord, length_eq_zero_iff]

/-- `PaperLib.List.foataWord` preserves duplicate-freeness. -/
theorem nodup_foataWord {l : List α} (hl : l.Nodup) : (foataWord l).Nodup :=
  (perm_foataWord l).nodup_iff.mpr hl

/-- On a nonempty word `l`, `foataWord l` preserves the final entry. -/
theorem getLast_foataWord {l : List α} (hl : l ≠ []) :
    (foataWord l).getLast (mt foataWord_eq_nil_iff.mp hl) = l.getLast hl := by
  induction l using _root_.List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton w x _ => simp [foataWord_concat]

private lemma filter_lt_add_filter_gt_of_forall_ne {u : List α} {x : α}
    (hne : ∀ y ∈ u, y ≠ x) :
    (u.filter (fun y ↦ decide (y < x))).length +
      (u.filter (fun y ↦ decide (x < y))).length = u.length := by
  induction u with
  | nil => simp
  | cons a t ih =>
    have iht := ih fun y hy ↦ hne y (mem_cons_of_mem a hy)
    rcases lt_or_gt_of_ne (hne a mem_cons_self) with hlt | hgt
    · simp only [filter_cons, decide_eq_true hlt, decide_eq_false (not_lt.mpr hlt.le),
        Bool.false_eq_true, ↓reduceIte, length_cons]; omega
    · simp only [filter_cons, decide_eq_false (not_lt.mpr hgt.le), decide_eq_true hgt,
        Bool.false_eq_true, ↓reduceIte, length_cons]; omega

/-- **Word-level Foata theorem**: for any duplicate-free word `l`, `(foataWord l).wordInvCount`
equals `wordMajorIndex l`. -/
theorem wordInvCount_foataWord {l : List α} (hl : l.Nodup) :
    (foataWord l).wordInvCount = wordMajorIndex l := by
  induction l using _root_.List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    obtain ⟨hw, _, hdisj⟩ := nodup_append.mp hl
    have hne : ∀ y ∈ foataWord w, y ≠ x := fun y hy hxy ↦
      hdisj y (mem_foataWord.mp hy) x (mem_singleton_self x) hxy
    rw [foataWord_concat, wordMajorIndex_concat]
    rcases eq_or_ne w [] with rfl | hwnil
    · simp
    · have hunil : foataWord w ≠ [] := mt foataWord_eq_nil_iff.mp hwnil
      have hlast_eq : (foataWord w).getLast hunil = w.getLast hwnil := getLast_foataWord hwnil
      rw [dite_eq_right hwnil, foataStep_def, dite_eq_right hunil, ← hlast_eq, ← ih hw,
        ← length_foataWord w]
      by_cases hlt : x < (foataWord w).getLast hunil
      · rw [ite_eq_left hlt, ite_eq_left hlt, wordInvCount_concat,
          (perm_foataAux _ _).countP_eq, countP_eq_length_filter,
          wordInvCount_foataAux_gt x hunil hne hlt, add_assoc,
          filter_lt_add_filter_gt_of_forall_ne hne]
      · have hgt : (foataWord w).getLast hunil < x :=
          lt_of_le_of_ne (not_lt.mp hlt) (hne _ (getLast_mem hunil))
        rw [ite_eq_right hlt, ite_eq_right hlt, add_zero, wordInvCount_concat,
          (perm_foataAux _ _).countP_eq, countP_eq_length_filter,
          wordInvCount_foataAux_lt_add x hunil hne hgt]

private lemma foataAux_gt_ne_foataAux_lt {u₁ u₂ : List α} {x : α} (hu₁ : u₁ ≠ []) (hu₂ : u₂ ≠ [])
    (hlt₁ : x < u₁.getLast hu₁) (hgt₂ : u₂.getLast hu₂ < x) :
    foataAux (fun y ↦ decide (x < y)) u₁ ≠ foataAux (fun y ↦ decide (y < x)) u₂ := by
  intro heq
  obtain ⟨c₁, w₁, hcw₁, hpc₁⟩ :=
    exists_cons_foataAux_of_getLast (p := fun y ↦ decide (x < y)) hu₁ (decide_eq_true hlt₁)
  obtain ⟨c₂, w₂, hcw₂, hpc₂⟩ :=
    exists_cons_foataAux_of_getLast (p := fun y ↦ decide (y < x)) hu₂ (decide_eq_true hgt₂)
  rw [hcw₁, hcw₂, cons.injEq] at heq
  exact lt_irrefl x ((heq.1 ▸ of_decide_eq_true hpc₁).trans (of_decide_eq_true hpc₂))

private lemma foataStep_injective_of_forall_ne {u₁ u₂ : List α} {x : α}
    (hne₁ : ∀ y ∈ u₁, y ≠ x) (hne₂ : ∀ y ∈ u₂, y ≠ x)
    (heq : foataStep u₁ x = foataStep u₂ x) : u₁ = u₂ := by
  have hlen_step : ∀ u, (foataStep u x).length = u.length + 1 := fun u ↦ by
    rw [(perm_foataStep u x).length_eq, length_append, length_singleton]
  rcases eq_or_ne u₁ [] with rfl | hu₁
  · exact (length_eq_zero_iff.mp (Nat.succ.inj ((hlen_step []).symm.trans
      ((congrArg length heq).trans (hlen_step u₂)))).symm).symm
  · rcases eq_or_ne u₂ [] with rfl | hu₂
    · exact absurd (Nat.succ.inj ((hlen_step u₁).symm.trans
        ((congrArg length heq).trans (hlen_step [])))) (length_pos_iff.mpr hu₁).ne'
    · rw [foataStep_def, dite_eq_right hu₁, foataStep_def, dite_eq_right hu₂] at heq
      have hlast₁ : u₁.getLast hu₁ ≠ x := hne₁ _ (getLast_mem hu₁)
      have hlast₂ : u₂.getLast hu₂ ≠ x := hne₂ _ (getLast_mem hu₂)
      by_cases hlt₁ : x < u₁.getLast hu₁ <;> by_cases hlt₂ : x < u₂.getLast hu₂
      · rw [ite_eq_left hlt₁, ite_eq_left hlt₂, append_cancel_right_eq] at heq
        exact foataAux_injective_of_getLast hu₁ hu₂ (decide_eq_true hlt₁) (decide_eq_true hlt₂) heq
      · rw [ite_eq_left hlt₁, ite_eq_right hlt₂, append_cancel_right_eq] at heq
        exact absurd heq
          (foataAux_gt_ne_foataAux_lt hu₁ hu₂ hlt₁ (lt_of_le_of_ne (not_lt.mp hlt₂) hlast₂))
      · rw [ite_eq_right hlt₁, ite_eq_left hlt₂, append_cancel_right_eq] at heq
        exact absurd heq.symm
          (foataAux_gt_ne_foataAux_lt hu₂ hu₁ hlt₂ (lt_of_le_of_ne (not_lt.mp hlt₁) hlast₁))
      · rw [ite_eq_right hlt₁, ite_eq_right hlt₂, append_cancel_right_eq] at heq
        exact foataAux_injective_of_getLast hu₁ hu₂
          (decide_eq_true (lt_of_le_of_ne (not_lt.mp hlt₁) hlast₁))
          (decide_eq_true (lt_of_le_of_ne (not_lt.mp hlt₂) hlast₂)) heq

/-- **Injectivity of `foataWord` on duplicate-free words**: if `l₁.Nodup`, `l₂.Nodup`, and
`foataWord l₁ = foataWord l₂`, then `l₁ = l₂`. -/
theorem foataWord_injective_of_nodup {l₁ : List α} :
    ∀ {l₂ : List α}, l₁.Nodup → l₂.Nodup → foataWord l₁ = foataWord l₂ → l₁ = l₂ := by
  induction l₁ using _root_.List.reverseRecOn with
  | nil => intro l₂ _ _ heq; exact (foataWord_eq_nil_iff.mp heq.symm).symm
  | append_singleton w₁ x₁ ih =>
    intro l₂ hl₁ hl₂ heq
    induction l₂ using _root_.List.reverseRecOn with
    | nil =>
      exact absurd (foataWord_eq_nil_iff.mp heq)
        (append_ne_nil_of_right_ne_nil w₁ (cons_ne_nil x₁ []))
    | append_singleton w₂ x₂ _ =>
      have hx : x₁ = x₂ := by
        simpa only [foataWord_concat, getLast?_eq_some_getLast (foataStep_ne_nil _ _),
          getLast_foataStep, Option.some.injEq] using congrArg (fun l ↦ l.getLast?) heq
      subst hx
      rw [nodup_append] at hl₁ hl₂
      rw [foataWord_concat, foataWord_concat] at heq
      have hu := foataStep_injective_of_forall_ne
        (fun y hy hxy ↦ hl₁.2.2 y (mem_foataWord.mp hy) x₁ (mem_singleton_self x₁) hxy)
        (fun y hy hxy ↦ hl₂.2.2 y (mem_foataWord.mp hy) x₁ (mem_singleton_self x₁) hxy) heq
      rw [ih hl₁.1 hl₂.1 hu]

private lemma filter_single_of_perm_of_notMem {u v : List α} {x₁ x₂ : α}
    (hperm : v.Perm u) (hx₂ : x₂ ∉ u) :
    v.filter (fun z ↦ decide (z = x₁ ∨ z = x₂)) =
      u.filter (fun z ↦ decide (z = x₁ ∨ z = x₂)) := by
  let q : α → Bool := fun z ↦ decide (z = x₁ ∨ z = x₂)
  have hfperm : (v.filter q).Perm (u.filter q) := hperm.filter q
  have hall_v : ∀ z ∈ v.filter q, z = x₁ := fun z hz ↦
    (of_decide_eq_true (mem_filter.mp hz).2).resolve_right fun h ↦
      hx₂ (h ▸ hperm.mem_iff.mp (mem_filter.mp hz).1)
  have hall_u : ∀ z ∈ u.filter q, z = x₁ := fun z hz ↦
    (of_decide_eq_true (mem_filter.mp hz).2).resolve_right fun h ↦
      hx₂ (h ▸ (mem_filter.mp hz).1)
  rw [eq_replicate_iff.mpr ⟨rfl, hall_v⟩, eq_replicate_iff.mpr ⟨rfl, hall_u⟩, hfperm.length_eq]

private lemma filter_pair_eq_of_perm_of_notMem {u v : List α} {x₁ x₂ : α}
    (hperm : v.Perm u) (hx : x₁ ∉ u ∨ x₂ ∉ u) :
    v.filter (fun z ↦ decide (z = x₁ ∨ z = x₂)) =
      u.filter (fun z ↦ decide (z = x₁ ∨ z = x₂)) := by
  rcases hx with hx₁ | hx₂
  · simpa only [or_comm] using filter_single_of_perm_of_notMem (x₁ := x₂) (x₂ := x₁) hperm hx₁
  · exact filter_single_of_perm_of_notMem hperm hx₂

/-- **Unseparated two-letter subword preservation**: if `l` is duplicate-free and contains no
element strictly between `x₁` and `x₂`, then `foataWord l` preserves the two-letter subword on
`{x₁, x₂}`. -/
theorem filter_pair_foataWord_of_nodup {l : List α} {x₁ x₂ : α} (hl : l.Nodup)
    (hsep : ∀ x ∈ l, ¬ ((x₁ < x ∧ x < x₂) ∨ (x₂ < x ∧ x < x₁))) :
    (foataWord l).filter (fun z ↦ decide (z = x₁ ∨ z = x₂)) =
      l.filter (fun z ↦ decide (z = x₁ ∨ z = x₂)) := by
  induction l using _root_.List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    obtain ⟨hw, _, hdisj⟩ := nodup_append.mp hl
    have ihw := ih hw fun y hy ↦ hsep y (mem_append_left [x] hy)
    have hx_not_u : x ∉ foataWord w := fun hxu ↦
      hdisj x (mem_foataWord.mp hxu) x (mem_singleton_self x) rfl
    rw [foataWord_concat]
    rcases eq_or_ne (foataWord w) [] with hu | hu
    · rw [foataWord_eq_nil_iff.mp hu]; rfl
    · rw [foataStep_def, dite_eq_right hu]
      have hlast_ne : (foataWord w).getLast hu ≠ x := fun heq ↦ hx_not_u (heq ▸ getLast_mem hu)
      by_cases hx_mem : x = x₁ ∨ x = x₂
      · have hnot : x₁ ∉ foataWord w ∨ x₂ ∉ foataWord w :=
          hx_mem.imp (fun h : x = x₁ ↦ h ▸ hx_not_u) (fun h : x = x₂ ↦ h ▸ hx_not_u)
        split_ifs <;>
          rw [filter_append, filter_pair_eq_of_perm_of_notMem (perm_foataAux _ _) hnot, ihw,
            filter_append]
      · push Not at hx_mem
        have hx_sep := hsep x (mem_append_right w (mem_singleton_self x))
        have hgt_eq : decide (x < x₁) = decide (x < x₂) := decide_eq_decide.mpr
          ⟨fun h₁ ↦ by_contra fun h₂ ↦
              hx_sep (Or.inr ⟨lt_of_le_of_ne (not_lt.mp h₂) hx_mem.2.symm, h₁⟩),
            fun h₂ ↦ by_contra fun h₁ ↦
              hx_sep (Or.inl ⟨lt_of_le_of_ne (not_lt.mp h₁) hx_mem.1.symm, h₂⟩)⟩
        have hlt_eq : decide (x₁ < x) = decide (x₂ < x) := decide_eq_decide.mpr
          ⟨fun h₁ ↦ by_contra fun h₂ ↦
              hx_sep (Or.inl ⟨h₁, lt_of_le_of_ne (not_lt.mp h₂) hx_mem.2⟩),
            fun h₂ ↦ by_contra fun h₁ ↦
              hx_sep (Or.inr ⟨h₂, lt_of_le_of_ne (not_lt.mp h₁) hx_mem.1⟩)⟩
        split_ifs with hlt
        · rw [filter_append, filter_pair_foataAux_of_getLast hgt_eq hu (decide_eq_true hlt),
            ihw, filter_append]
        · rw [filter_append,
            filter_pair_foataAux_of_getLast hlt_eq hu
              (decide_eq_true (lt_of_le_of_ne (not_lt.mp hlt) hlast_ne)),
            ihw, filter_append]

end FoataWord

end PaperLib.List

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm
open PaperLib.List

/-! ### Word bridges, Foata's bijection, and the Foata–Schützenberger involution -/

section FoataPerm

variable {n : ℕ}

/-- The word inversion count of `σ.toWord` equals `PaperLib.Equiv.Perm.invCount σ`. -/
@[simp, grind =]
theorem wordInvCount_toWord (σ : Perm (Fin n)) :
    σ.toWord.wordInvCount = PaperLib.Equiv.Perm.invCount σ := by
  rw [_root_.List.wordInvCount_def, _root_.List.wordInversions_def, Finset.inversions_univ,
    PaperLib.Equiv.Perm.invCount_eq_card_filter]
  let e : Fin σ.toWord.length ≃ Fin n := finCongr σ.length_toWord
  have he_get : ∀ k : Fin σ.toWord.length, σ.toWord.get k = σ (e k) := fun k ↦ by
    rw [_root_.List.get_eq_getElem, getElem_toWord]; rfl
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_get] at hp ⊢
    exact ⟨Fin.lt_def.mpr hp.1, hp.2⟩
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    exact Prod.ext (e.injective (Prod.ext_iff.mp h).1) (e.injective (Prod.ext_iff.mp h).2)
  · intro ⟨i, j⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(e.symm i, e.symm j), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_get, Equiv.apply_symm_apply]
    exact ⟨Fin.lt_def.mpr hq.1, hq.2⟩

/-- The word major index of `σ.toWord` equals `σ.majorIndex`. -/
@[simp, grind =]
theorem wordMajorIndex_toWord (σ : Perm (Fin n)) : wordMajorIndex σ.toWord = σ.majorIndex := by
  rw [PaperLib.List.wordMajorIndex_def, majorIndex_def]
  let e : Fin σ.toWord.length ≃ Fin n := finCongr σ.length_toWord
  have he_iff : ∀ k : Fin σ.toWord.length,
      (∃ h : (k : ℕ) + 1 < σ.toWord.length, σ.toWord[(k : ℕ) + 1] < σ.toWord[(k : ℕ)]) ↔
        e k ∈ σ.descentSet := by
    intro k
    rw [mem_descentSet_iff, isDescentAt_iff]
    simp only [getElem_toWord, e, finCongr_apply, Fin.val_cast]
    refine ⟨fun ⟨h, hlt⟩ ↦ ⟨by have := σ.length_toWord; omega, ?_⟩,
      fun ⟨h, hlt⟩ ↦ ⟨by have := σ.length_toWord; omega, ?_⟩⟩ <;>
    · convert hlt using 2; ext; rfl
  refine Finset.sum_bij (fun i _ ↦ e i)
    (fun i hi ↦ (he_iff i).mp (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rwa [he_iff, e.apply_symm_apply]⟩, e.apply_symm_apply j⟩)
    (fun i _ ↦ by simp [e])

/-- Foata's second fundamental transformation $\Phi(\sigma)$ on `Perm (Fin n)`, defined via the
one-line word transformation `PaperLib.List.foataWord`. -/
def foataPerm (σ : Perm (Fin n)) : Perm (Fin n) :=
  ofWord (foataWord σ.toWord) ((perm_foataWord σ.toWord).trans σ.perm_toWord_finRange)

/-- Definitional expansion of `PaperLib.Equiv.Perm.foataPerm`. -/
theorem foataPerm_def (σ : Perm (Fin n)) :
    foataPerm σ =
      ofWord (foataWord σ.toWord) ((perm_foataWord σ.toWord).trans σ.perm_toWord_finRange) := by
  rfl

@[simp, grind =]
theorem toWord_foataPerm (σ : Perm (Fin n)) : (foataPerm σ).toWord = foataWord σ.toWord :=
  toWord_ofWord _ _

/-- **Major-to-inversion identity**: Foata's transformation sends `majorIndex` to `invCount`. -/
@[simp, grind =]
theorem invCount_foataPerm (σ : Perm (Fin n)) :
    PaperLib.Equiv.Perm.invCount (foataPerm σ) = σ.majorIndex := by
  rw [← wordInvCount_toWord, toWord_foataPerm, wordInvCount_foataWord σ.nodup_toWord,
    wordMajorIndex_toWord]

variable (n) in
/-- Foata's transformation fixes the identity permutation `1 : Perm (Fin n)`. -/
@[simp, grind =]
theorem foataPerm_one : foataPerm (1 : Perm (Fin n)) = 1 := by
  rw [← PaperLib.Equiv.Perm.invCount_eq_zero_iff, invCount_foataPerm, majorIndex_perm_one]

/-- Foata's transformation preserves the final entry `Fin.last n` on `Perm (Fin (n + 1))`. -/
@[simp, grind =]
theorem foataPerm_last (σ : Perm (Fin (n + 1))) :
    foataPerm σ (Fin.last n) = σ (Fin.last n) := by
  have hne : σ.toWord ≠ [] := _root_.List.length_pos_iff.mp (σ.length_toWord.symm ▸ Nat.succ_pos n)
  have hne' : foataWord σ.toWord ≠ [] := mt foataWord_eq_nil_iff.mp hne
  have hlast := getLast_foataWord hne
  rw [_root_.List.getLast_eq_getElem hne', _root_.List.getLast_eq_getElem hne] at hlast
  rw [foataPerm_def, ofWord_apply]
  convert hlast using 2
  · simp [Fin.val_last]
  · rw [getElem_toWord]; congr 1; ext; simp [Fin.val_last]

/-- Foata's transformation is injective on `Perm (Fin n)`. -/
theorem foataPerm_injective : Function.Injective (foataPerm (n := n)) := fun σ₁ σ₂ heq ↦
  toWord_injective <| foataWord_injective_of_nodup σ₁.nodup_toWord σ₂.nodup_toWord <| by
    rw [← toWord_foataPerm, ← toWord_foataPerm, heq]

/-- Foata's transformation is bijective on `Perm (Fin n)`. -/
theorem foataPerm_bijective : Function.Bijective (foataPerm (n := n)) :=
  (Fintype.bijective_iff_injective_and_card foataPerm).mpr ⟨foataPerm_injective, rfl⟩

/-- Foata's second fundamental transformation bundled as a bijection
`Perm (Fin n) ≃ Perm (Fin n)`. -/
noncomputable def foataEquiv (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) :=
  Equiv.ofBijective foataPerm foataPerm_bijective

@[simp, grind =] theorem foataEquiv_apply (n : ℕ) (σ : Perm (Fin n)) :
    foataEquiv n σ = foataPerm σ := by rfl

/-- `PaperLib.Equiv.Perm.foataEquiv n` fixes the identity permutation `1`. -/
@[grind =] theorem foataEquiv_one (n : ℕ) : foataEquiv n 1 = 1 := foataPerm_one n

@[simp] theorem foataEquiv_symm_one (n : ℕ) : (foataEquiv n).symm 1 = 1 :=
  (foataEquiv n).symm_apply_eq.mpr (foataEquiv_one n).symm

@[simp] theorem foataPerm_foataEquiv_symm (n : ℕ) (σ : Perm (Fin n)) :
    foataPerm ((foataEquiv n).symm σ) = σ := (foataEquiv n).apply_symm_apply σ

@[simp] theorem foataEquiv_symm_foataPerm (n : ℕ) (σ : Perm (Fin n)) :
    (foataEquiv n).symm (foataPerm σ) = σ := (foataEquiv n).symm_apply_apply σ

/-- `PaperLib.Equiv.Perm.foataEquiv n` sends `majorIndex` to `invCount`. -/
@[grind =] theorem invCount_foataEquiv (n : ℕ) (σ : Perm (Fin n)) :
    PaperLib.Equiv.Perm.invCount (foataEquiv n σ) = σ.majorIndex := invCount_foataPerm σ

private lemma filter_finRange_pair_of_lt {m : ℕ} {i₁ i₂ : Fin m} (hlt : i₁ < i₂) :
    (_root_.List.finRange m).filter (fun i ↦ decide (i = i₁ ∨ i = i₂)) = [i₁, i₂] := by
  have hperm :
      ((_root_.List.finRange m).filter (fun i ↦ decide (i = i₁ ∨ i = i₂))).Perm [i₁, i₂] := by
    rw [_root_.List.perm_ext_iff_of_nodup ((_root_.List.nodup_finRange m).filter _)
      (by simp [hlt.ne])]
    intro x; simp [_root_.List.mem_finRange]
  exact hperm.eq_of_pairwise' ((_root_.List.pairwise_lt_finRange m).filter _) (by simp [hlt])

private lemma filter_pair_toWord_eq_swap_iff {m : ℕ} (τ : Perm (Fin (m + 1))) (j : Fin m) :
    τ.toWord.filter (fun z ↦ decide (z = j.castSucc ∨ z = j.succ)) = [j.succ, j.castSucc] ↔
      τ⁻¹ j.succ < τ⁻¹ j.castSucc := by
  let p : Fin (m + 1) → Bool := fun z ↦ decide (z = j.castSucc ∨ z = j.succ)
  have hne : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  rw [toWord_def, _root_.List.filter_map]
  let i₁ : Fin (m + 1) := τ⁻¹ j.castSucc
  let i₂ : Fin (m + 1) := τ⁻¹ j.succ
  have hi₁ : τ i₁ = j.castSucc := τ.apply_symm_apply j.castSucc
  have hi₂ : τ i₂ = j.succ := τ.apply_symm_apply j.succ
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (hi₁ ▸ hi₂ ▸ congrArg τ h)
  have hpred : ∀ i : Fin (m + 1), (p ∘ τ) i = decide (i = i₁ ∨ i = i₂) := fun i ↦ by
    simp only [Function.comp_apply, p, decide_eq_decide]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (τ.injective (h1.trans hi₁.symm)))
        (fun h2 ↦ Or.inr (τ.injective (h2.trans hi₂.symm))),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (h1 ▸ hi₁)) (fun h2 ↦ Or.inr (h2 ▸ hi₂))⟩
  rw [_root_.List.filter_congr fun i _ ↦ hpred i]
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · rw [filter_finRange_pair_of_lt hlt, _root_.List.map_cons, _root_.List.map_cons,
      _root_.List.map_nil, hi₁, hi₂]
    exact ⟨fun h ↦ absurd (_root_.List.cons.inj h).1 hne, fun h ↦ absurd h (not_lt.mpr hlt.le)⟩
  · have hswap : (_root_.List.finRange (m + 1)).filter (fun i ↦ decide (i = i₁ ∨ i = i₂)) =
        [i₂, i₁] := by
      simpa only [or_comm] using filter_finRange_pair_of_lt hgt
    rw [hswap, _root_.List.map_cons, _root_.List.map_cons, _root_.List.map_nil, hi₁, hi₂]
    exact ⟨fun _ ↦ hgt, fun _ ↦ rfl⟩

/-- **Foata–Schützenberger inverse-descent invariance**: Foata's transformation preserves the
descent set of the inverse permutation. -/
@[simp, grind =]
theorem descentSet_inv_foataPerm (σ : Perm (Fin n)) :
    (foataPerm σ)⁻¹.descentSet = σ⁻¹.descentSet := by
  rcases n with _ | m
  · simp
  · ext i
    refine Fin.lastCases (by simp [Fin.val_last]) (fun j ↦ ?_) i
    rw [castSucc_mem_descentSet_iff, castSucc_mem_descentSet_iff,
      ← filter_pair_toWord_eq_swap_iff, ← filter_pair_toWord_eq_swap_iff, toWord_foataPerm,
      filter_pair_foataWord_of_nodup σ.nodup_toWord]
    rintro x _ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [Fin.lt_def, Fin.val_castSucc] at h1; rw [Fin.lt_def, Fin.val_succ] at h2; omega
    · exact absurd (h1.trans h2) (not_lt.mpr Fin.castSucc_lt_succ.le)

/-- Foata's transformation preserves the descent count of the inverse permutation. -/
@[simp, grind =]
theorem descentCount_inv_foataPerm (σ : Perm (Fin n)) :
    (foataPerm σ)⁻¹.descentCount = σ⁻¹.descentCount := by
  rw [descentCount_def, descentSet_inv_foataPerm, ← descentCount_def]

/-- Foata's transformation preserves the major index of the inverse permutation. -/
@[simp, grind =]
theorem majorIndex_inv_foataPerm (σ : Perm (Fin n)) :
    (foataPerm σ)⁻¹.majorIndex = σ⁻¹.majorIndex := by
  rw [majorIndex_def, descentSet_inv_foataPerm, ← majorIndex_def]

/-- `PaperLib.Equiv.Perm.foataEquiv n` preserves the descent set of the inverse permutation. -/
@[grind =]
theorem descentSet_inv_foataEquiv (n : ℕ) (σ : Perm (Fin n)) :
    (foataEquiv n σ)⁻¹.descentSet = σ⁻¹.descentSet :=
  descentSet_inv_foataPerm σ

/-- `PaperLib.Equiv.Perm.foataEquiv n` preserves the major index of the inverse permutation. -/
@[grind =]
theorem majorIndex_inv_foataEquiv (n : ℕ) (σ : Perm (Fin n)) :
    (foataEquiv n σ)⁻¹.majorIndex = σ⁻¹.majorIndex :=
  majorIndex_inv_foataPerm σ

/-- The **Foata–Schützenberger involution**
$\iota(\sigma) = (\Phi((\Phi^{-1}(\sigma^{-1}))^{-1}))^{-1}$ on `Perm (Fin n)`, simultaneously
exchanging `invCount` and `majorIndex`. -/
noncomputable def foataSymmPerm (σ : Perm (Fin n)) : Perm (Fin n) :=
  (foataEquiv n (((foataEquiv n).symm σ⁻¹)⁻¹))⁻¹

/-- Definitional expansion of `PaperLib.Equiv.Perm.foataSymmPerm`. -/
theorem foataSymmPerm_def (σ : Perm (Fin n)) :
    foataSymmPerm σ = (foataEquiv n (((foataEquiv n).symm σ⁻¹)⁻¹))⁻¹ := by rfl

variable (n) in
/-- The Foata–Schützenberger involution fixes the identity permutation `1`. -/
@[simp, grind =]
theorem foataSymmPerm_one : foataSymmPerm (1 : Perm (Fin n)) = 1 := by
  simp [foataSymmPerm_def]

/-- `PaperLib.Equiv.Perm.foataSymmPerm` is an involution on `Perm (Fin n)`. -/
@[simp, grind =]
theorem foataSymmPerm_foataSymmPerm (σ : Perm (Fin n)) :
    foataSymmPerm (foataSymmPerm σ) = σ := by
  simp [foataSymmPerm_def]

/-- The Foata–Schützenberger involution sends `majorIndex` to `invCount`. -/
@[simp, grind =]
theorem invCount_foataSymmPerm (σ : Perm (Fin n)) :
    PaperLib.Equiv.Perm.invCount (foataSymmPerm σ) = σ.majorIndex := by
  rw [foataSymmPerm_def, PaperLib.Equiv.Perm.invCount_inv, invCount_foataEquiv,
    ← majorIndex_inv_foataEquiv, (foataEquiv n).apply_symm_apply σ⁻¹, inv_inv]

/-- The Foata–Schützenberger involution sends `invCount` to `majorIndex`. -/
@[simp, grind =]
theorem majorIndex_foataSymmPerm (σ : Perm (Fin n)) :
    (foataSymmPerm σ).majorIndex = PaperLib.Equiv.Perm.invCount σ := by
  rw [foataSymmPerm_def, majorIndex_inv_foataEquiv, inv_inv, ← invCount_foataEquiv n,
    (foataEquiv n).apply_symm_apply σ⁻¹, PaperLib.Equiv.Perm.invCount_inv]

/-- The Foata–Schützenberger involution bundled as a self-inverse equivalence on `Perm (Fin n)`. -/
noncomputable def foataSymmEquiv (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) where
  toFun := foataSymmPerm
  invFun := foataSymmPerm
  left_inv := foataSymmPerm_foataSymmPerm
  right_inv := foataSymmPerm_foataSymmPerm

@[simp, grind =] theorem foataSymmEquiv_apply (n : ℕ) (σ : Perm (Fin n)) :
    foataSymmEquiv n σ = foataSymmPerm σ := by rfl

@[simp] theorem foataSymmEquiv_symm (n : ℕ) :
    (foataSymmEquiv n).symm = foataSymmEquiv n := by rfl

end FoataPerm

/-! ### Symmetric joint distribution of `(invCount, majorIndex)` -/

section JointSymmetry

/-- **Foata–Schützenberger joint symmetry** (additive monoid form): summing any two-variable
function `f (PaperLib.Equiv.Perm.invCount σ) σ.majorIndex` over `Perm (Fin n)` is invariant under
swapping the two arguments of `f`. -/
theorem sum_invCount_majorIndex_comm {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ σ : Perm (Fin n), f (PaperLib.Equiv.Perm.invCount σ) σ.majorIndex) =
      ∑ σ : Perm (Fin n), f σ.majorIndex (PaperLib.Equiv.Perm.invCount σ) := by
  rw [← (foataSymmEquiv n).sum_comp]
  refine Fintype.sum_congr _ _ fun σ ↦ ?_
  rw [foataSymmEquiv_apply, invCount_foataSymmPerm, majorIndex_foataSymmPerm]

/-- **Bivariate `(q, t)`-generating polynomial symmetry** of `(invCount, majorIndex)` on
`Perm (Fin n)` over any commutative semiring `R`. -/
theorem sum_pow_invCount_mul_pow_majorIndex_comm {R : Type*} [CommSemiring R] (q t : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ PaperLib.Equiv.Perm.invCount σ * t ^ σ.majorIndex) =
      ∑ σ : Perm (Fin n), q ^ σ.majorIndex * t ^ PaperLib.Equiv.Perm.invCount σ :=
  sum_invCount_majorIndex_comm n (fun a b ↦ q ^ a * t ^ b)

/-- **Joint fiberwise symmetry** of `(invCount, majorIndex)` on `Perm (Fin n)` for natural-number
parameters `k, k' : ℕ`. -/
theorem card_filter_invCount_and_majorIndex_comm (n k k' : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦
        PaperLib.Equiv.Perm.invCount σ = k ∧ σ.majorIndex = k').card =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦
        PaperLib.Equiv.Perm.invCount σ = k' ∧ σ.majorIndex = k).card := by
  refine Finset.card_bij (fun σ _ ↦ foataSymmPerm σ)
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (invCount_foataSymmPerm σ).trans (Finset.mem_filter.mp hσ).2.2,
      (majorIndex_foataSymmPerm σ).trans (Finset.mem_filter.mp hσ).2.1⟩)
    (fun _ _ _ _ h ↦ (foataSymmEquiv n).injective h)
    (fun τ hτ ↦ ⟨foataSymmPerm τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (invCount_foataSymmPerm τ).trans (Finset.mem_filter.mp hτ).2.2,
      (majorIndex_foataSymmPerm τ).trans (Finset.mem_filter.mp hτ).2.1⟩,
      foataSymmPerm_foataSymmPerm τ⟩)

/-- **Joint fiberwise symmetry** of `(invCount, majorIndex)` on `Perm (Fin n)` for integer
parameters `k, k' : ℤ`. -/
theorem card_filter_invCount_and_majorIndex_int_comm (n : ℕ) (k k' : ℤ) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦
        (PaperLib.Equiv.Perm.invCount σ : ℤ) = k ∧ (σ.majorIndex : ℤ) = k').card =
      (Finset.univ.filter fun σ : Perm (Fin n) ↦
        (PaperLib.Equiv.Perm.invCount σ : ℤ) = k' ∧ (σ.majorIndex : ℤ) = k).card := by
  by_cases hk : 0 ≤ k <;> by_cases hk' : 0 ≤ k'
  · lift k to ℕ using hk; lift k' to ℕ using hk'
    simpa only [Nat.cast_inj] using card_filter_invCount_and_majorIndex_comm n k k'
  · rw [Finset.card_eq_zero.mpr, Finset.card_eq_zero.mpr] <;>
      exact Finset.filter_eq_empty_iff.mpr fun σ _ h ↦ by omega
  · rw [Finset.card_eq_zero.mpr, Finset.card_eq_zero.mpr] <;>
      exact Finset.filter_eq_empty_iff.mpr fun σ _ h ↦ by omega
  · rw [Finset.card_eq_zero.mpr, Finset.card_eq_zero.mpr] <;>
      exact Finset.filter_eq_empty_iff.mpr fun σ _ h ↦ by omega

end JointSymmetry

/-! ### Concrete witnesses on `Fin 3` -/

section Witnesses

example :
    let σ₁ : Perm (Fin 3) := Equiv.swap 1 2
    let σ₂ : Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
    σ₁.toWord = [0, 2, 1] ∧
      σ₂.toWord = [2, 0, 1] ∧
      foataPerm σ₁ = σ₂ ∧
      foataPerm σ₂ = σ₁ ∧
      foataSymmPerm σ₁ = σ₂ ∧
      foataSymmPerm σ₂ = σ₁ ∧
      (Finset.univ.filter fun σ : Perm (Fin 3) ↦
        PaperLib.Equiv.Perm.invCount σ = 1 ∧ σ.majorIndex = 2).card = 1 ∧
      (Finset.univ.filter fun σ : Perm (Fin 3) ↦
        PaperLib.Equiv.Perm.invCount σ = 2 ∧ σ.majorIndex = 1).card = 1 := by
  intro σ₁ σ₂
  have h1 : σ₁.toWord = [0, 2, 1] := by decide
  have h2 : σ₂.toWord = [2, 0, 1] := by decide
  have hf1 : foataPerm σ₁ = σ₂ := toWord_injective (by rw [toWord_foataPerm, h1, h2]; decide)
  have hf2 : foataPerm σ₂ = σ₁ := toWord_injective (by rw [toWord_foataPerm, h1, h2]; decide)
  have hinv1 : σ₁⁻¹ = σ₁ := by decide
  have hinv2 : σ₂⁻¹ = Equiv.swap 0 2 * Equiv.swap 0 1 := by decide
  have hf_inv2 : foataPerm (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) =
      Equiv.swap 0 2 * Equiv.swap 0 1 :=
    toWord_injective (by rw [toWord_foataPerm]; decide)
  have hs1 : foataSymmPerm σ₁ = σ₂ := by
    rw [foataSymmPerm_def, hinv1, (foataEquiv 3).symm_apply_eq.mpr hf2.symm, hinv2,
      foataEquiv_apply, hf_inv2, ← hinv2, inv_inv]
  have hs2 : foataSymmPerm σ₂ = σ₁ := by rw [← hs1, foataSymmPerm_foataSymmPerm]
  have hc1 : (Finset.univ.filter fun σ : Perm (Fin 3) ↦
      PaperLib.Equiv.Perm.invCount σ = 1 ∧ σ.majorIndex = 2).card = 1 := by
    simp_rw [PaperLib.Equiv.Perm.invCount_eq_card_filter, majorIndex_def]; decide
  exact ⟨h1, h2, hf1, hf2, hs1, hs2, hc1,
    (card_filter_invCount_and_majorIndex_comm 3 2 1).trans hc1⟩

end Witnesses

end PaperLib.Equiv.Perm
