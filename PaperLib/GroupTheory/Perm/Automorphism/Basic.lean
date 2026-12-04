module

public import PaperLib.GroupTheory.Automorphism.Outer
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Automorphisms of Finite Symmetric Groups: Normal Subgroups, Centralizers, and Involutions

This module develops the foundational automorphism theory of finite symmetric groups:
1. Classification of normal subgroups of `Equiv.Perm α` (`5 ≤ Nat.card α`) and triviality of
   `Subgroup.center (Equiv.Perm α)` (`3 ≤ Nat.card α`).
2. Centralizer of the tail adjacent transpositions `s_k` (`2 ≤ k`) in `Equiv.Perm (Fin n)`
   (`5 ≤ n`).
3. Exact fiberwise enumeration of involution conjugacy classes (`Multiset.replicate k 2`) via
   `involutionOfEmbedding`, class-size dominance over transpositions for `(n, k) ≠ (6, 3)`, and
   transposition preservation for `5 ≤ n` with `n ≠ 6`.
4. Characterization of maximal pairwise non-commuting swap stars of size `n - 1` (`5 ≤ n`),
   proving that every swap-preserving automorphism is inner, and hence `MulAut.conj` is surjective
   and `MulAut.OutAut (Equiv.Perm (Fin n))` is a subsingleton for `5 ≤ n` with `n ≠ 6`.

## Main declarations

- `Equiv.Perm.normal_eq_bot_or_alternating_or_top_of_five_le`,
  `Equiv.Perm.normal_eq_bot_or_alternating_or_top`, `Equiv.Perm.center_eq_bot_of_three_le`:
  normal subgroup classification for `5 ≤ n` and trivial center for `3 ≤ n`.
- `Equiv.Perm.tailTranspositions`, `Equiv.Perm.tailTranspositions_def`,
  `Equiv.Perm.mem_tailTranspositions_iff`, `Equiv.Perm.centralizer_tailTranspositions_eq`:
  centralizer of tail adjacent transpositions.
- `Equiv.Perm.orderOf_eq_two_iff_cycleType_eq_replicate`,
  `Equiv.Perm.isSwap_iff_cycleType_eq_singleton_two`, `Equiv.Perm.orderOf_swap_eq_two`,
  `Equiv.Perm.involutionOfEmbedding`, `Equiv.Perm.cycleType_involutionOfEmbedding`,
  `Equiv.Perm.card_filter_cycleType_eq_replicate_two_mul`,
  `Equiv.Perm.card_filter_cycleType_eq_singleton_two_lt_replicate`,
  `Equiv.Perm.card_cycleType_singleton_two_eq_of_mulAut`,
  `Equiv.Perm.mulAut_isSwap_of_isSwap`, `Equiv.Perm.exists_conj_eq_of_forall_isSwap`,
  `Equiv.Perm.conj_surjective_of_five_le_of_ne_six`,
  `Equiv.Perm.subsingleton_outAut_of_five_le_of_ne_six`: involution counting, transposition
  preservation, and completeness of `Equiv.Perm (Fin n)` for `5 ≤ n` with `n ≠ 6`.
-/

@[expose] public section

namespace Equiv.Perm

/-! ### 1. Normal subgroups and center of finite symmetric groups -/

section NormalSubgroups

/-- Any normal subgroup of `Equiv.Perm α` with `5 ≤ Nat.card α` is `⊥`, `alternatingGroup α`, or
`⊤`. -/
theorem normal_eq_bot_or_alternating_or_top_of_five_le {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 5 ≤ Nat.card α) (N : Subgroup (Perm α)) [N.Normal] :
    N = ⊥ ∨ N = alternatingGroup α ∨ N = ⊤ := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    have hnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hbot
    have hdvd := Subgroup.index_dvd_of_le (Equiv.Perm.alternatingGroup_le_of_normal hα hnt)
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [← Nat.card_eq_fintype_card]; omega)
    rw [alternatingGroup.index_eq_two] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact Or.inr (Subgroup.index_eq_one.mp h1)
    · exact Or.inl (Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2)

/-- For `5 ≤ n`, every normal subgroup of `Equiv.Perm (Fin n)` is `⊥`,
`alternatingGroup (Fin n)`, or `⊤`. -/
theorem normal_eq_bot_or_alternating_or_top {n : ℕ} (hn : 5 ≤ n)
    (N : Subgroup (Perm (Fin n))) [N.Normal] :
    N = ⊥ ∨ N = alternatingGroup (Fin n) ∨ N = ⊤ :=
  normal_eq_bot_or_alternating_or_top_of_five_le (by simpa using hn) N

/-- For `3 ≤ Nat.card α`, the center of `Equiv.Perm α` is trivial. -/
theorem center_eq_bot_of_three_le {α : Type*} [Finite α] (hα : 3 ≤ Nat.card α) :
    Subgroup.center (Perm α) = ⊥ := by
  classical
  cases nonempty_fintype α
  rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]; ext a; change g a = a; by_contra ha
  have hlt : ({a, g a} : Finset α).card < Fintype.card α := by
    rw [Finset.card_pair (Ne.symm ha), ← Nat.card_eq_fintype_card]; omega
  obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hc
  have hev := DFunLike.congr_fun (Subgroup.mem_center_iff.mp hg (Equiv.swap (g a) c)) a
  rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hc.1),
    Equiv.swap_apply_left] at hev
  exact hc.2 hev

end NormalSubgroups

/-! ### 2. Centralizer of tail adjacent transpositions -/

section TailCentralizer

/-- The set of tail adjacent transpositions `s_k = (k, k+1)` with `2 ≤ k` in
`Equiv.Perm (Fin n)`. -/
def tailTranspositions (n : ℕ) : Set (Perm (Fin n)) :=
  {σ | ∃ k : Fin (n - 1), 2 ≤ (k : ℕ) ∧ σ = TauCeti.BraidGroup.transposition k}

/-- Definitional unfolding of `Equiv.Perm.tailTranspositions`. -/
theorem tailTranspositions_def (n : ℕ) :
    tailTranspositions n =
      {σ | ∃ k : Fin (n - 1), 2 ≤ (k : ℕ) ∧ σ = TauCeti.BraidGroup.transposition k} := rfl

/-- Membership characterization for `Equiv.Perm.tailTranspositions`. -/
@[simp, grind =]
theorem mem_tailTranspositions_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ tailTranspositions n ↔
      ∃ k : Fin (n - 1), 2 ≤ (k : ℕ) ∧ σ = TauCeti.BraidGroup.transposition k := Iff.rfl

private lemma conj_swap_eq {α : Type*} [DecidableEq α] (g : Perm α) (a b : α) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  ext x; rw [Perm.mul_apply, Perm.mul_apply, Perm.coe_inv]
  by_cases h1 : x = g a
  · subst h1; simp
  · by_cases h2 : x = g b
    · subst h2; simp
    · have h1' : g.symm x ≠ a := fun h ↦ h1 (by simp [← h])
      have h2' : g.symm x ≠ b := fun h ↦ h2 (by simp [← h])
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.apply_symm_apply]

private lemma commute_swap_iff_pair_eq {α : Type*} [DecidableEq α] (σ : Perm α) {a b : α}
    (hab : a ≠ b) :
    Commute σ (Equiv.swap a b) ↔ (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a) := by
  constructor
  · intro hc
    have hconj : Equiv.swap (σ a) (σ b) = Equiv.swap a b := by
      rw [← conj_swap_eq, hc.eq, mul_inv_cancel_right]
    have ha : σ a = a ∨ σ a = b := by
      have h := DFunLike.congr_fun hconj (σ a); rw [Equiv.swap_apply_left] at h
      by_cases h1 : σ a = a
      · exact Or.inl h1
      · by_cases h2 : σ a = b
        · exact Or.inr h2
        · exfalso; rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at h; exact σ.injective.ne hab.symm h
    have hb : σ b = a ∨ σ b = b := by
      have h := DFunLike.congr_fun hconj (σ b); rw [Equiv.swap_apply_right] at h
      by_cases h1 : σ b = a
      · exact Or.inl h1
      · by_cases h2 : σ b = b
        · exact Or.inr h2
        · exfalso; rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at h; exact σ.injective.ne hab h
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (σ.injective (ha.trans hb.symm)) hab
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (σ.injective (ha.trans hb.symm)) hab
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, conj_swap_eq, ha, hb]
    · rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, conj_swap_eq, ha, hb, Equiv.swap_comm]

private lemma fixes_tail_of_mem_centralizer_tailTranspositions {n : ℕ} (hn : 5 ≤ n)
    {σ : Perm (Fin n)} (hσ : σ ∈ Subgroup.centralizer (tailTranspositions n))
    (x : Fin n) (hx : 2 ≤ (x : ℕ)) : σ x = x := by
  have hadj : ∀ (k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 < n),
      (σ ⟨k, by omega⟩ = ⟨k, by omega⟩ ∧ σ ⟨k + 1, hkn⟩ = ⟨k + 1, hkn⟩) ∨
        (σ ⟨k, by omega⟩ = ⟨k + 1, hkn⟩ ∧ σ ⟨k + 1, hkn⟩ = ⟨k, by omega⟩) := by
    intro k hk hkn
    let kf : Fin (n - 1) := ⟨k, by omega⟩
    have hcomm := (Subgroup.mem_centralizer_iff.mp hσ _ ⟨kf, hk, rfl⟩).symm
    rw [TauCeti.BraidGroup.transposition_eq_swap,
      show TauCeti.BraidGroup.strand kf = ⟨k, by omega⟩ from
        Fin.ext (TauCeti.BraidGroup.val_strand kf),
      show TauCeti.BraidGroup.strandSucc kf = ⟨k + 1, hkn⟩ from
        Fin.ext (TauCeti.BraidGroup.val_strandSucc kf)] at hcomm
    exact (commute_swap_iff_pair_eq σ (by simp [Fin.ext_iff])).mp hcomm
  have hmid : ∀ (y : Fin n), 3 ≤ (y : ℕ) → (y : ℕ) + 1 < n → σ y = y := by
    intro y hy1 hy2
    have hyeq : (⟨y.1 - 1 + 1, by omega⟩ : Fin n) = y := Fin.ext (by dsimp; omega)
    rcases hadj (y.1 - 1) (by omega) (by omega) with ⟨_, hA⟩ | ⟨_, hA⟩
    · exact hyeq ▸ hA
    · rcases hadj y.1 (by omega) hy2 with ⟨hB, _⟩ | ⟨hB, _⟩
      · exact hB
      · exfalso; have hv := congrArg Fin.val ((hyeq ▸ hA).symm.trans hB); simp at hv
  rcases eq_or_lt_of_le hx with hx2 | hx3
  · have h3 : σ ⟨3, by omega⟩ = ⟨3, by omega⟩ :=
      hmid ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rcases hadj 2 le_rfl (by omega) with ⟨h2, _⟩ | ⟨_, h23⟩
    · have hx2' : x = ⟨2, by omega⟩ := Fin.ext hx2.symm
      exact hx2' ▸ h2
    · exfalso; have hv := congrArg Fin.val (h23.symm.trans h3); simp at hv
  · by_cases hlast : (x : ℕ) + 1 < n
    · exact hmid x hx3 hlast
    · have hn2 : σ ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩ :=
        hmid ⟨n - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hn1 : (⟨n - 2 + 1, by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
      rcases hadj (n - 2) (by omega) (by omega) with ⟨_, hlast'⟩ | ⟨hlast', _⟩
      · exact hn1 ▸ hlast'
      · exfalso; have hv := congrArg Fin.val (hlast'.symm.trans hn2); simp at hv

/-- For `5 ≤ n` (with `[NeZero n]`), the centralizer of the tail adjacent transpositions
`s_k` (`2 ≤ k`) in `Equiv.Perm (Fin n)` equals `Subgroup.zpowers (Equiv.swap 0 1)`. -/
theorem centralizer_tailTranspositions_eq {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    Subgroup.centralizer (tailTranspositions n) = Subgroup.zpowers (Equiv.swap (0 : Fin n) 1) := by
  have hv0 : ((0 : Fin n) : ℕ) = 0 := by simp
  have hv1 : ((1 : Fin n) : ℕ) = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  apply le_antisymm
  · intro σ hσ
    have hfix : ∀ x : Fin n, 2 ≤ (x : ℕ) → σ x = x :=
      fixes_tail_of_mem_centralizer_tailTranspositions hn hσ
    have hlt2 : ∀ i : Fin n, (i : ℕ) < 2 → (σ i : ℕ) < 2 := by
      intro i hi; by_contra! hge; have := σ.injective (hfix (σ i) hge); omega
    have hlt1 : (σ 1 : ℕ) < 2 := hlt2 1 (by rw [hv1]; omega)
    have hne10 : (σ 1 : ℕ) ≠ (σ 0 : ℕ) :=
      fun h ↦ σ.injective.ne (Fin.ext_iff.not.mpr (by rw [hv0, hv1]; omega)) (Fin.ext h)
    have h0 : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1 := by
      have := hlt2 0 (by rw [hv0]; omega); omega
    rcases h0 with h0 | h0
    · have h1 : σ 1 = 1 := Fin.ext (by rw [hv1]; omega)
      have hσ1 : σ = 1 := Equiv.ext fun x ↦ by
        by_cases hx : (x : ℕ) < 2
        · rcases (show (x : ℕ) = 0 ∨ (x : ℕ) = 1 by omega) with h | h
          · rw [show x = 0 from Fin.ext (h.trans hv0.symm)]; exact Fin.ext (h0.trans hv0.symm)
          · rw [show x = 1 from Fin.ext (h.trans hv1.symm)]; exact h1
        · exact hfix x (by omega)
      rw [hσ1]; exact Subgroup.one_mem _
    · have h1 : (σ 1 : ℕ) = 0 := by omega
      have hσswap : σ = Equiv.swap 0 1 := Equiv.ext fun x ↦ by
        by_cases hx : (x : ℕ) < 2
        · rcases (show (x : ℕ) = 0 ∨ (x : ℕ) = 1 by omega) with h | h
          · rw [show x = 0 from Fin.ext (h.trans hv0.symm), Equiv.swap_apply_left]
            exact Fin.ext (h0.trans hv1.symm)
          · rw [show x = 1 from Fin.ext (h.trans hv1.symm), Equiv.swap_apply_right]
            exact Fin.ext (h1.trans hv0.symm)
        · rw [hfix x (by omega), Equiv.swap_apply_of_ne_of_ne]
          · rw [ne_eq, Fin.ext_iff, hv0]; omega
          · rw [ne_eq, Fin.ext_iff, hv1]; omega
      rw [hσswap]; exact Subgroup.mem_zpowers _
  · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    rintro τ ⟨k, hk, rfl⟩
    have hkl : (k : ℕ) < n - 1 := k.isLt
    rw [TauCeti.BraidGroup.transposition_eq_swap]
    refine Perm.Disjoint.commute fun x ↦ ?_
    by_cases hx : (x : ℕ) < 2
    · left; refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rw [ne_eq, Fin.ext_iff, TauCeti.BraidGroup.val_strand]; omega
      · rw [ne_eq, Fin.ext_iff, TauCeti.BraidGroup.val_strandSucc]; omega
    · right; refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · rw [ne_eq, Fin.ext_iff, hv0]; omega
      · rw [ne_eq, Fin.ext_iff, hv1]; omega

end TailCentralizer

/-! ### 3. Involution conjugacy-class counts and transposition preservation -/

section InvolutionCounting

/-- Characterization of order-2 permutations via `cycleType = Multiset.replicate k 2`. -/
theorem orderOf_eq_two_iff_cycleType_eq_replicate {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) :
    orderOf σ = 2 ↔
      ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ Fintype.card α ∧ σ.cycleType = Multiset.replicate k 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hord
    have hct := Equiv.Perm.cycleType_of_pow_prime_eq_one (hord ▸ pow_orderOf_eq_one σ)
    have hpos : 1 ≤ σ.cycleType.card :=
      Nat.succ_le_of_lt (card_cycleType_pos.mpr fun h1 ↦ by simp [h1] at hord)
    have hsum : 2 * σ.cycleType.card ≤ Fintype.card α := by
      have hs := σ.sum_cycleType_le; rwa [hct, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hs
    exact ⟨σ.cycleType.card, hpos, hsum, hct⟩
  · rintro ⟨k, hk, _, hct⟩
    rw [← lcm_cycleType, hct]
    exact Nat.dvd_antisymm
      (Multiset.lcm_dvd.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx])
      (Multiset.dvd_lcm (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))

/-- A permutation is a transposition iff its cycle type is `{2}`. -/
theorem isSwap_iff_cycleType_eq_singleton_two {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) : σ.IsSwap ↔ σ.cycleType = {2} := by
  constructor
  · rintro ⟨_, _, hxy, rfl⟩
    rw [(isCycle_swap hxy).cycleType, card_support_swap hxy]
  · intro hct
    rw [← card_support_eq_two, ← sum_cycleType, hct, Multiset.sum_singleton]

private def finPairEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

private lemma finPairEquiv_zero_ne_one {k : ℕ} (i : Fin k) :
    finPairEquiv k (i, 0) ≠ finPairEquiv k (i, 1) :=
  (finPairEquiv k).injective.ne fun h ↦ by have := congrArg Prod.snd h; simp at this

private lemma finTwo_eq_zero_or_one : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide

private lemma finTwo_perm_conj_swap :
    ∀ (δ : Perm (Fin 2)) (x : Fin 2), δ (Equiv.swap 0 1 (δ⁻¹ x)) = Equiv.swap 0 1 x := by
  decide

/-- Product of `k` disjoint transpositions determined by an embedding `Fin (2 * k) ↪ Fin n`. -/
def involutionOfEmbedding {n k : ℕ} (f : Fin (2 * k) ↪ Fin n) : Perm (Fin n) :=
  ((List.finRange k).map fun i : Fin k ↦
    Equiv.swap (f ⟨2 * i.1, by omega⟩) (f ⟨2 * i.1 + 1, by omega⟩)).prod

private lemma involutionOfEmbedding_eq_finPairEquiv {n k : ℕ} (f : Fin (2 * k) ↪ Fin n) :
    involutionOfEmbedding f = ((List.finRange k).map fun i : Fin k ↦
      Equiv.swap (f (finPairEquiv k (i, 0))) (f (finPairEquiv k (i, 1)))).prod := by
  rw [involutionOfEmbedding]; congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  have h0 : (⟨2 * i.1, by omega⟩ : Fin (2 * k)) = finPairEquiv k (i, 0) :=
    Fin.ext (by simp [finPairEquiv, finProdFinEquiv])
  have h1 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * k)) = finPairEquiv k (i, 1) :=
    Fin.ext (by simp [finPairEquiv, finProdFinEquiv]; omega)
  rw [h0, h1]

private lemma pairwise_disjoint_involutionList {n k : ℕ} (f : Fin (2 * k) ↪ Fin n) :
    ((List.finRange k).map fun i : Fin k ↦
      Equiv.swap (f (finPairEquiv k (i, 0))) (f (finPairEquiv k (i, 1)))).Pairwise Disjoint := by
  rw [List.pairwise_map]
  refine (List.nodup_finRange k).imp_of_mem fun {i j} _ _ hij ↦ Equiv.Perm.disjoint_swap_swap ?_
  simp [List.nodup_cons, f.injective.eq_iff, (finPairEquiv k).injective.eq_iff, hij]

/-- For any embedding `f : Fin (2 * k) ↪ Fin n`, `involutionOfEmbedding f` has cycle type
`Multiset.replicate k 2`. -/
theorem cycleType_involutionOfEmbedding {n k : ℕ} (f : Fin (2 * k) ↪ Fin n) :
    (involutionOfEmbedding f).cycleType = Multiset.replicate k 2 := by
  rw [involutionOfEmbedding_eq_finPairEquiv, Equiv.Perm.cycleType_eq _ rfl]
  · rw [List.map_map]
    have hmap : List.map ((Finset.card ∘ support) ∘ fun i : Fin k ↦
          Equiv.swap (f (finPairEquiv k (i, 0))) (f (finPairEquiv k (i, 1))))
          (List.finRange k) = List.replicate k 2 := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact card_support_swap (f.injective.ne (finPairEquiv_zero_ne_one i))
    rw [hmap, Multiset.coe_replicate]
  · rintro _ hσ; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hσ
    exact isCycle_swap (f.injective.ne (finPairEquiv_zero_ne_one i))
  · exact pairwise_disjoint_involutionList f

private lemma involutionOfEmbedding_apply_pair {n k : ℕ} (f : Fin (2 * k) ↪ Fin n)
    (i : Fin k) (b : Fin 2) :
    involutionOfEmbedding f (f (finPairEquiv k (i, b))) =
      f (finPairEquiv k (i, Equiv.swap 0 1 b)) := by
  have hmem : Equiv.swap (f (finPairEquiv k (i, 0))) (f (finPairEquiv k (i, 1))) ∈
      ((List.finRange k).map fun j : Fin k ↦
        Equiv.swap (f (finPairEquiv k (j, 0))) (f (finPairEquiv k (j, 1)))) :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hne : f (finPairEquiv k (i, 0)) ≠ f (finPairEquiv k (i, 1)) :=
    f.injective.ne (finPairEquiv_zero_ne_one i)
  have hsupp : f (finPairEquiv k (i, b)) ∈
      (Equiv.swap (f (finPairEquiv k (i, 0))) (f (finPairEquiv k (i, 1)))).support := by
    rw [support_swap hne]; rcases finTwo_eq_zero_or_one b with rfl | rfl <;> simp
  have heq := Equiv.Perm.eq_on_support_mem_disjoint hmem (pairwise_disjoint_involutionList f)
    (f (finPairEquiv k (i, b))) hsupp
  rw [← involutionOfEmbedding_eq_finPairEquiv] at heq; rw [← heq]
  rcases finTwo_eq_zero_or_one b with rfl | rfl <;> simp

private lemma support_involutionOfEmbedding {n k : ℕ} (f : Fin (2 * k) ↪ Fin n) :
    (involutionOfEmbedding f).support = Finset.univ.image f := by
  ext x; simp only [mem_support, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hx; rw [involutionOfEmbedding_eq_finPairEquiv] at hx
    obtain ⟨g, hg, hgx⟩ := exists_mem_support_of_mem_support_prod (mem_support.mpr hx)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    rw [support_swap (f.injective.ne (finPairEquiv_zero_ne_one i)),
      Finset.mem_insert, Finset.mem_singleton] at hgx
    rcases hgx with rfl | rfl <;> exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩; obtain ⟨⟨i, b⟩, rfl⟩ := (finPairEquiv k).surjective t
    rw [involutionOfEmbedding_apply_pair]
    exact f.injective.ne ((finPairEquiv k).injective.ne fun h ↦ by
      have hb := congrArg Prod.snd h
      rcases finTwo_eq_zero_or_one b with rfl | rfl <;> simp at hb)

private lemma exists_embedding_involutionOfEmbedding_eq {n k : ℕ} {σ : Perm (Fin n)}
    (hσ : σ.cycleType = Multiset.replicate k 2) :
    ∃ f : Fin (2 * k) ↪ Fin n, involutionOfEmbedding f = σ := by
  classical
  have hcard : σ.cycleFactorsFinset.card = k := by
    have := congrArg Multiset.card hσ; simpa [cycleType_def] using this
  let e : Fin k ≃ σ.cycleFactorsFinset := (Finset.equivFinOfCardEq hcard).symm
  have hswap : ∀ i : Fin k, ∃ a b : Fin n, a ≠ b ∧ (e i : Perm (Fin n)) = Equiv.swap a b := by
    intro i
    have hmem : (e i : Perm (Fin n)).support.card ∈ σ.cycleType := by
      rw [cycleType_def, Multiset.mem_map]; exact ⟨_, Finset.mem_def.mp (e i).2, rfl⟩
    exact Equiv.Perm.card_support_eq_two.mp (Multiset.eq_of_mem_replicate (hσ ▸ hmem))
  choose a b hab hsw using hswap
  have hdisj : ∀ {i j : Fin k}, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j := by
    intro i j hij
    have hd := σ.cycleFactorsFinset_pairwise_disjoint (e i).2 (e j).2
      (Subtype.coe_ne_coe.mpr (e.injective.ne hij))
    rw [disjoint_iff_disjoint_support, hsw i, hsw j, support_swap (hab i), support_swap (hab j),
      Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2.1, hd.2.2⟩
  let ffun : Fin (2 * k) → Fin n := fun t ↦
    if ((finPairEquiv k).symm t).2 = 0 then a ((finPairEquiv k).symm t).1
    else b ((finPairEquiv k).symm t).1
  have hinj : Function.Injective ffun := by
    intro t₁ t₂ ht; dsimp only [ffun] at ht
    rcases h1 : (finPairEquiv k).symm t₁ with ⟨i₁, b₁⟩
    rcases h2 : (finPairEquiv k).symm t₂ with ⟨i₂, b₂⟩
    rw [h1, h2] at ht
    have hp : (i₁, b₁) = (i₂, b₂) := by
      by_cases hi : i₁ = i₂
      · subst hi
        rcases finTwo_eq_zero_or_one b₁ with rfl | rfl <;>
          rcases finTwo_eq_zero_or_one b₂ with rfl | rfl
        · rfl
        · exfalso; exact hab i₁ (by simpa using ht)
        · exfalso; exact hab i₁ (by simpa using ht.symm)
        · rfl
      · exfalso; have hd := hdisj hi
        rcases finTwo_eq_zero_or_one b₁ with rfl | rfl <;>
          rcases finTwo_eq_zero_or_one b₂ with rfl | rfl
        · exact hd.1 (by simpa using ht)
        · exact hd.2.1 (by simpa using ht)
        · exact hd.2.2.1 (by simpa using ht)
        · exact hd.2.2.2 (by simpa using ht)
    exact (finPairEquiv k).symm.injective (h1.trans (hp.trans h2.symm))
  let f : Fin (2 * k) ↪ Fin n := ⟨ffun, hinj⟩
  refine ⟨f, ?_⟩
  have hlist : ((List.finRange k).map fun i : Fin k ↦
      Equiv.swap (f (finPairEquiv k (i, 0))) (f (finPairEquiv k (i, 1)))) =
      (List.finRange k).map fun i : Fin k ↦ (e i : Perm (Fin n)) :=
    List.map_congr_left fun i _ ↦ by simp [f, ffun, hsw i]
  rw [involutionOfEmbedding_eq_finPairEquiv, hlist]
  have hnodup : ((List.finRange k).map fun i : Fin k ↦ (e i : Perm (Fin n))).Nodup :=
    (List.nodup_finRange k).map fun _ _ h ↦ e.injective (Subtype.ext h)
  have htoFinset : ((List.finRange k).map fun i : Fin k ↦ (e i : Perm (Fin n))).toFinset =
      σ.cycleFactorsFinset := by
    ext c; simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact (e i).2, fun hc ↦ ⟨e.symm ⟨c, hc⟩, by simp⟩⟩
  have hcomm :
      (((List.finRange k).map fun i : Fin k ↦ (e i : Perm (Fin n))).toFinset :
        Set (Perm (Fin n))).Pairwise (fun x y ↦ Commute (id x) (id y)) :=
    htoFinset.symm ▸ cycleFactorsFinset_mem_commute σ
  rw [← List.map_id ((List.finRange k).map fun i : Fin k ↦ (e i : Perm (Fin n))),
    ← Finset.noncommProd_toFinset _ id hcomm hnodup]
  exact (Finset.noncommProd_congr htoFinset (fun _ _ ↦ rfl) hcomm).trans
    (σ.cycleFactorsFinset_noncommProd _)

private noncomputable def fiberEquiv {n k : ℕ} {σ : Perm (Fin n)}
    (hσ : σ.cycleType = Multiset.replicate k 2) :
    {f : Fin (2 * k) ↪ Fin n // involutionOfEmbedding f = σ} ≃
      (Perm (Fin k) × (Fin k → Perm (Fin 2))) := by
  classical
  let f₀ : Fin (2 * k) ↪ Fin n := (exists_embedding_involutionOfEmbedding_eq hσ).choose
  have hf₀ : involutionOfEmbedding f₀ = σ :=
    (exists_embedding_involutionOfEmbedding_eq hσ).choose_spec
  let act : Perm (Fin k) × (Fin k → Perm (Fin 2)) → (Fin (2 * k) ↪ Fin n) :=
    fun ⟨π, ε⟩ ↦ ((finPairEquiv k).symm.toEmbedding.trans
      ⟨fun p ↦ finPairEquiv k (π p.1, ε p.1 p.2), fun p₁ p₂ h ↦ by
        have h' := (finPairEquiv k).injective h
        rw [Prod.mk.injEq] at h'
        have h1 : p₁.1 = p₂.1 := π.injective h'.1
        exact Prod.ext h1 ((ε p₁.1).injective (h1 ▸ h'.2))⟩).trans f₀
  have hact_eval : ∀ π ε i b,
      act (π, ε) (finPairEquiv k (i, b)) = f₀ (finPairEquiv k (π i, ε i b)) :=
    fun π ε i b ↦ by
      dsimp only [act]
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      rfl
  have hact_eq : ∀ π ε, involutionOfEmbedding (act (π, ε)) = σ := by
    intro π ε; rw [← hf₀]; ext x
    by_cases hx : x ∈ Set.range f₀
    · obtain ⟨t, rfl⟩ := hx; obtain ⟨⟨j, c⟩, rfl⟩ := (finPairEquiv k).surjective t
      let i := π⁻¹ j; let b := (ε i)⁻¹ c
      have heq : f₀ (finPairEquiv k (j, c)) = act (π, ε) (finPairEquiv k (i, b)) := by
        rw [hact_eval]; simp [i, b]
      rw [heq, involutionOfEmbedding_apply_pair, hact_eval]
      have hbc : ε i (Equiv.swap 0 1 b) = Equiv.swap 0 1 c := finTwo_perm_conj_swap (ε i) c
      rw [hbc, show π i = j from π.apply_symm_apply j, ← heq,
        involutionOfEmbedding_apply_pair f₀ j c]
    · have hx1 : x ∉ (involutionOfEmbedding f₀).support := by
        rw [support_involutionOfEmbedding]; simpa using hx
      have hx2 : x ∉ (involutionOfEmbedding (act (π, ε))).support := by
        rw [support_involutionOfEmbedding, Finset.mem_image]
        rintro ⟨t, _, rfl⟩; exact hx ⟨_, rfl⟩
      rw [notMem_support.mp hx1, notMem_support.mp hx2]
  let g : Perm (Fin k) × (Fin k → Perm (Fin 2)) →
      {f : Fin (2 * k) ↪ Fin n // involutionOfEmbedding f = σ} := fun x ↦ ⟨act x, hact_eq x.1 x.2⟩
  have hginj : Function.Injective g := by
    rintro ⟨π₁, ε₁⟩ ⟨π₂, ε₂⟩ h
    have hfun : act (π₁, ε₁) = act (π₂, ε₂) := congrArg Subtype.val h
    have hp : ∀ i b, (π₁ i, ε₁ i b) = (π₂ i, ε₂ i b) := fun i b ↦
      (finPairEquiv k).injective (f₀.injective (by rw [← hact_eval, ← hact_eval, hfun]))
    exact Prod.ext (Equiv.ext fun i ↦ ((Prod.mk.injEq ..).mp (hp i 0)).1)
      (funext fun i ↦ Equiv.ext fun b ↦ ((Prod.mk.injEq ..).mp (hp i b)).2)
  have hgsurj : Function.Surjective g := by
    rintro ⟨f, hf⟩
    have hmem : ∀ i b, ∃ t : Fin (2 * k), f₀ t = f (finPairEquiv k (i, b)) := fun i b ↦ by
      have hs : f (finPairEquiv k (i, b)) ∈ (involutionOfEmbedding f₀).support := by
        rw [hf₀, ← hf, support_involutionOfEmbedding]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [support_involutionOfEmbedding, Finset.mem_image] at hs
      obtain ⟨t, _, ht⟩ := hs; exact ⟨t, ht⟩
    choose t ht using hmem
    let j (i : Fin k) (b : Fin 2) : Fin k := ((finPairEquiv k).symm (t i b)).1
    let c (i : Fin k) (b : Fin 2) : Fin 2 := ((finPairEquiv k).symm (t i b)).2
    have hft : ∀ i b, f (finPairEquiv k (i, b)) = f₀ (finPairEquiv k (j i b, c i b)) :=
      fun i b ↦ by simpa [j, c] using (ht i b).symm
    have hpair : ∀ i, j i 1 = j i 0 ∧ c i 1 = Equiv.swap 0 1 (c i 0) := fun i ↦ by
      have hev : f₀ (finPairEquiv k (j i 1, c i 1)) =
          f₀ (finPairEquiv k (j i 0, Equiv.swap 0 1 (c i 0))) := by
        rw [← hft i 1, ← involutionOfEmbedding_apply_pair f₀, ← hft i 0, hf₀, ← hf]
        simpa using (involutionOfEmbedding_apply_pair f i 0).symm
      exact (Prod.mk.injEq ..).mp ((finPairEquiv k).injective (f₀.injective hev))
    have hj_inj : Function.Injective (fun i ↦ j i 0) := by
      intro i₁ i₂ hij
      dsimp only at hij
      by_cases hc : c i₁ 0 = c i₂ 0
      · have hev : f (finPairEquiv k (i₁, 0)) = f (finPairEquiv k (i₂, 0)) := by
          rw [hft, hft, hij, hc]
        exact ((Prod.mk.injEq ..).mp ((finPairEquiv k).injective (f.injective hev))).1
      · have hc' : c i₁ 1 = c i₂ 0 := by
          rw [(hpair i₁).2]
          rcases finTwo_eq_zero_or_one (c i₁ 0) with h1 | h1 <;>
            rcases finTwo_eq_zero_or_one (c i₂ 0) with h2 | h2 <;> simp_all
        have hev : f (finPairEquiv k (i₁, 1)) = f (finPairEquiv k (i₂, 0)) := by
          rw [hft, hft, (hpair i₁).1, hij, hc']
        have hbad := (Prod.mk.injEq ..).mp ((finPairEquiv k).injective (f.injective hev))
        exact absurd hbad.2 (by decide)
    let π : Perm (Fin k) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hj_inj)
    let ε : Fin k → Perm (Fin 2) := fun i ↦ if c i 0 = 0 then 1 else Equiv.swap 0 1
    refine ⟨(π, ε), Subtype.ext (Function.Embedding.ext fun u ↦ ?_)⟩
    obtain ⟨⟨i, b⟩, rfl⟩ := (finPairEquiv k).surjective u
    rw [hact_eval, hft]
    have hε0 : ε i 0 = c i 0 := by
      dsimp only [ε]; rcases finTwo_eq_zero_or_one (c i 0) with h | h <;> simp [h]
    have hε1 : ε i 1 = c i 1 := by
      rw [(hpair i).2]; dsimp only [ε]
      rcases finTwo_eq_zero_or_one (c i 0) with h | h <;> simp [h]
    rcases finTwo_eq_zero_or_one b with rfl | rfl
    · simp [π, hε0]
    · simp [π, hε1, (hpair i).1]
  exact (Equiv.ofBijective g ⟨hginj, hgsurj⟩).symm

/-- Exact counting formula for the involution conjugacy class `cycleType = Multiset.replicate k 2`
in `Equiv.Perm (Fin n)`: its size multiplied by `2 ^ k * Nat.factorial k` equals
`Nat.descFactorial n (2 * k)`. -/
theorem card_filter_cycleType_eq_replicate_two_mul (n k : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.cycleType = Multiset.replicate k 2).card *
        (2 ^ k * Nat.factorial k) =
      Nat.descFactorial n (2 * k) := by
  classical
  let C := Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.cycleType = Multiset.replicate k 2
  have hmaps : Set.MapsTo involutionOfEmbedding
      (↑(Finset.univ : Finset (Fin (2 * k) ↪ Fin n)) : Set (Fin (2 * k) ↪ Fin n))
      (C : Set (Perm (Fin n))) :=
    fun f _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, cycleType_involutionOfEmbedding f⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hconst : ∀ σ ∈ C,
      (Finset.univ.filter fun f : Fin (2 * k) ↪ Fin n ↦ involutionOfEmbedding f = σ).card =
        2 ^ k * Nat.factorial k := by
    intro σ hσ
    have hct : σ.cycleType = Multiset.replicate k 2 := (Finset.mem_filter.mp hσ).2
    rw [← Fintype.card_coe]
    have hcard_eq :
        Fintype.card
          ↥(Finset.univ.filter fun f : Fin (2 * k) ↪ Fin n ↦ involutionOfEmbedding f = σ) =
        Fintype.card (Perm (Fin k) × (Fin k → Perm (Fin 2))) :=
      Fintype.card_congr ((Equiv.subtypeEquivRight fun f ↦ by simp).trans (fiberEquiv hct))
    rw [hcard_eq, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
      Nat.factorial_two, mul_comm]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hfib
  rw [← hfib, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private lemma descFactorial_add (n a b : ℕ) :
    Nat.descFactorial n (a + b) = Nat.descFactorial n a * Nat.descFactorial (n - a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_add_eq]
    ring

private lemma descFactorial_mono_left {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (j : ℕ) :
    Nat.descFactorial m₁ j ≤ Nat.descFactorial m₂ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hm j) ih

private lemma two_pow_pred_mul_factorial_lt_factorial_two_mul_sub_two :
    ∀ k : ℕ, 4 ≤ k → 2 ^ (k - 1) * Nat.factorial k < Nat.factorial (2 * k - 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk1 : 1 ≤ 2 * k := by omega
    have h1 : 2 * (k + 1) ≤ (2 * k) * (2 * k - 1) := by zify [hk1]; nlinarith
    calc 2 ^ ((k + 1) - 1) * Nat.factorial (k + 1)
        = 2 ^ (k - 1) * Nat.factorial k * (2 * (k + 1)) := by
          rw [show (k + 1) - 1 = (k - 1) + 1 by omega, pow_succ, Nat.factorial_succ]; ring
      _ < Nat.factorial (2 * k - 2) * ((2 * k) * (2 * k - 1)) :=
          Nat.mul_lt_mul_of_lt_of_le ih h1 (Nat.mul_pos (by omega) (by omega))
      _ = Nat.factorial (2 * (k + 1) - 2) := by
          rw [show 2 * (k + 1) - 2 = (2 * k - 1) + 1 by omega, Nat.factorial_succ,
            show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.factorial_succ,
            show (2 * k - 2) + 1 + 1 = 2 * k by omega]; ring

/-- For `5 ≤ n`, `2 ≤ k`, `2 * k ≤ n`, and `(n, k) ≠ (6, 3)`, strictly more permutations have
cycle type `Multiset.replicate k 2` than are transpositions (`cycleType = {2}`). -/
theorem card_filter_cycleType_eq_singleton_two_lt_replicate {n k : ℕ}
    (hn : 5 ≤ n) (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hne : ¬ (n = 6 ∧ k = 3)) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.cycleType = {2}).card <
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.cycleType = Multiset.replicate k 2).card := by
  set c1 := (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.cycleType = {2}).card
  set ck := (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.cycleType = Multiset.replicate k 2).card
  have hc1 : c1 * 2 = Nat.descFactorial n 2 := by
    have h := card_filter_cycleType_eq_replicate_two_mul n 1
    rw [Multiset.replicate_one, pow_one, Nat.factorial_one, mul_one] at h
    exact h
  have hck : ck * (2 ^ k * Nat.factorial k) = Nat.descFactorial n (2 * k) :=
    card_filter_cycleType_eq_replicate_two_mul n k
  have hpos : 0 < 2 ^ k * Nat.factorial k := by positivity
  rw [← Nat.mul_lt_mul_right hpos, hck, show 2 * k = 2 + (2 * k - 2) by omega, descFactorial_add]
  have hlhs : c1 * (2 ^ k * Nat.factorial k) =
      Nat.descFactorial n 2 * (2 ^ (k - 1) * Nat.factorial k) := by
    rw [← hc1, show 2 ^ k = 2 * 2 ^ (k - 1) by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]; ring
  rw [hlhs]
  have hdesc2_pos : 0 < Nat.descFactorial n 2 := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    exact Nat.mul_pos (by omega) (by omega)
  refine Nat.mul_lt_mul_of_pos_left ?_ hdesc2_pos
  rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
  · exact lt_of_lt_of_le (by decide) (descFactorial_mono_left (by omega : 3 ≤ n - 2) 2)
  · exact lt_of_lt_of_le (by decide) (descFactorial_mono_left (by omega : 5 ≤ n - 2) 4)
  · calc 2 ^ (k - 1) * Nat.factorial k < Nat.factorial (2 * k - 2) :=
          two_pow_pred_mul_factorial_lt_factorial_two_mul_sub_two k hk4
      _ = Nat.descFactorial (2 * k - 2) (2 * k - 2) := (Nat.descFactorial_self _).symm
      _ ≤ Nat.descFactorial (n - 2) (2 * k - 2) := descFactorial_mono_left (by omega) _

/-- Every transposition has order `2`. -/
theorem orderOf_swap_eq_two {α : Type*} [DecidableEq α] {σ : Perm α} (hσ : σ.IsSwap) :
    orderOf σ = 2 := by
  rcases hσ with ⟨x, y, hxy, rfl⟩
  refine orderOf_eq_prime (by rw [pow_two, Equiv.swap_mul_self]) fun h1 ↦ ?_
  exact hxy (by simpa using (DFunLike.congr_fun h1 x).symm)

/-- Conjugacy-class cardinality transfer along an automorphism from transpositions `{2}` to
`Multiset.replicate k 2`. -/
theorem card_cycleType_singleton_two_eq_of_mulAut {n : ℕ} (φ : MulAut (Perm (Fin n)))
    {σ : Perm (Fin n)} (hσ : σ.IsSwap) {k : ℕ}
    (hct : (φ σ).cycleType = Multiset.replicate k 2) :
    (Finset.univ.filter fun τ : Perm (Fin n) ↦ τ.cycleType = {2}).card =
      (Finset.univ.filter fun τ : Perm (Fin n) ↦
        τ.cycleType = Multiset.replicate k 2).card := by
  refine Finset.card_bij (fun τ _ ↦ φ τ) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_
  · intro τ hτ
    have hτ2 : τ.cycleType = {2} := (Finset.mem_filter.mp hτ).2
    have hconj := φ.toMonoidHom.map_isConj (isConj_iff_cycleType_eq.mpr
      (((isSwap_iff_cycleType_eq_singleton_two σ).mp hσ).trans hτ2.symm))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isConj_iff_cycleType_eq.mp hconj).symm.trans hct⟩
  · intro ρ hρ
    have hρk : ρ.cycleType = Multiset.replicate k 2 := (Finset.mem_filter.mp hρ).2
    have hconj := φ.symm.toMonoidHom.map_isConj (isConj_iff_cycleType_eq.mpr (hct.trans hρk.symm))
    refine ⟨φ.symm ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply ρ⟩
    simpa [← (isSwap_iff_cycleType_eq_singleton_two σ).mp hσ] using
      (isConj_iff_cycleType_eq.mp hconj).symm

/-- For `5 ≤ n` and `n ≠ 6`, every automorphism of `Equiv.Perm (Fin n)` maps transpositions to
transpositions. -/
theorem mulAut_isSwap_of_isSwap {n : ℕ} (hn : 5 ≤ n) (hn6 : n ≠ 6)
    (φ : MulAut (Perm (Fin n))) {σ : Perm (Fin n)} (hσ : σ.IsSwap) : (φ σ).IsSwap := by
  have hord : orderOf (φ σ) = 2 := by rw [MulEquiv.orderOf_eq]; exact orderOf_swap_eq_two hσ
  obtain ⟨k, hk1, hk2n, hct⟩ := (orderOf_eq_two_iff_cycleType_eq_replicate (φ σ)).mp hord
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · exact (isSwap_iff_cycleType_eq_singleton_two (φ σ)).mpr (by simpa using hct)
  · exfalso
    have hlt := card_filter_cycleType_eq_singleton_two_lt_replicate hn hk2
      (by simpa using hk2n) (fun h ↦ hn6 h.1)
    have hbij := card_cycleType_singleton_two_eq_of_mulAut φ hσ hct
    omega

end InvolutionCounting

/-! ### 4. Star characterization and innerness of swap-preserving automorphisms -/

section StarCharacterization

private def swapStar {n : ℕ} (x : Fin n) : Finset (Perm (Fin n)) :=
  (Finset.univ.erase x).image (Equiv.swap x)

private lemma mem_swapStar_iff {n : ℕ} {x : Fin n} {σ : Perm (Fin n)} :
    σ ∈ swapStar x ↔ ∃ y : Fin n, y ≠ x ∧ σ = Equiv.swap x y := by
  simp only [swapStar, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨y, hyx, hy⟩ ↦ ⟨y, hyx, hy.symm⟩, fun ⟨y, hyx, hy⟩ ↦ ⟨y, hyx, hy.symm⟩⟩

private lemma isSwap_and_apply_ne_of_mem_swapStar {n : ℕ} {x : Fin n} {σ : Perm (Fin n)}
    (h : σ ∈ swapStar x) : σ.IsSwap ∧ σ x ≠ x := by
  obtain ⟨y, hyx, rfl⟩ := mem_swapStar_iff.mp h
  exact ⟨⟨x, y, hyx.symm, rfl⟩, by simp [hyx]⟩

private lemma mem_swapStar_of_isSwap_of_mem_support {n : ℕ} {x : Fin n} {σ : Perm (Fin n)}
    (hsw : σ.IsSwap) (hx : x ∈ σ.support) : σ ∈ swapStar x := by
  rcases hsw with ⟨a, b, hab, rfl⟩
  rw [support_swap hab, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact mem_swapStar_iff.mpr ⟨b, hab.symm, rfl⟩
  · exact mem_swapStar_iff.mpr ⟨a, hab, Equiv.swap_comm a x⟩

private lemma card_swapStar {n : ℕ} (x : Fin n) : (swapStar x).card = n - 1 := by
  rw [swapStar, Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_fin]
  intro y₁ _ y₂ _ heq
  simpa using DFunLike.congr_fun heq x

private lemma pairwise_not_commute_swapStar {n : ℕ} (x : Fin n) :
    (swapStar x : Set (Perm (Fin n))).Pairwise fun σ τ ↦ ¬ Commute σ τ := by
  intro σ₁ hσ₁ σ₂ hσ₂ hne hc
  obtain ⟨y₁, hy₁, rfl⟩ := mem_swapStar_iff.mp hσ₁
  obtain ⟨y₂, hy₂, rfl⟩ := mem_swapStar_iff.mp hσ₂
  have hy12 : y₁ ≠ y₂ := fun h ↦ hne (by rw [h])
  have hev := DFunLike.congr_fun hc.eq x
  rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hy₂ hy12.symm,
    Equiv.swap_apply_of_ne_of_ne hy₁ hy12] at hev
  exact hy12 hev.symm

private lemma eq_of_isSwap_of_support_eq {α : Type*} [Fintype α] [DecidableEq α]
    {σ₁ σ₂ : Perm α} (h₁ : σ₁.IsSwap) (h₂ : σ₂.IsSwap) (hs : σ₁.support = σ₂.support) :
    σ₁ = σ₂ := by
  rcases h₁ with ⟨a, b, hab, rfl⟩; rcases h₂ with ⟨c, d, hcd, rfl⟩
  rw [support_swap hab, support_swap hcd, Finset.ext_iff] at hs
  have ha := (hs a).mp (by simp); have hb := (hs b).mp (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · rfl
  · exact Equiv.swap_comm _ _
  · exact absurd rfl hab

private lemma not_commute_swaps_support_inter {α : Type*} [Fintype α] [DecidableEq α]
    {σ₁ σ₂ : Perm α} (h₁ : σ₁.IsSwap) (h₂ : σ₂.IsSwap) (hne : σ₁ ≠ σ₂)
    (hnc : ¬ Commute σ₁ σ₂) : (σ₁.support ∩ σ₂.support).card = 1 := by
  have hle : (σ₁.support ∩ σ₂.support).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_support_eq_two.mpr h₁).le
  have hpos : 0 < (σ₁.support ∩ σ₂.support).card := by
    rw [Finset.card_pos, ← Finset.not_disjoint_iff_nonempty_inter, ← disjoint_iff_disjoint_support]
    exact fun hd ↦ hnc hd.commute
  have hlt : (σ₁.support ∩ σ₂.support).card < 2 := by
    by_contra! hge
    have heq1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [card_support_eq_two.mpr h₁]; exact hge)
    have heq2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [card_support_eq_two.mpr h₂]; exact hge)
    exact hne (eq_of_isSwap_of_support_eq h₁ h₂ (heq1.symm.trans heq2))
  omega

private lemma mem_support_of_inter_support_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {τ σ : Perm α} {x y : α} (hnot : x ∉ τ.support) (hsupp : σ.support = {x, y})
    (hcard : (τ.support ∩ σ.support).card = 1) : y ∈ τ.support := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (τ.support ∩ σ.support).card)
  rw [Finset.mem_inter, hsupp, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw.2 with rfl | rfl <;> [exact absurd hw.1 hnot; exact hw.1]

private lemma eq_of_pair_subset_support {n : ℕ} {ρ σ : Perm (Fin n)} {a b : Fin n}
    (hρ : ρ.IsSwap) (hσ : σ.IsSwap) (hab : a ≠ b) (ha : a ∈ ρ.support) (hb : b ∈ ρ.support)
    (hsupp : σ.support = {a, b}) : ρ = σ := by
  have hsub : {a, b} ⊆ ρ.support := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hρ_eq := Finset.eq_of_subset_of_card_le hsub
    (by rw [card_support_eq_two.mpr hρ, Finset.card_pair hab])
  exact eq_of_isSwap_of_support_eq hρ hσ (hρ_eq.symm.trans hsupp.symm)

private lemma eq_swapStar_of_card_of_pairwise_not_commute {n : ℕ} (hn : 5 ≤ n)
    {T : Finset (Perm (Fin n))} (hcard : T.card = n - 1) (hswap : ∀ σ ∈ T, σ.IsSwap)
    (hnc : (T : Set (Perm (Fin n))).Pairwise fun σ τ ↦ ¬ Commute σ τ) :
    ∃! x : Fin n, T = swapStar x := by
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hinter := not_commute_swaps_support_inter (hswap σ₁ hσ₁) (hswap σ₂ hσ₂) hne12
    (hnc hσ₁ hσ₂ hne12)
  obtain ⟨x, hxinter⟩ := Finset.card_eq_one.mp hinter
  have hx1 : x ∈ σ₁.support := Finset.inter_subset_left (hxinter ▸ Finset.mem_singleton_self x)
  have hx2 : x ∈ σ₂.support := Finset.inter_subset_right (hxinter ▸ Finset.mem_singleton_self x)
  obtain ⟨y, hyx, hσ₁_eq⟩ := mem_swapStar_iff.mp
    (mem_swapStar_of_isSwap_of_mem_support (hswap σ₁ hσ₁) hx1)
  obtain ⟨z, hzx, hσ₂_eq⟩ := mem_swapStar_iff.mp
    (mem_swapStar_of_isSwap_of_mem_support (hswap σ₂ hσ₂) hx2)
  have hyz : y ≠ z := fun h ↦ hne12 (by rw [hσ₁_eq, hσ₂_eq, h])
  have hsupp1 : σ₁.support = {x, y} := by rw [hσ₁_eq, support_swap hyx.symm]
  have hsupp2 : σ₂.support = {x, z} := by rw [hσ₂_eq, support_swap hzx.symm]
  have hmem_x : ∀ τ ∈ T, x ∈ τ.support := by
    intro τ hτ; by_contra hxτ
    have hτ1 : τ ≠ σ₁ := fun h ↦ hxτ (h ▸ hx1)
    have hτ2 : τ ≠ σ₂ := fun h ↦ hxτ (h ▸ hx2)
    have hi1 := not_commute_swaps_support_inter (hswap τ hτ) (hswap σ₁ hσ₁) hτ1 (hnc hτ hσ₁ hτ1)
    have hi2 := not_commute_swaps_support_inter (hswap τ hτ) (hswap σ₂ hσ₂) hτ2 (hnc hτ hσ₂ hτ2)
    have hyτ := mem_support_of_inter_support_eq_one hxτ hsupp1 hi1
    have hzτ := mem_support_of_inter_support_eq_one hxτ hsupp2 hi2
    have hsuppτ : τ.support = {y, z} := (Finset.eq_of_subset_of_card_le
      (fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption)
      (by rw [card_support_eq_two.mpr (hswap τ hτ), Finset.card_pair hyz])).symm
    have h3 : ({σ₁, σ₂, τ} : Finset (Perm (Fin n))).card < T.card := by
      calc ({σ₁, σ₂, τ} : Finset (Perm (Fin n))).card ≤ 3 := Finset.card_le_three
        _ < n - 1 := by omega
        _ = T.card := hcard.symm
    obtain ⟨ρ, hρT, hρnot⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hρnot
    have hρ1 := not_commute_swaps_support_inter (hswap ρ hρT) (hswap σ₁ hσ₁) hρnot.1
      (hnc hρT hσ₁ hρnot.1)
    have hρ2 := not_commute_swaps_support_inter (hswap ρ hρT) (hswap σ₂ hσ₂) hρnot.2.1
      (hnc hρT hσ₂ hρnot.2.1)
    have hρτ := not_commute_swaps_support_inter (hswap ρ hρT) (hswap τ hτ) hρnot.2.2
      (hnc hρT hτ hρnot.2.2)
    by_cases hxρ : x ∈ ρ.support
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (ρ.support ∩ τ.support).card)
      rw [Finset.mem_inter, hsuppτ, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.2 with rfl | rfl
      · exact hρnot.1
          (eq_of_pair_subset_support (hswap ρ hρT) (hswap σ₁ hσ₁) hyx.symm hxρ hw.1 hsupp1)
      · exact hρnot.2.1
          (eq_of_pair_subset_support (hswap ρ hρT) (hswap σ₂ hσ₂) hzx.symm hxρ hw.1 hsupp2)
    · exact hρnot.2.2 (eq_of_pair_subset_support (hswap ρ hρT) (hswap τ hτ) hyz
        (mem_support_of_inter_support_eq_one hxρ hsupp1 hρ1)
        (mem_support_of_inter_support_eq_one hxρ hsupp2 hρ2) hsuppτ)
  have hT_eq : T = swapStar x := Finset.eq_of_subset_of_card_le
    (fun τ hτ ↦ mem_swapStar_of_isSwap_of_mem_support (hswap τ hτ) (hmem_x τ hτ))
    (by rw [card_swapStar, hcard])
  refine ⟨x, hT_eq, fun x' hx' ↦ ?_⟩; by_contra hxx'
  have hlt : ({x, x'} : Finset (Fin n)).card < Fintype.card (Fin n) := by
    rw [Finset.card_pair (Ne.symm hxx'), Fintype.card_fin]; omega
  obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hw
  obtain ⟨y', hy', heq⟩ := mem_swapStar_iff.mp (hx' ▸ hT_eq ▸ mem_swapStar_iff.mpr ⟨w, hw.1, rfl⟩)
  have hsupp := congrArg Equiv.Perm.support heq
  rw [support_swap (Ne.symm hw.1), support_swap hy'.symm] at hsupp
  have hwx : x' ∈ ({x, w} : Finset (Fin n)) := by rw [hsupp]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwx
  rcases hwx with h1 | h2 <;> [exact hxx' h1; exact hw.2 h2.symm]

/-- For `5 ≤ n`, every automorphism of `Equiv.Perm (Fin n)` preserving transpositions (`IsSwap`)
is inner. -/
theorem exists_conj_eq_of_forall_isSwap {n : ℕ} (hn : 5 ≤ n) (φ : MulAut (Perm (Fin n)))
    (hφ : ∀ σ : Perm (Fin n), σ.IsSwap → (φ σ).IsSwap) :
    ∃ g : Perm (Fin n), φ = MulAut.conj g := by
  classical
  have hstar : ∀ x : Fin n, ∃! y : Fin n, (swapStar x).image φ = swapStar y := by
    intro x
    refine eq_swapStar_of_card_of_pairwise_not_commute hn ?_ ?_ ?_
    · rw [Finset.card_image_of_injective _ φ.injective, card_swapStar]
    · intro τ hτ
      rw [Finset.mem_image] at hτ
      rcases hτ with ⟨σ, hσ, rfl⟩
      exact hφ σ (isSwap_and_apply_ne_of_mem_swapStar hσ).1
    · intro τ₁ hτ₁ τ₂ hτ₂ hne hc
      rw [Finset.mem_coe, Finset.mem_image] at hτ₁ hτ₂
      rcases hτ₁ with ⟨σ₁, hσ₁, rfl⟩
      rcases hτ₂ with ⟨σ₂, hσ₂, rfl⟩
      have hne' : σ₁ ≠ σ₂ := fun h ↦ hne (congrArg φ h)
      have hc' : Commute σ₁ σ₂ := by simpa [Commute, SemiconjBy] using congrArg φ.symm hc.eq
      exact pairwise_not_commute_swapStar x hσ₁ hσ₂ hne' hc'
  choose gfun hgfun _ using hstar
  have hgfun' : ∀ x : Fin n, (swapStar x).image φ = swapStar (gfun x) := fun x ↦ hgfun x
  have hginj : Function.Injective gfun := by
    intro x₁ x₂ heq
    have himg : (swapStar x₁).image φ = (swapStar x₂).image φ := by rw [hgfun' x₁, hgfun' x₂, heq]
    have hsw : swapStar x₁ = swapStar x₂ := by
      ext σ; constructor <;> intro h
      · obtain ⟨τ, hτ, hτeq⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem φ h)
        rwa [← φ.injective hτeq]
      · obtain ⟨τ, hτ, hτeq⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_image_of_mem φ h)
        rwa [← φ.injective hτeq]
    exact (eq_swapStar_of_card_of_pairwise_not_commute hn (card_swapStar x₁)
      (fun σ h ↦ (isSwap_and_apply_ne_of_mem_swapStar h).1)
      (pairwise_not_commute_swapStar x₁)).unique rfl hsw
  let g : Perm (Fin n) := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hginj)
  refine ⟨g, MulEquiv.toMonoidHom_injective
    (MonoidHom.eq_of_eqOn_dense (closure_isSwap (α := Fin n)) ?_)⟩
  rintro σ ⟨x, y, hxy, rfl⟩
  have hgx : g x = gfun x := rfl
  have hgy : g y = gfun y := rfl
  have hx : φ (Equiv.swap x y) ∈ swapStar (g x) := by
    rw [hgx, ← hgfun' x]; exact Finset.mem_image_of_mem φ (mem_swapStar_iff.mpr ⟨y, hxy.symm, rfl⟩)
  have hy : φ (Equiv.swap x y) ∈ swapStar (g y) := by
    rw [hgy, ← hgfun' y]
    exact Finset.mem_image_of_mem φ (mem_swapStar_iff.mpr ⟨x, hxy, Equiv.swap_comm x y⟩)
  have heq_swap : φ (Equiv.swap x y) = Equiv.swap (g x) (g y) :=
    eq_of_pair_subset_support (hφ _ ⟨x, y, hxy, rfl⟩) ⟨g x, g y, g.injective.ne hxy, rfl⟩
      (g.injective.ne hxy) (mem_support.mpr (isSwap_and_apply_ne_of_mem_swapStar hx).2)
      (mem_support.mpr (isSwap_and_apply_ne_of_mem_swapStar hy).2)
      (support_swap (g.injective.ne hxy))
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, heq_swap, MulAut.conj_apply, conj_swap_eq]

/-- For `5 ≤ n` and `n ≠ 6`, conjugation `MulAut.conj : Equiv.Perm (Fin n) →* MulAut _` is
surjective. -/
theorem conj_surjective_of_five_le_of_ne_six {n : ℕ} (hn : 5 ≤ n) (hn6 : n ≠ 6) :
    Function.Surjective (MulAut.conj : Perm (Fin n) →* MulAut (Perm (Fin n))) :=
  fun φ ↦ let ⟨g, hg⟩ := exists_conj_eq_of_forall_isSwap hn φ fun _ h ↦
      mulAut_isSwap_of_isSwap hn hn6 φ h
    ⟨g, hg.symm⟩

/-- For `5 ≤ n` and `n ≠ 6`, `MulAut.OutAut (Equiv.Perm (Fin n))` is a subsingleton. -/
theorem subsingleton_outAut_of_five_le_of_ne_six {n : ℕ} (hn : 5 ≤ n) (hn6 : n ≠ 6) :
    Subsingleton (MulAut.OutAut (Perm (Fin n))) := by
  refine ⟨fun a b ↦ ?_⟩
  rcases QuotientGroup.mk_surjective a with ⟨φ, rfl⟩
  rcases QuotientGroup.mk_surjective b with ⟨ψ, rfl⟩
  obtain ⟨g, rfl⟩ := conj_surjective_of_five_le_of_ne_six hn hn6 φ
  obtain ⟨h, rfl⟩ := conj_surjective_of_five_le_of_ne_six hn hn6 ψ
  rw [MulAut.outAut_mk_conj, MulAut.outAut_mk_conj]

end StarCharacterization

end Equiv.Perm
