module

public import PaperLib.Combinatorics.Words.ReturnWords

/-!
# Derived Words and Converse of Vuillon's Theorem

This module develops derived-word renormalization (`InfiniteWord.occurrenceSeq`,
`InfiniteWord.derivedWord`) for recurrent infinite words in which every factor admits exactly `2`
return words, proves that derived words preserve factor lifting, recurrence, and the
`2`-return-word property, and establishes the converse and full characterization of Vuillon's
(2001) theorem: `oneSidedComplexity w n = n + 1` for all `n : ℕ` if and only if every factor of
`w` has exactly `2` return words.

## Main declarations

- `InfiniteWord.occurrenceSeq`, `InfiniteWord.infSlice_occurrenceSeq`,
  `InfiniteWord.occurrenceSeq_strictMono`, `InfiniteWord.occurrenceSeq_no_between`,
  `InfiniteWord.occurrenceSeq_first`, `InfiniteWord.occurrenceSeq_surjective`:
  strictly increasing sequence `p_0 < p_1 < ⋯` enumerating all occurrences of `u` in `w`.
- `InfiniteWord.derivedWord`, `InfiniteWord.derivedWord_def`,
  `InfiniteWord.infSlice_occurrenceSeq_sub_eq`: derived binary word `d_u` decoding consecutive
  return words `w[p_k, p_{k+1})` over a `2`-element return-word set `{R₀, R₁}`.
- `InfiniteWord.derivedWord_code_injective`,
  `InfiniteWord.derivedWord_factor_mem_oneSidedWordFactors`,
  `InfiniteWord.isRecurrentOneSided_derivedWord`,
  `InfiniteWord.ncard_returnWords_derivedWord_eq_two`: renormalization properties preserving
  code injectivity, factor membership, recurrence, and the `2`-return-word property.
- `InfiniteWord.oneSidedComplexity_eq_succ_of_forall_ncard_returnWords_eq_two`: converse of
  Vuillon's theorem (`|R_w(u)| = 2` for all factors `u` implies `p_w(n) = n + 1`).
- `InfiniteWord.oneSidedComplexity_eq_succ_iff_ncard_returnWords_eq_two`: Vuillon's (2001)
  characterization of binary Sturmian words (`p_w(n) = n + 1` iff `|R_w(u)| = 2`).
-/

public section

namespace InfiniteWord

/-! ### 1. Occurrence Sequences and Derived Words -/

section DerivedWordAPI

private noncomputable def occurrenceSeqAux {α : Type*} {w : ℕ → α}
    (hrec : IsRecurrentOneSided w) {u : List α} (hu : u ∈ oneSidedWordFactors w) : ℕ → ℕ
  | 0 => @Nat.find (fun i ↦ infSlice w i u.length = u) (Classical.decPred _) hu
  | k + 1 =>
    @Nat.find (fun j ↦ occurrenceSeqAux hrec hu k + 1 ≤ j ∧ infSlice w j u.length = u)
      (Classical.decPred _) (hrec u hu (occurrenceSeqAux hrec hu k + 1))

private lemma infSlice_occurrenceSeqAux {α : Type*} {w : ℕ → α}
    (hrec : IsRecurrentOneSided w) {u : List α} (hu : u ∈ oneSidedWordFactors w) (k : ℕ) :
    infSlice w (occurrenceSeqAux hrec hu k) u.length = u := by
  cases k with
  | zero => exact @Nat.find_spec _ (Classical.decPred _) hu
  | succ k => exact (@Nat.find_spec _ (Classical.decPred _) (hrec u hu _)).2

private lemma occurrenceSeqAux_lt_succ {α : Type*} {w : ℕ → α}
    (hrec : IsRecurrentOneSided w) {u : List α} (hu : u ∈ oneSidedWordFactors w) (k : ℕ) :
    occurrenceSeqAux hrec hu k < occurrenceSeqAux hrec hu (k + 1) :=
  (@Nat.find_spec _ (Classical.decPred _) (hrec u hu (occurrenceSeqAux hrec hu k + 1))).1

private lemma occurrenceSeqAux_no_between {α : Type*} {w : ℕ → α}
    (hrec : IsRecurrentOneSided w) {u : List α} (hu : u ∈ oneSidedWordFactors w)
    (k j : ℕ) (h1 : occurrenceSeqAux hrec hu k < j)
    (h2 : j < occurrenceSeqAux hrec hu (k + 1)) : infSlice w j u.length ≠ u :=
  fun heq ↦ @Nat.find_min _ (Classical.decPred _)
    (hrec u hu (occurrenceSeqAux hrec hu k + 1)) j h2 ⟨by omega, heq⟩

private lemma occurrenceSeqAux_first {α : Type*} {w : ℕ → α}
    (hrec : IsRecurrentOneSided w) {u : List α} (hu : u ∈ oneSidedWordFactors w)
    (j : ℕ) (hj : j < occurrenceSeqAux hrec hu 0) : infSlice w j u.length ≠ u :=
  fun heq ↦ @Nat.find_min _ (Classical.decPred _) hu j hj heq

/-- Strictly increasing sequence `p_0 < p_1 < p_2 < ⋯` enumerating all occurrences of a factor
`u` in a recurrent infinite word `w` (defaulting to `id` off the recurrence/factor hypotheses). -/
noncomputable def occurrenceSeq {α : Type*} (w : ℕ → α) (u : List α) : ℕ → ℕ :=
  @dite (ℕ → ℕ) (IsRecurrentOneSided w ∧ u ∈ oneSidedWordFactors w)
    (Classical.propDecidable _) (fun h ↦ occurrenceSeqAux h.1 h.2) (fun _ k ↦ k)

private lemma occurrenceSeq_eq_aux {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u : List α} (hu : u ∈ oneSidedWordFactors w) :
    occurrenceSeq w u = occurrenceSeqAux hrec hu := by
  dsimp [occurrenceSeq]
  split_ifs with h
  · rfl
  · exact absurd ⟨hrec, hu⟩ h

/-- Derived binary word `d_u : ℕ → Bool` of `w : ℕ → α` with respect to a factor `u` and
return word `R₁`: `derivedWord w u R₁ k = true` iff the `k`-th return slice
`infSlice w (occurrenceSeq w u k) (occurrenceSeq w u (k + 1) - occurrenceSeq w u k)` equals `R₁`. -/
@[expose] noncomputable def derivedWord {α : Type*} (w : ℕ → α) (u R₁ : List α) (k : ℕ) : Bool :=
  @decide (infSlice w (occurrenceSeq w u k)
    (occurrenceSeq w u (k + 1) - occurrenceSeq w u k) = R₁) (Classical.propDecidable _)

theorem derivedWord_def {α : Type*} (w : ℕ → α) (u R₁ : List α) (k : ℕ) :
    derivedWord w u R₁ k =
      (@decide (infSlice w (occurrenceSeq w u k)
        (occurrenceSeq w u (k + 1) - occurrenceSeq w u k) = R₁) (Classical.propDecidable _)) :=
  rfl

private lemma derivedWord_eq_true_iff {α : Type*} (w : ℕ → α) (u R₁ : List α) (k : ℕ) :
    derivedWord w u R₁ k = true ↔
      infSlice w (occurrenceSeq w u k)
        (occurrenceSeq w u (k + 1) - occurrenceSeq w u k) = R₁ := by
  simp [derivedWord]

/-- Every term `occurrenceSeq w u k` is an occurrence of `u` in `w`. -/
theorem infSlice_occurrenceSeq {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u : List α} (hu : u ∈ oneSidedWordFactors w) (k : ℕ) :
    infSlice w (occurrenceSeq w u k) u.length = u := by
  rw [occurrenceSeq_eq_aux hrec hu]
  exact infSlice_occurrenceSeqAux hrec hu k

/-- Successive terms of `occurrenceSeq w u` strictly increase. -/
theorem occurrenceSeq_lt_succ {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u : List α} (hu : u ∈ oneSidedWordFactors w) (k : ℕ) :
    occurrenceSeq w u k < occurrenceSeq w u (k + 1) := by
  rw [occurrenceSeq_eq_aux hrec hu]
  exact occurrenceSeqAux_lt_succ hrec hu k

/-- The occurrence sequence `occurrenceSeq w u` is strictly monotone. -/
theorem occurrenceSeq_strictMono {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u : List α} (hu : u ∈ oneSidedWordFactors w) :
    StrictMono (occurrenceSeq w u) :=
  strictMono_nat_of_lt_succ (occurrenceSeq_lt_succ hrec hu)

/-- No occurrence of `u` in `w` lies strictly between `occurrenceSeq w u k` and
`occurrenceSeq w u (k + 1)`. -/
theorem occurrenceSeq_no_between {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u : List α} (hu : u ∈ oneSidedWordFactors w) (k j : ℕ)
    (h1 : occurrenceSeq w u k < j) (h2 : j < occurrenceSeq w u (k + 1)) :
    infSlice w j u.length ≠ u := by
  rw [occurrenceSeq_eq_aux hrec hu] at h1 h2
  exact occurrenceSeqAux_no_between hrec hu k j h1 h2

/-- `occurrenceSeq w u 0` is the first occurrence of `u` in `w`. -/
theorem occurrenceSeq_first {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u : List α} (hu : u ∈ oneSidedWordFactors w) (j : ℕ) (hj : j < occurrenceSeq w u 0) :
    infSlice w j u.length ≠ u := by
  rw [occurrenceSeq_eq_aux hrec hu] at hj
  exact occurrenceSeqAux_first hrec hu j hj

/-- Every occurrence `j` of `u` in `w` appears as `occurrenceSeq w u k` for some `k`. -/
theorem occurrenceSeq_surjective {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u : List α} (hu : u ∈ oneSidedWordFactors w) {j : ℕ} (hj : infSlice w j u.length = u) :
    ∃ k : ℕ, occurrenceSeq w u k = j := by
  have hge0 : occurrenceSeq w u 0 ≤ j := by
    by_contra hlt; exact occurrenceSeq_first hrec hu j (by omega) hj
  rcases eq_or_lt_of_le hge0 with rfl | hgt0
  · exact ⟨0, rfl⟩
  · have hex : ∃ k : ℕ, j ≤ occurrenceSeq w u k :=
      ⟨j + 1, le_trans (Nat.le_succ j) ((occurrenceSeq_strictMono hrec hu).id_le (j + 1))⟩
    classical
    let k := Nat.find hex
    have hk_ge : j ≤ occurrenceSeq w u k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      cases hk_eq : k with
      | zero => rw [hk_eq] at hk_ge; omega
      | succ _ => omega
    have hk_prev : occurrenceSeq w u (k - 1) < j := by
      have hmin := Nat.find_min hex (show k - 1 < k by omega); omega
    have hle_j : occurrenceSeq w u k ≤ j := by
      by_contra hgt_j
      have hk_eq : k - 1 + 1 = k := by dsimp [k]; omega
      exact occurrenceSeq_no_between hrec hu (k - 1) j hk_prev
        (by rw [hk_eq]; exact Nat.lt_of_not_ge hgt_j) hj
    exact ⟨k, le_antisymm hle_j hk_ge⟩

/-- When `returnWords w u = {R₀, R₁}`, each return slice `w[p_k, p_{k+1})` decodes to
`bif derivedWord w u R₁ k then R₁ else R₀`. -/
theorem infSlice_occurrenceSeq_sub_eq {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u R₀ R₁ : List α} (hu : u ∈ oneSidedWordFactors w)
    (hret : returnWords w u = {R₀, R₁}) (k : ℕ) :
    infSlice w (occurrenceSeq w u k) (occurrenceSeq w u (k + 1) - occurrenceSeq w u k) =
      bif derivedWord w u R₁ k then R₁ else R₀ := by
  have hmem : infSlice w (occurrenceSeq w u k)
      (occurrenceSeq w u (k + 1) - occurrenceSeq w u k) ∈ returnWords w u := by
    rw [mem_returnWords_iff, isReturnWord_iff]
    exact ⟨occurrenceSeq w u k, occurrenceSeq w u (k + 1),
      occurrenceSeq_lt_succ hrec hu k, infSlice_occurrenceSeq hrec hu k,
      infSlice_occurrenceSeq hrec hu (k + 1), occurrenceSeq_no_between hrec hu k, rfl⟩
  rw [hret, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  cases hdw : derivedWord w u R₁ k
  · have hne : infSlice w (occurrenceSeq w u k)
        (occurrenceSeq w u (k + 1) - occurrenceSeq w u k) ≠ R₁ := by
      intro heq
      have ht := (derivedWord_eq_true_iff w u R₁ k).mpr heq
      rw [hdw] at ht
      contradiction
    exact hmem.resolve_right hne
  · exact (derivedWord_eq_true_iff w u R₁ k).mp hdw

private lemma code_isReturnWord {α : Type*} {w : ℕ → α} {u R₀ R₁ : List α}
    (hret : returnWords w u = {R₀, R₁}) (b : Bool) :
    IsReturnWord w u (bif b then R₁ else R₀) := by
  rw [← mem_returnWords_iff, hret]
  cases b <;> simp

/-- **Derived-word renormalization (1a)**: concatenation decoding
`xs ↦ (xs.map (fun b ↦ bif b then R₁ else R₀)).flatten` on `List Bool` is injective when
`returnWords w u = {R₀, R₁}` with `R₀ ≠ R₁`. -/
theorem derivedWord_code_injective {α : Type*} {w : ℕ → α} {u R₀ R₁ : List α}
    (hret : returnWords w u = {R₀, R₁}) (hne : R₀ ≠ R₁) :
    Function.Injective (fun xs : List Bool ↦ (xs.map (fun b ↦ bif b then R₁ else R₀)).flatten) :=
  returnWords_pair_flatten_injective (code_isReturnWord hret false)
    (code_isReturnWord hret true) hne

private lemma infSlice_occurrenceSeq_add {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u R₀ R₁ : List α} (hu : u ∈ oneSidedWordFactors w) (hret : returnWords w u = {R₀, R₁})
    (k m : ℕ) :
    infSlice w (occurrenceSeq w u k) (occurrenceSeq w u (k + m) - occurrenceSeq w u k) =
      ((infSlice (derivedWord w u R₁) k m).map (fun b ↦ bif b then R₁ else R₀)).flatten ∧
    occurrenceSeq w u (k + m) = occurrenceSeq w u k +
      ((infSlice (derivedWord w u R₁) k m).map (fun b ↦ bif b then R₁ else R₀)).flatten.length := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle1 : occurrenceSeq w u k ≤ occurrenceSeq w u (k + m) :=
      (occurrenceSeq_strictMono hrec hu).monotone (by omega)
    have hle2 : occurrenceSeq w u (k + m) ≤ occurrenceSeq w u (k + m + 1) :=
      (occurrenceSeq_lt_succ hrec hu (k + m)).le
    have hlen_eq : occurrenceSeq w u (k + (m + 1)) - occurrenceSeq w u k =
        (occurrenceSeq w u (k + m) - occurrenceSeq w u k) +
          (occurrenceSeq w u (k + m + 1) - occurrenceSeq w u (k + m)) := by
      rw [show k + (m + 1) = k + m + 1 by omega]; omega
    rw [hlen_eq, infSlice_add,
      show occurrenceSeq w u k + (occurrenceSeq w u (k + m) - occurrenceSeq w u k) =
        occurrenceSeq w u (k + m) by omega,
      ih.1, infSlice_occurrenceSeq_sub_eq hrec hu hret (k + m), infSlice_add, infSlice_one,
      List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
    refine ⟨rfl, ?_⟩
    rw [show k + (m + 1) = k + m + 1 by omega, List.length_append, ← Nat.add_assoc, ← ih.2]
    have hlen_step : (bif derivedWord w u R₁ (k + m) then R₁ else R₀).length =
        occurrenceSeq w u (k + m + 1) - occurrenceSeq w u (k + m) := by
      rw [← infSlice_occurrenceSeq_sub_eq hrec hu hret (k + m), length_infSlice]
    omega

private lemma occurrenceSeq_U_eq {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u R₀ R₁ : List α} (hu : u ∈ oneSidedWordFactors w) (hret : returnWords w u = {R₀, R₁})
    (a n : ℕ) :
    infSlice w (occurrenceSeq w u a)
      ((((infSlice (derivedWord w u R₁) a n).map (fun b ↦ bif b then R₁ else R₀)).flatten ++
        u).length) =
      ((infSlice (derivedWord w u R₁) a n).map (fun b ↦ bif b then R₁ else R₀)).flatten ++ u := by
  obtain ⟨hslice_a, hocc_a⟩ := infSlice_occurrenceSeq_add hrec hu hret a n
  calc infSlice w (occurrenceSeq w u a)
        ((((infSlice (derivedWord w u R₁) a n).map
          (fun b ↦ bif b then R₁ else R₀)).flatten ++ u).length)
      = infSlice w (occurrenceSeq w u a)
          (((infSlice (derivedWord w u R₁) a n).map
            (fun b ↦ bif b then R₁ else R₀)).flatten.length + u.length) := by
        rw [List.length_append]
    _ = infSlice w (occurrenceSeq w u a)
            (((infSlice (derivedWord w u R₁) a n).map
              (fun b ↦ bif b then R₁ else R₀)).flatten.length) ++
          infSlice w (occurrenceSeq w u a +
            ((infSlice (derivedWord w u R₁) a n).map
              (fun b ↦ bif b then R₁ else R₀)).flatten.length) u.length :=
        infSlice_add _ _ _ _
    _ = ((infSlice (derivedWord w u R₁) a n).map (fun b ↦ bif b then R₁ else R₀)).flatten ++ u := by
        rw [← hocc_a, infSlice_occurrenceSeq hrec hu (a + n), ← hslice_a, length_infSlice]

private lemma derivedWord_tail_u_of_slice {α : Type*} {u R₀ R₁ : List α} {w : ℕ → α}
    (hret : returnWords w u = {R₀, R₁}) (z : List Bool) {p : ℕ}
    (hp : infSlice w p
      ((z.map (fun b ↦ bif b then R₁ else R₀)).flatten.length + u.length) =
      (z.map (fun b ↦ bif b then R₁ else R₀)).flatten ++ u) :
    infSlice w p u.length = u := by
  rcases prefix_flatten_append_of_forall_prefix (fun b ↦ bif b then R₁ else R₀)
      (fun c ↦ (code_isReturnWord hret c).prefix_complete) z with ⟨q, hq⟩
  have htake := congrArg (List.take u.length) hp
  rwa [infSlice_take, Nat.min_eq_left (by omega), ← hq, List.take_left] at htake

private lemma decode_occurrenceSeq_eq {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u R₀ R₁ : List α} (hu : u ∈ oneSidedWordFactors w) (hret : returnWords w u = {R₀, R₁})
    (hne : R₀ ≠ R₁) (xs : List Bool) (k : ℕ)
    (h : infSlice w (occurrenceSeq w u k)
      ((xs.map (fun b ↦ bif b then R₁ else R₀)).flatten.length + u.length) =
      (xs.map (fun b ↦ bif b then R₁ else R₀)).flatten ++ u) :
    occurrenceSeq w u (k + xs.length) = occurrenceSeq w u k +
      (xs.map (fun b ↦ bif b then R₁ else R₀)).flatten.length ∧
      infSlice (derivedWord w u R₁) k xs.length = xs := by
  have hinj := derivedWord_code_injective hret hne
  induction xs generalizing k with
  | nil => simp
  | cons b ys ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.append_assoc] at h
    rcases prefix_flatten_append_of_forall_prefix (fun b ↦ bif b then R₁ else R₀)
        (fun c ↦ (code_isReturnWord hret c).prefix_complete) ys with ⟨q, hq⟩
    have hcomplete_b :
        infSlice w (occurrenceSeq w u k)
          ((bif b then R₁ else R₀).length + u.length) =
        (bif b then R₁ else R₀) ++ u := by
      have htake := congrArg (List.take ((bif b then R₁ else R₀).length + u.length)) h
      rwa [infSlice_take, Nat.min_eq_left (by omega), ← hq, ← List.append_assoc,
        List.take_left' (by simp)] at htake
    have hu_at : infSlice w (occurrenceSeq w u k + (bif b then R₁ else R₀).length) u.length =
      u := by
      have hdrop := congrArg (List.drop (bif b then R₁ else R₀).length) hcomplete_b
      rwa [infSlice_drop, Nat.add_sub_cancel_left, List.drop_left] at hdrop
    obtain ⟨i_b, hslice_b, hno_b⟩ := (code_isReturnWord hret b).exists_complete_infSlice
    have hno_mid : ∀ t : ℕ, 0 < t → t < (bif b then R₁ else R₀).length →
        infSlice w (occurrenceSeq w u k + t) u.length ≠ u := by
      intro t ht0 htb heq
      have h1 : infSlice w (occurrenceSeq w u k + t) u.length =
          (((bif b then R₁ else R₀) ++ u).drop t).take u.length := by
        rw [← hcomplete_b, infSlice_drop, infSlice_take, Nat.min_eq_left (by omega)]
      have h2 : infSlice w (i_b + t) u.length =
          (((bif b then R₁ else R₀) ++ u).drop t).take u.length := by
        rw [← hslice_b, infSlice_drop, infSlice_take, Nat.min_eq_left (by omega)]
      exact hno_b t ht0 htb (h2.trans (h1.symm.trans heq))
    have hocc_step : occurrenceSeq w u (k + 1) =
        occurrenceSeq w u k + (bif b then R₁ else R₀).length := by
      have hpos_b := (code_isReturnWord hret b).pos_length
      have hle1 : occurrenceSeq w u (k + 1) ≤
          occurrenceSeq w u k + (bif b then R₁ else R₀).length := by
        by_contra hgt1
        exact occurrenceSeq_no_between hrec hu k
          (occurrenceSeq w u k + (bif b then R₁ else R₀).length) (by omega) (by omega) hu_at
      have hge1 : occurrenceSeq w u k + (bif b then R₁ else R₀).length ≤
          occurrenceSeq w u (k + 1) := by
        by_contra hlt1
        have hlt0 := occurrenceSeq_lt_succ hrec hu k
        have h_eq : occurrenceSeq w u k +
            (occurrenceSeq w u (k + 1) - occurrenceSeq w u k) =
            occurrenceSeq w u (k + 1) := by omega
        apply hno_mid (occurrenceSeq w u (k + 1) - occurrenceSeq w u k) (by omega) (by omega)
        rw [h_eq]; exact infSlice_occurrenceSeq hrec hu (k + 1)
      exact le_antisymm hle1 hge1
    have hword_k : derivedWord w u R₁ k = b := by
      have hc : (bif derivedWord w u R₁ k then R₁ else R₀) = (bif b then R₁ else R₀) := by
        rw [← infSlice_occurrenceSeq_sub_eq hrec hu hret k, hocc_step, Nat.add_sub_cancel_left]
        have htake := congrArg (List.take (bif b then R₁ else R₀).length) hcomplete_b
        rwa [infSlice_take, Nat.min_eq_left (by omega), List.take_left] at htake
      have hflat : ([derivedWord w u R₁ k].map (fun b ↦ bif b then R₁ else R₀)).flatten =
          ([b].map (fun b ↦ bif b then R₁ else R₀)).flatten := by
        simpa using hc
      exact (List.cons.inj (hinj hflat)).1
    have hrem : infSlice w (occurrenceSeq w u (k + 1))
        ((ys.map (fun b ↦ bif b then R₁ else R₀)).flatten.length + u.length) =
        (ys.map (fun b ↦ bif b then R₁ else R₀)).flatten ++ u := by
      have hdrop := congrArg (List.drop (bif b then R₁ else R₀).length) h
      rwa [infSlice_drop, List.drop_left, ← hocc_step,
        show (bif b then R₁ else R₀).length +
            (ys.map (fun b ↦ bif b then R₁ else R₀)).flatten.length + u.length -
            (bif b then R₁ else R₀).length =
          (ys.map (fun b ↦ bif b then R₁ else R₀)).flatten.length + u.length by omega] at hdrop
    obtain ⟨hocc_ys, hword_ys⟩ := ih (k + 1) hrem
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append]
      rw [show k + (ys.length + 1) = k + 1 + ys.length by omega, hocc_ys, hocc_step]; omega
    · simp only [List.length_cons]
      rw [show ys.length + 1 = 1 + ys.length by omega, infSlice_add, infSlice_one,
        List.singleton_append, hword_k, hword_ys]

/-- **Derived-word renormalization (1b)**: every factor `z` of the derived word `d_u` lifts to
a factor `(z.map (fun b ↦ bif b then R₁ else R₀)).flatten ++ u` of `w`. -/
theorem derivedWord_factor_mem_oneSidedWordFactors {α : Type*} {w : ℕ → α}
    (hrec : IsRecurrentOneSided w) {u R₀ R₁ : List α} (hu : u ∈ oneSidedWordFactors w)
    (hret : returnWords w u = {R₀, R₁}) {z : List Bool}
    (hz : z ∈ oneSidedWordFactors (derivedWord w u R₁)) :
    (z.map (fun b ↦ bif b then R₁ else R₀)).flatten ++ u ∈ oneSidedWordFactors w := by
  obtain ⟨k, hk⟩ := hz
  exact ⟨occurrenceSeq w u k, by simpa [hk] using occurrenceSeq_U_eq hrec hu hret k z.length⟩

/-- **Derived-word renormalization (2)**: if `w` is recurrent and `u` has return words `{R₀, R₁}`
with `R₀ ≠ R₁`, then the derived word `derivedWord w u R₁` is recurrent. -/
theorem isRecurrentOneSided_derivedWord {α : Type*} {w : ℕ → α} (hrec : IsRecurrentOneSided w)
    {u R₀ R₁ : List α} (hu : u ∈ oneSidedWordFactors w) (hret : returnWords w u = {R₀, R₁})
    (hne : R₀ ≠ R₁) :
    IsRecurrentOneSided (derivedWord w u R₁) := by
  refine isRecurrentOneSided_of_forall_prefix_reoccurs fun K ↦ ?_
  let z := infSlice (derivedWord w u R₁) 0 K
  obtain ⟨j, hj_ge, hj⟩ := hrec
    ((z.map (fun b ↦ bif b then R₁ else R₀)).flatten ++ u)
    (derivedWord_factor_mem_oneSidedWordFactors hrec hu hret ⟨0, by simp [z]⟩)
    (occurrenceSeq w u 1)
  rw [List.length_append] at hj
  obtain ⟨k, rfl⟩ := occurrenceSeq_surjective hrec hu (derivedWord_tail_u_of_slice hret z hj)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    subst hk_eq0; rw [show (1 : ℕ) = 0 + 1 from rfl] at hj_ge
    have := occurrenceSeq_lt_succ hrec hu 0; omega
  exact ⟨k, hk_pos, by simpa [z] using (decode_occurrenceSeq_eq hrec hu hret hne z k hj).2⟩

/-- **Derived-word renormalization (3)**: if every factor of `w` has exactly `2` return words,
then every factor of the derived word `derivedWord w u R₁` also has exactly `2` return words. -/
theorem ncard_returnWords_derivedWord_eq_two {α : Type*} {w : ℕ → α}
    (hrec : IsRecurrentOneSided w)
    (hret_all : ∀ v ∈ oneSidedWordFactors w, (returnWords w v).ncard = 2)
    {u R₀ R₁ : List α} (hu : u ∈ oneSidedWordFactors w) (hret : returnWords w u = {R₀, R₁})
    (hne : R₀ ≠ R₁) {z : List Bool} (hz : z ∈ oneSidedWordFactors (derivedWord w u R₁)) :
    (returnWords (derivedWord w u R₁) z).ncard = 2 := by
  let d := derivedWord w u R₁
  let φ : Bool → List α := fun b ↦ bif b then R₁ else R₀
  have hrec_d : IsRecurrentOneSided d := isRecurrentOneSided_derivedWord hrec hu hret hne
  have hinj : Function.Injective (fun xs : List Bool ↦ (xs.map φ).flatten) :=
    derivedWord_code_injective hret hne
  let U := (z.map φ).flatten ++ u
  have hU_mem : U ∈ oneSidedWordFactors w :=
    derivedWord_factor_mem_oneSidedWordFactors hrec hu hret hz
  have hmap : ∀ s ∈ returnWords d z, (s.map φ).flatten ∈ returnWords w U := by
    intro s hs
    rw [mem_returnWords_iff, isReturnWord_iff] at hs ⊢
    obtain ⟨a, b, hab, ha, hb, hno, rfl⟩ := hs
    have hno_U : ∀ p : ℕ, occurrenceSeq w u a < p → p < occurrenceSeq w u b →
        infSlice w p U.length ≠ U := by
      intro p hpa hpb hpU
      have hpU' : infSlice w p ((z.map φ).flatten.length + u.length) = (z.map φ).flatten ++ u := by
        simpa [U, List.length_append] using hpU
      obtain ⟨c, rfl⟩ := occurrenceSeq_surjective hrec hu (derivedWord_tail_u_of_slice hret z hpU')
      have hac : a < c := by
        by_contra hle; have := (occurrenceSeq_strictMono hrec hu).monotone (show c ≤ a by omega)
        omega
      have hcb : c < b := by
        by_contra hle; have := (occurrenceSeq_strictMono hrec hu).monotone (show b ≤ c by omega)
        omega
      exact hno c hac hcb (decode_occurrenceSeq_eq hrec hu hret hne z c hpU').2
    have hret_s : ((infSlice d a (b - a)).map φ).flatten =
        infSlice w (occurrenceSeq w u a) (occurrenceSeq w u b - occurrenceSeq w u a) := by
      have h := (infSlice_occurrenceSeq_add hrec hu hret a (b - a)).1
      rw [show a + (b - a) = b by omega] at h; exact h.symm
    have hU_a : infSlice w (occurrenceSeq w u a) U.length = U := by
      dsimp [U, d, φ]; simpa [d, ha] using occurrenceSeq_U_eq hrec hu hret a z.length
    have hU_b : infSlice w (occurrenceSeq w u b) U.length = U := by
      dsimp [U, d, φ]; simpa [d, hb] using occurrenceSeq_U_eq hrec hu hret b z.length
    exact ⟨occurrenceSeq w u a, occurrenceSeq w u b, (occurrenceSeq_strictMono hrec hu) hab,
      hU_a, hU_b, hno_U, hret_s⟩
  have hfin_U : (returnWords w U).Finite :=
    Set.finite_of_ncard_pos (by rw [hret_all U hU_mem]; decide)
  have hfin_z : (returnWords d z).Finite :=
    (hfin_U.subset (Set.image_subset_iff.mpr hmap)).of_finite_image hinj.injOn
  have hle2 : (returnWords d z).ncard ≤ 2 := by
    calc (returnWords d z).ncard
        = ((fun s : List Bool ↦ (s.map φ).flatten) '' returnWords d z).ncard :=
          (Set.ncard_image_of_injective _ hinj).symm
      _ ≤ (returnWords w U).ncard := Set.ncard_le_ncard (Set.image_subset_iff.mpr hmap) hfin_U
      _ = 2 := hret_all U hU_mem
  obtain ⟨i₀, hi₀⟩ := hz
  classical
  have hge1 : 1 ≤ (returnWords d z).ncard := by
    obtain ⟨j₀, hj₀_ge, hj₀⟩ := hrec_d z ⟨i₀, hi₀⟩ (i₀ + 1)
    have hex : ∃ j : ℕ, i₀ < j ∧ infSlice d j z.length = z := ⟨j₀, by omega, hj₀⟩
    let j₁ := Nat.find hex
    refine (Set.ncard_pos hfin_z).2 ⟨infSlice d i₀ (j₁ - i₀), ?_⟩
    rw [mem_returnWords_iff, isReturnWord_iff]
    exact ⟨i₀, j₁, (Nat.find_spec hex).1, hi₀,
      (Nat.find_spec hex).2, fun k h1 h2 heq ↦ Nat.find_min hex h2 ⟨h1, heq⟩, rfl⟩
  have hne1 : (returnWords d z).ncard ≠ 1 := by
    intro h1
    obtain ⟨s₀, hs₀_eq⟩ := Set.ncard_eq_one.mp h1
    have hs₀_mem : IsReturnWord d z s₀ := by
      rw [← mem_returnWords_iff, hs₀_eq]; exact Set.mem_singleton s₀
    have hs₀_pos : 0 < s₀.length := hs₀_mem.pos_length
    have hstep_at : ∀ a : ℕ, infSlice d a z.length = z →
        infSlice d a s₀.length = s₀ ∧ infSlice d (a + s₀.length) z.length = z := by
      intro a ha
      obtain ⟨j, hj_ge, hj⟩ := hrec_d z ⟨i₀, hi₀⟩ (a + 1)
      have hex : ∃ j' : ℕ, a < j' ∧ infSlice d j' z.length = z := ⟨j, by omega, hj⟩
      let j₁ := Nat.find hex
      have hret1 : infSlice d a (j₁ - a) ∈ returnWords d z := by
        rw [mem_returnWords_iff, isReturnWord_iff]
        exact ⟨a, j₁, (Nat.find_spec hex).1, ha, (Nat.find_spec hex).2,
          fun k h1 h2 heq ↦ Nat.find_min hex h2 ⟨h1, heq⟩, rfl⟩
      rw [hs₀_eq, Set.mem_singleton_iff] at hret1
      have hj₁_eq : j₁ = a + s₀.length := by
        have hlen := congrArg List.length hret1; rw [length_infSlice] at hlen
        have := (Nat.find_spec hex).1; omega
      rw [hj₁_eq, Nat.add_sub_cancel_left] at hret1
      exact ⟨hret1, by rw [← hj₁_eq]; exact (Nat.find_spec hex).2⟩
    have hstep : ∀ m : ℕ, infSlice d (i₀ + m * s₀.length) z.length = z := fun m ↦ by
      induction m with
      | zero => simpa using hi₀
      | succ m ihm => rw [Nat.succ_mul, ← Nat.add_assoc]; exact (hstep_at _ ihm).2
    have hper_d : ∀ t ≥ i₀, d (t + s₀.length) = d t := fun t ht ↦ by
      let q := (t - i₀) / s₀.length; let r := (t - i₀) % s₀.length
      have hdm := Nat.div_add_mod (t - i₀) s₀.length
      have hmc : q * s₀.length = s₀.length * q := Nat.mul_comm _ _
      have hr_lt : r < s₀.length := Nat.mod_lt (t - i₀) hs₀_pos
      have ht_eq : t = i₀ + q * s₀.length + r := by dsimp [q, r] at hmc ⊢; omega
      have heq := infSlice_getElem_of_eq ((hstep_at _ (hstep (q + 1))).1.trans
        (hstep_at _ (hstep q)).1.symm) hr_lt
      have ha : i₀ + (q + 1) * s₀.length + r = t + s₀.length := by rw [Nat.succ_mul]; omega
      rwa [ha, ← ht_eq] at heq
    let P := ((infSlice d i₀ s₀.length).map φ).flatten.length
    have hP_pos : 0 < P := by
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
        (l := infSlice d i₀ s₀.length) (by rw [length_infSlice]; exact hs₀_pos)) with
        ⟨b, bs, hbs⟩
      dsimp [P]; rw [hbs, List.map_cons, List.flatten_cons, List.length_append]
      have hpb : 0 < (φ b).length := (code_isReturnWord hret b).pos_length
      omega
    have hcode_len_step : ∀ t ≥ i₀,
        ((infSlice d (t + 1) s₀.length).map φ).flatten.length =
          ((infSlice d t s₀.length).map φ).flatten.length := fun t ht ↦ by
      have h1 : infSlice d t (s₀.length + 1) = [d t] ++ infSlice d (t + 1) s₀.length := by
        rw [Nat.add_comm s₀.length 1, infSlice_add, infSlice_one]
      have h2 : infSlice d t (s₀.length + 1) = infSlice d t s₀.length ++ [d (t + s₀.length)] := by
        rw [infSlice_add, infSlice_one]
      have hc := congrArg (fun l : List Bool ↦ (l.map φ).flatten.length) (h1.symm.trans h2)
      simp only [List.map_append, List.flatten_append, List.length_append, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hper_d t ht] at hc
      omega
    have hper_w : ∀ x ≥ occurrenceSeq w u i₀, w (x + P) = w x := by
      intro x hx
      have hex_k : ∃ k : ℕ, x < occurrenceSeq w u k :=
        ⟨x + 1, Nat.lt_of_succ_le ((occurrenceSeq_strictMono hrec hu).id_le (x + 1))⟩
      let k₁ := Nat.find hex_k
      have hk₁_gt : x < occurrenceSeq w u k₁ := Nat.find_spec hex_k
      have hk₁_pos : 0 < k₁ := by
        cases hk₁_eq : k₁ with
        | zero =>
          rw [hk₁_eq] at hk₁_gt
          have := (occurrenceSeq_strictMono hrec hu).monotone (Nat.zero_le i₀); omega
        | succ _ => omega
      let k := k₁ - 1
      have hxk : occurrenceSeq w u k ≤ x := by
        have := Nat.find_min hex_k (show k < k₁ by omega); omega
      have hxk1 : x < occurrenceSeq w u (k + 1) := by rwa [show k + 1 = k₁ by omega]
      have hki₀ : i₀ ≤ k := by
        have hk₁_gt_i₀ : i₀ < k₁ := by
          by_contra hle
          have := (occurrenceSeq_strictMono hrec hu).monotone (show k₁ ≤ i₀ by omega); omega
        dsimp [k]; omega
      have hocc_shift : occurrenceSeq w u (k + s₀.length) = occurrenceSeq w u k + P := by
        have h1 := (infSlice_occurrenceSeq_add hrec hu hret k s₀.length).2
        have hlen_eq : ((infSlice d k s₀.length).map φ).flatten.length = P := by
          have hdiff : ∀ m : ℕ, ((infSlice d (i₀ + m) s₀.length).map φ).flatten.length = P :=
            fun m ↦ by
            induction m with
            | zero => simp [P]
            | succ m ihm => rw [← Nat.add_assoc, hcode_len_step _ (by omega), ihm]
          rw [show k = i₀ + (k - i₀) by omega]; exact hdiff (k - i₀)
        rwa [hlen_eq] at h1
      have hslice_occ_eq : infSlice w (occurrenceSeq w u (k + s₀.length))
            (occurrenceSeq w u (k + 1) - occurrenceSeq w u k) =
          infSlice w (occurrenceSeq w u k) (occurrenceSeq w u (k + 1) - occurrenceSeq w u k) := by
        have hd_per : d (k + s₀.length) = d k := hper_d k hki₀
        have hlen_c : occurrenceSeq w u (k + s₀.length + 1) - occurrenceSeq w u (k + s₀.length) =
            occurrenceSeq w u (k + 1) - occurrenceSeq w u k := by
          have h1 := congrArg List.length (infSlice_occurrenceSeq_sub_eq hrec hu hret (k +
            s₀.length))
          have h2 := congrArg List.length (infSlice_occurrenceSeq_sub_eq hrec hu hret k)
          rw [length_infSlice] at h1 h2
          change _ = (bif d (k + s₀.length) then R₁ else R₀).length at h1
          change _ = (bif d k then R₁ else R₀).length at h2
          rw [h1, h2, hd_per]
        rw [infSlice_occurrenceSeq_sub_eq hrec hu hret k, ← hlen_c,
          infSlice_occurrenceSeq_sub_eq hrec hu hret (k + s₀.length)]
        change (bif d (k + s₀.length) then R₁ else R₀) = (bif d k then R₁ else R₀)
        rw [hd_per]
      have heq := infSlice_getElem_of_eq hslice_occ_eq
        (show x - occurrenceSeq w u k < occurrenceSeq w u (k + 1) - occurrenceSeq w u k by omega)
      rwa [hocc_shift,
        show occurrenceSeq w u k + P + (x - occurrenceSeq w u k) = x + P by omega,
        show occurrenceSeq w u k + (x - occurrenceSeq w u k) = x by omega] at heq
    exact not_isEventuallyPeriodicOneSided_of_forall_ncard_returnWords_eq_two hret_all
      ⟨P, hP_pos, occurrenceSeq w u i₀, hper_w⟩
  dsimp [d] at hge1 hle2 hne1
  omega

end DerivedWordAPI

/-! ### 2. Converse and Full Characterization of Vuillon's Theorem -/

section ConverseVuillon

private structure DerivedData (w : ℕ → Bool) (u : List Bool) where
  ret0 : List Bool
  ret1 : List Bool
  code_ne : ret0 ≠ ret1
  ret_eq : returnWords w u = {ret0, ret1}
  hrec : IsRecurrentOneSided w
  hu : u ∈ oneSidedWordFactors w

private noncomputable def mkDerivedData {w : ℕ → Bool}
    (hrec : IsRecurrentOneSided w) {u : List Bool} (hu : u ∈ oneSidedWordFactors w)
    (hcard : (returnWords w u).ncard = 2) : DerivedData w u := by
  classical
  have hex2 := Set.ncard_eq_two.mp hcard
  exact
    { ret0 := hex2.choose
      ret1 := hex2.choose_spec.choose
      code_ne := hex2.choose_spec.choose_spec.1
      ret_eq := hex2.choose_spec.choose_spec.2
      hrec := hrec
      hu := hu }

private def DerivedData.code {w : ℕ → Bool} {u : List Bool} (D : DerivedData w u) (b : Bool) :
    List Bool :=
  bif b then D.ret1 else D.ret0

private noncomputable def DerivedData.occ {w : ℕ → Bool} {u : List Bool}
    (_D : DerivedData w u) : ℕ → ℕ :=
  occurrenceSeq w u

private noncomputable def DerivedData.word {w : ℕ → Bool} {u : List Bool}
    (D : DerivedData w u) : ℕ → Bool :=
  derivedWord w u D.ret1

private lemma DerivedData.code_isReturnWord {w : ℕ → Bool} {u : List Bool}
    (D : DerivedData w u) (b : Bool) : IsReturnWord w u (D.code b) := by
  rw [← mem_returnWords_iff, D.ret_eq]; cases b <;> simp [DerivedData.code]

private lemma DerivedData.ret_eq_code {w : ℕ → Bool} {u : List Bool} (D : DerivedData w u) :
    returnWords w u = {D.code false, D.code true} :=
  D.ret_eq

private lemma DerivedData.occ_eq {w : ℕ → Bool} {u : List Bool} (D : DerivedData w u) (k : ℕ) :
    infSlice w (D.occ k) u.length = u :=
  infSlice_occurrenceSeq D.hrec D.hu k

private lemma DerivedData.occ_lt {w : ℕ → Bool} {u : List Bool} (D : DerivedData w u) (k : ℕ) :
    D.occ k < D.occ (k + 1) :=
  occurrenceSeq_lt_succ D.hrec D.hu k

private lemma DerivedData.occ_no {w : ℕ → Bool} {u : List Bool} (D : DerivedData w u)
    (k j : ℕ) (h1 : D.occ k < j) (h2 : j < D.occ (k + 1)) : infSlice w j u.length ≠ u :=
  occurrenceSeq_no_between D.hrec D.hu k j h1 h2

private lemma DerivedData.occ_mono {w : ℕ → Bool} {u : List Bool} (D : DerivedData w u) :
    StrictMono D.occ :=
  occurrenceSeq_strictMono D.hrec D.hu

private lemma DerivedData.occ_surj {w : ℕ → Bool} {u : List Bool} (D : DerivedData w u)
    {j : ℕ} (hj : infSlice w j u.length = u) : ∃ k : ℕ, D.occ k = j :=
  occurrenceSeq_surjective D.hrec D.hu hj

private lemma DerivedData.slice_occ {w : ℕ → Bool} {u : List Bool} (D : DerivedData w u) (k : ℕ) :
    infSlice w (D.occ k) (D.occ (k + 1) - D.occ k) = D.code (D.word k) :=
  infSlice_occurrenceSeq_sub_eq D.hrec D.hu D.ret_eq k

private lemma bool_eq_not_of_ne : ∀ a b : Bool, a ≠ b → a = !b := by decide

private lemma not_two_rightSpecial_len_one {w : ℕ → Bool}
    (hret : ∀ u ∈ oneSidedWordFactors w, (returnWords w u).ncard = 2)
    (hrec : IsRecurrentOneSided w)
    (hRS_gt1 : 1 < {v ∈ oneSidedLanguageOfLength w 1 | IsRightSpecial w v}.ncard) : False := by
  set RS := {v ∈ oneSidedLanguageOfLength w 1 | IsRightSpecial w v}
  obtain ⟨v₁, hv₁, v₂, hv₂, hv_ne⟩ :=
    (Set.one_lt_ncard ((oneSidedLanguageOfLength_finite w 1).subset
      (Set.sep_subset _ _))).mp hRS_gt1
  obtain ⟨b₁, rfl⟩ := List.length_eq_one_iff.mp (length_eq_of_mem_oneSidedLanguageOfLength hv₁.1)
  obtain ⟨b₂, rfl⟩ := List.length_eq_one_iff.mp (length_eq_of_mem_oneSidedLanguageOfLength hv₂.1)
  have hrs_all : ∀ b : Bool, IsRightSpecial w [b] := fun b ↦ by
    cases b <;> cases b₁ <;> cases b₂ <;> first | exact absurd rfl hv_ne | exact hv₁.2 | exact hv₂.2
  simp only [isRightSpecial_bool_iff] at hrs_all
  have h0_mem : [false] ∈ oneSidedWordFactors w := by
    obtain ⟨i, hi⟩ := (hrs_all true).1
    exact ⟨i + 1, by simpa [infSlice_drop] using congrArg (List.drop 1) hi⟩
  let D := mkDerivedData hrec h0_mem (hret [false] h0_mem)
  have hd_aper : ¬ IsEventuallyPeriodicOneSided D.word :=
    not_isEventuallyPeriodicOneSided_of_forall_ncard_returnWords_eq_two
      (fun z hz ↦ ncard_returnWords_derivedWord_eq_two hrec hret h0_mem D.ret_eq D.code_ne hz)
  have hret_0 : IsReturnWord w [false] [false] := by
    obtain ⟨i, hi⟩ := (hrs_all false).1
    rw [isReturnWord_iff]
    refine ⟨i, i + 1, by omega, ?_, ?_, fun _ h1 h2 ↦ by omega, ?_⟩
    · simpa [infSlice_take] using congrArg (List.take 1) hi
    · simpa [infSlice_drop] using congrArg (List.drop 1) hi
    · simpa [infSlice_take] using congrArg (List.take 1) hi
  have h11_fac : [true, true] ∈ oneSidedWordFactors w := (hrs_all true).2
  obtain ⟨i11, hi11⟩ := h11_fac
  obtain ⟨j11, _, hj11⟩ := hrec [true, true] ⟨i11, hi11⟩ (D.occ 0)
  have hj11_gt0 : D.occ 0 < j11 := by
    by_contra hle
    have heq0 : j11 = D.occ 0 := by omega
    subst heq0
    have h0 := D.occ_eq 0; have htake := congrArg (List.take 1) hj11
    rw [infSlice_take] at htake
    simp only [Nat.zero_add, List.length_cons, List.length_nil, Nat.min_eq_left,
      Nat.reduceLeDiff, infSlice_one, List.take_succ_cons, List.take_zero, List.cons.injEq,
      and_true] at h0 htake
    rw [h0] at htake; contradiction
  have hex_blk : ∃ k : ℕ, j11 < D.occ k :=
    ⟨j11 + 1, Nat.lt_of_succ_le (D.occ_mono.id_le (j11 + 1))⟩
  classical
  let k₁ := Nat.find hex_blk
  have hk₁_gt : j11 < D.occ k₁ := Nat.find_spec hex_blk
  have hk₁_pos : 0 < k₁ := by
    cases hk₁_eq : k₁ with | zero => rw [hk₁_eq] at hk₁_gt; omega | succ _ => omega
  let k₀ := k₁ - 1
  have hk₀_le : D.occ k₀ ≤ j11 := by
    have := Nat.find_min hex_blk (show k₀ < k₁ by omega); omega
  have hj11_lt_k₁ : j11 < D.occ (k₀ + 1) := by rwa [show k₀ + 1 = k₁ by omega]
  have hj11_add1_lt : j11 + 1 < D.occ (k₀ + 1) := by
    by_contra hge
    have hocc_end := D.occ_eq (k₀ + 1)
    have hdrop := congrArg (List.drop 1) hj11
    rw [infSlice_drop] at hdrop
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, List.drop_succ_cons,
      List.drop_zero] at hocc_end hdrop
    rw [← show j11 + 1 = D.occ (k₀ + 1) by omega, hdrop] at hocc_end
    simp only [List.cons.injEq, and_true] at hocc_end
    contradiction
  let R_long := infSlice w (D.occ k₀) (D.occ (k₀ + 1) - D.occ k₀)
  have hret_k₀ : IsReturnWord w [false] R_long := by
    rw [isReturnWord_iff]
    exact ⟨D.occ k₀, D.occ (k₀ + 1), D.occ_lt k₀, D.occ_eq k₀, D.occ_eq (k₀ + 1), D.occ_no k₀, rfl⟩
  have hlen_k₀ : 2 ≤ R_long.length := by dsimp [R_long]; rw [length_infSlice]; omega
  have hne_0_k₀ : [false] ≠ R_long := fun h ↦ by
    have := congrArg List.length h; simp at this; omega
  have hset_0 : returnWords w [false] = {[false], R_long} := by
    have hfin0 : (returnWords w [false]).Finite :=
      Set.finite_of_ncard_pos (by rw [hret [false] h0_mem]; decide)
    exact (Set.eq_of_subset_of_ncard_le
      (by rintro r (rfl | rfl) <;> rw [mem_returnWords_iff] <;> [exact hret_0; exact hret_k₀])
      (by rw [hret [false] h0_mem, Set.ncard_pair hne_0_k₀]) hfin0).symm
  have hcode_cases : ∃ b_long : Bool,
      D.code (!b_long) = [false] ∧ 2 ≤ (D.code b_long).length ∧
      ∀ (t : ℕ) (ht0 : 0 < t) (htb : t < (D.code b_long).length),
        (D.code b_long)[t] = true := by
    have hmem0 : [false] ∈ ({D.code false, D.code true} : Set (List Bool)) := by
      rw [← D.ret_eq_code, hset_0]; simp
    have hmem1 : R_long ∈ ({D.code false, D.code true} : Set (List Bool)) := by
      rw [← D.ret_eq_code, hset_0]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem0 hmem1
    have hlong_tail : ∀ (t : ℕ) (ht0 : 0 < t) (htb : t < R_long.length),
        R_long[t] = true := fun t ht0 htb ↦ by
      have hne_f : w (D.occ k₀ + t) ≠ false := fun hf ↦
        D.occ_no k₀ (D.occ k₀ + t) (by omega)
          (by dsimp [R_long] at htb; rw [length_infSlice] at htb; omega)
          (by simp [infSlice_one, hf])
      dsimp [R_long]; rw [getElem_infSlice]
      exact bool_eq_not_of_ne _ false hne_f
    rcases hmem0 with h0f | h0t <;> rcases hmem1 with h1f | h1t
    · exact absurd (h0f.trans h1f.symm) hne_0_k₀
    · exact ⟨true, h0f.symm, h1t ▸ hlen_k₀,
        fun t ht0 htb ↦ by simpa [h1t] using hlong_tail t ht0 (h1t ▸ htb)⟩
    · exact ⟨false, h0t.symm, h1f ▸ hlen_k₀,
        fun t ht0 htb ↦ by simpa [h1f] using hlong_tail t ht0 (h1f ▸ htb)⟩
    · exact absurd (h0t.trans h1t.symm) hne_0_k₀
  obtain ⟨b_long, hcode_short, hcode_long_len, hcode_long_tail⟩ := hcode_cases
  have hgap_ret : ∀ a b : ℕ, a < b → D.word a = b_long → D.word b = b_long →
      (∀ c : ℕ, a < c → c < b → D.word c = !b_long) →
      IsReturnWord w [true] ([true] ++ List.replicate (b - a) false) := by
    intro a b hab hda hdb hmid
    have hocc_mid : ∀ c : ℕ, a + 1 ≤ c → c ≤ b →
        D.occ c = D.occ (a + 1) + (c - (a + 1)) ∧
        ∀ s : ℕ, s < c - (a + 1) → w (D.occ (a + 1) + s) = false := by
      intro c hca _
      induction c, hca using Nat.le_induction with
      | base => simp
      | succ c hca ihc =>
        have hstep_c : D.occ (c + 1) = D.occ c + 1 := by
          have hsc := D.slice_occ c
          rw [hmid c (by omega) (by omega), hcode_short] at hsc
          have hlen_sc := congrArg List.length hsc; rw [length_infSlice] at hlen_sc
          have hlt_c := D.occ_lt c; simp at hlen_sc; omega
        have hwc : w (D.occ c) = false := by
          have := D.occ_eq c; simpa [infSlice_one] using this
        refine ⟨by omega, fun s hs ↦ ?_⟩
        by_cases hlast : s = c - (a + 1)
        · subst hlast; rwa [← (ihc (by omega)).1]
        · exact (ihc (by omega)).2 s (by omega)
    obtain ⟨hocc_b, hzeros_mid⟩ := hocc_mid b (by omega) le_rfl
    have ha_slice := D.slice_occ a; rw [hda] at ha_slice
    have ha_len : D.occ (a + 1) - D.occ a = (D.code b_long).length := by
      have := congrArg List.length ha_slice; rwa [length_infSlice] at this
    have hb_slice := D.slice_occ b; rw [hdb] at hb_slice
    let p₁ := D.occ (a + 1) - 1; let p₂ := D.occ b + 1
    have hp₁_true : w p₁ = true := by
      have hidx_lt : (D.code b_long).length - 1 < (D.code b_long).length := by omega
      have hget := congrArg (fun l : List Bool ↦ l[(D.code b_long).length - 1]?) ha_slice
      rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega),
        List.getElem?_eq_getElem hidx_lt, getElem_infSlice] at hget
      have heq := Option.some.inj hget
      rw [hcode_long_tail _ (by omega) hidx_lt] at heq
      rwa [show D.occ a + ((D.code b_long).length - 1) = p₁ by dsimp [p₁]; omega] at heq
    have hp₂_true : w p₂ = true := by
      have hb_len : D.occ (b + 1) - D.occ b = (D.code b_long).length := by
        have := congrArg List.length hb_slice; rwa [length_infSlice] at this
      have hget := congrArg (fun l : List Bool ↦ l[1]?) hb_slice
      rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega),
        List.getElem?_eq_getElem (by omega), getElem_infSlice] at hget
      have heq := Option.some.inj hget
      rwa [hcode_long_tail 1 (by omega) (by omega)] at heq
    have hwb_false : w (D.occ b) = false := by
      have := D.occ_eq b; simpa [infSlice_one] using this
    rw [isReturnWord_iff]
    refine ⟨p₁, p₂, by dsimp [p₁, p₂]; omega, by simp [hp₁_true], by simp [hp₂_true],
      fun t ht1 ht2 heq ↦ ?_, ?_⟩
    · simp only [List.length_singleton, infSlice_one, List.cons.injEq, and_true] at heq
      by_cases htb : t = D.occ b
      · subst htb; rw [hwb_false] at heq; contradiction
      · have hw_t := hzeros_mid (t - D.occ (a + 1)) (by dsimp [p₁, p₂] at ht1 ht2; omega)
        rw [show D.occ (a + 1) + (t - D.occ (a + 1)) = t by dsimp [p₁] at ht1; omega,
          heq] at hw_t; contradiction
    · have hp_diff : p₂ - p₁ = b - a + 1 := by dsimp [p₁, p₂]; omega
      refine List.ext_getElem (by simp [hp_diff]) fun r hr _ ↦ ?_
      rw [getElem_infSlice]
      simp only [List.length_append, List.length_singleton, List.length_replicate] at hr
      rcases r with _ | r
      · simpa using hp₁_true
      · simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_replicate]
        by_cases hrl : r = b - (a + 1)
        · subst hrl; rw [show p₁ + (b - (a + 1) + 1) = D.occ b by dsimp [p₁]; omega]
          exact hwb_false.symm
        · rw [show p₁ + (r + 1) = D.occ (a + 1) + r by dsimp [p₁]; omega]
          exact (hzeros_mid r (by omega)).symm
  have h1_mem : [true] ∈ oneSidedWordFactors w :=
    ⟨i11, by simpa [infSlice_take] using congrArg (List.take 1) hi11⟩
  have hret_1 : IsReturnWord w [true] [true] := by
    rw [isReturnWord_iff]
    exact ⟨i11, i11 + 1, by omega, by simpa [infSlice_take] using congrArg (List.take 1) hi11,
      by simpa [infSlice_drop] using congrArg (List.drop 1) hi11,
      fun _ h1 h2 ↦ by omega, by simpa [infSlice_take] using congrArg (List.take 1) hi11⟩
  have hex_blong : ∀ N : ℕ, ∃ a ≥ N, D.word a = b_long := fun N ↦ by
    by_contra hno; push Not at hno; apply hd_aper
    refine ⟨1, zero_lt_one, N, fun i hi ↦ ?_⟩
    rw [bool_eq_not_of_ne (D.word (i + 1)) b_long (fun h ↦ hno (i + 1) (by omega) h),
      bool_eq_not_of_ne (D.word i) b_long (fun h ↦ hno i hi h)]
  obtain ⟨N₀, _, hN₀⟩ := hex_blong 0
  let nextBlong : ℕ → ℕ := fun a ↦ Nat.find (hex_blong (a + 1))
  have hnext_gt : ∀ a : ℕ, a < nextBlong a := fun a ↦
    Nat.lt_of_succ_le (Nat.find_spec (hex_blong (a + 1))).1
  have hnext_eq : ∀ a : ℕ, D.word (nextBlong a) = b_long := fun a ↦
    (Nat.find_spec (hex_blong (a + 1))).2
  have hnext_mid : ∀ a c : ℕ, a < c → c < nextBlong a → D.word c = !b_long :=
    fun a c h1 h2 ↦ bool_eq_not_of_ne _ _ fun hbc ↦
      Nat.find_min (hex_blong (a + 1)) h2 ⟨by omega, hbc⟩
  let d₀ := nextBlong N₀ - N₀
  have hd₀_pos : 0 < d₀ := Nat.sub_pos_of_lt (hnext_gt N₀)
  have hset_1 : returnWords w [true] = {[true], [true] ++ List.replicate d₀ false} := by
    have hfin1 : (returnWords w [true]).Finite :=
      Set.finite_of_ncard_pos (by rw [hret [true] h1_mem]; decide)
    exact (Set.eq_of_subset_of_ncard_le
      (by rintro r (rfl | rfl) <;> [exact mem_returnWords_iff.mpr hret_1;
            exact mem_returnWords_iff.mpr
              (hgap_ret N₀ (nextBlong N₀) (hnext_gt N₀) hN₀ (hnext_eq N₀) (hnext_mid N₀))])
      (by rw [hret [true] h1_mem, Set.ncard_pair (fun h ↦ by
            have := congrArg List.length h; simp at this; omega)]) hfin1).symm
  have hgap_const : ∀ a : ℕ, D.word a = b_long → nextBlong a = a + d₀ := fun a ha ↦ by
    have hmem_set : [true] ++ List.replicate (nextBlong a - a) false ∈
        ({[true], [true] ++ List.replicate d₀ false} : Set (List Bool)) := by
      rw [← hset_1]
      exact mem_returnWords_iff.mpr
        (hgap_ret a (nextBlong a) (hnext_gt a) ha (hnext_eq a) (hnext_mid a))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_set
    rcases hmem_set with h1 | h2
    · exfalso; have hlen1 := congrArg List.length h1; have hlt := hnext_gt a; simp at hlen1; omega
    · have hlen2 := congrArg List.length h2; have hlt := hnext_gt a; simp at hlen2; omega
  have hgap_seq : ∀ m : ℕ, D.word (N₀ + m * d₀) = b_long := fun m ↦ by
    induction m with
    | zero => simpa using hN₀
    | succ m ihm =>
      rw [Nat.succ_mul, ← Nat.add_assoc, ← hgap_const (N₀ + m * d₀) ihm]
      exact hnext_eq (N₀ + m * d₀)
  have hper_d_blong : ∀ t : ℕ, D.word (N₀ + t) = b_long ↔ t % d₀ = 0 := fun t ↦ by
    have hdm := Nat.div_add_mod t d₀
    have hmc : (t / d₀) * d₀ = d₀ * (t / d₀) := Nat.mul_comm _ _
    have hr_lt : t % d₀ < d₀ := Nat.mod_lt t hd₀_pos
    by_cases hr0 : t % d₀ = 0
    · refine ⟨fun _ ↦ hr0, fun _ ↦ ?_⟩
      rw [show N₀ + t = N₀ + (t / d₀) * d₀ by omega]; exact hgap_seq (t / d₀)
    · refine ⟨fun hwt ↦ ?_, fun h ↦ absurd h hr0⟩
      have hmid := hnext_mid (N₀ + (t / d₀) * d₀) (N₀ + t) (by omega)
        (by rw [hgap_const (N₀ + (t / d₀) * d₀) (hgap_seq (t / d₀))]; omega)
      rw [hwt] at hmid
      exact absurd hmid (by cases b_long <;> decide)
  apply hd_aper
  refine ⟨d₀, hd₀_pos, N₀, fun i hi ↦ ?_⟩
  have h1 : D.word (i + d₀) = b_long ↔ (i - N₀) % d₀ = 0 := by
    rw [show i + d₀ = N₀ + ((i - N₀) + d₀) by omega, hper_d_blong, Nat.add_mod_right]
  have h2 : D.word i = b_long ↔ (i - N₀) % d₀ = 0 := by
    conv_lhs => rw [show i = N₀ + (i - N₀) by omega]
    exact hper_d_blong (i - N₀)
  by_cases hm : (i - N₀) % d₀ = 0
  · rw [h1.mpr hm, h2.mpr hm]
  · rw [bool_eq_not_of_ne _ _ (fun h ↦ hm (h1.mp h)),
      bool_eq_not_of_ne _ _ (fun h ↦ hm (h2.mp h))]

private lemma not_two_rightSpecial_len_ge_two {w : ℕ → Bool}
    (hret : ∀ u ∈ oneSidedWordFactors w, (returnWords w u).ncard = 2)
    (hrec : IsRecurrentOneSided w) {n : ℕ} (hn2 : 2 ≤ n)
    (hcomp_prev : oneSidedComplexity w (n - 1) = n)
    (hcomp_n : oneSidedComplexity w n = n + 1)
    (hih2 : ∀ w' : ℕ → Bool,
      (∀ u ∈ oneSidedWordFactors w', (returnWords w' u).ncard = 2) →
      oneSidedComplexity w' 2 = 3)
    (hRS_gt1 : 1 < {v ∈ oneSidedLanguageOfLength w n | IsRightSpecial w v}.ncard) : False := by
  set RS := {v ∈ oneSidedLanguageOfLength w n | IsRightSpecial w v}
  obtain ⟨v₁, hv₁, v₂, hv₂, hv_ne⟩ :=
    (Set.one_lt_ncard ((oneSidedLanguageOfLength_finite w n).subset
      (Set.sep_subset _ _))).mp hRS_gt1
  have hrs_prev_card : {v ∈ oneSidedLanguageOfLength w (n - 1) | IsRightSpecial w v}.ncard = 1 := by
    have hd := oneSidedComplexity_succ_bool_eq_add_ncard w (n - 1)
    rw [show n - 1 + 1 = n by omega, hcomp_n, hcomp_prev] at hd; omega
  obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp hrs_prev_card
  have hu_mem_set : u ∈ {v ∈ oneSidedLanguageOfLength w (n - 1) | IsRightSpecial w v} := by
    rw [hu_eq]; exact Set.mem_singleton u
  have hu_len : u.length = n - 1 := length_eq_of_mem_oneSidedLanguageOfLength hu_mem_set.1
  have hu_fac : u ∈ oneSidedWordFactors w := by
    obtain ⟨i, hi⟩ := hu_mem_set.1; exact ⟨i, by rw [hu_len]; exact hi⟩
  have hdrop_eq : ∀ v ∈ RS, v.drop 1 = u := fun v hv ↦ by
    have hv_len : v.length = n := length_eq_of_mem_oneSidedLanguageOfLength hv.1
    have hdrop_mem : v.drop 1 ∈ oneSidedLanguageOfLength w (n - 1) := by
      obtain ⟨i, hi⟩ := hv.1; refine ⟨i + 1, ?_⟩
      have h1 := congrArg (List.drop 1) hi; rw [infSlice_drop] at h1; exact h1
    have hmem : v.drop 1 ∈ {x ∈ oneSidedLanguageOfLength w (n - 1) | IsRightSpecial w x} :=
      ⟨hdrop_mem, hv.2.drop_one_bool (by omega)⟩
    rw [hu_eq, Set.mem_singleton_iff] at hmem
    exact hmem
  have hv1_len : v₁.length = n := length_eq_of_mem_oneSidedLanguageOfLength hv₁.1
  have hv2_len : v₂.length = n := length_eq_of_mem_oneSidedLanguageOfLength hv₂.1
  have hv_decomp : ∀ (v : List Bool) (hv : v ∈ RS),
      v = [v[0]'(by have := length_eq_of_mem_oneSidedLanguageOfLength hv.1; omega)] ++ u :=
    fun v hv ↦ by
      have hvl := length_eq_of_mem_oneSidedLanguageOfLength hv.1
      have hdu := hdrop_eq v hv
      cases v with
      | nil => simp at hvl; omega
      | cons x xs => simp only [List.drop_succ_cons, List.drop_zero] at hdu; simp [hdu]
  have hv1_decomp := hv_decomp v₁ hv₁
  have hv2_decomp := hv_decomp v₂ hv₂
  have hhead_ne : v₁[0]'(by omega) ≠ v₂[0]'(by omega) := fun h ↦
    hv_ne (hv1_decomp.trans (by rw [h, ← hv2_decomp]))
  have hall4 : ∀ a b : Bool, [a] ++ u ++ [b] ∈ oneSidedWordFactors w := fun a b ↦ by
    have ha_rs : IsRightSpecial w ([a] ++ u) := by
      rcases eq_or_ne a (v₁[0]'(by omega)) with ha1 | ha1
      · rw [ha1, ← hv1_decomp]; exact hv₁.2
      · have ha2 : a = v₂[0]'(by omega) := by
          cases ha_eq : a <;> cases h1 : v₁[0]'(by omega) <;> cases h2 : v₂[0]'(by omega)
          all_goals first
            | exact absurd (h1.trans h2.symm) hhead_ne
            | exact absurd (ha_eq.trans h1.symm) ha1
            | rfl
        rw [ha2, ← hv2_decomp]; exact hv₂.2
    rw [isRightSpecial_bool_iff] at ha_rs
    cases b
    · exact ha_rs.1
    · exact ha_rs.2
  let D := mkDerivedData hrec hu_fac (hret u hu_fac)
  have hcomp_d2 : oneSidedComplexity D.word 2 = 3 :=
    hih2 D.word (fun z hz ↦ ncard_returnWords_derivedWord_eq_two hrec hret hu_fac D.ret_eq
      D.code_ne hz)
  let lastLetter : Bool → Bool := fun c ↦
    (D.code c)[(D.code c).length - 1]'(
      Nat.sub_lt (D.code_isReturnWord c).pos_length Nat.zero_lt_one)
  let afterLetter : Bool → Bool := fun c ↦
    (D.code c ++ u)[u.length]'(by
      rw [List.length_append]; have := (D.code_isReturnWord c).pos_length; omega)
  have hocc_triple : ∀ x y : Bool, [x] ++ u ++ [y] ∈ oneSidedWordFactors w →
      ∃ k : ℕ, lastLetter (D.word k) = x ∧ afterLetter (D.word (k + 1)) = y :=
    fun x y ⟨i, hi⟩ ↦ by
      obtain ⟨j, _, hj⟩ := hrec ([x] ++ u ++ [y]) ⟨i, hi⟩ (D.occ 0 + 1)
      have hj_u : infSlice w (j + 1) u.length = u := by
        have h1 := congrArg (fun l : List Bool ↦ (l.drop 1).take u.length) hj
        rw [infSlice_drop, infSlice_take, Nat.min_eq_left (by simp),
          List.singleton_append, List.cons_append, List.drop_succ_cons, List.drop_zero,
          List.take_left] at h1
        exact h1
      obtain ⟨k₁, hk₁⟩ := D.occ_surj hj_u
      have hk₁_pos : 0 < k₁ := by
        cases hk₁_eq : k₁ with | zero => rw [hk₁_eq] at hk₁; omega | succ _ => omega
      let k₀ := k₁ - 1
      have hk₀_succ : k₀ + 1 = k₁ := Nat.sub_add_cancel hk₁_pos
      have hlt_k₀ : D.occ k₀ < D.occ k₁ := hk₀_succ ▸ D.occ_lt k₀
      refine ⟨k₀, ?_, ?_⟩
      · have hsc := D.slice_occ k₀
        have hlen_c : (D.code (D.word k₀)).length = D.occ k₁ - D.occ k₀ := by
          have := congrArg List.length hsc; rw [length_infSlice, hk₀_succ] at this; exact this.symm
        have hget := congrArg (fun l : List Bool ↦ l[(D.code (D.word k₀)).length - 1]?) hsc
        rw [List.getElem?_eq_getElem (by rw [length_infSlice, hk₀_succ]; omega),
          List.getElem?_eq_getElem (Nat.sub_lt (D.code_isReturnWord _).pos_length Nat.zero_lt_one),
          getElem_infSlice] at hget
        have heq := Option.some.inj hget
        rw [show D.occ k₀ + ((D.code (D.word k₀)).length - 1) = j by omega] at heq
        have hwj : w j = x := by
          have h0 := congrArg (fun l : List Bool ↦ l[0]?) hj
          rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
            getElem_infSlice, Nat.add_zero] at h0
          exact Option.some.inj h0
        exact heq.symm.trans hwj
      · rw [hk₀_succ]
        have hpos_c := (D.code_isReturnWord (D.word k₁)).pos_length
        have hcomplete : infSlice w (D.occ k₁) ((D.code (D.word k₁)).length + u.length) =
            D.code (D.word k₁) ++ u := by
          rw [infSlice_add, ← D.slice_occ k₁, length_infSlice,
            show D.occ k₁ + (D.occ (k₁ + 1) - D.occ k₁) = D.occ (k₁ + 1) by
              have := D.occ_lt k₁; omega, D.occ_eq (k₁ + 1)]
        have hget := congrArg (fun l : List Bool ↦ l[u.length]?) hcomplete
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega),
          List.getElem?_eq_getElem (by rw [List.length_append]; omega),
          getElem_infSlice] at hget
        have heq := Option.some.inj hget
        have hw_after : w (j + 1 + u.length) = y := by
          have hy := congrArg (fun l : List Bool ↦ l[1 + u.length]?) hj
          rw [List.getElem?_eq_getElem (by simp; omega),
            List.getElem?_eq_getElem (by simp; omega), getElem_infSlice] at hy
          have hidx_eq : ([x] ++ u ++ [y])[1 + u.length]'(by
              simp only [List.length_append, List.length_singleton]; omega) = y := by
            have hlen_xu : ([x] ++ u).length ≤ 1 + u.length := by
              simp only [List.length_append, List.length_singleton]; omega
            rw [List.getElem_append_right hlen_xu]
            simp
          rw [Nat.add_assoc]
          exact (Option.some.inj hy).trans hidx_eq
        rw [hk₁] at heq; exact heq.symm.trans hw_after
  have hlast_inj : Function.Injective lastLetter :=
    Finite.injective_iff_surjective.mpr fun x ↦
      let ⟨k, hk, _⟩ := hocc_triple x false (hall4 x false); ⟨D.word k, hk⟩
  have hafter_inj : Function.Injective afterLetter :=
    Finite.injective_iff_surjective.mpr fun y ↦
      let ⟨k, _, hk⟩ := hocc_triple false y (hall4 false y); ⟨D.word (k + 1), hk⟩
  have hpair_mem : ∀ a b : Bool, [a, b] ∈ oneSidedLanguageOfLength D.word 2 := fun a b ↦ by
    obtain ⟨k, hlk, hak⟩ := hocc_triple (lastLetter a) (afterLetter b)
      (hall4 (lastLetter a) (afterLetter b))
    exact ⟨k, by
      rw [show (2 : ℕ) = 1 + 1 from rfl, infSlice_add, infSlice_one, infSlice_one,
        hlast_inj hlk, hafter_inj hak]; rfl⟩
  have hsub4 : ({[false, false], [false, true], [true, false], [true, true]} : Set (List Bool)) ⊆
      oneSidedLanguageOfLength D.word 2 := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact hpair_mem false false
    · exact hpair_mem false true
    · exact hpair_mem true false
    · exact hpair_mem true true
  have hcard4 : ({[false, false], [false, true], [true, false], [true, true]} :
      Set (List Bool)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_pair (by decide)]
  have hge4 : 4 ≤ oneSidedComplexity D.word 2 := by
    rw [oneSidedComplexity_def, ← hcard4]
    exact Set.ncard_le_ncard hsub4 (oneSidedLanguageOfLength_finite D.word 2)
  omega

/-- Converse direction of Vuillon's theorem: if every factor of `w : ℕ → Bool` has exactly `2`
return words, then `oneSidedComplexity w n = n + 1` for every `n : ℕ`. -/
theorem oneSidedComplexity_eq_succ_of_forall_ncard_returnWords_eq_two {w : ℕ → Bool}
    (hret : ∀ u ∈ oneSidedWordFactors w, (returnWords w u).ncard = 2) :
    ∀ n : ℕ, oneSidedComplexity w n = n + 1 := by
  intro m
  induction m using Nat.strongRecOn generalizing w with
  | ind m ih =>
    have hrec : IsRecurrentOneSided w :=
      isRecurrentOneSided_of_forall_returnWords_nonempty fun u hu ↦
        Set.nonempty_of_ncard_ne_zero (by rw [hret u hu]; decide)
    have haper : ¬ IsEventuallyPeriodicOneSided w :=
      not_isEventuallyPeriodicOneSided_of_forall_ncard_returnWords_eq_two hret
    rcases m with _ | _ | k
    · exact oneSidedComplexity_zero w
    · have hge2 := add_one_le_oneSidedComplexity_of_not_eventually_periodic w haper 1
      have hle2 : oneSidedComplexity w 1 ≤ 2 := by simpa using oneSidedComplexity_le_card_pow w 1
      simp only [Nat.zero_add] at *; omega
    · set n := k + 1
      have hcomp_n : oneSidedComplexity w n = n + 1 := ih n (by omega) hret
      have hdiff := oneSidedComplexity_succ_bool_eq_add_ncard w n
      rw [hcomp_n] at hdiff
      set RS := {v ∈ oneSidedLanguageOfLength w n | IsRightSpecial w v}
      have hge1 : 1 ≤ RS.ncard := by
        have hlow := add_one_le_oneSidedComplexity_of_not_eventually_periodic w haper (n + 1)
        dsimp [RS, n] at hdiff hlow ⊢
        omega
      have hle1 : RS.ncard ≤ 1 := by
        by_contra hgt1
        rcases k with _ | k'
        · exact not_two_rightSpecial_len_one hret hrec (by dsimp [RS, n] at hgt1 ⊢; omega)
        · exact not_two_rightSpecial_len_ge_two hret hrec (by dsimp [n]; omega)
            (by have := ih (n - 1) (by omega) hret; omega) hcomp_n
            (fun w' hw' ↦ ih 2 (by omega) hw') (by dsimp [RS, n] at hgt1 ⊢; omega)
      dsimp [RS, n] at hdiff hge1 hle1 ⊢
      omega

/-- **Vuillon's theorem (2001)**: a one-sided binary infinite word `w : ℕ → Bool` has Sturmian
subword complexity `oneSidedComplexity w n = n + 1` for all `n : ℕ` if and only if every factor
of `w` admits exactly `2` return words. -/
theorem oneSidedComplexity_eq_succ_iff_ncard_returnWords_eq_two (w : ℕ → Bool) :
    (∀ n : ℕ, oneSidedComplexity w n = n + 1) ↔
      ∀ u ∈ oneSidedWordFactors w, (returnWords w u).ncard = 2 :=
  ⟨ncard_returnWords_eq_two_of_complexity_eq_succ,
   oneSidedComplexity_eq_succ_of_forall_ncard_returnWords_eq_two⟩

end ConverseVuillon

end InfiniteWord
