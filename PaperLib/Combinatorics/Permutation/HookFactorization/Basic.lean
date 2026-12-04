module

public import PaperLib.Combinatorics.Words.Standardization

/-!
# Gessel's Hook Factorization, Rightmost Hooks, and the `lec` Statistic

This module develops Gessel's unique hook factorization on finite words `w : List S` over an
arbitrary linear order `[LinearOrder S]`, together with the associated Foata--Han `lec` statistic
and Gessel's canonical hook parameterization by inversion count:

1. **Word descents and hooks**:
   `PaperLib.List.wordDesCount w` counts adjacent descent positions `i + 1 < w.length` with
   `w[i + 1] < w[i]`, vanishing if and only if `w.Pairwise (· ≤ ·)`.
   A word `α : List S` satisfies `PaperLib.List.IsHook α` when `α = a :: b :: t` with `b < a` and
   `(b :: t).Pairwise (· ≤ ·)`; every hook has `wordDesCount = 1`, positive inversion count
   bounded strictly by `α.length`, and, when duplicate-free, strictly increasing tail and head
   absent from the tail.
2. **Rightmost-descent splitting and Gessel's hook factorization**:
   `PaperLib.List.rightmostHookSplit` locates the rightmost descent of `w` by structural
   recursion, returning `none` iff `w.Pairwise (· ≤ ·)` and `some (pref, hk)` iff `pref ++ hk = w`
   and `PaperLib.List.IsHook hk`. Well-founded iteration yields
   `PaperLib.List.hookFactorization w = (γ, hks)` with `γ.Pairwise (· ≤ ·)`, every `α ∈ hks` a
   hook, and `γ ++ hks.flatten = w`, uniquely determined by these three conditions
   (`PaperLib.List.eq_hookFactorization_of_spec`).
3. **Rightmost hook factor and `lec`**:
   `PaperLib.List.rightmostHook?` and `PaperLib.List.rightmostHookFactor` extract the rightmost
   hook (defaulting to `w` itself when sorted), and `PaperLib.List.lec w` sums `wordInvCount`
   over the hook factors of `w`, vanishing iff `w.Pairwise (· ≤ ·)` and agreeing with
   `wordInvCount` on hooks.
4. **Canonical hooks by inversion count**:
   `PaperLib.List.mkHook a d` places `a[d]` in front of `a.eraseIdx d` (for `d < a.length`),
   providing for strictly increasing `a` (and hence for `A.sort (· ≤ ·)` via
   `PaperLib.List.mkHookFinset`) the unique sorted/hook rearrangement of `a` with `d` inversions
   (`PaperLib.List.eq_mkHook_of_perm_isHook`).

## Main definitions

- `PaperLib.List.wordDesCount`: adjacent word descent count on `List S`.
- `PaperLib.List.IsHook`: hook predicate requiring a leading descent and weakly increasing tail.
- `PaperLib.List.rightmostHookSplit`: structural rightmost-descent hook splitter.
- `PaperLib.List.hookFactorization`: Gessel's unique hook factorization of a word.
- `PaperLib.List.rightmostHook?`, `PaperLib.List.rightmostHookFactor`: rightmost hook accessors.
- `PaperLib.List.lec`: Foata--Han `lec` statistic summing inversion counts of hook factors.
- `PaperLib.List.mkHook`, `PaperLib.List.mkHookFinset`: Gessel's canonical hook construction.

## Main results

- `PaperLib.List.wordDesCount_nil`, `PaperLib.List.wordDesCount_singleton`,
  `PaperLib.List.wordDesCount_cons_cons`, `PaperLib.List.wordDesCount_append`,
  `PaperLib.List.wordDesCount_eq_zero_iff`, `PaperLib.List.wordDesCount_eq_card_filter`:
  adjacent word descent count characterizations.
- `PaperLib.List.isHook_iff`, `PaperLib.List.IsHook.length_ge_two`,
  `PaperLib.List.IsHook.wordDesCount_eq_one`, `PaperLib.List.IsHook.wordInvCount_pos`,
  `PaperLib.List.IsHook.wordInvCount_lt_length`,
  `PaperLib.List.IsHook.wordInvCount_eq_countP_tail`,
  `PaperLib.List.IsHook.head_notMem_tail`, `PaperLib.List.IsHook.pairwise_lt_tail`:
  hook predicate characterizations and invariants.
- `PaperLib.List.rightmostHookSplit_eq_none_iff`,
  `PaperLib.List.rightmostHookSplit_eq_some_iff`,
  `PaperLib.List.rightmostHookSplit_append_isHook`:
  characterization of rightmost-descent hook splitting.
- `PaperLib.List.hookFactorization_of_pairwise`,
  `PaperLib.List.hookFactorization_append_isHook`,
  `PaperLib.List.hookFactorization_fst_pairwise`,
  `PaperLib.List.hookFactorization_snd_isHook`, `PaperLib.List.hookFactorization_flatten`,
  `PaperLib.List.eq_hookFactorization_of_spec`, `PaperLib.List.hookFactorization_nodup_pieces`:
  existence, uniqueness, and invariance of Gessel's hook factorization.
- `PaperLib.List.rightmostHook?_eq_none_iff`, `PaperLib.List.rightmostHook?_isSome_iff`,
  `PaperLib.List.rightmostHook?_eq_some_iff`, `PaperLib.List.rightmostHookFactor_of_pairwise`,
  `PaperLib.List.rightmostHookFactor_append_isHook`,
  `PaperLib.List.length_rightmostHookFactor_pos`,
  `PaperLib.List.rightmostHookFactor_eq_of_rightmostHook?`: rightmost hook accessor lemmas.
- `PaperLib.List.lec_def`, `PaperLib.List.lec_of_pairwise`, `PaperLib.List.lec_append_isHook`,
  `PaperLib.List.lec_eq_zero_iff`, `PaperLib.List.lec_isHook`, `PaperLib.List.lec_pos_iff`:
  Foata--Han `lec` statistic properties.
- `PaperLib.List.mkHook_zero`, `PaperLib.List.mkHook_perm`, `PaperLib.List.isHook_mkHook`,
  `PaperLib.List.wordInvCount_mkHook`, `PaperLib.List.eq_mkHook_of_perm_isHook`,
  `PaperLib.List.eq_mkHookFinset_of_isHook`: canonical hook uniqueness results.

## References

- K.-T. Chen, R. H. Fox, and R. C. Lyndon, *Free Differential Calculus, IV. The Quotient Groups of
  the Lower Central Series*, Annals of Mathematics (1958), DOI 10.2307/1970044.
- D. Foata, *On the Netto inversion number of a sequence*, Proceedings of the American Mathematical
  Society (1968), DOI 10.1090/s0002-9939-1968-0223256-9.
- D. Foata and M.-P. Schützenberger, *Major Index and Inversion Number of Permutations*,
  Mathematische Nachrichten (1978), DOI 10.1002/mana.19780830111.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge Studies in Advanced Mathematics,
  Cambridge University Press (2011), DOI 10.1017/cbo9781139058520.
- M. Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC (2022),
  DOI 10.1201/9780429274107.
-/

public section

namespace PaperLib.List

open _root_.List

section DescentsAndHooks

variable {S T : Type*} [LinearOrder S] [LinearOrder T]

/-- The adjacent word descent count $\mathrm{des}(w)$ of a finite word `w : List S`, equal to
the number of positions `i` with `i + 1 < w.length` and `w[i + 1] < w[i]`. -/
def wordDesCount : List S → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if b < a then 1 else 0) + wordDesCount (b :: t)

@[simp, grind =]
theorem wordDesCount_nil : wordDesCount ([] : List S) = 0 := by rfl

@[simp, grind =]
theorem wordDesCount_singleton (a : S) : wordDesCount ([a] : List S) = 0 := by rfl

@[simp, grind =]
theorem wordDesCount_cons_cons (a b : S) (t : List S) :
    wordDesCount (a :: b :: t) = (if b < a then 1 else 0) + wordDesCount (b :: t) := by rfl

/-- Step formula for `wordDesCount` under prepending a letter `a`. -/
theorem wordDesCount_cons (a : S) (w : List S) :
    wordDesCount (a :: w) =
      (match w.head? with
      | some b => if b < a then 1 else 0
      | none => 0) + wordDesCount w := by
  cases w with
  | nil => simp
  | cons b t => simp

/-- Concatenation formula for `wordDesCount`: the descents of `u ++ v` are the internal descents
of `u` and `v` plus a possible junction descent between the last letter of `u` and the first
letter of `v`. -/
theorem wordDesCount_append (u v : List S) :
    wordDesCount (u ++ v) =
      wordDesCount u + wordDesCount v +
        match u.getLast?, v.head? with
        | some a, some b => if b < a then 1 else 0
        | _, _ => 0 := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp
      | cons b t =>
        simp only [singleton_append, wordDesCount_cons_cons, wordDesCount_singleton, zero_add,
          getLast?_singleton, head?_cons]
        omega
    | cons x u' =>
      rw [cons_append, wordDesCount_cons_cons, cons_append, wordDesCount_cons_cons,
        getLast?_cons_cons, ← cons_append, ih]
      omega

/-- Concatenation formula for `wordDesCount` on non-empty words `u` and `v`. -/
theorem wordDesCount_append_of_ne_nil {u v : List S} (hu : u ≠ []) (hv : v ≠ []) :
    wordDesCount (u ++ v) =
      wordDesCount u + wordDesCount v + if v.head hv < u.getLast hu then 1 else 0 := by
  rw [wordDesCount_append, getLast?_eq_some_getLast hu, head?_eq_some_head hv]

/-- A finite word has zero adjacent descents if and only if its letters are weakly increasing. -/
@[simp, grind =]
theorem wordDesCount_eq_zero_iff {w : List S} : wordDesCount w = 0 ↔ w.Pairwise (· ≤ ·) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    cases u with
    | nil => simp
    | cons b t =>
      rw [wordDesCount_cons_cons, Nat.add_eq_zero_iff, ite_eq_right_iff, ih]
      simp only [one_ne_zero, imp_false, not_lt, pairwise_cons, mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hab, hb, ht⟩
        exact ⟨⟨hab, fun y hy ↦ hab.trans (hb y hy)⟩, hb, ht⟩
      · rintro ⟨⟨hab, _⟩, hb, ht⟩
        exact ⟨hab, hb, ht⟩

/-- Filter-cardinality characterization of `wordDesCount` over `Fin (w.length - 1)`. -/
theorem wordDesCount_eq_card_filter (w : List S) :
    wordDesCount w =
      (Finset.univ.filter fun i : Fin (w.length - 1) ↦
        w[(i : ℕ) + 1]'(Nat.add_lt_of_lt_sub i.isLt) <
          w[(i : ℕ)]'(Nat.lt_of_lt_pred i.isLt)).card := by
  induction w with
  | nil => simp
  | cons a u ih =>
    cases u with
    | nil => simp
    | cons b t =>
      rw [wordDesCount_cons_cons, ih]
      let e : Fin (((b :: t).length - 1) + 1) ≃ Fin ((a :: b :: t).length - 1) :=
        finCongr (by simp)
      have hcard :
          (Finset.univ.filter fun i : Fin ((a :: b :: t).length - 1) ↦
              (a :: b :: t)[(i : ℕ) + 1]'(Nat.add_lt_of_lt_sub i.isLt) <
                (a :: b :: t)[(i : ℕ)]'(Nat.lt_of_lt_pred i.isLt)).card =
            (Finset.univ.filter fun i : Fin (((b :: t).length - 1) + 1) ↦
              (a :: b :: t)[(i : ℕ) + 1]'(Nat.add_lt_of_lt_sub (by simpa using i.isLt)) <
                (a :: b :: t)[(i : ℕ)]'(Nat.lt_of_lt_pred (by simpa using i.isLt))).card := by
        refine (Finset.card_equiv e.symm fun i ↦ ?_).symm
        simp [e]
      rw [hcard, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      simp only [Fin.val_zero, zero_add, getElem_cons_zero, getElem_cons_succ, Fin.val_succ]

/-- Strictly monotone maps preserve `wordDesCount`. -/
theorem wordDesCount_map_of_strictMono {f : S → T} (hf : StrictMono f) (w : List S) :
    wordDesCount (w.map f) = wordDesCount w := by
  induction w with
  | nil => simp
  | cons a u ih =>
    cases u with
    | nil => simp
    | cons b t =>
      simp only [map_cons, wordDesCount_cons_cons, hf.lt_iff_lt]
      rw [← map_cons, ih]

/-- A finite word `α : List S` is a *hook* if it begins with a strict descent `b < a` followed by
a weakly increasing tail `b :: t`. -/
def IsHook (α : List S) : Prop :=
  ∃ (a b : S) (t : List S), α = a :: b :: t ∧ b < a ∧ (b :: t).Pairwise (· ≤ ·)

/-- Defining equivalence for `PaperLib.List.IsHook`. -/
theorem isHook_iff {α : List S} :
    IsHook α ↔ ∃ (a b : S) (t : List S), α = a :: b :: t ∧ b < a ∧ (b :: t).Pairwise (· ≤ ·) :=
  Iff.rfl

@[simp]
theorem not_isHook_nil : ¬ IsHook ([] : List S) := by
  rintro ⟨a, b, t, h, -⟩; cases h

@[simp]
theorem not_isHook_singleton (a : S) : ¬ IsHook ([a] : List S) := by
  rintro ⟨x, b, t, h, -⟩; cases h

@[simp, grind =]
theorem isHook_cons_cons (a b : S) (t : List S) :
    IsHook (a :: b :: t) ↔ b < a ∧ (b :: t).Pairwise (· ≤ ·) := by
  constructor
  · rintro ⟨a', b', t', h, hlt, hp⟩
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [cons.injEq] using h
    exact ⟨hlt, hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨a, b, t, rfl, hlt, hp⟩

/-- Every hook is non-empty. -/
theorem IsHook.ne_nil {α : List S} (h : IsHook α) : α ≠ [] := by
  obtain ⟨a, b, t, rfl, -⟩ := h
  exact cons_ne_nil _ _

/-- Every hook has length at least `2`. -/
theorem IsHook.length_ge_two {α : List S} (h : IsHook α) : 2 ≤ α.length := by
  obtain ⟨a, b, t, rfl, -⟩ := h
  simp

/-- Every hook has exactly one adjacent descent. -/
theorem IsHook.wordDesCount_eq_one {α : List S} (h : IsHook α) : wordDesCount α = 1 := by
  obtain ⟨a, b, t, rfl, hba, hp⟩ := h
  rw [wordDesCount_cons_cons, ite_eq_left hba, wordDesCount_eq_zero_iff.mpr hp, add_zero]

/-- The tail of a hook is non-empty. -/
theorem IsHook.tail_ne_nil {α : List S} (h : IsHook α) : α.tail ≠ [] := by
  obtain ⟨a, b, t, rfl, -⟩ := h
  exact cons_ne_nil _ _

/-- The tail of a hook is weakly increasing (`Pairwise (· ≤ ·)`). -/
theorem IsHook.pairwise_le_tail {α : List S} (h : IsHook α) : α.tail.Pairwise (· ≤ ·) := by
  obtain ⟨a, b, t, rfl, -, hp⟩ := h
  exact hp

/-- The inversion count of a hook equals the number of entries in its tail strictly smaller than
its head. -/
theorem IsHook.wordInvCount_eq_countP_tail {α : List S} (h : IsHook α) :
    α.wordInvCount = α.tail.countP (· < α.head h.ne_nil) := by
  obtain ⟨a, b, t, rfl, -, hp⟩ := h
  rw [wordInvCount_cons, wordInvCount_eq_zero_iff.mpr hp, add_zero]
  rfl

/-- Every hook has strictly positive inversion count. -/
theorem IsHook.wordInvCount_pos {α : List S} (h : IsHook α) : 0 < α.wordInvCount := by
  obtain ⟨a, b, t, rfl, hba, hp⟩ := h
  rw [wordInvCount_cons, wordInvCount_eq_zero_iff.mpr hp, add_zero, countP_cons]
  simp [hba]

/-- The inversion count of a hook is strictly smaller than its length. -/
theorem IsHook.wordInvCount_lt_length {α : List S} (h : IsHook α) :
    α.wordInvCount < α.length := by
  obtain ⟨a, b, t, rfl, -, hp⟩ := h
  rw [wordInvCount_cons, wordInvCount_eq_zero_iff.mpr hp, add_zero]
  have hle : (b :: t).countP (· < a) ≤ (b :: t).length := countP_le_length
  simp only [length_cons] at hle ⊢
  omega

/-- In a duplicate-free hook, the head element does not belong to the tail. -/
theorem IsHook.head_notMem_tail {α : List S} (h : IsHook α) (hnodup : α.Nodup) :
    α.head h.ne_nil ∉ α.tail := by
  obtain ⟨a, b, t, rfl, -⟩ := h
  exact (nodup_cons.mp hnodup).1

private lemma pairwise_lt_of_pairwise_le_of_nodup {w : List S} (hp : w.Pairwise (· ≤ ·))
    (hn : w.Nodup) : w.Pairwise (· < ·) := by
  induction w with
  | nil => exact Pairwise.nil
  | cons a u ih =>
    obtain ⟨ha_le, hu_le⟩ := pairwise_cons.mp hp
    obtain ⟨ha_mem, hu_nd⟩ := nodup_cons.mp hn
    refine pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih hu_le hu_nd⟩
    exact lt_of_le_of_ne (ha_le y hy) (fun h ↦ ha_mem (h ▸ hy))

/-- In a duplicate-free hook, the tail is strictly increasing (`Pairwise (· < ·)`). -/
theorem IsHook.pairwise_lt_tail {α : List S} (h : IsHook α) (hnodup : α.Nodup) :
    α.tail.Pairwise (· < ·) := by
  obtain ⟨a, b, t, rfl, -, hp⟩ := h
  exact pairwise_lt_of_pairwise_le_of_nodup hp (nodup_cons.mp hnodup).2

/-- Strictly monotone maps preserve `IsHook`. -/
theorem IsHook.map_of_strictMono {f : S → T} (hf : StrictMono f) {α : List S} (h : IsHook α) :
    IsHook (α.map f) := by
  obtain ⟨a, b, t, rfl, hba, hp⟩ := h
  refine ⟨f a, f b, t.map f, rfl, hf hba, ?_⟩
  rw [← map_cons]
  exact hp.map f fun _ _ hle ↦ hf.monotone hle

end DescentsAndHooks

section RightmostHookSplitAndFactorization

variable {S : Type*} [LinearOrder S]

/-- Structural splitter locating the rightmost descent of `w : List S`: returns `none` when `w`
is weakly increasing, and `some (pref, hk)` where `pref ++ hk = w` and `hk` is the rightmost
hook suffix of `w`. -/
def rightmostHookSplit : List S → Option (List S × List S)
  | [] => none
  | [_] => none
  | a :: b :: t =>
    match rightmostHookSplit (b :: t) with
    | some (pref, hk) => some (a :: pref, hk)
    | none => if b < a then some ([], a :: b :: t) else none

@[simp, grind =]
theorem rightmostHookSplit_nil : rightmostHookSplit ([] : List S) = none := by rfl

@[simp, grind =]
theorem rightmostHookSplit_singleton (a : S) :
    rightmostHookSplit ([a] : List S) = none := by rfl

@[simp, grind =]
theorem rightmostHookSplit_cons_cons (a b : S) (t : List S) :
    rightmostHookSplit (a :: b :: t) =
      match rightmostHookSplit (b :: t) with
      | some (pref, hk) => some (a :: pref, hk)
      | none => if b < a then some ([], a :: b :: t) else none := by rfl

/-- `rightmostHookSplit w = none` if and only if `w` is weakly increasing. -/
theorem rightmostHookSplit_eq_none_iff {w : List S} :
    rightmostHookSplit w = none ↔ w.Pairwise (· ≤ ·) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    cases u with
    | nil => simp
    | cons b t =>
      rw [rightmostHookSplit_cons_cons]
      cases hsplit : rightmostHookSplit (b :: t) with
      | some ph =>
        have hnot : ¬ (b :: t).Pairwise (· ≤ ·) := by
          rw [← ih, hsplit]
          intro h0
          cases h0
        exact ⟨(fun h ↦ by cases h), fun h ↦ absurd (pairwise_cons.mp h).2 hnot⟩
      | none =>
        have hp : (b :: t).Pairwise (· ≤ ·) := ih.mp hsplit
        by_cases hba : b < a
        · rw [ite_eq_left hba]
          exact ⟨(fun h ↦ by cases h),
            fun h ↦ absurd hba (not_lt_of_ge ((pairwise_cons.mp h).1 b mem_cons_self))⟩
        · rw [ite_eq_right hba]
          have hab : a ≤ b := le_of_not_gt hba
          refine ⟨fun _ ↦ pairwise_cons.mpr ⟨fun y hy ↦ ?_, hp⟩, fun _ ↦ rfl⟩
          rcases mem_cons.mp hy with rfl | hyt
          · exact hab
          · exact hab.trans ((pairwise_cons.mp hp).1 y hyt)

/-- Appending a hook `hk` onto `u` yields `rightmostHookSplit (u ++ hk) = some (u, hk)`. -/
@[simp, grind =]
theorem rightmostHookSplit_append_isHook (u : List S) {hk : List S} (hhk : IsHook hk) :
    rightmostHookSplit (u ++ hk) = some (u, hk) := by
  induction u with
  | nil =>
    obtain ⟨a, b, t, rfl, hba, hp⟩ := hhk
    rw [nil_append, rightmostHookSplit_cons_cons, rightmostHookSplit_eq_none_iff.mpr hp,
      ite_eq_left hba]
  | cons x u ih =>
    have hne : u ++ hk ≠ [] := by
      intro h0
      have hlen : (u ++ hk).length = 0 := by rw [h0, length_nil]
      have h2 := hhk.length_ge_two
      rw [length_append] at hlen
      omega
    obtain ⟨y, rest, hy⟩ := exists_cons_of_ne_nil hne
    rw [cons_append, hy, rightmostHookSplit_cons_cons, ← hy, ih]

/-- Complete characterization of `rightmostHookSplit = some (pref, hk)`. -/
theorem rightmostHookSplit_eq_some_iff {w pref hk : List S} :
    rightmostHookSplit w = some (pref, hk) ↔ pref ++ hk = w ∧ IsHook hk := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction w generalizing pref hk with
    | nil => simp at h
    | cons a u ih =>
      cases u with
      | nil => simp at h
      | cons b t =>
        rw [rightmostHookSplit_cons_cons] at h
        cases hsplit : rightmostHookSplit (b :: t) with
        | some ph =>
          rw [hsplit] at h
          obtain ⟨rfl⟩ := Option.some.inj h
          obtain ⟨hcat, hhk⟩ := ih hsplit
          exact ⟨by rw [cons_append, hcat], hhk⟩
        | none =>
          rw [hsplit] at h
          by_cases hba : b < a
          · rw [ite_eq_left hba] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact ⟨nil_append _, (isHook_cons_cons a b t).mpr
              ⟨hba, rightmostHookSplit_eq_none_iff.mp hsplit⟩⟩
          · rw [ite_eq_right hba] at h
            cases h
  · rintro ⟨rfl, hhk⟩
    exact rightmostHookSplit_append_isHook pref hhk

/-- Any hook returned by `rightmostHookSplit` satisfies `IsHook`. -/
theorem rightmostHookSplit_isHook {w pref hk : List S}
    (h : rightmostHookSplit w = some (pref, hk)) : IsHook hk :=
  (rightmostHookSplit_eq_some_iff.mp h).2

/-- Gessel's hook factorization of `w : List S`, producing `(γ, hks)` by repeatedly peeling off the
rightmost hook suffix via `rightmostHookSplit`. -/
def hookFactorization (w : List S) : List S × List (List S) :=
  match h : rightmostHookSplit w with
  | none => (w, [])
  | some (pref, hk) =>
    have hlt : pref.length < w.length := by
      have hcat := (rightmostHookSplit_eq_some_iff.mp h).1
      have h2 := (rightmostHookSplit_eq_some_iff.mp h).2.length_ge_two
      have hlen : pref.length + hk.length = w.length := by rw [← hcat, length_append]
      omega
    let res := hookFactorization pref
    (res.1, res.2 ++ [hk])
termination_by w.length

/-- For a weakly increasing word `w`, `hookFactorization w` is `(w, [])`. -/
theorem hookFactorization_of_pairwise {w : List S} (hw : w.Pairwise (· ≤ ·)) :
    hookFactorization w = (w, []) := by
  rw [hookFactorization]
  split
  · rfl
  · next pref hk h =>
    have hnone : rightmostHookSplit w = none := rightmostHookSplit_eq_none_iff.mpr hw
    rw [hnone] at h; cases h

@[simp, grind =]
theorem hookFactorization_nil : hookFactorization ([] : List S) = ([], []) :=
  hookFactorization_of_pairwise Pairwise.nil

@[simp, grind =]
theorem hookFactorization_singleton (a : S) : hookFactorization ([a] : List S) = ([a], []) :=
  hookFactorization_of_pairwise (pairwise_singleton _ a)

/-- Appending a hook `hk` to `u` appends `hk` to the hook list of `hookFactorization u`. -/
@[simp, grind =]
theorem hookFactorization_append_isHook (u : List S) {hk : List S} (hhk : IsHook hk) :
    hookFactorization (u ++ hk) = ((hookFactorization u).1, (hookFactorization u).2 ++ [hk]) := by
  rw [hookFactorization]
  split
  · next h => rw [rightmostHookSplit_append_isHook u hhk] at h; cases h
  · next pref hk' h =>
    rw [rightmostHookSplit_append_isHook u hhk] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl

/-- A single hook `hk` has hook factorization `([], [hk])`. -/
theorem hookFactorization_of_isHook {hk : List S} (hhk : IsHook hk) :
    hookFactorization hk = ([], [hk]) := by
  simpa using hookFactorization_append_isHook [] hhk

private theorem hookFactorization_spec_aux (n : ℕ) :
    ∀ w : List S, w.length = n →
      (hookFactorization w).1.Pairwise (· ≤ ·) ∧
        (∀ α ∈ (hookFactorization w).2, IsHook α) ∧
        (hookFactorization w).1 ++ (hookFactorization w).2.flatten = w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    cases hsplit : rightmostHookSplit w with
    | none =>
      have hp := rightmostHookSplit_eq_none_iff.mp hsplit
      rw [hookFactorization_of_pairwise hp]
      exact ⟨hp, fun _ hmem ↦ by simp at hmem, append_nil w⟩
    | some ph =>
      rcases ph with ⟨pref, hk⟩
      obtain ⟨hcat, hhk⟩ := rightmostHookSplit_eq_some_iff.mp hsplit
      have hlen : pref.length < n := by
        have h2 := hhk.length_ge_two
        have hsum : pref.length + hk.length = n := by rw [← hw, ← hcat, length_append]
        omega
      obtain ⟨ih1, ih2, ih3⟩ := ih pref.length hlen pref rfl
      rw [← hcat, hookFactorization_append_isHook pref hhk]
      refine ⟨ih1, ?_, ?_⟩
      · intro α hα
        simp only [mem_append, mem_cons, not_mem_nil, or_false] at hα
        rcases hα with hα | rfl
        · exact ih2 α hα
        · exact hhk
      · rw [flatten_append, flatten_singleton, ← append_assoc, ih3]

/-- The weakly increasing initial prefix `(hookFactorization w).1` is `Pairwise (· ≤ ·)`. -/
theorem hookFactorization_fst_pairwise (w : List S) :
    (hookFactorization w).1.Pairwise (· ≤ ·) :=
  (hookFactorization_spec_aux w.length w rfl).1

/-- Every factor in `(hookFactorization w).2` is a hook (`IsHook`). -/
theorem hookFactorization_snd_isHook (w : List S) :
    ∀ α ∈ (hookFactorization w).2, IsHook α :=
  (hookFactorization_spec_aux w.length w rfl).2.1

/-- Concatenating the sorted prefix and the hook factors recovers `w`. -/
@[simp, grind =]
theorem hookFactorization_flatten (w : List S) :
    (hookFactorization w).1 ++ (hookFactorization w).2.flatten = w :=
  (hookFactorization_spec_aux w.length w rfl).2.2

/-- **Gessel's uniqueness theorem for hook factorization**: any pair `(γ, hks)` with
`γ.Pairwise (· ≤ ·)`, every element of `hks` a hook, and `γ ++ hks.flatten = w` coincides with
`hookFactorization w`. -/
theorem eq_hookFactorization_of_spec {w γ : List S} {hks : List (List S)}
    (hγ : γ.Pairwise (· ≤ ·)) (hhks : ∀ α ∈ hks, IsHook α) (hcat : γ ++ hks.flatten = w) :
    (γ, hks) = hookFactorization w := by
  induction hks using _root_.List.reverseRecOn generalizing w with
  | nil =>
    simp only [flatten_nil, append_nil] at hcat
    subst hcat
    exact (hookFactorization_of_pairwise hγ).symm
  | append_singleton hks' hk ih =>
    have hhk : IsHook hk := hhks hk (by simp)
    have hhks' : ∀ α ∈ hks', IsHook α := fun α hα ↦ hhks α (by simp [hα])
    have hcat' : (γ ++ hks'.flatten) ++ hk = w := by
      simpa only [flatten_append, flatten_singleton, append_assoc] using hcat
    have ih_eq := ih hhks' (w := γ ++ hks'.flatten) rfl
    rw [← hcat', hookFactorization_append_isHook (γ ++ hks'.flatten) hhk, ← ih_eq]

/-- When `w` is duplicate-free, the weakly increasing prefix and every hook factor of
`hookFactorization w` are duplicate-free. -/
theorem hookFactorization_nodup_pieces {w : List S} (hw : w.Nodup) :
    (hookFactorization w).1.Nodup ∧ ∀ α ∈ (hookFactorization w).2, α.Nodup := by
  have hflat : ((hookFactorization w).1 ++ (hookFactorization w).2.flatten).Nodup := by
    rw [hookFactorization_flatten]; exact hw
  rw [nodup_append, nodup_flatten] at hflat
  exact ⟨hflat.1, hflat.2.1.1⟩

/-- In a duplicate-free word, the weakly increasing prefix `(hookFactorization w).1` is strictly
increasing (`Pairwise (· < ·)`). -/
theorem hookFactorization_fst_pairwise_lt {w : List S} (hw : w.Nodup) :
    (hookFactorization w).1.Pairwise (· < ·) :=
  pairwise_lt_of_pairwise_le_of_nodup (hookFactorization_fst_pairwise w)
    (hookFactorization_nodup_pieces hw).1

/-- Optional rightmost hook factor of `w : List S`, returning `none` if `w` is weakly increasing
and `some hk` for the rightmost hook suffix otherwise. -/
def rightmostHook? (w : List S) : Option (List S) :=
  (rightmostHookSplit w).map Prod.snd

theorem rightmostHook?_def (w : List S) :
    rightmostHook? w = (rightmostHookSplit w).map Prod.snd := by
  rfl

/-- Rightmost hook factor of `w : List S`, returning the rightmost hook suffix if one exists and
`w` itself when `w` is weakly increasing. -/
def rightmostHookFactor (w : List S) : List S :=
  match rightmostHookSplit w with
  | some (_, hk) => hk
  | none => w

theorem rightmostHookFactor_def (w : List S) :
    rightmostHookFactor w =
      match rightmostHookSplit w with
      | some (_, hk) => hk
      | none => w := by rfl

/-- `rightmostHook? w = none` if and only if `w` is weakly increasing. -/
@[simp, grind =]
theorem rightmostHook?_eq_none_iff {w : List S} :
    rightmostHook? w = none ↔ w.Pairwise (· ≤ ·) := by
  rw [rightmostHook?_def, Option.map_eq_none_iff, rightmostHookSplit_eq_none_iff]

/-- `rightmostHook? w` is `some` if and only if `w` is not weakly increasing. -/
theorem rightmostHook?_isSome_iff {w : List S} :
    (rightmostHook? w).isSome ↔ ¬ w.Pairwise (· ≤ ·) := by
  rw [← Option.ne_none_iff_isSome, ne_eq, rightmostHook?_eq_none_iff]

/-- `rightmostHook? w = some hk` if and only if `hk` is a hook suffix of `w`. -/
theorem rightmostHook?_eq_some_iff {w hk : List S} :
    rightmostHook? w = some hk ↔ ∃ pref, pref ++ hk = w ∧ IsHook hk := by
  rw [rightmostHook?_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨pref, hk'⟩, hsplit, rfl⟩
    exact ⟨pref, rightmostHookSplit_eq_some_iff.mp hsplit⟩
  · rintro ⟨pref, hcat, hhk⟩
    exact ⟨(pref, hk), rightmostHookSplit_eq_some_iff.mpr ⟨hcat, hhk⟩, rfl⟩

@[simp, grind =]
theorem rightmostHook?_nil : rightmostHook? ([] : List S) = none := by rfl

@[simp, grind =]
theorem rightmostHook?_singleton (a : S) : rightmostHook? ([a] : List S) = none := by rfl

/-- If `w` is weakly increasing, `rightmostHook? w = none`. -/
theorem rightmostHook?_of_pairwise {w : List S} (hw : w.Pairwise (· ≤ ·)) :
    rightmostHook? w = none :=
  rightmostHook?_eq_none_iff.mpr hw

/-- Appending a hook `hk` onto `u` yields `rightmostHook? (u ++ hk) = some hk`. -/
@[simp, grind =]
theorem rightmostHook?_append_isHook (u : List S) {hk : List S} (hhk : IsHook hk) :
    rightmostHook? (u ++ hk) = some hk := by
  rw [rightmostHook?_def, rightmostHookSplit_append_isHook u hhk]; rfl

/-- When `w` is weakly increasing, `rightmostHookFactor w = w`. -/
theorem rightmostHookFactor_of_pairwise {w : List S} (hw : w.Pairwise (· ≤ ·)) :
    rightmostHookFactor w = w := by
  rw [rightmostHookFactor_def, rightmostHookSplit_eq_none_iff.mpr hw]

@[simp, grind =]
theorem rightmostHookFactor_nil : rightmostHookFactor ([] : List S) = [] := by rfl

@[simp, grind =]
theorem rightmostHookFactor_singleton (a : S) : rightmostHookFactor ([a] : List S) = [a] := by rfl

/-- Appending a hook `hk` onto `u` yields `rightmostHookFactor (u ++ hk) = hk`. -/
@[simp, grind =]
theorem rightmostHookFactor_append_isHook (u : List S) {hk : List S} (hhk : IsHook hk) :
    rightmostHookFactor (u ++ hk) = hk := by
  rw [rightmostHookFactor_def, rightmostHookSplit_append_isHook u hhk]

/-- If `rightmostHook? w = some hk`, then `rightmostHookFactor w = hk`. -/
theorem rightmostHookFactor_eq_of_rightmostHook? {w hk : List S}
    (h : rightmostHook? w = some hk) :
    rightmostHookFactor w = hk := by
  obtain ⟨pref, hcat, hhk⟩ := rightmostHook?_eq_some_iff.mp h
  rw [← hcat, rightmostHookFactor_append_isHook pref hhk]

/-- Any non-empty word has a non-empty rightmost hook factor. -/
theorem length_rightmostHookFactor_pos {w : List S} (hw : w ≠ []) :
    0 < (rightmostHookFactor w).length := by
  rw [rightmostHookFactor_def]
  cases hsplit : rightmostHookSplit w with
  | none => exact length_pos_of_ne_nil hw
  | some ph => exact lt_of_lt_of_le (by decide) (rightmostHookSplit_isHook hsplit).length_ge_two

/-- If `w` is not weakly increasing, `rightmostHookFactor w` belongs to
`(hookFactorization w).2`. -/
theorem rightmostHookFactor_mem_hookFactorization {w : List S} (hw : ¬ w.Pairwise (· ≤ ·)) :
    rightmostHookFactor w ∈ (hookFactorization w).2 := by
  obtain ⟨hk, hhk⟩ := Option.isSome_iff_exists.mp (rightmostHook?_isSome_iff.mpr hw)
  obtain ⟨pref, hcat, ishk⟩ := rightmostHook?_eq_some_iff.mp hhk
  rw [rightmostHookFactor_eq_of_rightmostHook? hhk, ← hcat,
    hookFactorization_append_isHook pref ishk]
  simp

/-- If `w` is duplicate-free, then `rightmostHookFactor w` is duplicate-free. -/
theorem rightmostHookFactor_nodup {w : List S} (hw : w.Nodup) :
    (rightmostHookFactor w).Nodup := by
  by_cases hp : w.Pairwise (· ≤ ·)
  · rwa [rightmostHookFactor_of_pairwise hp]
  · exact (hookFactorization_nodup_pieces hw).2 _ (rightmostHookFactor_mem_hookFactorization hp)

/-- The Foata--Han `lec` statistic of `w : List S`: the sum of the word inversion counts over all
hook factors in `(hookFactorization w).2`. -/
def lec (w : List S) : ℕ :=
  ((hookFactorization w).2.map _root_.List.wordInvCount).sum

/-- Definitional equality for `PaperLib.List.lec`. -/
theorem lec_def (w : List S) :
    lec w = ((hookFactorization w).2.map _root_.List.wordInvCount).sum := by rfl

/-- Any weakly increasing word has `lec = 0`. -/
theorem lec_of_pairwise {w : List S} (hw : w.Pairwise (· ≤ ·)) : lec w = 0 := by
  rw [lec_def, hookFactorization_of_pairwise hw]; simp

@[simp, grind =]
theorem lec_nil : lec ([] : List S) = 0 := lec_of_pairwise Pairwise.nil

@[simp, grind =]
theorem lec_singleton (a : S) : lec ([a] : List S) = 0 :=
  lec_of_pairwise (pairwise_singleton _ a)

/-- Appending a hook `hk` adds `hk.wordInvCount` to `lec`. -/
@[simp, grind =]
theorem lec_append_isHook (u : List S) {hk : List S} (hhk : IsHook hk) :
    lec (u ++ hk) = lec u + hk.wordInvCount := by
  rw [lec_def, hookFactorization_append_isHook u hhk, map_append, sum_append, map_singleton,
    sum_singleton, ← lec_def]

/-- For any hook `α`, `lec α` coincides with `α.wordInvCount`. -/
theorem lec_isHook {α : List S} (h : IsHook α) : lec α = α.wordInvCount := by
  simpa using lec_append_isHook [] h

/-- A word has `lec = 0` if and only if it is weakly increasing (`Pairwise (· ≤ ·)`). -/
@[simp, grind =]
theorem lec_eq_zero_iff {w : List S} : lec w = 0 ↔ w.Pairwise (· ≤ ·) := by
  constructor
  · intro hlec
    by_contra hnot
    obtain ⟨hk, hhk⟩ := Option.isSome_iff_exists.mp (rightmostHook?_isSome_iff.mpr hnot)
    obtain ⟨pref, hcat, ishk⟩ := rightmostHook?_eq_some_iff.mp hhk
    rw [← hcat, lec_append_isHook pref ishk] at hlec
    have hpos := ishk.wordInvCount_pos
    omega
  · exact lec_of_pairwise

/-- A word has strictly positive `lec` if and only if it is not weakly increasing. -/
theorem lec_pos_iff {w : List S} : 0 < lec w ↔ ¬ w.Pairwise (· ≤ ·) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, lec_eq_zero_iff]

end RightmostHookSplitAndFactorization

section CanonicalHooksBasic

variable {S : Type*}

/-- Gessel's canonical hook construction on a list `a : List S` with parameter `d : ℕ`: moves the
`d`-th entry `a[d]` to the front (`a[d] :: a.eraseIdx d`) when `d < a.length`, and leaves `a`
unchanged otherwise. When `a` is strictly increasing, `mkHook a d` is the unique rearrangement of
`a` that is either sorted (`d = 0`) or a hook (`0 < d < a.length`) with `d` inversions. -/
def mkHook (a : List S) (d : ℕ) : List S :=
  if h : d < a.length then a[d] :: a.eraseIdx d else a

theorem mkHook_def (a : List S) (d : ℕ) :
    mkHook a d = if h : d < a.length then a[d] :: a.eraseIdx d else a := by rfl

@[simp, grind =]
theorem mkHook_zero (a : List S) : mkHook a 0 = a := by
  cases a with
  | nil => simp [mkHook_def]
  | cons x xs => simp [mkHook_def]

/-- When `a.length ≤ d`, `mkHook a d` returns `a` unchanged. -/
theorem mkHook_of_length_le {a : List S} {d : ℕ} (hd : a.length ≤ d) : mkHook a d = a := by
  rw [mkHook_def, dite_eq_right (not_lt.mpr hd)]

/-- `mkHook a d` is always a permutation of `a`. -/
theorem mkHook_perm (a : List S) (d : ℕ) : (mkHook a d).Perm a := by
  rw [mkHook_def]
  split_ifs with hd
  · exact getElem_cons_eraseIdx_perm hd
  · exact Perm.refl a

@[simp, grind =]
theorem length_mkHook (a : List S) (d : ℕ) : (mkHook a d).length = a.length :=
  (mkHook_perm a d).length_eq

/-- If `a` is duplicate-free, then `mkHook a d` is duplicate-free. -/
theorem nodup_mkHook {a : List S} (ha : a.Nodup) (d : ℕ) : (mkHook a d).Nodup :=
  (mkHook_perm a d).nodup_iff.mpr ha

end CanonicalHooksBasic

section CanonicalHooks

variable {S : Type*} [LinearOrder S]

private lemma countP_lt_getElem_of_pairwise {a : List S} (ha : a.Pairwise (· < ·)) {k : ℕ}
    (hk : k < a.length) : a.countP (· < a[k]) = k := by
  induction a generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := pairwise_cons.mp ha
    cases k with
    | zero =>
      simp only [getElem_cons_zero, countP_cons, decide_eq_true_eq, lt_self_iff_false,
        ↓reduceIte, add_zero, countP_eq_zero]
      intro y hy
      exact not_lt_of_gt (hx y hy)
    | succ k' =>
      have hk' : k' < xs.length := by simpa using hk
      have hxlt : x < xs[k'] := hx xs[k'] (getElem_mem hk')
      simp only [getElem_cons_succ, countP_cons, decide_eq_true_eq, hxlt, ↓reduceIte,
        ih hxs hk']

private lemma countP_lt_eraseIdx_of_pairwise {a : List S} (ha : a.Pairwise (· < ·)) {d : ℕ}
    (hd : d < a.length) : (a.eraseIdx d).countP (· < a[d]) = d := by
  induction a generalizing d with
  | nil => simp at hd
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := pairwise_cons.mp ha
    cases d with
    | zero =>
      simp only [eraseIdx_zero, tail_cons, getElem_cons_zero, countP_eq_zero, decide_eq_true_eq]
      intro y hy
      exact not_lt_of_gt (hx y hy)
    | succ d' =>
      have hd' : d' < xs.length := by simpa using hd
      have hxlt : x < xs[d'] := hx xs[d'] (getElem_mem hd')
      simp only [eraseIdx_cons_succ, getElem_cons_succ, countP_cons, decide_eq_true_eq, hxlt,
        ↓reduceIte, ih hxs hd']

/-- For a strictly increasing word `a` and `0 < d < a.length`, `mkHook a d` is a hook. -/
theorem isHook_mkHook {a : List S} (ha : a.Pairwise (· < ·)) {d : ℕ} (hd0 : 0 < d)
    (hd : d < a.length) : IsHook (mkHook a d) := by
  rw [mkHook_def, dite_eq_left hd]
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  cases a with
  | nil => simp at hd
  | cons x xs =>
    cases xs with
    | nil => simp at hd
    | cons y t =>
      obtain ⟨hx, hxs⟩ := pairwise_cons.mp ha
      have hd' : d' < (y :: t).length := by simpa using hd
      have hlt : x < (y :: t)[d'] := hx _ (getElem_mem hd')
      have hp_erase : ((y :: t).eraseIdx d').Pairwise (· < ·) :=
        hxs.sublist (eraseIdx_sublist _ _)
      have hx_erase : ∀ z ∈ (y :: t).eraseIdx d', x < z := fun z hz ↦
        hx z ((eraseIdx_sublist _ _).mem hz)
      have hp_le : (x :: (y :: t).eraseIdx d').Pairwise (· ≤ ·) :=
        (pairwise_cons.mpr ⟨hx_erase, hp_erase⟩).imp le_of_lt
      simpa only [eraseIdx_cons_succ, getElem_cons_succ, isHook_cons_cons] using ⟨hlt, hp_le⟩

/-- For a strictly increasing word `a` and `d < a.length`, `(mkHook a d).wordInvCount = d`. -/
theorem wordInvCount_mkHook {a : List S} (ha : a.Pairwise (· < ·)) {d : ℕ} (hd : d < a.length) :
    (mkHook a d).wordInvCount = d := by
  rw [mkHook_def, dite_eq_left hd, wordInvCount_cons]
  have hp_le : (a.eraseIdx d).Pairwise (· ≤ ·) := (ha.sublist (eraseIdx_sublist a d)).imp le_of_lt
  rw [wordInvCount_eq_zero_iff.mpr hp_le, add_zero, countP_lt_eraseIdx_of_pairwise ha hd]

/-- **Uniqueness of Gessel's hook construction**: any hook `α` that is a permutation of a strictly
increasing list `a` and has `α.wordInvCount = d` equals `mkHook a d`. -/
theorem eq_mkHook_of_perm_isHook {a α : List S} {d : ℕ} (ha : a.Pairwise (· < ·))
    (hperm : α.Perm a) (hhk : IsHook α) (hinv : α.wordInvCount = d) : α = mkHook a d := by
  obtain ⟨x, b, t, rfl, hxb, hbt⟩ := hhk
  have hx_mem : x ∈ a := hperm.mem_iff.mp mem_cons_self
  obtain ⟨k, hk, hkx⟩ := mem_iff_getElem.mp hx_mem
  have hcount_a : a.countP (· < x) = k := by
    rw [← hkx]; exact countP_lt_getElem_of_pairwise ha hk
  have hcount_alpha : (x :: b :: t).countP (· < x) = d := by
    rw [countP_cons]
    simp only [decide_eq_true_eq, lt_self_iff_false, ↓reduceIte, add_zero]
    have hinv' : (b :: t).countP (· < x) = d := by
      simpa only [wordInvCount_cons, wordInvCount_eq_zero_iff.mpr hbt, add_zero] using hinv
    exact hinv'
  have hkd : k = d := by
    rw [← hcount_a, ← hcount_alpha]
    exact hperm.symm.countP_eq _
  subst hkd
  have hd : k < a.length := hk
  have hperm_tail : (b :: t).Perm (a.eraseIdx k) := by
    have h1 : (a[k] :: b :: t).Perm a := hkx ▸ hperm
    exact (perm_cons a[k]).mp (h1.trans (getElem_cons_eraseIdx_perm hd).symm)
  have hle_erase : (a.eraseIdx k).Pairwise (· ≤ ·) :=
    (ha.sublist (eraseIdx_sublist a k)).imp le_of_lt
  have htail_eq : b :: t = a.eraseIdx k := hperm_tail.eq_of_pairwise' hbt hle_erase
  rw [mkHook_def, dite_eq_left hd, ← hkx, htail_eq]

/-- Uniqueness in the `d = 0` (sorted) case: any weakly increasing permutation of a strictly
increasing list `a` equals `mkHook a 0` (which is `a`). -/
theorem eq_mkHook_zero_of_perm_pairwise {a α : List S} (ha : a.Pairwise (· < ·))
    (hperm : α.Perm a) (hp : α.Pairwise (· ≤ ·)) : α = mkHook a 0 := by
  rw [mkHook_zero]
  exact hperm.eq_of_pairwise' hp (ha.imp le_of_lt)

/-- Gessel's canonical hook construction on a finite subset `A : Finset S` with parameter `d : ℕ`,
defined as `mkHook (A.sort (· ≤ ·)) d`. -/
def mkHookFinset (A : Finset S) (d : ℕ) : List S :=
  mkHook (A.sort (· ≤ ·)) d

theorem mkHookFinset_def (A : Finset S) (d : ℕ) :
    mkHookFinset A d = mkHook (A.sort (· ≤ ·)) d := by rfl

@[simp, grind =]
theorem mkHookFinset_zero (A : Finset S) : mkHookFinset A 0 = A.sort (· ≤ ·) := by
  rw [mkHookFinset_def, mkHook_zero]

@[simp, grind =]
theorem length_mkHookFinset (A : Finset S) (d : ℕ) : (mkHookFinset A d).length = A.card := by
  rw [mkHookFinset_def, length_mkHook, Finset.length_sort]

/-- Every list `mkHookFinset A d` is duplicate-free. -/
theorem nodup_mkHookFinset (A : Finset S) (d : ℕ) : (mkHookFinset A d).Nodup :=
  nodup_mkHook (A.sort_nodup (· ≤ ·)) d

/-- The underlying finite set of `mkHookFinset A d` is `A`. -/
@[simp, grind =]
theorem toFinset_mkHookFinset (A : Finset S) (d : ℕ) : (mkHookFinset A d).toFinset = A := by
  ext x
  rw [mem_toFinset, mkHookFinset_def, (mkHook_perm (A.sort (· ≤ ·)) d).mem_iff, Finset.mem_sort]

/-- For `0 < d < A.card`, `mkHookFinset A d` is a hook. -/
theorem isHook_mkHookFinset {A : Finset S} {d : ℕ} (hd0 : 0 < d) (hd : d < A.card) :
    IsHook (mkHookFinset A d) := by
  rw [mkHookFinset_def]
  exact isHook_mkHook (A.sortedLT_sort).pairwise hd0 (by simpa [Finset.length_sort] using hd)

/-- For `d < A.card`, `(mkHookFinset A d).wordInvCount = d`. -/
theorem wordInvCount_mkHookFinset {A : Finset S} {d : ℕ} (hd : d < A.card) :
    (mkHookFinset A d).wordInvCount = d := by
  rw [mkHookFinset_def]
  exact wordInvCount_mkHook (A.sortedLT_sort).pairwise (by simpa [Finset.length_sort] using hd)

private theorem perm_sort_of_nodup_toFinset {A : Finset S} {α : List S} (hnodup : α.Nodup)
    (htof : α.toFinset = A) : α.Perm (A.sort (· ≤ ·)) := by
  refine (perm_ext_iff_of_nodup hnodup (A.sort_nodup (· ≤ ·))).mpr fun x ↦ ?_
  rw [Finset.mem_sort, ← htof, mem_toFinset]

/-- **Uniqueness on finite sets**: any duplicate-free hook `α` with support `α.toFinset = A` and
`α.wordInvCount = d` equals `mkHookFinset A d`. -/
theorem eq_mkHookFinset_of_isHook {A : Finset S} {α : List S} {d : ℕ} (hnodup : α.Nodup)
    (htof : α.toFinset = A) (hhk : IsHook α) (hinv : α.wordInvCount = d) :
    α = mkHookFinset A d :=
  eq_mkHook_of_perm_isHook (A.sortedLT_sort).pairwise
    (perm_sort_of_nodup_toFinset hnodup htof) hhk hinv

/-- Uniqueness on finite sets in the `d = 0` case: any weakly increasing duplicate-free list `α`
with `α.toFinset = A` equals `mkHookFinset A 0`. -/
theorem eq_mkHookFinset_zero_of_pairwise {A : Finset S} {α : List S} (hnodup : α.Nodup)
    (htof : α.toFinset = A) (hp : α.Pairwise (· ≤ ·)) : α = mkHookFinset A 0 :=
  eq_mkHook_zero_of_perm_pairwise (A.sortedLT_sort).pairwise
    (perm_sort_of_nodup_toFinset hnodup htof) hp

end CanonicalHooks

section ConcreteWitnesses

/- Concrete witness on the 0-indexed `Fin 8` word `[0, 7, 2, 1, 5, 3, 4, 6]` (corresponding to
`18326457`): its hook factorization is `([0, 7], [[2, 1], [5, 3, 4, 6]])`, its rightmost hook
factor is `[5, 3, 4, 6]`, its adjacent descent count is `3`, and `lec = 3`. -/
example :
    let w : List (Fin 8) := [0, 7, 2, 1, 5, 3, 4, 6]
    hookFactorization w = ([0, 7], [[2, 1], [5, 3, 4, 6]]) ∧
      rightmostHook? w = some [5, 3, 4, 6] ∧
      rightmostHookFactor w = [5, 3, 4, 6] ∧
      wordDesCount w = 3 ∧
      lec w = 3 := by
  intro w
  have hγ : ([0, 7] : List (Fin 8)).Pairwise (· ≤ ·) := by decide
  have hhk₁ : IsHook ([2, 1] : List (Fin 8)) :=
    (isHook_cons_cons _ _ _).mpr ⟨by decide, by decide⟩
  have hhk₂ : IsHook ([5, 3, 4, 6] : List (Fin 8)) :=
    (isHook_cons_cons _ _ _).mpr ⟨by decide, by decide⟩
  have hfact : hookFactorization w = ([0, 7], [[2, 1], [5, 3, 4, 6]]) := by
    symm
    refine eq_hookFactorization_of_spec hγ (fun α hα ↦ ?_) rfl
    simp only [mem_cons, not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl <;> assumption
  have hrq : rightmostHook? w = some [5, 3, 4, 6] :=
    rightmostHook?_append_isHook [0, 7, 2, 1] hhk₂
  have hrf : rightmostHookFactor w = [5, 3, 4, 6] :=
    rightmostHookFactor_eq_of_rightmostHook? hrq
  have hdes : wordDesCount w = 3 := by decide
  have hinv₁ : ([2, 1] : List (Fin 8)).wordInvCount = 1 := by
    simp only [wordInvCount_cons, wordInvCount_nil, countP_cons, countP_nil]; decide
  have hinv₂ : ([5, 3, 4, 6] : List (Fin 8)).wordInvCount = 2 := by
    simp only [wordInvCount_cons, wordInvCount_nil, countP_cons, countP_nil]; decide
  have hlec : lec w = 3 := by
    rw [lec_def, hfact]
    simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, hinv₁, hinv₂]
  exact ⟨hfact, hrq, hrf, hdes, hlec⟩

/- Negative witness `[1, 2, 0] : List (Fin 3)`: although it has `wordDesCount = 1`, it is not a
hook; its hook factorization is `([1], [[2, 0]])`. -/
example :
    let w : List (Fin 3) := [1, 2, 0]
    ¬ IsHook w ∧ wordDesCount w = 1 ∧ hookFactorization w = ([1], [[2, 0]]) ∧ lec w = 1 := by
  intro w
  have hnot : ¬ IsHook w := by rw [isHook_cons_cons]; decide
  have hdes : wordDesCount w = 1 := by decide
  have hhk : IsHook ([2, 0] : List (Fin 3)) :=
    (isHook_cons_cons _ _ _).mpr ⟨by decide, by decide⟩
  have hfact : hookFactorization w = ([1], [[2, 0]]) :=
    (eq_hookFactorization_of_spec (pairwise_singleton _ 1) (fun α hα ↦ by
      simp only [mem_cons, not_mem_nil, or_false] at hα
      subst hα; exact hhk) (rfl : [1] ++ [[2, 0]].flatten = w)).symm
  have hlec : lec w = 1 := by
    rw [lec_def, hfact]
    simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero,
      wordInvCount_cons, wordInvCount_nil, countP_cons, countP_nil]; decide
  exact ⟨hnot, hdes, hfact, hlec⟩

end ConcreteWitnesses

end PaperLib.List
