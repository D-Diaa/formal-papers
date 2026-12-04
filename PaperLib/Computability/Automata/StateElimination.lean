module

public import PaperLib.Computability.Automata.KleeneClosure

/-!
# McNaughton–Yamada State Elimination and Kleene's Theorem

This module formalizes the McNaughton–Yamada state-elimination construction converting any
deterministic finite automaton over a finite alphabet into an equivalent regular expression,
establishing Kleene's equivalence `Language.isRegular_iff_exists_regularExpression`.

## Main declarations

* `DFA.interStates`, `DFA.interStates_nil`, `DFA.interStates_singleton`,
  `DFA.interStates_cons_cons`, `DFA.interStates_append_of_ne_nil`: strictly internal state
  sequences visited along deterministic runs.
* `DFA.elimPath`, `DFA.elimPath_zero`, `DFA.elimPath_succ`: state-elimination regular expressions
  indexed by an upper bound `h` on strictly internal state indices.
* `DFA.mem_elimPath_matches'_iff`, `DFA.mem_elimPath_matches'_iff_evalFrom`: exact path
  characterization of `DFA.elimPath`.
* `DFA.toRegularExpression`, `DFA.toRegularExpression_def`, `DFA.matches'_toRegularExpression`,
  `Language.isRegular_iff_exists_regularExpression`: DFA-to-regular-expression synthesis and
  Kleene's theorem over finite alphabets.
-/

@[expose] public section

open scoped Computability

namespace DFA

variable {α σ : Type*}

/-- The list of strictly internal states visited while scanning `w : List α` from state `i` under
transition function `step : σ → α → σ`. -/
def interStates (step : σ → α → σ) : σ → List α → List σ
  | _, [] => []
  | _, [_] => []
  | i, a :: b :: rest => step i a :: interStates step (step i a) (b :: rest)

/-- `DFA.interStates` on the empty word `[]` is empty. -/
@[simp, grind =]
theorem interStates_nil (step : σ → α → σ) (i : σ) : interStates step i [] = [] := rfl

/-- `DFA.interStates` on a 1-letter word `[a]` is empty. -/
@[simp, grind =]
theorem interStates_singleton (step : σ → α → σ) (i : σ) (a : α) :
    interStates step i [a] = [] := rfl

/-- Recursive unfolding of `DFA.interStates` on a word of length at least `2`. -/
@[simp, grind =]
theorem interStates_cons_cons (step : σ → α → σ) (i : σ) (a b : α) (rest : List α) :
    interStates step i (a :: b :: rest) =
      step i a :: interStates step (step i a) (b :: rest) := rfl

/-- Concatenating two nonempty words `u ≠ []` and `v ≠ []` inserts the junction state
`List.foldl step i u` between `interStates step i u` and `interStates step (List.foldl step i u) v`.
-/
theorem interStates_append_of_ne_nil (step : σ → α → σ) (i : σ) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    interStates step i (u ++ v) =
      interStates step i u ++ [List.foldl step i u] ++
        interStates step (List.foldl step i u) v := by
  induction u generalizing i with
  | nil => exact (hu rfl).elim
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => exact (hv rfl).elim
      | cons b v' => simp [interStates]
    | cons b u' =>
      have ih' := ih (step i a) (List.cons_ne_nil b u')
      change interStates step i (a :: b :: (u' ++ v)) = _
      rw [interStates_cons_cons, show (b :: (u' ++ v)) = (b :: u') ++ v from rfl, ih']
      simp [List.foldl_cons, List.cons_append, List.append_assoc]

private lemma interStates_split_of_mem {step : σ → α → σ} {q i : σ} {w : List α}
    (hq : q ∈ interStates step i w) :
    ∃ u v : List α, u ++ v = w ∧ u ≠ [] ∧ v ≠ [] ∧ List.foldl step i u = q ∧
      q ∉ interStates step i u ∧
      interStates step i w = interStates step i u ++ [q] ++ interStates step q v := by
  induction w generalizing i with
  | nil => simp at hq
  | cons a w ih =>
    cases w with
    | nil => simp at hq
    | cons b rest =>
      rw [interStates_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact ⟨[a], b :: rest, rfl, List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl,
          by simp, by simp⟩
      · by_cases hstep : step i a = q
        · exact ⟨[a], b :: rest, rfl, List.cons_ne_nil _ _, List.cons_ne_nil _ _, hstep,
            by simp, by simp [hstep]⟩
        · obtain ⟨u', v, huv, hu', hv, hfold, hnotin, -⟩ := ih hq'
          have hfu : List.foldl step i (a :: u') = q := by simpa using hfold
          refine ⟨a :: u', v, by simp [huv], List.cons_ne_nil _ _, hv, hfu, ?_, ?_⟩
          · cases u' with
            | nil => exact (hu' rfl).elim
            | cons c u'' =>
              rw [interStates_cons_cons, List.mem_cons]
              rintro (h | h)
              · exact hstep h.symm
              · exact hnotin h
          · rw [← huv, ← List.cons_append,
              interStates_append_of_ne_nil step i (List.cons_ne_nil a u') hv, hfu]

private lemma mem_matches'_foldr_add {ι α : Type*} (l : List ι) (f : ι → RegularExpression α)
    (w : List α) :
    w ∈ (l.foldr (fun x acc ↦ f x + acc) 0).matches' ↔ ∃ x ∈ l, w ∈ (f x).matches' := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, RegularExpression.matches'_add, Language.mem_add, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨x, hx, hxw⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨x, Or.inr hx, hxw⟩
    · rintro ⟨x, rfl | hx, hxw⟩
      · exact Or.inl hxw
      · exact Or.inr ⟨x, hx, hxw⟩

/-- McNaughton–Yamada state-elimination regular expression `elimPath step h i j` for paths from `i`
to `j` in `Fin m` whose strictly internal states all have index `< h`. -/
noncomputable def elimPath {m : ℕ} [Fintype α] (step : Fin m → α → Fin m) :
    ℕ → Fin m → Fin m → RegularExpression α
  | 0, i, j =>
    ((Finset.univ : Finset α).toList.filter (fun a ↦ decide (step i a = j))).foldr
      (fun a acc ↦ RegularExpression.char a + acc) 0 + (if i = j then 1 else 0)
  | h + 1, i, j =>
    if hh : h < m then
      let q : Fin m := ⟨h, hh⟩
      elimPath step h i j +
        elimPath step h i q * (elimPath step h q q).star * elimPath step h q j
    else elimPath step h i j

/-- Base case `h = 0` of `DFA.elimPath`. -/
theorem elimPath_zero {m : ℕ} [Fintype α] (step : Fin m → α → Fin m) (i j : Fin m) :
    elimPath step 0 i j =
      ((Finset.univ : Finset α).toList.filter (fun a ↦ decide (step i a = j))).foldr
        (fun a acc ↦ RegularExpression.char a + acc) 0 + (if i = j then 1 else 0) := rfl

/-- Recursive step `h + 1` of `DFA.elimPath`. -/
theorem elimPath_succ {m : ℕ} [Fintype α] (step : Fin m → α → Fin m) (h : ℕ) (i j : Fin m) :
    elimPath step (h + 1) i j =
      if hh : h < m then
        let q : Fin m := ⟨h, hh⟩
        elimPath step h i j +
          elimPath step h i q * (elimPath step h q q).star * elimPath step h q j
      else elimPath step h i j := rfl

private lemma mem_elimPath_zero_matches'_iff {m : ℕ} [Fintype α] (step : Fin m → α → Fin m)
    (i j : Fin m) (w : List α) :
    w ∈ (elimPath step 0 i j).matches' ↔
      List.foldl step i w = j ∧ ∀ s ∈ interStates step i w, s.val < 0 := by
  rw [elimPath_zero, RegularExpression.matches'_add, Language.mem_add, mem_matches'_foldr_add]
  simp only [List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq,
    RegularExpression.matches'_char]
  have hmem (a : α) : w ∈ ({[a]} : Language α) ↔ w = [a] := Iff.rfl
  constructor
  · rintro (⟨a, ha, hw⟩ | hite)
    · rw [hmem] at hw; subst hw; exact ⟨ha, by simp⟩
    · split_ifs at hite with hij
      · subst hij; rw [RegularExpression.matches'_epsilon, Language.mem_one] at hite
        subst hite; exact ⟨rfl, by simp⟩
      · simp at hite
  · rintro ⟨hfold, hinter⟩
    cases w with
    | nil =>
      right
      have hij : i = j := by simpa using hfold
      simp [hij]
    | cons a w =>
      cases w with
      | nil =>
        left
        exact ⟨a, by simpa using hfold, (hmem a).mpr rfl⟩
      | cons b rest =>
        exfalso
        have hlt := hinter (step i a) (by simp)
        omega

private lemma foldl_interStates_append_lt {m : ℕ} (step : Fin m → α → Fin m) {h : ℕ}
    {a b c : Fin m} {x y : List α} (hbx : List.foldl step a x = b)
    (hx : ∀ s ∈ interStates step a x, s.val < h + 1) (hcy : List.foldl step b y = c)
    (hy : ∀ s ∈ interStates step b y, s.val < h + 1) (hb : b.val < h + 1) :
    List.foldl step a (x ++ y) = c ∧ ∀ s ∈ interStates step a (x ++ y), s.val < h + 1 := by
  refine ⟨by rw [List.foldl_append, hbx, hcy], fun s hs ↦ ?_⟩
  cases x with
  | nil =>
    have hab : a = b := by simpa using hbx
    subst hab; exact hy s hs
  | cons u us =>
    cases y with
    | nil =>
      rw [List.append_nil] at hs
      exact hx s hs
    | cons v vs =>
      rw [interStates_append_of_ne_nil step a (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),
        hbx] at hs
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with (hsx | rfl) | hsy
      · exact hx s hsx
      · exact hb
      · exact hy s hsy

private lemma elimPath_kstar_sound {m : ℕ} [Fintype α] (step : Fin m → α → Fin m) (h : ℕ)
    (q : Fin m) (hq : q.val < h + 1)
    (ih : ∀ i j w, w ∈ (elimPath step h i j).matches' ↔
      List.foldl step i w = j ∧ ∀ s ∈ interStates step i w, s.val < h)
    {x : List α} (hx : x ∈ (elimPath step h q q).matches'∗) :
    List.foldl step q x = q ∧ ∀ s ∈ interStates step q x, s.val < h + 1 := by
  rw [Language.mem_kstar] at hx
  rcases hx with ⟨S, rfl, hS⟩
  induction S with
  | nil => exact ⟨rfl, by simp⟩
  | cons y S ihS =>
    obtain ⟨hfy, hiy⟩ := (ih q q y).mp (hS y List.mem_cons_self)
    obtain ⟨hfS, hiS⟩ := ihS fun z hz ↦ hS z (List.mem_cons_of_mem y hz)
    exact foldl_interStates_append_lt step hfy (fun s hs ↦ Nat.lt_succ_of_lt (hiy s hs))
      hfS hiS hq

private lemma elimPath_complete_from_q {m : ℕ} [Fintype α] (step : Fin m → α → Fin m) (h : ℕ)
    (hh : h < m) (j : Fin m)
    (ih : ∀ i j w, w ∈ (elimPath step h i j).matches' ↔
      List.foldl step i w = j ∧ ∀ s ∈ interStates step i w, s.val < h)
    (r : List α) (hr_fold : List.foldl step ⟨h, hh⟩ r = j)
    (hr_inter : ∀ s ∈ interStates step ⟨h, hh⟩ r, s.val < h + 1) :
    r ∈ (elimPath step h ⟨h, hh⟩ ⟨h, hh⟩).matches'∗ * (elimPath step h ⟨h, hh⟩ j).matches' := by
  let q : Fin m := ⟨h, hh⟩
  induction hlen : r.length using Nat.strong_induction_on generalizing r with
  | _ n ih_len =>
    subst hlen
    by_cases hq : q ∈ interStates step q r
    · obtain ⟨u, r', rfl, hu, hr', hfu, hnotin, hinter⟩ := interStates_split_of_mem hq
      have hu_lt : ∀ s ∈ interStates step q u, s.val < h := fun s hs ↦ by
        have hs1 : s.val < h + 1 := hr_inter s (by rw [hinter]; simp [hs])
        have hne : s ≠ q := fun heq ↦ hnotin (heq ▸ hs)
        have hval : s.val ≠ h := fun hv ↦ hne (Fin.ext hv)
        omega
      have hu_mem : u ∈ (elimPath step h q q).matches' := (ih q q u).mpr ⟨hfu, hu_lt⟩
      have hr'_fold : List.foldl step q r' = j := by
        have hfold' : List.foldl step (List.foldl step q u) r' = j := by
          simpa [List.foldl_append] using hr_fold
        simpa [hfu] using hfold'
      have hr'_inter : ∀ s ∈ interStates step q r', s.val < h + 1 := fun s hs ↦
        hr_inter s (by rw [hinter]; simp [hs])
      have hlt_len : r'.length < (u ++ r').length := by
        rw [List.length_append]
        have : 0 < u.length := List.length_pos_iff.mpr hu
        omega
      obtain ⟨m', hm', v, hv, rfl⟩ := Language.mem_mul.mp (ih_len r'.length hlt_len r' hr'_fold
        hr'_inter rfl)
      obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hm'
      have hum : u ++ S.flatten ∈ (elimPath step h q q).matches'∗ :=
        ⟨u :: S, rfl, List.forall_mem_cons.mpr ⟨hu_mem, hS⟩⟩
      exact ⟨u ++ S.flatten, hum, v, hv, List.append_assoc u S.flatten v⟩
    · have hr_lt : ∀ s ∈ interStates step q r, s.val < h := fun s hs ↦ by
        have hs1 : s.val < h + 1 := hr_inter s hs
        have hne : s ≠ q := fun heq ↦ hq (heq ▸ hs)
        have hval : s.val ≠ h := fun hv ↦ hne (Fin.ext hv)
        omega
      exact ⟨[], Language.nil_mem_kstar _, r, (ih q j r).mpr ⟨hr_fold, hr_lt⟩, List.nil_append r⟩

/-- Exact path characterization for `DFA.elimPath`: a word `w` matches `DFA.elimPath step h i j`
if and only if `step` sends `i` to `j` on `w` and all strictly internal states visited along `w`
have index strictly less than `h`. -/
theorem mem_elimPath_matches'_iff {m : ℕ} [Fintype α] (step : Fin m → α → Fin m) (h : ℕ)
    (i j : Fin m) (w : List α) :
    w ∈ (elimPath step h i j).matches' ↔
      List.foldl step i w = j ∧ ∀ s ∈ interStates step i w, s.val < h := by
  induction h generalizing i j w with
  | zero => exact mem_elimPath_zero_matches'_iff step i j w
  | succ h ih =>
    rw [elimPath_succ]
    by_cases hh : h < m
    · rw [dite_eq_left hh]
      let q : Fin m := ⟨h, hh⟩
      have hq : q.val < h + 1 := Nat.lt_succ_self h
      rw [RegularExpression.matches'_add, Language.mem_add]
      constructor
      · rintro (hw | hw)
        · obtain ⟨hfold, hinter⟩ := (ih i j w).mp hw
          exact ⟨hfold, fun s hs ↦ Nat.lt_succ_of_lt (hinter s hs)⟩
        · simp only [RegularExpression.matches'_mul, RegularExpression.matches'_star,
            Language.mem_mul] at hw
          rcases hw with ⟨um, ⟨u, hu, m', hm', rfl⟩, v, hv, rfl⟩
          obtain ⟨hfu, hiu⟩ := (ih i q u).mp hu
          obtain ⟨hfm, him⟩ := elimPath_kstar_sound step h q hq ih hm'
          obtain ⟨hfv, hiv⟩ := (ih q j v).mp hv
          obtain ⟨hfum, hium⟩ := foldl_interStates_append_lt step hfu
            (fun s hs ↦ Nat.lt_succ_of_lt (hiu s hs)) hfm him hq
          exact foldl_interStates_append_lt step hfum hium hfv
            (fun s hs ↦ Nat.lt_succ_of_lt (hiv s hs)) hq
      · rintro ⟨hfold, hinter⟩
        by_cases hq_mem : q ∈ interStates step i w
        · right
          obtain ⟨u, r, rfl, -, -, hfu, hnotin, hinter_eq⟩ := interStates_split_of_mem hq_mem
          have hu_lt : ∀ s ∈ interStates step i u, s.val < h := fun s hs ↦ by
            have hs1 : s.val < h + 1 := hinter s (by rw [hinter_eq]; simp [hs])
            have hne : s ≠ q := fun heq ↦ hnotin (heq ▸ hs)
            have hval : s.val ≠ h := fun hv ↦ hne (Fin.ext hv)
            omega
          have hu_mem : u ∈ (elimPath step h i q).matches' := (ih i q u).mpr ⟨hfu, hu_lt⟩
          have hr_fold : List.foldl step q r = j := by simpa [List.foldl_append, hfu] using hfold
          have hr_inter : ∀ s ∈ interStates step q r, s.val < h + 1 := fun s hs ↦
            hinter s (by rw [hinter_eq]; simp [hs])
          have hr_mem := elimPath_complete_from_q step h hh j ih r hr_fold hr_inter
          rw [RegularExpression.matches'_mul, RegularExpression.matches'_mul,
            RegularExpression.matches'_star, mul_assoc]
          exact Language.append_mem_mul hu_mem hr_mem
        · left
          refine (ih i j w).mpr ⟨hfold, fun s hs ↦ ?_⟩
          have hs1 : s.val < h + 1 := hinter s hs
          have hne : s ≠ q := fun heq ↦ hq_mem (heq ▸ hs)
          have hval : s.val ≠ h := fun hv ↦ hne (Fin.ext hv)
          omega
    · rw [dite_eq_right hh, ih]
      refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
      have hsm : s.val < m := s.isLt
      omega

/-- Specialized form of `DFA.mem_elimPath_matches'_iff` phrased using `M.evalFrom` for a
deterministic finite automaton `M : DFA α (Fin m)`. -/
theorem mem_elimPath_matches'_iff_evalFrom {m : ℕ} [Fintype α] (M : DFA α (Fin m)) (h : ℕ)
    (i j : Fin m) (w : List α) :
    w ∈ (elimPath M.step h i j).matches' ↔
      M.evalFrom i w = j ∧ ∀ s ∈ interStates M.step i w, s.val < h :=
  mem_elimPath_matches'_iff M.step h i j w

/-- Converts any finite-state `DFA α σ` over a finite alphabet `α` into an equivalent
`RegularExpression α` via McNaughton–Yamada state elimination. -/
noncomputable def toRegularExpression [Fintype α] [Fintype σ] (M : DFA α σ) :
    RegularExpression α :=
  let m := Fintype.card σ
  let e := Fintype.equivFin σ
  let stepFin : Fin m → α → Fin m := fun q a ↦ e (M.step (e.symm q) a)
  let accFilter :=
    (List.finRange m).filter (fun q ↦ @decide (e.symm q ∈ M.accept) (Classical.propDecidable _))
  accFilter.foldr (fun q acc ↦ elimPath stepFin m (e M.start) q + acc) 0

/-- Definitional unfolding of `DFA.toRegularExpression`. -/
theorem toRegularExpression_def [Fintype α] [Fintype σ] (M : DFA α σ) :
    M.toRegularExpression =
      let m := Fintype.card σ
      let e := Fintype.equivFin σ
      let stepFin : Fin m → α → Fin m := fun q a ↦ e (M.step (e.symm q) a)
      let accFilter :=
        (List.finRange m).filter (fun q ↦ @decide (e.symm q ∈ M.accept) (Classical.propDecidable _))
      accFilter.foldr (fun q acc ↦ elimPath stepFin m (e M.start) q + acc) 0 := rfl

/-- The regular expression `M.toRegularExpression` matches precisely the language accepted by `M`.
-/
@[simp]
theorem matches'_toRegularExpression [Fintype α] [Fintype σ] (M : DFA α σ) :
    M.toRegularExpression.matches' = M.accepts := by
  classical
  have hfold_eval : ∀ (s : σ) (w : List α),
      List.foldl (fun q a ↦ (Fintype.equivFin σ) (M.step ((Fintype.equivFin σ).symm q) a))
        ((Fintype.equivFin σ) s) w = (Fintype.equivFin σ) (M.evalFrom s w) := fun s w ↦ by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => simpa [DFA.evalFrom_cons] using ih (M.step s a)
  ext w
  rw [toRegularExpression_def, mem_matches'_foldr_add]
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    mem_elimPath_matches'_iff, DFA.mem_accepts, DFA.eval]
  constructor
  · rintro ⟨q, hq, hEq, -⟩
    have heq' : (Fintype.equivFin σ) (M.evalFrom M.start w) = q :=
      (hfold_eval M.start w).symm.trans hEq
    rw [← heq', Equiv.symm_apply_apply] at hq
    exact hq
  · intro hw
    refine ⟨(Fintype.equivFin σ) (M.evalFrom M.start w), ?_, hfold_eval M.start w,
      fun s _ ↦ s.isLt⟩
    rwa [Equiv.symm_apply_apply]

end DFA

namespace Language

/-- **Kleene's Theorem**: over a finite alphabet `α`, a language `L : Language α` is regular if
and only if it is matched by some regular expression `P : RegularExpression α`. -/
theorem isRegular_iff_exists_regularExpression {α : Type*} [Finite α] {L : Language α} :
    L.IsRegular ↔ ∃ P : RegularExpression α, P.matches' = L := by
  constructor
  · intro hL
    have : Fintype α := Fintype.ofFinite α
    obtain ⟨σ, _, M, rfl⟩ := hL
    exact ⟨M.toRegularExpression, M.matches'_toRegularExpression⟩
  · rintro ⟨P, rfl⟩
    exact P.matches'_isRegular

end Language
