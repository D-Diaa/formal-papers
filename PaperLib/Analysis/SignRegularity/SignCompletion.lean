module

public import PaperLib.Analysis.SignRegularity.MaxSignVariations
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Structural Laws, Alternating Subsequences, and Semicontinuity for Sign Variations

This module develops structural laws for `List.signVariations` (`S⁻`), `List.maxSignVariations`
(`S⁺`), and their maximizing endpoint signs (`List.firstMaxSign`, `List.lastMaxSign`), including
sublist monotonicity, the comparison `S⁻ ≤ S⁺` with endpoint nonvanishing on equality, scaling
laws, alternating-subsequence characterizations with endpoint sign rigidity, topological limit
semicontinuity on `Fin n → ℝ`, and concrete separation witnesses.

## Main declarations

* Sublists, equality `S⁺ = S⁻`, and sign-support bounds: `List.Sublist.signVariations_le`,
  `List.Sublist.maxSignVariations_le`, `List.signVariations_le_maxSignVariations`,
  `List.headOption_ne_zero_of_maxSignVariations_eq_signVariations`,
  `List.getLastOption_ne_zero_of_maxSignVariations_eq_signVariations`,
  `List.firstMaxSign_eq_firstSign_of_maxSignVariations_eq_signVariations`,
  `List.lastMaxSign_eq_lastSign_of_maxSignVariations_eq_signVariations`,
  `List.signVariations_le_of_forall_ne_zero_sign_eq`,
  `List.maxSignVariations_le_of_forall_ne_zero_sign_eq`.
* Scaling laws: `List.signVariations_map_neg`, `List.maxSignVariations_map_mul_left`,
  `List.maxSignVariations_map_neg`, `List.firstSign_map_mul_left`, `List.lastSign_map_mul_left`,
  `List.firstSign_map_neg`, `List.lastSign_map_neg`, `List.firstMaxSign_map_mul_left`,
  `List.lastMaxSign_map_mul_left`, `List.firstMaxSign_map_neg`, `List.lastMaxSign_map_neg`,
  `List.firstMaxSign_map_mul_left_of_pos`, `List.firstMaxSign_map_mul_left_of_neg`,
  `List.lastMaxSign_map_mul_left_of_pos`, `List.lastMaxSign_map_mul_left_of_neg`.
* Alternating subsequences & endpoint rigidity: `List.le_signVariations_iff_exists_strictMono`,
  `List.le_maxSignVariations_iff_exists_strictMono`,
  `List.le_maxSignVariations_iff_exists_strictMono_of_exists_ne_zero`,
  `List.firstMaxSign_and_lastMaxSign_of_maxSignVariations_eq`,
  `List.pos_iff_firstMaxSign_eq_one_of_maxSignVariations_eq`.
* Limit semicontinuity & witnesses: `List.eventually_signVariations_le_of_tendsto`,
  `List.signVariations_le_liminf_of_tendsto`, `List.eventually_maxSignVariations_le_of_tendsto`,
  `List.limsup_maxSignVariations_le_of_tendsto`,
  `List.exists_list_signVariations_lt_maxSignVariations`,
  `List.exists_list_zero_mem_maxSignVariations_eq_signVariations`,
  `List.exists_tendsto_signVariations_and_maxSignVariations_strict`.
-/

public section

namespace List

private lemma sign_neg_eq {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) : SignType.sign (-a) = -SignType.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [sign_neg ha, sign_pos (neg_pos.mpr ha)]
    rfl
  · simp
  · rw [sign_pos ha, sign_neg (neg_lt_zero.mpr ha)]

/-! ### 4. Sublist monotonicity, sign-support comparison, and `S⁺(l) = S⁻(l)` -/

section SublistsAndBounds

variable {R : Type*} [Zero R] [LinearOrder R]

private lemma sublist_signVariations_aux {l₁ l₂ : List R} (h : l₁ <+ l₂) :
    l₁.signVariations ≤ l₂.signVariations ∧
      (l₁.firstSign ≠ 0 → l₁.firstSign ≠ l₂.firstSign →
        l₁.signVariations + 1 ≤ l₂.signVariations) := by
  induction h with
  | slnil => simp
  | @cons l₁ l₂ b _ ih =>
    rcases ih with ⟨ih₁, ih₂⟩
    by_cases hb : b = 0
    · subst hb
      simpa using ⟨ih₁, ih₂⟩
    · have hsb : SignType.sign b ≠ 0 := by simpa [sign_eq_zero_iff] using hb
      rw [signVariations_cons, firstSign_cons_of_ne_zero _ hb]
      have hstep : l₁.signVariations ≤
          (if SignType.sign b * l₂.firstSign = -1 then 1 else 0) + l₂.signVariations := by
        omega
      refine ⟨hstep, fun h1 h2 ↦ ?_⟩
      by_cases heq : l₁.firstSign = l₂.firstSign
      · rw [heq] at h1 h2
        have hmul : SignType.sign b * l₂.firstSign = -1 := by
          revert hsb h1 h2
          cases SignType.sign b <;> cases l₂.firstSign <;> decide
        simp only [hmul, ↓reduceIte]
        omega
      · have := ih₂ h1 heq
        omega
  | @cons_cons l₁ l₂ b _ ih =>
    rcases ih with ⟨ih₁, ih₂⟩
    by_cases hb : b = 0
    · subst hb
      simpa using ⟨ih₁, ih₂⟩
    · rw [firstSign_cons_of_ne_zero _ hb, firstSign_cons_of_ne_zero _ hb]
      refine ⟨?_, fun _ hne ↦ absurd rfl hne⟩
      rw [signVariations_cons, signVariations_cons]
      by_cases h1 : l₁.firstSign = 0
      · rw [h1, mul_zero, signVariations_eq_zero_of_forall_eq_zero (firstSign_eq_zero_iff.mp h1)]
        simp
      · by_cases heq : l₁.firstSign = l₂.firstSign
        · rw [heq]
          omega
        · have hdiff : (if SignType.sign b * l₁.firstSign = -1 then (1 : ℕ) else 0) ≤
              1 + (if SignType.sign b * l₂.firstSign = -1 then 1 else 0) := by
            split_ifs <;> omega
          have := ih₂ h1 heq
          omega

/-- Passing to a sublist cannot increase `List.signVariations`. -/
theorem Sublist.signVariations_le {l₁ l₂ : List R} (h : l₁ <+ l₂) :
    l₁.signVariations ≤ l₂.signVariations :=
  (sublist_signVariations_aux h).1

private lemma sublist_maxSignVariations_aux {l₁ l₂ : List R} (h : l₁ <+ l₂) :
    l₁.maxSignVariations ≤ l₂.maxSignVariations ∧
      (l₁.firstMaxSign ≠ 0 → l₁.firstMaxSign ≠ l₂.firstMaxSign →
        l₁.maxSignVariations + 1 ≤ l₂.maxSignVariations) := by
  induction h with
  | slnil => simp
  | @cons l₁ l₂ b _ ih =>
    rcases ih with ⟨ih₁, ih₂⟩
    by_cases hb : b = 0
    · subst hb
      rw [maxSignVariations_zero_cons]
      exact ⟨by omega, fun _ _ ↦ by omega⟩
    · have hsb : SignType.sign b ≠ 0 := by simpa [sign_eq_zero_iff] using hb
      rw [maxSignVariations_cons_of_ne_zero _ hb, firstMaxSign_cons_of_ne_zero _ hb]
      have hstep : l₁.maxSignVariations ≤
          (if SignType.sign b * l₂.firstMaxSign = -1 then 1 else 0) + l₂.maxSignVariations := by
        omega
      refine ⟨hstep, fun h1 h2 ↦ ?_⟩
      by_cases heq : l₁.firstMaxSign = l₂.firstMaxSign
      · rw [heq] at h1 h2
        have hmul : SignType.sign b * l₂.firstMaxSign = -1 := by
          revert hsb h1 h2
          cases SignType.sign b <;> cases l₂.firstMaxSign <;> decide
        simp only [hmul, ↓reduceIte]
        omega
      · have := ih₂ h1 heq
        omega
  | @cons_cons l₁ l₂ b _ ih =>
    rcases ih with ⟨ih₁, ih₂⟩
    by_cases hb : b = 0
    · subst hb
      rw [maxSignVariations_zero_cons, maxSignVariations_zero_cons,
        firstMaxSign_zero_cons, firstMaxSign_zero_cons]
      refine ⟨by omega, fun h1 h2 ↦ ?_⟩
      have h1' : l₁.firstMaxSign ≠ 0 := by simpa using h1
      have h2' : l₁.firstMaxSign ≠ l₂.firstMaxSign := fun heq ↦ h2 (by rw [heq])
      have := ih₂ h1' h2'
      omega
    · rw [firstMaxSign_cons_of_ne_zero _ hb, firstMaxSign_cons_of_ne_zero _ hb]
      refine ⟨?_, fun _ hne ↦ absurd rfl hne⟩
      rw [maxSignVariations_cons_of_ne_zero _ hb, maxSignVariations_cons_of_ne_zero _ hb]
      by_cases h1 : l₁.firstMaxSign = 0
      · rw [h1, mul_zero]
        simp
        omega
      · by_cases heq : l₁.firstMaxSign = l₂.firstMaxSign
        · rw [heq]
          omega
        · have hdiff : (if SignType.sign b * l₁.firstMaxSign = -1 then (1 : ℕ) else 0) ≤
              1 + (if SignType.sign b * l₂.firstMaxSign = -1 then 1 else 0) := by
            split_ifs <;> omega
          have := ih₂ h1 heq
          omega

/-- Passing to a sublist cannot increase `List.maxSignVariations`. -/
theorem Sublist.maxSignVariations_le {l₁ l₂ : List R} (h : l₁ <+ l₂) :
    l₁.maxSignVariations ≤ l₂.maxSignVariations :=
  (sublist_maxSignVariations_aux h).1

private lemma signVariations_le_and_strict {l : List R} :
    l.signVariations ≤ l.maxSignVariations ∧
      (l.firstSign ≠ 0 → l.firstSign ≠ l.firstMaxSign →
        l.signVariations + 1 ≤ l.maxSignVariations) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases ih with ⟨ih₁, ih₂⟩
    by_cases ha : a = 0
    · subst ha
      rw [signVariations_zero_cons, maxSignVariations_zero_cons, firstSign_zero_cons,
        firstMaxSign_zero_cons]
      refine ⟨by omega, fun h1 _ ↦ by omega⟩
    · rw [firstSign_cons_of_ne_zero _ ha, firstMaxSign_cons_of_ne_zero _ ha]
      refine ⟨?_, fun _ hne ↦ absurd rfl hne⟩
      rw [signVariations_cons, maxSignVariations_cons_of_ne_zero _ ha]
      by_cases hl : l.firstSign = 0
      · rw [hl, mul_zero, signVariations_eq_zero_of_forall_eq_zero (firstSign_eq_zero_iff.mp hl)]
        simp
      · by_cases heq : l.firstSign = l.firstMaxSign
        · rw [heq]
          omega
        · have hdiff : (if SignType.sign a * l.firstSign = -1 then (1 : ℕ) else 0) ≤
              1 + (if SignType.sign a * l.firstMaxSign = -1 then 1 else 0) := by
            split_ifs <;> omega
          have := ih₂ hl heq
          omega

/-- `l.signVariations ≤ l.maxSignVariations` for every list `l`. -/
theorem signVariations_le_maxSignVariations (l : List R) :
    l.signVariations ≤ l.maxSignVariations :=
  signVariations_le_and_strict.1

/-- If a nonzero list `l` satisfies `l.maxSignVariations = l.signVariations`, its head entry is
nonzero. -/
theorem headOption_ne_zero_of_maxSignVariations_eq_signVariations {l : List R}
    (hl : ∃ a ∈ l, a ≠ 0) (heq : l.maxSignVariations = l.signVariations) :
    ∀ a, l.head? = some a → a ≠ 0 := by
  cases l with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hl
    cases hmem
  | cons a tl =>
    intro b hb
    simp only [head?_cons, Option.some.injEq] at hb
    subst hb
    intro ha0
    subst ha0
    rw [maxSignVariations_zero_cons, signVariations_zero_cons] at heq
    have := signVariations_le_maxSignVariations tl
    omega

/-- If a nonzero list `l` satisfies `l.maxSignVariations = l.signVariations`, its last entry is
nonzero. -/
theorem getLastOption_ne_zero_of_maxSignVariations_eq_signVariations {l : List R}
    (hl : ∃ a ∈ l, a ≠ 0) (heq : l.maxSignVariations = l.signVariations) :
    ∀ b, l.getLast? = some b → b ≠ 0 := by
  have hl_rev : ∃ a ∈ l.reverse, a ≠ 0 := by simpa using hl
  have heq_rev : l.reverse.maxSignVariations = l.reverse.signVariations := by
    rw [maxSignVariations_reverse, signVariations_reverse, heq]
  intro b hb
  rw [← head?_reverse] at hb
  exact headOption_ne_zero_of_maxSignVariations_eq_signVariations hl_rev heq_rev b hb

/-- If a nonzero list `l` satisfies `l.maxSignVariations = l.signVariations`, then
`l.firstMaxSign = l.firstSign`. -/
theorem firstMaxSign_eq_firstSign_of_maxSignVariations_eq_signVariations {l : List R}
    (hl : ∃ a ∈ l, a ≠ 0) (heq : l.maxSignVariations = l.signVariations) :
    l.firstMaxSign = l.firstSign := by
  cases l with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hl
    cases hmem
  | cons a tl =>
    have ha : a ≠ 0 := headOption_ne_zero_of_maxSignVariations_eq_signVariations hl heq a rfl
    rw [firstMaxSign_cons_of_ne_zero _ ha, firstSign_cons_of_ne_zero _ ha]

/-- If a nonzero list `l` satisfies `l.maxSignVariations = l.signVariations`, then
`l.lastMaxSign = l.lastSign`. -/
theorem lastMaxSign_eq_lastSign_of_maxSignVariations_eq_signVariations {l : List R}
    (hl : ∃ a ∈ l, a ≠ 0) (heq : l.maxSignVariations = l.signVariations) :
    l.lastMaxSign = l.lastSign := by
  have hl_rev : ∃ a ∈ l.reverse, a ≠ 0 := by simpa using hl
  have heq_rev : l.reverse.maxSignVariations = l.reverse.signVariations := by
    rw [maxSignVariations_reverse, signVariations_reverse, heq]
  rw [lastMaxSign_def, ← firstSign_reverse]
  exact firstMaxSign_eq_firstSign_of_maxSignVariations_eq_signVariations hl_rev heq_rev

/-- If `l₂` has the same length as `l₁` and matches the sign of every nonzero entry of `l₁`, then
`l₁.signVariations ≤ l₂.signVariations`. -/
theorem signVariations_le_of_forall_ne_zero_sign_eq {l₁ l₂ : List R}
    (hlen : l₁.length = l₂.length)
    (h : ∀ (i : ℕ) (h₁ : i < l₁.length),
      l₁[i] ≠ 0 → SignType.sign (l₂[i]'(hlen ▸ h₁)) = SignType.sign l₁[i]) :
    l₁.signVariations ≤ l₂.signVariations := by
  have hsub : ((l₁.map SignType.sign).filter (fun x ↦ !decide (x = 0))) <+
      l₂.map SignType.sign := by
    induction l₁ generalizing l₂ with
    | nil => simp
    | cons a l₁ ih =>
      cases l₂ with
      | nil => simp at hlen
      | cons b l₂ =>
        have hlen' : l₁.length = l₂.length := Nat.succ.inj hlen
        have h' : ∀ (i : ℕ) (h₁ : i < l₁.length),
            l₁[i] ≠ 0 → SignType.sign (l₂[i]'(hlen' ▸ h₁)) = SignType.sign l₁[i] :=
          fun i h₁ hi ↦ h (i + 1) (Nat.succ_lt_succ h₁) hi
        by_cases ha : a = 0
        · subst ha
          simpa using (ih hlen' h').cons (SignType.sign b)
        · have hsa : SignType.sign a ≠ 0 := by simpa [sign_eq_zero_iff] using ha
          have hba : SignType.sign b = SignType.sign a := h 0 (by simp) ha
          rw [map_cons, filter_cons_of_pos (by simpa using hsa), map_cons, ← hba]
          exact (ih hlen' h').cons_cons (SignType.sign b)
  have hflt : ((l₁.map SignType.sign).filter (fun x ↦ !decide (x = 0))).signVariations =
      (l₁.map SignType.sign).signVariations := by
    convert signVariations_filter_ne_zero (l₁.map SignType.sign)
  calc
    l₁.signVariations = (l₁.map SignType.sign).signVariations := (signVariations_map_sign l₁).symm
    _ = ((l₁.map SignType.sign).filter (fun x ↦ !decide (x = 0))).signVariations := hflt.symm
    _ ≤ (l₂.map SignType.sign).signVariations := hsub.signVariations_le
    _ = l₂.signVariations := signVariations_map_sign l₂

/-- If `l₁` contains a nonzero entry, `l₂` has the same length as `l₁`, and `l₂` matches the sign
of every nonzero entry of `l₁`, then `l₂.maxSignVariations ≤ l₁.maxSignVariations`. -/
theorem maxSignVariations_le_of_forall_ne_zero_sign_eq {l₁ l₂ : List R}
    (hl₁ : ∃ a ∈ l₁, a ≠ 0) (hlen : l₁.length = l₂.length)
    (h : ∀ (i : ℕ) (h₁ : i < l₁.length),
      l₁[i] ≠ 0 → SignType.sign (l₂[i]'(hlen ▸ h₁)) = SignType.sign l₁[i]) :
    l₂.maxSignVariations ≤ l₁.maxSignVariations := by
  have hl₂ : ∃ b ∈ l₂, b ≠ 0 := by
    obtain ⟨a, ha, hne⟩ := hl₁
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem ha
    have hs : SignType.sign (l₂[i]'(hlen ▸ hi)) ≠ 0 := by
      rw [h i hi hne]; simpa [sign_eq_zero_iff] using hne
    exact ⟨l₂[i]'(hlen ▸ hi), getElem_mem _, by simpa [sign_eq_zero_iff] using hs⟩
  obtain ⟨s, hs₂, heq⟩ := exists_isSignCompletion_signVariations_eq_maxSignVariations hl₂
  have hs₁ : l₁.IsSignCompletion s := by
    rw [isSignCompletion_def]
    refine ⟨hs₂.length_eq.trans hlen.symm, fun σ hσ ↦ hs₂.ne_zero hσ, fun i hi₁ his hi_ne ↦ ?_⟩
    have h_eq := h i hi₁ hi_ne
    have hl₂_ne : l₂[i]'(hlen ▸ hi₁) ≠ 0 := by
      intro h0
      rw [h0, sign_zero, eq_comm, sign_eq_zero_iff] at h_eq
      exact hi_ne h_eq
    rw [hs₂.sign_eq i (hlen ▸ hi₁) hl₂_ne, h_eq]
  exact heq ▸ hs₁.signVariations_le_maxSignVariations

end SublistsAndBounds

/-! ### 5. Scaling laws for `signVariations`, `maxSignVariations`, and endpoint signs -/

section ScalingLaws

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Negating every entry of a list preserves `List.signVariations`. -/
theorem signVariations_map_neg (l : List R) :
    (l.map (- ·)).signVariations = l.signVariations :=
  signVariations_map_of_sign_eq_neg sign_neg_eq l

/-- Left multiplication by a nonzero scalar preserves `List.maxSignVariations`. -/
theorem maxSignVariations_map_mul_left (l : List R) {c : R} (hc : c ≠ 0) :
    (l.map (c * ·)).maxSignVariations = l.maxSignVariations := by
  by_cases hl : ∀ a ∈ l, a = 0
  · have hm : ∀ a ∈ l.map (c * ·), a = 0 := by
      rintro a ha
      obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
      rw [hl x hx, mul_zero]
    rw [maxSignVariations_eq_length_of_forall_eq_zero hm,
      maxSignVariations_eq_length_of_forall_eq_zero hl, length_map]
  · push Not at hl
    have hm : ∃ b ∈ l.map (c * ·), b ≠ 0 := by
      obtain ⟨a, ha, hne⟩ := hl
      exact ⟨c * a, mem_map.mpr ⟨a, ha, rfl⟩, mul_ne_zero hc hne⟩
    have h1 := maxSignVariations_add_signVariations_altNeg hl
    have h2 := maxSignVariations_add_signVariations_altNeg hm
    rw [length_map, altNeg_map_mul_left, signVariations_map_mul_left _ hc] at h2
    omega

/-- Negating every entry of a list preserves `List.maxSignVariations`. -/
@[simp, grind =]
theorem maxSignVariations_map_neg (l : List R) :
    (l.map (- ·)).maxSignVariations = l.maxSignVariations := by
  simpa using maxSignVariations_map_mul_left l (c := (-1 : R)) (by norm_num)

/-- Left multiplication by `c : R` multiplies `l.firstSign` by `SignType.sign c`. -/
theorem firstSign_map_mul_left (l : List R) (c : R) :
    (l.map (c * ·)).firstSign = SignType.sign c * l.firstSign := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hc : c = 0
    · subst hc
      rw [map_cons, zero_mul, firstSign_zero_cons, sign_zero, zero_mul]
      simpa using ih
    · by_cases ha : a = 0
      · subst ha; simp [ih]
      · rw [map_cons, firstSign_cons_of_ne_zero _ (mul_ne_zero hc ha),
          firstSign_cons_of_ne_zero _ ha, sign_mul]

/-- Left multiplication by `c : R` multiplies `l.lastSign` by `SignType.sign c`. -/
theorem lastSign_map_mul_left (l : List R) (c : R) :
    (l.map (c * ·)).lastSign = SignType.sign c * l.lastSign := by
  rw [← firstSign_reverse, ← map_reverse, firstSign_map_mul_left, firstSign_reverse]

/-- Negating every entry negates `l.firstSign`. -/
theorem firstSign_map_neg (l : List R) :
    (l.map (- ·)).firstSign = -l.firstSign := by
  have h := firstSign_map_mul_left l (-1 : R)
  simpa [sign_neg (neg_one_lt_zero : (-1 : R) < 0)] using h

/-- Negating every entry negates `l.lastSign`. -/
theorem lastSign_map_neg (l : List R) :
    (l.map (- ·)).lastSign = -l.lastSign := by
  rw [← firstSign_reverse, ← map_reverse, firstSign_map_neg, firstSign_reverse]

/-- Left multiplication by `c : R` multiplies `l.firstMaxSign` by `SignType.sign c`. -/
theorem firstMaxSign_map_mul_left (l : List R) (c : R) :
    (l.map (c * ·)).firstMaxSign = SignType.sign c * l.firstMaxSign := by
  rw [firstMaxSign_eq_firstSign_altNeg, firstMaxSign_eq_firstSign_altNeg, altNeg_map_mul_left,
    firstSign_map_mul_left]

/-- Left multiplication by `c : R` multiplies `l.lastMaxSign` by `SignType.sign c`. -/
theorem lastMaxSign_map_mul_left (l : List R) (c : R) :
    (l.map (c * ·)).lastMaxSign = SignType.sign c * l.lastMaxSign := by
  rw [lastMaxSign_def, ← map_reverse, firstMaxSign_map_mul_left, firstMaxSign_reverse]

/-- Negating every entry negates `l.firstMaxSign`. -/
@[simp, grind =]
theorem firstMaxSign_map_neg (l : List R) :
    (l.map (- ·)).firstMaxSign = -l.firstMaxSign := by
  have h := firstMaxSign_map_mul_left l (-1 : R)
  simpa [sign_neg (neg_one_lt_zero : (-1 : R) < 0)] using h

/-- Negating every entry negates `l.lastMaxSign`. -/
@[simp, grind =]
theorem lastMaxSign_map_neg (l : List R) :
    (l.map (- ·)).lastMaxSign = -l.lastMaxSign := by
  rw [lastMaxSign_def, ← map_reverse, firstMaxSign_map_neg, firstMaxSign_reverse]

/-- Left multiplication by a strictly positive scalar preserves `l.firstMaxSign`. -/
theorem firstMaxSign_map_mul_left_of_pos (l : List R) {c : R} (hc : 0 < c) :
    (l.map (c * ·)).firstMaxSign = l.firstMaxSign := by
  rw [firstMaxSign_map_mul_left, sign_pos hc, one_mul]

/-- Left multiplication by a strictly negative scalar negates `l.firstMaxSign`. -/
theorem firstMaxSign_map_mul_left_of_neg (l : List R) {c : R} (hc : c < 0) :
    (l.map (c * ·)).firstMaxSign = -l.firstMaxSign := by
  rw [firstMaxSign_map_mul_left, sign_neg hc, neg_one_mul]

/-- Left multiplication by a strictly positive scalar preserves `l.lastMaxSign`. -/
theorem lastMaxSign_map_mul_left_of_pos (l : List R) {c : R} (hc : 0 < c) :
    (l.map (c * ·)).lastMaxSign = l.lastMaxSign := by
  rw [lastMaxSign_map_mul_left, sign_pos hc, one_mul]

/-- Left multiplication by a strictly negative scalar negates `l.lastMaxSign`. -/
theorem lastMaxSign_map_mul_left_of_neg (l : List R) {c : R} (hc : c < 0) :
    (l.map (c * ·)).lastMaxSign = -l.lastMaxSign := by
  rw [lastMaxSign_map_mul_left, sign_neg hc, neg_one_mul]

end ScalingLaws

/-! ### 6. Alternating-subsequence characterizations and endpoint sign rigidity -/

section AlternatingSubsequences

private lemma units_mul_pow_cast {R : Type*} [Ring R] (ε : ℤˣ) (i : ℕ) :
    (ε : R) * (-1 : R) ^ i = if i % 2 = 0 then (ε : R) else -(ε : R) := by
  by_cases hp : i % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), Even.neg_one_pow (Nat.even_iff.mpr hp), mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
      Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), mul_neg_one]

private lemma signType_sign_units_mul_neg_one_pow {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (ε : ℤˣ) (i : ℕ) :
    SignType.sign ((ε : R) * (-1 : R) ^ i) =
      if i % 2 = 0 then SignType.sign (ε : R) else -SignType.sign (ε : R) := by
  rw [units_mul_pow_cast]
  split_ifs
  · rfl
  · exact sign_neg_eq _

private lemma sign_eq_of_units_mul_pow_nonneg {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {ε : ℤˣ} {i : ℕ} {a : R} (ha : a ≠ 0)
    (hnonneg : 0 ≤ (ε : R) * (-1 : R) ^ i * a) :
    SignType.sign a = SignType.sign ((ε : R) * (-1 : R) ^ i) := by
  rw [units_mul_pow_cast] at hnonneg ⊢
  rcases Int.units_eq_one_or ε with rfl | rfl <;> by_cases hp : i % 2 = 0
  · simp only [hp, ↓reduceIte, Units.val_one, Int.cast_one, one_mul] at hnonneg ⊢
    rw [sign_one, sign_pos (lt_of_le_of_ne hnonneg ha.symm)]
  · simp only [hp, ↓reduceIte, Units.val_one, Int.cast_one, neg_one_mul, neg_nonneg] at hnonneg ⊢
    rw [sign_neg (neg_one_lt_zero : (-1 : R) < 0), sign_neg (lt_of_le_of_ne hnonneg ha)]
  · simp only [hp, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul, neg_nonneg] at hnonneg ⊢
    rw [sign_neg (neg_one_lt_zero : (-1 : R) < 0), sign_neg (lt_of_le_of_ne hnonneg ha)]
  · simp only [hp, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg,
      one_mul] at hnonneg ⊢
    rw [sign_one, sign_pos (lt_of_le_of_ne hnonneg ha.symm)]

private lemma signVariations_ofFn_alt {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {k : ℕ} (ε : ℤˣ) :
    (ofFn (fun r : Fin (k + 1) ↦ (ε : R) * (-1 : R) ^ (r : ℕ))).signVariations = k := by
  induction k generalizing ε with
  | zero => simp
  | succ k ih =>
    rw [ofFn_succ, signVariations_cons]
    have hshift :
        ofFn (fun r : Fin (k + 1) ↦ (ε : R) * (-1 : R) ^ (r.succ : ℕ)) =
          ofFn (fun r : Fin (k + 1) ↦ ((-ε : ℤˣ) : R) * (-1 : R) ^ (r : ℕ)) := by
      refine ext_getElem (by simp) fun i _ _ ↦ ?_
      simp only [List.getElem_ofFn, Fin.val_succ, pow_succ, Units.val_neg, Int.cast_neg]
      rw [mul_neg_one, neg_mul, mul_neg]
    have hfs :
        (ofFn (fun r : Fin (k + 1) ↦ ((-ε : ℤˣ) : R) * (-1 : R) ^ (r : ℕ))).firstSign =
          SignType.sign ((-ε : ℤˣ) : R) := by
      rw [ofFn_succ, firstSign_cons_of_ne_zero]
      · simp
      · rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    rw [hshift, hfs, ih (-ε)]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [sign_neg (neg_one_lt_zero : (-1 : R) < 0), Nat.add_comm]

private lemma subseq_list_sublist {α : Type*} {l : List α} {k : ℕ}
    (f : Fin k → Fin l.length) (hf : StrictMono f) :
    ofFn (fun r : Fin k ↦ l[f r]) <+ l := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp
    | succ k => exact Fin.elim0 (f 0)
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases hf0 : (f 0 : ℕ) = 0
      · have hpos : ∀ r : Fin k, 0 < (f r.succ : ℕ) := fun r ↦ by
          have := hf (Fin.succ_pos r)
          change (f 0 : ℕ) < (f r.succ : ℕ) at this
          omega
        let f' : Fin k → Fin l.length := fun r ↦
          ⟨(f r.succ : ℕ) - 1, by
            have := (f r.succ).isLt
            have := hpos r
            simp only [length_cons] at *
            omega⟩
        have hf' : StrictMono f' := fun r s hrs ↦ by
          have := hf (Fin.succ_lt_succ_iff.mpr hrs)
          have hrp := hpos r
          change (f r.succ : ℕ) < (f s.succ : ℕ) at this
          change (f r.succ : ℕ) - 1 < (f s.succ : ℕ) - 1
          omega
        have hhead : (a :: l)[f 0] = a := by
          rw [Fin.getElem_fin]
          simp [hf0]
        have htail : ofFn (fun r : Fin k ↦ (a :: l)[f r.succ]) =
            ofFn (fun r : Fin k ↦ l[f' r]) := by
          refine ext_getElem (by simp) fun i hi _ ↦ ?_
          have hi' : i < k := by simpa using hi
          let r0 : Fin k := ⟨i, hi'⟩
          have hp := hpos r0
          have hsub : ((f' r0 : ℕ) + 1) = (f r0.succ : ℕ) := by
            change (f r0.succ : ℕ) - 1 + 1 = (f r0.succ : ℕ)
            omega
          simp only [List.getElem_ofFn, Fin.getElem_fin]
          calc
            (a :: l)[(f r0.succ : ℕ)]'(f r0.succ).isLt
                = (a :: l)[(f' r0 : ℕ) + 1]'(by
                    simp only [length_cons]; exact Nat.succ_lt_succ (f' r0).isLt) := by
                  congr 1; exact hsub.symm
            _ = l[(f' r0 : ℕ)]'(f' r0).isLt := getElem_cons_succ a l (f' r0) _
        rw [ofFn_succ, hhead, htail]
        exact (ih f' hf').cons_cons a
      · have hpos : ∀ r : Fin (k + 1), 0 < (f r : ℕ) := fun r ↦ by
          rcases eq_or_ne r 0 with rfl | hne
          · omega
          · have := hf (Fin.pos_of_ne_zero hne)
            change (f 0 : ℕ) < (f r : ℕ) at this
            omega
        let f' : Fin (k + 1) → Fin l.length := fun r ↦
          ⟨(f r : ℕ) - 1, by
            have := (f r).isLt
            have := hpos r
            simp only [length_cons] at *
            omega⟩
        have hf' : StrictMono f' := fun r s hrs ↦ by
          have := hf hrs
          have hrp := hpos r
          change (f r : ℕ) < (f s : ℕ) at this
          change (f r : ℕ) - 1 < (f s : ℕ) - 1
          omega
        have heq : ofFn (fun r : Fin (k + 1) ↦ (a :: l)[f r]) =
            ofFn (fun r : Fin (k + 1) ↦ l[f' r]) := by
          refine ext_getElem (by simp) fun i hi _ ↦ ?_
          have hi' : i < k + 1 := by simpa using hi
          let r0 : Fin (k + 1) := ⟨i, hi'⟩
          have hp := hpos r0
          have hsub : ((f' r0 : ℕ) + 1) = (f r0 : ℕ) := by
            change (f r0 : ℕ) - 1 + 1 = (f r0 : ℕ)
            omega
          simp only [List.getElem_ofFn, Fin.getElem_fin]
          calc
            (a :: l)[(f r0 : ℕ)]'(f r0).isLt
                = (a :: l)[(f' r0 : ℕ) + 1]'(by
                    simp only [length_cons]; exact Nat.succ_lt_succ (f' r0).isLt) := by
                  congr 1; exact hsub.symm
            _ = l[(f' r0 : ℕ)]'(f' r0).isLt := getElem_cons_succ a l (f' r0) _
        rw [heq]
        exact (ih f' hf').cons a

private lemma sublist_exists_strictMono {α : Type*} {u l : List α} (h : u <+ l) :
    ∃ f : Fin u.length → Fin l.length, StrictMono f ∧ ∀ r : Fin u.length, l[f r] = u[r] := by
  induction h with
  | slnil => exact ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | @cons u l a _ ih =>
    obtain ⟨f, hf, hval⟩ := ih
    exact ⟨fun r ↦ (f r).succ, fun r s hrs ↦ Fin.succ_lt_succ_iff.mpr (hf hrs),
      fun r ↦ by simpa using hval r⟩
  | @cons_cons u l a _ ih =>
    obtain ⟨f, hf, hval⟩ := ih
    refine ⟨Fin.cons 0 (fun r ↦ (f r).succ), ?_,
      fun r ↦ Fin.cases (by simp) (fun r' ↦ by simpa using hval r') r⟩
    intro r s hrs
    refine Fin.cases (fun s' ↦ Fin.cases (fun h ↦ by simp at h) (fun _ _ ↦ Fin.succ_pos _) s')
      (fun r' s' ↦ Fin.cases (fun h ↦ by simp at h)
        (fun t h ↦ Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp h))) s') r s hrs

private lemma strict_alt_sublist_of_k_le_signVariations {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {l : List R} {k : ℕ} (hk : k ≤ l.signVariations)
    (hl : ∃ a ∈ l, a ≠ 0) :
    ∃ (f : Fin (k + 1) → Fin l.length) (ε : ℤˣ),
      StrictMono f ∧ ∀ r : Fin (k + 1), 0 < (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r] := by
  let u := ((l.map SignType.sign).filter (fun x ↦ !decide (x = 0))).destutter (· ≠ ·)
  have hu_ne : u ≠ [] := by
    obtain ⟨a, ha, hne⟩ := hl
    have hmem : SignType.sign a ∈ (l.map SignType.sign).filter (fun x ↦ !decide (x = 0)) :=
      mem_filter.mpr ⟨mem_map.mpr ⟨a, ha, rfl⟩, by simpa [sign_eq_zero_iff] using hne⟩
    exact fun h0 ↦ ne_nil_of_mem hmem ((destutter_eq_nil (· ≠ ·)).mp h0)
  have hlen_u : k + 1 ≤ u.length := by
    have hpos : 0 < u.length := length_pos_of_ne_nil hu_ne
    have hsv : l.signVariations = u.length - 1 := rfl
    omega
  obtain ⟨g, hg, hgval⟩ := sublist_exists_strictMono
    ((destutter_sublist (fun a b : SignType ↦ a ≠ b) _).trans filter_sublist)
  let f : Fin (k + 1) → Fin l.length := fun r ↦
    ⟨(g ⟨r, Nat.lt_of_lt_of_le r.isLt hlen_u⟩ : ℕ),
      by simpa using (g ⟨r, Nat.lt_of_lt_of_le r.isLt hlen_u⟩).isLt⟩
  have hf : StrictMono f := fun r s hrs ↦ Fin.mk_lt_mk.mpr (hg (Fin.mk_lt_mk.mpr hrs))
  have hchain : u.IsChain (· ≠ ·) := isChain_destutter _ _
  have hu_nz : ∀ i (hi : i < u.length), u[i] ≠ 0 := fun i hi ↦ by
    have hm := (destutter_sublist (fun a b : SignType ↦ a ≠ b) _).mem (getElem_mem hi)
    rw [mem_filter] at hm; simpa using hm.2
  let ε : ℤˣ := if u[0]'(length_pos_of_ne_nil hu_ne) = 1 then 1 else -1
  have hu_alt : ∀ i (hi : i < u.length), u[i] = SignType.sign ((ε : R) * (-1 : R) ^ i) := by
    intro i hi
    induction i with
    | zero =>
      rw [pow_zero, mul_one]
      rcases h : u[0]'(length_pos_of_ne_nil hu_ne) with _ | _ | _
      · exact absurd h (hu_nz 0 _)
      · have hε : ε = -1 := by
          dsimp [ε]; rw [h]
          exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (by decide)
        rw [hε]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          sign_neg (neg_one_lt_zero : (-1 : R) < 0)]
        rfl
      · have hε : ε = 1 := by
          dsimp [ε]; rw [h]
          exact ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc
        rw [hε]
        simp only [Units.val_one, Int.cast_one, sign_one]
        rfl
    | succ i ih =>
      have hi' : i < u.length := Nat.lt_of_succ_lt hi
      have hne_adj : u[i] ≠ u[i + 1] := hchain.getElem i hi
      have hui1 : u[i + 1] ≠ 0 := hu_nz (i + 1) hi
      have hui : u[i] ≠ 0 := hu_nz i hi'
      have hflip : u[i + 1] = -u[i] := by
        revert hui hui1 hne_adj; cases u[i] <;> cases u[i + 1] <;> decide
      have hpow : (ε : R) * (-1 : R) ^ (i + 1) = -((ε : R) * (-1 : R) ^ i) := by
        rw [pow_succ, ← mul_assoc, mul_neg_one]
      rw [hflip, ih hi', hpow, sign_neg_eq]
  refine ⟨f, ε, hf, fun r ↦ ?_⟩
  have hr_u : (r : ℕ) < u.length := Nat.lt_of_lt_of_le r.isLt hlen_u
  have hsign_f : SignType.sign l[f r] = u[(r : ℕ)] := by
    have hgm := hgval ⟨r, hr_u⟩
    have hlmap : (l.map SignType.sign)[(g ⟨(r : ℕ), hr_u⟩ : ℕ)] = u[(r : ℕ)] := hgm
    rw [getElem_map] at hlmap
    simpa only [Fin.getElem_fin, f] using hlmap
  have hr_eq : u[(r : ℕ)] = SignType.sign ((ε : R) * (-1 : R) ^ (r : ℕ)) := hu_alt r hr_u
  rcases lt_trichotomy l[f r] 0 with hlt | heq | hgt
  · exact mul_pos_of_neg_of_neg (sign_eq_neg_one_iff.mp (by rw [← hr_eq, ← hsign_f, sign_neg hlt]))
      hlt
  · exact absurd (by rw [← hsign_f, heq, sign_zero]) (hu_nz r hr_u)
  · exact mul_pos (sign_eq_one_iff.mp (by rw [← hr_eq, ← hsign_f, sign_pos hgt])) hgt

/-- Alternating-subsequence characterization of `List.signVariations`: `k ≤ l.signVariations`
(for a nonzero list `l`) if and only if there exist strictly increasing indices
`f : Fin (k + 1) → Fin l.length` and `ε : ℤˣ` such that
`0 < (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r]` for all `r : Fin (k + 1)`. -/
theorem le_signVariations_iff_exists_strictMono {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {l : List R} {k : ℕ} (hl : ∃ a ∈ l, a ≠ 0) :
    k ≤ l.signVariations ↔
      ∃ (f : Fin (k + 1) → Fin l.length) (ε : ℤˣ),
        StrictMono f ∧ ∀ r : Fin (k + 1), 0 < (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r] := by
  constructor
  · exact fun hk ↦ strict_alt_sublist_of_k_le_signVariations hk hl
  · rintro ⟨f, ε, hf, hpos⟩
    have hsub : ofFn (fun r : Fin (k + 1) ↦ l[f r]) <+ l := subseq_list_sublist f hf
    have hcongr : (ofFn (fun r : Fin (k + 1) ↦ l[f r])).signVariations =
        (ofFn (fun r : Fin (k + 1) ↦ (ε : R) * (-1 : R) ^ (r : ℕ))).signVariations := by
      refine signVariations_congr (ext_getElem (by simp) fun i hi₁ _ ↦ ?_)
      simp only [getElem_map, List.getElem_ofFn]
      have hpi := hpos ⟨i, by simpa using hi₁⟩
      exact sign_eq_of_units_mul_pow_nonneg (fun h0 ↦ by simp [h0] at hpi) hpi.le
    rw [← signVariations_ofFn_alt (R := R) (k := k) ε, ← hcongr]
    exact hsub.signVariations_le

private lemma maxSignVariations_subseq_le {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {l : List R} {k : ℕ}
    (f : Fin (k + 1) → Fin l.length) (hf : StrictMono f) (ε : ℤˣ)
    (hnonneg : ∀ r : Fin (k + 1), 0 ≤ (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r]) :
    k ≤ l.maxSignVariations := by
  by_cases hl : ∀ a ∈ l, a = 0
  · rw [maxSignVariations_eq_length_of_forall_eq_zero hl]
    have hcard := Fintype.card_le_of_injective f hf.injective
    simp only [Fintype.card_fin] at hcard; omega
  · let s' : List SignType :=
      ofFn fun r : Fin (k + 1) ↦ SignType.sign ((ε : R) * (-1 : R) ^ (r : ℕ))
    have hsub : ofFn (fun r : Fin (k + 1) ↦ l[f r]) <+ l := subseq_list_sublist f hf
    have hs'_comp : (ofFn (fun r : Fin (k + 1) ↦ l[f r])).IsSignCompletion s' := by
      rw [isSignCompletion_def]
      refine ⟨by simp [s'], fun σ hσ ↦ ?_, fun i hi₁ _ hne ↦ ?_⟩
      · obtain ⟨r, _, rfl⟩ := getElem_of_mem hσ
        simp only [s', List.getElem_ofFn, ne_eq, sign_eq_zero_iff]
        rw [units_mul_pow_cast]
        rcases Int.units_eq_one_or ε with rfl | rfl <;> split_ifs <;> norm_num
      · simp only [s', List.getElem_ofFn] at hi₁ ⊢
        simp only [List.getElem_ofFn] at hne
        exact (sign_eq_of_units_mul_pow_nonneg hne (hnonneg ⟨i, by simpa using hi₁⟩)).symm
    have hs'_sv : s'.signVariations = k := by
      have hmap : s' =
          (ofFn fun r : Fin (k + 1) ↦ (ε : R) * (-1 : R) ^ (r : ℕ)).map SignType.sign := by
        rw [map_ofFn]; rfl
      rw [hmap, signVariations_map_sign, signVariations_ofFn_alt]
    exact (hs'_sv ▸ hs'_comp.signVariations_le_maxSignVariations).trans hsub.maxSignVariations_le

private lemma signType_cast_sign (σ : SignType) : SignType.sign (σ : ℤ) = σ := by
  cases σ <;> rfl

/-- Alternating-subsequence characterization of `List.maxSignVariations` when `k < l.length`:
`k ≤ l.maxSignVariations` iff there exist strictly increasing indices
`f : Fin (k + 1) → Fin l.length` and `ε : ℤˣ` with
`0 ≤ (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r]` for all `r : Fin (k + 1)`. -/
theorem le_maxSignVariations_iff_exists_strictMono {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {l : List R} {k : ℕ} (hk : k < l.length) :
    k ≤ l.maxSignVariations ↔
      ∃ (f : Fin (k + 1) → Fin l.length) (ε : ℤˣ),
        StrictMono f ∧ ∀ r : Fin (k + 1), 0 ≤ (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r] := by
  constructor
  · intro hle
    by_cases hl : ∀ a ∈ l, a = 0
    · refine ⟨fun r ↦ ⟨r, Nat.lt_of_lt_of_le r.isLt hk⟩, 1, fun _ _ h ↦ h, fun r ↦ ?_⟩
      simp [hl _ (getElem_mem _)]
    · push Not at hl
      obtain ⟨s, hs, heq⟩ := exists_isSignCompletion_signVariations_eq_maxSignVariations hl
      let sZ : List ℤ := s.map (fun σ : SignType ↦ (σ : ℤ))
      have hsZ_sv : sZ.signVariations = s.signVariations :=
        signVariations_map (f := fun σ : SignType ↦ (σ : ℤ))
          (fun σ ↦ by rw [signType_cast_sign]; cases σ <;> rfl) s
      have hsZ_nz : ∃ z ∈ sZ, z ≠ 0 := by
        obtain ⟨a, ha, _⟩ := hl
        have hpos : 0 < s.length := hs.length_eq ▸ length_pos_of_mem ha
        refine ⟨(s[0] : ℤ), mem_map_of_mem (getElem_mem hpos), fun hz ↦ ?_⟩
        have h0 : SignType.sign (s[0] : ℤ) = 0 := by rw [hz, sign_zero]
        rw [signType_cast_sign] at h0
        exact hs.ne_zero (getElem_mem hpos) h0
      have hk_sZ : k ≤ sZ.signVariations := by rw [hsZ_sv, heq]; exact hle
      obtain ⟨f, ε, hf, hpos⟩ :=
        (le_signVariations_iff_exists_strictMono (R := ℤ) hsZ_nz).mp hk_sZ
      let f' : Fin (k + 1) → Fin l.length := fun r ↦
        ⟨(f r : ℕ), by have := (f r).isLt; simpa [sZ, hs.length_eq] using this⟩
      refine ⟨f', ε, hf, fun r ↦ ?_⟩
      have hsr := hpos r
      by_cases h0 : l[f' r] = 0
      · simp [h0]
      · have hs_eq : s[(f r : ℕ)]'(by have := (f r).isLt; simpa [sZ] using this) =
            SignType.sign l[f' r] := hs.sign_eq (f' r) (f' r).isLt h0
        have hnzZ : sZ[f r] ≠ 0 := fun hz ↦ by simp [hz] at hsr
        have h1 := sign_eq_of_units_mul_pow_nonneg hnzZ hsr.le
        have h2 : SignType.sign sZ[f r] = SignType.sign l[f' r] := by
          change SignType.sign (sZ[(f r : ℕ)]'(f r).isLt) = SignType.sign l[f' r]
          simp only [sZ, getElem_map, hs_eq, signType_cast_sign]
        have hsignZ : SignType.sign ((ε : ℤ) * (-1 : ℤ) ^ (r : ℕ)) = SignType.sign l[f' r] :=
          h1.symm.trans h2
        have hsignR : SignType.sign ((ε : R) * (-1 : R) ^ (r : ℕ)) = SignType.sign l[f' r] := by
          have hR := signType_sign_units_mul_neg_one_pow (R := R) ε r
          have hZ := signType_sign_units_mul_neg_one_pow (R := ℤ) ε r
          have hm1R : SignType.sign (ε : R) = SignType.sign (ε : ℤ) := by
            rcases Int.units_eq_one_or ε with rfl | rfl <;>
              simp [sign_neg (neg_one_lt_zero : (-1 : R) < 0),
                sign_neg (neg_one_lt_zero : (-1 : ℤ) < 0)]
          rw [hR, hm1R]
          simpa using hZ.symm.trans hsignZ
        rcases lt_trichotomy l[f' r] 0 with hlt | heq0 | hgt
        · rw [sign_neg hlt, sign_eq_neg_one_iff] at hsignR
          exact mul_nonneg_of_nonpos_of_nonpos hsignR.le hlt.le
        · exact absurd heq0 h0
        · rw [sign_pos hgt, sign_eq_one_iff] at hsignR
          exact mul_nonneg hsignR.le hgt.le
  · rintro ⟨f, ε, hf, hnonneg⟩
    exact maxSignVariations_subseq_le f hf ε hnonneg

/-- Alternating-subsequence characterization of `List.maxSignVariations` for any nonzero list `l`
(where `k ≤ l.maxSignVariations` automatically implies `k < l.length`). -/
theorem le_maxSignVariations_iff_exists_strictMono_of_exists_ne_zero {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] {l : List R} {k : ℕ} (hl : ∃ a ∈ l, a ≠ 0) :
    k ≤ l.maxSignVariations ↔
      ∃ (f : Fin (k + 1) → Fin l.length) (ε : ℤˣ),
        StrictMono f ∧ ∀ r : Fin (k + 1), 0 ≤ (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r] := by
  constructor
  · intro hle
    have hpred := maxSignVariations_le_pred_length_of_exists_ne_zero hl
    obtain ⟨a, ha, _⟩ := hl
    have hpos : 0 < l.length := length_pos_of_mem ha
    exact (le_maxSignVariations_iff_exists_strictMono (by omega)).mp hle
  · rintro ⟨f, ε, hf, hnonneg⟩
    exact maxSignVariations_subseq_le f hf ε hnonneg

private lemma signVariations_take_add_drop_le {s : List SignType} (hs : ∀ σ ∈ s, σ ≠ 0)
    (i : ℕ) (hi : i < s.length) :
    (s.take (i + 1)).signVariations + (s.drop i).signVariations ≤ s.signVariations := by
  have hsplit : s.take i ++ s[i] :: s.drop (i + 1) = s := by
    rw [cons_getElem_drop_succ, take_append_drop]
  have h1 : (s.take (i + 1)).signVariations = (s.take i ++ [s[i]]).signVariations := by
    rw [take_add_one]; simp [hi]
  have h2 : (s.drop i).signVariations = (s[i] :: s.drop (i + 1)).signVariations := by
    rw [drop_eq_getElem_cons hi]
  rw [h1, h2, ← signVariations_append_cons_of_ne_zero _ _ (hs s[i] (getElem_mem hi)), hsplit]

private lemma head_eq_of_signVariations_take_eq_zero {s : List SignType} (hs : ∀ σ ∈ s, σ ≠ 0)
    (i : ℕ) (hi : i < s.length) (h0 : (s.take (i + 1)).signVariations = 0) :
    s[0]'(Nat.zero_lt_of_lt hi) = s[i]'hi := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    rcases i with _ | i
    · rfl
    · cases s with
      | nil => simp at hi
      | cons b s' =>
        have hi' : i < (b :: s').length := Nat.lt_of_succ_lt_succ hi
        have hs' : ∀ σ ∈ b :: s', σ ≠ 0 := fun σ hσ ↦ hs σ (mem_cons_of_mem a hσ)
        have ha : a ≠ 0 := hs a mem_cons_self
        have hb : b ≠ 0 := hs b (mem_cons_of_mem a mem_cons_self)
        have htake_head : ((b :: s').take (i + 1)).firstSign = SignType.sign b := by
          rw [take_succ_cons, firstSign_cons_of_ne_zero _ hb]
        rw [take_succ_cons, signVariations_cons, htake_head] at h0
        have htake0 : ((b :: s').take (i + 1)).signVariations = 0 := by omega
        have hab : a = b := by
          by_cases hmul : SignType.sign a * SignType.sign b = -1
          · simp [hmul] at h0
          · revert ha hb hmul; cases a <;> cases b <;> decide
        simpa [hab] using ih hs' i hi' htake0

private lemma signVariations_drop_add_endpoints_sublist {s : List SignType} (hs : ∀ σ ∈ s, σ ≠ 0)
    {k : ℕ} (f : Fin (k + 1) → Fin s.length) (hf : StrictMono f)
    (hstep : ∀ r : Fin k, s[f r.castSucc] ≠ s[f r.succ]) :
    (s.take ((f 0 : ℕ) + 1)).signVariations + k +
        (s.drop (f ⟨k, Nat.lt_succ_self k⟩)).signVariations ≤
      s.signVariations := by
  induction k generalizing s with
  | zero =>
    simp only [add_zero]
    exact signVariations_take_add_drop_le hs (f 0) (f 0).isLt
  | succ k ih =>
    have hsplit := signVariations_take_add_drop_le hs (f 1) (f 1).isLt
    have h1_lt : (f 1 : ℕ) < s.length := (f 1).isLt
    have h0_lt : (f 0 : ℕ) < (f 1 : ℕ) := hf (by simp)
    let t := s.take ((f 1 : ℕ) + 1)
    have ht_len : t.length = (f 1 : ℕ) + 1 := length_take_of_le (by omega)
    have ht_nz : ∀ σ ∈ t, σ ≠ 0 := fun σ hσ ↦ hs σ (mem_of_mem_take hσ)
    have h_take_split := signVariations_take_add_drop_le ht_nz (f 0) (by omega)
    have htake0 : t.take ((f 0 : ℕ) + 1) = s.take ((f 0 : ℕ) + 1) := by
      rw [take_take]; congr 1; omega
    have hdrop_pos : 1 ≤ (t.drop (f 0)).signVariations := by
      have hlen_d : (t.drop (f 0)).length = (f 1 : ℕ) - (f 0 : ℕ) + 1 := by
        simp [length_drop, ht_len]; omega
      have h0d : 0 < (t.drop (f 0)).length := by omega
      have hld : (t.drop (f 0)).length - 1 < (t.drop (f 0)).length := by omega
      have hhead : (t.drop (f 0))[0]'h0d = s[f 0] := by simp [t, getElem_drop, getElem_take]
      have hlast : (t.drop (f 0))[(t.drop (f 0)).length - 1]'hld = s[f 1] := by
        rw [getElem_drop]
        have hi_eq : (f 0 : ℕ) + ((t.drop (f 0)).length - 1) = (f 1 : ℕ) := by omega
        simp only [hi_eq, t, getElem_take]
        rfl
      by_contra h0
      have hz : (t.drop (f 0)).signVariations = 0 := by omega
      have hall_eq := head_eq_of_signVariations_take_eq_zero
        (fun σ hσ ↦ ht_nz σ (mem_of_mem_drop hσ)) ((t.drop (f 0)).length - 1) hld (by
          have hsub_t : (t.drop (f 0)).take (((t.drop (f 0)).length - 1) + 1) <+ t.drop (f 0) :=
            take_sublist _ _
          have := hsub_t.signVariations_le
          omega)
      rw [hhead, hlast] at hall_eq
      exact hstep 0 hall_eq
    let u := s.drop (f 1)
    have hu_nz : ∀ σ ∈ u, σ ≠ 0 := fun σ hσ ↦ hs σ (mem_of_mem_drop hσ)
    have hu_len : u.length = s.length - (f 1 : ℕ) := length_drop
    have hge1 : ∀ r : Fin (k + 1), (f 1 : ℕ) ≤ (f r.succ : ℕ) := fun r ↦ by
      have : (1 : Fin (k + 2)) ≤ r.succ := Fin.succ_le_succ_iff.mpr (Fin.zero_le r)
      exact hf.monotone this
    let f' : Fin (k + 1) → Fin u.length := fun r ↦
      ⟨(f r.succ : ℕ) - (f 1 : ℕ), by have := hge1 r; have := (f r.succ).isLt; omega⟩
    have hf' : StrictMono f' := fun r s' hrs ↦ by
      have h1 := hge1 r
      have := hf (Fin.succ_lt_succ_iff.mpr hrs)
      change (f r.succ : ℕ) - (f 1 : ℕ) < (f s'.succ : ℕ) - (f 1 : ℕ); omega
    have hget_u : ∀ r : Fin (k + 1), u[f' r] = s[f r.succ] := fun r ↦ by
      have h1 := hge1 r
      simp [u, f', getElem_drop, Nat.add_sub_of_le h1]
    have ih' := ih hu_nz f' hf'
      (fun r ↦ by rw [hget_u r.castSucc, hget_u r.succ]; exact hstep r.succ)
    have htake_u0 : (u.take ((f' 0 : ℕ) + 1)).signVariations = 0 := by
      have hf0' : (f' 0 : ℕ) = 0 := by simp [f']
      have hle := signVariations_le_pred_length (u.take 1)
      have h1 : (u.take 1).length ≤ 1 := by simp
      rw [hf0', zero_add]; omega
    have hdrop_u : u.drop (f' ⟨k, Nat.lt_succ_self k⟩) =
        s.drop (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) := by
      rw [drop_drop]; congr 1
      have hge := hge1 ⟨k, Nat.lt_succ_self k⟩
      change (f 1 : ℕ) + ((f (Fin.succ ⟨k, Nat.lt_succ_self k⟩) : ℕ) - (f 1 : ℕ)) =
        (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : ℕ)
      exact Nat.add_sub_of_le hge
    rw [htake0] at h_take_split
    rw [htake_u0, zero_add, hdrop_u] at ih'
    have hs1 : (s.take ((f 1 : ℕ) + 1)).signVariations = t.signVariations := rfl
    have hs2 : (s.drop (f 1)).signVariations = u.signVariations := rfl
    omega

private lemma firstMaxSign_of_maxSignVariations_eq {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {l : List R} {k : ℕ} (hl : ∃ a ∈ l, a ≠ 0)
    (hmax : l.maxSignVariations = k)
    (f : Fin (k + 1) → Fin l.length) (hf : StrictMono f) (ε : ℤˣ)
    (hnonneg : ∀ r : Fin (k + 1), 0 ≤ (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r]) :
    l.firstMaxSign = SignType.sign (ε : R) := by
  classical
  let s : List SignType := ofFn fun i : Fin l.length ↦
    if l[i] ≠ 0 then SignType.sign l[i]
    else if h : ∃ r : Fin (k + 1), f r = i then
      SignType.sign ((ε : R) * (-1 : R) ^ ((Classical.choose h : Fin (k + 1)) : ℕ))
    else 1
  have hslen : s.length = l.length := length_ofFn
  have hcomp : l.IsSignCompletion s := by
    rw [isSignCompletion_def]
    refine ⟨hslen, fun σ hσ ↦ ?_, fun i hi₁ _ hne ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := getElem_of_mem hσ
      simp only [s, List.getElem_ofFn]
      split_ifs with hl0 h
      · simpa [sign_eq_zero_iff] using hl0
      · rw [signType_sign_units_mul_neg_one_pow]
        rcases Int.units_eq_one_or ε with rfl | rfl <;> split_ifs <;>
          simp [sign_neg (neg_one_lt_zero : (-1 : R) < 0)]
      · decide
    · simp [s, hne]
  let fs : Fin (k + 1) → Fin s.length := fun r ↦ ⟨(f r : ℕ), by rw [hslen]; exact (f r).isLt⟩
  have hs_at : ∀ r : Fin (k + 1),
      s[fs r] = SignType.sign ((ε : R) * (-1 : R) ^ (r : ℕ)) := fun r ↦ by
    have hidx : s[fs r] = s[(f r : ℕ)]'(by rw [hslen]; exact (f r).isLt) := rfl
    rw [hidx]
    simp only [s, List.getElem_ofFn]
    split_ifs with hl0 h
    · exact sign_eq_of_units_mul_pow_nonneg hl0 (hnonneg r)
    · rw [hf.injective (Classical.choose_spec h)]
    · exact absurd ⟨r, rfl⟩ h
  have hstep : ∀ r : Fin k, s[fs r.castSucc] ≠ s[fs r.succ] := fun r ↦ by
    rw [hs_at r.castSucc, hs_at r.succ, signType_sign_units_mul_neg_one_pow,
      signType_sign_units_mul_neg_one_pow]
    have hmod1 : (r.castSucc : ℕ) % 2 = (r : ℕ) % 2 := rfl
    have hmod2 : (r.succ : ℕ) % 2 = ((r : ℕ) + 1) % 2 := rfl
    rw [hmod1, hmod2]
    by_cases hp : (r : ℕ) % 2 = 0
    · have hp1 : ((r : ℕ) + 1) % 2 ≠ 0 := by omega
      simp only [hp, ↓reduceIte, hp1]
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        simp [sign_neg (neg_one_lt_zero : (-1 : R) < 0)]
    · have hp1 : ((r : ℕ) + 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, hp1]
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        simp [sign_neg (neg_one_lt_zero : (-1 : R) < 0)]
  have hbound := signVariations_drop_add_endpoints_sublist (fun σ hσ ↦ hcomp.ne_zero hσ) fs
    (fun _ _ h ↦ hf h) hstep
  have hs_le : s.signVariations ≤ k := hmax ▸ hcomp.signVariations_le_maxSignVariations
  have hs_eq : s.signVariations = l.maxSignVariations := by omega
  have htake0 : (s.take ((fs 0 : ℕ) + 1)).signVariations = 0 := by omega
  have h0s : 0 < s.length := hslen ▸ Fin.pos (f 0)
  have hhead_eq := head_eq_of_signVariations_take_eq_zero
    (fun σ hσ ↦ hcomp.ne_zero hσ) (fs 0) (fs 0).isLt htake0
  have hhead_max := hcomp.headOption_eq_firstMaxSign hl hs_eq
  have h0 : s.head? = some (s[0]'h0s) := by rw [head?_eq_getElem?, List.getElem?_eq_getElem h0s]
  have hl_first : l.firstMaxSign = s[0]'h0s := Option.some.inj (hhead_max.symm.trans h0)
  have hfs0 : s[(fs 0 : ℕ)]'(fs 0).isLt = s[fs 0] := rfl
  rw [hl_first, hhead_eq, hfs0, hs_at 0, Fin.val_zero, pow_zero, mul_one]

/-- **Endpoint sign rigidity**: if `l` is nonzero, `l.maxSignVariations = k`, and
`f : Fin (k + 1) → Fin l.length` is a strictly increasing alternating subsequence with parameter
`ε : ℤˣ` satisfying `0 ≤ (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r]` for all `r`, then necessarily
`l.firstMaxSign = SignType.sign (ε : R)` and
`l.lastMaxSign = SignType.sign ((ε : R) * (-1 : R) ^ k)`. -/
theorem firstMaxSign_and_lastMaxSign_of_maxSignVariations_eq {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {l : List R} {k : ℕ} (hl : ∃ a ∈ l, a ≠ 0)
    (hmax : l.maxSignVariations = k)
    (f : Fin (k + 1) → Fin l.length) (hf : StrictMono f) (ε : ℤˣ)
    (hnonneg : ∀ r : Fin (k + 1), 0 ≤ (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r]) :
    l.firstMaxSign = SignType.sign (ε : R) ∧
      l.lastMaxSign = SignType.sign ((ε : R) * (-1 : R) ^ k) := by
  refine ⟨firstMaxSign_of_maxSignVariations_eq hl hmax f hf ε hnonneg, ?_⟩
  let f' : Fin (k + 1) → Fin l.reverse.length := fun r ↦
    ⟨l.length - 1 - (f ⟨k - (r : ℕ), by omega⟩ : ℕ),
      by rw [length_reverse]; have := (f ⟨k - (r : ℕ), by omega⟩).isLt; omega⟩
  have hf' : StrictMono f' := fun r s hrs ↦ by
    have hlt : (⟨k - (s : ℕ), by omega⟩ : Fin (k + 1)) < ⟨k - (r : ℕ), by omega⟩ := by
      simp [Fin.lt_def]; omega
    have hflt : (f ⟨k - (s : ℕ), by omega⟩ : ℕ) < (f ⟨k - (r : ℕ), by omega⟩ : ℕ) := hf hlt
    have hrl := (f ⟨k - (r : ℕ), by omega⟩).isLt
    change l.length - 1 - (f ⟨k - (r : ℕ), by omega⟩ : ℕ) <
      l.length - 1 - (f ⟨k - (s : ℕ), by omega⟩ : ℕ)
    omega
  let ε' : ℤˣ := if k % 2 = 0 then ε else -ε
  have hnonneg' : ∀ r : Fin (k + 1),
      0 ≤ (ε' : R) * (-1 : R) ^ (r : ℕ) * l.reverse[f' r] := fun r ↦ by
    have hr := hnonneg ⟨k - (r : ℕ), by omega⟩
    have hidx : l.reverse[f' r] = l[f ⟨k - (r : ℕ), by omega⟩] := by
      change l.reverse[(f' r : ℕ)]'(f' r).isLt = l[(f ⟨k - (r : ℕ), by omega⟩ : ℕ)]'_
      rw [getElem_reverse]; congr 1
      have hlt := (f ⟨k - (r : ℕ), by omega⟩).isLt
      change l.length - 1 - (l.length - 1 - (f ⟨k - (r : ℕ), by omega⟩ : ℕ)) = _
      omega
    have hcoef : (ε' : R) * (-1 : R) ^ (r : ℕ) = (ε : R) * (-1 : R) ^ (k - (r : ℕ)) := by
      rw [units_mul_pow_cast, units_mul_pow_cast]
      by_cases hk : k % 2 = 0 <;> by_cases hr2 : (r : ℕ) % 2 = 0
      · have : (k - (r : ℕ)) % 2 = 0 := by omega
        simp [ε', hk, hr2, this]
      · have : ¬ (k - (r : ℕ)) % 2 = 0 := by omega
        simp [ε', hk, hr2, this]
      · have : ¬ (k - (r : ℕ)) % 2 = 0 := by omega
        simp [ε', hk, hr2, this]
      · have : (k - (r : ℕ)) % 2 = 0 := by omega
        simp [ε', hk, hr2, this]
    rw [hidx, hcoef]; exact hr
  rw [← firstMaxSign_reverse]
  have hrev := firstMaxSign_of_maxSignVariations_eq (by simpa using hl)
    (by simpa using hmax) f' hf' ε' hnonneg'
  rw [hrev, signType_sign_units_mul_neg_one_pow]
  by_cases hk : k % 2 = 0 <;> simp [ε', hk, sign_neg_eq]

/-- For a nonzero list `l` with `l.maxSignVariations = k` admitting an alternating subsequence of
length `k + 1` with sign `ε : ℤˣ`, `0 < (ε : R) ↔ l.firstMaxSign = 1`. -/
theorem pos_iff_firstMaxSign_eq_one_of_maxSignVariations_eq {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {l : List R} {k : ℕ} (hl : ∃ a ∈ l, a ≠ 0)
    (hmax : l.maxSignVariations = k)
    (f : Fin (k + 1) → Fin l.length) (hf : StrictMono f) (ε : ℤˣ)
    (hnonneg : ∀ r : Fin (k + 1), 0 ≤ (ε : R) * (-1 : R) ^ (r : ℕ) * l[f r]) :
    (0 : R) < ε ↔ l.firstMaxSign = 1 := by
  have hfl := (firstMaxSign_and_lastMaxSign_of_maxSignVariations_eq hl hmax f hf ε hnonneg).1
  rw [hfl, sign_eq_one_iff]

end AlternatingSubsequences

/-! ### 7. Limit semicontinuity on `Fin n → ℝ` -/

section LimitSemicontinuity

private lemma ofFn_altNeg_vec {n : ℕ} (v : Fin n → ℝ) :
    (ofFn v).altNeg = ofFn fun i : Fin n ↦ if (i : ℕ) % 2 = 0 then v i else -v i := by
  refine ext_getElem (by simp) fun i _ _ ↦ ?_
  simp only [getElem_altNeg, List.getElem_ofFn]

/-- **Lower semicontinuity of `signVariations`**: if `x p → x₀` along a filter `F`, then
eventually `(List.ofFn x₀).signVariations ≤ (List.ofFn (x p)).signVariations`. -/
theorem eventually_signVariations_le_of_tendsto {α : Type*} {F : Filter α} {n : ℕ}
    {x : α → Fin n → ℝ} {x₀ : Fin n → ℝ} (hx : Filter.Tendsto x F (nhds x₀)) :
    ∀ᶠ p in F, (ofFn x₀).signVariations ≤ (ofFn (x p)).signVariations := by
  have hcomp : ∀ i : Fin n, ∀ᶠ p in F,
      x₀ i ≠ 0 → SignType.sign (x p i) = SignType.sign (x₀ i) := fun i ↦ by
    by_cases hi : x₀ i = 0
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hi h
    · have hxi : Filter.Tendsto (fun p ↦ x p i) F (nhds (x₀ i)) :=
        (tendsto_pi_nhds.mp hx) i
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · filter_upwards [hxi (gt_mem_nhds hlt)] with p hp _
        rw [sign_neg hp, sign_neg hlt]
      · filter_upwards [hxi (lt_mem_nhds hgt)] with p hp _
        rw [sign_pos hp, sign_pos hgt]
  rw [← Filter.eventually_all] at hcomp
  filter_upwards [hcomp] with p hp
  refine signVariations_le_of_forall_ne_zero_sign_eq (by simp) fun i hi hne ↦ ?_
  simp only [List.getElem_ofFn] at hne ⊢
  exact hp ⟨i, by simpa using hi⟩ hne

/-- `Filter.liminf` formulation of lower semicontinuity of `signVariations` on `Fin n → ℝ`. -/
theorem signVariations_le_liminf_of_tendsto {α : Type*} {F : Filter α} [F.NeBot] {n : ℕ}
    {x : α → Fin n → ℝ} {x₀ : Fin n → ℝ} (hx : Filter.Tendsto x F (nhds x₀)) :
    (ofFn x₀).signVariations ≤ Filter.liminf (fun p ↦ (ofFn (x p)).signVariations) F := by
  refine Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_eventually_le F
      (Filter.Eventually.of_forall fun p ↦ by
        simpa using signVariations_le_pred_length (ofFn (x p))))
    (eventually_signVariations_le_of_tendsto hx)

/-- **Upper semicontinuity of `maxSignVariations`**: if `x p → x₀` along `F` and `x₀ ≠ 0`, then
eventually `(List.ofFn (x p)).maxSignVariations ≤ (List.ofFn x₀).maxSignVariations`. -/
theorem eventually_maxSignVariations_le_of_tendsto {α : Type*} {F : Filter α} {n : ℕ}
    {x : α → Fin n → ℝ} {x₀ : Fin n → ℝ} (hx : Filter.Tendsto x F (nhds x₀)) (hx₀ : x₀ ≠ 0) :
    ∀ᶠ p in F, (ofFn (x p)).maxSignVariations ≤ (ofFn x₀).maxSignVariations := by
  have hne : ∃ i : Fin n, x₀ i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx₀ (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  have hi_ev : ∀ᶠ p in F, x p i₀ ≠ 0 := by
    have hxi : Filter.Tendsto (fun p ↦ x p i₀) F (nhds (x₀ i₀)) := (tendsto_pi_nhds.mp hx) i₀
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · filter_upwards [hxi (gt_mem_nhds hlt)] with p hp using ne_of_lt hp
    · filter_upwards [hxi (lt_mem_nhds hgt)] with p hp using ne_of_gt hp
  let y : α → Fin n → ℝ := fun p i ↦ if (i : ℕ) % 2 = 0 then x p i else -x p i
  let y₀ : Fin n → ℝ := fun i ↦ if (i : ℕ) % 2 = 0 then x₀ i else -x₀ i
  have hy : Filter.Tendsto y F (nhds y₀) := by
    rw [tendsto_pi_nhds]; intro i
    by_cases hp : (i : ℕ) % 2 = 0
    · simpa [y, y₀, hp] using (tendsto_pi_nhds.mp hx) i
    · simpa [y, y₀, hp] using ((tendsto_pi_nhds.mp hx) i).neg
  have hsv := eventually_signVariations_le_of_tendsto hy
  filter_upwards [hi_ev, hsv] with p hp_ne hp_sv
  have hl0 : ∃ a ∈ ofFn x₀, a ≠ 0 := ⟨x₀ i₀, by simp, hi₀⟩
  have hlp : ∃ a ∈ ofFn (x p), a ≠ 0 := ⟨x p i₀, by simp, hp_ne⟩
  have h1 := maxSignVariations_add_signVariations_altNeg hl0
  have h2 := maxSignVariations_add_signVariations_altNeg hlp
  rw [ofFn_altNeg_vec x₀] at h1
  rw [ofFn_altNeg_vec (x p)] at h2
  simp only [length_ofFn] at h1 h2
  have h1' : (ofFn x₀).maxSignVariations + (ofFn y₀).signVariations = n - 1 := h1
  have h2' : (ofFn (x p)).maxSignVariations + (ofFn (y p)).signVariations = n - 1 := h2
  omega

/-- `Filter.limsup` formulation of upper semicontinuity of `maxSignVariations` on `Fin n → ℝ`. -/
theorem limsup_maxSignVariations_le_of_tendsto {α : Type*} {F : Filter α} [F.NeBot] {n : ℕ}
    {x : α → Fin n → ℝ} {x₀ : Fin n → ℝ} (hx : Filter.Tendsto x F (nhds x₀)) (hx₀ : x₀ ≠ 0) :
    Filter.limsup (fun p ↦ (ofFn (x p)).maxSignVariations) F ≤ (ofFn x₀).maxSignVariations := by
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le F (fun p ↦ Nat.zero_le _))
    (eventually_maxSignVariations_le_of_tendsto hx hx₀)

end LimitSemicontinuity

/-! ### 8. Concrete separation and limit witnesses -/

section Examples

/-- Witness separating `S⁻` and `S⁺`: `[1, 0, 1]` has `signVariations = 0` and
`maxSignVariations = 2`. -/
theorem exists_list_signVariations_lt_maxSignVariations :
    ∃ l : List ℝ, l.signVariations = 0 ∧ l.maxSignVariations = 2 := by
  refine ⟨[1, 0, 1], ?_, ?_⟩
  · rw [signVariations_cons_zero_cons,
      signVariations_cons_cons_of_ne_zero _ one_ne_zero one_ne_zero, signVariations_singleton]
    simp
  · rw [maxSignVariations_cons_of_ne_zero _ one_ne_zero, maxSignVariations_zero_cons,
      maxSignVariations_singleton_of_ne_zero one_ne_zero, firstMaxSign_zero_cons,
      firstMaxSign_singleton, sign_one]
    decide

/-- Witness showing `S⁺(l) = S⁻(l)` can hold even when `l` contains an interior zero entry,
while still forcing nonzero endpoints and `firstMaxSign = firstSign`. -/
theorem exists_list_zero_mem_maxSignVariations_eq_signVariations :
    ∃ l : List ℝ, (0 : ℝ) ∈ l ∧ l.maxSignVariations = l.signVariations ∧
      l.signVariations = 1 := by
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hsv : ([1, 0, -1] : List ℝ).signVariations = 1 := by
    rw [signVariations_cons_zero_cons, signVariations_cons_cons_of_ne_zero _ one_ne_zero hm1,
      signVariations_singleton, sign_one, sign_neg (neg_one_lt_zero : (-1 : ℝ) < 0)]
    decide
  refine ⟨[1, 0, -1], by simp, ?_, hsv⟩
  rw [hsv, maxSignVariations_cons_of_ne_zero _ one_ne_zero, maxSignVariations_zero_cons,
    maxSignVariations_singleton_of_ne_zero hm1, firstMaxSign_zero_cons, firstMaxSign_singleton,
    sign_one, sign_neg (neg_one_lt_zero : (-1 : ℝ) < 0)]
  decide

/-- Witness demonstrating strict jumps in `S⁻` and `S⁺` under convergence
`[1, 1/(k+1), 1] → [1, 0, 1]`. -/
theorem exists_tendsto_signVariations_and_maxSignVariations_strict :
    ∃ (x : ℕ → Fin 3 → ℝ) (x₀ : Fin 3 → ℝ),
      x₀ ≠ 0 ∧ Filter.Tendsto x Filter.atTop (nhds x₀) ∧
        (ofFn x₀).signVariations = 0 ∧ (ofFn x₀).maxSignVariations = 2 ∧
        (∀ k : ℕ, (ofFn (x k)).signVariations = 0 ∧ (ofFn (x k)).maxSignVariations = 0) := by
  let x : ℕ → Fin 3 → ℝ := fun k ↦ ![1, 1 / ((k : ℝ) + 1), 1]
  let x₀ : Fin 3 → ℝ := ![1, 0, 1]
  have hx₀_eq : ofFn x₀ = [(1 : ℝ), 0, 1] := by
    simp [x₀, ofFn_succ]
  refine ⟨x, x₀, ?_, ?_, ?_, ?_, fun k ↦ ?_⟩
  · intro h0
    have := congr_fun h0 0
    simp [x₀] at this
  · rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [x, x₀]
    · simpa [x, x₀] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · simp [x, x₀]
  · rw [hx₀_eq, signVariations_cons_zero_cons,
      signVariations_cons_cons_of_ne_zero _ one_ne_zero one_ne_zero, signVariations_singleton]
    simp
  · rw [hx₀_eq, maxSignVariations_cons_of_ne_zero _ one_ne_zero, maxSignVariations_zero_cons,
      maxSignVariations_singleton_of_ne_zero one_ne_zero, firstMaxSign_zero_cons,
      firstMaxSign_singleton, sign_one]
    decide
  · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hxk_eq : ofFn (x k) = [(1 : ℝ), 1 / ((k : ℝ) + 1), 1] := by
      simp [x, ofFn_succ]
    refine ⟨?_, ?_⟩
    · rw [hxk_eq, signVariations_cons_cons_of_ne_zero _ one_ne_zero hpos.ne',
        signVariations_cons_cons_of_ne_zero _ hpos.ne' one_ne_zero, signVariations_singleton,
        sign_pos hpos, sign_one]
      decide
    · rw [hxk_eq, maxSignVariations_cons_of_ne_zero _ one_ne_zero,
        maxSignVariations_cons_of_ne_zero _ hpos.ne',
        maxSignVariations_singleton_of_ne_zero one_ne_zero,
        firstMaxSign_cons_of_ne_zero _ hpos.ne', firstMaxSign_singleton, sign_pos hpos, sign_one]
      decide

end Examples

end List
