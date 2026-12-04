module

public import PaperLib.NumberTheory.ContinuedFractions.BoundedPartialQuotients.PressureCutset

import Mathlib.Data.Nat.Log

/-!
# Stopping-Time Cutsets and Hensley's Dyadic Counting Theorem for Bounded Continuants

This module develops the stopping-time cutset `stoppingWords A R` (`𝒮_R`) of `A`-admissible
continued-fraction words whose continuant denominator first crosses a threshold `R > 1`, and
applies the prefix-free cutset bounds from
`PaperLib.NumberTheory.ContinuedFractions.BoundedPartialQuotients.PressureCutset` together with an
elementary Fibonacci-padding injection `w ↦ w ++ (1)^k ++ [2]` to establish Hensley's dyadic and
cumulative counting bounds for bounded-partial-quotient rational denominators with explicit
constants:

- `stoppingWords A R` (`𝒮_R`), its membership characterization `mem_stoppingWords_iff`,
  prefix-freeness `isPrefixFreeWords_stoppingWords`, completeness `isCompleteWords_stoppingWords`,
  denominator bounds `R ≤ q(w) < (A + 1) R` (`wordDen_stoppingWords_bounds`), cardinality bounds
  `2^{-2 δ_A} R^{2 δ_A} ≤ |𝒮_R| ≤ (4 (A + 1))^{2 δ_A} R^{2 δ_A}` (`stoppingWords_card_bounds`),
  and geometric covering and interior disjointness properties
  (`boundedCFSetInf_subset_biUnion_stoppingWords`, `disjoint_cfBranch_Ioo_of_not_isPrefix`,
  `pairwiseDisjoint_stoppingWords_Ioo`).
- Hensley's dyadic counting bounds (`sum_card_boundedCFRationals_dyadic_le`,
  `le_sum_card_boundedCFRationals_dyadic`) for `∑_{T ≤ q < 2T} |M_A(q)|`.
- Hensley's cumulative counting bounds (`sum_card_boundedCFRationals_le`,
  `le_sum_card_boundedCFRationals`) for `∑_{1 ≤ q < X} |M_A(q)|`.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.GenContFract.stoppingWords`, `PaperLib.GenContFract.stoppingWords_def`,
  `PaperLib.GenContFract.mem_stoppingWords_iff`,
  `PaperLib.GenContFract.isAdmissibleWord_of_mem_stoppingWords`,
  `PaperLib.GenContFract.isPrefixFreeWords_stoppingWords`,
  `PaperLib.GenContFract.isCompleteWords_stoppingWords`,
  `PaperLib.GenContFract.wordDen_stoppingWords_bounds`,
  `PaperLib.GenContFract.stoppingWords_card_bounds`,
  `PaperLib.GenContFract.boundedCFSetInf_subset_biUnion_stoppingWords`,
  `PaperLib.GenContFract.disjoint_cfBranch_Ioo_of_not_isPrefix`,
  `PaperLib.GenContFract.pairwiseDisjoint_stoppingWords_Ioo`,
  `PaperLib.GenContFract.sum_card_boundedCFRationals_dyadic_le`,
  `PaperLib.GenContFract.le_sum_card_boundedCFRationals_dyadic`,
  `PaperLib.GenContFract.sum_card_boundedCFRationals_le`,
  `PaperLib.GenContFract.le_sum_card_boundedCFRationals`.
-/

public section

open Set

namespace PaperLib.GenContFract

open _root_.GenContFract

section Helpers

private lemma exists_append_singleton_of_ne_nil {α : Type*} {w : List α} (hw : w ≠ []) :
    ∃ u a, w = u ++ [a] :=
  ⟨w.dropLast, w.getLast hw, (List.dropLast_append_getLast hw).symm⟩

private lemma two_pow_half_le_wordDen :
    ∀ n : ℕ, ∀ w : List ℕ, w.length = n → (∀ a ∈ w, 1 ≤ a) → 2 ^ (n / 2) ≤ wordDen w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw
    rcases n with _ | _ | k
    · have : w = [] := List.eq_nil_of_length_eq_zero hlen
      subst this
      rw [wordDen_nil]
      norm_num
    · simpa using one_le_wordDen hw
    · have hne1 : w ≠ [] := by
        intro h
        rw [h] at hlen
        simp at hlen
      obtain ⟨u, b, rfl⟩ := exists_append_singleton_of_ne_nil hne1
      have hulen : u.length = k + 1 := by
        simp at hlen
        omega
      have hne2 : u ≠ [] := by
        intro h
        rw [h] at hulen
        simp at hulen
      obtain ⟨v, a, rfl⟩ := exists_append_singleton_of_ne_nil hne2
      have hvlen : v.length = k := by
        simp at hulen
        omega
      have hv : ∀ c ∈ v, 1 ≤ c := fun c hc ↦ hw c (by simp [hc])
      have ha : 1 ≤ a := hw a (by simp)
      have hb : 1 ≤ b := hw b (by simp)
      have hih : 2 ^ (k / 2) ≤ wordDen v := ih k (by omega) v hvlen hv
      have h1 : wordDen ((v ++ [a]) ++ [b]) =
          b * wordDen (v ++ [a]) + wordDenPrev (v ++ [a]) :=
        wordDen_append_singleton (v ++ [a]) b
      have h2 : wordDenPrev (v ++ [a]) = wordDen v := wordDenPrev_append_singleton v a
      have h3 : wordDen (v ++ [a]) = a * wordDen v + wordDenPrev v :=
        wordDen_append_singleton v a
      have hpow : 2 ^ ((k + 2) / 2) = 2 * 2 ^ (k / 2) := by
        rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ, mul_comm]
      rw [hpow, h1, h2, h3]
      nlinarith

private lemma wordDen_le_of_isPrefix {u v : List ℕ} (hv : ∀ a ∈ v, 1 ≤ a) (h : u <+: v) :
    wordDen u ≤ wordDen v := by
  obtain ⟨w, rfl⟩ := h
  have hw : ∀ a ∈ w, 1 ≤ a := fun a ha ↦ hv a (List.mem_append_right u ha)
  calc wordDen u = wordDen u * 1 := (mul_one _).symm
    _ ≤ wordDen u * wordDen w := Nat.mul_le_mul_left _ (one_le_wordDen hw)
    _ ≤ wordDen (u ++ w) := wordDen_mul_wordDen_le_append u w

private lemma isPrefix_dropLast_of_isPrefix_ne {u v : List ℕ} (h : u <+: v) (hne : u ≠ v) :
    u <+: v.dropLast := by
  obtain ⟨w, rfl⟩ := h
  have hw : w ≠ [] := by
    intro h0
    exact hne (by simp [h0])
  obtain ⟨w', b, rfl⟩ := exists_append_singleton_of_ne_nil hw
  refine ⟨w', ?_⟩
  rw [← List.append_assoc, List.dropLast_concat]

private lemma wordDenPrev_eq_wordDen_dropLast {w : List ℕ} (hw : w ≠ []) :
    wordDenPrev w = wordDen w.dropLast := by
  obtain ⟨u, a, rfl⟩ := exists_append_singleton_of_ne_nil hw
  rw [wordDenPrev_append_singleton, List.dropLast_concat]

private lemma prefix_or_prefix_of_append_eq {u₁ v₁ u₂ v₂ : List ℕ} (h : u₁ ++ v₁ = u₂ ++ v₂) :
    u₁ <+: u₂ ∨ u₂ <+: u₁ := by
  rcases le_total u₁.length u₂.length with hle | hle
  · left
    have ht := congrArg (List.take u₁.length) h
    rw [List.take_left, List.take_append_of_le_length hle] at ht
    exact ⟨u₂.drop u₁.length, by
      have htd := List.take_append_drop u₁.length u₂
      rwa [← ht] at htd⟩
  · right
    have ht := congrArg (List.take u₂.length) h.symm
    rw [List.take_left, List.take_append_of_le_length hle] at ht
    exact ⟨u₁.drop u₂.length, by
      have htd := List.take_append_drop u₂.length u₁
      rwa [← ht] at htd⟩

private lemma cfBranch_mapsTo_Ioo {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) :
    MapsTo (cfBranch w) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := by
  induction w with
  | nil =>
    intro x hx
    simpa [cfBranch_nil] using hx
  | cons a w' ih =>
    intro x hx
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast hw a (by simp)
    have hw' : ∀ b ∈ w', 1 ≤ b := fun b hb ↦ hw b (by simp [hb])
    have ht : cfBranch w' x ∈ Ioo (0 : ℝ) 1 := ih hw' hx
    have happ : cfBranch (a :: w') x = cfBranch [a] (cfBranch w' x) := by
      simpa using cfBranch_append (u := [a]) (v := w') hw' (by linarith [hx.1] : -1 / 2 < x)
    rw [happ, cfBranch_singleton]
    refine ⟨div_pos one_pos (by linarith [ht.1]), ?_⟩
    rw [div_lt_one (by linarith [ht.1])]
    linarith [ht.1]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ ↦ hf a]
    linarith

end Helpers

/-! ### Stopping-Time Cutsets -/

section StoppingCutset

/-- The stopping-time cutset `𝒮_R` of nonempty `A`-admissible digit words `w` whose continuant
denominator first reaches or exceeds `R`, i.e. `q(w.dropLast) < R ≤ q(w)`. -/
noncomputable def stoppingWords (A : ℕ) (R : ℝ) : Finset (List ℕ) :=
  @Finset.filter (List ℕ)
    (fun w ↦ (wordDen w.dropLast : ℝ) < R ∧ R ≤ (wordDen w : ℝ))
    (Classical.decPred _)
    ((Finset.Icc 1 (2 * (Nat.clog 2 ⌈R⌉₊ + 1))).biUnion (admissibleWordsOfLength A))

/-- Definitional unfolding of `stoppingWords`. -/
theorem stoppingWords_def (A : ℕ) (R : ℝ) :
    stoppingWords A R =
      @Finset.filter (List ℕ)
        (fun w ↦ (wordDen w.dropLast : ℝ) < R ∧ R ≤ (wordDen w : ℝ))
        (Classical.decPred _)
        ((Finset.Icc 1 (2 * (Nat.clog 2 ⌈R⌉₊ + 1))).biUnion (admissibleWordsOfLength A)) := by
  rfl

/-- Membership characterization of the stopping-time cutset `stoppingWords A R`. -/
@[grind =]
theorem mem_stoppingWords_iff {A : ℕ} {R : ℝ} {w : List ℕ} :
    w ∈ stoppingWords A R ↔
      IsAdmissibleWord A w ∧ w ≠ [] ∧ (wordDen w.dropLast : ℝ) < R ∧ R ≤ (wordDen w : ℝ) := by
  rw [stoppingWords_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨n, hn, hwn⟩, hlt, hle⟩
    obtain ⟨hadm, hlen⟩ := mem_admissibleWordsOfLength_iff.mp hwn
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hne : w ≠ [] := by
      intro h0
      rw [h0] at hlen
      simp at hlen
      omega
    exact ⟨hadm, hne, hlt, hle⟩
  · rintro ⟨hadm, hne, hlt, hle⟩
    refine ⟨⟨w.length, Finset.mem_Icc.mpr ⟨?_, ?_⟩, mem_admissibleWordsOfLength_iff.mpr
      ⟨hadm, rfl⟩⟩, hlt, hle⟩
    · exact Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hne).ne'
    · have hdl_lt_ceil : wordDen w.dropLast < ⌈R⌉₊ := by
        exact_mod_cast hlt.trans_le (Nat.le_ceil R)
      have hpow_le : 2 ^ (w.dropLast.length / 2) ≤ wordDen w.dropLast :=
        two_pow_half_le_wordDen w.dropLast.length w.dropLast rfl hadm.dropLast.one_le
      have hceil_le : ⌈R⌉₊ ≤ 2 ^ Nat.clog 2 ⌈R⌉₊ := Nat.le_pow_clog (by omega : 1 < 2) ⌈R⌉₊
      have hpow_lt : 2 ^ (w.dropLast.length / 2) < 2 ^ Nat.clog 2 ⌈R⌉₊ :=
        lt_of_le_of_lt hpow_le (lt_of_lt_of_le hdl_lt_ceil hceil_le)
      have hdiv_lt : w.dropLast.length / 2 < Nat.clog 2 ⌈R⌉₊ :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
      have hdl_len : w.dropLast.length = w.length - 1 := List.length_dropLast
      have hpos : 1 ≤ w.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hne).ne'
      omega

/-- Every word in `stoppingWords A R` is `A`-admissible. -/
theorem isAdmissibleWord_of_mem_stoppingWords {A : ℕ} {R : ℝ} {w : List ℕ}
    (hw : w ∈ stoppingWords A R) : IsAdmissibleWord A w :=
  (mem_stoppingWords_iff.mp hw).1

/-- The stopping-time cutset `stoppingWords A R` is prefix-free. -/
theorem isPrefixFreeWords_stoppingWords (A : ℕ) (R : ℝ) :
    IsPrefixFreeWords (stoppingWords A R) := by
  rw [isPrefixFreeWords_iff]
  intro u hu v hv huv
  by_contra hne
  have huv' : u <+: v.dropLast := isPrefix_dropLast_of_isPrefix_ne huv hne
  have hle : wordDen u ≤ wordDen v.dropLast :=
    wordDen_le_of_isPrefix (mem_stoppingWords_iff.mp hv).1.dropLast.one_le huv'
  have hleR : (wordDen u : ℝ) ≤ (wordDen v.dropLast : ℝ) := by exact_mod_cast hle
  linarith [(mem_stoppingWords_iff.mp hu).2.2.2, (mem_stoppingWords_iff.mp hv).2.2.1]

/-- For every `R > 1`, the stopping-time cutset `stoppingWords A R` is `A`-complete. -/
theorem isCompleteWords_stoppingWords {A : ℕ} {R : ℝ} (hR : 1 < R) :
    IsCompleteWords A (stoppingWords A R) := by
  classical
  rw [isCompleteWords_iff]
  intro a ha
  let w : ℕ → List ℕ := fun n ↦ (List.range n).map a
  have hwadm : ∀ n, IsAdmissibleWord A (w n) := fun n ↦ by
    rw [isAdmissibleWord_iff]
    intro b hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact ha j
  have hex : ∃ n : ℕ, R ≤ (wordDen (w n) : ℝ) := by
    refine ⟨2 * ⌈R⌉₊, ?_⟩
    have hpow : 2 ^ ⌈R⌉₊ ≤ wordDen (w (2 * ⌈R⌉₊)) := by
      have h := two_pow_half_le_wordDen (2 * ⌈R⌉₊) (w (2 * ⌈R⌉₊)) (by simp [w])
        (hwadm (2 * ⌈R⌉₊)).one_le
      simpa [Nat.mul_div_cancel_left _ (by omega : 0 < 2)] using h
    have hceil_le : ⌈R⌉₊ ≤ 2 ^ ⌈R⌉₊ := Nat.lt_two_pow_self.le
    calc R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      _ ≤ (wordDen (w (2 * ⌈R⌉₊)) : ℝ) := by exact_mod_cast hceil_le.trans hpow
  let m : ℕ := Nat.find hex
  have hm_ge : R ≤ (wordDen (w m) : ℝ) := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro h0
    have : R ≤ (wordDen (w 0) : ℝ) := h0 ▸ hm_ge
    simp [w, wordDen_nil] at this
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  refine ⟨m, mem_stoppingWords_iff.mpr ⟨hwadm m, ?_, ?_, hm_ge⟩⟩
  · intro hnil
    have hlen : ((List.range m).map a).length = 0 := by
      rw [hnil]
      rfl
    simp only [List.length_map, List.length_range] at hlen
    exact hm_ne hlen
  · have hdrop : (w m).dropLast = w k := by
      simp [w, hk, List.range_succ]
    rw [hdrop]
    have hlt_m : k < m := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt_m)

/-- **Denominator bounds on the stopping-time cutset**:
every `w ∈ stoppingWords A R` satisfies `R ≤ q(w) < (A + 1) R`. -/
theorem wordDen_stoppingWords_bounds {A : ℕ} {R : ℝ} {w : List ℕ}
    (hw : w ∈ stoppingWords A R) :
    R ≤ (wordDen w : ℝ) ∧ (wordDen w : ℝ) < (A + 1 : ℝ) * R := by
  obtain ⟨hadm, hne, hlt, hle⟩ := mem_stoppingWords_iff.mp hw
  refine ⟨hle, ?_⟩
  obtain ⟨u, a, rfl⟩ := exists_append_singleton_of_ne_nil hne
  rw [List.dropLast_concat] at hlt
  have hu_adm : IsAdmissibleWord A u := (isAdmissibleWord_append.mp hadm).1
  have ha_le : a ≤ A := (isAdmissibleWord_singleton.mp (isAdmissibleWord_append.mp hadm).2).2
  have hstep : (wordDen (u ++ [a]) : ℝ) ≤ (A + 1 : ℝ) * (wordDen u : ℝ) := by
    exact_mod_cast wordDen_append_singleton_le hu_adm ha_le
  have hApos : (0 : ℝ) < (A + 1 : ℝ) := by positivity
  exact lt_of_le_of_lt hstep (mul_lt_mul_of_pos_left hlt hApos)

/-- **Cardinality bounds for the stopping-time cutset**:
for `2 ≤ A` and `1 < R`,
`2^{-2 δ_A} R^{2 δ_A} ≤ |𝒮_R| ≤ (4 (A + 1))^{2 δ_A} R^{2 δ_A}`. -/
theorem stoppingWords_card_bounds {A : ℕ} (hA : 2 ≤ A) {R : ℝ} (hR : 1 < R) :
    (2 : ℝ) ^ (-2 * boundedCFDim A) * R ^ (2 * boundedCFDim A) ≤ ((stoppingWords A R).card : ℝ) ∧
      ((stoppingWords A R).card : ℝ) ≤
        (4 * (A + 1 : ℝ)) ^ (2 * boundedCFDim A) * R ^ (2 * boundedCFDim A) := by
  let δ := boundedCFDim A
  have hδ : 0 < δ := boundedCFDim_pos hA
  have hRpos : 0 < R := by linarith
  have hA1 : (0 : ℝ) < A + 1 := by positivity
  constructor
  · have hlow := le_sum_wordDen_rpow_of_complete hA (isCompleteWords_stoppingWords hR)
    have hsum_le : ∑ w ∈ stoppingWords A R, (wordDen w : ℝ) ^ (-2 * δ) ≤
        ((stoppingWords A R).card : ℝ) * R ^ (-2 * δ) := by
      calc ∑ w ∈ stoppingWords A R, (wordDen w : ℝ) ^ (-2 * δ)
          ≤ ∑ _w ∈ stoppingWords A R, R ^ (-2 * δ) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            exact Real.rpow_le_rpow_of_nonpos hRpos
              (wordDen_stoppingWords_bounds hw).1 (by linarith)
        _ = ((stoppingWords A R).card : ℝ) * R ^ (-2 * δ) := by simp
    have h1 : (2 : ℝ) ^ (-2 * δ) ≤ ((stoppingWords A R).card : ℝ) * R ^ (-2 * δ) :=
      hlow.trans hsum_le
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hRpos.le (2 * δ))
    have hcancel : ((stoppingWords A R).card : ℝ) * R ^ (-2 * δ) * R ^ (2 * δ) =
        ((stoppingWords A R).card : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hRpos]
      simp
    rwa [hcancel] at hmul
  · have hup := sum_wordDen_rpow_le_of_prefixFree hA
      (fun _ hw ↦ isAdmissibleWord_of_mem_stoppingWords hw)
      (isPrefixFreeWords_stoppingWords A R)
    have hsum_ge : ((stoppingWords A R).card : ℝ) * ((A + 1 : ℝ) * R) ^ (-2 * δ) ≤
        ∑ w ∈ stoppingWords A R, (wordDen w : ℝ) ^ (-2 * δ) := by
      calc ((stoppingWords A R).card : ℝ) * ((A + 1 : ℝ) * R) ^ (-2 * δ)
          = ∑ _w ∈ stoppingWords A R, ((A + 1 : ℝ) * R) ^ (-2 * δ) := by simp
        _ ≤ ∑ w ∈ stoppingWords A R, (wordDen w : ℝ) ^ (-2 * δ) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hqpos : (0 : ℝ) < wordDen w :=
              Nat.cast_pos.mpr (wordDen_pos (isAdmissibleWord_of_mem_stoppingWords hw).one_le)
            exact Real.rpow_le_rpow_of_nonpos hqpos (wordDen_stoppingWords_bounds hw).2.le
              (by linarith)
    have h1 : ((stoppingWords A R).card : ℝ) * ((A + 1 : ℝ) * R) ^ (-2 * δ) ≤
        (2 : ℝ) ^ (4 * δ) := hsum_ge.trans hup
    have hmul := mul_le_mul_of_nonneg_right h1
      (Real.rpow_nonneg (mul_pos hA1 hRpos).le (2 * δ))
    have hleft : ((stoppingWords A R).card : ℝ) * ((A + 1 : ℝ) * R) ^ (-2 * δ) *
        ((A + 1 : ℝ) * R) ^ (2 * δ) = ((stoppingWords A R).card : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (mul_pos hA1 hRpos)]
      simp
    have hright : (2 : ℝ) ^ (4 * δ) * ((A + 1 : ℝ) * R) ^ (2 * δ) =
        (4 * (A + 1 : ℝ)) ^ (2 * δ) * R ^ (2 * δ) := by
      have h4 : (2 : ℝ) ^ (4 * δ) = (4 : ℝ) ^ (2 * δ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rw [h4, Real.mul_rpow hA1.le hRpos.le, ← mul_assoc,
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hA1.le]
    rwa [hleft, hright] at hmul

/-- The infinite bounded partial quotient Cantor set `boundedCFSetInf A` is covered by the closed
cylinder intervals indexed by the stopping-time cutset `stoppingWords A R` (`1 < R`). -/
theorem boundedCFSetInf_subset_biUnion_stoppingWords {A : ℕ} {R : ℝ} (hR : 1 < R) :
    boundedCFSetInf A ⊆ ⋃ w ∈ stoppingWords A R, cfBranch w '' Icc (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := mem_boundedCFSetInf_iff.mp hx
  obtain ⟨n, hn⟩ :=
    (isCompleteWords_iff.mp (isCompleteWords_stoppingWords hR)) (fun j ↦ c (j + 1)) hc
  set w : List ℕ := (List.range n).map (fun j ↦ c (j + 1))
  have hx_cyl : infEvalInt 0 c ∈ boundedCFCylinder A w := by
    rw [mem_boundedCFCylinder_iff]
    refine Or.inl ⟨c, hc, ?_, rfl⟩
    intro j hj
    simp [w]
  have hx_img : infEvalInt 0 c ∈ cfBranch w '' Icc (0 : ℝ) 1 :=
    boundedCFCylinder_subset_cfBranch_Icc (isAdmissibleWord_of_mem_stoppingWords hn) hx_cyl
  exact mem_biUnion hn hx_img

/-- Prefix-incomparable positive-digit words have disjoint open cylinder images
`cfBranch u '' Ioo 0 1` and `cfBranch v '' Ioo 0 1`. -/
theorem disjoint_cfBranch_Ioo_of_not_isPrefix {u v : List ℕ}
    (hu : ∀ a ∈ u, 1 ≤ a) (hv : ∀ a ∈ v, 1 ≤ a) (huv : ¬u <+: v) (hvu : ¬v <+: u) :
    Disjoint (cfBranch u '' Ioo (0 : ℝ) 1) (cfBranch v '' Ioo (0 : ℝ) 1) := by
  induction u generalizing v with
  | nil => exact absurd (List.nil_prefix) huv
  | cons a u' ih =>
    cases v with
    | nil => exact absurd (List.nil_prefix) hvu
    | cons b v' =>
      rw [Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have hu' : ∀ c ∈ u', 1 ≤ c := fun c hc ↦ hu c (by simp [hc])
      have hv' : ∀ c ∈ v', 1 ≤ c := fun c hc ↦ hv c (by simp [hc])
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast hu a (by simp)
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hv b (by simp)
      have ht₁ : cfBranch u' x₁ ∈ Ioo (0 : ℝ) 1 := cfBranch_mapsTo_Ioo hu' hx₁
      have ht₂ : cfBranch v' x₂ ∈ Ioo (0 : ℝ) 1 := cfBranch_mapsTo_Ioo hv' hx₂
      have h1 : cfBranch (a :: u') x₁ = 1 / ((a : ℝ) + cfBranch u' x₁) := by
        have := cfBranch_append (u := [a]) (v := u') hu' (by linarith [hx₁.1] : -1 / 2 < x₁)
        simpa [cfBranch_singleton] using this
      have h2 : cfBranch (b :: v') x₂ = 1 / ((b : ℝ) + cfBranch v' x₂) := by
        have := cfBranch_append (u := [b]) (v := v') hv' (by linarith [hx₂.1] : -1 / 2 < x₂)
        simpa [cfBranch_singleton] using this
      rw [h1, h2] at heq
      have hsum : (a : ℝ) + cfBranch u' x₁ = (b : ℝ) + cfBranch v' x₂ := by
        have hinv := congrArg Inv.inv heq
        simpa [one_div] using hinv.symm
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | heq' | hgt
        · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
          linarith [ht₁.2, ht₂.1]
        · exact heq'
        · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hgt
          linarith [ht₁.1, ht₂.2]
      subst hab
      have hteq : cfBranch u' x₁ = cfBranch v' x₂ := by linarith
      have huv' : ¬u' <+: v' := fun hp ↦ huv (by simpa using hp)
      have hvu' : ¬v' <+: u' := fun hp ↦ hvu (by simpa using hp)
      have hdisj := ih hu' hv' huv' hvu'
      exact Set.disjoint_left.mp hdisj ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hteq.symm⟩

/-- Open cylinder images indexed by distinct words in the stopping-time cutset `stoppingWords A R`
are pairwise disjoint. -/
theorem pairwiseDisjoint_stoppingWords_Ioo (A : ℕ) (R : ℝ) :
    (stoppingWords A R : Set (List ℕ)).PairwiseDisjoint
      (fun w ↦ cfBranch w '' Ioo (0 : ℝ) 1) := by
  intro u hu v hv hne
  have hpf := isPrefixFreeWords_iff.mp (isPrefixFreeWords_stoppingWords A R)
  have huv : ¬u <+: v := fun hp ↦ hne (hpf u hu v hv hp)
  have hvu : ¬v <+: u := fun hp ↦ hne (hpf v hv u hu hp).symm
  exact disjoint_cfBranch_Ioo_of_not_isPrefix
    (isAdmissibleWord_of_mem_stoppingWords hu).one_le
    (isAdmissibleWord_of_mem_stoppingWords hv).one_le huv hvu

end StoppingCutset

/-! ### Hensley's Dyadic and Cumulative Counting Bounds -/

section HensleyCounting

private noncomputable def dyadicCanonicalWords (A : ℕ) (T : ℝ) : Finset (List ℕ) :=
  ((Finset.Ico ⌈T⌉₊ ⌈2 * T⌉₊).sigma (boundedCFRationals A)).image
    (fun p ↦ canonicalWord A p.1 p.2)

private lemma card_dyadicCanonicalWords (A : ℕ) (T : ℝ) :
    (dyadicCanonicalWords A T).card =
      ∑ q ∈ Finset.Ico ⌈T⌉₊ ⌈2 * T⌉₊, (boundedCFRationals A q).card := by
  rw [dyadicCanonicalWords, Finset.card_image_of_injOn, Finset.card_sigma]
  intro p₁ hp₁ p₂ hp₂ heq
  change canonicalWord A p₁.1 p₁.2 = canonicalWord A p₂.1 p₂.2 at heq
  have ha₁ : p₁.2 ∈ boundedCFRationals A p₁.1 := (Finset.mem_sigma.mp hp₁).2
  have ha₂ : p₂.2 ∈ boundedCFRationals A p₂.1 := (Finset.mem_sigma.mp hp₂).2
  have hq : p₁.1 = p₂.1 := by
    rw [← wordDen_canonicalWord ha₁, ← wordDen_canonicalWord ha₂, heq]
  have ha : p₁.2 = p₂.2 := by
    rw [← wordNum_canonicalWord ha₁, ← wordNum_canonicalWord ha₂, heq]
  cases p₁
  cases p₂
  simp only at hq ha
  subst hq
  subst ha
  rfl

private lemma mem_dyadicCanonicalWords_iff {A : ℕ} {T : ℝ} {w : List ℕ} :
    w ∈ dyadicCanonicalWords A T ↔
      IsCanonicalAdmissible A w ∧ T ≤ (wordDen w : ℝ) ∧ (wordDen w : ℝ) < 2 * T := by
  rw [dyadicCanonicalWords, Finset.mem_image]
  constructor
  · rintro ⟨⟨q, a⟩, hp, rfl⟩
    obtain ⟨hq, ha⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Ico.mp hq
    refine ⟨canonicalWord_isCanonicalAdmissible ha, ?_, ?_⟩
    · rw [wordDen_canonicalWord ha]
      exact Nat.ceil_le.mp hq_lo
    · rw [wordDen_canonicalWord ha]
      exact Nat.lt_ceil.mp hq_hi
  · rintro ⟨hcan, hlo, hhi⟩
    obtain ⟨hadm, hcw⟩ := isCanonicalAdmissible_iff.mp hcan
    have hbounds := wordDen_wordNum_bounds_of_isCanonicalWord hadm.one_le hcw
    have hmem_rat : wordNum w ∈ boundedCFRationals A (wordDen w) := by
      rw [mem_boundedCFRationals_iff]
      refine ⟨by omega, hbounds.2.2, coprime_wordNum_wordDen w, ?_⟩
      rw [mem_boundedCFSet_iff]
      refine Or.inr (mem_boundedCFSetRat_iff.mpr ⟨w, hcan, ?_⟩)
      exact (cfBranch_zero w).symm
    refine ⟨⟨wordDen w, wordNum w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.ceil_le.mpr hlo, Nat.lt_ceil.mpr hhi⟩, hmem_rat⟩, ?_⟩
    exact canonicalWord_eq_of_isCanonicalAdmissible hmem_rat hcan rfl rfl

private lemma isPrefixFreeWords_dyadicCanonicalWords (A : ℕ) (T : ℝ) :
    IsPrefixFreeWords (dyadicCanonicalWords A T) := by
  rw [isPrefixFreeWords_iff]
  intro u hu v hv huv
  by_contra hne
  obtain ⟨_, hu_lo, _⟩ := mem_dyadicCanonicalWords_iff.mp hu
  obtain ⟨hv_can, _, hv_hi⟩ := mem_dyadicCanonicalWords_iff.mp hv
  obtain ⟨hv_adm, hv_cw⟩ := isCanonicalAdmissible_iff.mp hv_can
  obtain ⟨v', a, rfl, ha2⟩ := isCanonicalWord_iff.mp hv_cw
  have huv' : u <+: v' := by
    have h := isPrefix_dropLast_of_isPrefix_ne huv hne
    simpa using h
  have hv'_pos : ∀ c ∈ v', 1 ≤ c := (isAdmissibleWord_append.mp hv_adm).1.one_le
  have hle : wordDen u ≤ wordDen v' := wordDen_le_of_isPrefix hv'_pos huv'
  have hden : 2 * wordDen u ≤ wordDen (v' ++ [a]) := by
    rw [wordDen_append_singleton]
    nlinarith
  have hdenR : 2 * (wordDen u : ℝ) ≤ (wordDen (v' ++ [a]) : ℝ) := by exact_mod_cast hden
  linarith

/-- **Hensley's dyadic counting upper bound**:
for `2 ≤ A` and `0 < T`,
`∑_{T ≤ q < 2T} |M_A(q)| ≤ 2^{6 δ_A} T^{2 δ_A}`. -/
theorem sum_card_boundedCFRationals_dyadic_le {A : ℕ} (hA : 2 ≤ A) {T : ℝ} (hT : 0 < T) :
    (∑ q ∈ Finset.Ico ⌈T⌉₊ ⌈2 * T⌉₊, ((boundedCFRationals A q).card : ℝ)) ≤
      (2 : ℝ) ^ (6 * boundedCFDim A) * T ^ (2 * boundedCFDim A) := by
  let δ := boundedCFDim A
  have hδ : 0 < δ := boundedCFDim_pos hA
  have hcard : (∑ q ∈ Finset.Ico ⌈T⌉₊ ⌈2 * T⌉₊, ((boundedCFRationals A q).card : ℝ)) =
      ((dyadicCanonicalWords A T).card : ℝ) := by
    rw [← Nat.cast_sum, card_dyadicCanonicalWords]
  rw [hcard]
  have hup := sum_wordDen_rpow_le_of_prefixFree hA
    (fun _ hw ↦ (isCanonicalAdmissible_iff.mp (mem_dyadicCanonicalWords_iff.mp hw).1).1)
    (isPrefixFreeWords_dyadicCanonicalWords A T)
  have hsum_ge : ((dyadicCanonicalWords A T).card : ℝ) * (2 * T) ^ (-2 * δ) ≤
      ∑ w ∈ dyadicCanonicalWords A T, (wordDen w : ℝ) ^ (-2 * δ) := by
    calc ((dyadicCanonicalWords A T).card : ℝ) * (2 * T) ^ (-2 * δ)
        = ∑ _w ∈ dyadicCanonicalWords A T, (2 * T) ^ (-2 * δ) := by simp
      _ ≤ ∑ w ∈ dyadicCanonicalWords A T, (wordDen w : ℝ) ^ (-2 * δ) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          obtain ⟨hcan, _, hhi⟩ := mem_dyadicCanonicalWords_iff.mp hw
          have hadm := (isCanonicalAdmissible_iff.mp hcan).1
          have hqpos : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (wordDen_pos hadm.one_le)
          exact Real.rpow_le_rpow_of_nonpos hqpos hhi.le (by linarith)
  have h1 : ((dyadicCanonicalWords A T).card : ℝ) * (2 * T) ^ (-2 * δ) ≤
      (2 : ℝ) ^ (4 * δ) := hsum_ge.trans hup
  have hmul := mul_le_mul_of_nonneg_right h1
    (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * T) (2 * δ))
  have hleft : ((dyadicCanonicalWords A T).card : ℝ) * (2 * T) ^ (-2 * δ) * (2 * T) ^ (2 * δ) =
      ((dyadicCanonicalWords A T).card : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add (by linarith : (0 : ℝ) < 2 * T)]
    simp
  have hright : (2 : ℝ) ^ (4 * δ) * (2 * T) ^ (2 * δ) =
      (2 : ℝ) ^ (6 * δ) * T ^ (2 * δ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  rwa [hleft, hright] at hmul

private def padWord (w : List ℕ) (k : ℕ) : List ℕ :=
  w ++ List.replicate k 1 ++ [2]

private lemma padWord_step {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) (k : ℕ) :
    wordDen (padWord w k) + 1 ≤ wordDen (padWord w (k + 1)) ∧
      wordDen (padWord w (k + 1)) < 2 * wordDen (padWord w k) := by
  let u := w ++ List.replicate k 1
  have hu : ∀ a ∈ u, 1 ≤ a := by
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact hw a h1
    · rw [(List.mem_replicate.mp h2).2]
  have hux : 1 ≤ wordDen u := one_le_wordDen hu
  have hk0 : wordDen (padWord w k) = 2 * wordDen u + wordDenPrev u := by
    simpa [padWord, u] using wordDen_append_singleton u 2
  have hu1 : w ++ List.replicate (k + 1) 1 = u ++ [1] := by
    rw [List.replicate_succ', ← List.append_assoc]
  have hk1 : wordDen (padWord w (k + 1)) = 3 * wordDen u + 2 * wordDenPrev u := by
    rw [padWord, hu1, wordDen_append_singleton (u ++ [1]) 2, wordDen_append_singleton u 1,
      wordDenPrev_append_singleton u 1]
    ring
  omega

private lemma exists_padWord_mem_dyadic {A : ℕ} (hA : 2 ≤ A) {T : ℝ} {w : List ℕ}
    (hw : IsAdmissibleWord A w) (h0 : (wordDen (padWord w 0) : ℝ) < 2 * T) :
    ∃ k : ℕ, padWord w k ∈ dyadicCanonicalWords A T := by
  classical
  have hgrow : ∀ k : ℕ, wordDen (padWord w 0) + k ≤ wordDen (padWord w k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := (padWord_step hw.one_le k).1
      omega
  have hex : ∃ k : ℕ, T ≤ (wordDen (padWord w k) : ℝ) := by
    refine ⟨⌈T⌉₊, ?_⟩
    calc T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      _ ≤ (wordDen (padWord w 0) + ⌈T⌉₊ : ℕ) := by exact_mod_cast Nat.le_add_left _ _
      _ ≤ (wordDen (padWord w ⌈T⌉₊) : ℝ) := by exact_mod_cast hgrow ⌈T⌉₊
  let k : ℕ := Nat.find hex
  have hk_ge : T ≤ (wordDen (padWord w k) : ℝ) := Nat.find_spec hex
  have hk_lt : (wordDen (padWord w k) : ℝ) < 2 * T := by
    rcases Nat.eq_zero_or_pos k with hkz | hkpos
    · rwa [hkz]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hm_lt : (wordDen (padWord w m) : ℝ) < T :=
        lt_of_not_ge (Nat.find_min hex (by omega : m < k))
      have hstep : (wordDen (padWord w (m + 1)) : ℝ) < 2 * (wordDen (padWord w m) : ℝ) := by
        exact_mod_cast (padWord_step hw.one_le m).2
      rw [hm]
      linarith
  have hcan : IsCanonicalAdmissible A (padWord w k) := by
    have hrep : IsAdmissibleWord A (List.replicate k 1) := by
      rw [isAdmissibleWord_iff]
      intro a ha
      rw [(List.mem_replicate.mp ha).2]
      omega
    exact (isAdmissibleWord_append.mpr ⟨hw, hrep⟩).concat_two hA
  exact ⟨k, mem_dyadicCanonicalWords_iff.mpr ⟨hcan, hk_ge, hk_lt⟩⟩

/-- **Hensley's dyadic counting lower bound**:
for `2 ≤ A` and `2 ≤ T`,
`(2 A + 3)^{-2 δ_A} T^{2 δ_A} ≤ ∑_{T ≤ q < 2T} |M_A(q)|`. -/
theorem le_sum_card_boundedCFRationals_dyadic {A : ℕ} (hA : 2 ≤ A) {T : ℝ} (hT : 2 ≤ T) :
    (2 * A + 3 : ℝ) ^ (-2 * boundedCFDim A) * T ^ (2 * boundedCFDim A) ≤
      ∑ q ∈ Finset.Ico ⌈T⌉₊ ⌈2 * T⌉₊, ((boundedCFRationals A q).card : ℝ) := by
  classical
  let δ := boundedCFDim A
  have hδ : 0 < δ := boundedCFDim_pos hA
  have hTpos : 0 < T := by linarith
  have hcard : (∑ q ∈ Finset.Ico ⌈T⌉₊ ⌈2 * T⌉₊, ((boundedCFRationals A q).card : ℝ)) =
      ((dyadicCanonicalWords A T).card : ℝ) := by
    rw [← Nat.cast_sum, card_dyadicCanonicalWords]
  rw [hcard]
  have hden_pos : (0 : ℝ) < 2 * A + 3 := by positivity
  by_cases hbig : (A : ℝ) + 2 ≤ T
  · let R : ℝ := 2 * T / (2 * A + 3 : ℝ)
    have hR : 1 < R := by
      dsimp [R]
      rw [one_lt_div hden_pos]
      linarith
    have hR_card := (stoppingWords_card_bounds hA hR).1
    have hPhi : ∀ w ∈ stoppingWords A R, ∃ k : ℕ, padWord w k ∈ dyadicCanonicalWords A T := by
      intro w hw
      obtain ⟨hadm, hne, hdl_lt, _⟩ := mem_stoppingWords_iff.mp hw
      have hwb := (wordDen_stoppingWords_bounds hw).2
      have h0 : (wordDen (padWord w 0) : ℝ) < 2 * T := by
        have hden0 : wordDen (padWord w 0) = 2 * wordDen w + wordDen w.dropLast := by
          simp only [padWord, List.replicate_zero, List.append_nil, wordDen_append_singleton,
            wordDenPrev_eq_wordDen_dropLast hne]
        have hden0R : (wordDen (padWord w 0) : ℝ) =
            2 * (wordDen w : ℝ) + (wordDen w.dropLast : ℝ) := by
          exact_mod_cast hden0
        have h2T : (2 * A + 3 : ℝ) * R = 2 * T := by
          dsimp [R]
          field_simp [hden_pos.ne']
        nlinarith
      exact exists_padWord_mem_dyadic hA hadm h0
    let Φ : List ℕ → List ℕ := fun w ↦
      if h : w ∈ stoppingWords A R then padWord w (hPhi w h).choose else []
    have hmaps : Set.MapsTo Φ (stoppingWords A R) (dyadicCanonicalWords A T) := by
      intro w hw
      have hw' : w ∈ stoppingWords A R := hw
      change Φ w ∈ dyadicCanonicalWords A T
      dsimp only [Φ]
      split_ifs
      exact (hPhi w hw').choose_spec
    have hinj : Set.InjOn Φ (stoppingWords A R) := by
      intro u hu v hv heq
      have hu' : u ∈ stoppingWords A R := hu
      have hv' : v ∈ stoppingWords A R := hv
      change Φ u = Φ v at heq
      dsimp only [Φ] at heq
      split_ifs at heq
      simp only [padWord, List.append_assoc] at heq
      have hpf := isPrefixFreeWords_iff.mp (isPrefixFreeWords_stoppingWords A R)
      rcases prefix_or_prefix_of_append_eq heq with hp | hp
      · exact hpf u hu' v hv' hp
      · exact (hpf v hv' u hu' hp).symm
    have hle_card : ((stoppingWords A R).card : ℝ) ≤ ((dyadicCanonicalWords A T).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn Φ hmaps hinj
    have hrew : (2 : ℝ) ^ (-2 * δ) * R ^ (2 * δ) =
        (2 * A + 3 : ℝ) ^ (-2 * δ) * T ^ (2 * δ) := by
      dsimp [R]
      rw [Real.div_rpow (by linarith) hden_pos.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hTpos.le,
        div_eq_mul_inv, ← Real.rpow_neg hden_pos.le, show -(2 * δ) = -2 * δ by ring]
      have h2 : (2 : ℝ) ^ (-2 * δ) * (2 : ℝ) ^ (2 * δ) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        simp
      calc (2 : ℝ) ^ (-2 * δ) * ((2 : ℝ) ^ (2 * δ) * T ^ (2 * δ) * (2 * A + 3 : ℝ) ^ (-2 * δ))
          = ((2 : ℝ) ^ (-2 * δ) * (2 : ℝ) ^ (2 * δ)) *
              ((2 * A + 3 : ℝ) ^ (-2 * δ) * T ^ (2 * δ)) := by ring
        _ = (2 * A + 3 : ℝ) ^ (-2 * δ) * T ^ (2 * δ) := by rw [h2, one_mul]
    exact (hrew ▸ hR_card).trans hle_card
  · push Not at hbig
    have h0 : (wordDen (padWord [] 0) : ℝ) < 2 * T := by
      have : wordDen (padWord [] 0) = 2 := by simp [padWord, wordDen_singleton]
      rw [this]
      norm_num
      linarith
    obtain ⟨k, hk⟩ := exists_padWord_mem_dyadic hA (isAdmissibleWord_nil A) h0
    have h1_le : (1 : ℝ) ≤ ((dyadicCanonicalWords A T).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨padWord [] k, hk⟩
    have hfrac : (2 * A + 3 : ℝ) ^ (-2 * δ) * T ^ (2 * δ) ≤ 1 := by
      rw [show (-2 * δ : ℝ) = -(2 * δ) by ring, Real.rpow_neg hden_pos.le, ← div_eq_inv_mul,
        ← Real.div_rpow hTpos.le hden_pos.le]
      exact Real.rpow_le_one (div_nonneg hTpos.le hden_pos.le)
        ((div_le_one hden_pos).mpr (by linarith)) (by linarith)
    exact hfrac.trans h1_le

/-- **Hensley's cumulative counting upper bound**:
for `2 ≤ A` and `0 < X`,
`∑_{1 ≤ q < X} |M_A(q)| ≤ (2^{4 δ_A} / (1 - 2^{-2 δ_A})) X^{2 δ_A}`. -/
theorem sum_card_boundedCFRationals_le {A : ℕ} (hA : 2 ≤ A) {X : ℝ} (hX : 0 < X) :
    (∑ q ∈ Finset.Ico 1 ⌈X⌉₊, ((boundedCFRationals A q).card : ℝ)) ≤
      ((2 : ℝ) ^ (4 * boundedCFDim A) / (1 - (2 : ℝ) ^ (-2 * boundedCFDim A))) *
        X ^ (2 * boundedCFDim A) := by
  classical
  let δ := boundedCFDim A
  have hδ : 0 < δ := boundedCFDim_pos hA
  let r : ℝ := (2 : ℝ) ^ (-2 * δ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr : 0 < 1 - r := by linarith
  let K : ℕ := Nat.clog 2 ⌈X⌉₊ + 1
  let T : ℕ → ℝ := fun j ↦ X / (2 : ℝ) ^ (j + 1)
  have hcov : Finset.Ico 1 ⌈X⌉₊ ⊆
      (Finset.range K).biUnion (fun j ↦ Finset.Ico ⌈T j⌉₊ ⌈2 * T j⌉₊) := by
    intro q hq
    obtain ⟨hq1, hq_lt⟩ := Finset.mem_Ico.mp hq
    have hq_ltX : (q : ℝ) < X := Nat.lt_ceil.mp hq_lt
    have hex : ∃ j : ℕ, T j ≤ (q : ℝ) := by
      refine ⟨K - 1, ?_⟩
      have hK_eq : K - 1 + 1 = K := by omega
      have hceil_le : (⌈X⌉₊ : ℝ) ≤ (2 : ℝ) ^ K := by
        have h1 : ⌈X⌉₊ ≤ 2 ^ Nat.clog 2 ⌈X⌉₊ := Nat.le_pow_clog (by omega : 1 < 2) ⌈X⌉₊
        have h2 : 2 ^ Nat.clog 2 ⌈X⌉₊ ≤ 2 ^ K :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
        exact_mod_cast h1.trans h2
      have hX_le : X ≤ (2 : ℝ) ^ K := (Nat.le_ceil X).trans hceil_le
      dsimp [T]
      rw [hK_eq, div_le_iff₀ (by positivity)]
      have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
    let j : ℕ := Nat.find hex
    have hj_le : T j ≤ (q : ℝ) := Nat.find_spec hex
    have hj_ltK : j < K := by
      have hle : j ≤ K - 1 := Nat.find_min' hex (by
        have hK_eq : K - 1 + 1 = K := by omega
        have hceil_le : (⌈X⌉₊ : ℝ) ≤ (2 : ℝ) ^ K := by
          have h1 : ⌈X⌉₊ ≤ 2 ^ Nat.clog 2 ⌈X⌉₊ := Nat.le_pow_clog (by omega : 1 < 2) ⌈X⌉₊
          have h2 : 2 ^ Nat.clog 2 ⌈X⌉₊ ≤ 2 ^ K :=
            Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
          exact_mod_cast h1.trans h2
        dsimp [T]
        rw [hK_eq, div_le_iff₀ (by positivity)]
        have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        nlinarith [Nat.le_ceil X, pow_pos (by norm_num : (0 : ℝ) < 2) K])
      omega
    have hq_lt2T : (q : ℝ) < 2 * T j := by
      have h2T : 2 * T j = X / (2 : ℝ) ^ j := by
        dsimp [T]
        rw [pow_succ']
        field_simp
      rw [h2T]
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · simpa [hj0] using hq_ltX
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        have hm_lt : (q : ℝ) < T m := lt_of_not_ge (Nat.find_min hex (by omega : m < j))
        simpa [T, hm] using hm_lt
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_ltK,
      Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hj_le, Nat.lt_ceil.mpr hq_lt2T⟩⟩
  have hterm : ∀ j : ℕ,
      (2 : ℝ) ^ (6 * δ) * (T j) ^ (2 * δ) = (2 : ℝ) ^ (4 * δ) * X ^ (2 * δ) * r ^ j := by
    intro j
    dsimp [T, r]
    rw [Real.div_rpow hX.le (by positivity), ← Real.rpow_natCast (2 : ℝ) (j + 1),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow : (2 : ℝ) ^ (6 * δ) * (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * (2 * δ))) =
        (2 : ℝ) ^ (4 * δ) * (2 : ℝ) ^ (-2 * δ * (j : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    calc (2 : ℝ) ^ (6 * δ) * (X ^ (2 * δ) * (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * (2 * δ))))
        = (2 : ℝ) ^ (6 * δ) * (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * (2 * δ))) * X ^ (2 * δ) := by ring
      _ = (2 : ℝ) ^ (4 * δ) * (2 : ℝ) ^ (-2 * δ * (j : ℝ)) * X ^ (2 * δ) := by rw [hpow]
      _ = (2 : ℝ) ^ (4 * δ) * X ^ (2 * δ) * (2 : ℝ) ^ (-2 * δ * (j : ℝ)) := by ring
  have hgeom : ∑ j ∈ Finset.range K, r ^ j ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr_lt.ne]
    have h1 : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
      field_simp [h1mr.ne', sub_ne_zero.mpr hr_lt.ne]
      ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le K]) h1mr.le
  calc (∑ q ∈ Finset.Ico 1 ⌈X⌉₊, ((boundedCFRationals A q).card : ℝ))
      ≤ ∑ q ∈ (Finset.range K).biUnion (fun j ↦ Finset.Ico ⌈T j⌉₊ ⌈2 * T j⌉₊),
          ((boundedCFRationals A q).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ Nat.cast_nonneg _
    _ ≤ ∑ j ∈ Finset.range K, ∑ q ∈ Finset.Ico ⌈T j⌉₊ ⌈2 * T j⌉₊,
          ((boundedCFRationals A q).card : ℝ) :=
        sum_biUnion_le_of_nonneg (Finset.range K) _ _ fun _ ↦ Nat.cast_nonneg _
    _ ≤ ∑ j ∈ Finset.range K, (2 : ℝ) ^ (6 * δ) * (T j) ^ (2 * δ) :=
        Finset.sum_le_sum fun j _ ↦
          sum_card_boundedCFRationals_dyadic_le hA (by
            dsimp [T]
            positivity)
    _ = ∑ j ∈ Finset.range K, (2 : ℝ) ^ (4 * δ) * X ^ (2 * δ) * r ^ j :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (2 : ℝ) ^ (4 * δ) * X ^ (2 * δ) * ∑ j ∈ Finset.range K, r ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (4 * δ) * X ^ (2 * δ) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = ((2 : ℝ) ^ (4 * δ) / (1 - r)) * X ^ (2 * δ) := by ring

/-- **Hensley's cumulative counting lower bound**:
for `2 ≤ A` and `2 < X`,
`(4 A + 6)^{-2 δ_A} X^{2 δ_A} ≤ ∑_{1 ≤ q < X} |M_A(q)|`. -/
theorem le_sum_card_boundedCFRationals {A : ℕ} (hA : 2 ≤ A) {X : ℝ} (hX : 2 < X) :
    (4 * A + 6 : ℝ) ^ (-2 * boundedCFDim A) * X ^ (2 * boundedCFDim A) ≤
      ∑ q ∈ Finset.Ico 1 ⌈X⌉₊, ((boundedCFRationals A q).card : ℝ) := by
  let δ := boundedCFDim A
  have hδ : 0 < δ := boundedCFDim_pos hA
  have hXpos : 0 < X := by linarith
  by_cases h4 : 4 ≤ X
  · have hdy := le_sum_card_boundedCFRationals_dyadic hA (by linarith : 2 ≤ X / 2)
    have hsub : Finset.Ico ⌈X / 2⌉₊ ⌈2 * (X / 2)⌉₊ ⊆ Finset.Ico 1 ⌈X⌉₊ := by
      intro q hq
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hq
      have h1 : 1 ≤ ⌈X / 2⌉₊ := Nat.ceil_pos.mpr (by linarith)
      rw [show 2 * (X / 2) = X by ring] at hhi
      exact Finset.mem_Ico.mpr ⟨h1.trans hlo, hhi⟩
    have hsum_le : ∑ q ∈ Finset.Ico ⌈X / 2⌉₊ ⌈2 * (X / 2)⌉₊,
        ((boundedCFRationals A q).card : ℝ) ≤
        ∑ q ∈ Finset.Ico 1 ⌈X⌉₊, ((boundedCFRationals A q).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
    have hrew : (4 * A + 6 : ℝ) ^ (-2 * δ) * X ^ (2 * δ) =
        (2 * A + 3 : ℝ) ^ (-2 * δ) * (X / 2) ^ (2 * δ) := by
      have h2A3 : (0 : ℝ) < 2 * A + 3 := by positivity
      rw [show (4 * A + 6 : ℝ) = 2 * (2 * A + 3 : ℝ) by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h2A3.le,
        Real.div_rpow hXpos.le (by norm_num : (0 : ℝ) ≤ 2),
        div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show -(2 * δ) = -2 * δ by ring]
      ring
    exact (hrew ▸ hdy).trans hsum_le
  · push Not at h4
    have h2_mem : 2 ∈ Finset.Ico 1 ⌈X⌉₊ :=
      Finset.mem_Ico.mpr ⟨by omega, Nat.lt_ceil.mpr (by exact_mod_cast hX)⟩
    have h1_mem : 1 ∈ boundedCFRationals A 2 := by
      rw [mem_boundedCFRationals_iff]
      refine ⟨by omega, by omega, Nat.coprime_one_left 2, ?_⟩
      rw [mem_boundedCFSet_iff, mem_boundedCFSetRat_iff]
      exact Or.inr ⟨[2], ⟨by simp [isAdmissibleWord_iff, hA], isCanonicalWord_singleton.mpr le_rfl⟩,
        by simp⟩
    have h1_le : (1 : ℝ) ≤ ∑ q ∈ Finset.Ico 1 ⌈X⌉₊, ((boundedCFRationals A q).card : ℝ) := by
      calc (1 : ℝ) ≤ ((boundedCFRationals A 2).card : ℝ) := by
            exact_mod_cast Finset.one_le_card.mpr ⟨1, h1_mem⟩
        _ ≤ ∑ q ∈ Finset.Ico 1 ⌈X⌉₊, ((boundedCFRationals A q).card : ℝ) :=
            Finset.single_le_sum (f := fun q ↦ ((boundedCFRationals A q).card : ℝ))
              (fun _ _ ↦ Nat.cast_nonneg _) h2_mem
    have hden_pos : (0 : ℝ) < 4 * A + 6 := by positivity
    have hfrac : (4 * A + 6 : ℝ) ^ (-2 * δ) * X ^ (2 * δ) ≤ 1 := by
      rw [show (-2 * δ : ℝ) = -(2 * δ) by ring, Real.rpow_neg hden_pos.le, ← div_eq_inv_mul,
        ← Real.div_rpow hXpos.le hden_pos.le]
      exact Real.rpow_le_one (div_nonneg hXpos.le hden_pos.le)
        ((div_le_one hden_pos).mpr (by linarith)) (by linarith)
    exact hfrac.trans h1_le

end HensleyCounting

end PaperLib.GenContFract
