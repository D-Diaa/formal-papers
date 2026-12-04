module

public import PaperLib.Combinatorics.Words.BlockSubstitution.Basic
public import PaperLib.Combinatorics.Words.Toeplitz

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Factor and Letter Frequencies in Toeplitz Infinite Words

Proves that every regular `(p, q)`-Toeplitz word (`HasToeplitzHead w`, so `q < p`) possesses
limiting frequencies for every single letter (`w.count (some a) / (p - q)`) and for every finite
factor (`exists_hasWordFrequency_toeplitzWord`).

## Main declarations

- `InfiniteWord.hasWordFrequency_singleton_toeplitzWord`:
  explicit letter frequency `w.count (some a) / (w.length - toeplitzHoleCount w)`.
- `InfiniteWord.exists_hasWordFrequency_toeplitzWord`:
  existence of limiting factor frequency for every finite factor `u : List α`.
-/

universe u

namespace InfiniteWord

open PaperLib.InfiniteWord

section Frequencies

variable {α : Type u} [DecidableEq α]

private noncomputable def iterLetterCount (w : List (Option α)) (k : ℕ) (a : α) : ℕ :=
  ((Finset.range (toeplitzPeriod w k)).filter (fun i ↦ toeplitzIter w k i = some a)).card

private lemma card_filter_toeplitzIter_Ico_eq_some {w : List (Option α)} (hw : w ≠ [])
    (k j : ℕ) (a : α) :
    ((Finset.Ico (j * toeplitzPeriod w k) ((j + 1) * toeplitzPeriod w k)).filter
      (fun i ↦ toeplitzIter w k i = some a)).card = iterLetterCount w k a := by
  classical
  let P := toeplitzPeriod w k
  refine Finset.card_bij (fun i _ ↦ i - j * P) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    dsimp only [P] at *
    refine ⟨Finset.mem_range.mpr (by rw [Nat.add_one_mul] at hi; omega), ?_⟩
    have heq : (i - j * toeplitzPeriod w k) + j * toeplitzPeriod w k = i := by omega
    rw [← hi.2]
    exact (toeplitzIter_add_mul_period hw k j (i - j * toeplitzPeriod w k)).symm.trans
      (congrArg _ heq)
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂
    dsimp only [P] at heq
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    dsimp only [P]
    refine ⟨j * toeplitzPeriod w k + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,
      by rw [Nat.add_one_mul]; omega⟩, ?_⟩, by omega⟩
    rw [Nat.add_comm (j * toeplitzPeriod w k) r, toeplitzIter_add_mul_period hw]
    exact hr.2

private lemma card_filter_toeplitzIter_range_mul {w : List (Option α)} (hw : w ≠ [])
    (k m : ℕ) (a : α) :
    ((Finset.range (m * toeplitzPeriod w k)).filter
      (fun i ↦ toeplitzIter w k i = some a)).card = m * iterLetterCount w k a := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    have hpart : Finset.range ((m + 1) * toeplitzPeriod w k) =
        Finset.range (m * toeplitzPeriod w k) ∪
          Finset.Ico (m * toeplitzPeriod w k) ((m + 1) * toeplitzPeriod w k) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Nat.add_one_mul]
      omega
    have hdisj : Disjoint (Finset.range (m * toeplitzPeriod w k))
        (Finset.Ico (m * toeplitzPeriod w k) ((m + 1) * toeplitzPeriod w k)) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih,
      card_filter_toeplitzIter_Ico_eq_some hw k m a, Nat.add_one_mul]

private lemma card_filter_patternRepeat_range_mul {w : List (Option α)} (hw : w ≠ [])
    (m : ℕ) (a : α) :
    ((Finset.range (m * w.length)).filter
      (fun i ↦ toeplitzPatternRepeat w i = some a)).card = m * w.count (some a) := by
  classical
  have h1 : ((Finset.range w.length).filter
      (fun i ↦ toeplitzPatternRepeat w i = some a)).card = w.count (some a) := by
    induction w using List.reverseRecOn with
    | nil => contradiction
    | append_singleton xs x ih =>
      simp only [List.count_append, List.count_cons, List.count_nil, List.length_append,
        List.length_singleton]
      by_cases hxs : xs = []
      · subst hxs
        simp only [List.nil_append, List.length_nil, Nat.zero_add]
        have hpat0 : toeplitzPatternRepeat [x] 0 = x := by
          simp [toeplitzPatternRepeat_def]
        by_cases hx : x = some a
        · subst hx
          have hset : (Finset.range 1).filter (fun i ↦ toeplitzPatternRepeat [some a] i = some a) =
              {0} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            exact ⟨fun h ↦ by omega, fun h ↦ h ▸ ⟨Nat.zero_lt_one, hpat0⟩⟩
          simp only [hset, Finset.card_singleton, List.count_nil, beq_self_eq_true, ↓reduceIte,
            Nat.zero_add]
        · have hempty : (Finset.range 1).filter (fun i ↦ toeplitzPatternRepeat [x] i = some a) =
              ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
            rintro ⟨hi, heq⟩
            obtain rfl : i = 0 := by omega
            exact hx (hpat0.symm.trans heq)
          have hbeq : (x == some a) = false := by
            cases h : x == some a
            · rfl
            · exact absurd (beq_iff_eq.mp h) hx
          rw [hempty]
          simp [hbeq]
      · have hpart : Finset.range (xs.length + 1) = Finset.range xs.length ∪ {xs.length} := by
          ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton]; omega
        have hdisj : Disjoint (Finset.range xs.length) ({xs.length} : Finset ℕ) := by
          rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
        have hfilt_xs : ((Finset.range xs.length).filter
            (fun i ↦ toeplitzPatternRepeat (xs ++ [x]) i = some a)) =
            ((Finset.range xs.length).filter
              (fun i ↦ toeplitzPatternRepeat xs i = some a)) := by
          refine Finset.filter_congr fun i hi ↦ ?_
          have hilt : i < xs.length := Finset.mem_range.mp hi
          simp only [toeplitzPatternRepeat_def, hxs, ↓reduceDIte,
            (by simp : xs ++ [x] ≠ []), List.length_append, List.length_singleton,
            Nat.mod_eq_of_lt hilt, Nat.mod_eq_of_lt (by omega : i < xs.length + 1),
            List.getElem_append_left hilt]
        rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hfilt_xs, ih hxs]
        have hlast : toeplitzPatternRepeat (xs ++ [x]) xs.length = x := by
          have hmod : xs.length % (xs ++ [x]).length = xs.length :=
            Nat.mod_eq_of_lt (by simp)
          simp only [toeplitzPatternRepeat_def, (by simp : xs ++ [x] ≠ []), ↓reduceDIte, hmod]
          simp
        by_cases hx : x = some a
        · subst hx
          have hcard1 : (({xs.length} : Finset ℕ).filter
              (fun i ↦ toeplitzPatternRepeat (xs ++ [some a]) i = some a)).card = 1 := by
            rw [Finset.filter_singleton]
            by_cases h : toeplitzPatternRepeat (xs ++ [some a]) xs.length = some a
            · simp [h]
            · exact absurd hlast h
          simp only [hcard1, beq_self_eq_true, ↓reduceIte, Nat.zero_add]
        · have hcard0 : (({xs.length} : Finset ℕ).filter
              (fun i ↦ toeplitzPatternRepeat (xs ++ [x]) i = some a)).card = 0 := by
            rw [Finset.filter_singleton]
            by_cases h : toeplitzPatternRepeat (xs ++ [x]) xs.length = some a
            · exact absurd (hlast.symm.trans h) hx
            · simp [h]
          have hbeq : (x == some a) = false := by
            cases h : x == some a
            · rfl
            · exact absurd (beq_iff_eq.mp h) hx
          rw [hcard0]
          simp [hbeq]
  induction m with
  | zero => simp
  | succ m ih =>
    have hpart : Finset.range ((m + 1) * w.length) =
        Finset.range (m * w.length) ∪ Finset.Ico (m * w.length) ((m + 1) * w.length) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Nat.add_one_mul]
      omega
    have hdisj : Disjoint (Finset.range (m * w.length))
        (Finset.Ico (m * w.length) ((m + 1) * w.length)) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega
    have hshift : ((Finset.Ico (m * w.length) ((m + 1) * w.length)).filter
        (fun i ↦ toeplitzPatternRepeat w i = some a)).card = w.count (some a) := by
      rw [← h1]
      refine Finset.card_bij (fun i _ ↦ i - m * w.length) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
        refine ⟨Finset.mem_range.mpr (by rw [Nat.add_one_mul] at hi; omega), ?_⟩
        have heq : (i - m * w.length) + m * w.length = i := by omega
        rw [← hi.2]
        exact (toeplitzPatternRepeat_add_mul_length w m (i - m * w.length)).symm.trans
          (congrArg _ heq)
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨m * w.length + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,
          by rw [Nat.add_one_mul]; omega⟩, ?_⟩, by omega⟩
        rw [Nat.add_comm (m * w.length) r, toeplitzPatternRepeat_add_mul_length]
        exact hr.2
    rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, hshift,
      Nat.add_one_mul]

private lemma iterLetterCount_succ {w : List (Option α)} (hw : w ≠ []) (k : ℕ) (a : α) :
    iterLetterCount w (k + 1) a =
      (toeplitzHoleCount w / w.length.gcd (toeplitzHoleCount w)) * iterLetterCount w k a +
        (w.length / w.length.gcd (toeplitzHoleCount w)) ^ k * w.count (some a) := by
  classical
  let r := (w.length / w.length.gcd (toeplitzHoleCount w)) ^ k
  let q' := toeplitzHoleCount w / w.length.gcd (toeplitzHoleCount w)
  have hP : toeplitzPeriod w (k + 1) = r * w.length := toeplitzPeriod_succ_eq_pow_mul_length w k
  have hQ : r * toeplitzHoleCount w = q' * toeplitzPeriod w k :=
    pow_div_gcd_mul_toeplitzHoleCount w k
  have hrank_M : toeplitzHoleRank (toeplitzPatternRepeat w) (toeplitzPeriod w (k + 1)) =
      q' * toeplitzPeriod w k := by
    rw [hP, ← Nat.zero_add (r * w.length), toeplitzHoleRank_patternRepeat_add_mul_length hw,
      toeplitzHoleRank_zero, Nat.zero_add, hQ]
  rw [iterLetterCount]
  let S₁ := (Finset.range (toeplitzPeriod w (k + 1))).filter
    (fun i ↦ toeplitzPatternRepeat w i = some a)
  let S₂ := (Finset.range (toeplitzPeriod w (k + 1))).filter
    (fun i ↦ toeplitzPatternRepeat w i = none ∧
      toeplitzIter w k (toeplitzHoleRank (toeplitzPatternRepeat w) i) = some a)
  have hsplit : (Finset.range (toeplitzPeriod w (k + 1))).filter
      (fun i ↦ toeplitzIter w (k + 1) i = some a) = S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      toeplitzIter_succ_eq_replace, toeplitzReplace_def]
    constructor
    · intro ⟨hi, h⟩
      cases hp : toeplitzPatternRepeat w i with
      | some b =>
        rw [hp] at h
        exact Or.inl ⟨hi, by simpa [hp] using h⟩
      | none =>
        rw [hp] at h
        exact Or.inr ⟨hi, rfl, h⟩
    · rintro (⟨hi, h⟩ | ⟨hi, hnone, h⟩)
      · exact ⟨hi, by simp [h]⟩
      · exact ⟨hi, by simp [hnone, h]⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [S₁, S₂, Finset.mem_filter] at hi₁ hi₂
    rw [hi₁.2] at hi₂
    simp at hi₂
  have hS₁ : S₁.card = r * w.count (some a) := by
    dsimp only [S₁]
    rw [hP, card_filter_patternRepeat_range_mul hw]
  have hS₂ : S₂.card = q' * iterLetterCount w k a := by
    have hbij := bijOn_toeplitzHoleRank_filter_range (toeplitzPatternRepeat w)
      (toeplitzPeriod w (k + 1))
    rw [hrank_M] at hbij
    have hcard_bij : S₂.card = ((Finset.range (q' * toeplitzPeriod w k)).filter
        (fun j ↦ toeplitzIter w k j = some a)).card := by
      refine Finset.card_bij (fun i _ ↦ toeplitzHoleRank (toeplitzPatternRepeat w) i) ?_ ?_ ?_
      · intro i hi
        simp only [S₂, Finset.mem_filter, Finset.mem_range] at hi ⊢
        have himem : i ∈ (↑((Finset.range (toeplitzPeriod w (k + 1))).filter
            (fun i ↦ toeplitzPatternRepeat w i = none)) : Set ℕ) := by
          simp [hi.1, hi.2.1]
        have hmem := hbij.mapsTo himem
        simp only [Finset.mem_coe, Finset.mem_range] at hmem
        exact ⟨hmem, hi.2.2⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [S₂, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        exact hbij.injOn (by simp [hi₁.1, hi₁.2.1]) (by simp [hi₂.1, hi₂.2.1]) heq
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨i, hi_mem, hi_eq⟩ := hbij.surjOn
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hj.1))
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi_mem
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_mem.1, hi_mem.2, ?_⟩, hi_eq⟩
        rw [hi_eq]; exact hj.2
    rw [hcard_bij, card_filter_toeplitzIter_range_mul hw k q' a]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hS₁, hS₂, Nat.add_comm]

private lemma iterLetterCount_exact {w : List (Option α)} (hw : HasToeplitzHead w) (k : ℕ)
    (a : α) :
    (w.length - toeplitzHoleCount w) * iterLetterCount w k a =
      w.count (some a) * (toeplitzPeriod w k - toeplitzHolesPerPeriod w k) := by
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
  have hlt : toeplitzHoleCount w < w.length := toeplitzHoleCount_lt_length hw
  induction k with
  | zero =>
    have h0 : iterLetterCount w 0 a = 0 := by
      simp [iterLetterCount, toeplitzIter_zero]
    rw [h0, toeplitzPeriod_zero, toeplitzHolesPerPeriod_zero, Nat.sub_self, Nat.mul_zero,
      Nat.mul_zero]
  | succ k ih =>
    let d := w.length.gcd (toeplitzHoleCount w)
    let p' := w.length / d
    let q' := toeplitzHoleCount w / d
    have hP : toeplitzPeriod w (k + 1) = p' ^ k * w.length :=
      toeplitzPeriod_succ_eq_pow_mul_length w k
    have hQ : p' ^ k * toeplitzHoleCount w = q' * toeplitzPeriod w k :=
      pow_div_gcd_mul_toeplitzHoleCount w k
    have hH : toeplitzHolesPerPeriod w (k + 1) = q' * toeplitzHolesPerPeriod w k :=
      toeplitzHolesPerPeriod_succ w k
    have hle_k : toeplitzHolesPerPeriod w k ≤ toeplitzPeriod w k :=
      toeplitzHolesPerPeriod_le_toeplitzPeriod hw k
    have hle_k1 : toeplitzHolesPerPeriod w (k + 1) ≤ toeplitzPeriod w (k + 1) :=
      toeplitzHolesPerPeriod_le_toeplitzPeriod hw (k + 1)
    rw [iterLetterCount_succ hwne k a]
    zify [hlt.le, hle_k, hle_k1] at ih ⊢
    have hP_z : (toeplitzPeriod w (k + 1) : ℤ) = (p' ^ k : ℤ) * (w.length : ℤ) := by
      exact_mod_cast hP
    have hQ_z : (p' ^ k : ℤ) * (toeplitzHoleCount w : ℤ) =
        (q' : ℤ) * (toeplitzPeriod w k : ℤ) := by
      exact_mod_cast hQ
    have hH_z : (toeplitzHolesPerPeriod w (k + 1) : ℤ) =
        (q' : ℤ) * (toeplitzHolesPerPeriod w k : ℤ) := by
      exact_mod_cast hH
    calc ((w.length : ℤ) - (toeplitzHoleCount w : ℤ)) *
          ((q' : ℤ) * (iterLetterCount w k a : ℤ) + (p' ^ k : ℤ) * (w.count (some a) : ℤ))
        = (q' : ℤ) * (((w.length : ℤ) - (toeplitzHoleCount w : ℤ)) *
            (iterLetterCount w k a : ℤ)) +
          (w.count (some a) : ℤ) *
            ((p' ^ k : ℤ) * (w.length : ℤ) - (p' ^ k : ℤ) * (toeplitzHoleCount w : ℤ)) := by
          ring
      _ = (q' : ℤ) * ((w.count (some a) : ℤ) *
            ((toeplitzPeriod w k : ℤ) - (toeplitzHolesPerPeriod w k : ℤ))) +
          (w.count (some a) : ℤ) *
            ((toeplitzPeriod w (k + 1) : ℤ) - (q' : ℤ) * (toeplitzPeriod w k : ℤ)) := by
          rw [ih, hP_z, hQ_z]
      _ = (w.count (some a) : ℤ) *
            ((toeplitzPeriod w (k + 1) : ℤ) - (toeplitzHolesPerPeriod w (k + 1) : ℤ)) := by
          rw [hH_z]; ring

private lemma wordOccurrenceCount_infPrefix_eq_card (x : ℕ → α) (u : List α) (n : ℕ) :
    wordOccurrenceCount u (List.infPrefix x n) =
      ((Finset.range n).filter
        fun i ↦ i + u.length ≤ n ∧ List.infSlice x i u.length = u).card := by
  rw [wordOccurrenceCount_def, List.length_infPrefix]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ ↦ and_congr_right fun hfit ↦ ?_
  have hslice : ((List.infPrefix x n).drop i).take u.length = List.infSlice x i u.length := by
    refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ ↦ ?_
    rw [List.length_infSlice] at ht₂
    rw [List.getElem_take, List.getElem_drop, List.getElem_infPrefix, List.getElem_infSlice]
  rw [hslice]

private lemma wordOccurrenceCount_singleton_infPrefix_eq_card (x : ℕ → α) (a : α) (n : ℕ) :
    wordOccurrenceCount [a] (List.infPrefix x n) =
      ((Finset.range n).filter (fun i ↦ x i = a)).card := by
  rw [wordOccurrenceCount_def, List.length_infPrefix]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, List.length_singleton]
  constructor
  · rintro ⟨hi, hfit, hslice⟩
    refine ⟨hi, ?_⟩
    have h0 := congrArg (·[0]?) hslice
    simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_infPrefix, Nat.zero_lt_one,
      ↓reduceIte, Nat.add_zero, hi, Option.some.injEq, List.getElem?_cons_zero] at h0
    exact h0
  · rintro ⟨hi, hxi⟩
    refine ⟨hi, by omega, ?_⟩
    refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
    have hj0 : j = 0 := by simp at hj₂; omega
    subst hj0
    simp [hxi]

/-- **Explicit single-letter frequency in a Toeplitz word**: for every pattern `w` with
`HasToeplitzHead w`, the letter `a` has limiting frequency `w.count (some a) / (p - q)` in
`toeplitzWord w hw`. -/
public theorem hasWordFrequency_singleton_toeplitzWord {w : List (Option α)}
    (hw : HasToeplitzHead w) (a : α) :
    HasWordFrequency (toeplitzWord w hw) [a]
      ((w.count (some a) : ℝ) / ((w.length : ℝ) - (toeplitzHoleCount w : ℝ))) := by
  classical
  let x := toeplitzWord w hw
  let p := w.length
  let q := toeplitzHoleCount w
  let c := w.count (some a)
  let μ : ℝ := (c : ℝ) / ((p : ℝ) - (q : ℝ))
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
  have hp_pos : 0 < p := length_pos_of_hasToeplitzHead hw
  have hqp : q < p := toeplitzHoleCount_lt_length hw
  have hpq_pos : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    linarith
  have hratio_lt : ((q : ℝ) / (p : ℝ)) < 1 := (div_lt_one (by exact_mod_cast hp_pos)).mpr (by
    exact_mod_cast hqp)
  have hratio_nonneg : 0 ≤ (q : ℝ) / (p : ℝ) := by positivity
  have hpow_ratio : ∀ k : ℕ,
      (toeplitzHolesPerPeriod w k : ℝ) / (toeplitzPeriod w k : ℝ) = ((q : ℝ) / (p : ℝ)) ^ k := by
    intro k
    let d := p.gcd q
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left q hp_pos
    have hp_eq : (d : ℝ) * ((p / d : ℕ) : ℝ) = (p : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
    have hq_eq : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
    change ((d * (q / d) ^ k : ℕ) : ℝ) / ((d * (p / d) ^ k : ℕ) : ℝ) = _
    push_cast
    rw [mul_div_mul_left _ _ hd_pos.ne', ← div_pow, ← mul_div_mul_left _ _ hd_pos.ne',
      hq_eq, hp_eq]
  rw [hasWordFrequency_iff, Metric.tendsto_atTop]
  intro ε hε
  have htend_pow : Filter.Tendsto (fun k : ℕ ↦ ((q : ℝ) / (p : ℝ)) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
  obtain ⟨k, hk⟩ := (htend_pow.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  let P := toeplitzPeriod w k
  let H := toeplitzHolesPerPeriod w k
  let A := iterLetterCount w k a
  have hP_pos : 0 < P := toeplitzPeriod_pos hwne k
  have hP_real : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hHK_le : H ≤ P := toeplitzHolesPerPeriod_le_toeplitzPeriod hw k
  have hexact := iterLetterCount_exact hw k a
  have hA_eq : (A : ℝ) / (P : ℝ) = μ * (1 - (H : ℝ) / (P : ℝ)) := by
    have hex_r : ((p : ℝ) - (q : ℝ)) * (A : ℝ) = (c : ℝ) * ((P : ℝ) - (H : ℝ)) := by
      have hex_nat : (p - q) * A = c * (P - H) := hexact
      have := congrArg (Nat.cast (R := ℝ)) hex_nat
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqp.le, Nat.cast_sub hHK_le] at this
    dsimp only [μ]
    field_simp [hpq_pos.ne', hP_real.ne']
    nlinarith
  have hμ_le_one : μ ≤ 1 := by
    have hc_le : c ≤ p - q := by
      have hcount : ∀ l : List (Option α),
          l.count (some a) + l.countP Option.isNone ≤ l.length := by
        intro l
        induction l with
        | nil => simp
        | cons o os ih =>
          rw [List.count_cons, List.countP_cons, List.length_cons]
          cases o with
          | none => simp [Option.isNone]; omega
          | some b =>
            simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              beq_iff_eq]
            by_cases hb : b = a <;> simp [hb] <;> omega
      have hcw := hcount w
      rw [← toeplitzHoleCount_def] at hcw
      change c + q ≤ p at hcw
      omega
    exact (div_le_one hpq_pos).mpr (by
      have := (Nat.cast_le (α := ℝ)).mpr hc_le
      rwa [Nat.cast_sub hqp.le] at this)
  have hμ0 : 0 ≤ μ := by positivity
  have hpow0 : 0 ≤ ((q : ℝ) / (p : ℝ)) ^ k := by positivity
  have hmul_pow : μ * ((q : ℝ) / (p : ℝ)) ^ k ≤ ((q : ℝ) / (p : ℝ)) ^ k :=
    mul_le_of_le_one_left hpow0 hμ_le_one
  have hmul_nonneg : 0 ≤ μ * ((q : ℝ) / (p : ℝ)) ^ k := by positivity
  have hA_lower : μ - ε / 4 < (A : ℝ) / (P : ℝ) := by
    rw [hA_eq, hpow_ratio k, mul_one_sub]
    linarith
  have hAH_upper : ((A : ℝ) + (H : ℝ)) / (P : ℝ) < μ + ε / 4 := by
    rw [add_div, hA_eq, hpow_ratio k, mul_one_sub]
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ (P : ℝ) / (N : ℝ) < ε / 8 := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * (P : ℝ) / ε)
    refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
    have hN0_pos : (0 : ℝ) < (max N₀ 1 : ℕ) := by exact_mod_cast (by omega : 0 < max N₀ 1)
    have hltN : 8 * (P : ℝ) / ε < (max N₀ 1 : ℕ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left _ _))
    have h8 : 8 * (P : ℝ) < (max N₀ 1 : ℕ) * ε := (div_lt_iff₀ hε).mp hltN
    rw [div_lt_iff₀ hN0_pos]
    linarith
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let m := n / P
  have hmP_le : m * P ≤ n := Nat.div_mul_le_self n P
  have hn_lt : n < (m + 1) * P := by
    rw [Nat.add_one_mul]
    have hdm : m * P + n % P = n := by rw [mul_comm]; exact Nat.div_add_mod n P
    have hmod : n % P < P := Nat.mod_lt n hP_pos
    omega
  have hocc_lower : m * A ≤ ((Finset.range n).filter (fun i ↦ x i = a)).card := by
    have hsub : (Finset.range (m * P)).filter (fun i ↦ toeplitzIter w k i = some a) ⊆
        (Finset.range n).filter (fun i ↦ x i = a) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨hi.1.trans_le hmP_le, toeplitzIter_eq_some_toeplitzWord hw a hi.2⟩
    exact (card_filter_toeplitzIter_range_mul hwne k m a).symm.trans_le (Finset.card_le_card hsub)
  have hocc_upper : ((Finset.range n).filter (fun i ↦ x i = a)).card ≤ (m + 1) * (A + H) := by
    have hsub : (Finset.range n).filter (fun i ↦ x i = a) ⊆
        (Finset.range ((m + 1) * P)).filter (fun i ↦ toeplitzIter w k i = some a) ∪
          (Finset.range ((m + 1) * P)).filter (fun i ↦ toeplitzIter w k i = none) := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hi ⊢
      cases hval : toeplitzIter w k i with
      | none => exact Or.inr ⟨hi.1.trans hn_lt, rfl⟩
      | some b =>
        have hba : b = a := (toeplitzIter_eq_some_toeplitzWord hw b hval).symm.trans hi.2
        subst hba
        exact Or.inl ⟨hi.1.trans hn_lt, rfl⟩
    have hnone_card : ((Finset.range ((m + 1) * P)).filter
        (fun i ↦ toeplitzIter w k i = none)).card = (m + 1) * H := by
      rw [← toeplitzHoleRank_def, ← Nat.zero_add ((m + 1) * P),
        toeplitzHoleRank_toeplitzIter_add_mul_period hwne, toeplitzHoleRank_zero, Nat.zero_add]
    calc ((Finset.range n).filter (fun i ↦ x i = a)).card
        ≤ ((Finset.range ((m + 1) * P)).filter (fun i ↦ toeplitzIter w k i = some a)).card +
            ((Finset.range ((m + 1) * P)).filter (fun i ↦ toeplitzIter w k i = none)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ = (m + 1) * A + (m + 1) * H := by
          rw [card_filter_toeplitzIter_range_mul hwne k (m + 1) a, hnone_card]
      _ = (m + 1) * (A + H) := by ring
  have hfreq_eq : wordFrequency [a] (List.infPrefix x n) =
      (((Finset.range n).filter (fun i ↦ x i = a)).card : ℝ) / (n : ℝ) := by
    rw [wordFrequency_def, List.length_infPrefix,
      wordOccurrenceCount_singleton_infPrefix_eq_card x a n]
  have hm_bounds1 : (n : ℝ) - (P : ℝ) ≤ (m : ℝ) * (P : ℝ) := by
    have : n < m * P + P := by rw [← Nat.add_one_mul]; exact hn_lt
    have : (n : ℝ) < (m : ℝ) * (P : ℝ) + (P : ℝ) := by exact_mod_cast this
    linarith
  have hm_bounds2 : (m : ℝ) * (P : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmP_le
  have hPN : (P : ℝ) / (n : ℝ) < ε / 8 :=
    (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hN.1)
      (by exact_mod_cast hn)).trans_lt hN.2
  have hPN_nonneg : 0 ≤ (P : ℝ) / (n : ℝ) := by positivity
  have hlow : μ - ε < wordFrequency [a] (List.infPrefix x n) := by
    rw [hfreq_eq]
    have h1 : ((m : ℝ) * (A : ℝ)) / (n : ℝ) ≤
        (((Finset.range n).filter (fun i ↦ x i = a)).card : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hocc_lower) hn_real.le
    have h2 : ((m : ℝ) * (P : ℝ) / (n : ℝ)) * ((A : ℝ) / (P : ℝ)) =
        ((m : ℝ) * (A : ℝ)) / (n : ℝ) := by
      field_simp [hP_real.ne', hn_real.ne']
    have h3 : 1 - (P : ℝ) / (n : ℝ) ≤ (m : ℝ) * (P : ℝ) / (n : ℝ) := by
      rw [one_sub_div hn_real.ne']
      exact div_le_div_of_nonneg_right hm_bounds1 hn_real.le
    have hAP_le1 : (A : ℝ) / (P : ℝ) ≤ 1 := by
      rw [div_le_one hP_real]
      exact_mod_cast (Finset.card_filter_le (Finset.range P) _).trans_eq (Finset.card_range P)
    have hAP_nonneg : 0 ≤ (A : ℝ) / (P : ℝ) := by positivity
    have h4 : (1 - (P : ℝ) / (n : ℝ)) * ((A : ℝ) / (P : ℝ)) ≤
        ((m : ℝ) * (P : ℝ) / (n : ℝ)) * ((A : ℝ) / (P : ℝ)) :=
      mul_le_mul_of_nonneg_right h3 hAP_nonneg
    have h5 : (P : ℝ) / (n : ℝ) * ((A : ℝ) / (P : ℝ)) ≤ (P : ℝ) / (n : ℝ) :=
      mul_le_of_le_one_right hPN_nonneg hAP_le1
    linarith
  have hupp : wordFrequency [a] (List.infPrefix x n) < μ + ε := by
    rw [hfreq_eq]
    have h1 : (((Finset.range n).filter (fun i ↦ x i = a)).card : ℝ) / (n : ℝ) ≤
        (((m : ℝ) + 1) * ((A : ℝ) + (H : ℝ))) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hocc_upper) hn_real.le
    have h2 : (((m : ℝ) + 1) * (P : ℝ) / (n : ℝ)) * (((A : ℝ) + (H : ℝ)) / (P : ℝ)) =
        (((m : ℝ) + 1) * ((A : ℝ) + (H : ℝ))) / (n : ℝ) := by
      field_simp [hP_real.ne', hn_real.ne']
    have h3 : ((m : ℝ) + 1) * (P : ℝ) / (n : ℝ) ≤ 1 + (P : ℝ) / (n : ℝ) := by
      rw [one_add_div hn_real.ne']
      have hle : ((m : ℝ) + 1) * (P : ℝ) ≤ (n : ℝ) + (P : ℝ) := by linarith
      exact div_le_div_of_nonneg_right hle hn_real.le
    have hAH_le2 : ((A : ℝ) + (H : ℝ)) / (P : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hP_real]
      have hA_le : A ≤ P :=
        (Finset.card_filter_le (Finset.range P) _).trans_eq (Finset.card_range P)
      have hHA : (A : ℝ) + (H : ℝ) ≤ (P : ℝ) + (P : ℝ) := by
        exact_mod_cast Nat.add_le_add hA_le hHK_le
      linarith
    have hAH_nonneg : 0 ≤ ((A : ℝ) + (H : ℝ)) / (P : ℝ) := by positivity
    have h4 : (((m : ℝ) + 1) * (P : ℝ) / (n : ℝ)) * (((A : ℝ) + (H : ℝ)) / (P : ℝ)) ≤
        (1 + (P : ℝ) / (n : ℝ)) * (((A : ℝ) + (H : ℝ)) / (P : ℝ)) :=
      mul_le_mul_of_nonneg_right h3 hAH_nonneg
    have h5 : (P : ℝ) / (n : ℝ) * (((A : ℝ) + (H : ℝ)) / (P : ℝ)) ≤ (P : ℝ) / (n : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hAH_le2 hPN_nonneg
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private noncomputable def iterFactorSet (w : List (Option α)) (k : ℕ) (u : List α) : Finset ℕ :=
  (Finset.range (toeplitzPeriod w k)).filter
    (fun i ↦ ∀ t : Fin u.length, toeplitzIter w k (i + t.1) = some (u[t.1]))

private lemma iterFactorFreq_mono {w : List (Option α)} (hw : w ≠ []) (k : ℕ) (u : List α) :
    ((iterFactorSet w k u).card : ℝ) / (toeplitzPeriod w k : ℝ) ≤
      ((iterFactorSet w (k + 1) u).card : ℝ) / (toeplitzPeriod w (k + 1) : ℝ) := by
  classical
  let P := toeplitzPeriod w k
  let p' := w.length / w.length.gcd (toeplitzHoleCount w)
  have hPk1 : toeplitzPeriod w (k + 1) = p' * P := toeplitzPeriod_succ w k
  have hp' : 0 < p' :=
    Nat.div_pos (Nat.gcd_le_left _ (List.length_pos_of_ne_nil hw))
      (Nat.gcd_pos_of_pos_left _ (List.length_pos_of_ne_nil hw))
  have hP_pos : 0 < P := toeplitzPeriod_pos hw k
  have hcard : p' * (iterFactorSet w k u).card ≤ (iterFactorSet w (k + 1) u).card := by
    let img := ((Finset.range p') ×ˢ iterFactorSet w k u).image fun pair ↦ pair.1 * P + pair.2
    have hsub : img ⊆ iterFactorSet w (k + 1) u := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨r, i⟩, hri, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range, iterFactorSet, Finset.mem_filter] at hri ⊢
      refine ⟨?_, fun t ↦ ?_⟩
      · rw [hPk1]
        calc r * P + i < r * P + P := Nat.add_lt_add_left hri.2.1 _
          _ = (r + 1) * P := (Nat.add_one_mul r P).symm
          _ ≤ p' * P := Nat.mul_le_mul_right P hri.1
      · have hprev : toeplitzIter w k (r * P + i + t.1) = some (u[t.1]) := by
          rw [show r * P + i + t.1 = (i + t.1) + r * P by ring,
            toeplitzIter_add_mul_period hw]
          exact hri.2.2 t
        exact toeplitzIter_eq_of_isSome (Nat.le_succ k) hprev
    have hinj : Set.InjOn (fun pair : ℕ × ℕ ↦ pair.1 * P + pair.2)
        ↑((Finset.range p') ×ˢ iterFactorSet w k u) := by
      intro ⟨r₁, i₁⟩ h₁ ⟨r₂, i₂⟩ h₂ heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, iterFactorSet,
        Finset.mem_filter] at h₁ h₂
      dsimp only [P, p'] at h₁ h₂ heq
      have hr : r₁ = r₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (r₁ + 1) * toeplitzPeriod w k ≤ r₂ * toeplitzPeriod w k :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.add_one_mul] at hle
          omega
        · have hle : (r₂ + 1) * toeplitzPeriod w k ≤ r₁ * toeplitzPeriod w k :=
            Nat.mul_le_mul_right _ hgt
          rw [Nat.add_one_mul] at hle
          omega
      subst hr
      exact Prod.ext rfl (by omega)
    calc p' * (iterFactorSet w k u).card
        = ((Finset.range p') ×ˢ iterFactorSet w k u).card := by simp
      _ = img.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (iterFactorSet w (k + 1) u).card := Finset.card_le_card hsub
  rw [hPk1]
  push_cast
  have hp'r : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast hp'
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  rw [div_le_div_iff₀ hPr (mul_pos hp'r hPr)]
  have hcard_r : (p' : ℝ) * ((iterFactorSet w k u).card : ℝ) ≤
      ((iterFactorSet w (k + 1) u).card : ℝ) := by exact_mod_cast hcard
  nlinarith

/-- **Existence of factor frequencies in every Toeplitz word**: for every pattern `w` with
`HasToeplitzHead w` and every finite word `u : List α`, the limiting factor frequency of `u` in
`toeplitzWord w hw` exists. -/
public theorem exists_hasWordFrequency_toeplitzWord {w : List (Option α)}
    (hw : HasToeplitzHead w) (u : List α) :
    ∃ μ : ℝ, HasWordFrequency (toeplitzWord w hw) u μ := by
  classical
  by_cases hu : u = []
  · subst hu; exact ⟨1, hasWordFrequency_nil _⟩
  let x := toeplitzWord w hw
  let L := u.length
  have hL_pos : 0 < L := List.length_pos_of_ne_nil hu
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
  let f : ℕ → ℝ := fun k ↦ ((iterFactorSet w k u).card : ℝ) / (toeplitzPeriod w k : ℝ)
  have hf_mono : Monotone f := monotone_nat_of_le_succ fun k ↦ iterFactorFreq_mono hwne k u
  have hf_le_one : ∀ m : ℕ, f m ≤ 1 := by
    intro m
    dsimp only [f]
    have hPm : (0 : ℝ) < (toeplitzPeriod w m : ℝ) := by exact_mod_cast toeplitzPeriod_pos hwne m
    rw [div_le_one hPm]
    exact_mod_cast (Finset.card_filter_le (Finset.range (toeplitzPeriod w m)) _).trans_eq
      (Finset.card_range _)
  have hf_bdd : BddAbove (Set.range f) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hf_le_one m
  let μ : ℝ := ⨆ k : ℕ, f k
  refine ⟨μ, ?_⟩
  have hf_tend : Filter.Tendsto f Filter.atTop (nhds μ) := tendsto_atTop_ciSup hf_mono hf_bdd
  let p := w.length
  let q := toeplitzHoleCount w
  have hp_pos : 0 < p := length_pos_of_hasToeplitzHead hw
  have hqp : q < p := toeplitzHoleCount_lt_length hw
  have hratio_lt : ((q : ℝ) / (p : ℝ)) < 1 := (div_lt_one (by exact_mod_cast hp_pos)).mpr (by
    exact_mod_cast hqp)
  have hratio_nonneg : 0 ≤ (q : ℝ) / (p : ℝ) := by positivity
  have hpow_ratio : ∀ k : ℕ,
      (toeplitzHolesPerPeriod w k : ℝ) / (toeplitzPeriod w k : ℝ) = ((q : ℝ) / (p : ℝ)) ^ k := by
    intro k
    let d := p.gcd q
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left q hp_pos
    have hp_eq : (d : ℝ) * ((p / d : ℕ) : ℝ) = (p : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
    have hq_eq : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
    change ((d * (q / d) ^ k : ℕ) : ℝ) / ((d * (p / d) ^ k : ℕ) : ℝ) = _
    push_cast
    rw [mul_div_mul_left _ _ hd_pos.ne', ← div_pow, ← mul_div_mul_left _ _ hd_pos.ne',
      hq_eq, hp_eq]
  rw [hasWordFrequency_iff, Metric.tendsto_atTop]
  intro ε hε
  have htend_gap : Filter.Tendsto (fun k : ℕ ↦ (L : ℝ) * ((q : ℝ) / (p : ℝ)) ^ k) Filter.atTop
      (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).const_mul (L : ℝ)
  obtain ⟨k₁, hk₁⟩ :=
    (htend_gap.eventually (gt_mem_nhds (by positivity : 0 < min (ε / 4) 1))).exists
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hf_tend (ε / 4) (by positivity)
  let k := max k₁ k₂
  have hk_gap : (L : ℝ) * ((q : ℝ) / (p : ℝ)) ^ k < min (ε / 4) 1 := by
    have hmono_pow : ((q : ℝ) / (p : ℝ)) ^ k ≤ ((q : ℝ) / (p : ℝ)) ^ k₁ :=
      pow_le_pow_of_le_one hratio_nonneg hratio_lt.le (le_max_left k₁ k₂)
    exact (mul_le_mul_of_nonneg_left hmono_pow (by positivity)).trans_lt hk₁
  have hk_f : dist (f k) μ < ε / 4 := hk₂ k (le_max_right k₁ k₂)
  let P := toeplitzPeriod w k
  let H := toeplitzHolesPerPeriod w k
  have hP : 0 < P := toeplitzPeriod_pos hwne k
  have hP_real : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hμ_le : f k ≤ μ := le_ciSup hf_bdd k
  have hμ_sub : μ - ε / 4 < f k := by
    have hdist := abs_lt.mp (Real.dist_eq (f k) μ ▸ hk_f)
    linarith
  let B := (Finset.range P).filter
    (fun i ↦ ∃ t : Fin L, toeplitzIter w k ((i + t.1) % P) = none)
  have hB_card : B.card ≤ H * L := by
    let Hset := (Finset.range P).filter (fun h ↦ toeplitzIter w k h = none)
    have hHset : Hset.card = H := by
      have hIco : Finset.Ico 0 P = Finset.range P := by ext m; simp
      simpa only [Hset, Nat.zero_add, ← hIco] using card_filter_toeplitzIter_Ico_eq_none hwne k 0
    have hB_sub : B ⊆ Hset.biUnion fun h ↦
        (Finset.range L).image fun t ↦ (h + P - t % P) % P := by
      intro i hi
      simp only [B, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hiP, t, ht⟩ := hi
      refine Finset.mem_biUnion.mpr ⟨(i + t.1) % P, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hP), ht⟩,
        Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr t.isLt, ?_⟩⟩
      have htmod : t.1 % P < P := Nat.mod_lt _ hP
      have hmod_eq : (i + t.1) % P = (i + t.1 % P) % P := (Nat.add_mod_mod i t.1 P).symm
      rw [hmod_eq]
      by_cases hit : i + t.1 % P < P
      · rw [Nat.mod_eq_of_lt hit]
        rw [show i + t.1 % P + P - t.1 % P = i + P by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hiP]
      · have hsub_eq : (i + t.1 % P) % P = i + t.1 % P - P := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub_eq, show i + t.1 % P - P + P - t.1 % P = i by omega, Nat.mod_eq_of_lt hiP]
    calc B.card
        ≤ (Hset.biUnion fun h ↦ (Finset.range L).image fun t ↦ (h + P - t % P) % P).card :=
          Finset.card_le_card hB_sub
      _ ≤ ∑ _h ∈ Hset, ((Finset.range L).image fun t ↦ (_h + P - t % P) % P).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ Hset, L := Finset.sum_le_sum fun _ _ ↦
          Finset.card_image_le.trans_eq (Finset.card_range L)
      _ = H * L := by rw [Finset.sum_const, smul_eq_mul, hHset]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, P + L < N ∧ ((2 * P + L : ℕ) : ℝ) / (N : ℝ) < ε / 8 := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * ((2 * P + L : ℕ) : ℝ) / ε)
    refine ⟨max N₀ (P + L + 1), by omega, ?_⟩
    have hN0_pos : (0 : ℝ) < (max N₀ (P + L + 1) : ℕ) := by
      exact_mod_cast (by omega : 0 < max N₀ (P + L + 1))
    have hltN : 8 * ((2 * P + L : ℕ) : ℝ) / ε < (max N₀ (P + L + 1) : ℕ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left _ _))
    have h8 : 8 * ((2 * P + L : ℕ) : ℝ) < (max N₀ (P + L + 1) : ℕ) * ε := (div_lt_iff₀ hε).mp hltN
    rw [div_lt_iff₀ hN0_pos]
    linarith
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hPL_le : P + L ≤ n := by omega
  let m₁ := (n - (P + L)) / P
  have hm₁_ub : n - (P + L) < (m₁ + 1) * P := by
    rw [Nat.add_one_mul]
    have hdm : m₁ * P + (n - (P + L)) % P = n - (P + L) := by
      rw [mul_comm]; exact Nat.div_add_mod (n - (P + L)) P
    have hmod : (n - (P + L)) % P < P := Nat.mod_lt (n - (P + L)) hP
    omega
  have hm₁P_le : m₁ * P ≤ n - (P + L) := by
    rw [mul_comm]; exact Nat.mul_div_le (n - (P + L)) P
  have hocc_lower : m₁ * (iterFactorSet w k u).card ≤
      wordOccurrenceCount u (List.infPrefix x n) := by
    rw [wordOccurrenceCount_infPrefix_eq_card]
    let dom := (Finset.range m₁) ×ˢ iterFactorSet w k u
    let img := dom.image fun pair ↦ pair.1 * P + pair.2
    have hsub : img ⊆ (Finset.range n).filter
        (fun i ↦ i + L ≤ n ∧ List.infSlice x i L = u) := by
      intro pos hpos
      rcases Finset.mem_image.mp hpos with ⟨⟨j, i⟩, hji, rfl⟩
      simp only [dom, Finset.mem_product, Finset.mem_range, iterFactorSet,
        Finset.mem_filter] at hji ⊢
      have hi_bound : j * P + i + L ≤ n := by
        have hjp : (j + 1) * P ≤ m₁ * P := Nat.mul_le_mul_right P hji.1
        rw [Nat.add_one_mul] at hjp
        omega
      refine ⟨by omega, hi_bound, ?_⟩
      refine List.ext_getElem (by simp [L]) fun t ht₁ ht₂ ↦ ?_
      rw [List.length_infSlice] at ht₁
      rw [List.getElem_infSlice]
      have hiter : toeplitzIter w k (j * P + i + t) = some (u[t]'ht₂) := by
        rw [show j * P + i + t = (i + t) + j * P by ring, toeplitzIter_add_mul_period hwne]
        exact hji.2.2 ⟨t, ht₂⟩
      exact toeplitzIter_eq_some_toeplitzWord hw _ hiter
    have hinj : Set.InjOn (fun pair : ℕ × ℕ ↦ pair.1 * P + pair.2) ↑dom := by
      intro ⟨j₁, i₁⟩ h₁ ⟨j₂, i₂⟩ h₂ heq
      simp only [dom, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
        iterFactorSet, Finset.mem_filter] at h₁ h₂
      dsimp only [P] at h₁ h₂ heq
      have hj : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (j₁ + 1) * toeplitzPeriod w k ≤ j₂ * toeplitzPeriod w k :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.add_one_mul] at hle
          omega
        · have hle : (j₂ + 1) * toeplitzPeriod w k ≤ j₁ * toeplitzPeriod w k :=
            Nat.mul_le_mul_right _ hgt
          rw [Nat.add_one_mul] at hle
          omega
      subst hj
      exact Prod.ext rfl (by omega)
    calc m₁ * (iterFactorSet w k u).card
        = dom.card := by simp [dom]
      _ = img.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range n).filter (fun i ↦ i + L ≤ n ∧ List.infSlice x i L = u)).card :=
          Finset.card_le_card hsub
  let m₂ := n / P
  have hn_lt_m₂ : n < (m₂ + 1) * P := by
    rw [Nat.add_one_mul]
    have hdm : m₂ * P + n % P = n := by rw [mul_comm]; exact Nat.div_add_mod n P
    have hmod : n % P < P := Nat.mod_lt n hP
    omega
  have hocc_upper : wordOccurrenceCount u (List.infPrefix x n) ≤
      (m₂ + 1) * ((iterFactorSet w k u).card + B.card) := by
    rw [wordOccurrenceCount_infPrefix_eq_card]
    let target := ((Finset.range (m₂ + 1)) ×ˢ (iterFactorSet w k u ∪ B)).image
      fun pair ↦ pair.1 * P + pair.2
    have hsub : (Finset.range n).filter (fun i ↦ i + L ≤ n ∧ List.infSlice x i L = u) ⊆
        target := by
      intro pos hpos
      simp only [Finset.mem_filter, Finset.mem_range] at hpos
      refine Finset.mem_image.mpr ⟨(pos / P, pos % P), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ?_, Finset.mem_union.mpr ?_⟩, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hP).mpr (hpos.1.trans hn_lt_m₂)
      · have hmodP : pos % P < P := Nat.mod_lt pos hP
        by_cases hnone : ∃ t : Fin L, toeplitzIter w k ((pos % P + t.1) % P) = none
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmodP, hnone⟩)
        · push Not at hnone
          refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmodP, fun t ↦ ?_⟩)
          have hmod_step : toeplitzIter w k (pos % P + t.1) =
              toeplitzIter w k ((pos % P + t.1) % P) := by
            have hdiv_t := Nat.div_add_mod (pos % P + t.1) P
            conv_lhs => rw [← hdiv_t, Nat.add_comm (P * _), mul_comm P _,
              toeplitzIter_add_mul_period hwne]
          have hsome : (toeplitzIter w k (pos % P + t.1)).isSome := by
            rw [hmod_step]
            exact Option.isSome_iff_ne_none.mpr (hnone t)
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
          have hshift : toeplitzIter w k (pos + t.1) = some b := by
            rw [show pos + t.1 = (pos % P + t.1) + (pos / P) * P by
              have hdm := Nat.div_add_mod pos P
              rw [mul_comm P (pos / P)] at hdm
              omega, toeplitzIter_add_mul_period hwne]
            exact hb
          have hxb : x (pos + t.1) = b := toeplitzIter_eq_some_toeplitzWord hw b hshift
          have hxu : x (pos + t.1) = u[t.1] := by
            have h0 := congrArg (·[t.1]?) hpos.2.2
            rw [List.getElem?_eq_getElem (by rw [List.length_infSlice]; exact t.isLt),
              List.getElem?_eq_getElem t.isLt, List.getElem_infSlice, Option.some.injEq] at h0
            exact h0
          rwa [← hxb, hxu] at hb
      · rw [mul_comm, Nat.div_add_mod]
    calc ((Finset.range n).filter (fun i ↦ i + L ≤ n ∧ List.infSlice x i L = u)).card
        ≤ target.card := Finset.card_le_card hsub
      _ ≤ ((Finset.range (m₂ + 1)) ×ˢ (iterFactorSet w k u ∪ B)).card := Finset.card_image_le
      _ = (m₂ + 1) * (iterFactorSet w k u ∪ B).card := by
          rw [Finset.card_product, Finset.card_range]
      _ ≤ (m₂ + 1) * ((iterFactorSet w k u).card + B.card) :=
          Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
  have hfreq_eq : wordFrequency u (List.infPrefix x n) =
      (wordOccurrenceCount u (List.infPrefix x n) : ℝ) / (n : ℝ) := by
    rw [wordFrequency_def, List.length_infPrefix]
  have hm₁_real : (n : ℝ) - ((2 * P + L : ℕ) : ℝ) ≤ (m₁ : ℝ) * (P : ℝ) := by
    have h1 : n < (m₁ + 1) * P + (P + L) := by omega
    have h2 : n < m₁ * P + (2 * P + L) := by
      rw [Nat.add_one_mul] at h1; omega
    have h3 : (n : ℝ) < (m₁ : ℝ) * (P : ℝ) + ((2 * P + L : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hm₂_real : ((m₂ : ℝ) + 1) * (P : ℝ) ≤ (n : ℝ) + (P : ℝ) := by
    have hm₂_le : m₂ * P ≤ n := Nat.div_mul_le_self n P
    have : (m₂ + 1) * P ≤ n + P := by rw [Nat.add_one_mul]; omega
    exact_mod_cast this
  have herr_n : ((2 * P + L : ℕ) : ℝ) / (n : ℝ) < ε / 8 :=
    (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < N)
      (by exact_mod_cast hn)).trans_lt hN.2
  have herr_nonneg : 0 ≤ ((2 * P + L : ℕ) : ℝ) / (n : ℝ) := by positivity
  have hP_n : (P : ℝ) / (n : ℝ) < ε / 8 := by
    have hle : (P : ℝ) ≤ ((2 * P + L : ℕ) : ℝ) := by exact_mod_cast (by omega : P ≤ 2 * P + L)
    exact (div_le_div_of_nonneg_right hle hn_real.le).trans_lt herr_n
  have hP_n_nonneg : 0 ≤ (P : ℝ) / (n : ℝ) := by positivity
  have hf_le1 : f k ≤ 1 := hf_le_one k
  have hf_nonneg : 0 ≤ f k := by dsimp only [f]; positivity
  have hlow : μ - ε < wordFrequency u (List.infPrefix x n) := by
    rw [hfreq_eq]
    have h1 : ((m₁ : ℝ) * ((iterFactorSet w k u).card : ℝ)) / (n : ℝ) ≤
        (wordOccurrenceCount u (List.infPrefix x n) : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hocc_lower) hn_real.le
    have h2 : ((m₁ : ℝ) * (P : ℝ) / (n : ℝ)) * f k =
        ((m₁ : ℝ) * ((iterFactorSet w k u).card : ℝ)) / (n : ℝ) := by
      dsimp only [f]
      change ((m₁ : ℝ) * (P : ℝ) / (n : ℝ)) * (((iterFactorSet w k u).card : ℝ) / (P : ℝ)) = _
      field_simp [hP_real.ne', hn_real.ne']
    have h3 : 1 - ((2 * P + L : ℕ) : ℝ) / (n : ℝ) ≤ (m₁ : ℝ) * (P : ℝ) / (n : ℝ) := by
      rw [one_sub_div hn_real.ne']
      exact div_le_div_of_nonneg_right hm₁_real hn_real.le
    have h4 : (1 - ((2 * P + L : ℕ) : ℝ) / (n : ℝ)) * f k ≤
        ((m₁ : ℝ) * (P : ℝ) / (n : ℝ)) * f k :=
      mul_le_mul_of_nonneg_right h3 hf_nonneg
    have h5 : ((2 * P + L : ℕ) : ℝ) / (n : ℝ) * f k ≤ ((2 * P + L : ℕ) : ℝ) / (n : ℝ) :=
      mul_le_of_le_one_right herr_nonneg hf_le1
    linarith
  have hupp : wordFrequency u (List.infPrefix x n) < μ + ε := by
    rw [hfreq_eq]
    have hB_real : (B.card : ℝ) / (P : ℝ) ≤ (L : ℝ) * ((q : ℝ) / (p : ℝ)) ^ k := by
      rw [← hpow_ratio k]
      have hB_le : (B.card : ℝ) ≤ (H : ℝ) * (L : ℝ) := by exact_mod_cast hB_card
      calc (B.card : ℝ) / (P : ℝ) ≤ ((H : ℝ) * (L : ℝ)) / (P : ℝ) :=
            div_le_div_of_nonneg_right hB_le hP_real.le
        _ = (L : ℝ) * ((H : ℝ) / (P : ℝ)) := by ring
    have hB_lt_eps : (B.card : ℝ) / (P : ℝ) < ε / 4 :=
      hB_real.trans_lt (hk_gap.trans_le (min_le_left _ _))
    have hB_lt_one : (B.card : ℝ) / (P : ℝ) < 1 :=
      hB_real.trans_lt (hk_gap.trans_le (min_le_right _ _))
    have hsum_le : f k + (B.card : ℝ) / (P : ℝ) < μ + ε / 4 := by linarith
    have hsum_nonneg : 0 ≤ f k + (B.card : ℝ) / (P : ℝ) := by positivity
    have hsum_bd : f k + (B.card : ℝ) / (P : ℝ) ≤ 2 := by linarith
    have h1 : (wordOccurrenceCount u (List.infPrefix x n) : ℝ) / (n : ℝ) ≤
        (((m₂ : ℝ) + 1) * (((iterFactorSet w k u).card : ℝ) + (B.card : ℝ))) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hocc_upper) hn_real.le
    have h2 : (((m₂ : ℝ) + 1) * (P : ℝ) / (n : ℝ)) * (f k + (B.card : ℝ) / (P : ℝ)) =
        (((m₂ : ℝ) + 1) * (((iterFactorSet w k u).card : ℝ) + (B.card : ℝ))) / (n : ℝ) := by
      dsimp only [f]
      change (((m₂ : ℝ) + 1) * (P : ℝ) / (n : ℝ)) *
        (((iterFactorSet w k u).card : ℝ) / (P : ℝ) + (B.card : ℝ) / (P : ℝ)) = _
      field_simp [hP_real.ne', hn_real.ne']
    have h3 : ((m₂ : ℝ) + 1) * (P : ℝ) / (n : ℝ) ≤ 1 + (P : ℝ) / (n : ℝ) := by
      rw [one_add_div hn_real.ne']
      exact div_le_div_of_nonneg_right hm₂_real hn_real.le
    have h4 : (((m₂ : ℝ) + 1) * (P : ℝ) / (n : ℝ)) * (f k + (B.card : ℝ) / (P : ℝ)) ≤
        (1 + (P : ℝ) / (n : ℝ)) * (f k + (B.card : ℝ) / (P : ℝ)) :=
      mul_le_mul_of_nonneg_right h3 hsum_nonneg
    have h5 : (P : ℝ) / (n : ℝ) * (f k + (B.card : ℝ) / (P : ℝ)) ≤ (P : ℝ) / (n : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hsum_bd hP_n_nonneg
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Frequencies

end InfiniteWord
