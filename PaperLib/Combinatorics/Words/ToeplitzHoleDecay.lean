module

public import PaperLib.Combinatorics.Words.Toeplitz

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-!
# Window Hole Decay and Complexity Upper Bounds for Regular Toeplitz Words

Establishes geometric hole decay in finite windows and polynomial upper bounds on the one-sided
subword complexity `InfiniteWord.oneSidedComplexity` of regular `(p, q)`-Toeplitz infinite words
`toeplitzWord w hw` (`HasToeplitzHead w`, so `q = toeplitzHoleCount w < p = w.length`), following
Cassaigne–Karhumäki (1997):

- **Window hole decay** (`toeplitzWindowHoleCount_toeplitzIter_le`): every contiguous window of
  length `n` in `toeplitzIter w k` has at most `(q / p)^k * n + q` unfilled holes.
- **Periodic upper bound** (`oneSidedComplexity_toeplitzWord_le_of_holeCount_eq_zero`): when
  `q = 0`, `oneSidedComplexity (toeplitzWord w hw) n ≤ p` for all `n`.
- **Sharp polynomial upper bound** (`oneSidedComplexity_toeplitzWord_le`,
  `oneSidedComplexity_toeplitzWord_le_log_length`): when `0 < q < p`, for all `n ≥ 1`,
  `oneSidedComplexity (toeplitzWord w hw) n ≤ (d * (#α)^(p / q + q)) * n^r` with sharp exponent
  `r = log(p / gcd(p, q)) / log(p / q)` (and coarse exponent `log p / log(p / q)`).
-/

@[expose] public section

universe u

namespace InfiniteWord

section HoleDecayAndUpperBound

variable {α : Type u}

/-- Number of unfilled holes `none` of `u : ℕ → Option α` in the half-open window `[i, i + n)`. -/
def toeplitzWindowHoleCount (u : ℕ → Option α) (i n : ℕ) : ℕ :=
  ((Finset.Ico i (i + n)).filter (fun j ↦ u j = none)).card

theorem toeplitzWindowHoleCount_def (u : ℕ → Option α) (i n : ℕ) :
    toeplitzWindowHoleCount u i n = ((Finset.Ico i (i + n)).filter (fun j ↦ u j = none)).card :=
  rfl

@[simp]
theorem toeplitzWindowHoleCount_zero (u : ℕ → Option α) (i : ℕ) :
    toeplitzWindowHoleCount u i 0 = 0 := by
  simp [toeplitzWindowHoleCount_def]

theorem toeplitzWindowHoleCount_eq_sub_toeplitzHoleRank (u : ℕ → Option α) (i n : ℕ) :
    toeplitzWindowHoleCount u i n = toeplitzHoleRank u (i + n) - toeplitzHoleRank u i := by
  classical
  have hpart : Finset.range (i + n) = Finset.range i ∪ Finset.Ico i (i + n) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range i) (Finset.Ico i (i + n)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  have hcard :
      toeplitzHoleRank u (i + n) = toeplitzHoleRank u i + toeplitzWindowHoleCount u i n := by
    rw [toeplitzHoleRank_def, toeplitzHoleRank_def, toeplitzWindowHoleCount_def, hpart,
      Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
  omega

private lemma card_filter_patternRepeat_Ico_len {w : List (Option α)} (hw : w ≠ []) (a : ℕ) :
    ((Finset.Ico a (a + w.length)).filter (fun j ↦ toeplitzPatternRepeat w j = none)).card =
      toeplitzHoleCount w := by
  classical
  have hpart : Finset.range (a + w.length) = Finset.range a ∪ Finset.Ico a (a + w.length) := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a (a + w.length)) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_range, Finset.mem_Ico]; omega
  have hcard :
      toeplitzHoleRank (toeplitzPatternRepeat w) (a + w.length) =
        toeplitzHoleRank (toeplitzPatternRepeat w) a +
          ((Finset.Ico a (a + w.length)).filter
            (fun j ↦ toeplitzPatternRepeat w j = none)).card := by
    rw [toeplitzHoleRank_def, toeplitzHoleRank_def, hpart, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
  have hper := toeplitzHoleRank_patternRepeat hw (a + w.length)
  have hr := toeplitzHoleRank_patternRepeat hw a
  have hp : 0 < w.length := List.length_pos_of_ne_nil hw
  rw [Nat.add_div_right _ hp, Nat.add_mod_right, Nat.add_one_mul] at hper
  omega

private lemma mul_windowHoleCount_patternRepeat_le {w : List (Option α)} (hw : w ≠ [])
    (hq : toeplitzHoleCount w ≤ w.length) (r M : ℕ) :
    w.length * toeplitzWindowHoleCount (toeplitzPatternRepeat w) r M ≤
      toeplitzHoleCount w * M + toeplitzHoleCount w * (w.length - toeplitzHoleCount w) := by
  classical
  let p := w.length
  let q := toeplitzHoleCount w
  have hp : 0 < p := List.length_pos_of_ne_nil hw
  let a := M / p
  let b := M % p
  have hM : a * p + b = M := by rw [mul_comm]; exact Nat.div_add_mod M p
  have hb_lt : b < p := Nat.mod_lt M hp
  have hdecomp : ∀ m : ℕ,
      toeplitzWindowHoleCount (toeplitzPatternRepeat w) r (m * p + b) =
        m * q + toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + m * p) b := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hpart : Finset.Ico r (r + ((m + 1) * p + b)) =
          Finset.Ico r (r + p) ∪ Finset.Ico (r + p) (r + ((m + 1) * p + b)) := by
        ext j; simp only [Finset.mem_union, Finset.mem_Ico, Nat.add_one_mul]; omega
      have hdisj : Disjoint (Finset.Ico r (r + p))
          (Finset.Ico (r + p) (r + ((m + 1) * p + b))) := by
        rw [Finset.disjoint_left]; simp only [Finset.mem_Ico]; omega
      have hshift : ((Finset.Ico (r + p) (r + ((m + 1) * p + b))).filter
            (fun j ↦ toeplitzPatternRepeat w j = none)).card =
          toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + p) (m * p + b) := by
        rw [toeplitzWindowHoleCount_def, show r + p + (m * p + b) = r + ((m + 1) * p + b) by
          rw [Nat.add_one_mul]; ring]
      have hper_count :
          ((Finset.Ico r (r + p)).filter (fun j ↦ toeplitzPatternRepeat w j = none)).card = q :=
        card_filter_patternRepeat_Ico_len hw r
      have hmod_count : toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + p) (m * p + b) =
          toeplitzWindowHoleCount (toeplitzPatternRepeat w) r (m * p + b) := by
        rw [toeplitzWindowHoleCount_def, toeplitzWindowHoleCount_def]
        refine Finset.card_bij (fun j _ ↦ j - p) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [← hj.2]
          conv_rhs => rw [show j = (j - p) + p by omega, toeplitzPatternRepeat_add_length]
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj
          refine ⟨j + p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩,
            by omega⟩
          rw [toeplitzPatternRepeat_add_length]; exact hj.2
      rw [toeplitzWindowHoleCount_def, hpart, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hper_count, hshift]
      have hrec : toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + p) (m * p + b) =
          m * q + toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + m * p) b := by
        rw [hmod_count, ih]
      have hshift_eq : toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + m * p) b =
          toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + (m + 1) * p) b := by
        rw [toeplitzWindowHoleCount_def, toeplitzWindowHoleCount_def]
        refine Finset.card_bij (fun j _ ↦ j + p) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
          refine ⟨⟨by rw [Nat.add_one_mul]; omega, by rw [Nat.add_one_mul]; omega⟩, ?_⟩
          rw [toeplitzPatternRepeat_add_length]; exact hj.2
        · intro j₁ _ j₂ _ heq; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj
          have hmem : j - p ∈ Finset.Ico (r + m * p) (r + m * p + b) :=
            Finset.mem_Ico.mpr ⟨by rw [Nat.add_one_mul] at hj; omega,
              by rw [Nat.add_one_mul] at hj; omega⟩
          refine ⟨j - p, Finset.mem_filter.mpr ⟨hmem, ?_⟩, by rw [Nat.add_one_mul] at hj; omega⟩
          rw [← hj.2]
          conv_rhs => rw [show j = (j - p) + p by rw [Nat.add_one_mul] at hj; omega,
            toeplitzPatternRepeat_add_length]
      rw [hrec, hshift_eq, Nat.add_one_mul]; ring
  have hrem_le_b : toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + a * p) b ≤ b := by
    rw [toeplitzWindowHoleCount_def]
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using
      Finset.card_filter_le (Finset.Ico (r + a * p) (r + a * p + b)) _
  have hrem_le_q : toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + a * p) b ≤ q := by
    dsimp only [p, q] at hb_lt ⊢
    rw [toeplitzWindowHoleCount_def, ← card_filter_patternRepeat_Ico_len hw (r + a * w.length)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right
      (by omega)))
  have hsplit : toeplitzWindowHoleCount (toeplitzPatternRepeat w) r M =
      a * q + toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + a * p) b := by
    rw [← hM, hdecomp a]
  rw [hsplit, Nat.mul_add]
  have hrem_ineq :
      p * toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + a * p) b ≤
        b * q + q * (p - q) := by
    by_cases hbq : b ≤ q
    · exact (Nat.mul_le_mul_left p hrem_le_b).trans (by nlinarith [Nat.sub_add_cancel hq])
    · exact (Nat.mul_le_mul_left p hrem_le_q).trans (by nlinarith [Nat.sub_add_cancel hq])
  calc p * (a * q) + p * toeplitzWindowHoleCount (toeplitzPatternRepeat w) (r + a * p) b
      ≤ p * (a * q) + (b * q + q * (p - q)) := Nat.add_le_add_left hrem_ineq _
    _ = q * (a * p + b) + q * (p - q) := by ring
    _ = q * M + q * (p - q) := by rw [hM]

private lemma windowHoleCount_toeplitzIter_succ_le {w : List (Option α)} (hw : HasToeplitzHead w)
    (k i n : ℕ) :
    w.length * toeplitzWindowHoleCount (toeplitzIter w (k + 1)) i n ≤
      toeplitzHoleCount w * toeplitzWindowHoleCount (toeplitzIter w k) i n +
        toeplitzHoleCount w * (w.length - toeplitzHoleCount w) := by
  classical
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
  have hq : toeplitzHoleCount w ≤ w.length := (toeplitzHoleCount_lt_length hw).le
  let r₀ := toeplitzHoleRank (toeplitzIter w k) i
  let M := toeplitzWindowHoleCount (toeplitzIter w k) i n
  have hM_eq : toeplitzHoleRank (toeplitzIter w k) (i + n) = r₀ + M := by
    have h := toeplitzWindowHoleCount_eq_sub_toeplitzHoleRank (toeplitzIter w k) i n
    have hm := toeplitzHoleRank_mono (toeplitzIter w k) (show i ≤ i + n by omega)
    dsimp only [r₀, M] at *; omega
  have hcard_eq : toeplitzWindowHoleCount (toeplitzIter w (k + 1)) i n =
      toeplitzWindowHoleCount (toeplitzPatternRepeat w) r₀ M := by
    rw [toeplitzWindowHoleCount_def, toeplitzWindowHoleCount_def]
    refine Finset.card_bij (fun j _ ↦ toeplitzHoleRank (toeplitzIter w k) j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      rw [toeplitzIter_succ, toeplitzStep_def] at hj
      cases hj_eq : toeplitzIter w k j with
      | some a => simp [hj_eq] at hj
      | none =>
        rw [hj_eq] at hj
        have hr_ge : r₀ ≤ toeplitzHoleRank (toeplitzIter w k) j :=
          toeplitzHoleRank_mono _ hj.1.1
        have hr_lt : toeplitzHoleRank (toeplitzIter w k) j < r₀ + M := by
          rw [← hM_eq]
          have hsucc : toeplitzHoleRank (toeplitzIter w k) (j + 1) =
              toeplitzHoleRank (toeplitzIter w k) j + 1 := by
            simp [toeplitzHoleRank_succ, hj_eq]
          exact lt_of_lt_of_le (by omega)
            (toeplitzHoleRank_mono _ (by omega : j + 1 ≤ i + n))
        exact ⟨⟨hr_ge, hr_lt⟩, hj.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
      rw [toeplitzIter_succ, toeplitzStep_def] at hj₁ hj₂
      have h1 : toeplitzIter w k j₁ = none := by
        cases h : toeplitzIter w k j₁ <;> simp [h] at hj₁ ⊢
      have h2 : toeplitzIter w k j₂ = none := by
        cases h : toeplitzIter w k j₂ <;> simp [h] at hj₂ ⊢
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have hs : toeplitzHoleRank (toeplitzIter w k) (j₁ + 1) =
            toeplitzHoleRank (toeplitzIter w k) j₁ + 1 := by simp [toeplitzHoleRank_succ, h1]
        have hm := toeplitzHoleRank_mono (toeplitzIter w k) (show j₁ + 1 ≤ j₂ from hlt); omega
      · rfl
      · have hs : toeplitzHoleRank (toeplitzIter w k) (j₂ + 1) =
            toeplitzHoleRank (toeplitzIter w k) j₂ + 1 := by simp [toeplitzHoleRank_succ, h2]
        have hm := toeplitzHoleRank_mono (toeplitzIter w k) (show j₂ + 1 ≤ j₁ from hgt); omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ico] at ht
      have ht_lt : t < toeplitzHoleRank (toeplitzIter w k) (i + n) := by omega
      have hbij := bijOn_toeplitzHoleRank_filter_range (toeplitzIter w k) (i + n)
      obtain ⟨j, hj_mem, hj_rank⟩ :=
        hbij.surjOn (Finset.mem_coe.mpr (Finset.mem_range.mpr ht_lt))
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hj_mem
      have hj_ge : i ≤ j := by
        by_contra hlt
        have hsucc : toeplitzHoleRank (toeplitzIter w k) (j + 1) =
            toeplitzHoleRank (toeplitzIter w k) j + 1 := by
          simp [toeplitzHoleRank_succ, hj_mem.2]
        have hm := toeplitzHoleRank_mono (toeplitzIter w k) (show j + 1 ≤ i by omega)
        dsimp only [r₀] at ht; omega
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj_ge, hj_mem.1⟩, ?_⟩, hj_rank⟩
      rw [toeplitzIter_succ, toeplitzStep_def, hj_mem.2, hj_rank]; exact ht.2
  rw [hcard_eq]
  exact mul_windowHoleCount_patternRepeat_le hwne hq r₀ M

/-- **Window hole decay**: for any pattern `w` satisfying `HasToeplitzHead w`, the number of
unfilled holes in any window `[i, i + n)` of `toeplitzIter w k` is bounded by
`(q / p) ^ k * n + q`. -/
theorem toeplitzWindowHoleCount_toeplitzIter_le {w : List (Option α)} (hw : HasToeplitzHead w)
    (k i n : ℕ) :
    (toeplitzWindowHoleCount (toeplitzIter w k) i n : ℝ) ≤
      ((toeplitzHoleCount w : ℝ) / (w.length : ℝ)) ^ k * (n : ℝ) + (toeplitzHoleCount w : ℝ) := by
  let p := w.length
  let q := toeplitzHoleCount w
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast length_pos_of_hasToeplitzHead hw
  have hq_le : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast (toeplitzHoleCount_lt_length hw).le
  have hstep : ∀ m : ℕ,
      (toeplitzWindowHoleCount (toeplitzIter w m) i n : ℝ) ≤
        ((q : ℝ) / (p : ℝ)) ^ m * (n : ℝ) +
          (q : ℝ) * (1 - ((q : ℝ) / (p : ℝ)) ^ m) := by
    intro m
    induction m with
    | zero =>
      have h0 : toeplitzWindowHoleCount (toeplitzIter w 0) i n = n := by
        classical
        rw [toeplitzWindowHoleCount_def]
        have hf : (Finset.Ico i (i + n)).filter (fun j ↦ toeplitzIter w 0 j = none) =
            Finset.Ico i (i + n) := by
          ext j; simp [toeplitzIter_zero]
        rw [hf, Nat.card_Ico, Nat.add_sub_cancel_left]
      simp [h0]
    | succ m ih =>
      have hnat := windowHoleCount_toeplitzIter_succ_le hw m i n
      have hsub : ((w.length - q : ℕ) : ℝ) = (p : ℝ) - (q : ℝ) := by
        exact_mod_cast Nat.cast_sub (toeplitzHoleCount_lt_length hw).le
      have hreal : (p : ℝ) * (toeplitzWindowHoleCount (toeplitzIter w (m + 1)) i n : ℝ) ≤
          (q : ℝ) * (toeplitzWindowHoleCount (toeplitzIter w m) i n : ℝ) +
            (q : ℝ) * ((p : ℝ) - (q : ℝ)) := by
        have hcast : ((w.length * toeplitzWindowHoleCount (toeplitzIter w (m + 1)) i n : ℕ) : ℝ) ≤
            ((q * toeplitzWindowHoleCount (toeplitzIter w m) i n +
              q * (w.length - q) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [p, q, hsub] using hcast
      have hdiv : (toeplitzWindowHoleCount (toeplitzIter w (m + 1)) i n : ℝ) ≤
          ((q : ℝ) / (p : ℝ)) * (toeplitzWindowHoleCount (toeplitzIter w m) i n : ℝ) +
            (q : ℝ) * (1 - (q : ℝ) / (p : ℝ)) := by
        have h1 : (toeplitzWindowHoleCount (toeplitzIter w (m + 1)) i n : ℝ) ≤
            ((q : ℝ) * (toeplitzWindowHoleCount (toeplitzIter w m) i n : ℝ) +
              (q : ℝ) * ((p : ℝ) - (q : ℝ))) / (p : ℝ) :=
          (le_div_iff₀' hp_pos).mpr hreal
        have h2 : ((q : ℝ) * (toeplitzWindowHoleCount (toeplitzIter w m) i n : ℝ) +
              (q : ℝ) * ((p : ℝ) - (q : ℝ))) / (p : ℝ) =
            ((q : ℝ) / (p : ℝ)) * (toeplitzWindowHoleCount (toeplitzIter w m) i n : ℝ) +
              (q : ℝ) * (1 - (q : ℝ) / (p : ℝ)) := by
          field_simp [hp_pos.ne']
        exact h1.trans_eq h2
      have hqp_nonneg : 0 ≤ (q : ℝ) / (p : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left ih hqp_nonneg
      have hcomb :
          ((q : ℝ) / (p : ℝ)) * (((q : ℝ) / (p : ℝ)) ^ m * (n : ℝ) +
              (q : ℝ) * (1 - ((q : ℝ) / (p : ℝ)) ^ m)) +
            (q : ℝ) * (1 - (q : ℝ) / (p : ℝ)) =
          ((q : ℝ) / (p : ℝ)) ^ (m + 1) * (n : ℝ) +
            (q : ℝ) * (1 - ((q : ℝ) / (p : ℝ)) ^ (m + 1)) := by
        rw [pow_succ']
        ring
      exact hdiv.trans ((add_le_add hmul le_rfl).trans_eq hcomb)
  have hle1 : 0 ≤ ((q : ℝ) / (p : ℝ)) ^ k := by positivity
  have h1 : (q : ℝ) * (1 - ((q : ℝ) / (p : ℝ)) ^ k) ≤ (q : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
  exact (hstep k).trans (add_le_add le_rfl h1)

/-- When `toeplitzHoleCount w = 0`, the subword complexity of `toeplitzWord w hw` is bounded by
`w.length`. -/
theorem oneSidedComplexity_toeplitzWord_le_of_holeCount_eq_zero {w : List (Option α)}
    (hw : HasToeplitzHead w) (hq : toeplitzHoleCount w = 0) (n : ℕ) :
    oneSidedComplexity (toeplitzWord w hw) n ≤ w.length := by
  classical
  let x := toeplitzWord w hw
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
  have hp : 0 < w.length := length_pos_of_hasToeplitzHead hw
  have hper_x : ∀ i : ℕ, x (i + w.length) = x i := by
    have hx : ∀ i : ℕ, some (x i) = toeplitzPatternRepeat w i := fun i ↦ by
      have hsome : ∃ a, toeplitzPatternRepeat w i = some a := by
        simp only [toeplitzPatternRepeat_def, hwne, ↓reduceDIte]
        have hlt : i % w.length < w.length := Nat.mod_lt i hp
        cases h : w[i % w.length] with
        | some a => exact ⟨a, rfl⟩
        | none =>
          have hpos : 0 < w.countP Option.isNone :=
            List.countP_pos_iff.mpr ⟨none, h ▸ List.getElem_mem hlt, Option.isNone_none⟩
          rw [← toeplitzHoleCount_def, hq] at hpos
          omega
      obtain ⟨a, ha⟩ := hsome
      rw [show x i = toeplitzWord w hw i from rfl, toeplitzWord_step hw i, ha]
    intro i
    exact Option.some.inj (by rw [hx, hx, toeplitzPatternRepeat_add_length])
  have hmod : ∀ i : ℕ, infSlice x i n = infSlice x (i % w.length) n := fun i ↦ by
    refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
    rw [length_infSlice] at ht₁
    rw [getElem_infSlice, getElem_infSlice]
    have hmul : ∀ m s : ℕ, x (s + m * w.length) = x s := fun m s ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.add_one_mul, ← Nat.add_assoc, hper_x, ih]
    have hdiv := Nat.div_add_mod i w.length
    rw [mul_comm] at hdiv
    rw [show i + t = (i % w.length + t) + (i / w.length) * w.length by omega, hmul]
  have hsub : oneSidedLanguageOfLength x n ⊆
      (fun r : Fin w.length ↦ infSlice x r.1 n) '' Set.univ := by
    rintro u ⟨i, rfl⟩
    exact ⟨⟨i % w.length, Nat.mod_lt i hp⟩, Set.mem_univ _, (hmod i).symm⟩
  calc oneSidedComplexity x n
      ≤ ((fun r : Fin w.length ↦ infSlice x r.1 n) '' Set.univ).ncard :=
        Set.ncard_le_ncard hsub ((Set.finite_univ).image _)
    _ ≤ (Set.univ : Set (Fin w.length)).ncard := Set.ncard_image_le Set.finite_univ
    _ = w.length := by simp

private lemma oneSidedComplexity_toeplitzWord_le_iter_bound [Fintype α]
    {w : List (Option α)} (hw : HasToeplitzHead w) (k n M : ℕ)
    (hM : ∀ r < toeplitzPeriod w k, toeplitzWindowHoleCount (toeplitzIter w k) r n ≤ M) :
    oneSidedComplexity (toeplitzWord w hw) n ≤ toeplitzPeriod w k * Fintype.card α ^ M := by
  classical
  let x := toeplitzWord w hw
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
  let P := toeplitzPeriod w k
  have hP : 0 < P := toeplitzPeriod_pos hwne k
  let holeIndices (r : Fin P) : Finset ℕ :=
    (Finset.range n).filter (fun t ↦ toeplitzIter w k (r.1 + t) = none)
  have hcard_holes : ∀ r : Fin P, (holeIndices r).card ≤ M := by
    intro r
    have hbij : (holeIndices r).card = toeplitzWindowHoleCount (toeplitzIter w k) r.1 n := by
      rw [toeplitzWindowHoleCount_def]
      refine Finset.card_bij (fun t _ ↦ r.1 + t) ?_ ?_ ?_
      · intro t ht
        simp only [holeIndices, Finset.mem_filter, Finset.mem_range] at ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ht.2⟩
      · intro t₁ _ t₂ _ heq; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        refine ⟨j - r.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        simpa [show r.1 + (j - r.1) = j by omega] using hj.2
    rw [hbij]
    exact hM r.1 r.isLt
  let fiber (r : Fin P) : Set (List α) :=
    {u | ∃ i : ℕ, i % P = r.1 ∧ infSlice x i n = u}
  have hsub_fin : ∀ r : Fin P, (fiber r).Finite := fun _ ↦
    (oneSidedLanguageOfLength_finite x n).subset fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩
  have hpos_card : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x 0⟩
  have hfiber_card : ∀ r : Fin P, (fiber r).ncard ≤ Fintype.card α ^ M := by
    intro r
    let injMap (u : List α) (t : holeIndices r) : α := u.getD t.1 (x 0)
    have hinj : (fiber r).InjOn injMap := by
      rintro u₁ ⟨i₁, hi₁_mod, rfl⟩ u₂ ⟨i₂, hi₂_mod, rfl⟩ heq
      refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
      rw [length_infSlice] at ht₁ ht₂
      rw [getElem_infSlice, getElem_infSlice]
      by_cases hnone : toeplitzIter w k (r.1 + t) = none
      · have ht_mem : t ∈ holeIndices r :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht₁, hnone⟩
        have hfun := congrFun heq ⟨t, ht_mem⟩
        dsimp only [injMap] at hfun
        have hg₁ : (infSlice x i₁ n).getD t (x 0) = x (i₁ + t) := by
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [ht₁] : t < (infSlice x i₁ n).length),
            getElem_infSlice, Option.getD_some]
        have hg₂ : (infSlice x i₂ n).getD t (x 0) = x (i₂ + t) := by
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [ht₂] : t < (infSlice x i₂ n).length),
            getElem_infSlice, Option.getD_some]
        rw [hg₁, hg₂] at hfun
        exact hfun
      · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hnone
        have hstep1 : toeplitzIter w k (i₁ + t) = some a := by
          have hdiv := Nat.div_add_mod i₁ P
          rw [mul_comm] at hdiv
          rw [show i₁ + t = (r.1 + t) + (i₁ / P) * P by omega,
            toeplitzIter_add_mul_period hwne]
          exact ha
        have hstep2 : toeplitzIter w k (i₂ + t) = some a := by
          have hdiv := Nat.div_add_mod i₂ P
          rw [mul_comm] at hdiv
          rw [show i₂ + t = (r.1 + t) + (i₂ / P) * P by omega,
            toeplitzIter_add_mul_period hwne]
          exact ha
        change toeplitzWord w hw (i₁ + t) = toeplitzWord w hw (i₂ + t)
        rw [toeplitzIter_eq_some_toeplitzWord hw a hstep1,
          toeplitzIter_eq_some_toeplitzWord hw a hstep2]
    calc (fiber r).ncard
        = (injMap '' fiber r).ncard := (hinj.ncard_image).symm
      _ ≤ (Set.univ : Set (holeIndices r → α)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = Fintype.card α ^ (holeIndices r).card := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]
      _ ≤ Fintype.card α ^ M :=
          Nat.pow_le_pow_right hpos_card (hcard_holes r)
  have hunion : oneSidedLanguageOfLength x n ⊆ ⋃ r : Fin P, fiber r := by
    rintro u ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨⟨i % P, Nat.mod_lt i hP⟩, i, rfl, hi⟩
  have hfin_u : (⋃ r : Fin P, fiber r).Finite := Set.finite_iUnion hsub_fin
  have hle_sum : (⋃ r : Fin P, fiber r).ncard ≤ ∑ r : Fin P, (fiber r).ncard := by
    have htofin : (⋃ r : Fin P, fiber r).ncard =
        (Finset.univ.biUnion fun r : Fin P ↦ (hsub_fin r).toFinset).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext u
      simp
    rw [htofin]
    refine (Finset.card_biUnion_le).trans ?_
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [← Set.ncard_coe_finset, (hsub_fin r).coe_toFinset]
  calc oneSidedComplexity x n
      ≤ (⋃ r : Fin P, fiber r).ncard := Set.ncard_le_ncard hunion hfin_u
    _ ≤ ∑ r : Fin P, (fiber r).ncard := hle_sum
    _ ≤ ∑ _r : Fin P, Fintype.card α ^ M := Finset.sum_le_sum fun r _ ↦ hfiber_card r
    _ = P * Fintype.card α ^ M := by simp

private lemma exists_pow_interval_of_gt_one {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, α ^ k ≤ (n : ℝ) ∧ (n : ℝ) < α ^ (k + 1) := by
  have hex : ∃ m : ℕ, (n : ℝ) < α ^ m := pow_unbounded_of_one_lt (n : ℝ) hα
  let m := Nat.find hex
  have hm_spec : (n : ℝ) < α ^ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, pow_zero] at hm_spec
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_prev : α ^ (m - 1) ≤ (n : ℝ) := by
    by_contra hlt
    have hm_min := Nat.find_min hex (show m - 1 < m by omega)
    exact hm_min (lt_of_not_ge hlt)
  refine ⟨m - 1, hm_prev, ?_⟩
  rwa [show m - 1 + 1 = m by omega]

/-- **Upper subword complexity bound for `(p, q)`-Toeplitz words**: when `0 < q < p`, let
`d = gcd(p, q)` and `r = log(p / d) / log(p / q)`. Then for every `n ≥ 1`,
`oneSidedComplexity (toeplitzWord w hw) n ≤ (d * (#α)^(p / q + q)) * n^r`. -/
theorem oneSidedComplexity_toeplitzWord_le [Fintype α] {w : List (Option α)}
    (hw : HasToeplitzHead w) (hq : 0 < toeplitzHoleCount w) {n : ℕ} (hn : 1 ≤ n) :
    (oneSidedComplexity (toeplitzWord w hw) n : ℝ) ≤
      ((w.length.gcd (toeplitzHoleCount w) : ℝ) *
        (Fintype.card α : ℝ) ^ (w.length / toeplitzHoleCount w + toeplitzHoleCount w)) *
        (n : ℝ) ^ (Real.log ((w.length / w.length.gcd (toeplitzHoleCount w) : ℕ) : ℝ) /
          Real.log ((w.length : ℝ) / (toeplitzHoleCount w : ℝ))) := by
  let p := w.length
  let q := toeplitzHoleCount w
  let d := p.gcd q
  let p' := p / d
  let q' := q / d
  have hp_pos : 0 < p := length_pos_of_hasToeplitzHead hw
  have hqp : q < p := toeplitzHoleCount_lt_length hw
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp_pos
  have hp_eq : d * p' = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hq_eq : d * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hq'_pos : 0 < q' := by
    by_contra h0
    have : q' = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero] at hq_eq
    omega
  have hqp' : q' < p' := by
    by_contra hle
    have : d * p' ≤ d * q' := Nat.mul_le_mul_left d (Nat.le_of_not_lt hle)
    rw [hp_eq, hq_eq] at this
    omega
  have hq'_real : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp'_real : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast (by omega : 0 < p')
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hratio_eq : (p : ℝ) / (q : ℝ) = (p' : ℝ) / (q' : ℝ) := by
    have h1 : (p : ℝ) = (d : ℝ) * (p' : ℝ) := by exact_mod_cast hp_eq.symm
    have h2 : (q : ℝ) = (d : ℝ) * (q' : ℝ) := by exact_mod_cast hq_eq.symm
    rw [h1, h2]
    field_simp [hd_real.ne']
  have hratio_gt : 1 < (p' : ℝ) / (q' : ℝ) := by
    rw [one_lt_div hq'_real]
    exact_mod_cast hqp'
  obtain ⟨k, hk_le, hk_lt⟩ := exists_pow_interval_of_gt_one hratio_gt hn
  let M := p / q + q
  have hM_bound : ∀ r < toeplitzPeriod w k,
      toeplitzWindowHoleCount (toeplitzIter w k) r n ≤ M := by
    intro r _
    have hdec := toeplitzWindowHoleCount_toeplitzIter_le hw k r n
    have hqp_inv : ((q : ℝ) / (p : ℝ)) = ((p' : ℝ) / (q' : ℝ))⁻¹ := by
      rw [← hratio_eq, inv_div]
    have hpow_pos : (0 : ℝ) < ((p' : ℝ) / (q' : ℝ)) ^ k := by positivity
    have hmul_lt : ((q : ℝ) / (p : ℝ)) ^ k * (n : ℝ) < (p' : ℝ) / (q' : ℝ) := by
      rw [hqp_inv, inv_pow]
      rw [pow_succ] at hk_lt
      have h1 := mul_lt_mul_of_pos_left hk_lt (inv_pos.mpr hpow_pos)
      calc
        (((p' : ℝ) / (q' : ℝ)) ^ k)⁻¹ * (n : ℝ)
            < (((p' : ℝ) / (q' : ℝ)) ^ k)⁻¹ *
              (((p' : ℝ) / (q' : ℝ)) ^ k * ((p' : ℝ) / (q' : ℝ))) := h1
        _ = ((((p' : ℝ) / (q' : ℝ)) ^ k)⁻¹ * ((p' : ℝ) / (q' : ℝ)) ^ k) *
              ((p' : ℝ) / (q' : ℝ)) := by rw [mul_assoc]
        _ = (p' : ℝ) / (q' : ℝ) := by rw [inv_mul_cancel₀ hpow_pos.ne', one_mul]
    have hlt_real : (toeplitzWindowHoleCount (toeplitzIter w k) r n : ℝ) <
        (p : ℝ) / (q : ℝ) + (q : ℝ) := by
      rw [hratio_eq]; linarith
    have hmul_q : (toeplitzWindowHoleCount (toeplitzIter w k) r n : ℝ) * (q : ℝ) <
        (p : ℝ) + (q : ℝ) * (q : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hlt_real hq_real
      rwa [add_mul, div_mul_cancel₀ _ hq_real.ne'] at h1
    have hnat_lt : toeplitzWindowHoleCount (toeplitzIter w k) r n * q < p + q * q := by
      exact_mod_cast hmul_q
    have hdiv_le : toeplitzWindowHoleCount (toeplitzIter w k) r n ≤ (p + q * q - 1) / q := by
      dsimp only [p, q] at hnat_lt ⊢
      rw [Nat.le_div_iff_mul_le hq]
      omega
    have hrem_le : (p + q * q - 1) / q ≤ p / q + q := by
      have h1 : p + q * q - 1 ≤ p + q * q := Nat.sub_le _ _
      have h2 := Nat.div_le_div_right (c := q) h1
      rw [Nat.add_mul_div_right p q hq] at h2
      exact h2
    exact hdiv_le.trans hrem_le
  have hcomp_nat := oneSidedComplexity_toeplitzWord_le_iter_bound hw k n M hM_bound
  have hcomp_real : (oneSidedComplexity (toeplitzWord w hw) n : ℝ) ≤
      (d : ℝ) * (p' : ℝ) ^ k * (Fintype.card α : ℝ) ^ M := by
    have hcast : ((oneSidedComplexity (toeplitzWord w hw) n : ℕ) : ℝ) ≤
        ((toeplitzPeriod w k * Fintype.card α ^ M : ℕ) : ℝ) := by exact_mod_cast hcomp_nat
    rw [toeplitzPeriod_def] at hcast
    simpa [d, p', q, mul_assoc] using hcast
  let r := Real.log (p' : ℝ) / Real.log ((p : ℝ) / (q : ℝ))
  have hlog_ratio : 0 < Real.log ((p : ℝ) / (q : ℝ)) := by
    rw [hratio_eq]; exact Real.log_pos hratio_gt
  have hr_nonneg : 0 ≤ r := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p')))
    hlog_ratio.le
  have hr_pow : ((p : ℝ) / (q : ℝ)) ^ r = (p' : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity), mul_div_cancel₀ _ hlog_ratio.ne',
      Real.exp_log hp'_real]
  have hp'_eq : (p' : ℝ) ^ k = (((p' : ℝ) / (q' : ℝ)) ^ k) ^ r := by
    rw [← hratio_eq, ← Real.rpow_natCast ((p : ℝ) / (q : ℝ)) k,
      ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) r,
      Real.rpow_mul (by positivity), hr_pow, Real.rpow_natCast]
  have hk_rpow : (p' : ℝ) ^ k ≤ (n : ℝ) ^ r := by
    rw [hp'_eq]
    exact Real.rpow_le_rpow (by positivity) hk_le hr_nonneg
  have hcoef_nonneg : 0 ≤ (d : ℝ) * (Fintype.card α : ℝ) ^ M := by positivity
  calc (oneSidedComplexity (toeplitzWord w hw) n : ℝ)
      ≤ (d : ℝ) * (Fintype.card α : ℝ) ^ M * (p' : ℝ) ^ k := by
          nlinarith [hcomp_real]
    _ ≤ (d : ℝ) * (Fintype.card α : ℝ) ^ M * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left hk_rpow hcoef_nonneg

/-- Coarser upper bound with exponent `Real.log p / Real.log (p / q)` deduced from
`oneSidedComplexity_toeplitzWord_le`. -/
theorem oneSidedComplexity_toeplitzWord_le_log_length [Finite α] {w : List (Option α)}
    (hw : HasToeplitzHead w) (hq : 0 < toeplitzHoleCount w) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
      (oneSidedComplexity (toeplitzWord w hw) n : ℝ) ≤
        C₂ * (n : ℝ) ^ (Real.log (w.length : ℝ) /
          Real.log ((w.length : ℝ) / (toeplitzHoleCount w : ℝ))) := by
  let inst : Fintype α := Fintype.ofFinite α
  let p := w.length
  let q := toeplitzHoleCount w
  let d := p.gcd q
  let M := p / q + q
  let C₂ : ℝ := (d : ℝ) * (@Fintype.card α inst : ℝ) ^ M
  have hp_pos : 0 < p := length_pos_of_hasToeplitzHead hw
  have hqp : q < p := toeplitzHoleCount_lt_length hw
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp_pos
  have hcard_pos : 0 < @Fintype.card α inst :=
    (@Fintype.card_pos_iff α inst).mpr ⟨toeplitzWord w hw 0⟩
  have hC₂_pos : 0 < C₂ := by
    dsimp only [C₂]
    positivity
  refine ⟨C₂, hC₂_pos, fun n hn ↦ ?_⟩
  have hupp := @oneSidedComplexity_toeplitzWord_le α inst w hw hq n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ratio : 0 < Real.log ((p : ℝ) / (q : ℝ)) :=
    Real.log_pos (by rw [one_lt_div (by exact_mod_cast hq)]; exact_mod_cast hqp)
  have hpd_pos : (0 : ℝ) < ((p / d : ℕ) : ℝ) := by
    have : 0 < p / d := Nat.div_pos (Nat.gcd_le_left q hp_pos) hd_pos
    exact_mod_cast this
  have hpd_le : ((p / d : ℕ) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.div_le_self p d
  have hr_le : Real.log ((p / d : ℕ) : ℝ) / Real.log ((p : ℝ) / (q : ℝ)) ≤
      Real.log (p : ℝ) / Real.log ((p : ℝ) / (q : ℝ)) :=
    div_le_div_of_nonneg_right (Real.log_le_log hpd_pos hpd_le) hlog_ratio.le
  have hrpow_le :
      (n : ℝ) ^ (Real.log ((p / d : ℕ) : ℝ) / Real.log ((p : ℝ) / (q : ℝ))) ≤
        (n : ℝ) ^ (Real.log (p : ℝ) / Real.log ((p : ℝ) / (q : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hr_le
  exact hupp.trans (mul_le_mul_of_nonneg_left hrpow_le hC₂_pos.le)

end HoleDecayAndUpperBound

end InfiniteWord
