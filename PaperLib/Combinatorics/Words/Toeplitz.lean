module

public import PaperLib.Combinatorics.Words.BlockSubstitution.Basic
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.AutomaticSequence.RudinShapiro

import Mathlib.Tactic.Positivity

/-!
# Toeplitz Infinite Words: Fixed-Point Equation and Uniform Recurrence

Given a finite pattern `w : List (Option α)` over an alphabet `α` whose initial entry is a letter
(`HasToeplitzHead w`, meaning `∃ a₀ : α, w.head? = some (some a₀)`), iterating the Toeplitz
hole-filling operator `toeplitzStep w` on `?^ω` produces partial approximations
`toeplitzIter w k : ℕ → Option α` that stabilize pointwise to the `(p, q)`-Toeplitz infinite word
`toeplitzWord w hw : ℕ → α`, where `p = w.length` and `q = toeplitzHoleCount w` (`0 ≤ q < p`).

## Main declarations

- `InfiniteWord.HasToeplitzHead`, `InfiniteWord.toeplitzHoleCount`, `InfiniteWord.toeplitzHoleRank`,
  `InfiniteWord.toeplitzStep`, `InfiniteWord.toeplitzIter`, `InfiniteWord.toeplitzWord`:
  Toeplitz patterns, iterative construction, stabilization, and limit infinite word.
- `InfiniteWord.toeplitzReplace`, `InfiniteWord.eq_toeplitzWord_iff`:
  top-down hole replacement, exact commutation with `toeplitzStep`, self-similar fixed-point
  identity (`w[n % p] = some a` or `w[n % p] = none`), and unique fixed-point characterization.
- `InfiniteWord.toeplitzPeriod`, `InfiniteWord.toeplitzHolesPerPeriod`,
  `InfiniteWord.toeplitzIter_add_period`, `InfiniteWord.toeplitzIter_add_mul_period`,
  `InfiniteWord.isUniformlyRecurrentOneSided_toeplitzWord`:
  exact periodic structure $P_k = d (p')^k$, $H_k = d (q')^k$ ($d = \gcd(p, q)$) and uniform
  recurrence of every Toeplitz word (`pro: Toeplitz words are unif rec`).
- `InfiniteWord.paperfolding_eq_toeplitzWord`,
  `InfiniteWord.not_paperfolding_eq_toeplitzWord`:
  explicit identification of `TauCeti.paperfolding` and its bitwise complement with
  `(4, 2)`-Toeplitz words.
-/

@[expose] public section

universe u

open Filter

namespace InfiniteWord

section Definitions

variable {α : Type u}

/-- Predicate asserting that the pattern `w : List (Option α)` begins with a non-hole symbol
`some a₀`. -/
def HasToeplitzHead (w : List (Option α)) : Prop :=
  ∃ a₀ : α, w.head? = some (some a₀)

theorem hasToeplitzHead_def (w : List (Option α)) :
    HasToeplitzHead w = ∃ a₀ : α, w.head? = some (some a₀) := rfl

@[simp, grind =]
theorem hasToeplitzHead_iff {w : List (Option α)} :
    HasToeplitzHead w ↔ ∃ a₀ : α, w.head? = some (some a₀) := Iff.rfl

/-- Any pattern satisfying `HasToeplitzHead` is nonempty (`0 < w.length`). -/
theorem length_pos_of_hasToeplitzHead {w : List (Option α)} (hw : HasToeplitzHead w) :
    0 < w.length := by
  obtain ⟨a₀, ha₀⟩ := hw
  cases w with
  | nil => simp at ha₀
  | cons _ _ => simp

/-- Number of hole symbols `none` occurring in a Toeplitz pattern `w`. -/
def toeplitzHoleCount (w : List (Option α)) : ℕ :=
  w.countP Option.isNone

theorem toeplitzHoleCount_def (w : List (Option α)) :
    toeplitzHoleCount w = w.countP Option.isNone := rfl

/-- For any pattern satisfying `HasToeplitzHead w`, the number of holes is strictly smaller than
`w.length`. -/
theorem toeplitzHoleCount_lt_length {w : List (Option α)} (hw : HasToeplitzHead w) :
    toeplitzHoleCount w < w.length := by
  obtain ⟨a₀, ha₀⟩ := hw
  cases w with
  | nil => simp at ha₀
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at ha₀
    subst ha₀
    rw [toeplitzHoleCount_def, List.countP_cons]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.length_cons]
    exact Nat.lt_succ_of_le List.countP_le_length

/-- Number of holes `none` occurring in `u : ℕ → Option α` strictly before index `n`. -/
def toeplitzHoleRank (u : ℕ → Option α) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i ↦ u i = none)).card

theorem toeplitzHoleRank_def (u : ℕ → Option α) (n : ℕ) :
    toeplitzHoleRank u n = ((Finset.range n).filter (fun i ↦ u i = none)).card := rfl

@[simp]
theorem toeplitzHoleRank_zero (u : ℕ → Option α) : toeplitzHoleRank u 0 = 0 := by
  simp [toeplitzHoleRank]

theorem toeplitzHoleRank_succ (u : ℕ → Option α) (n : ℕ) :
    toeplitzHoleRank u (n + 1) = toeplitzHoleRank u n + if u n = none then 1 else 0 := by
  classical
  rw [toeplitzHoleRank_def, toeplitzHoleRank_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with hn
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [Nat.add_zero]

theorem toeplitzHoleRank_le (u : ℕ → Option α) (n : ℕ) : toeplitzHoleRank u n ≤ n := by
  classical
  rw [toeplitzHoleRank_def]
  simpa only [Finset.card_range] using Finset.card_filter_le (Finset.range n) _

theorem toeplitzHoleRank_mono (u : ℕ → Option α) {m n : ℕ} (hmn : m ≤ n) :
    toeplitzHoleRank u m ≤ toeplitzHoleRank u n := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

/-- Periodic repetition `(w^ω)[n]` of a Toeplitz pattern `w` (`none` if `w = []`). -/
def toeplitzPatternRepeat (w : List (Option α)) (n : ℕ) : Option α :=
  if h : w = [] then none else w[n % w.length]'(Nat.mod_lt n (List.length_pos_of_ne_nil h))

theorem toeplitzPatternRepeat_def (w : List (Option α)) (n : ℕ) :
    toeplitzPatternRepeat w n =
      if h : w = [] then none else w[n % w.length]'(Nat.mod_lt n (List.length_pos_of_ne_nil h)) :=
  rfl

@[simp]
theorem toeplitzPatternRepeat_add_length (w : List (Option α)) (n : ℕ) :
    toeplitzPatternRepeat w (n + w.length) = toeplitzPatternRepeat w n := by
  rw [toeplitzPatternRepeat_def, toeplitzPatternRepeat_def]
  split_ifs with h
  · rfl
  · simp [Nat.add_mod_right]

/-- One iteration of replacing all holes `none` in `u : ℕ → Option α` sequentially by `w^ω`. -/
def toeplitzStep (w : List (Option α)) (u : ℕ → Option α) (n : ℕ) : Option α :=
  match u n with
  | some a => some a
  | none => toeplitzPatternRepeat w (toeplitzHoleRank u n)

theorem toeplitzStep_def (w : List (Option α)) (u : ℕ → Option α) (n : ℕ) :
    toeplitzStep w u n = match u n with
      | some a => some a
      | none => toeplitzPatternRepeat w (toeplitzHoleRank u n) := rfl

/-- The `i`-th Toeplitz approximant $\mathcal{T}_i(w) : \mathbb{N} \to \mathrm{Option}\,\alpha$,
starting from $\mathcal{T}_0(w) = ?^\omega$ and iterating `toeplitzStep w`. -/
def toeplitzIter (w : List (Option α)) : ℕ → ℕ → Option α
  | 0 => fun _ ↦ none
  | k + 1 => toeplitzStep w (toeplitzIter w k)

@[simp]
theorem toeplitzIter_zero (w : List (Option α)) (n : ℕ) : toeplitzIter w 0 n = none := rfl

theorem toeplitzIter_succ (w : List (Option α)) (k n : ℕ) :
    toeplitzIter w (k + 1) n = toeplitzStep w (toeplitzIter w k) n := rfl

@[simp]
theorem toeplitzIter_one (w : List (Option α)) (n : ℕ) :
    toeplitzIter w 1 n = toeplitzPatternRepeat w n := by
  rw [toeplitzIter_succ, toeplitzStep_def]
  have h0 : toeplitzIter w 0 = fun _ ↦ none := funext (toeplitzIter_zero w)
  rw [h0]
  have hr : toeplitzHoleRank (fun _ : ℕ ↦ (none : Option α)) n = n := by
    classical
    simp [toeplitzHoleRank_def]
  rw [hr]

/-- Once `toeplitzIter w k n = some a`, all subsequent iterations `m ≥ k` agree at position `n`. -/
theorem toeplitzIter_eq_of_isSome {w : List (Option α)} {k m n : ℕ} (hkm : k ≤ m)
    {a : α} (hk : toeplitzIter w k n = some a) :
    toeplitzIter w m n = some a := by
  induction m, hkm using Nat.le_induction with
  | base => exact hk
  | succ m _ ih => rw [toeplitzIter_succ, toeplitzStep_def, ih]

/-- If `toeplitzIter w k` is filled everywhere below `n`, then `toeplitzIter w (k + 1) n` is also
filled whenever `HasToeplitzHead w`. -/
theorem isSome_toeplitzIter_of_lt {w : List (Option α)} (hw : HasToeplitzHead w) (k n : ℕ)
    (hprev : ∀ i < n, (toeplitzIter w k i).isSome) :
    (toeplitzIter w (k + 1) n).isSome := by
  rw [toeplitzIter_succ, toeplitzStep_def]
  cases hk : toeplitzIter w k n with
  | some a => simp
  | none =>
    have hr0 : toeplitzHoleRank (toeplitzIter w k) n = 0 := by
      classical
      rw [toeplitzHoleRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      have hsome := hprev i (Finset.mem_range.mp hi)
      intro hnone
      simp [hnone] at hsome
    obtain ⟨a₀, ha₀⟩ := hw
    have hwne : w ≠ [] := by intro h; simp [h] at ha₀
    rw [hr0]
    simp only [toeplitzPatternRepeat_def, hwne, ↓reduceDIte]
    cases w with
    | nil => contradiction
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at ha₀
      simp [Nat.zero_mod, ha₀]

/-- For every `k` and `n < k`, the `k`-th Toeplitz approximant is already filled at index `n`. -/
theorem isSome_toeplitzIter_of_lt_step {w : List (Option α)} (hw : HasToeplitzHead w)
    {k n : ℕ} (hnk : n < k) :
    (toeplitzIter w k n).isSome := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hlt : n < k
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ih hlt)
      rw [toeplitzIter_eq_of_isSome (Nat.le_succ k) ha]
      simp
    · have hnk' : n = k := by omega
      subst hnk'
      exact isSome_toeplitzIter_of_lt hw n n fun i hi ↦ ih hi

/-- The `(p, q)`-Toeplitz word $\mathcal{T}(w) : \mathbb{N} \to \alpha$ determined by a pattern
`w` satisfying `HasToeplitzHead w`. -/
def toeplitzWord {α : Type u} (w : List (Option α)) (hw : HasToeplitzHead w) (n : ℕ) : α :=
  (toeplitzIter w (n + 1) n).get (isSome_toeplitzIter_of_lt_step hw (Nat.lt_succ_self n))

theorem toeplitzWord_def {w : List (Option α)} (hw : HasToeplitzHead w) (n : ℕ) :
    toeplitzWord w hw n =
      (toeplitzIter w (n + 1) n).get (isSome_toeplitzIter_of_lt_step hw (Nat.lt_succ_self n)) :=
  rfl

theorem some_toeplitzWord_eq_toeplitzIter {w : List (Option α)} (hw : HasToeplitzHead w)
    {k n : ℕ} (hk : n < k) :
    some (toeplitzWord w hw n) = toeplitzIter w k n := by
  have hs := isSome_toeplitzIter_of_lt_step hw (Nat.lt_succ_self n)
  have heq : some (toeplitzWord w hw n) = toeplitzIter w (n + 1) n := by
    rw [toeplitzWord_def]
    exact Option.some_get hs
  exact (toeplitzIter_eq_of_isSome hk heq.symm).symm

theorem toeplitzIter_eq_some_toeplitzWord {w : List (Option α)} (hw : HasToeplitzHead w)
    {k n : ℕ} (a : α) (h : toeplitzIter w k n = some a) :
    toeplitzWord w hw n = a := by
  have hk' : toeplitzIter w (max k (n + 1)) n = some a :=
    toeplitzIter_eq_of_isSome (le_max_left _ _) h
  have hw' := (some_toeplitzWord_eq_toeplitzIter hw (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (le_max_right k (n + 1)))).trans hk'
  exact Option.some.inj hw'

end Definitions

section TopDownCommutation

variable {α : Type u}

/-- Closed-form count of holes strictly before `n` in `toeplitzPatternRepeat w`. -/
theorem toeplitzHoleRank_patternRepeat {w : List (Option α)} (hw : w ≠ []) (n : ℕ) :
    toeplitzHoleRank (toeplitzPatternRepeat w) n =
      (n / w.length) * toeplitzHoleCount w + (w.take (n % w.length)).countP Option.isNone := by
  classical
  have hp : 0 < w.length := List.length_pos_of_ne_nil hw
  have hsub_len : ∀ m ≤ w.length,
      ((Finset.range m).filter fun i ↦ toeplitzPatternRepeat w i = none).card =
        (w.take m).countP Option.isNone := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.range_add_one, Finset.filter_insert, List.take_add_one,
        List.getElem?_eq_getElem (by omega), Option.toList_some, List.countP_append]
      have hpat : toeplitzPatternRepeat w m = w[m] := by
        simp [toeplitzPatternRepeat_def, hw, Nat.mod_eq_of_lt (by omega : m < w.length)]
      rw [hpat]
      cases hwm : w[m] with
      | none =>
        simp only [↓reduceIte, List.countP_cons, Option.isNone_none, List.countP_nil]
        rw [Finset.card_insert_of_notMem (by simp), ihm (by omega)]
      | some a =>
        simp only [Option.some_ne_none, ↓reduceIte, List.countP_cons, Option.isNone_some,
          Bool.false_eq_true, List.countP_nil, Nat.add_zero]
        exact ihm (by omega)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < w.length
    · rw [Nat.div_eq_of_lt hlt, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlt,
        toeplitzHoleRank_def]
      exact hsub_len n hlt.le
    · have hle : w.length ≤ n := Nat.le_of_not_lt hlt
      have hsub : n - w.length < n := Nat.sub_lt (by omega) hp
      have ih_sub := ih (n - w.length) hsub
      have hpart : Finset.range n =
          Finset.range (n - w.length) ∪
            (Finset.range w.length).image (fun j ↦ (n - w.length) + j) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
        constructor
        · intro hx
          by_cases h1 : x < n - w.length
          · exact Or.inl h1
          · exact Or.inr ⟨x - (n - w.length), by omega, by omega⟩
        · rintro (hx | ⟨j, hj, rfl⟩) <;> omega
      have hdisj : Disjoint (Finset.range (n - w.length))
          ((Finset.range w.length).image (fun j ↦ (n - w.length) + j)) := by
        rw [Finset.disjoint_left]
        simp only [Finset.mem_range, Finset.mem_image]
        rintro x hx ⟨j, _, rfl⟩
        omega
      have hfull : toeplitzHoleRank (toeplitzPatternRepeat w) w.length = toeplitzHoleCount w := by
        rw [toeplitzHoleRank_def, toeplitzHoleCount_def]
        simpa using hsub_len w.length le_rfl
      have hshift :
          ((Finset.range w.length).image (fun j ↦ (n - w.length) + j) |>.filter
            fun i ↦ toeplitzPatternRepeat w i = none).card = toeplitzHoleCount w := by
        rw [Finset.filter_image,
          Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)]
        have hmod : ((Finset.range w.length).filter
            fun j ↦ toeplitzPatternRepeat w ((n - w.length) + j) = none).card =
            ((Finset.range w.length).filter fun j ↦ toeplitzPatternRepeat w j = none).card := by
          refine Finset.card_bij (fun j _ ↦ ((n - w.length) + j) % w.length) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            refine ⟨Nat.mod_lt _ hp, ?_⟩
            simp only [toeplitzPatternRepeat_def, hw, ↓reduceDIte, Nat.mod_mod] at hj ⊢
            exact hj.2
          · intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
            have h1 : (((n - w.length) % w.length) + j₁) % w.length =
                (((n - w.length) % w.length) + j₂) % w.length := by
              rw [← Nat.add_mod_mod] at heq
              simpa [Nat.add_mod_mod] using heq
            have hrlt : (n - w.length) % w.length < w.length := Nat.mod_lt _ hp
            by_cases ha : (n - w.length) % w.length + j₁ < w.length <;>
              by_cases hb : (n - w.length) % w.length + j₂ < w.length
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
            · have h2 : (((n - w.length) % w.length) + j₂) % w.length =
                  (n - w.length) % w.length + j₂ - w.length := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [Nat.mod_eq_of_lt ha, h2] at h1; omega
            · have h2 : (((n - w.length) % w.length) + j₁) % w.length =
                  (n - w.length) % w.length + j₁ - w.length := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [h2, Nat.mod_eq_of_lt hb] at h1; omega
            · have h2a : (((n - w.length) % w.length) + j₁) % w.length =
                  (n - w.length) % w.length + j₁ - w.length := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              have h2b : (((n - w.length) % w.length) + j₂) % w.length =
                  (n - w.length) % w.length + j₂ - w.length := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [h2a, h2b] at h1; omega
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_range] at hb
            let r := (n - w.length) % w.length
            have hrlt : r < w.length := Nat.mod_lt _ hp
            let j := (b + w.length - r) % w.length
            have hjlt : j < w.length := Nat.mod_lt _ hp
            have hsum_mod : ((n - w.length) + j) % w.length = b := by
              calc ((n - w.length) + j) % w.length
                  = (r + j) % w.length := by rw [Nat.add_mod]; simp [r]
                _ = (r + (b + w.length - r)) % w.length := by
                    simp [j, Nat.add_mod_mod]
                _ = (b + w.length) % w.length := by
                    congr 1; omega
                _ = b % w.length := Nat.add_mod_right b w.length
                _ = b := Nat.mod_eq_of_lt hb.1
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, ?_⟩, hsum_mod⟩
            simp only [toeplitzPatternRepeat_def, hw, ↓reduceDIte, hsum_mod]
            simpa [toeplitzPatternRepeat_def, hw, Nat.mod_eq_of_lt hb.1] using hb.2
        rw [hmod, ← hfull]
        rfl
      rw [toeplitzHoleRank_def, hpart, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      rw [← toeplitzHoleRank_def, ih_sub, hshift]
      have hdiv : (n - w.length) / w.length + 1 = n / w.length := by
        have := Nat.div_eq_sub_div hp hle
        omega
      have hmod : (n - w.length) % w.length = n % w.length := by
        have hsubadd : n - w.length + w.length = n := Nat.sub_add_cancel hle
        conv_rhs => rw [← hsubadd]
        rw [Nat.add_mod_right]
      rw [hmod, ← hdiv, Nat.add_one_mul]
      omega

/-- Top-down hole replacement `G_w(u)` replacing the `m`-th hole of `w^ω` by `u m`. -/
def toeplitzReplace (w : List (Option α)) (u : ℕ → Option α) (n : ℕ) : Option α :=
  match toeplitzPatternRepeat w n with
  | some a => some a
  | none => u (toeplitzHoleRank (toeplitzPatternRepeat w) n)

theorem toeplitzReplace_def (w : List (Option α)) (u : ℕ → Option α) (n : ℕ) :
    toeplitzReplace w u n =
      match toeplitzPatternRepeat w n with
      | some a => some a
      | none => u (toeplitzHoleRank (toeplitzPatternRepeat w) n) := rfl

private theorem toeplitzHoleRank_replace {w : List (Option α)} (u : ℕ → Option α) (n : ℕ) :
    toeplitzHoleRank (toeplitzReplace w u) n =
      toeplitzHoleRank u (toeplitzHoleRank (toeplitzPatternRepeat w) n) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [toeplitzHoleRank_succ, ih, toeplitzHoleRank_succ (toeplitzPatternRepeat w) n]
    rw [toeplitzReplace_def]
    cases h : toeplitzPatternRepeat w n with
    | some a =>
      simp only [Option.some_ne_none, ↓reduceIte, Nat.add_zero]
    | none =>
      simp only [↓reduceIte, toeplitzHoleRank_succ]

/-- `toeplitzStep w` and `toeplitzReplace w` commute on every partial sequence `u : ℕ → Option α`.
-/
theorem toeplitzStep_toeplitzReplace (w : List (Option α)) (u : ℕ → Option α) :
    toeplitzStep w (toeplitzReplace w u) = toeplitzReplace w (toeplitzStep w u) := by
  funext n
  rw [toeplitzStep_def, toeplitzReplace_def, toeplitzReplace_def]
  cases h : toeplitzPatternRepeat w n with
  | some a => simp
  | none =>
    simp only [toeplitzStep_def, toeplitzHoleRank_replace]

/-- Top-down recursive characterization of `toeplitzIter w (k + 1)`: replacing the holes of
`w^ω` by `toeplitzIter w k`. -/
theorem toeplitzIter_succ_eq_replace (w : List (Option α)) (k : ℕ) :
    toeplitzIter w (k + 1) = toeplitzReplace w (toeplitzIter w k) := by
  induction k with
  | zero =>
    funext n
    rw [toeplitzIter_one, toeplitzReplace_def, toeplitzIter_zero]
    cases toeplitzPatternRepeat w n <;> rfl
  | succ k ih =>
    funext n
    change toeplitzStep w (toeplitzIter w (k + 1)) n =
      toeplitzReplace w (toeplitzStep w (toeplitzIter w k)) n
    rw [ih, toeplitzStep_toeplitzReplace]

/-- Strict decrease of the preimage index `(n / p) * q + (w.take (n % p)).countP isNone < n` at
any hole position `w[n % p] = none`. -/
theorem toeplitzHoleRank_lt_of_eq_none {w : List (Option α)} (hw : HasToeplitzHead w)
    {n : ℕ} (hn : toeplitzPatternRepeat w n = none) :
    toeplitzHoleRank (toeplitzPatternRepeat w) n < n := by
  obtain ⟨a₀, ha₀⟩ := hw
  have hwne : w ≠ [] := by intro h; simp [h] at ha₀
  have hp : 0 < w.length := List.length_pos_of_ne_nil hwne
  have hmod_pos : 0 < n % w.length := by
    by_contra h0
    simp only [toeplitzPatternRepeat_def, hwne, ↓reduceDIte] at hn
    cases w with
    | nil => contradiction
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at ha₀
      have hmod0 : n % (x :: xs).length = 0 := Nat.eq_zero_of_not_pos h0
      have hn' := List.getElem?_eq_getElem (Nat.mod_lt n hp)
      rw [hn, hmod0, List.getElem?_cons_zero, ha₀] at hn'
      simp at hn'
  have htake : (w.take (n % w.length)).countP Option.isNone ≤ n % w.length - 1 := by
    cases w with
    | nil => contradiction
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at ha₀
      subst ha₀
      have hmod_pos' : 0 < n % (xs.length + 1) := by simpa using hmod_pos
      have htake_cons : (some a₀ :: xs).take (n % (xs.length + 1)) =
          some a₀ :: xs.take (n % (xs.length + 1) - 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmod_pos'.ne'
        rw [hk, List.take_succ_cons]
        simp
      rw [List.length_cons] at *
      rw [htake_cons, List.countP_cons]
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact (List.countP_le_length).trans (by rw [List.length_take]; omega)
  rw [toeplitzHoleRank_patternRepeat hwne n]
  have hq : toeplitzHoleCount w < w.length := toeplitzHoleCount_lt_length ⟨a₀, ha₀⟩
  have hmul : (n / w.length) * toeplitzHoleCount w ≤ (n / w.length) * w.length :=
    Nat.mul_le_mul_left _ hq.le
  have hdiv : (n / w.length) * w.length + n % w.length = n := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  omega

/-- **Fixed-point equation for Toeplitz words**: at non-hole residues `n % p`, `toeplitzWord w hw n`
reads `w[n % p]`; at hole residues `w[n % p] = none`, it equals
`toeplitzWord w hw ((n / p) * q + (w.take (n % p)).countP Option.isNone)`. -/
theorem toeplitzWord_step {w : List (Option α)} (hw : HasToeplitzHead w) (n : ℕ) :
    toeplitzWord w hw n =
      match toeplitzPatternRepeat w n with
      | some a => a
      | none => toeplitzWord w hw (toeplitzHoleRank (toeplitzPatternRepeat w) n) := by
  have hk := some_toeplitzWord_eq_toeplitzIter hw (k := n + 1) (Nat.lt_succ_self n)
  rw [toeplitzIter_succ_eq_replace, toeplitzReplace_def] at hk
  cases h : toeplitzPatternRepeat w n with
  | some a =>
    rw [h] at hk
    exact Option.some.inj hk
  | none =>
    rw [h] at hk
    have hlt := toeplitzHoleRank_lt_of_eq_none hw h
    have hk' := some_toeplitzWord_eq_toeplitzIter hw (k := n) hlt
    exact Option.some.inj (hk.trans hk'.symm)

/-- **Unique fixed-point characterization of Toeplitz words**: a sequence `x : ℕ → α` equals
`toeplitzWord w hw` if and only if it satisfies the top-down replacement relation at all `n`. -/
theorem eq_toeplitzWord_iff {w : List (Option α)} (hw : HasToeplitzHead w) (x : ℕ → α) :
    x = toeplitzWord w hw ↔
      ∀ n : ℕ, x n =
        match toeplitzPatternRepeat w n with
        | some a => a
        | none => x (toeplitzHoleRank (toeplitzPatternRepeat w) n) := by
  refine ⟨fun h n ↦ h ▸ toeplitzWord_step hw n, fun hx ↦ funext fun n ↦ ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [hx n, toeplitzWord_step hw n]
    cases h : toeplitzPatternRepeat w n with
    | some a => rfl
    | none => exact ih _ (toeplitzHoleRank_lt_of_eq_none hw h)

end TopDownCommutation

section PeriodicApproximants

variable {α : Type u}

/-- Period `P_k = d * (p / d) ^ k` of the `k`-th Toeplitz approximant `toeplitzIter w k`, where
`p = w.length`, `q = toeplitzHoleCount w`, and `d = gcd(p, q)`. -/
def toeplitzPeriod (w : List (Option α)) (k : ℕ) : ℕ :=
  w.length.gcd (toeplitzHoleCount w) * (w.length / w.length.gcd (toeplitzHoleCount w)) ^ k

/-- Hole count `H_k = d * (q / d) ^ k` per period `toeplitzPeriod w k` of `toeplitzIter w k`. -/
def toeplitzHolesPerPeriod (w : List (Option α)) (k : ℕ) : ℕ :=
  w.length.gcd (toeplitzHoleCount w) *
    (toeplitzHoleCount w / w.length.gcd (toeplitzHoleCount w)) ^ k

theorem toeplitzPeriod_def (w : List (Option α)) (k : ℕ) :
    toeplitzPeriod w k =
      w.length.gcd (toeplitzHoleCount w) *
        (w.length / w.length.gcd (toeplitzHoleCount w)) ^ k :=
  rfl

theorem toeplitzHolesPerPeriod_def (w : List (Option α)) (k : ℕ) :
    toeplitzHolesPerPeriod w k =
      w.length.gcd (toeplitzHoleCount w) *
        (toeplitzHoleCount w / w.length.gcd (toeplitzHoleCount w)) ^ k :=
  rfl

@[simp]
theorem toeplitzPeriod_zero (w : List (Option α)) :
    toeplitzPeriod w 0 = w.length.gcd (toeplitzHoleCount w) := by
  simp [toeplitzPeriod]

@[simp]
theorem toeplitzHolesPerPeriod_zero (w : List (Option α)) :
    toeplitzHolesPerPeriod w 0 = w.length.gcd (toeplitzHoleCount w) := by
  simp [toeplitzHolesPerPeriod]

theorem toeplitzPeriod_succ (w : List (Option α)) (k : ℕ) :
    toeplitzPeriod w (k + 1) =
      (w.length / w.length.gcd (toeplitzHoleCount w)) * toeplitzPeriod w k := by
  rw [toeplitzPeriod, toeplitzPeriod, pow_succ', ← mul_assoc,
    mul_comm (w.length.gcd (toeplitzHoleCount w)), mul_assoc]

theorem toeplitzHolesPerPeriod_succ (w : List (Option α)) (k : ℕ) :
    toeplitzHolesPerPeriod w (k + 1) =
      (toeplitzHoleCount w / w.length.gcd (toeplitzHoleCount w)) *
        toeplitzHolesPerPeriod w k := by
  rw [toeplitzHolesPerPeriod, toeplitzHolesPerPeriod, pow_succ', ← mul_assoc,
    mul_comm (w.length.gcd (toeplitzHoleCount w)), mul_assoc]

theorem toeplitzPeriod_pos {w : List (Option α)} (hw : w ≠ []) (k : ℕ) :
    0 < toeplitzPeriod w k := by
  have hp : 0 < w.length := List.length_pos_of_ne_nil hw
  have hd : 0 < w.length.gcd (toeplitzHoleCount w) := Nat.gcd_pos_of_pos_left _ hp
  have hdle : w.length.gcd (toeplitzHoleCount w) ≤ w.length := Nat.gcd_le_left _ hp
  have hp' : 0 < w.length / w.length.gcd (toeplitzHoleCount w) := Nat.div_pos hdle hd
  exact Nat.mul_pos hd (pow_pos hp' k)

theorem toeplitzPeriod_one {w : List (Option α)} :
    toeplitzPeriod w 1 = w.length := by
  rw [toeplitzPeriod, pow_one]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left w.length (toeplitzHoleCount w))

theorem toeplitzHolesPerPeriod_one {w : List (Option α)} :
    toeplitzHolesPerPeriod w 1 = toeplitzHoleCount w := by
  rw [toeplitzHolesPerPeriod, pow_one]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_right w.length (toeplitzHoleCount w))

theorem toeplitzPeriod_succ_eq_pow_mul_length (w : List (Option α)) (k : ℕ) :
    toeplitzPeriod w (k + 1) =
      (w.length / w.length.gcd (toeplitzHoleCount w)) ^ k * w.length := by
  rw [toeplitzPeriod_succ, toeplitzPeriod]
  let d := w.length.gcd (toeplitzHoleCount w)
  calc
    (w.length / d) * (d * (w.length / d) ^ k)
        = (w.length / d) ^ k * (d * (w.length / d)) := by ring
    _ = (w.length / d) ^ k * w.length :=
        congrArg ((w.length / d) ^ k * ·) (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))

theorem pow_div_gcd_mul_toeplitzHoleCount (w : List (Option α)) (k : ℕ) :
    (w.length / w.length.gcd (toeplitzHoleCount w)) ^ k * toeplitzHoleCount w =
      (toeplitzHoleCount w / w.length.gcd (toeplitzHoleCount w)) * toeplitzPeriod w k := by
  let d := w.length.gcd (toeplitzHoleCount w)
  have hq : toeplitzHoleCount w = d * (toeplitzHoleCount w / d) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right w.length (toeplitzHoleCount w))).symm
  rw [toeplitzPeriod]
  calc
    (w.length / d) ^ k * toeplitzHoleCount w
        = (w.length / d) ^ k * (d * (toeplitzHoleCount w / d)) :=
          congrArg ((w.length / d) ^ k * ·) hq
    _ = (toeplitzHoleCount w / d) * (d * (w.length / d) ^ k) := by ring

theorem toeplitzHolesPerPeriod_le_toeplitzPeriod {w : List (Option α)} (hw : HasToeplitzHead w)
    (k : ℕ) :
    toeplitzHolesPerPeriod w k ≤ toeplitzPeriod w k := by
  have hp : 0 < w.length := length_pos_of_hasToeplitzHead hw
  have hd : 0 < w.length.gcd (toeplitzHoleCount w) := Nat.gcd_pos_of_pos_left _ hp
  have hlt : toeplitzHoleCount w < w.length := toeplitzHoleCount_lt_length hw
  have hdiv : toeplitzHoleCount w / w.length.gcd (toeplitzHoleCount w) ≤
      w.length / w.length.gcd (toeplitzHoleCount w) :=
    Nat.div_le_div_right hlt.le
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdiv k)

theorem toeplitzPatternRepeat_add_mul_length (w : List (Option α)) (m n : ℕ) :
    toeplitzPatternRepeat w (n + m * w.length) = toeplitzPatternRepeat w n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_one_mul, ← Nat.add_assoc, toeplitzPatternRepeat_add_length, ih]

theorem toeplitzHoleRank_patternRepeat_add_mul_length {w : List (Option α)} (hw : w ≠ [])
    (m n : ℕ) :
    toeplitzHoleRank (toeplitzPatternRepeat w) (n + m * w.length) =
      toeplitzHoleRank (toeplitzPatternRepeat w) n + m * toeplitzHoleCount w := by
  have hp : 0 < w.length := List.length_pos_of_ne_nil hw
  rw [toeplitzHoleRank_patternRepeat hw, toeplitzHoleRank_patternRepeat hw,
    Nat.add_mul_div_right _ _ hp, Nat.add_mul_mod_self_right, Nat.add_mul]
  ring

private lemma toeplitzHoleRank_toeplitzIter_zero (w : List (Option α)) (n : ℕ) :
    toeplitzHoleRank (toeplitzIter w 0) n = n := by
  classical
  simp [toeplitzHoleRank_def]

private lemma toeplitzIter_periodic_aux {w : List (Option α)} (hw : w ≠ []) (k : ℕ) :
    (∀ n : ℕ, toeplitzIter w k (n + toeplitzPeriod w k) = toeplitzIter w k n) ∧
      (∀ n : ℕ, toeplitzHoleRank (toeplitzIter w k) (n + toeplitzPeriod w k) =
        toeplitzHoleRank (toeplitzIter w k) n + toeplitzHolesPerPeriod w k) := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ rfl, fun n ↦ ?_⟩
    rw [toeplitzHoleRank_toeplitzIter_zero, toeplitzHoleRank_toeplitzIter_zero,
      toeplitzPeriod_zero, toeplitzHolesPerPeriod_zero]
  | succ k ih =>
    have ihm : ∀ m n : ℕ,
        toeplitzIter w k (n + m * toeplitzPeriod w k) = toeplitzIter w k n := by
      intro m n
      induction m with
      | zero => simp
      | succ m ihm' => rw [Nat.add_one_mul, ← Nat.add_assoc, ih.1, ihm']
    have ihrm : ∀ m n : ℕ,
        toeplitzHoleRank (toeplitzIter w k) (n + m * toeplitzPeriod w k) =
          toeplitzHoleRank (toeplitzIter w k) n + m * toeplitzHolesPerPeriod w k := by
      intro m n
      induction m with
      | zero => simp
      | succ m ihm' =>
        rw [Nat.add_one_mul, ← Nat.add_assoc, ih.2, ihm', Nat.add_one_mul]
        ring
    let r := (w.length / w.length.gcd (toeplitzHoleCount w)) ^ k
    let q' := toeplitzHoleCount w / w.length.gcd (toeplitzHoleCount w)
    have hP : toeplitzPeriod w (k + 1) = r * w.length := toeplitzPeriod_succ_eq_pow_mul_length w k
    have hQ : r * toeplitzHoleCount w = q' * toeplitzPeriod w k :=
      pow_div_gcd_mul_toeplitzHoleCount w k
    have hH : toeplitzHolesPerPeriod w (k + 1) = q' * toeplitzHolesPerPeriod w k :=
      toeplitzHolesPerPeriod_succ w k
    constructor
    · intro n
      rw [toeplitzIter_succ_eq_replace, toeplitzReplace_def, toeplitzReplace_def, hP,
        toeplitzPatternRepeat_add_mul_length, toeplitzHoleRank_patternRepeat_add_mul_length hw, hQ]
      cases toeplitzPatternRepeat w n with
      | some a => rfl
      | none => exact ihm q' _
    · intro n
      rw [toeplitzIter_succ_eq_replace, toeplitzHoleRank_replace, toeplitzHoleRank_replace, hP,
        toeplitzHoleRank_patternRepeat_add_mul_length hw, hQ, ihrm q', hH]

/-- The `k`-th Toeplitz approximant `toeplitzIter w k` is periodic with period
`toeplitzPeriod w k = d * (p / d) ^ k`. -/
theorem toeplitzIter_add_period {w : List (Option α)} (hw : w ≠ []) (k n : ℕ) :
    toeplitzIter w k (n + toeplitzPeriod w k) = toeplitzIter w k n :=
  (toeplitzIter_periodic_aux hw k).1 n

theorem toeplitzIter_add_mul_period {w : List (Option α)} (hw : w ≠ []) (k m n : ℕ) :
    toeplitzIter w k (n + m * toeplitzPeriod w k) = toeplitzIter w k n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_one_mul, ← Nat.add_assoc, toeplitzIter_add_period hw, ih]

/-- Each period `toeplitzPeriod w k` of `toeplitzIter w k` contains exactly
`toeplitzHolesPerPeriod w k = d * (q / d) ^ k` holes. -/
theorem toeplitzHoleRank_toeplitzIter_add_period {w : List (Option α)} (hw : w ≠ []) (k n : ℕ) :
    toeplitzHoleRank (toeplitzIter w k) (n + toeplitzPeriod w k) =
      toeplitzHoleRank (toeplitzIter w k) n + toeplitzHolesPerPeriod w k :=
  (toeplitzIter_periodic_aux hw k).2 n

theorem toeplitzHoleRank_toeplitzIter_add_mul_period {w : List (Option α)} (hw : w ≠ [])
    (k m n : ℕ) :
    toeplitzHoleRank (toeplitzIter w k) (n + m * toeplitzPeriod w k) =
      toeplitzHoleRank (toeplitzIter w k) n + m * toeplitzHolesPerPeriod w k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_one_mul, ← Nat.add_assoc, toeplitzHoleRank_toeplitzIter_add_period hw, ih,
      Nat.add_one_mul]
    ring

/-- The number of holes of `toeplitzIter w k` in any window `[a, a + P_k)` equals
`toeplitzHolesPerPeriod w k`. -/
theorem card_filter_toeplitzIter_Ico_eq_none {w : List (Option α)} (hw : w ≠ []) (k a : ℕ) :
    ((Finset.Ico a (a + toeplitzPeriod w k)).filter (fun i ↦ toeplitzIter w k i = none)).card =
      toeplitzHolesPerPeriod w k := by
  classical
  have hpart : Finset.range (a + toeplitzPeriod w k) =
      Finset.range a ∪ Finset.Ico a (a + toeplitzPeriod w k) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a (a + toeplitzPeriod w k)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  have hcard :
      toeplitzHoleRank (toeplitzIter w k) (a + toeplitzPeriod w k) =
        toeplitzHoleRank (toeplitzIter w k) a +
          ((Finset.Ico a (a + toeplitzPeriod w k)).filter
            (fun i ↦ toeplitzIter w k i = none)).card := by
    rw [toeplitzHoleRank_def, toeplitzHoleRank_def, hpart, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
  have hper := toeplitzHoleRank_toeplitzIter_add_period hw k a
  omega

/-- Bijection between the hole positions of `u : ℕ → Option α` in `[0, M)` and
`Finset.range (toeplitzHoleRank u M)` via `toeplitzHoleRank u`. -/
theorem bijOn_toeplitzHoleRank_filter_range (u : ℕ → Option α) (M : ℕ) :
    Set.BijOn (toeplitzHoleRank u)
      ↑((Finset.range M).filter (fun i ↦ u i = none))
      ↑(Finset.range (toeplitzHoleRank u M)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hi ⊢
    have hsucc : toeplitzHoleRank u (i + 1) = toeplitzHoleRank u i + 1 := by
      simp only [toeplitzHoleRank_succ, hi.2, ↓reduceIte]
    have hle : i + 1 ≤ M := hi.1
    exact lt_of_lt_of_le (by omega : toeplitzHoleRank u i < toeplitzHoleRank u (i + 1))
      (toeplitzHoleRank_mono u hle)
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 : toeplitzHoleRank u i + 1 ≤ toeplitzHoleRank u (i + 1) := by
        simp only [toeplitzHoleRank_succ, hi.2, ↓reduceIte, le_refl]
      have h2 := toeplitzHoleRank_mono u (show i + 1 ≤ j from hlt)
      omega
    · rfl
    · have h1 : toeplitzHoleRank u j + 1 ≤ toeplitzHoleRank u (j + 1) := by
        simp only [toeplitzHoleRank_succ, hj.2, ↓reduceIte, le_refl]
      have h2 := toeplitzHoleRank_mono u (show j + 1 ≤ i from hgt)
      omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_range] at hr
    have hex : ∃ m ≤ M, r < toeplitzHoleRank u m := ⟨M, le_rfl, hr⟩
    let m := Nat.find hex
    have hm_spec : m ≤ M ∧ r < toeplitzHoleRank u m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, toeplitzHoleRank_zero] at hm_spec
      omega
    have hm_prev : toeplitzHoleRank u (m - 1) ≤ r := by
      by_contra hlt
      have hlt' : r < toeplitzHoleRank u (m - 1) := by omega
      have hfind := Nat.find_min hex (show m - 1 < m by omega)
      exact hfind ⟨by omega, hlt'⟩
    have hstep : toeplitzHoleRank u m =
        toeplitzHoleRank u (m - 1) + if u (m - 1) = none then 1 else 0 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact toeplitzHoleRank_succ u (m - 1)
    have hnone : u (m - 1) = none := by
      by_contra hne
      simp only [hne, ↓reduceIte, Nat.add_zero] at hstep
      omega
    refine ⟨m - 1, ?_, by simp only [hnone, ↓reduceIte] at hstep; omega⟩
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, hnone⟩

end PeriodicApproximants

section UniformRecurrence

variable {α : Type u}

/-- Whenever `i < k`, every periodic shift `i + m * toeplitzPeriod w k` of `toeplitzWord w hw`
takes the same value as `toeplitzWord w hw i`. -/
theorem toeplitzWord_add_mul_period_of_lt {w : List (Option α)} (hw : HasToeplitzHead w)
    {k i : ℕ} (hik : i < k) (m : ℕ) :
    toeplitzWord w hw (i + m * toeplitzPeriod w k) = toeplitzWord w hw i := by
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
  have hfilled : toeplitzIter w k i = some (toeplitzWord w hw i) :=
    (some_toeplitzWord_eq_toeplitzIter hw hik).symm
  have hper : toeplitzIter w k (i + m * toeplitzPeriod w k) = some (toeplitzWord w hw i) := by
    rw [toeplitzIter_add_mul_period hwne, hfilled]
  exact toeplitzIter_eq_some_toeplitzWord hw _ hper

/-- **Uniform recurrence of Toeplitz words** (`pro: Toeplitz words are unif rec`,
Cassaigne–Karhumäki 1997): every finite factor of a Toeplitz word `toeplitzWord w hw` occurs
within bounded gap across all windows of `toeplitzWord w hw`. -/
theorem isUniformlyRecurrentOneSided_toeplitzWord {w : List (Option α)} (hw : HasToeplitzHead w) :
    IsUniformlyRecurrentOneSided (toeplitzWord w hw) := by
  rw [isUniformlyRecurrentOneSided_iff]
  rintro u ⟨i₀, hi₀⟩
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
  let k := i₀ + u.length
  let P := toeplitzPeriod w k
  have hP : 0 < P := toeplitzPeriod_pos hwne k
  refine ⟨i₀ + P + u.length, fun j ↦ ?_⟩
  let m : ℕ := if j ≤ i₀ then 0 else (j - i₀ + P - 1) / P
  let i := i₀ + m * P
  have hi_ge : j ≤ i := by
    dsimp only [i, m]
    split_ifs with hj
    · omega
    · have hmul : ((j - i₀ + P - 1) / P) * P + (j - i₀ + P - 1) % P = j - i₀ + P - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod _ P
      have hmod : (j - i₀ + P - 1) % P < P := Nat.mod_lt _ hP
      omega
  have hi_le : i + u.length ≤ j + (i₀ + P + u.length) := by
    dsimp only [i, m]
    split_ifs with hj
    · omega
    · have hmul : ((j - i₀ + P - 1) / P) * P ≤ j - i₀ + P - 1 := by
        rw [mul_comm]; exact Nat.mul_div_le _ P
      omega
  refine ⟨i, hi_ge, hi_le, ?_⟩
  rw [← hi₀]
  refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
  simp only [length_infSlice] at ht₁ ht₂
  rw [getElem_infSlice, getElem_infSlice]
  have hlt : i₀ + t < k := by omega
  rw [show i + t = (i₀ + t) + m * P by dsimp only [i]; omega]
  exact toeplitzWord_add_mul_period_of_lt hw hlt m

/-- If a Toeplitz pattern has zero holes (`toeplitzHoleCount w = 0`), then `toeplitzWord w hw`
is strictly periodic with period `w.length`. -/
theorem isPeriodicOneSided_toeplitzWord_of_holeCount_eq_zero {w : List (Option α)}
    (hw : HasToeplitzHead w) (hq : toeplitzHoleCount w = 0) :
    IsPeriodicOneSided (toeplitzWord w hw) := by
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (length_pos_of_hasToeplitzHead hw)
  have hno : ∀ n : ℕ, ∃ a : α, toeplitzPatternRepeat w n = some a := by
    intro n
    simp only [toeplitzPatternRepeat_def, hwne, ↓reduceDIte]
    have hlt : n % w.length < w.length := Nat.mod_lt n (List.length_pos_of_ne_nil hwne)
    cases h : w[n % w.length] with
    | some a => exact ⟨a, rfl⟩
    | none =>
      have hmem : none ∈ w := h ▸ List.getElem_mem hlt
      have hpos : 0 < w.countP Option.isNone :=
        List.countP_pos_iff.mpr ⟨none, hmem, Option.isNone_none⟩
      rw [← toeplitzHoleCount_def, hq] at hpos
      omega
  have hx : ∀ n : ℕ, some (toeplitzWord w hw n) = toeplitzPatternRepeat w n := by
    intro n
    obtain ⟨a, ha⟩ := hno n
    rw [ha, toeplitzWord_step hw n, ha]
  refine ⟨w.length, length_pos_of_hasToeplitzHead hw, fun n ↦ Option.some.inj ?_⟩
  rw [hx (n + w.length), hx n, toeplitzPatternRepeat_add_length]

end UniformRecurrence

section PaperfoldingExample

/-- Toeplitz pattern `[some false, none, some true, none]` (`0?1?`) generating
`TauCeti.paperfolding`. -/
def paperfoldingPattern : List (Option Bool) := [some false, none, some true, none]

theorem hasToeplitzHead_paperfoldingPattern : HasToeplitzHead paperfoldingPattern :=
  ⟨false, rfl⟩

/-- Toeplitz pattern `[some true, none, some false, none]` (`1?0?`) generating the pointwise
negation of `TauCeti.paperfolding`. -/
def notPaperfoldingPattern : List (Option Bool) := [some true, none, some false, none]

theorem hasToeplitzHead_notPaperfoldingPattern : HasToeplitzHead notPaperfoldingPattern :=
  ⟨true, rfl⟩

/-- **Paperfolding Toeplitz representation**: `TauCeti.paperfolding` equals the `(4, 2)`-Toeplitz
word generated by `[some false, none, some true, none]`. -/
theorem paperfolding_eq_toeplitzWord :
    TauCeti.paperfolding =
      toeplitzWord paperfoldingPattern hasToeplitzHead_paperfoldingPattern := by
  rw [eq_toeplitzWord_iff]
  intro n
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hlen : paperfoldingPattern.length = 4 := rfl
  have hholes : toeplitzHoleCount paperfoldingPattern = 2 := rfl
  have hne : paperfoldingPattern ≠ [] := by decide
  have hrank := toeplitzHoleRank_patternRepeat hne n
  rw [hlen, hholes] at hrank
  have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hrem with hm | hm | hm | hm
  · have hpat : toeplitzPatternRepeat paperfoldingPattern n = some false := by
      simp [toeplitzPatternRepeat_def, paperfoldingPattern, hm]
    rw [hpat, ← hdiv, hm, Nat.add_zero]
    exact TauCeti.paperfolding_four_mul (n / 4)
  · have hpat : toeplitzPatternRepeat paperfoldingPattern n = none := by
      simp [toeplitzPatternRepeat_def, paperfoldingPattern, hm]
    have htake : (paperfoldingPattern.take 1).countP Option.isNone = 0 := rfl
    rw [hpat, hrank, hm, htake, Nat.add_zero, ← hdiv, hm]
    dsimp only
    rw [show 4 * (n / 4) + 1 = 2 * (2 * (n / 4)) + 1 by ring,
      TauCeti.paperfolding_two_mul_add_one]
    congr 1; omega
  · have hpat : toeplitzPatternRepeat paperfoldingPattern n = some true := by
      simp [toeplitzPatternRepeat_def, paperfoldingPattern, hm]
    rw [hpat, ← hdiv, hm]
    exact TauCeti.paperfolding_four_mul_add_two (n / 4)
  · have hpat : toeplitzPatternRepeat paperfoldingPattern n = none := by
      simp [toeplitzPatternRepeat_def, paperfoldingPattern, hm]
    have htake : (paperfoldingPattern.take 3).countP Option.isNone = 1 := rfl
    rw [hpat, hrank, hm, htake, ← hdiv, hm]
    dsimp only
    rw [show 4 * (n / 4) + 3 = 2 * (2 * (n / 4) + 1) + 1 by ring,
      TauCeti.paperfolding_two_mul_add_one]
    congr 1; omega

/-- The bitwise complement `n ↦ !TauCeti.paperfolding n` equals the `(4, 2)`-Toeplitz word
generated by `[some true, none, some false, none]` (`1?0?`). -/
theorem not_paperfolding_eq_toeplitzWord :
    (fun n ↦ !TauCeti.paperfolding n) =
      toeplitzWord notPaperfoldingPattern hasToeplitzHead_notPaperfoldingPattern := by
  rw [eq_toeplitzWord_iff]
  intro n
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hlen : notPaperfoldingPattern.length = 4 := rfl
  have hholes : toeplitzHoleCount notPaperfoldingPattern = 2 := rfl
  have hne : notPaperfoldingPattern ≠ [] := by decide
  have hrank := toeplitzHoleRank_patternRepeat hne n
  rw [hlen, hholes] at hrank
  have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hrem with hm | hm | hm | hm
  · have hpat : toeplitzPatternRepeat notPaperfoldingPattern n = some true := by
      simp [toeplitzPatternRepeat_def, notPaperfoldingPattern, hm]
    rw [hpat, ← hdiv, hm, Nat.add_zero, TauCeti.paperfolding_four_mul]; rfl
  · have hpat : toeplitzPatternRepeat notPaperfoldingPattern n = none := by
      simp [toeplitzPatternRepeat_def, notPaperfoldingPattern, hm]
    have htake : (notPaperfoldingPattern.take 1).countP Option.isNone = 0 := rfl
    rw [hpat, hrank, hm, htake, Nat.add_zero, ← hdiv, hm]
    dsimp only
    rw [show 4 * (n / 4) + 1 = 2 * (2 * (n / 4)) + 1 by ring,
      TauCeti.paperfolding_two_mul_add_one]
    congr 2; omega
  · have hpat : toeplitzPatternRepeat notPaperfoldingPattern n = some false := by
      simp [toeplitzPatternRepeat_def, notPaperfoldingPattern, hm]
    rw [hpat, ← hdiv, hm, TauCeti.paperfolding_four_mul_add_two]; rfl
  · have hpat : toeplitzPatternRepeat notPaperfoldingPattern n = none := by
      simp [toeplitzPatternRepeat_def, notPaperfoldingPattern, hm]
    have htake : (notPaperfoldingPattern.take 3).countP Option.isNone = 1 := rfl
    rw [hpat, hrank, hm, htake, ← hdiv, hm]
    dsimp only
    rw [show 4 * (n / 4) + 3 = 2 * (2 * (n / 4) + 1) + 1 by ring,
      TauCeti.paperfolding_two_mul_add_one]
    congr 2; omega

theorem isUniformlyRecurrentOneSided_paperfolding :
    IsUniformlyRecurrentOneSided TauCeti.paperfolding := by
  rw [paperfolding_eq_toeplitzWord]
  exact isUniformlyRecurrentOneSided_toeplitzWord hasToeplitzHead_paperfoldingPattern

end PaperfoldingExample

end InfiniteWord
