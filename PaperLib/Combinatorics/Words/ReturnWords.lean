module

public import PaperLib.Combinatorics.Words.RightSpecial
public import PaperLib.Combinatorics.Words.SturmianPalindrome

import Mathlib.Data.Finset.Max

/-!
# Return Words, Right-Special Factors, and Forward Vuillon Theorem

This module develops return words (`InfiniteWord.IsReturnWord`, `InfiniteWord.returnWords`)
in one-sided infinite words `w : ℕ → α`, prefix-incomparability of complete return words,
concatenation-map injectivity for binary return-word codes
(`InfiniteWord.code_flatten_injective`, `InfiniteWord.returnWords_pair_flatten_injective`),
recurrence and aperiodicity criteria from return-word counts, binary right-special
characterisations (`InfiniteWord.isRightSpecial_bool_iff`,
`InfiniteWord.oneSidedComplexity_succ_bool_eq_add_ncard` on top of `InfiniteWord.IsRightSpecial`
and `InfiniteWord.oneSidedComplexity_succ_bool`), and the forward direction of Vuillon's (2001)
theorem (`p_w(n) = n + 1` implies every factor has `2` return words).

## Main declarations

- `InfiniteWord.IsReturnWord`, `InfiniteWord.returnWords`: return words `w[i, j)` between
  consecutive occurrences `i < j` of a factor `u`.
- `InfiniteWord.IsReturnWord.not_isPrefix_complete`, `InfiniteWord.code_flatten_injective`,
  `InfiniteWord.returnWords_pair_flatten_injective`: distinct return words `r₁ ≠ r₂` of `u`
  have prefix-incomparable complete return words `r₁ ++ u` and `r₂ ++ u`, inducing an injective
  concatenation coding on `List Bool`.
- `InfiniteWord.isRecurrentOneSided_of_forall_returnWords_nonempty`,
  `InfiniteWord.not_isEventuallyPeriodicOneSided_of_forall_ncard_returnWords_eq_two`:
  recurrence from nonempty return-word sets and aperiodicity from constant return-word count `2`.
- `InfiniteWord.isRightSpecial_bool_iff`, `InfiniteWord.oneSidedComplexity_succ_bool_eq_add_ncard`:
  binary specialization of `InfiniteWord.IsRightSpecial` and the complexity-difference identity
  `p_w(n + 1) = p_w(n) + |RS_n(w)|`.
- `InfiniteWord.ncard_returnWords_eq_two_of_complexity_eq_succ`,
  `InfiniteWord.ncard_returnWords_characteristicSturmian`: forward Vuillon theorem and its
  specialization to irrational characteristic Sturmian words.
- `InfiniteWord.ncard_returnWords_const_false_witness`: negative witness showing periodic binary
  words fail the `2`-return-word condition.
-/

@[expose] public section

open Filter

namespace InfiniteWord

/-! ### 1. Return Words, Complete-Return Prefix Incomparability, and Code Injectivity -/

section ReturnWordDefs

variable {α : Type*}

/-- A finite word `r : List α` is a return word of `u : List α` in `w : ℕ → α` if there exist
consecutive occurrences `i < j` of `u` in `w` (with no occurrence `k` of `u` strictly between `i`
and `j`) such that `r = infSlice w i (j - i)`. -/
def IsReturnWord (w : ℕ → α) (u r : List α) : Prop :=
  ∃ i j : ℕ, i < j ∧ infSlice w i u.length = u ∧ infSlice w j u.length = u ∧
    (∀ k : ℕ, i < k → k < j → infSlice w k u.length ≠ u) ∧ r = infSlice w i (j - i)

@[simp, grind =] theorem isReturnWord_iff {w : ℕ → α} {u r : List α} :
    IsReturnWord w u r ↔
      ∃ i j : ℕ, i < j ∧ infSlice w i u.length = u ∧ infSlice w j u.length = u ∧
        (∀ k : ℕ, i < k → k < j → infSlice w k u.length ≠ u) ∧
        r = infSlice w i (j - i) :=
  Iff.rfl

theorem isReturnWord_def (w : ℕ → α) (u r : List α) :
    IsReturnWord w u r =
      (∃ i j : ℕ, i < j ∧ infSlice w i u.length = u ∧ infSlice w j u.length = u ∧
        (∀ k : ℕ, i < k → k < j → infSlice w k u.length ≠ u) ∧
        r = infSlice w i (j - i)) :=
  rfl

/-- The set of all return words of `u` in `w`. -/
def returnWords (w : ℕ → α) (u : List α) : Set (List α) :=
  {r : List α | IsReturnWord w u r}

@[simp, grind =] theorem mem_returnWords_iff {w : ℕ → α} {u r : List α} :
    r ∈ returnWords w u ↔ IsReturnWord w u r :=
  Iff.rfl

theorem returnWords_def (w : ℕ → α) (u : List α) :
    returnWords w u = {r : List α | IsReturnWord w u r} :=
  rfl

/-- Every return word is nonempty. -/
theorem IsReturnWord.pos_length {w : ℕ → α} {u r : List α} (hr : IsReturnWord w u r) :
    0 < r.length := by
  obtain ⟨i, j, hij, _, _, _, rfl⟩ := hr
  rw [length_infSlice]
  omega

/-- Every return word of `u` in `w` is a factor of `w`. -/
theorem IsReturnWord.mem_oneSidedWordFactors {w : ℕ → α} {u r : List α}
    (hr : IsReturnWord w u r) : r ∈ oneSidedWordFactors w := by
  obtain ⟨i, j, _, _, _, _, rfl⟩ := hr
  exact ⟨i, by rw [length_infSlice]⟩

/-- Witness of a complete return occurrence `infSlice w i (r.length + u.length) = r ++ u` with
no occurrence of `u` at any strict offset `0 < t < r.length`. -/
theorem IsReturnWord.exists_complete_infSlice {w : ℕ → α} {u r : List α}
    (hr : IsReturnWord w u r) :
    ∃ i : ℕ, infSlice w i (r.length + u.length) = r ++ u ∧
      (∀ t : ℕ, 0 < t → t < r.length → infSlice w (i + t) u.length ≠ u) := by
  obtain ⟨i, j, hij, hi, hj, hno, rfl⟩ := hr
  refine ⟨i, ?_, fun t ht0 htr ↦ ?_⟩
  · rw [length_infSlice, infSlice_add, show i + (j - i) = j by omega, hj]
  · rw [length_infSlice] at htr
    exact hno (i + t) (by omega) (by omega)

/-- Every complete return word `r ++ u` is a factor of `w`. -/
theorem IsReturnWord.complete_mem_oneSidedWordFactors {w : ℕ → α} {u r : List α}
    (hr : IsReturnWord w u r) : r ++ u ∈ oneSidedWordFactors w := by
  obtain ⟨i, hslice, _⟩ := hr.exists_complete_infSlice
  rw [mem_oneSidedWordFactors_iff]
  exact ⟨i, by simpa [List.length_append] using hslice⟩

/-- `u` is a prefix of every complete return word `r ++ u`. -/
theorem IsReturnWord.prefix_complete {w : ℕ → α} {u r : List α}
    (hr : IsReturnWord w u r) : u <+: r ++ u := by
  obtain ⟨i, j, hij, hi, hj, _, rfl⟩ := hr
  have hadd : infSlice w i (j - i) ++ u = infSlice w i ((j - i) + u.length) := by
    rw [infSlice_add, show i + (j - i) = j by omega, hj]
  rw [hadd]
  refine ⟨infSlice w (i + u.length) ((j - i) + u.length - u.length), ?_⟩
  have h1 := infSlice_add w i u.length ((j - i) + u.length - u.length)
  rw [Nat.add_sub_cancel' (by omega), hi] at h1
  exact h1.symm

/-- Distinct return words `r₁ ≠ r₂` of `u` have prefix-incomparable complete return words
`r₁ ++ u` and `r₂ ++ u`. -/
theorem IsReturnWord.not_isPrefix_complete {w : ℕ → α} {u r₁ r₂ : List α}
    (hr₁ : IsReturnWord w u r₁) (hr₂ : IsReturnWord w u r₂) (hne : r₁ ≠ r₂) :
    ¬ (r₁ ++ u <+: r₂ ++ u) := by
  rintro ⟨q, hq⟩
  have hlen : (r₁ ++ u).length ≤ (r₂ ++ u).length := by
    rw [← hq, List.length_append, List.length_append, List.length_append]
    omega
  have hr_len : r₁.length < r₂.length := by
    simp only [List.length_append] at hlen
    have hne_len : r₁.length ≠ r₂.length := fun hlen_eq ↦ by
      have htake := congrArg (List.take (r₁ ++ u).length) hq
      rw [List.take_left, List.take_of_length_le (by simp [hlen_eq])] at htake
      exact hne (List.append_cancel_right htake)
    omega
  obtain ⟨i₂, hslice₂, hno₂⟩ := hr₂.exists_complete_infSlice
  have hdrop := congrArg (fun l : List α ↦ (l.drop r₁.length).take u.length) hq
  have hleft : (((r₁ ++ u) ++ q).drop r₁.length).take u.length = u := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  have hright : ((r₂ ++ u).drop r₁.length).take u.length =
      infSlice w (i₂ + r₁.length) u.length := by
    rw [← hslice₂, infSlice_drop, infSlice_take, Nat.min_eq_left (by omega)]
  exact hno₂ r₁.length hr₁.pos_length hr_len (hright.symm.trans (hdrop.symm.trans hleft))

/-- Pointwise letter equality deduced from equality of equal-length slices of `w`. -/
lemma infSlice_getElem_of_eq {w : ℕ → α} {i j n r : ℕ}
    (h : infSlice w i n = infSlice w j n) (hr : r < n) : w (i + r) = w (j + r) := by
  have hget := congrArg (fun l : List α ↦ l[r]?) h
  rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega),
    List.getElem?_eq_getElem (by rw [length_infSlice]; omega),
    getElem_infSlice, getElem_infSlice] at hget
  exact Option.some.inj hget

/-- Prefix trichotomy: whenever `A ++ C = B ++ D`, either `A <+: B` or `B <+: A`. -/
lemma prefix_or_prefix_of_eq_append {A B C D : List α} (h : A ++ C = B ++ D) :
    A <+: B ∨ B <+: A := by
  rcases List.append_eq_append_iff.mp h with ⟨xs, h1, _⟩ | ⟨xs, h1, _⟩
  · exact Or.inl ⟨xs, h1.symm⟩
  · exact Or.inr ⟨xs, h1.symm⟩

/-- If `u <+: φ b ++ u` for all `b : Bool`, then `u <+: (xs.map φ).flatten ++ u` for all
`xs : List Bool`. -/
lemma prefix_flatten_append_of_forall_prefix {u : List α} (φ : Bool → List α)
    (hpref : ∀ b : Bool, u <+: φ b ++ u) (xs : List Bool) :
    u <+: (xs.map φ).flatten ++ u := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    rcases hpref b with ⟨q₁, hq₁⟩; rcases ih with ⟨q₂, hq₂⟩
    refine ⟨q₁ ++ q₂, ?_⟩
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [← List.append_assoc u, hq₁, List.append_assoc, hq₂]

/-- Concatenation-map injectivity for a binary code `φ : Bool → List α` whose extensions
`φ b ++ u` start with `u` and are pairwise prefix-incomparable. -/
theorem code_flatten_injective {u : List α} (φ : Bool → List α)
    (hpos : ∀ b : Bool, 0 < (φ b).length)
    (hpref : ∀ b : Bool, u <+: φ b ++ u)
    (hincomp : ∀ a b : Bool, a ≠ b → ¬ (φ a ++ u <+: φ b ++ u)) :
    Function.Injective (fun xs : List Bool ↦ (xs.map φ).flatten) := by
  have haux : ∀ xs ys : List Bool,
      (xs.map φ).flatten ++ u = (ys.map φ).flatten ++ u → xs = ys := by
    intro xs
    induction xs with
    | nil =>
      rintro (_ | ⟨b, ys⟩) h
      · rfl
      · have hlen := congrArg List.length h; simp at hlen; have := hpos b; omega
    | cons a xs ih =>
      rintro (_ | ⟨b, ys⟩) h
      · have hlen := congrArg List.length h; simp at hlen; have := hpos a; omega
      · rcases prefix_flatten_append_of_forall_prefix φ hpref xs with ⟨q₁, hq₁⟩
        rcases prefix_flatten_append_of_forall_prefix φ hpref ys with ⟨q₂, hq₂⟩
        have heq_ext : (φ a ++ u) ++ q₁ = (φ b ++ u) ++ q₂ := by
          simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h
          rw [← hq₁, ← hq₂] at h; simpa [List.append_assoc] using h
        have hab : a = b := by
          by_contra hne
          rcases prefix_or_prefix_of_eq_append heq_ext with hp | hp
          · exact hincomp a b hne hp
          · exact hincomp b a (Ne.symm hne) hp
        subst hab; congr 1
        simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h
        exact ih ys (List.append_cancel_left h)
  exact fun xs ys h ↦ haux xs ys (congrArg (· ++ u) h)

/-- Concatenation-map injectivity for any pair of distinct return words `r₀ ≠ r₁` of `u` in
`w`: the coding `xs ↦ (xs.map (fun b ↦ bif b then r₁ else r₀)).flatten` on `List Bool` is
injective. -/
theorem returnWords_pair_flatten_injective {w : ℕ → α} {u r₀ r₁ : List α}
    (hr₀ : IsReturnWord w u r₀) (hr₁ : IsReturnWord w u r₁) (hne : r₀ ≠ r₁) :
    Function.Injective (fun xs : List Bool ↦ (xs.map (fun b ↦ bif b then r₁ else r₀)).flatten) :=
  code_flatten_injective (fun b ↦ bif b then r₁ else r₀)
    (fun b ↦ by cases b <;> [exact hr₀.pos_length; exact hr₁.pos_length])
    (fun b ↦ by cases b <;> [exact hr₀.prefix_complete; exact hr₁.prefix_complete])
    (fun a b hab ↦ by
      cases a <;> cases b
      · exact absurd rfl hab
      · exact hr₀.not_isPrefix_complete hr₁ hne
      · exact hr₁.not_isPrefix_complete hr₀ hne.symm
      · exact absurd rfl hab)

end ReturnWordDefs

/-! ### 2. Recurrence and Aperiodicity from Return Words -/

section RecurrenceAndAperiodicity

/-- If every prefix `infSlice w 0 K` reoccurs at some positive position `q > 0`, then `w` is
recurrent. -/
theorem isRecurrentOneSided_of_forall_prefix_reoccurs {α : Type*} {w : ℕ → α}
    (hpref : ∀ K : ℕ, ∃ q : ℕ, 0 < q ∧ infSlice w q K = infSlice w 0 K) :
    IsRecurrentOneSided w := by
  intro u ⟨i₀, hi₀⟩ N
  by_cases hper : ∃ p : ℕ, 0 < p ∧ p ≤ N ∧ ∀ j : ℕ, w (j + p) = w j
  · obtain ⟨p, hp0, _, hp⟩ := hper
    have hmul_ge : N ≤ i₀ + N * p := by
      have : N * 1 ≤ N * p := Nat.mul_le_mul_left N hp0
      omega
    refine ⟨i₀ + N * p, hmul_ge, List.ext_getElem (by simp) fun r hr _ ↦ ?_⟩
    rw [length_infSlice] at hr
    have hu_r : u[r]'(by simpa using hr) = w (i₀ + r) := by
      have hg := congrArg (fun l : List α ↦ l[r]?) hi₀
      rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact hr),
        List.getElem?_eq_getElem (by simpa using hr), getElem_infSlice] at hg
      exact (Option.some.inj hg).symm
    rw [getElem_infSlice, hu_r]
    have hshift : ∀ m : ℕ, w (i₀ + m * p + r) = w (i₀ + r) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.succ_mul, show i₀ + (m * p + p) + r = (i₀ + m * p + r) + p by omega, hp]
        exact ihm
    exact hshift N
  · push Not at hper
    have hex : ∀ p ∈ Finset.Icc 1 N, ∃ j : ℕ, w (j + p) ≠ w j := fun p hp ↦ by
      rw [Finset.mem_Icc] at hp; exact hper p hp.1 hp.2
    choose witness hwitness using hex
    let K : ℕ := (Finset.Icc 1 N).attach.sup
      (fun p ↦ witness p.1 p.2 + p.1) + i₀ + u.length + 1
    obtain ⟨q, hq0, hqK⟩ := hpref K
    have hqN : N < q := by
      by_contra hle
      have hqmem : q ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hq0, by omega⟩
      have hle_sup := Finset.le_sup (f := fun p : Finset.Icc 1 N ↦ witness p.1 p.2 + p.1)
        (Finset.mem_attach _ ⟨q, hqmem⟩)
      dsimp only at hle_sup
      have hget := infSlice_getElem_of_eq hqK (show witness q hqmem < K by dsimp [K]; omega)
      rw [zero_add, Nat.add_comm q] at hget
      exact hwitness q hqmem hget
    refine ⟨q + i₀, by omega, ?_⟩
    rw [← hi₀]; refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
    rw [length_infSlice, length_infSlice] at hr
    rw [getElem_infSlice, getElem_infSlice, Nat.add_assoc]
    have hget := infSlice_getElem_of_eq hqK (show i₀ + r < K by dsimp [K]; omega)
    rwa [zero_add] at hget

/-- If every factor of `w` admits at least one return word in `w`, then `w` is recurrent. -/
theorem isRecurrentOneSided_of_forall_returnWords_nonempty {α : Type*} {w : ℕ → α}
    (hret : ∀ u ∈ oneSidedWordFactors w, (returnWords w u).Nonempty) :
    IsRecurrentOneSided w := by
  refine isRecurrentOneSided_of_forall_prefix_reoccurs fun K ↦ ?_
  obtain ⟨r, hret_r⟩ := hret (infSlice w 0 K) ⟨0, by simp⟩
  rw [mem_returnWords_iff, isReturnWord_iff] at hret_r
  obtain ⟨i, j, hij, hi, hj, _, _⟩ := hret_r
  rw [length_infSlice] at hj; exact ⟨j, by omega, hj⟩

/-- If every factor of `w` has exactly `2` return words in `w`, then `w` is not eventually
periodic. -/
theorem not_isEventuallyPeriodicOneSided_of_forall_ncard_returnWords_eq_two
    {α : Type*} {w : ℕ → α}
    (hret : ∀ u ∈ oneSidedWordFactors w, (returnWords w u).ncard = 2) :
    ¬ IsEventuallyPeriodicOneSided w := by
  classical
  intro hev
  have hrec : IsRecurrentOneSided w :=
    isRecurrentOneSided_of_forall_returnWords_nonempty fun u hu ↦
      Set.nonempty_of_ncard_ne_zero (by rw [hret u hu]; decide)
  have hper : IsPeriodicOneSided w :=
    isPeriodicOneSided_of_isRecurrent_of_isEventuallyPeriodic hrec hev
  let p := Nat.find hper
  have hp_pos : 0 < p := (Nat.find_spec hper).1
  have hp_eq : ∀ i : ℕ, w (i + p) = w i := (Nat.find_spec hper).2
  have hp_mul : ∀ (m i : ℕ), w (i + m * p) = w i := fun m ↦ by
    induction m with
    | zero => intro i; simp
    | succ m ihm => intro i; rw [Nat.succ_mul, ← Nat.add_assoc, hp_eq, ihm]
  let u := infSlice w 0 p
  have hu_mem : u ∈ oneSidedWordFactors w := ⟨0, by simp [u]⟩
  have hsub : returnWords w u ⊆ {u} := by
    intro r hr
    rw [mem_returnWords_iff, isReturnWord_iff] at hr
    obtain ⟨i, j, hij, hi, hj, hno, rfl⟩ := hr
    rw [length_infSlice] at hi hj
    have hj_eq : j = i + p := by
      have hle : j ≤ i + p := by
        by_contra hgt
        apply hno (i + p) (by omega) (by omega)
        rw [length_infSlice]
        refine List.ext_getElem (by simp [u]) fun t ht _ ↦ ?_
        rw [length_infSlice] at ht
        rw [getElem_infSlice, getElem_infSlice, zero_add, Nat.add_right_comm i p t, hp_eq (i + t)]
        have hhi := infSlice_getElem_of_eq hi ht
        rwa [zero_add] at hhi
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · exfalso
        have hper_small : ∀ t : ℕ, w (t + (j - i)) = w t := fun t ↦ by
          have hmod_lt : t % p < p := Nat.mod_lt t hp_pos
          have ht_div : t = t % p + (t / p) * p := by
            have := Nat.div_add_mod t p
            have := Nat.mul_comm p (t / p)
            omega
          have hstep : w (t % p + (j - i)) = w (t % p) := by
            have heq_i0_t := infSlice_getElem_of_eq hi hmod_lt
            rw [zero_add] at heq_i0_t
            have heq_ij_t := infSlice_getElem_of_eq (hi.trans hj.symm) hmod_lt
            by_cases hlt_p : t % p + (j - i) < p
            · have heq_i0_s := infSlice_getElem_of_eq hi hlt_p
              rw [zero_add] at heq_i0_s
              rw [← heq_i0_s, show i + (t % p + (j - i)) = j + t % p by omega, ← heq_ij_t,
                heq_i0_t]
            · have hs_lt : t % p + (j - i) - p < p := by omega
              have heq_i0_s := infSlice_getElem_of_eq hi hs_lt
              rw [zero_add] at heq_i0_s
              rw [show t % p + (j - i) = (t % p + (j - i) - p) + p by omega, hp_eq, ← heq_i0_s,
                ← hp_eq (i + (t % p + (j - i) - p)),
                show i + (t % p + (j - i) - p) + p = j + t % p by omega, ← heq_ij_t, heq_i0_t]
          calc w (t + (j - i)) = w ((t % p + (j - i)) + (t / p) * p) := by congr 1; omega
            _ = w (t % p + (j - i)) := hp_mul (t / p) _
            _ = w (t % p) := hstep
            _ = w t := (hp_mul (t / p) (t % p)).symm.trans (congrArg w ht_div.symm)
        have hlt_find : j - i < Nat.find hper := by change j - i < p; dsimp [p]; omega
        exact Nat.find_min hper hlt_find ⟨by omega, hper_small⟩
    rw [Set.mem_singleton_iff, ← hi, hj_eq, Nat.add_sub_cancel_left]
  have hle1 : (returnWords w u).ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub (Set.finite_singleton u)).trans (Set.ncard_singleton u).le
  have h2 := hret u hu_mem
  omega

private lemma not_isEventuallyPeriodicOneSided_of_complexity_eq_succ {w : ℕ → Bool}
    (hcomp : ∀ n : ℕ, oneSidedComplexity w n = n + 1) :
    ¬ IsEventuallyPeriodicOneSided w := by
  rintro ⟨p, hp, N, hper⟩
  have hper_mul : ∀ (q i : ℕ), N ≤ i → w (i + q * p) = w i := fun q ↦ by
    induction q with
    | zero => intro i _; simp
    | succ q ih =>
      intro i hi
      rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih i hi]
  let S : Finset (List Bool) :=
    (Finset.range (N + p)).image (fun i ↦ infSlice w i (N + p))
  have hsub : oneSidedLanguageOfLength w (N + p) ⊆ (S : Set (List Bool)) := by
    rintro _ ⟨i, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    by_cases hiN : i < N
    · exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    · let r := (i - N) % p
      have hr_lt : r < p := Nat.mod_lt _ hp
      refine ⟨N + r, Finset.mem_range.mpr (by omega), ?_⟩
      refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
      rw [length_infSlice] at ht; rw [getElem_infSlice, getElem_infSlice]
      have hdiv := Nat.div_add_mod (i - N) p
      have hmul : p * ((i - N) / p) = ((i - N) / p) * p := Nat.mul_comm _ _
      have hi_eq : i + t = (N + r + t) + ((i - N) / p) * p := by dsimp [r] at hmul ⊢; omega
      rw [hi_eq, hper_mul _ _ (by omega)]
  have hle : oneSidedComplexity w (N + p) ≤ N + p := by
    rw [oneSidedComplexity_def]
    exact (Set.ncard_le_ncard hsub S.finite_toSet).trans
      ((Set.ncard_coe_finset S).trans_le (Finset.card_image_le.trans_eq (Finset.card_range _)))
  have heq := hcomp (N + p)
  omega

/-- Every binary word `w` with subword complexity `n + 1` is recurrent. -/
theorem isRecurrentOneSided_of_oneSidedComplexity_eq_succ {w : ℕ → Bool}
    (hcomp : ∀ n : ℕ, oneSidedComplexity w n = n + 1) :
    IsRecurrentOneSided w := by
  refine isRecurrentOneSided_of_forall_prefix_reoccurs fun K ↦ ?_
  by_contra hno; push Not at hno
  let w' : ℕ → Bool := fun k ↦ w (k + 1)
  have hslice_w' : ∀ j : ℕ, infSlice w' j K = infSlice w (j + 1) K := fun j ↦
    List.ext_getElem (by simp) fun r hr _ ↦ by
      rw [length_infSlice] at hr; simp [getElem_infSlice, w', Nat.add_right_comm]
  have hnotin : infSlice w 0 K ∉ oneSidedLanguageOfLength w' K := by
    rintro ⟨j, hj⟩; exact hno (j + 1) (Nat.succ_pos j) ((hslice_w' j).symm.trans hj)
  have hunion : oneSidedLanguageOfLength w K =
      insert (infSlice w 0 K) (oneSidedLanguageOfLength w' K) := by
    ext v; simp only [mem_oneSidedLanguageOfLength_iff, Set.mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | j, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hslice_w' j⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j + 1, (hslice_w' j).symm⟩
  have hcomp_w' : oneSidedComplexity w' K = K := by
    have h1 := hcomp K
    rw [oneSidedComplexity_def, hunion,
      Set.ncard_insert_of_notMem hnotin (oneSidedLanguageOfLength_finite w' K)] at h1
    rw [oneSidedComplexity_def]; omega
  obtain ⟨p, hp, N, hper⟩ := (morse_hedlund_oneSided w' ⟨K, hcomp_w'.le⟩).1
  exact not_isEventuallyPeriodicOneSided_of_complexity_eq_succ hcomp
    ⟨p, hp, N + 1, fun i hi ↦ by
      have h1 := hper (i - 1) (by omega)
      dsimp [w'] at h1
      rwa [show i - 1 + 1 = i by omega, show i - 1 + p + 1 = i + p by omega] at h1⟩

end RecurrenceAndAperiodicity

/-! ### 3. Right-Special Factors and Complexity Growth -/

section RightSpecial

/-- Binary characterization of `InfiniteWord.IsRightSpecial`: a binary finite word `v` is
right-special in `w : ℕ → Bool` iff both `v ++ [false]` and `v ++ [true]` occur in `w`. -/
theorem isRightSpecial_bool_iff {w : ℕ → Bool} {v : List Bool} :
    IsRightSpecial w v ↔
      v ++ [false] ∈ oneSidedWordFactors w ∧ v ++ [true] ∈ oneSidedWordFactors w := by
  rw [isRightSpecial_iff]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    cases a <;> cases b <;> first | exact absurd rfl hab | exact ⟨ha, hb⟩ | exact ⟨hb, ha⟩
  · rintro ⟨hf, ht⟩
    exact ⟨false, true, Bool.false_ne_true, hf, ht⟩

/-- Dropping the first letter of a nonempty right-special binary factor preserves
right-specialness. -/
theorem IsRightSpecial.drop_one_bool {w : ℕ → Bool} {v : List Bool} (hv : 0 < v.length)
    (hrs : IsRightSpecial w v) : IsRightSpecial w (v.drop 1) := by
  rw [isRightSpecial_bool_iff] at hrs ⊢
  obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩ := hrs
  have hstep : ∀ (b : Bool) (i : ℕ), infSlice w i (v ++ [b]).length = v ++ [b] →
      infSlice w (i + 1) (v.drop 1 ++ [b]).length = v.drop 1 ++ [b] := fun b i hi ↦ by
    have hdrop := congrArg (List.drop 1) hi
    cases v with
    | nil => simp at hv
    | cons x xs =>
      simp only [List.cons_append, List.length_cons, infSlice_drop, Nat.add_sub_cancel,
        List.drop_succ_cons, List.drop_zero] at hdrop ⊢
      exact hdrop
  exact ⟨⟨i₀ + 1, hstep false i₀ hi₀⟩, ⟨i₁ + 1, hstep true i₁ hi₁⟩⟩

/-- Binary complexity-difference identity in set-cardinality form:
`oneSidedComplexity w (n + 1) = oneSidedComplexity w n + |RS_n(w)|`. -/
theorem oneSidedComplexity_succ_bool_eq_add_ncard (w : ℕ → Bool) (n : ℕ) :
    oneSidedComplexity w (n + 1) =
      oneSidedComplexity w n +
        {v ∈ oneSidedLanguageOfLength w n | IsRightSpecial w v}.ncard := by
  rw [oneSidedComplexity_succ_bool, rightSpecialCount_def, rightSpecialFactorsOfLength_def]

end RightSpecial

/-! ### 4. Forward Vuillon Theorem -/

section ForwardVuillon

private lemma bool_eq_of_ne_of_ne : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide

private lemma isRightSpecial_of_two_extensions {w : ℕ → Bool} {v : List Bool} {i j : ℕ}
    (hi : infSlice w i v.length = v) (hj : infSlice w j v.length = v)
    (hne : w (i + v.length) ≠ w (j + v.length)) : IsRightSpecial w v := by
  rw [isRightSpecial_bool_iff]
  have h1 : v ++ [w (i + v.length)] ∈ oneSidedWordFactors w := by
    have h0 : infSlice w i (v.length + 1) ∈ oneSidedWordFactors w := ⟨i, by rw [length_infSlice]⟩
    rwa [infSlice_add, infSlice_one, hi] at h0
  have h2 : v ++ [w (j + v.length)] ∈ oneSidedWordFactors w := by
    have h0 : infSlice w j (v.length + 1) ∈ oneSidedWordFactors w := ⟨j, by rw [length_infSlice]⟩
    rwa [infSlice_add, infSlice_one, hj] at h0
  cases hbi : w (i + v.length) <;> cases hbj : w (j + v.length) <;> simp_all

private lemma exists_unique_rightSpecial_seq {w : ℕ → Bool}
    (hcomp : ∀ n : ℕ, oneSidedComplexity w n = n + 1) :
    ∃ R : ℕ → List Bool,
      (∀ m : ℕ, R m ∈ oneSidedLanguageOfLength w m ∧ IsRightSpecial w (R m)) ∧
      (∀ m : ℕ, ∀ v, v ∈ oneSidedLanguageOfLength w m ∧ IsRightSpecial w v → v = R m) ∧
      (∀ k m : ℕ, (R (m + k)).drop k = R m) := by
  have hex_rs : ∀ m : ℕ, ∃! v : List Bool,
      v ∈ oneSidedLanguageOfLength w m ∧ IsRightSpecial w v := fun m ↦ by
    have hcard : {v ∈ oneSidedLanguageOfLength w m | IsRightSpecial w v}.ncard = 1 := by
      have hdiff := oneSidedComplexity_succ_bool_eq_add_ncard w m
      rw [hcomp (m + 1), hcomp m] at hdiff; omega
    obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hcard
    have hv_mem : v ∈ {x ∈ oneSidedLanguageOfLength w m | IsRightSpecial w x} := by
      rw [hv_eq]; exact Set.mem_singleton v
    refine ⟨v, hv_mem, fun v' hv' ↦ ?_⟩
    have hmem : v' ∈ {x ∈ oneSidedLanguageOfLength w m | IsRightSpecial w x} := hv'
    rw [hv_eq, Set.mem_singleton_iff] at hmem
    exact hmem
  choose R hR_spec hR_uniq using hex_rs
  have hR_len : ∀ m : ℕ, (R m).length = m := fun m ↦
    length_eq_of_mem_oneSidedLanguageOfLength (hR_spec m).1
  have hR_drop : ∀ m : ℕ, (R (m + 1)).drop 1 = R m := fun m ↦ by
    refine hR_uniq m ((R (m + 1)).drop 1) ⟨?_,
      (hR_spec (m + 1)).2.drop_one_bool (by rw [hR_len]; omega)⟩
    obtain ⟨i, hi⟩ := (hR_spec (m + 1)).1
    have h1 := congrArg (List.drop 1) hi
    rw [infSlice_drop, Nat.add_sub_cancel] at h1; exact ⟨i + 1, h1⟩
  refine ⟨R, hR_spec, hR_uniq, fun k ↦ ?_⟩
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m; rw [show m + (k + 1) = (m + 1) + k by omega, ← List.drop_drop, ih (m + 1), hR_drop m]

private lemma exists_prefix_eq_rightSpecial {w : ℕ → Bool}
    (hrec : IsRecurrentOneSided w) (haper : ¬ IsEventuallyPeriodicOneSided w)
    {R : ℕ → List Bool}
    (hR_uniq : ∀ m : ℕ, ∀ v, v ∈ oneSidedLanguageOfLength w m ∧ IsRightSpecial w v → v = R m)
    (i n : ℕ) : ∃ m : ℕ, n ≤ m ∧ infSlice w i m = R m := by
  by_contra hno; push Not at hno
  have hdet : ∀ m : ℕ, n ≤ m → ∀ j : ℕ,
      infSlice w j m = infSlice w i m → w (j + m) = w (i + m) := fun m hm j hij ↦ by
    by_contra hne
    have hrs := isRightSpecial_of_two_extensions (i := i) (j := j) (v := infSlice w i m)
      (by rw [length_infSlice]) (by rw [length_infSlice]; exact hij)
      (by rw [length_infSlice]; exact Ne.symm hne)
    exact hno m hm (hR_uniq m _ ⟨⟨i, rfl⟩, hrs⟩)
  have htail : ∀ j : ℕ, infSlice w j n = infSlice w i n →
      ∀ d : ℕ, infSlice w j (n + d) = infSlice w i (n + d) := fun j hij d ↦ by
    induction d with
    | zero => simpa using hij
    | succ d ih =>
      have hw_eq := hdet (n + d) (by omega) j ih
      rw [← Nat.add_assoc, infSlice_add w j (n + d) 1, infSlice_add w i (n + d) 1,
        infSlice_one, infSlice_one, ih, hw_eq]
  obtain ⟨j, hj_ge, hj_eq⟩ := hrec (infSlice w i n) ⟨i, by rw [length_infSlice]⟩ (i + 1)
  rw [length_infSlice] at hj_eq
  exact haper ⟨j - i, by omega, i + n, fun t ht ↦ by
    have h1 := hdet (n + (t - (i + n))) (by omega) j (htail j hj_eq (t - (i + n)))
    rwa [show j + (n + (t - (i + n))) = t + (j - i) by omega,
      show i + (n + (t - (i + n))) = t by omega] at h1⟩

private lemma exists_two_returnWords_of_rightSpecial_seq {w : ℕ → Bool}
    (hrec : IsRecurrentOneSided w) {R : ℕ → List Bool}
    (hR_spec : ∀ m : ℕ, R m ∈ oneSidedLanguageOfLength w m ∧ IsRightSpecial w (R m))
    (hR_drop : ∀ k m : ℕ, (R (m + k)).drop k = R m)
    {u : List Bool} (hu : u ∈ oneSidedWordFactors w)
    {M₀ : ℕ} (hM₀_ge : u.length ≤ M₀) (hM₀_eq : u <+: R M₀) :
    ∃ r₀ r₁ : List Bool, r₀ ≠ r₁ ∧ r₀ ∈ returnWords w u ∧ r₁ ∈ returnWords w u := by
  classical
  have hexP : ∃ k : ℕ, u.length ≤ k ∧ u <+: R k := ⟨M₀, hM₀_ge, hM₀_eq⟩
  let m := Nat.find hexP
  have hm_ge : u.length ≤ m := (Nat.find_spec hexP).1
  have hm_pref : u <+: R m := (Nat.find_spec hexP).2
  have hm_min : ∀ k : ℕ, u.length ≤ k → k < m → ¬ (u <+: R k) := fun k hku hkm hp ↦
    Nat.find_min hexP hkm ⟨hku, hp⟩
  have hR_len : (R m).length = m := length_eq_of_mem_oneSidedLanguageOfLength (hR_spec m).1
  have hex_ext : ∀ b : Bool, ∃ i : ℕ, infSlice w i (m + 1) = R m ++ [b] := fun b ↦ by
    have hrs := (hR_spec m).2
    rw [isRightSpecial_bool_iff] at hrs
    cases b with
    | false =>
      obtain ⟨i, hi⟩ := hrs.1
      rw [List.length_append, List.length_singleton, hR_len] at hi; exact ⟨i, hi⟩
    | true =>
      obtain ⟨i, hi⟩ := hrs.2
      rw [List.length_append, List.length_singleton, hR_len] at hi; exact ⟨i, hi⟩
  choose idx hidx using hex_ext
  have hocc_idx : ∀ b : Bool, infSlice w (idx b) u.length = u := fun b ↦ by
    rcases hm_pref with ⟨rest, hrest⟩
    have htake := congrArg (List.take u.length) (hidx b)
    rwa [infSlice_take, Nat.min_eq_left (by omega), ← hrest, List.append_assoc,
      List.take_left] at htake
  have hno_early : ∀ (b : Bool) (t : ℕ), 0 < t → t + u.length ≤ m →
      infSlice w (idx b + t) u.length ≠ u := fun b t ht0 htm heq ↦ by
    have hdrop := congrArg (fun l : List Bool ↦ (l.drop t).take u.length) (hidx b)
    rw [infSlice_drop, infSlice_take, Nat.min_eq_left (by omega),
      List.drop_append_of_le_length (by rw [hR_len]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, hR_len]; omega)] at hdrop
    have hrm : (R m).drop t = R (m - t) := by
      have hm_eq : m = (m - t) + t := by omega
      calc (R m).drop t = (R ((m - t) + t)).drop t := by rw [← hm_eq]
        _ = R (m - t) := hR_drop t (m - t)
    rw [hrm, heq] at hdrop
    exact hm_min (m - t) (by omega) (by omega) (hdrop ▸ List.take_prefix u.length (R (m - t)))
  have hex_next : ∀ b : Bool, ∃ j : ℕ, idx b < j ∧ infSlice w j u.length = u := fun b ↦ by
    obtain ⟨j, hj_ge, hj⟩ := hrec u hu (idx b + 1); exact ⟨j, by omega, hj⟩
  let nextOcc : Bool → ℕ := fun b ↦ Nat.find (hex_next b)
  have hnext_gt : ∀ b : Bool, idx b < nextOcc b := fun b ↦ (Nat.find_spec (hex_next b)).1
  have hnext_eq : ∀ b : Bool, infSlice w (nextOcc b) u.length = u := fun b ↦
    (Nat.find_spec (hex_next b)).2
  let ret : Bool → List Bool := fun b ↦ infSlice w (idx b) (nextOcc b - idx b)
  have hret_mem : ∀ b : Bool, ret b ∈ returnWords w u := fun b ↦ by
    rw [mem_returnWords_iff, isReturnWord_iff]
    exact ⟨idx b, nextOcc b, hnext_gt b, hocc_idx b, hnext_eq b,
      fun k h1 h2 heq ↦ Nat.find_min (hex_next b) h2 ⟨h1, heq⟩, rfl⟩
  have hret_ne : ret false ≠ ret true := fun heq ↦ by
    have hpref_ret : ∀ b : Bool, R m ++ [b] <+: ret b ++ u := fun b ↦ by
      have hgt_m : m < (nextOcc b - idx b) + u.length := by
        by_contra hle_m
        exact hno_early b (nextOcc b - idx b) (by have := hnext_gt b; omega) (by omega)
          (by rw [show idx b + (nextOcc b - idx b) = nextOcc b by have := hnext_gt b; omega]
              exact hnext_eq b)
      have hslice_ext : infSlice w (idx b) ((nextOcc b - idx b) + u.length) = ret b ++ u := by
        dsimp [ret]; rw [infSlice_add, show idx b + (nextOcc b - idx b) = nextOcc b by
          have := hnext_gt b; omega, hnext_eq b]
      have htake := congrArg (List.take (m + 1)) hslice_ext
      rw [infSlice_take, Nat.min_eq_left (by omega), hidx b] at htake
      exact htake ▸ List.take_prefix (m + 1) (ret b ++ u)
    rcases hpref_ret false with ⟨q₀, hq₀⟩; rcases hpref_ret true with ⟨q₁, hq₁⟩
    have hcomb : R m ++ ([false] ++ q₀) = R m ++ ([true] ++ q₁) := by
      have h1 : (R m ++ [false]) ++ q₀ = (R m ++ [true]) ++ q₁ := by
        rw [hq₀, heq, ← hq₁]
      simp [List.append_assoc] at h1
    have hget := congrArg (fun l : List Bool ↦ l[(R m).length]?) hcomb
    simp at hget
  exact ⟨ret false, ret true, hret_ne, hret_mem false, hret_mem true⟩

private lemma returnWords_subset_pair_of_unique_rightSpecial {w : ℕ → Bool}
    {R : ℕ → List Bool}
    (hR_uniq : ∀ m : ℕ, ∀ v, v ∈ oneSidedLanguageOfLength w m ∧ IsRightSpecial w v → v = R m)
    (hR_drop : ∀ k m : ℕ, (R (m + k)).drop k = R m)
    {u r₀ r₁ : List Bool} (hr₀ : r₀ ∈ returnWords w u) (hr₁ : r₁ ∈ returnWords w u)
    (hne01 : r₀ ≠ r₁) : returnWords w u ⊆ {r₀, r₁} := by
  intro r hr; by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  let f3 : Fin 3 → List Bool := ![r, r₀, r₁]
  have hf3_mem : ∀ idx : Fin 3, IsReturnWord w u (f3 idx) := fun idx ↦ by
    fin_cases idx <;> [exact hr; exact hr₀; exact hr₁]
  have hf3_inj : Function.Injective f3 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f3] at hab
    all_goals first
      | rfl
      | exact absurd hab hnot.1
      | exact absurd hab hnot.2
      | exact absurd hab.symm hnot.1
      | exact absurd hab.symm hnot.2
      | exact absurd hab hne01
      | exact absurd hab.symm hne01
  choose pos hpos_slice hpos_no using
    fun idx : Fin 3 ↦ (hf3_mem idx).exists_complete_infSlice
  let L : ℕ := ((f3 0).length + u.length) + ((f3 1).length + u.length) +
    ((f3 2).length + u.length) + 1
  have hL_ge : ∀ idx : Fin 3, (f3 idx).length + u.length < L := fun idx ↦ by
    fin_cases idx <;> dsimp [L] <;> omega
  have hbranch : ∀ a b : Fin 3, a ≠ b →
      ∃ p : ℕ, u.length ≤ p ∧ p < (f3 a).length + u.length ∧
        infSlice w (pos a) p = R p ∧
        infSlice w (pos a) p = infSlice w (pos b) p ∧
        w (pos a + p) ≠ w (pos b + p) := fun a b hab ↦ by
    have hne_f : f3 a ≠ f3 b := fun h ↦ hab (hf3_inj h)
    have hdiff : ∃ t < L, w (pos a + t) ≠ w (pos b + t) := by
      by_contra hall; push Not at hall
      have hslice_eq : infSlice w (pos a) L = infSlice w (pos b) L :=
        List.ext_getElem (by simp) fun t ht _ ↦ by
          rw [length_infSlice] at ht; simp [getElem_infSlice, hall t ht]
      have htake_a : (infSlice w (pos a) L).take ((f3 a).length + u.length) = f3 a ++ u := by
        rw [infSlice_take, Nat.min_eq_left (hL_ge a).le, hpos_slice a]
      have htake_b : (infSlice w (pos a) L).take ((f3 b).length + u.length) = f3 b ++ u := by
        rw [hslice_eq, infSlice_take, Nat.min_eq_left (hL_ge b).le, hpos_slice b]
      rcases htake_a ▸ List.take_prefix _ _ with ⟨qa, hqa⟩
      rcases htake_b ▸ List.take_prefix _ _ with ⟨qb, hqb⟩
      rcases prefix_or_prefix_of_eq_append (hqa.trans hqb.symm) with hp | hp
      · exact (hf3_mem a).not_isPrefix_complete (hf3_mem b) hne_f hp
      · exact (hf3_mem b).not_isPrefix_complete (hf3_mem a) hne_f.symm hp
    let p := Nat.find hdiff
    have hp_lt_L : p < L := (Nat.find_spec hdiff).1
    have hp_ne : w (pos a + p) ≠ w (pos b + p) := (Nat.find_spec hdiff).2
    have hpref_p : infSlice w (pos a) p = infSlice w (pos b) p :=
      List.ext_getElem (by simp) fun t ht _ ↦ by
        rw [length_infSlice] at ht; rw [getElem_infSlice, getElem_infSlice]
        by_contra hne_t; exact Nat.find_min hdiff ht ⟨ht.trans hp_lt_L, hne_t⟩
    have hrs_p := isRightSpecial_of_two_extensions (i := pos a) (j := pos b)
      (v := infSlice w (pos a) p) (by rw [length_infSlice])
      (by rw [length_infSlice]; exact hpref_p.symm) (by rw [length_infSlice]; exact hp_ne)
    have hp_R : infSlice w (pos a) p = R p := hR_uniq p _ ⟨⟨pos a, rfl⟩, hrs_p⟩
    have hp_ge_u : u.length ≤ p := by
      by_contra hlt_u
      have hpu : ∀ c : Fin 3, infSlice w (pos c) u.length = u := fun c ↦ by
        rcases (hf3_mem c).prefix_complete with ⟨q, hq⟩
        have ht2 := congrArg (List.take u.length) (hpos_slice c)
        rwa [infSlice_take, Nat.min_eq_left (by omega), ← hq, List.take_left] at ht2
      exact hp_ne (infSlice_getElem_of_eq ((hpu a).trans (hpu b).symm) (by omega))
    have hp_lt_a : p < (f3 a).length + u.length := by
      by_contra hge_a
      have hp_ge_a : (f3 a).length + u.length ≤ p := Nat.not_lt.mp hge_a
      have htake_a : (infSlice w (pos a) p).take ((f3 a).length + u.length) = f3 a ++ u := by
        rw [infSlice_take, Nat.min_eq_left hp_ge_a, hpos_slice a]
      have hp_a_pref : f3 a ++ u <+: infSlice w (pos b) p :=
        hpref_p ▸ (htake_a ▸ List.take_prefix _ _)
      have hle_b : (f3 b).length + u.length ≤ p := by
        by_contra hlt_b
        have hp_lt_b : p < (f3 b).length + u.length := Nat.not_le.mp hlt_b
        have hp_b_pref : infSlice w (pos b) p <+: f3 b ++ u := by
          have htake := congrArg (List.take p) (hpos_slice b)
          rw [infSlice_take, Nat.min_eq_left hp_lt_b.le] at htake
          exact htake ▸ List.take_prefix p _
        exact (hf3_mem a).not_isPrefix_complete (hf3_mem b) hne_f (hp_a_pref.trans hp_b_pref)
      have htake_b : (infSlice w (pos a) p).take ((f3 b).length + u.length) = f3 b ++ u := by
        rw [hpref_p, infSlice_take, Nat.min_eq_left hle_b, hpos_slice b]
      rcases htake_a ▸ List.take_prefix _ _ with ⟨qa, hqa⟩
      rcases htake_b ▸ List.take_prefix _ _ with ⟨qb, hqb⟩
      rcases prefix_or_prefix_of_eq_append (hqa.trans hqb.symm) with hp_cmp | hp_cmp
      · exact (hf3_mem a).not_isPrefix_complete (hf3_mem b) hne_f hp_cmp
      · exact (hf3_mem b).not_isPrefix_complete (hf3_mem a) hne_f.symm hp_cmp
    exact ⟨p, hp_ge_u, hp_lt_a, hp_R, hpref_p, hp_ne⟩
  have htwo_branches : ∀ (idx : Fin 3) (q₁ q₂ : ℕ),
      u.length ≤ q₁ → q₁ < q₂ → q₂ < (f3 idx).length + u.length →
      infSlice w (pos idx) q₁ = R q₁ → infSlice w (pos idx) q₂ = R q₂ → False :=
    fun idx q₁ q₂ hq₁_u hq₁₂ hq₂_len hq₁_R hq₂_R ↦ by
      set t := q₂ - q₁
      have hdrop := congrArg (List.drop t) hq₂_R
      rw [infSlice_drop, show q₂ - t = q₁ by omega, show q₂ = q₁ + t by omega,
        hR_drop t q₁, ← hq₁_R] at hdrop
      have hu_occ : infSlice w (pos idx + t) u.length = u := by
        have htake := congrArg (List.take u.length) hdrop
        rw [infSlice_take, infSlice_take, Nat.min_eq_left hq₁_u] at htake
        rcases (hf3_mem idx).prefix_complete with ⟨q, hq⟩
        have htake0 := congrArg (List.take u.length) (hpos_slice idx)
        rw [infSlice_take, Nat.min_eq_left (by omega), ← hq, List.take_left] at htake0
        exact htake.trans htake0
      exact hpos_no idx t (by omega) (by omega) hu_occ
  obtain ⟨p₁₂, hp₁₂_u, hp₁₂_lt, hp₁₂_R, hp₁₂_eq, hp₁₂_ne⟩ := hbranch 0 1 (by decide)
  obtain ⟨p₁₃, hp₁₃_u, hp₁₃_lt, hp₁₃_R, hp₁₃_eq, hp₁₃_ne⟩ := hbranch 0 2 (by decide)
  rcases lt_trichotomy p₁₂ p₁₃ with hlt | heq_p | hgt
  · exact htwo_branches 0 p₁₂ p₁₃ hp₁₂_u hlt hp₁₃_lt hp₁₂_R hp₁₃_R
  · subst heq_p
    have hw23 : w (pos 1 + p₁₂) = w (pos 2 + p₁₂) :=
      bool_eq_of_ne_of_ne _ _ _ hp₁₂_ne hp₁₃_ne
    obtain ⟨p₂₃, hp₂₃_u, hp₂₃_lt, hp₂₃_R, hp₂₃_eq, hp₂₃_ne⟩ := hbranch 1 2 (by decide)
    have hp₁₂_lt_1 : p₁₂ < (f3 1).length + u.length := by
      by_contra hge1
      have hp0_pref : infSlice w (pos 0) p₁₂ <+: f3 0 ++ u := by
        have htake := congrArg (List.take p₁₂) (hpos_slice 0)
        rw [infSlice_take, Nat.min_eq_left hp₁₂_lt.le] at htake
        exact htake ▸ List.take_prefix p₁₂ _
      have htake_1 : (infSlice w (pos 0) p₁₂).take ((f3 1).length + u.length) = f3 1 ++ u := by
        rw [hp₁₂_eq, infSlice_take, Nat.min_eq_left (by omega), hpos_slice 1]
      have hp1_pref : f3 1 ++ u <+: infSlice w (pos 0) p₁₂ := htake_1 ▸ List.take_prefix _ _
      exact (hf3_mem 1).not_isPrefix_complete (hf3_mem 0) (Ne.symm hnot.1) (hp1_pref.trans hp0_pref)
    have hp₁₂_lt_p₂₃ : p₁₂ < p₂₃ := by
      by_contra hle23; push Not at hle23
      rcases eq_or_lt_of_le hle23 with rfl | hlt23
      · exact hp₂₃_ne hw23
      · exact hp₂₃_ne ((infSlice_getElem_of_eq hp₁₂_eq hlt23).symm.trans
          (infSlice_getElem_of_eq hp₁₃_eq hlt23))
    exact htwo_branches 1 p₁₂ p₂₃ hp₁₂_u hp₁₂_lt_p₂₃ hp₂₃_lt (hp₁₂_eq.symm.trans hp₁₂_R) hp₂₃_R
  · exact htwo_branches 0 p₁₃ p₁₂ hp₁₃_u hgt hp₁₂_lt hp₁₃_R hp₁₂_R

/-- Forward direction of Vuillon's theorem: in a binary word `w` with `p_w(n) = n + 1`, every
factor has exactly `2` return words. -/
theorem ncard_returnWords_eq_two_of_complexity_eq_succ {w : ℕ → Bool}
    (hcomp : ∀ n : ℕ, oneSidedComplexity w n = n + 1) :
    ∀ u ∈ oneSidedWordFactors w, (returnWords w u).ncard = 2 := by
  have hrec : IsRecurrentOneSided w := isRecurrentOneSided_of_oneSidedComplexity_eq_succ hcomp
  have haper : ¬ IsEventuallyPeriodicOneSided w :=
    not_isEventuallyPeriodicOneSided_of_complexity_eq_succ hcomp
  obtain ⟨R, hR_spec, hR_uniq, hR_drop⟩ := exists_unique_rightSpecial_seq hcomp
  intro u ⟨i₀, hi₀⟩
  obtain ⟨M₀, hM₀_ge, hM₀_eq⟩ := exists_prefix_eq_rightSpecial hrec haper hR_uniq i₀ u.length
  have hM₀_pref : u <+: R M₀ := by
    have htake : List.take u.length (R M₀) = u := by
      rw [← hM₀_eq, infSlice_take, Nat.min_eq_left hM₀_ge, hi₀]
    exact htake ▸ List.take_prefix u.length (R M₀)
  obtain ⟨r₀, r₁, hne01, hr₀, hr₁⟩ :=
    exists_two_returnWords_of_rightSpecial_seq hrec hR_spec hR_drop ⟨i₀, hi₀⟩ hM₀_ge hM₀_pref
  have hsub := returnWords_subset_pair_of_unique_rightSpecial hR_uniq hR_drop hr₀ hr₁ hne01
  have heq_set : returnWords w u = {r₀, r₁} := by
    refine Set.Subset.antisymm hsub ?_
    rintro r (rfl | rfl)
    · exact hr₀
    · exact hr₁
  rw [heq_set, Set.ncard_pair hne01]

/-- Every irrational characteristic Sturmian word `List.characteristicSturmian θ` (`θ ∈ (0, 1) \ ℚ`)
has exactly `2` return words for every factor. -/
theorem ncard_returnWords_characteristicSturmian {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ_irr : Irrational θ) :
    ∀ u ∈ oneSidedWordFactors (List.characteristicSturmian θ),
      (returnWords (List.characteristicSturmian θ) u).ncard = 2 :=
  ncard_returnWords_eq_two_of_complexity_eq_succ
    (oneSidedComplexity_characteristicSturmian ⟨hθ0, hθ1⟩ hθ_irr)

/-- Negative witness: for the constant word `fun _ ↦ false`, the factor `[false]` has only `1`
return word (`{[false]}`), showing the `2`-return-word property fails for periodic words. -/
theorem ncard_returnWords_const_false_witness :
    [false] ∈ oneSidedWordFactors (fun _ : ℕ ↦ false) ∧
      (returnWords (fun _ : ℕ ↦ false) [false]).ncard = 1 := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  have heq : returnWords (fun _ : ℕ ↦ false) [false] = {[false]} := by
    ext r
    simp only [mem_returnWords_iff, isReturnWord_iff, List.length_singleton, infSlice_one,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j, hij, _, _, hno, rfl⟩
      have hj_eq : j = i + 1 := by
        by_contra hne
        exact hno (i + 1) (by omega) (by omega) rfl
      rw [hj_eq, Nat.add_sub_cancel_left]; rfl
    · rintro rfl
      exact ⟨0, 1, Nat.zero_lt_one, by simp, by simp, fun _ h1 h2 _ ↦ by omega, by simp⟩
  rw [heq, Set.ncard_singleton]

end ForwardVuillon

end InfiniteWord
