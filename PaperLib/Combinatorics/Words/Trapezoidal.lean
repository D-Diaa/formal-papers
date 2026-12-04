module

public import PaperLib.Combinatorics.Words.SubwordComplexity
public import PaperLib.Combinatorics.Words.Palindrome

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Trapezoidal Words, Factor Symmetry, and Balanced Binary Words

This module develops finite trapezoidal words (`List.IsTrapezoidalWord`), factor-symmetric words
(`List.IsFactorSymmetric`), de Luca's isosceles-trapezoid complexity characterization, the
equivalence between trapezoidal and factor-symmetric words over arbitrary alphabets, and the
$1$-balanced-to-trapezoidal implication (`List.IsBalanced`) for binary words, under standard
Lean axioms.
-/

public section

namespace List

section TrapezoidalAndFactorSymmetric

private lemma isInfix_reverse_iff {α : Type*} {f w : List α} :
    f <:+: w.reverse ↔ f.reverse <:+: w := by
  refine ⟨fun ⟨s, t, h⟩ ↦ ⟨t.reverse, s.reverse, ?_⟩,
    fun ⟨s, t, h⟩ ↦ ⟨t.reverse, s.reverse, ?_⟩⟩
  · simpa [reverse_append, append_assoc] using congrArg reverse h
  · simpa [reverse_append, append_assoc] using congrArg reverse h

private lemma eq_take_append_singleton_of_length_succ {α : Type*} {g : List α} {m : ℕ}
    (hg : g.length = m + 1) : ∃ a : α, g = g.take m ++ [a] := by
  obtain ⟨a, ha⟩ := length_eq_one_iff.mp (by simp [hg] : (g.drop m).length = 1)
  exact ⟨a, by rw [← ha, take_append_drop]⟩

variable {α : Type*} [DecidableEq α]

private lemma subwordSet_subset_of_infix {u w : List α} (hu : u <:+: w) (k : ℕ) :
    u.subwordSet k ⊆ w.subwordSet k := fun f hf ↦ by
  rw [mem_subwordSet] at hf ⊢; exact ⟨hf.1.trans hu, hf.2⟩

private lemma subwordSet_reverse (k : ℕ) (w : List α) :
    w.reverse.subwordSet k = (w.subwordSet k).image List.reverse := by
  ext f
  simp only [mem_subwordSet, Finset.mem_image, isInfix_reverse_iff]
  refine ⟨fun ⟨hf, hlen⟩ ↦ ⟨f.reverse, ⟨hf, by simp [hlen]⟩, reverse_reverse f⟩, ?_⟩
  rintro ⟨g, ⟨hg, hlen⟩, rfl⟩
  exact ⟨by simpa using hg, by simp [hlen]⟩

private lemma subwordComplexity_reverse (k : ℕ) (w : List α) :
    w.reverse.subwordComplexity k = w.subwordComplexity k := by
  rw [subwordComplexity_def, subwordSet_reverse,
    Finset.card_image_of_injective _ reverse_injective, ← subwordComplexity_def]

private lemma subwordSet_map {β : Type*} [DecidableEq β] (f : α → β) (w : List α) (k : ℕ) :
    (w.map f).subwordSet k = (w.subwordSet k).image (List.map f) := by
  ext v
  simp only [mem_subwordSet_iff_exists_take_drop, length_map, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(w.drop i).take k, ⟨i, hi, rfl⟩, by rw [map_take, map_drop]⟩
  · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by rw [map_take, map_drop]⟩

private lemma subwordComplexity_map_of_injective {β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) (k : ℕ) :
    (w.map f).subwordComplexity k = w.subwordComplexity k := by
  rw [subwordComplexity_def, subwordSet_map,
    Finset.card_image_of_injective _ (List.map_injective_iff.mpr hf), ← subwordComplexity_def]

/-- A finite word `w : List α` is trapezoidal if $\mathcal{C}_k(w) \le k + 1$ for every
$0 \le k \le |w|$. -/
@[expose] def IsTrapezoidalWord (w : List α) : Prop :=
  ∀ k ≤ w.length, w.subwordComplexity k ≤ k + 1

/-- Definitional unfolding of `List.IsTrapezoidalWord`. -/
theorem isTrapezoidalWord_def (w : List α) :
    IsTrapezoidalWord w = ∀ k ≤ w.length, w.subwordComplexity k ≤ k + 1 := rfl

/-- Logical characterization of `List.IsTrapezoidalWord`. -/
@[simp, grind =] theorem isTrapezoidalWord_iff {w : List α} :
    IsTrapezoidalWord w ↔ ∀ k ≤ w.length, w.subwordComplexity k ≤ k + 1 := Iff.rfl

/-- Decidability of `List.IsTrapezoidalWord` over an alphabet with decidable equality. -/
instance instDecidablePredIsTrapezoidalWord : DecidablePred (IsTrapezoidalWord (α := α)) :=
  fun _ ↦ decidable_of_iff _ isTrapezoidalWord_iff.symm

/-- Every contiguous factor of a trapezoidal word is trapezoidal. -/
theorem IsTrapezoidalWord.of_infix {u w : List α} (hw : IsTrapezoidalWord w) (hu : u <:+: w) :
    IsTrapezoidalWord u := by
  rw [isTrapezoidalWord_iff] at hw ⊢
  intro k hk
  rw [subwordComplexity_def]
  exact (Finset.card_le_card (subwordSet_subset_of_infix hu k)).trans
    (hw k (hk.trans hu.length_le))

/-- Reversing a trapezoidal word preserves trapezoidalness. -/
theorem IsTrapezoidalWord.reverse {w : List α} (hw : IsTrapezoidalWord w) :
    IsTrapezoidalWord w.reverse := by
  rw [isTrapezoidalWord_iff] at hw ⊢
  intro k hk; rw [length_reverse] at hk; rw [subwordComplexity_reverse]; exact hw k hk

/-- Word reversal preserves and reflects `List.IsTrapezoidalWord`. -/
@[grind =] theorem isTrapezoidalWord_reverse_iff {w : List α} :
    IsTrapezoidalWord w.reverse ↔ IsTrapezoidalWord w :=
  ⟨fun h ↦ by simpa using h.reverse, IsTrapezoidalWord.reverse⟩

/-- Applying an injective letterwise map preserves `List.IsTrapezoidalWord`. -/
theorem IsTrapezoidalWord.map_of_injective {β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {w : List α} (hw : IsTrapezoidalWord w) :
    IsTrapezoidalWord (w.map f) := by
  rw [isTrapezoidalWord_iff] at hw ⊢
  intro k hk; rw [length_map] at hk; rw [subwordComplexity_map_of_injective hf]; exact hw k hk

/-- A finite word `w : List α` is factor-symmetric if
$\mathcal{C}_k(w) = \mathcal{C}_{|w| - k}(w)$ for every $0 \le k \le |w|$. -/
@[expose] def IsFactorSymmetric (w : List α) : Prop :=
  ∀ k ≤ w.length, w.subwordComplexity k = w.subwordComplexity (w.length - k)

/-- Definitional unfolding of `List.IsFactorSymmetric`. -/
theorem isFactorSymmetric_def (w : List α) :
    IsFactorSymmetric w =
      ∀ k ≤ w.length, w.subwordComplexity k = w.subwordComplexity (w.length - k) := rfl

/-- Logical characterization of `List.IsFactorSymmetric`. -/
@[simp, grind =] theorem isFactorSymmetric_iff {w : List α} :
    IsFactorSymmetric w ↔
      ∀ k ≤ w.length, w.subwordComplexity k = w.subwordComplexity (w.length - k) := Iff.rfl

/-- Decidability of `List.IsFactorSymmetric` over an alphabet with decidable equality. -/
instance instDecidablePredIsFactorSymmetric : DecidablePred (IsFactorSymmetric (α := α)) :=
  fun _ ↦ decidable_of_iff _ isFactorSymmetric_iff.symm

/-- Reversing a factor-symmetric word preserves factor symmetry. -/
theorem IsFactorSymmetric.reverse {w : List α} (hw : IsFactorSymmetric w) :
    IsFactorSymmetric w.reverse := by
  rw [isFactorSymmetric_iff] at hw ⊢
  intro k hk; rw [length_reverse] at hk ⊢
  rw [subwordComplexity_reverse, subwordComplexity_reverse]; exact hw k hk

/-- Word reversal preserves and reflects `List.IsFactorSymmetric`. -/
@[grind =] theorem isFactorSymmetric_reverse_iff {w : List α} :
    IsFactorSymmetric w.reverse ↔ IsFactorSymmetric w :=
  ⟨fun h ↦ by simpa using h.reverse, IsFactorSymmetric.reverse⟩

/-- Applying an injective letterwise map preserves `List.IsFactorSymmetric`. -/
theorem IsFactorSymmetric.map_of_injective {β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {w : List α} (hw : IsFactorSymmetric w) :
    IsFactorSymmetric (w.map f) := by
  rw [isFactorSymmetric_iff] at hw ⊢
  intro k hk; rw [length_map] at hk ⊢
  rw [subwordComplexity_map_of_injective hf, subwordComplexity_map_of_injective hf]; exact hw k hk

/-- Every factor-symmetric word is trapezoidal:
$\mathcal{C}_k(w) = \mathcal{C}_{|w| - k}(w) \le k + 1$. -/
theorem IsFactorSymmetric.isTrapezoidalWord {w : List α} (hw : IsFactorSymmetric w) :
    IsTrapezoidalWord w := by
  rw [isTrapezoidalWord_iff]
  intro k hk
  rw [hw k hk, Tuple.listSubwordComplexity_eq_subwordComplexity_get]
  have hle := Tuple.subwordComplexity_le_sub (w.length - k) w.get; omega

end TrapezoidalAndFactorSymmetric

section TrapezoidCharacterization

variable {α : Type*} [DecidableEq α]

private lemma image_take_subwordSet_subset (w : List α) (k : ℕ) :
    (w.subwordSet (k + 1)).image (take k) ⊆ w.subwordSet k := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨hg_inf, hg_len⟩ := (mem_subwordSet (k + 1) w g).mp hg
  exact (mem_subwordSet k w (g.take k)).mpr
    ⟨(take_prefix k g).isInfix.trans hg_inf, by simp [hg_len]⟩

private lemma subwordSet_append_singleton {w' : List α} {c : α} {k : ℕ}
    (hk : k ≤ w'.length + 1) :
    (w' ++ [c]).subwordSet k =
      insert ((w' ++ [c]).drop (w'.length + 1 - k)) (w'.subwordSet k) := by
  ext f
  simp only [Finset.mem_insert]
  constructor
  · intro hf
    obtain ⟨i, hi, rfl⟩ := mem_subwordSet_iff_exists_take_drop.mp hf
    simp only [length_append, length_singleton] at hi
    by_cases hik : i < w'.length + 1 - k
    · right
      have hk_le : k ≤ (w'.drop i).length := by rw [length_drop]; omega
      rw [drop_append_of_le_length (by omega), take_append_of_le_length hk_le]
      exact mem_subwordSet_iff_exists_take_drop.mpr ⟨i, hik, rfl⟩
    · left
      rw [show i = w'.length + 1 - k by omega, take_of_length_le]
      simp only [length_drop, length_append, length_singleton]; omega
  · rintro (rfl | hf)
    · refine (mem_subwordSet k (w' ++ [c]) _).mpr ⟨(drop_suffix _ _).isInfix, ?_⟩
      simp only [length_drop, length_append, length_singleton]; omega
    · exact subwordSet_subset_of_infix (prefix_append w' [c]).isInfix k hf

private lemma drop_mem_subwordSet_of_le {w' : List α} {c : α} {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ w'.length + 1)
    (hmem : (w' ++ [c]).drop (w'.length + 1 - k₂) ∈ w'.subwordSet k₂) :
    (w' ++ [c]).drop (w'.length + 1 - k₁) ∈ w'.subwordSet k₁ := by
  obtain ⟨hinf, _⟩ := (mem_subwordSet k₂ w' _).mp hmem
  have hdrop : (w' ++ [c]).drop (w'.length + 1 - k₁) =
      ((w' ++ [c]).drop (w'.length + 1 - k₂)).drop (k₂ - k₁) := by
    rw [drop_drop, show w'.length + 1 - k₂ + (k₂ - k₁) = w'.length + 1 - k₁ by omega]
  refine (mem_subwordSet k₁ w' _).mpr ⟨hdrop ▸ (drop_suffix _ _).isInfix.trans hinf, ?_⟩
  simp only [length_drop, length_append, length_singleton]; omega

private lemma image_take_subwordSet_append_eq {w' : List α} {c : α} {k : ℕ}
    (hmem : (w' ++ [c]).drop (w'.length + 1 - k) ∈ w'.subwordSet k) :
    ((w' ++ [c]).subwordSet (k + 1)).image (take k) = (w' ++ [c]).subwordSet k := by
  apply Finset.Subset.antisymm (image_take_subwordSet_subset (w' ++ [c]) k)
  obtain ⟨hinf_drop, hlen_drop⟩ := (mem_subwordSet k w' _).mp hmem
  have hk_le : k ≤ w'.length := hlen_drop ▸ hinf_drop.length_le
  rw [subwordSet_append_singleton (by omega), Finset.insert_eq_of_mem hmem]
  intro f hf
  obtain ⟨⟨s, t, hst⟩, hf_len⟩ := (mem_subwordSet k w' f).mp hf
  rw [Finset.mem_image]
  cases t with
  | nil =>
    exact ⟨f ++ [c], (mem_subwordSet (k + 1) (w' ++ [c]) (f ++ [c])).mpr
      ⟨⟨s, [], by simpa [append_assoc] using congrArg (· ++ [c]) hst⟩, by simp [hf_len]⟩,
      take_left' hf_len⟩
  | cons d t' =>
    exact ⟨f ++ [d], (mem_subwordSet (k + 1) (w' ++ [c]) (f ++ [d])).mpr
      ⟨⟨s, t' ++ [c], by simpa [append_assoc] using congrArg (· ++ [c]) hst⟩, by simp [hf_len]⟩,
      take_left' hf_len⟩

private lemma not_between_trapezoid_bounds {w' : List α} {c : α} {J K : ℕ}
    (h2J : 2 * J ≤ w'.length)
    (hJ : ∀ k ≤ w'.length,
      w'.subwordComplexity k = min (k + 1) (min (J + 1) (w'.length + 1 - k)))
    (hbefore : ∀ k < K, (w' ++ [c]).drop (w'.length + 1 - k) ∈ w'.subwordSet k)
    (hK_notMem : (w' ++ [c]).drop (w'.length + 1 - K) ∉ w'.subwordSet K)
    (hJK : J + 1 < K) (hKn : K < w'.length - J + 1) : False := by
  set w := w' ++ [c]
  have hcard_lt : ∀ k < K, w.subwordComplexity k = w'.subwordComplexity k := fun k hk ↦ by
    rw [subwordComplexity_def, subwordSet_append_singleton (by omega),
      Finset.insert_eq_of_mem (hbefore k hk), ← subwordComplexity_def]
  have hcard_K : (w.subwordSet K).card = J + 2 := by
    rw [subwordSet_append_singleton (by omega), Finset.card_insert_of_notMem hK_notMem,
      ← subwordComplexity_def, hJ K (by omega)]; omega
  have hcard_K1 : (w.subwordSet (K - 1)).card = J + 1 := by
    rw [← subwordComplexity_def, hcard_lt (K - 1) (by omega), hJ (K - 1) (by omega)]; omega
  have hmaps : Set.MapsTo (take (K - 1)) (w.subwordSet K) (w.subwordSet (K - 1)) := fun f hf ↦ by
    have hf' : f ∈ w.subwordSet ((K - 1) + 1) := by rwa [show (K - 1) + 1 = K by omega]
    exact image_take_subwordSet_subset w (K - 1) (Finset.mem_image_of_mem (take (K - 1)) hf')
  obtain ⟨g₁, hg₁, g₂, hg₂, hg_ne, htake_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by omega : (w.subwordSet (K - 1)).card <
      (w.subwordSet K).card) hmaps
  obtain ⟨hg₁_inf, hg₁_len⟩ := (mem_subwordSet K w g₁).mp hg₁
  obtain ⟨hg₂_inf, hg₂_len⟩ := (mem_subwordSet K w g₂).mp hg₂
  obtain ⟨a, ha⟩ := eq_take_append_singleton_of_length_succ (m := K - 1)
    (by omega : g₁.length = (K - 1) + 1)
  obtain ⟨b, hb⟩ := eq_take_append_singleton_of_length_succ (m := K - 1)
    (by omega : g₂.length = (K - 1) + 1)
  set u := g₁.take (K - 1)
  have hb' : g₂ = u ++ [b] := by rwa [← htake_eq] at hb
  have hab : a ≠ b := fun h ↦ hg_ne (by rw [ha, hb', h])
  have hu_len : u.length = K - 1 := by simp [u, hg₁_len]
  set v := u.drop (K - 1 - J)
  have hv_len : v.length = J := by simp only [v, length_drop, hu_len]; omega
  have hva_mem : v ++ [a] ∈ w.subwordSet (J + 1) := by
    have hdrop : g₁.drop (K - 1 - J) = v ++ [a] := ha ▸ drop_append_of_le_length (by omega)
    exact (mem_subwordSet (J + 1) w (v ++ [a])).mpr
      ⟨hdrop ▸ (drop_suffix _ g₁).isInfix.trans hg₁_inf, by simp [hv_len]⟩
  have hvb_mem : v ++ [b] ∈ w.subwordSet (J + 1) := by
    have hdrop : g₂.drop (K - 1 - J) = v ++ [b] := hb' ▸ drop_append_of_le_length (by omega)
    exact (mem_subwordSet (J + 1) w (v ++ [b])).mpr
      ⟨hdrop ▸ (drop_suffix _ g₂).isInfix.trans hg₂_inf, by simp [hv_len]⟩
  have himg_J : (w.subwordSet (J + 1)).image (take J) = w.subwordSet J :=
    image_take_subwordSet_append_eq (hbefore J (by omega))
  have hinj_J : Set.InjOn (take J) (w.subwordSet (J + 1) : Set (List α)) := by
    apply Finset.injOn_of_card_image_eq
    rw [himg_J, ← subwordComplexity_def, ← subwordComplexity_def, hcard_lt J (by omega),
      hcard_lt (J + 1) (by omega), hJ J (by omega), hJ (J + 1) (by omega)]
    omega
  have heq_ab : v ++ [a] = v ++ [b] :=
    hinj_J hva_mem hvb_mem (by rw [take_left' hv_len, take_left' hv_len])
  simp only [append_cancel_left_eq, cons.injEq, and_true] at heq_ab
  exact hab heq_ab

/-- **Isosceles-trapezoid characterization of trapezoidal words**: if `w : List α` satisfies
$\mathcal{C}_k(w) \le k + 1$ for all $k \le |w|$, then there exists $J \in \mathbb{N}$ with
$2 J \le |w|$ such that $\mathcal{C}_k(w) = \min(k + 1, \min(J + 1, |w| + 1 - k))$ for every
$0 \le k \le |w|$. -/
theorem exists_trapezoid_of_isTrapezoidalWord {w : List α} (hw : IsTrapezoidalWord w) :
    ∃ J : ℕ, 2 * J ≤ w.length ∧
      ∀ k ≤ w.length,
        w.subwordComplexity k = min (k + 1) (min (J + 1) (w.length + 1 - k)) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨0, by simp, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := by simpa using hk
    rw [Tuple.listSubwordComplexity_eq_subwordComplexity_get, Tuple.subwordComplexity_zero]; rfl
  | append_singleton w' c ih =>
    set w := w' ++ [c]; set n := w'.length
    have hw_len : w.length = n + 1 := by simp [w, n]
    obtain ⟨J, h2J, hJ⟩ := ih (hw.of_infix (prefix_append w' [c]).isInfix)
    let S : Finset ℕ :=
      (Finset.Icc 0 (n + 1)).filter fun k ↦ w.drop (n + 1 - k) ∉ w'.subwordSet k
    have hn1_notMem : w.drop (n + 1 - (n + 1)) ∉ w'.subwordSet (n + 1) := fun hmem ↦ by
      obtain ⟨hinf, _⟩ := (mem_subwordSet (n + 1) w' _).mp hmem
      have hle := hinf.length_le; omega
    have hS_ne : S.Nonempty :=
      ⟨n + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, hn1_notMem⟩⟩
    set K := S.min' hS_ne; have hK_mem : K ∈ S := Finset.min'_mem S hS_ne
    have hK_le : K ≤ n + 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hK_mem).1).2
    have hK_notMem : w.drop (n + 1 - K) ∉ w'.subwordSet K := (Finset.mem_filter.mp hK_mem).2
    have hbefore : ∀ k < K, w.drop (n + 1 - k) ∈ w'.subwordSet k := fun k hk ↦ by
      by_contra hnot
      exact absurd (Finset.min'_le S k
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hnot⟩)) (by omega)
    have hafter : ∀ k, K ≤ k → k ≤ n + 1 → w.drop (n + 1 - k) ∉ w'.subwordSet k :=
      fun k hKk hkn hmem ↦ hK_notMem (drop_mem_subwordSet_of_le hKk hkn hmem)
    have hcomp_lt : ∀ k < K, w.subwordComplexity k = w'.subwordComplexity k := fun k hk ↦ by
      rw [subwordComplexity_def, subwordSet_append_singleton (by omega),
        Finset.insert_eq_of_mem (hbefore k hk), ← subwordComplexity_def]
    have hcomp_ge : ∀ k, K ≤ k → k ≤ n + 1 →
        w.subwordComplexity k = w'.subwordComplexity k + 1 := fun k hKk hkn ↦ by
      rw [subwordComplexity_def, subwordSet_append_singleton hkn,
        Finset.card_insert_of_notMem (hafter k hKk hkn), ← subwordComplexity_def]
    have hcomp_n1 : w'.subwordComplexity (n + 1) = 0 := by
      rw [Tuple.listSubwordComplexity_eq_subwordComplexity_get]
      exact Tuple.subwordComplexity_eq_zero_of_lt w'.get (Nat.lt_succ_self n)
    have hJ1_le_K : J + 1 ≤ K := by
      by_contra hlt
      have h1 := hcomp_ge K le_rfl hK_le; have h2 := hJ K (by omega)
      have h3 := isTrapezoidalWord_iff.mp hw K (by omega); omega
    have hmono_lt : ∀ k < K, w.subwordComplexity k ≤ w.subwordComplexity (k + 1) := fun k hk ↦ by
      rw [subwordComplexity_def, ← image_take_subwordSet_append_eq (hbefore k hk),
        subwordComplexity_def]
      exact Finset.card_image_le
    have hK_le_top : K ≤ n - J + 1 := by
      by_contra hgt
      have hmono := hmono_lt (n - J) (by omega)
      rw [hcomp_lt (n - J) (by omega), hcomp_lt (n - J + 1) (by omega),
        hJ (n - J) (by omega), hJ (n - J + 1) (by omega)] at hmono
      omega
    have hcomp_all : ∀ k ≤ n + 1, w.subwordComplexity k =
        if k < K then min (k + 1) (min (J + 1) (n + 1 - k))
        else if k = n + 1 then 1
        else min (k + 1) (min (J + 1) (n + 1 - k)) + 1 := fun k hk ↦ by
      split_ifs with hkK hkn1
      · rw [hcomp_lt k hkK, hJ k (by omega)]
      · rw [hkn1, hcomp_ge (n + 1) (by omega) le_rfl, hcomp_n1]
      · rw [hcomp_ge k (by omega) hk, hJ k (by omega)]
    by_cases hK_top : K = n - J + 1
    · refine ⟨J, by omega, fun k hk ↦ ?_⟩
      rw [hw_len] at hk ⊢; rw [hcomp_all k hk]; split_ifs <;> omega
    · have hK_eq_J1 : K = J + 1 := by
        by_contra hne
        exact not_between_trapezoid_bounds h2J hJ hbefore hK_notMem (by omega) (by omega)
      refine ⟨J + 1, by omega, fun k hk ↦ ?_⟩
      rw [hw_len] at hk ⊢; rw [hcomp_all k hk]; split_ifs <;> omega

/-- For every trapezoidal word `w : List α`, there exists a unique parameter $J \in \mathbb{N}$
with $2 J \le |w|$ such that
$\mathcal{C}_k(w) = \min(k + 1, \min(J + 1, |w| + 1 - k))$ for all $k \le |w|$. -/
theorem existsUnique_trapezoid_of_isTrapezoidalWord {w : List α} (hw : IsTrapezoidalWord w) :
    ∃! J : ℕ, 2 * J ≤ w.length ∧
      ∀ k ≤ w.length,
        w.subwordComplexity k = min (k + 1) (min (J + 1) (w.length + 1 - k)) := by
  obtain ⟨J, h2J, hJ⟩ := exists_trapezoid_of_isTrapezoidalWord hw
  refine ⟨J, ⟨h2J, hJ⟩, fun J' ⟨h2J', hJ'⟩ ↦ ?_⟩
  rcases le_total J J' with hle | hle
  · have h1 := hJ J' (by omega); have h2 := hJ' J' (by omega); omega
  · have h1 := hJ J (by omega); have h2 := hJ' J (by omega); omega

/-- Any finite word `w : List α` whose subword complexity profile has the isosceles-trapezoid
form $\mathcal{C}_k(w) = \min(k + 1, \min(J + 1, |w| + 1 - k))$ with $2 J \le |w|$ is
trapezoidal. -/
theorem isTrapezoidalWord_of_exists_trapezoid {w : List α}
    (h : ∃ J : ℕ, 2 * J ≤ w.length ∧
      ∀ k ≤ w.length,
        w.subwordComplexity k = min (k + 1) (min (J + 1) (w.length + 1 - k))) :
    IsTrapezoidalWord w := by
  obtain ⟨J, _, hJ⟩ := h
  rw [isTrapezoidalWord_iff]
  exact fun k hk ↦ (hJ k hk).symm ▸ min_le_left _ _

/-- Equivalence between `List.IsTrapezoidalWord w` and the existence of an isosceles-trapezoid
subword complexity profile $\mathcal{C}_k(w) = \min(k + 1, \min(J + 1, |w| + 1 - k))$ with
$2 J \le |w|$. -/
theorem isTrapezoidalWord_iff_exists_trapezoid {w : List α} :
    IsTrapezoidalWord w ↔
      ∃ J : ℕ, 2 * J ≤ w.length ∧
        ∀ k ≤ w.length,
          w.subwordComplexity k = min (k + 1) (min (J + 1) (w.length + 1 - k)) :=
  ⟨exists_trapezoid_of_isTrapezoidalWord, isTrapezoidalWord_of_exists_trapezoid⟩

/-- Every trapezoidal word `w : List α` is factor-symmetric:
$\mathcal{C}_k(w) = \mathcal{C}_{|w| - k}(w)$ for all $0 \le k \le |w|$. -/
theorem IsTrapezoidalWord.isFactorSymmetric {w : List α} (hw : IsTrapezoidalWord w) :
    IsFactorSymmetric w := by
  obtain ⟨J, _, hJ⟩ := exists_trapezoid_of_isTrapezoidalWord hw
  rw [isFactorSymmetric_iff]
  intro k hk
  rw [hJ k hk, hJ (w.length - k) (Nat.sub_le _ _)]
  omega

/-- A finite word `w : List α` is trapezoidal if and only if it is factor-symmetric. -/
theorem isTrapezoidalWord_iff_isFactorSymmetric {w : List α} :
    IsTrapezoidalWord w ↔ IsFactorSymmetric w :=
  ⟨IsTrapezoidalWord.isFactorSymmetric, IsFactorSymmetric.isTrapezoidalWord⟩

end TrapezoidCharacterization

section BalancedWords

private lemma count_map_not_true (u : List Bool) :
    (u.map Bool.not).count true = u.count false := by
  induction u with | nil => rfl | cons b u ih => cases b <;> simp [ih]

private lemma count_false_add_count_true (u : List Bool) :
    u.count false + u.count true = u.length := by
  induction u with | nil => rfl | cons b u ih => cases b <;> simp <;> omega

/-- A finite binary word `w : List Bool` is $1$-balanced if any two contiguous factors of `w` of
equal length differ in their `true`-counts by at most $1$. -/
@[expose] def IsBalanced (w : List Bool) : Prop :=
  ∀ u v : List Bool, u <:+: w → v <:+: w → u.length = v.length →
    ((u.count true : ℤ) - (v.count true : ℤ)).natAbs ≤ 1

/-- Definitional unfolding of `List.IsBalanced`. -/
theorem isBalanced_def (w : List Bool) :
    IsBalanced w =
      (∀ u v : List Bool, u <:+: w → v <:+: w → u.length = v.length →
        ((u.count true : ℤ) - (v.count true : ℤ)).natAbs ≤ 1) := rfl

/-- Logical characterization of `List.IsBalanced`. -/
@[simp, grind =] theorem isBalanced_iff {w : List Bool} :
    IsBalanced w ↔
      ∀ u v : List Bool, u <:+: w → v <:+: w → u.length = v.length →
        ((u.count true : ℤ) - (v.count true : ℤ)).natAbs ≤ 1 := Iff.rfl

/-- Decidability of `List.IsBalanced`. -/
instance instDecidablePredIsBalanced : DecidablePred IsBalanced := fun w ↦
  decidable_of_iff
    (∀ u ∈ w.infixes, ∀ v ∈ w.infixes, u.length = v.length →
      ((u.count true : ℤ) - (v.count true : ℤ)).natAbs ≤ 1)
    (by
      simp only [isBalanced_iff, mem_infixes_iff]
      exact ⟨fun h u v hu hv ↦ h u hu v hv, fun h u hu v hv ↦ h u v hu hv⟩)

/-- Every contiguous factor of a $1$-balanced binary word is $1$-balanced. -/
theorem IsBalanced.of_infix {u w : List Bool} (hw : IsBalanced w) (hu : u <:+: w) :
    IsBalanced u :=
  fun x y hx hy hlen ↦ hw x y (hx.trans hu) (hy.trans hu) hlen

/-- Reversing a $1$-balanced binary word preserves $1$-balance. -/
theorem IsBalanced.reverse {w : List Bool} (hw : IsBalanced w) : IsBalanced w.reverse :=
  fun u v hu hv hlen ↦ by
    simpa using hw u.reverse v.reverse
      (isInfix_reverse_iff.mp hu) (isInfix_reverse_iff.mp hv) (by simp [hlen])

/-- Word reversal preserves and reflects `List.IsBalanced`. -/
@[grind =] theorem isBalanced_reverse_iff {w : List Bool} :
    IsBalanced w.reverse ↔ IsBalanced w :=
  ⟨fun h ↦ by simpa using h.reverse, IsBalanced.reverse⟩

/-- Complementing letters via `Bool.not` preserves `List.IsBalanced`. -/
theorem IsBalanced.map_not {w : List Bool} (hw : IsBalanced w) : IsBalanced (w.map Bool.not) := by
  intro u v hu hv hlen
  obtain ⟨u', hu', rfl⟩ := infix_map_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := infix_map_iff.mp hv
  simp only [length_map] at hlen
  have h := hw u' v' hu' hv' hlen
  rw [count_map_not_true, count_map_not_true]
  have := count_false_add_count_true u'; have := count_false_add_count_true v'; omega

private lemma false_of_right_special_pair {w u₁ u₂ : List Bool} (hw : IsBalanced w)
    (hlen : u₁.length = u₂.length) (h1f : u₁ ++ [false] <:+: w) (h2t : u₂ ++ [true] <:+: w)
    {j : ℕ} (hj : j < u₁.length) (hb1 : u₁[j]'hj = false) (hb2 : u₂[j]'(hlen ▸ hj) = true)
    (hdrop : u₁.drop (j + 1) = u₂.drop (j + 1)) : False := by
  have hj₂ : j < u₂.length := hlen ▸ hj
  have hsuff1 : u₁.drop j ++ [false] <:+: w :=
    List.IsInfix.trans ⟨u₁.take j, [], by rw [← append_assoc, take_append_drop, append_nil]⟩ h1f
  have hsuff2 : u₂.drop j ++ [true] <:+: w :=
    List.IsInfix.trans ⟨u₂.take j, [], by rw [← append_assoc, take_append_drop, append_nil]⟩ h2t
  have hbal := hw (u₁.drop j ++ [false]) (u₂.drop j ++ [true]) hsuff1 hsuff2 (by simp [hlen])
  rw [← getElem_cons_drop hj, ← getElem_cons_drop hj₂, hb1, hb2, hdrop] at hbal
  simp only [cons_append, count_append, count_cons, count_nil, beq_iff_eq,
    Bool.false_eq_true, ↓reduceIte] at hbal
  omega

private lemma eq_of_right_special_of_isBalanced {w u₁ u₂ : List Bool} (hw : IsBalanced w)
    (hlen : u₁.length = u₂.length)
    (h1f : u₁ ++ [false] <:+: w) (h1t : u₁ ++ [true] <:+: w)
    (h2f : u₂ ++ [false] <:+: w) (h2t : u₂ ++ [true] <:+: w) : u₁ = u₂ := by
  by_contra hne
  have hex_diff : ∃ j, ∃ hj : j < u₁.length, u₁[j]'hj ≠ u₂[j]'(hlen ▸ hj) ∧
      ∀ r (hr : r < u₁.length), j < r → u₁[r]'hr = u₂[r]'(hlen ▸ hr) := by
    have haux : ∀ m (hm : m ≤ u₁.length),
        (∃ r, ∃ hr : r < m, u₁[r]'(by omega) ≠ u₂[r]'(by omega)) →
        ∃ j, ∃ hj : j < m, u₁[j]'(by omega) ≠ u₂[j]'(by omega) ∧
          ∀ r (hr : r < m), j < r → u₁[r]'(by omega) = u₂[r]'(by omega) := by
      intro m
      induction m with
      | zero => rintro _ ⟨r, hr, _⟩; omega
      | succ k ih =>
        intro hk1 ⟨r, hr, hdiff⟩
        by_cases hlast : u₁[k]'(by omega) = u₂[k]'(by omega)
        · have hr_lt : r < k := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
            exacts [hlt, absurd hlast hdiff]
          obtain ⟨j, hj, hne_j, htail⟩ := ih (by omega) ⟨r, hr_lt, hdiff⟩
          refine ⟨j, by omega, hne_j, fun s hs hjs ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
          exacts [htail s hlt hjs, hlast]
        · exact ⟨k, Nat.lt_succ_self k, hlast, fun s hs hjs ↦ by omega⟩
    refine haux u₁.length le_rfl ?_
    by_contra hall; push Not at hall
    exact hne (ext_getElem hlen fun r hr _ ↦ hall r hr)
  obtain ⟨j, hj, hdiff, htail⟩ := hex_diff
  have hdrop : u₁.drop (j + 1) = u₂.drop (j + 1) := by
    refine ext_getElem (by simp [hlen]) fun r hr _ ↦ ?_
    simp only [getElem_drop]
    exact htail (j + 1 + r) (by simp only [length_drop] at hr; omega) (by omega)
  cases hb1 : u₁[j]'hj <;> cases hb2 : u₂[j]'(hlen ▸ hj)
  · rw [hb1, hb2] at hdiff; exact hdiff rfl
  · exact false_of_right_special_pair hw hlen h1f h2t hj hb1 hb2 hdrop
  · exact false_of_right_special_pair hw hlen.symm h2f h1t (hlen ▸ hj) hb2 hb1 hdrop.symm
  · rw [hb1, hb2] at hdiff; exact hdiff rfl

/-- Every $1$-balanced binary word is trapezoidal ($\mathcal{C}_k(w) \le k + 1$ for all
$k \le |w|$). -/
theorem IsBalanced.isTrapezoidalWord {w : List Bool} (hw : IsBalanced w) :
    IsTrapezoidalWord w := by
  rw [isTrapezoidalWord_iff]
  intro k hk
  induction k with
  | zero =>
    rw [subwordComplexity_def]
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    rw [mem_subwordSet] at hu hv
    exact (length_eq_zero_iff.mp hu.2).trans (length_eq_zero_iff.mp hv.2).symm
  | succ m ih =>
    have hm : m ≤ w.length := by omega
    have hih := ih hm
    let S_both := (w.subwordSet m).filter fun u ↦
      u ++ [false] ∈ w.subwordSet (m + 1) ∧ u ++ [true] ∈ w.subwordSet (m + 1)
    have hcard_both : S_both.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u₁ hu₁ u₂ hu₂
      obtain ⟨hu₁_mem, h1f, h1t⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨hu₂_mem, h2f, h2t⟩ := Finset.mem_filter.mp hu₂
      exact eq_of_right_special_of_isBalanced hw
        (((mem_subwordSet m w u₁).mp hu₁_mem).2.trans ((mem_subwordSet m w u₂).mp hu₂_mem).2.symm)
        ((mem_subwordSet (m + 1) w _).mp h1f).1 ((mem_subwordSet (m + 1) w _).mp h1t).1
        ((mem_subwordSet (m + 1) w _).mp h2f).1 ((mem_subwordSet (m + 1) w _).mp h2t).1
    have hfiber : w.subwordComplexity (m + 1) ≤ w.subwordComplexity m + S_both.card := by
      rw [subwordComplexity_def, subwordComplexity_def]
      have hmaps : ∀ f ∈ w.subwordSet (m + 1), f.take m ∈ w.subwordSet m := fun f hf ↦ by
        obtain ⟨hf_inf, hf_len⟩ := (mem_subwordSet (m + 1) w f).mp hf
        exact (mem_subwordSet m w _).mpr
          ⟨(take_prefix m f).isInfix.trans hf_inf, by simp [hf_len]⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hterm : ∀ u ∈ w.subwordSet m,
          ((w.subwordSet (m + 1)).filter fun f ↦ f.take m = u).card ≤
            1 + if u ∈ S_both then 1 else 0 := by
        intro u hu
        have hulen : u.length = m := ((mem_subwordSet m w u).mp hu).2
        have hsub_u : ((w.subwordSet (m + 1)).filter fun f ↦ f.take m = u) ⊆
            {u ++ [false], u ++ [true]} := by
          intro f hf
          obtain ⟨hf_mem, hftake⟩ := Finset.mem_filter.mp hf
          obtain ⟨_, hf_len⟩ := (mem_subwordSet (m + 1) w f).mp hf_mem
          obtain ⟨c, hc⟩ := length_eq_one_iff.mp (by simp [hf_len] : (f.drop m).length = 1)
          have hf_eq : f = u ++ [c] := by rw [← take_append_drop m f, hftake, hc]
          cases c <;> simp [hf_eq]
        by_cases huS : u ∈ S_both
        · simp only [huS, ↓reduceIte]
          exact (Finset.card_le_card hsub_u).trans Finset.card_le_two
        · simp only [huS, ↓reduceIte, Nat.add_zero, Finset.card_le_one]
          intro f₁ hf₁ f₂ hf₂
          have h1 := hsub_u hf₁; have h2 := hsub_u hf₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · rfl
          · exact absurd (Finset.mem_filter.mpr
              ⟨hu, (Finset.mem_filter.mp hf₁).1, (Finset.mem_filter.mp hf₂).1⟩) huS
          · exact absurd (Finset.mem_filter.mpr
              ⟨hu, (Finset.mem_filter.mp hf₂).1, (Finset.mem_filter.mp hf₁).1⟩) huS
          · rfl
      calc ∑ u ∈ w.subwordSet m, ((w.subwordSet (m + 1)).filter fun f ↦ f.take m = u).card
          ≤ ∑ u ∈ w.subwordSet m, (1 + if u ∈ S_both then 1 else 0) := Finset.sum_le_sum hterm
        _ = (w.subwordSet m).card + ∑ u ∈ w.subwordSet m, if u ∈ S_both then 1 else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one]
        _ = (w.subwordSet m).card + S_both.card := by
            congr 1; rw [← Finset.card_filter]; congr 1; ext u; simp [S_both]
    omega

/-- Every $1$-balanced binary word is factor-symmetric. -/
theorem IsBalanced.isFactorSymmetric {w : List Bool} (hw : IsBalanced w) : IsFactorSymmetric w :=
  hw.isTrapezoidalWord.isFactorSymmetric

end BalancedWords

section ConcreteWitnesses

/-- The binary word $aab$ (`[false, false, true]`) is trapezoidal. -/
theorem isTrapezoidalWord_witness_aab : IsTrapezoidalWord [false, false, true] := by decide

/-- The binary word $aab$ (`[false, false, true]`) has isosceles-trapezoid parameter $J = 1$. -/
theorem subwordComplexity_witness_aab_eq_trapezoid : ∀ k ≤ 3,
    [false, false, true].subwordComplexity k = min (k + 1) (min (1 + 1) (3 + 1 - k)) := by
  decide

/-- The binary word $aabb$ (`[false, false, true, true]`) is trapezoidal. -/
theorem isTrapezoidalWord_witness_aabb :
    IsTrapezoidalWord [false, false, true, true] := by decide

/-- The binary word $aabb$ (`[false, false, true, true]`) is not $1$-balanced, showing that the
converse of `List.IsBalanced.isTrapezoidalWord` is false. -/
theorem not_isBalanced_witness_aabb : ¬ IsBalanced [false, false, true, true] := by decide

/-- The binary word $aabbba$ (`[false, false, true, true, true, false]`) is not trapezoidal. -/
theorem not_isTrapezoidalWord_witness_aabbba :
    ¬ IsTrapezoidalWord [false, false, true, true, true, false] := by decide

/-- The binary word $aabbba$ (`[false, false, true, true, true, false]`) is not
factor-symmetric. -/
theorem not_isFactorSymmetric_witness_aabbba :
    ¬ IsFactorSymmetric [false, false, true, true, true, false] := by decide

end ConcreteWitnesses

end List
