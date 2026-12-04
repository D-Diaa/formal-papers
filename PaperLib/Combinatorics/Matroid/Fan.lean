/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.LocalConnectivity
public import PaperLib.Combinatorics.Matroid.WheelWhirl

/-!
# Fans, Fan Orderings, and $M(K_4)$-Separators in Matroids

Foundational theory of fans in matroids (`Matroid α`), supporting structural `3`-connectivity
and detachable-pair decompositions:

1. **Fan orderings and fans (`PaperLib.Matroid.IsFanOrdering`, `PaperLib.Matroid.IsFan`)**:
   alternating lists `L : List α` of triangles and triads of length at least `2`, and the
   underlying sets `F : Set α` supporting a fan ordering, with `reverse`, `take`, `drop`, and
   Whitney duality (`M✶`) API.
2. **Maximal, even, and odd fans and fan ends (`PaperLib.Matroid.IsMaximalFan`,
   `PaperLib.Matroid.IsEvenFan`, `PaperLib.Matroid.IsOddFan`, `PaperLib.Matroid.IsFanEnd`)**:
   inclusion-maximal fans, cardinality parity predicates, and endpoint elements of a fan ordering,
   with duality and isomorphism invariance.
3. **$M(K_4)$-separators (`PaperLib.Matroid.IsMK4Separator`)**: `6`-element subsets
   `{a, b, c, x, y, z}` exhibiting the triangle–triad incidence structure of $M(K_4)$ (`{x, y, z}`
   a triad and `{a, b, c}`, `{a, x, y}`, `{b, x, z}`, `{c, y, z}` triangles).
4. **Compiled zero-axiom witnesses**: positive `4`-element fan and $M(K_4)$-separator witnesses on
   `wheelMatroid 3 le_rfl`, and negative sharpness witnesses on `unif 3 6` (no fans of size `≥ 3`)
   and `fanoMatroid` (no fans of size `≥ 4`).
-/

public section

open Set

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Definitions of Fan Orderings, Fans, Endpoints, and $M(K_4)$-Separators -/

section Definitions

variable {α : Type*} {M : Matroid α} {L : List α} {F X : Set α} {e : α}

/-- A list `L : List α` is a *fan ordering* in `M` if `L` is duplicate-free, contained in `M.E`,
has length at least `2`, and its consecutive `3`-element blocks `{L[i], L[i + 1], L[i + 2]}`
strictly alternate between triangles and triads of `M`. -/
@[expose] def IsFanOrdering (M : Matroid α) (L : List α) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∈ M.E) ∧ 2 ≤ L.length ∧
    ((∀ (i : ℕ) (_ : i + 2 < L.length),
        if Even i then isTriangle M {L[i], L[i + 1], L[i + 2]}
        else isTriad M {L[i], L[i + 1], L[i + 2]}) ∨
     (∀ (i : ℕ) (_ : i + 2 < L.length),
        if Even i then isTriad M {L[i], L[i + 1], L[i + 2]}
        else isTriangle M {L[i], L[i + 1], L[i + 2]}))

/-- Unfolded characterization of `PaperLib.Matroid.IsFanOrdering`. -/
theorem isFanOrdering_def (M : Matroid α) (L : List α) :
    IsFanOrdering M L ↔
      L.Nodup ∧ (∀ x ∈ L, x ∈ M.E) ∧ 2 ≤ L.length ∧
        ((∀ (i : ℕ) (_ : i + 2 < L.length),
            if Even i then isTriangle M {L[i], L[i + 1], L[i + 2]}
            else isTriad M {L[i], L[i + 1], L[i + 2]}) ∨
         (∀ (i : ℕ) (_ : i + 2 < L.length),
            if Even i then isTriad M {L[i], L[i + 1], L[i + 2]}
            else isTriangle M {L[i], L[i + 1], L[i + 2]})) :=
  Iff.rfl

/-- Characterization of `PaperLib.Matroid.IsFanOrdering`. -/
theorem isFanOrdering_iff :
    IsFanOrdering M L ↔
      L.Nodup ∧ (∀ x ∈ L, x ∈ M.E) ∧ 2 ≤ L.length ∧
        ((∀ (i : ℕ) (_ : i + 2 < L.length),
            if Even i then isTriangle M {L[i], L[i + 1], L[i + 2]}
            else isTriad M {L[i], L[i + 1], L[i + 2]}) ∨
         (∀ (i : ℕ) (_ : i + 2 < L.length),
            if Even i then isTriad M {L[i], L[i + 1], L[i + 2]}
            else isTriangle M {L[i], L[i + 1], L[i + 2]})) :=
  Iff.rfl

/-- A set `F : Set α` is a *fan* of `M` if it is the underlying element set of a fan ordering
`L` of `M`. -/
@[expose] def IsFan (M : Matroid α) (F : Set α) : Prop :=
  ∃ L : List α, IsFanOrdering M L ∧ {x | x ∈ L} = F

/-- Unfolded characterization of `PaperLib.Matroid.IsFan`. -/
theorem isFan_def (M : Matroid α) (F : Set α) :
    IsFan M F ↔ ∃ L : List α, IsFanOrdering M L ∧ {x | x ∈ L} = F :=
  Iff.rfl

/-- Characterization of `PaperLib.Matroid.IsFan`. -/
theorem isFan_iff : IsFan M F ↔ ∃ L : List α, IsFanOrdering M L ∧ {x | x ∈ L} = F :=
  Iff.rfl

/-- A fan `F` of `M` is *maximal* if no strictly larger subset of `M.E` is a fan of `M`. -/
@[expose] def IsMaximalFan (M : Matroid α) (F : Set α) : Prop :=
  IsFan M F ∧ ∀ F', IsFan M F' → F ⊆ F' → F' = F

/-- Unfolded characterization of `PaperLib.Matroid.IsMaximalFan`. -/
theorem isMaximalFan_def (M : Matroid α) (F : Set α) :
    IsMaximalFan M F ↔ IsFan M F ∧ ∀ F', IsFan M F' → F ⊆ F' → F' = F :=
  Iff.rfl

/-- Characterization of `PaperLib.Matroid.IsMaximalFan`. -/
theorem isMaximalFan_iff :
    IsMaximalFan M F ↔ IsFan M F ∧ ∀ F', IsFan M F' → F ⊆ F' → F' = F :=
  Iff.rfl

/-- An *even fan* of `M` is a fan `F` whose cardinality `F.ncard` is even. -/
@[expose] def IsEvenFan (M : Matroid α) (F : Set α) : Prop :=
  IsFan M F ∧ Even F.ncard

/-- Unfolded characterization of `PaperLib.Matroid.IsEvenFan`. -/
theorem isEvenFan_def (M : Matroid α) (F : Set α) :
    IsEvenFan M F ↔ IsFan M F ∧ Even F.ncard :=
  Iff.rfl

/-- Characterization of `PaperLib.Matroid.IsEvenFan`. -/
theorem isEvenFan_iff : IsEvenFan M F ↔ IsFan M F ∧ Even F.ncard :=
  Iff.rfl

/-- An *odd fan* of `M` is a fan `F` whose cardinality `F.ncard` is odd. -/
@[expose] def IsOddFan (M : Matroid α) (F : Set α) : Prop :=
  IsFan M F ∧ Odd F.ncard

/-- Unfolded characterization of `PaperLib.Matroid.IsOddFan`. -/
theorem isOddFan_def (M : Matroid α) (F : Set α) :
    IsOddFan M F ↔ IsFan M F ∧ Odd F.ncard :=
  Iff.rfl

/-- Characterization of `PaperLib.Matroid.IsOddFan`. -/
theorem isOddFan_iff : IsOddFan M F ↔ IsFan M F ∧ Odd F.ncard :=
  Iff.rfl

/-- An element `e : α` is an *end* of a fan `F` in `M` if `e` appears as the first or last
element of some fan ordering of `F` in `M`. -/
@[expose] def IsFanEnd (M : Matroid α) (F : Set α) (e : α) : Prop :=
  ∃ L : List α, IsFanOrdering M L ∧ {x | x ∈ L} = F ∧ (L.head? = some e ∨ L.getLast? = some e)

/-- Unfolded characterization of `PaperLib.Matroid.IsFanEnd`. -/
theorem isFanEnd_def (M : Matroid α) (F : Set α) (e : α) :
    IsFanEnd M F e ↔
      ∃ L : List α, IsFanOrdering M L ∧ {x | x ∈ L} = F ∧
        (L.head? = some e ∨ L.getLast? = some e) :=
  Iff.rfl

/-- Characterization of `PaperLib.Matroid.IsFanEnd`. -/
theorem isFanEnd_iff :
    IsFanEnd M F e ↔
      ∃ L : List α, IsFanOrdering M L ∧ {x | x ∈ L} = F ∧
        (L.head? = some e ∨ L.getLast? = some e) :=
  Iff.rfl

/-- A `6`-element subset `X : Set α` is an *$M(K_4)$-separator* in `M` if `X = {a, b, c, x, y, z}`
where `{x, y, z}` is a triad and `{a, b, c}`, `{a, x, y}`, `{b, x, z}`, `{c, y, z}` are
triangles of `M`. -/
@[expose] def IsMK4Separator (M : Matroid α) (X : Set α) : Prop :=
  ∃ a b c x y z : α, ({a, b, c, x, y, z} : Set α).ncard = 6 ∧ X = {a, b, c, x, y, z} ∧
    isTriad M {x, y, z} ∧ isTriangle M {a, b, c} ∧ isTriangle M {a, x, y} ∧
    isTriangle M {b, x, z} ∧ isTriangle M {c, y, z}

/-- Unfolded characterization of `PaperLib.Matroid.IsMK4Separator`. -/
theorem isMK4Separator_def (M : Matroid α) (X : Set α) :
    IsMK4Separator M X ↔
      ∃ a b c x y z : α, ({a, b, c, x, y, z} : Set α).ncard = 6 ∧ X = {a, b, c, x, y, z} ∧
        isTriad M {x, y, z} ∧ isTriangle M {a, b, c} ∧ isTriangle M {a, x, y} ∧
        isTriangle M {b, x, z} ∧ isTriangle M {c, y, z} :=
  Iff.rfl

/-- Characterization of `PaperLib.Matroid.IsMK4Separator`. -/
theorem isMK4Separator_iff :
    IsMK4Separator M X ↔
      ∃ a b c x y z : α, ({a, b, c, x, y, z} : Set α).ncard = 6 ∧ X = {a, b, c, x, y, z} ∧
        isTriad M {x, y, z} ∧ isTriangle M {a, b, c} ∧ isTriangle M {a, x, y} ∧
        isTriangle M {b, x, z} ∧ isTriangle M {c, y, z} :=
  Iff.rfl

end Definitions

/-! ### 2. Textbook Fan Ordering API -/

section FanOrderingAPI

variable {α : Type*} {M : Matroid α} {L : List α}

private lemma set_mem_list_finite : ∀ (L : List α), ({x | x ∈ L} : Set α).Finite
  | [] => by simp
  | a :: L => by
    have hset : ({x | x ∈ a :: L} : Set α) = insert a {x | x ∈ L} := by ext x; simp
    rw [hset]
    exact (set_mem_list_finite L).insert a

private lemma set_mem_list_ncard_eq_length :
    ∀ {L : List α}, L.Nodup → ({x | x ∈ L} : Set α).ncard = L.length
  | [], _ => by simp
  | a :: L, h => by
    rw [List.nodup_cons] at h
    have hset : ({x | x ∈ a :: L} : Set α) = insert a {x | x ∈ L} := by ext x; simp
    rw [hset, Set.ncard_insert_of_notMem h.1 (set_mem_list_finite L),
      set_mem_list_ncard_eq_length h.2, List.length_cons]

private lemma set_triple_rev (a b c : α) : ({c, b, a} : Set α) = {a, b, c} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- Every fan ordering is duplicate-free. -/
lemma IsFanOrdering.nodup (h : IsFanOrdering M L) : L.Nodup := h.1

/-- Every element of a fan ordering belongs to `M.E`. -/
lemma IsFanOrdering.mem_ground (h : IsFanOrdering M L) {x : α} (hx : x ∈ L) : x ∈ M.E :=
  h.2.1 x hx

/-- The element set of a fan ordering is contained in `M.E`. -/
lemma IsFanOrdering.subset_ground (h : IsFanOrdering M L) : {x | x ∈ L} ⊆ M.E :=
  fun _ hx ↦ h.mem_ground hx

/-- Every fan ordering has length at least `2`. -/
lemma IsFanOrdering.two_le_length (h : IsFanOrdering M L) : 2 ≤ L.length := h.2.2.1

/-- The underlying element set of a fan ordering is finite. -/
lemma IsFanOrdering.finite (L : List α) : ({x | x ∈ L} : Set α).Finite :=
  set_mem_list_finite L

/-- The cardinality of the element set of a fan ordering equals its length. -/
theorem IsFanOrdering.ncard_eq_length (h : IsFanOrdering M L) :
    ({x | x ∈ L} : Set α).ncard = L.length :=
  set_mem_list_ncard_eq_length h.nodup

/-- Every consecutive `3`-element block `{L[i], L[i + 1], L[i + 2]}` in a fan ordering is either a
triangle or a triad of `M`. -/
theorem IsFanOrdering.isTriangle_or_isTriad (h : IsFanOrdering M L) {i : ℕ}
    (hi : i + 2 < L.length) :
    isTriangle M {L[i], L[i + 1], L[i + 2]} ∨ isTriad M {L[i], L[i + 1], L[i + 2]} := by
  rcases h.2.2.2 with h1 | h2
  · have := h1 i hi; split_ifs at this <;> tauto
  · have := h2 i hi; split_ifs at this <;> tauto

/-- Reversing a fan ordering yields a fan ordering. -/
theorem IsFanOrdering.reverse (h : IsFanOrdering M L) : IsFanOrdering M L.reverse := by
  refine ⟨List.nodup_reverse.mpr h.nodup, fun x hx ↦ h.mem_ground (List.mem_reverse.mp hx),
    by simpa using h.two_le_length, ?_⟩
  have hrev : ∀ (i : ℕ) (hi : i + 2 < L.reverse.length),
      ({L.reverse[i], L.reverse[i + 1], L.reverse[i + 2]} : Set α) =
        {L[L.length - 3 - i]'(by simp only [List.length_reverse] at hi; omega),
         L[L.length - 3 - i + 1]'(by simp only [List.length_reverse] at hi; omega),
         L[L.length - 3 - i + 2]'(by simp only [List.length_reverse] at hi; omega)} := by
    intro i hi
    have hlen : i + 2 < L.length := by simpa using hi
    have h0 : L.reverse[i] = L[L.length - 1 - i] := by simp
    have h1 : L.reverse[i + 1] = L[L.length - 1 - (i + 1)] := by simp
    have h2 : L.reverse[i + 2] = L[L.length - 1 - (i + 2)] := by simp
    have hs1 : L.length - 1 - (i + 1) = L.length - 3 - i + 1 := by omega
    have hs2 : L.length - 1 - (i + 2) = L.length - 3 - i := by omega
    have hs0 : L.length - 1 - i = L.length - 3 - i + 2 := by omega
    simp only [h0, h1, h2, hs0, hs1, hs2]
    exact set_triple_rev _ _ _
  rcases h.2.2.2 with htri | htrd
  · by_cases hev : Even (L.length - 3)
    · left
      intro i hi
      have hj : L.length - 3 - i + 2 < L.length := by simp only [List.length_reverse] at hi; omega
      have hpar : Even (L.length - 3 - i) ↔ Even i := by
        have hsum : i + (L.length - 3 - i) = L.length - 3 := by
          simp only [List.length_reverse] at hi; omega
        rw [← hsum, Nat.even_add] at hev
        tauto
      rw [hrev i hi]
      have this := htri (L.length - 3 - i) hj
      by_cases hi_ev : Even i
      · simp only [hi_ev, hpar.mpr hi_ev, ↓reduceIte] at this ⊢; exact this
      · simp only [hi_ev, mt hpar.mp hi_ev, ↓reduceIte] at this ⊢; exact this
    · right
      intro i hi
      have hj : L.length - 3 - i + 2 < L.length := by simp only [List.length_reverse] at hi; omega
      have hpar : Even (L.length - 3 - i) ↔ ¬ Even i := by
        have hsum : i + (L.length - 3 - i) = L.length - 3 := by
          simp only [List.length_reverse] at hi; omega
        rw [← hsum, Nat.even_add] at hev
        tauto
      rw [hrev i hi]
      have this := htri (L.length - 3 - i) hj
      by_cases hi_ev : Even i
      · simp only [hi_ev, (mt hpar.mp (not_not.mpr hi_ev)), ↓reduceIte] at this ⊢; exact this
      · simp only [hi_ev, hpar.mpr hi_ev, ↓reduceIte] at this ⊢; exact this
  · by_cases hev : Even (L.length - 3)
    · right
      intro i hi
      have hj : L.length - 3 - i + 2 < L.length := by simp only [List.length_reverse] at hi; omega
      have hpar : Even (L.length - 3 - i) ↔ Even i := by
        have hsum : i + (L.length - 3 - i) = L.length - 3 := by
          simp only [List.length_reverse] at hi; omega
        rw [← hsum, Nat.even_add] at hev
        tauto
      rw [hrev i hi]
      have this := htrd (L.length - 3 - i) hj
      by_cases hi_ev : Even i
      · simp only [hi_ev, hpar.mpr hi_ev, ↓reduceIte] at this ⊢; exact this
      · simp only [hi_ev, mt hpar.mp hi_ev, ↓reduceIte] at this ⊢; exact this
    · left
      intro i hi
      have hj : L.length - 3 - i + 2 < L.length := by simp only [List.length_reverse] at hi; omega
      have hpar : Even (L.length - 3 - i) ↔ ¬ Even i := by
        have hsum : i + (L.length - 3 - i) = L.length - 3 := by
          simp only [List.length_reverse] at hi; omega
        rw [← hsum, Nat.even_add] at hev
        tauto
      rw [hrev i hi]
      have this := htrd (L.length - 3 - i) hj
      by_cases hi_ev : Even i
      · simp only [hi_ev, (mt hpar.mp (not_not.mpr hi_ev)), ↓reduceIte] at this ⊢; exact this
      · simp only [hi_ev, hpar.mpr hi_ev, ↓reduceIte] at this ⊢; exact this

/-- Reversal invariance of `PaperLib.Matroid.IsFanOrdering`. -/
@[simp] theorem isFanOrdering_reverse_iff : IsFanOrdering M L.reverse ↔ IsFanOrdering M L :=
  ⟨fun h ↦ List.reverse_reverse L ▸ h.reverse, IsFanOrdering.reverse⟩

/-- Whitney duality invariance of `PaperLib.Matroid.IsFanOrdering`. -/
@[simp] theorem IsFanOrdering.dual_iff (M : Matroid α) (L : List α) :
    IsFanOrdering M✶ L ↔ IsFanOrdering M L := by
  simp only [isFanOrdering_def, dual_ground, isTriangle_dual_iff, isTriad_dual_iff]
  rw [or_comm]

/-- Any prefix `L.take k` of length at least `2` of a fan ordering is a fan ordering. -/
theorem IsFanOrdering.take (h : IsFanOrdering M L) {k : ℕ} (hk : 2 ≤ k) :
    IsFanOrdering M (L.take k) := by
  refine ⟨h.nodup.sublist (List.take_sublist k L),
    fun x hx ↦ h.mem_ground (List.mem_of_mem_take hx),
    ?_, ?_⟩
  · rw [List.length_take]; exact le_min hk h.two_le_length
  · have hblk : ∀ (i : ℕ) (hi : i + 2 < (L.take k).length),
        ({(L.take k)[i], (L.take k)[i + 1], (L.take k)[i + 2]} : Set α) =
          {L[i]'(by rw [List.length_take] at hi; omega),
           L[i + 1]'(by rw [List.length_take] at hi; omega),
           L[i + 2]'(by rw [List.length_take] at hi; omega)} := by
      intro i hi
      simp [List.getElem_take]
    rcases h.2.2.2 with h1 | h2
    · left; intro i hi
      have hiL : i + 2 < L.length := by rw [List.length_take] at hi; omega
      rw [hblk i hi]; exact h1 i hiL
    · right; intro i hi
      have hiL : i + 2 < L.length := by rw [List.length_take] at hi; omega
      rw [hblk i hi]; exact h2 i hiL

/-- Any suffix `L.drop k` of length at least `2` of a fan ordering is a fan ordering. -/
theorem IsFanOrdering.drop (h : IsFanOrdering M L) {k : ℕ} (hk : k + 2 ≤ L.length) :
    IsFanOrdering M (L.drop k) := by
  refine ⟨h.nodup.sublist (List.drop_sublist k L),
    fun x hx ↦ h.mem_ground (List.mem_of_mem_drop hx),
    by rw [List.length_drop]; omega, ?_⟩
  have hblk : ∀ (i : ℕ) (hi : i + 2 < (L.drop k).length),
      ({(L.drop k)[i], (L.drop k)[i + 1], (L.drop k)[i + 2]} : Set α) =
        {L[k + i]'(by rw [List.length_drop] at hi; omega),
         L[k + i + 1]'(by rw [List.length_drop] at hi; omega),
         L[k + i + 2]'(by rw [List.length_drop] at hi; omega)} := by
    intro i _
    simp [List.getElem_drop, Nat.add_assoc]
  rcases h.2.2.2 with h1 | h2
  · by_cases hk_even : Even k
    · left; intro i hi
      have hiL : k + i + 2 < L.length := by rw [List.length_drop] at hi; omega
      have hev : Even (k + i) ↔ Even i := by simp [Nat.even_add, hk_even]
      rw [hblk i hi]
      have this := h1 (k + i) hiL
      by_cases hi_ev : Even i
      · simp only [hi_ev, hev.mpr hi_ev, ↓reduceIte] at this ⊢; exact this
      · simp only [hi_ev, mt hev.mp hi_ev, ↓reduceIte] at this ⊢; exact this
    · right; intro i hi
      have hiL : k + i + 2 < L.length := by rw [List.length_drop] at hi; omega
      have hev : Even (k + i) ↔ ¬ Even i := by simp [Nat.even_add, hk_even]
      rw [hblk i hi]
      have this := h1 (k + i) hiL
      by_cases hi_ev : Even i
      · simp only [hi_ev, (mt hev.mp (not_not.mpr hi_ev)), ↓reduceIte] at this ⊢; exact this
      · simp only [hi_ev, hev.mpr hi_ev, ↓reduceIte] at this ⊢; exact this
  · by_cases hk_even : Even k
    · right; intro i hi
      have hiL : k + i + 2 < L.length := by rw [List.length_drop] at hi; omega
      have hev : Even (k + i) ↔ Even i := by simp [Nat.even_add, hk_even]
      rw [hblk i hi]
      have this := h2 (k + i) hiL
      by_cases hi_ev : Even i
      · simp only [hi_ev, hev.mpr hi_ev, ↓reduceIte] at this ⊢; exact this
      · simp only [hi_ev, mt hev.mp hi_ev, ↓reduceIte] at this ⊢; exact this
    · left; intro i hi
      have hiL : k + i + 2 < L.length := by rw [List.length_drop] at hi; omega
      have hev : Even (k + i) ↔ ¬ Even i := by simp [Nat.even_add, hk_even]
      rw [hblk i hi]
      have this := h2 (k + i) hiL
      by_cases hi_ev : Even i
      · simp only [hi_ev, (mt hev.mp (not_not.mpr hi_ev)), ↓reduceIte] at this ⊢; exact this
      · simp only [hi_ev, hev.mpr hi_ev, ↓reduceIte] at this ⊢; exact this

/-- Any two distinct ground-set elements form a `2`-element fan ordering. -/
theorem isFanOrdering_pair {a b : α} (ha : a ∈ M.E) (hb : b ∈ M.E) (hab : a ≠ b) :
    IsFanOrdering M [a, b] := by
  refine ⟨by simp [hab], fun x hx ↦ ?_, le_rfl, Or.inl fun i hi ↦ by simp at hi⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · rw [List.mem_singleton.mp hx]; exact hb

/-- Any `3` distinct elements forming a triangle yield a `3`-element fan ordering. -/
theorem isFanOrdering_of_isTriangle {a b c : α} (hT : isTriangle M {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : IsFanOrdering M [a, b, c] := by
  have hsub := isTriangle_subset_ground hT
  refine ⟨by simp [hab, hac, hbc], fun x hx ↦ hsub (by simpa using hx), by simp,
    Or.inl fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by simp at hi; omega
  simpa using hT

/-- Any `3` distinct elements forming a triad yield a `3`-element fan ordering. -/
theorem isFanOrdering_of_isTriad {a b c : α} (hD : isTriad M {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : IsFanOrdering M [a, b, c] :=
  (IsFanOrdering.dual_iff M [a, b, c]).mp
    (isFanOrdering_of_isTriangle ((isTriangle_dual_iff M _).mpr hD) hab hac hbc)

end FanOrderingAPI

/-! ### 3. Textbook Fan, Maximal Fan, Parity, End, and $M(K_4)$-Separator API -/

section FanAPI

variable {α : Type*} {M : Matroid α} {F X T : Set α} {e : α}

/-- Every fan of `M` is a subset of `M.E`. -/
lemma IsFan.subset_ground (h : IsFan M F) : F ⊆ M.E := by
  obtain ⟨L, hL, rfl⟩ := h
  exact hL.subset_ground

/-- Every fan of `M` is finite. -/
lemma IsFan.finite (h : IsFan M F) : F.Finite := by
  obtain ⟨L, _, rfl⟩ := h
  exact IsFanOrdering.finite L

/-- Every fan of `M` has cardinality at least `2`. -/
theorem IsFan.two_le_ncard (h : IsFan M F) : 2 ≤ F.ncard := by
  obtain ⟨L, hL, rfl⟩ := h
  rw [hL.ncard_eq_length]
  exact hL.two_le_length

/-- Whitney duality invariance of `PaperLib.Matroid.IsFan`. -/
@[simp] theorem IsFan.dual_iff (M : Matroid α) (F : Set α) : IsFan M✶ F ↔ IsFan M F := by
  simp only [isFan_def, IsFanOrdering.dual_iff]

/-- Any two distinct elements of `M.E` form a fan of `M`. -/
theorem isFan_pair {a b : α} (ha : a ∈ M.E) (hb : b ∈ M.E) (hab : a ≠ b) : IsFan M {a, b} :=
  ⟨[a, b], isFanOrdering_pair ha hb hab, by ext x; simp⟩

private lemma exists_triple_of_ncard_eq_three {T : Set α} (hcard : T.ncard = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} := by
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hcard]; decide)
  have hcard2 : (T \ {a}).ncard = 2 := by
    have := Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha)
    rw [hcard, Set.ncard_singleton] at this
    exact this
  obtain ⟨b, c, hbc, hbc_eq⟩ := Set.ncard_eq_two.mp hcard2
  have hab : a ≠ b := by
    rintro rfl
    have hbmem : a ∈ T \ {a} := hbc_eq ▸ Set.mem_insert a _
    exact hbmem.2 rfl
  have hac : a ≠ c := by
    rintro rfl
    have hcmem : a ∈ T \ {a} := hbc_eq ▸ Set.mem_insert_of_mem b (Set.mem_singleton a)
    exact hcmem.2 rfl
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  rw [← Set.insert_sdiff_self_of_mem ha, hbc_eq]

/-- Every triangle of `M` is a fan of `M`. -/
theorem isTriangle.isFan (hT : isTriangle M T) : IsFan M T := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := exists_triple_of_ncard_eq_three hT.2
  refine ⟨[a, b, c], isFanOrdering_of_isTriangle hT hab hac hbc, ?_⟩
  ext x; simp

/-- Every triad of `M` is a fan of `M`. -/
theorem isTriad.isFan (hD : isTriad M T) : IsFan M T :=
  (IsFan.dual_iff M T).mp (isTriangle.isFan ((isTriangle_dual_iff M T).mpr hD))

/-- A maximal fan is a fan. -/
lemma IsMaximalFan.isFan (h : IsMaximalFan M F) : IsFan M F := h.1

/-- Whitney duality invariance of `PaperLib.Matroid.IsMaximalFan`. -/
@[simp] theorem IsMaximalFan.dual_iff (M : Matroid α) (F : Set α) :
    IsMaximalFan M✶ F ↔ IsMaximalFan M F := by
  simp only [isMaximalFan_def, IsFan.dual_iff]

/-- An even fan is a fan. -/
lemma IsEvenFan.isFan (h : IsEvenFan M F) : IsFan M F := h.1

/-- Whitney duality invariance of `PaperLib.Matroid.IsEvenFan`. -/
@[simp] theorem IsEvenFan.dual_iff (M : Matroid α) (F : Set α) :
    IsEvenFan M✶ F ↔ IsEvenFan M F := by
  simp only [isEvenFan_def, IsFan.dual_iff]

/-- An odd fan is a fan. -/
lemma IsOddFan.isFan (h : IsOddFan M F) : IsFan M F := h.1

/-- Whitney duality invariance of `PaperLib.Matroid.IsOddFan`. -/
@[simp] theorem IsOddFan.dual_iff (M : Matroid α) (F : Set α) :
    IsOddFan M✶ F ↔ IsOddFan M F := by
  simp only [isOddFan_def, IsFan.dual_iff]

/-- Every fan is either an even fan or an odd fan. -/
theorem IsFan.even_or_odd (h : IsFan M F) : IsEvenFan M F ∨ IsOddFan M F :=
  (Nat.even_or_odd F.ncard).elim (fun hev ↦ Or.inl ⟨h, hev⟩) (fun hodd ↦ Or.inr ⟨h, hodd⟩)

/-- If `e` is an end of `F` in `M`, then `F` is a fan of `M`. -/
lemma IsFanEnd.isFan (h : IsFanEnd M F e) : IsFan M F :=
  let ⟨L, hL, hLF, _⟩ := h; ⟨L, hL, hLF⟩

/-- Every fan end belongs to the fan `F`. -/
theorem IsFanEnd.mem (h : IsFanEnd M F e) : e ∈ F := by
  obtain ⟨L, _, rfl, he | he⟩ := h
  · exact List.mem_of_mem_head? he
  · exact List.mem_of_mem_getLast? he

/-- An element `e` is a fan end of `F` if and only if `F` has a fan ordering starting with `e`. -/
theorem IsFanEnd.iff_exists_head :
    IsFanEnd M F e ↔ ∃ L : List α, IsFanOrdering M L ∧ {x | x ∈ L} = F ∧ L.head? = some e := by
  refine ⟨?_, fun ⟨L, hL, hLF, hhead⟩ ↦ ⟨L, hL, hLF, Or.inl hhead⟩⟩
  rintro ⟨L, hL, hLF, hhead | hlast⟩
  · exact ⟨L, hL, hLF, hhead⟩
  · refine ⟨L.reverse, hL.reverse, ?_, ?_⟩
    · rw [← hLF]; ext x; simp
    · simpa [List.head?_reverse] using hlast

/-- Whitney duality invariance of `PaperLib.Matroid.IsFanEnd`. -/
@[simp] theorem IsFanEnd.dual_iff (M : Matroid α) (F : Set α) (e : α) :
    IsFanEnd M✶ F e ↔ IsFanEnd M F e := by
  simp only [isFanEnd_def, IsFanOrdering.dual_iff]

/-- Every $M(K_4)$-separator of `M` is contained in `M.E`. -/
lemma IsMK4Separator.subset_ground (h : IsMK4Separator M X) : X ⊆ M.E := by
  obtain ⟨a, b, c, x, y, z, _, rfl, hD, hT, _, _, _⟩ := h
  have hDsub := isTriad_subset_ground hD
  have hTsub := isTriangle_subset_ground hT
  intro u hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hTsub (by simp)
  · exact hTsub (by simp)
  · exact hTsub (by simp)
  · exact hDsub (by simp)
  · exact hDsub (by simp)
  · exact hDsub (by simp)

/-- Every $M(K_4)$-separator is finite. -/
lemma IsMK4Separator.finite (h : IsMK4Separator M X) : X.Finite := by
  obtain ⟨a, b, c, x, y, z, _, rfl, _⟩ := h
  exact (finite_singleton z).insert y |>.insert x |>.insert c |>.insert b |>.insert a

/-- Every $M(K_4)$-separator has cardinality `6`. -/
theorem IsMK4Separator.ncard_eq (h : IsMK4Separator M X) : X.ncard = 6 := by
  obtain ⟨a, b, c, x, y, z, hcard, rfl, _⟩ := h
  exact hcard

end FanAPI

/-! ### 4. Matroid Isomorphism Invariance -/

section IsoInvariance

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {F X : Set α}

private lemma iso_image_singleton (e : M.Iso N) {x : α} (hx : x ∈ M.E) :
    e.image {x} = {(e.toEquiv ⟨x, hx⟩ : β)} := by
  ext y
  simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congr_arg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (e.toEquiv ⟨x, hx⟩).2, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

private lemma iso_image_insert (e : M.Iso N) {x : α} (hx : x ∈ M.E) (S : Set α) :
    e.image (insert x S) = insert (e.toEquiv ⟨x, hx⟩ : β) (e.image S) := by
  rw [← singleton_union, e.image_union, iso_image_singleton e hx, singleton_union]

private lemma iso_image_triple (e : M.Iso N) {a b c : M.E} :
    e.image {a.1, b.1, c.1} = {(e.toEquiv a : β), (e.toEquiv b : β), (e.toEquiv c : β)} := by
  rw [iso_image_insert e a.2, iso_image_insert e b.2, iso_image_singleton e c.2]

private lemma iso_image_triple_map (e : M.Iso N) (L : List M.E) (i : ℕ) (hi : i + 2 < L.length) :
    ({(L.map fun x ↦ (e.toEquiv x : β))[i]'(by simp; omega),
      (L.map fun x ↦ (e.toEquiv x : β))[i + 1]'(by simp; omega),
      (L.map fun x ↦ (e.toEquiv x : β))[i + 2]'(by simp; omega)} : Set β) =
      e.image {(L.map Subtype.val)[i]'(by simp; omega),
        (L.map Subtype.val)[i + 1]'(by simp; omega),
        (L.map Subtype.val)[i + 2]'(by simp; omega)} := by
  simp only [List.getElem_map]
  exact (iso_image_triple e).symm

private lemma map_subtype_triple_subset (L : List M.E) (i : ℕ) (hi : i + 2 < L.length) :
    ({(L.map Subtype.val)[i]'(by simp; omega),
      (L.map Subtype.val)[i + 1]'(by simp; omega),
      (L.map Subtype.val)[i + 2]'(by simp; omega)} : Set α) ⊆ M.E := by
  simp only [List.getElem_map]
  exact fun _ hu ↦ by rcases hu with rfl | rfl | rfl <;> exact Subtype.coe_prop _

/-- Bundled matroid isomorphisms preserve and reflect `PaperLib.Matroid.IsFanOrdering` on
ground-set lists. -/
theorem Iso.isFanOrdering_iff (e : M.Iso N) (L : List M.E) :
    IsFanOrdering N (L.map fun x ↦ (e.toEquiv x : β)) ↔
      IsFanOrdering M (L.map Subtype.val) := by
  have hinj1 : Function.Injective (fun x : M.E ↦ (e.toEquiv x : β)) :=
    Subtype.val_injective.comp e.toEquiv.injective
  have hinj2 : Function.Injective (Subtype.val : M.E → α) := Subtype.val_injective
  simp only [isFanOrdering_def, List.nodup_map_iff hinj1, List.nodup_map_iff hinj2,
    List.length_map, List.mem_map]
  refine and_congr_right fun _ ↦ ?_
  have hmemN : ∀ y, (∃ a ∈ L, (e.toEquiv a : β) = y) → y ∈ N.E := by
    rintro y ⟨a, _, rfl⟩; exact (e.toEquiv a).2
  have hmemM : ∀ x, (∃ a ∈ L, (a : α) = x) → x ∈ M.E := by
    rintro x ⟨a, _, rfl⟩; exact a.2
  refine ⟨fun ⟨_, hlen, hblk⟩ ↦ ⟨hmemM, hlen, ?_⟩, fun ⟨_, hlen, hblk⟩ ↦ ⟨hmemN, hlen, ?_⟩⟩
  · rcases hblk with h1 | h2
    · left; intro i hi
      have htri := h1 i hi
      rwa [iso_image_triple_map e L i hi,
        Iso.isTriangle_image_iff e (map_subtype_triple_subset L i hi),
        Iso.isTriad_image_iff e (map_subtype_triple_subset L i hi)] at htri
    · right; intro i hi
      have htrd := h2 i hi
      rwa [iso_image_triple_map e L i hi,
        Iso.isTriangle_image_iff e (map_subtype_triple_subset L i hi),
        Iso.isTriad_image_iff e (map_subtype_triple_subset L i hi)] at htrd
  · rcases hblk with h1 | h2
    · left; intro i hi
      rw [iso_image_triple_map e L i hi,
        Iso.isTriangle_image_iff e (map_subtype_triple_subset L i hi),
        Iso.isTriad_image_iff e (map_subtype_triple_subset L i hi)]
      exact h1 i hi
    · right; intro i hi
      rw [iso_image_triple_map e L i hi,
        Iso.isTriangle_image_iff e (map_subtype_triple_subset L i hi),
        Iso.isTriad_image_iff e (map_subtype_triple_subset L i hi)]
      exact h2 i hi

private lemma list_lift_ground {M : Matroid α} (L : List α) (hL : ∀ x ∈ L, x ∈ M.E) :
    ∃ L' : List M.E, L'.map Subtype.val = L := by
  refine ⟨L.pmap (fun x hx ↦ ⟨x, hx⟩) hL, ?_⟩
  rw [List.map_pmap]
  simp

private lemma iso_image_set_list (e : M.Iso N) (L : List M.E) :
    e.image {x | x ∈ L.map Subtype.val} = {y | y ∈ L.map (fun x ↦ (e.toEquiv x : β))} := by
  ext y
  simp only [Iso.image_def, mem_image, mem_preimage, mem_ofPred_eq, List.mem_map]
  refine ⟨?_, fun ⟨a, haL, hay⟩ ↦ ?_⟩
  · rintro ⟨_, ⟨a, ⟨b, hbL, hba⟩, rfl⟩, rfl⟩
    have hEq : b = a := Subtype.ext hba
    exact ⟨b, hbL, congr_arg (fun z ↦ (e.toEquiv z : β)) hEq⟩
  · exact ⟨e.toEquiv a, ⟨a, ⟨a, haL, rfl⟩, rfl⟩, hay⟩

private lemma isFan_image_of_iso (e : M.Iso N) (hF : IsFan M F) : IsFan N (e.image F) := by
  obtain ⟨L, hL, rfl⟩ := hF
  obtain ⟨L', hL'⟩ := list_lift_ground L (fun _ hx ↦ hL.mem_ground hx)
  refine ⟨L'.map (fun x ↦ (e.toEquiv x : β)), ?_,
    (iso_image_set_list e L').symm.trans (by rw [hL'])⟩
  exact (Iso.isFanOrdering_iff e L').mpr (hL' ▸ hL)

/-- Bundled matroid isomorphisms preserve fans contained in the ground set. -/
@[simp] theorem Iso.isFan_iff (e : M.Iso N) (hF : F ⊆ M.E) :
    IsFan N (e.image F) ↔ IsFan M F :=
  ⟨fun h ↦ e.symm_image_image hF ▸ isFan_image_of_iso e.symm h, isFan_image_of_iso e⟩

private lemma isMaximalFan_image_of_iso (e : M.Iso N) (hF : IsMaximalFan M F) :
    IsMaximalFan N (e.image F) := by
  refine ⟨isFan_image_of_iso e hF.1, fun F' hF' hsub ↦ ?_⟩
  have hF'sub : F' ⊆ N.E := hF'.subset_ground
  have h1 : IsFan M (e.symm.image F') := isFan_image_of_iso e.symm hF'
  have h2 : F ⊆ e.symm.image F' := by
    rw [← e.symm_image_image hF.1.subset_ground]
    exact e.symm.image_mono hsub
  have heq := hF.2 (e.symm.image F') h1 h2
  rw [← e.image_symm_image hF'sub, heq]

/-- Bundled matroid isomorphisms preserve maximal fans contained in the ground set. -/
@[simp] theorem Iso.isMaximalFan_iff (e : M.Iso N) (hF : F ⊆ M.E) :
    IsMaximalFan N (e.image F) ↔ IsMaximalFan M F :=
  ⟨fun h ↦ e.symm_image_image hF ▸ isMaximalFan_image_of_iso e.symm h, isMaximalFan_image_of_iso e⟩

/-- Bundled matroid isomorphisms preserve even fans contained in the ground set. -/
@[simp] theorem Iso.isEvenFan_iff (e : M.Iso N) (hF : F ⊆ M.E) :
    IsEvenFan N (e.image F) ↔ IsEvenFan M F := by
  simp only [isEvenFan_def, Iso.isFan_iff e hF, e.ncard_image hF]

/-- Bundled matroid isomorphisms preserve odd fans contained in the ground set. -/
@[simp] theorem Iso.isOddFan_iff (e : M.Iso N) (hF : F ⊆ M.E) :
    IsOddFan N (e.image F) ↔ IsOddFan M F := by
  simp only [isOddFan_def, Iso.isFan_iff e hF, e.ncard_image hF]

private lemma isFanEnd_image_of_iso (e : M.Iso N) {x : α} (hx : x ∈ M.E) (h : IsFanEnd M F x) :
    IsFanEnd N (e.image F) (e.toEquiv ⟨x, hx⟩) := by
  rw [IsFanEnd.iff_exists_head] at h ⊢
  obtain ⟨L, hL, rfl, hhead⟩ := h
  obtain ⟨L', hL'⟩ := list_lift_ground L (fun _ hx ↦ hL.mem_ground hx)
  refine ⟨L'.map (fun z ↦ (e.toEquiv z : β)), (Iso.isFanOrdering_iff e L').mpr (hL' ▸ hL),
    (iso_image_set_list e L').symm.trans (by rw [hL']), ?_⟩
  cases L' with
  | nil => simp [← hL'] at hhead
  | cons a t =>
    have ha : (a : α) = x := by
      have := hhead
      rw [← hL', List.map_cons, List.head?_cons, Option.some.injEq] at this
      exact this
    have ha' : a = ⟨x, hx⟩ := Subtype.ext ha
    simp [ha']

/-- Bundled matroid isomorphisms preserve fan endpoints. -/
@[simp] theorem Iso.isFanEnd_iff (e : M.Iso N) (hF : F ⊆ M.E) {x : α} (hx : x ∈ M.E) :
    IsFanEnd N (e.image F) (e.toEquiv ⟨x, hx⟩) ↔ IsFanEnd M F x := by
  refine ⟨fun h ↦ ?_, isFanEnd_image_of_iso e hx⟩
  have h1 := isFanEnd_image_of_iso e.symm (e.toEquiv ⟨x, hx⟩).2 h
  rw [e.symm_image_image hF] at h1
  simpa using h1

private lemma isMK4Separator_image_of_iso (e : M.Iso N) (h : IsMK4Separator M X) :
    IsMK4Separator N (e.image X) := by
  obtain ⟨a, b, c, x, y, z, hcard, rfl, hD, hT, hT1, hT2, hT3⟩ := h
  have hDsub := isTriad_subset_ground hD
  have hTsub := isTriangle_subset_ground hT
  have ha : a ∈ M.E := hTsub (by simp)
  have hb : b ∈ M.E := hTsub (by simp)
  have hc : c ∈ M.E := hTsub (by simp)
  have hx : x ∈ M.E := hDsub (by simp)
  have hy : y ∈ M.E := hDsub (by simp)
  have hz : z ∈ M.E := hDsub (by simp)
  let a' : β := e.toEquiv ⟨a, ha⟩
  let b' : β := e.toEquiv ⟨b, hb⟩
  let c' : β := e.toEquiv ⟨c, hc⟩
  let x' : β := e.toEquiv ⟨x, hx⟩
  let y' : β := e.toEquiv ⟨y, hy⟩
  let z' : β := e.toEquiv ⟨z, hz⟩
  have hXsub : ({a, b, c, x, y, z} : Set α) ⊆ M.E := by
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have himgX : e.image {a, b, c, x, y, z} = {a', b', c', x', y', z'} := by
    rw [iso_image_insert e ha, iso_image_insert e hb, iso_image_insert e hc,
      iso_image_insert e hx, iso_image_insert e hy, iso_image_singleton e hz]
  refine ⟨a', b', c', x', y', z', ?_, himgX, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← himgX, e.ncard_image hXsub, hcard]
  · rw [← iso_image_triple e (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (c := ⟨z, hz⟩)]
    exact (Iso.isTriad_image_iff e hDsub).mpr hD
  · rw [← iso_image_triple e (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩)]
    exact (Iso.isTriangle_image_iff e hTsub).mpr hT
  · rw [← iso_image_triple e (a := ⟨a, ha⟩) (b := ⟨x, hx⟩) (c := ⟨y, hy⟩)]
    exact (Iso.isTriangle_image_iff e (isTriangle_subset_ground hT1)).mpr hT1
  · rw [← iso_image_triple e (a := ⟨b, hb⟩) (b := ⟨x, hx⟩) (c := ⟨z, hz⟩)]
    exact (Iso.isTriangle_image_iff e (isTriangle_subset_ground hT2)).mpr hT2
  · rw [← iso_image_triple e (a := ⟨c, hc⟩) (b := ⟨y, hy⟩) (c := ⟨z, hz⟩)]
    exact (Iso.isTriangle_image_iff e (isTriangle_subset_ground hT3)).mpr hT3

/-- Bundled matroid isomorphisms preserve $M(K_4)$-separators contained in the ground set. -/
@[simp] theorem Iso.isMK4Separator_iff (e : M.Iso N) (hX : X ⊆ M.E) :
    IsMK4Separator N (e.image X) ↔ IsMK4Separator M X :=
  ⟨fun h ↦ e.symm_image_image hX ▸ isMK4Separator_image_of_iso e.symm h,
    isMK4Separator_image_of_iso e⟩

end IsoInvariance

/-! ### 5. Compiled Zero-Axiom Positive and Negative Witnesses -/

section Witnesses

private lemma wheelMatroid_three_isTriangle_sector (i : Fin 3) :
    isTriangle (wheelMatroid 3 le_rfl)
      ({⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩,
        ⟨2 * ((i.val + 1) % 3), by omega⟩} : Set (Fin 6)) := by
  have hC := wheelGraph_cycleMatroid_isCircuit_triangle 3 le_rfl (Function.Embedding.refl _) i
  change (wheelMatroid 3 le_rfl).IsCircuit _ at hC
  refine ⟨hC, ?_⟩
  fin_cases i <;>
    exact (by rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)])

private lemma wheelMatroid_three_isTriangle_rim :
    isTriangle (wheelMatroid 3 le_rfl) ({1, 3, 5} : Set (Fin 6)) := by
  have hrim : wheelRimSet 3 = ({1, 3, 5} : Set (Fin 6)) := by
    ext x; rw [mem_wheelRimSet_iff]; fin_cases x <;> decide
  have hC := wheelMatroid_isCircuit_rim 3 le_rfl
  rw [hrim] at hC
  refine ⟨hC, ?_⟩
  rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]

private lemma wheelMatroid_three_isTriad_spokes :
    isTriad (wheelMatroid 3 le_rfl) ({0, 2, 4} : Set (Fin 6)) := by
  have hsp : Set.univ \ wheelRimSet 3 = ({0, 2, 4} : Set (Fin 6)) := by
    ext x; simp only [mem_sdiff, mem_univ, mem_wheelRimSet_iff, true_and]; fin_cases x <;> decide
  have hK := wheelMatroid_isCocircuit_compl_rim 3 le_rfl
  rw [hsp] at hK
  refine ⟨hK, ?_⟩
  rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]

private lemma wheelMatroid_three_isTriad_one_two_three :
    isTriad (wheelMatroid 3 le_rfl) ({1, 2, 3} : Set (Fin 6)) := by
  let G := wheelGraph 3 le_rfl (Function.Embedding.refl (Fin 6))
  let D : Set (Fin 6) := {1, 2, 3}
  have hcard : D.ncard = 3 := by
    rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
  refine ⟨?_, hcard⟩
  rw [isCocircuit_def, wheelMatroid_def, ← Graph.bondMatroid_def]
  change G.bondMatroid.IsCircuit D
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  have hEG : G.edgeSet = Set.univ := by
    rw [wheelGraph_edgeSet]; exact Set.range_eq_univ.mpr fun x ↦ ⟨x, rfl⟩
  have hreachG : ∀ x y : Option (Fin 3), G.Reachable x y := fun x y ↦ by
    have h0 : ∀ z : Option (Fin 3), G.Reachable none z := fun z ↦ by
      cases z with
      | none => exact Graph.Reachable.refl (Set.mem_univ _)
      | some j =>
        have hl : G.IsLink ⟨2 * j.val, by omega⟩ none (some j) :=
          ⟨⟨2 * j.val, by omega⟩, rfl, Or.inl ⟨by simp, by simp⟩⟩
        exact hl.reachable
    exact (h0 x).symm.trans (h0 y)
  refine ⟨?_, fun e heD ↦ ?_⟩
  · rw [dep_iff, Graph.bondMatroid_indep_iff, Graph.bondMatroid_ground, hEG,
      and_iff_left (Set.subset_univ _)]
    intro hreach
    have hcut := (hreach.2 (x := some 1) (y := none)).mpr (hreachG _ _)
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hcut
    cases p with
    | cons e he _ =>
      rw [Graph.deleteEdges_isLink] at he
      rcases he.1 with ⟨k, rfl, hk⟩
      fin_cases k <;>
        first
        | exact he.2 (by decide)
        | (dsimp at hk; rcases hk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1)
  · rw [Graph.bondMatroid_indep_iff, hEG, and_iff_right (Set.subset_univ _)]
    have hlink0 : (G.deleteEdges (D \ {e})).IsLink 0 none (some 0) := by
      rw [Graph.deleteEdges_isLink]
      exact ⟨⟨0, rfl, Or.inl ⟨by simp, by simp⟩⟩, fun h ↦ (by decide : (0 : Fin 6) ∉ D) h.1⟩
    have hlink4 : (G.deleteEdges (D \ {e})).IsLink 4 none (some 2) := by
      rw [Graph.deleteEdges_isLink]
      exact ⟨⟨4, rfl, Or.inl ⟨by simp, by simp⟩⟩, fun h ↦ (by decide : (4 : Fin 6) ∉ D) h.1⟩
    have h1_reach : (G.deleteEdges (D \ {e})).Reachable none (some 1) := by
      rcases heD with rfl | rfl | rfl
      · have hl : (G.deleteEdges (D \ {1})).IsLink 1 (some 0) (some 1) := by
          rw [Graph.deleteEdges_isLink]
          exact ⟨⟨1, rfl, Or.inl ⟨by simp, by simp⟩⟩, fun h ↦ h.2 rfl⟩
        exact hlink0.reachable.trans hl.reachable
      · have hl : (G.deleteEdges (D \ {2})).IsLink 2 none (some 1) := by
          rw [Graph.deleteEdges_isLink]
          exact ⟨⟨2, rfl, Or.inl ⟨by simp, by simp⟩⟩, fun h ↦ h.2 rfl⟩
        exact hl.reachable
      · have hl : (G.deleteEdges (D \ {3})).IsLink 3 (some 1) (some 2) := by
          rw [Graph.deleteEdges_isLink]
          exact ⟨⟨3, rfl, Or.inl ⟨by simp, by simp⟩⟩, fun h ↦ h.2 rfl⟩
        exact hlink4.reachable.trans hl.symm.reachable
    have hall : ∀ z : Option (Fin 3), (G.deleteEdges (D \ {e})).Reachable none z := fun z ↦ by
      cases z with
      | none => exact Graph.Reachable.refl (Set.mem_univ _)
      | some j =>
        fin_cases j
        · exact hlink0.reachable
        · exact h1_reach
        · exact hlink4.reachable
    exact fun x y ↦ iff_of_true ((hall x).symm.trans (hall y)) (hreachG x y)

/-- Positive witness: `[0, 1, 2, 3]` is a `4`-element fan ordering in `wheelMatroid 3 le_rfl`. -/
theorem wheelMatroid_three_isFanOrdering_four :
    IsFanOrdering (wheelMatroid 3 le_rfl) [0, 1, 2, 3] := by
  refine ⟨by decide, fun _ _ ↦ by rw [wheelMatroid_ground]; exact Set.mem_univ _,
    by decide, Or.inl fun i hi ↦ ?_⟩
  have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases hi2 with rfl | rfl
  · simpa using wheelMatroid_three_isTriangle_sector 0
  · simpa using wheelMatroid_three_isTriad_one_two_three

/-- Positive witness: `{0, 1, 2, 3}` is a `4`-element fan in `wheelMatroid 3 le_rfl`. -/
theorem wheelMatroid_three_isFan_four :
    IsFan (wheelMatroid 3 le_rfl) ({0, 1, 2, 3} : Set (Fin 6)) :=
  ⟨[0, 1, 2, 3], wheelMatroid_three_isFanOrdering_four, by ext x; fin_cases x <;> decide⟩

/-- Positive witness: `Set.univ : Set (Fin 6)` is an $M(K_4)$-separator in
`wheelMatroid 3 le_rfl`. -/
theorem wheelMatroid_three_isMK4Separator :
    IsMK4Separator (wheelMatroid 3 le_rfl) (Set.univ : Set (Fin 6)) := by
  refine ⟨1, 5, 3, 0, 2, 4, ?_, ?_, wheelMatroid_three_isTriad_spokes, ?_, ?_, ?_, ?_⟩
  · have huniv : ({1, 5, 3, 0, 2, 4} : Set (Fin 6)) = Set.univ := by ext z; fin_cases z <;> decide
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · ext z; fin_cases z <;> decide
  · have h135 : ({1, 5, 3} : Set (Fin 6)) = {1, 3, 5} := by ext z; fin_cases z <;> decide
    rw [h135]; exact wheelMatroid_three_isTriangle_rim
  · have h102 : ({1, 0, 2} : Set (Fin 6)) = {0, 1, 2} := by ext z; fin_cases z <;> decide
    rw [h102]; exact wheelMatroid_three_isTriangle_sector 0
  · have h504 : ({5, 0, 4} : Set (Fin 6)) = {4, 5, 0} := by ext z; fin_cases z <;> decide
    rw [h504]; exact wheelMatroid_three_isTriangle_sector 2
  · have h324 : ({3, 2, 4} : Set (Fin 6)) = {2, 3, 4} := by ext z; fin_cases z <;> decide
    rw [h324]; exact wheelMatroid_three_isTriangle_sector 1

/-- Negative sharpness witness: `unif 3 6` has no triangles or triads, hence no fans of
cardinality at least `3`. -/
theorem unif_three_six_not_isFan_of_three_le (F : Set (Fin 6)) (hF : 3 ≤ F.ncard) :
    ¬ IsFan (unif 3 6) F := by
  rintro ⟨L, hL, rfl⟩
  have hlen : 2 < L.length := by rw [hL.ncard_eq_length] at hF; omega
  rcases hL.isTriangle_or_isTriad (i := 0) hlen with htri | htrd
  · have hC := unif_isCircuit_iff.mp htri.1
    have henc : ({L[0], L[1], L[2]} : Set (Fin 6)).encard = 3 := by
      rw [← (Set.toFinite _).cast_ncard_eq, htri.2]; rfl
    rw [henc] at hC
    exact absurd hC (by decide)
  · have hK := htrd.1
    rw [isCocircuit_def, unif_dual_eq (by decide : 3 ≤ 6), unif_isCircuit_iff] at hK
    have henc : ({L[0], L[1], L[2]} : Set (Fin 6)).encard = 3 := by
      rw [← (Set.toFinite _).cast_ncard_eq, htrd.2]; rfl
    rw [henc] at hK
    exact absurd hK (by decide)

/-- Negative sharpness witness: `{0, 1, 2}` is not a fan of `unif 3 6`. -/
theorem unif_three_six_not_isFan_three :
    ¬ IsFan (unif 3 6) ({0, 1, 2} : Set (Fin 6)) :=
  unif_three_six_not_isFan_of_three_le {0, 1, 2}
    (by rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)])

/-- Negative sharpness witness: `fanoMatroid` has triangles but no triads, hence no fans of
cardinality at least `4`. -/
theorem fanoMatroid_not_isFan_of_four_le (F : Set (Fin 7)) (hF : 4 ≤ F.ncard) :
    ¬ IsFan fanoMatroid F := by
  rintro ⟨L, hL, rfl⟩
  have hlen : 3 < L.length := by rw [hL.ncard_eq_length] at hF; omega
  rcases hL.2.2.2 with h1 | h2
  · have htrd : isTriad fanoMatroid {L[1], L[2], L[3]} := by
      simpa using h1 1 (by omega)
    exact fanoMatroid_not_isTriad _ htrd
  · have htrd : isTriad fanoMatroid {L[0], L[1], L[2]} := by
      simpa using h2 0 (by omega)
    exact fanoMatroid_not_isTriad _ htrd

/-- Positive contrast witness: `{0, 1, 2}` is a triangle and hence a `3`-element fan of
`unif 2 4`. -/
theorem unif_two_four_isFan_three : IsFan (unif 2 4) ({0, 1, 2} : Set (Fin 4)) := by
  have hcard : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
    rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
  have henc : ({0, 1, 2} : Set (Fin 4)).encard = 3 := by
    rw [← (Set.toFinite _).cast_ncard_eq, hcard]; rfl
  exact isTriangle.isFan ⟨unif_isCircuit_iff.mpr henc, hcard⟩

end Witnesses

end PaperLib.Matroid
