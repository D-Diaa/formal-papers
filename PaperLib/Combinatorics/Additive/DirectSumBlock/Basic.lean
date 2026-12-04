module

public import Mathlib.Order.Lattice.Nat

/-!
# De Bruijn's Additive Direct-Sum Block Decomposition

This module formalizes additive direct-sum decompositions of initial intervals `[0, n)` in `ℕ`
and proves N. G. de Bruijn's (1956) structural block decomposition theorem:

1. **Additive direct sums of initial intervals**: `PaperLib.Finset.IsRangeAddDirectSum n I J`
   asserts that every `x < n` has a unique representation `a + b = x` with `(a, b) ∈ I ×ˢ J`, and
   every pair `a ∈ I`, `b ∈ J` satisfies `a + b < n`. We provide symmetry (`symm`), range sumset
   equality (`range_eq_image_add`), injectivity of addition on `I ×ˢ J` (`injOn_add`), cardinality
   product (`card_mul`), boundary characterizations at `n = 0` and `n = 1`, trivial factorizations,
   and for `0 < n` membership of `0`, element upper bounds, `I ∩ J = {0}`, and `1 ∈ I ∨ 1 ∈ J`
   when `1 < n`.
2. **Minimal positive gap**: `PaperLib.Finset.minPosNotMem I` is the least positive natural number
   not belonging to `I`, equipped with positivity, non-membership, minimality, initial-interval
   inclusion, and exact evaluations on `∅`, `{0}`, and `Finset.range n`.
3. **De Bruijn's block decomposition and quotient reduction**: For `0 < n` and
   `PaperLib.Finset.IsRangeAddDirectSum n I J` with `r = PaperLib.Finset.minPosNotMem I`, we prove
   `0 < r ≤ n`, `r < n → r ∈ J`, `∀ b ∈ J, r ∣ b`, `r ∣ n`, block invariance
   `∀ q s, s < r → (r * q + s ∈ I ↔ r * q ∈ I)`, quotient reduction to
   `PaperLib.Finset.IsRangeAddDirectSum (n / r) I' J'`, exact reconstruction of `I` and `J`, the
   `1 ∈ I` corollary (`two_le_minPosNotMem_of_one_mem`), and the converse block-inflation
   construction (`PaperLib.Finset.isRangeAddDirectSum_blockInflate`).
4. **Witnesses and sharpness counterexamples**: Mixed-radix decompositions of `Finset.range 6`
   together with refutations showing non-uniqueness, out-of-range sums, and missing `0`.

## Main declarations

- `PaperLib.Finset.IsRangeAddDirectSum`: additive direct-sum decomposition of `Finset.range n`.
- `PaperLib.Finset.IsRangeAddDirectSum.symm`,
  `PaperLib.Finset.IsRangeAddDirectSum.range_eq_image_add`,
  `PaperLib.Finset.IsRangeAddDirectSum.card_mul`,
  `PaperLib.Finset.IsRangeAddDirectSum.zero_mem_left`,
  `PaperLib.Finset.IsRangeAddDirectSum.zero_mem_right`,
  `PaperLib.Finset.IsRangeAddDirectSum.inter_eq_singleton_zero`: basic structural API.
- `PaperLib.Finset.minPosNotMem`: least positive natural number missing from a finite set
  `I : Finset ℕ`.
- `PaperLib.Finset.IsRangeAddDirectSum.minPosNotMem_dvd_of_mem_right`,
  `PaperLib.Finset.IsRangeAddDirectSum.minPosNotMem_dvd`,
  `PaperLib.Finset.IsRangeAddDirectSum.mul_add_mem_left_iff`,
  `PaperLib.Finset.IsRangeAddDirectSum.quotient`,
  `PaperLib.Finset.IsRangeAddDirectSum.deBruijn`,
  `PaperLib.Finset.IsRangeAddDirectSum.two_le_minPosNotMem_of_one_mem`: de Bruijn's block
  decomposition theorem and quotient reduction.
- `PaperLib.Finset.isRangeAddDirectSum_blockInflate`: converse block inflation from `n` to `r * n`.

## References

- N. G. de Bruijn, *On number systems*, Nieuw Archief voor Wiskunde (1956).
- C. Long, *Addition theorems for sets of integers*, Pacific Journal of Mathematics (1967),
  DOI: 10.2140/pjm.1967.23.107.
- R. Tijdeman, *Decomposition of the integers as a direct sum of two subsets*, in *Number Theory*,
  Cambridge University Press (1995), DOI: 10.1017/cbo9780511661990.002.
- E. M. Coven and A. Meyerowitz, *Tiling the integers with translates of one finite set*, Journal
  of Algebra (1999), DOI: 10.1006/jabr.1998.7628.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006),
  DOI: 10.1017/cbo9780511755149.
-/

public section

namespace PaperLib.Finset

open _root_.Finset

/-! ### Additive Direct Sums of Initial Intervals -/

/-- `(I, J)` is an additive direct-sum decomposition of `Finset.range n` if every `x < n` has a
unique representation `a + b = x` with `(a, b) ∈ I ×ˢ J`, and every pair `a ∈ I`, `b ∈ J` satisfies
`a + b < n`. -/
@[expose]
def IsRangeAddDirectSum (n : ℕ) (I J : Finset ℕ) : Prop :=
  (∀ x < n, ∃! p ∈ I ×ˢ J, p.1 + p.2 = x) ∧ (∀ a ∈ I, ∀ b ∈ J, a + b < n)

lemma isRangeAddDirectSum_def (n : ℕ) (I J : Finset ℕ) :
    IsRangeAddDirectSum n I J ↔
      (∀ x < n, ∃! p ∈ I ×ˢ J, p.1 + p.2 = x) ∧ (∀ a ∈ I, ∀ b ∈ J, a + b < n) :=
  Iff.rfl

@[grind =]
lemma isRangeAddDirectSum_iff (n : ℕ) (I J : Finset ℕ) :
    IsRangeAddDirectSum n I J ↔
      (∀ x < n, ∃! p ∈ I ×ˢ J, p.1 + p.2 = x) ∧ (∀ a ∈ I, ∀ b ∈ J, a + b < n) :=
  Iff.rfl

/-- Symmetry of additive direct-sum decompositions of `Finset.range n`. -/
theorem IsRangeAddDirectSum.symm {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) : IsRangeAddDirectSum n J I := by
  refine ⟨fun x hx ↦ ?_, fun b hb a ha ↦ ?_⟩
  · obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, huniq⟩ := h.1 x hx
    rw [mem_product] at hab
    refine ⟨(b, a), ⟨mem_product.mpr ⟨hab.2, hab.1⟩, by omega⟩, fun ⟨b', a'⟩ ⟨h', hs'⟩ ↦ ?_⟩
    rw [mem_product] at h'
    have heq := huniq (a', b') ⟨mem_product.mpr ⟨h'.2, h'.1⟩, by omega⟩
    cases heq
    rfl
  · rw [add_comm]
    exact h.2 a ha b hb

lemma isRangeAddDirectSum_comm (n : ℕ) (I J : Finset ℕ) :
    IsRangeAddDirectSum n I J ↔ IsRangeAddDirectSum n J I :=
  ⟨IsRangeAddDirectSum.symm, IsRangeAddDirectSum.symm⟩

/-- Boundary characterization at `n = 0`: `I ⊕ J = ∅` iff at least one factor is empty. -/
lemma isRangeAddDirectSum_zero_iff (I J : Finset ℕ) :
    IsRangeAddDirectSum 0 I J ↔ I = ∅ ∨ J = ∅ := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hne.1
    obtain ⟨b, hb⟩ := hne.2
    exact absurd (h.2 a ha b hb) (Nat.not_lt_zero _)
  · rintro (rfl | rfl)
    · exact ⟨fun x hx ↦ absurd hx (Nat.not_lt_zero _), fun a ha ↦ absurd ha (notMem_empty _)⟩
    · exact ⟨fun x hx ↦ absurd hx (Nat.not_lt_zero _), fun _ _ b hb ↦ absurd hb (notMem_empty _)⟩

/-- The trivial additive direct-sum decomposition `({0}, range n)` of `range n`. -/
theorem isRangeAddDirectSum_singleton_zero_left (n : ℕ) :
    IsRangeAddDirectSum n {0} (range n) := by
  refine ⟨fun x hx ↦ ?_, fun a ha b hb ↦ ?_⟩
  · refine ⟨(0, x), ⟨mem_product.mpr ⟨mem_singleton_self 0, mem_range.mpr hx⟩, Nat.zero_add x⟩,
      fun ⟨a, b⟩ ⟨hab, hsum⟩ ↦ ?_⟩
    rw [mem_product, mem_singleton] at hab
    rcases hab with ⟨rfl, _⟩
    simp only [Nat.zero_add] at hsum
    subst hsum
    rfl
  · rw [mem_singleton] at ha
    rw [mem_range] at hb
    omega

/-- The trivial additive direct-sum decomposition `(range n, {0})` of `range n`. -/
theorem isRangeAddDirectSum_singleton_zero_right (n : ℕ) :
    IsRangeAddDirectSum n (range n) {0} :=
  (isRangeAddDirectSum_singleton_zero_left n).symm

/-- The addition map `(a, b) ↦ a + b` is injective on `I ×ˢ J`. -/
theorem IsRangeAddDirectSum.injOn_add {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2) (↑(I ×ˢ J) : Set (ℕ × ℕ)) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hsum
  rw [mem_coe, mem_product] at h₁ h₂
  have hlt : a₁ + b₁ < n := h.2 a₁ h₁.1 b₁ h₁.2
  obtain ⟨p, _, huniq⟩ := h.1 (a₁ + b₁) hlt
  have hp₁ := huniq (a₁, b₁) ⟨mem_product.mpr h₁, rfl⟩
  have hp₂ := huniq (a₂, b₂) ⟨mem_product.mpr h₂, hsum.symm⟩
  exact hp₁.trans hp₂.symm

/-- The sumset `(I ×ˢ J).image (fun p ↦ p.1 + p.2)` equals `Finset.range n`. -/
theorem IsRangeAddDirectSum.range_eq_image_add {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) :
    range n = (I ×ˢ J).image (fun p ↦ p.1 + p.2) := by
  ext x
  simp only [mem_range, mem_image, mem_product]
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, _⟩ := h.1 x hx
    rw [mem_product] at hab
    exact ⟨(a, b), hab, hsum⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact h.2 a ha b hb

/-- Cardinality product identity: `I.card * J.card = n`. -/
theorem IsRangeAddDirectSum.card_mul {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) : I.card * J.card = n := by
  calc
    I.card * J.card = (I ×ˢ J).card := (card_product I J).symm
    _ = ((I ×ˢ J).image (fun p ↦ p.1 + p.2)).card :=
      (card_image_of_injOn h.injOn_add).symm
    _ = (range n).card := by rw [← h.range_eq_image_add]
    _ = n := card_range n

/-- If `0 < n` and `IsRangeAddDirectSum n I J`, then `0 ∈ I`. -/
theorem IsRangeAddDirectSum.zero_mem_left {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) : 0 ∈ I := by
  obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, _⟩ := h.1 0 hn
  rw [mem_product] at hab
  have ha : a = 0 := by omega
  exact ha ▸ hab.1

/-- If `0 < n` and `IsRangeAddDirectSum n I J`, then `0 ∈ J`. -/
theorem IsRangeAddDirectSum.zero_mem_right {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) : 0 ∈ J :=
  h.symm.zero_mem_left hn

/-- If `0 < n` and `IsRangeAddDirectSum n I J`, then every element of `I` is strictly less than
`n`. -/
theorem IsRangeAddDirectSum.lt_of_mem_left {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) {a : ℕ} (ha : a ∈ I) : a < n := by
  have := h.2 a ha 0 (h.zero_mem_right hn)
  omega

/-- If `0 < n` and `IsRangeAddDirectSum n I J`, then every element of `J` is strictly less than
`n`. -/
theorem IsRangeAddDirectSum.lt_of_mem_right {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) {b : ℕ} (hb : b ∈ J) : b < n :=
  h.symm.lt_of_mem_left hn hb

/-- If `0 < n` and `IsRangeAddDirectSum n I J`, then `I ∩ J = {0}`. -/
theorem IsRangeAddDirectSum.inter_eq_singleton_zero {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) : I ∩ J = {0} := by
  ext x
  simp only [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hxI, hxJ⟩
    have h0I : 0 ∈ I := h.zero_mem_left hn
    have h0J : 0 ∈ J := h.zero_mem_right hn
    have heq := h.injOn_add
      (show (x, 0) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) from mem_coe.mpr (mem_product.mpr ⟨hxI, h0J⟩))
      (show (0, x) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) from mem_coe.mpr (mem_product.mpr ⟨h0I, hxJ⟩))
      (by simp)
    exact congrArg Prod.fst heq
  · rintro rfl
    exact ⟨h.zero_mem_left hn, h.zero_mem_right hn⟩

/-- Boundary characterization at `n = 1`: `I ⊕ J = {0}` iff `I = {0}` and `J = {0}`. -/
lemma isRangeAddDirectSum_one_iff (I J : Finset ℕ) :
    IsRangeAddDirectSum 1 I J ↔ I = {0} ∧ J = {0} := by
  constructor
  · intro h
    constructor
    · ext a
      simp only [mem_singleton]
      exact ⟨fun ha ↦ Nat.lt_one_iff.mp (h.lt_of_mem_left Nat.zero_lt_one ha),
        fun ha ↦ ha ▸ h.zero_mem_left Nat.zero_lt_one⟩
    · ext b
      simp only [mem_singleton]
      exact ⟨fun hb ↦ Nat.lt_one_iff.mp (h.lt_of_mem_right Nat.zero_lt_one hb),
        fun hb ↦ hb ▸ h.zero_mem_right Nat.zero_lt_one⟩
  · rintro ⟨rfl, rfl⟩
    simpa [range_one] using isRangeAddDirectSum_singleton_zero_left 1

/-- If `1 < n` and `IsRangeAddDirectSum n I J`, then `1 ∈ I ∨ 1 ∈ J`. -/
theorem IsRangeAddDirectSum.one_mem_left_or_right {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 1 < n) : 1 ∈ I ∨ 1 ∈ J := by
  obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, _⟩ := h.1 1 hn
  rw [mem_product] at hab
  rcases (show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hab.1
  · exact Or.inr hab.2

/-! ### Minimal Positive Missing Element -/

/-- The least positive natural number not belonging to a finite set `I : Finset ℕ`. -/
noncomputable def minPosNotMem (I : Finset ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ I}

lemma minPosNotMem_def (I : Finset ℕ) :
    minPosNotMem I = sInf {k : ℕ | 0 < k ∧ k ∉ I} := by
  rfl

private lemma pos_notMem_nonempty (I : Finset ℕ) : {k : ℕ | 0 < k ∧ k ∉ I}.Nonempty := by
  by_cases hI : I.Nonempty
  · refine ⟨I.max' hI + 1, Nat.succ_pos _, fun hmem ↦ ?_⟩
    have hle := I.le_max' _ hmem
    omega
  · rw [not_nonempty_iff_eq_empty] at hI
    exact ⟨1, Nat.zero_lt_one, by simp [hI]⟩

/-- The minimal positive missing element of any `I : Finset ℕ` is strictly positive. -/
theorem minPosNotMem_pos (I : Finset ℕ) : 0 < minPosNotMem I :=
  (Nat.sInf_mem (pos_notMem_nonempty I)).1

/-- The minimal positive missing element of `I` does not belong to `I`. -/
theorem notMem_minPosNotMem (I : Finset ℕ) : minPosNotMem I ∉ I :=
  (Nat.sInf_mem (pos_notMem_nonempty I)).2

/-- Every positive integer strictly below `minPosNotMem I` belongs to `I`. -/
theorem mem_of_pos_of_lt_minPosNotMem {I : Finset ℕ} {k : ℕ}
    (hk : 0 < k) (hkl : k < minPosNotMem I) : k ∈ I := by
  by_contra hnot
  have hle : minPosNotMem I ≤ k := Nat.sInf_le ⟨hk, hnot⟩
  omega

/-- If `0 ∈ I`, then the initial interval `Finset.range (minPosNotMem I)` is contained in `I`. -/
theorem range_minPosNotMem_subset {I : Finset ℕ} (h0 : 0 ∈ I) :
    range (minPosNotMem I) ⊆ I := by
  intro k hk
  rw [mem_range] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact h0
  · exact mem_of_pos_of_lt_minPosNotMem hpos hk

/-- Any positive integer missing from `I` bounds `minPosNotMem I` from above. -/
theorem minPosNotMem_le_of_notMem {I : Finset ℕ} {k : ℕ}
    (hk : 0 < k) (hnot : k ∉ I) : minPosNotMem I ≤ k :=
  Nat.sInf_le ⟨hk, hnot⟩

/-- If `0 < n` and every element of `I` is strictly less than `n`, then `minPosNotMem I ≤ n`. -/
theorem minPosNotMem_le_of_lt {I : Finset ℕ} {n : ℕ}
    (hn : 0 < n) (hlt : ∀ a ∈ I, a < n) : minPosNotMem I ≤ n :=
  minPosNotMem_le_of_notMem hn (fun hmem ↦ Nat.lt_irrefl n (hlt n hmem))

/-- If `0 < n`, `range n ⊆ I`, and every element of `I` is `< n`, then `minPosNotMem I = n`. -/
theorem minPosNotMem_eq_of_range_subset {I : Finset ℕ} {n : ℕ}
    (hn : 0 < n) (hsub : range n ⊆ I) (hlt : ∀ a ∈ I, a < n) : minPosNotMem I = n := by
  apply le_antisymm (minPosNotMem_le_of_lt hn hlt)
  by_contra hlt'
  push Not at hlt'
  exact notMem_minPosNotMem I (hsub (mem_range.mpr hlt'))

@[simp]
lemma minPosNotMem_range {n : ℕ} (hn : 0 < n) : minPosNotMem (range n) = n :=
  minPosNotMem_eq_of_range_subset hn (Subset.refl _) (fun _ ha ↦ mem_range.mp ha)

@[simp]
lemma minPosNotMem_empty : minPosNotMem (∅ : Finset ℕ) = 1 :=
  le_antisymm (minPosNotMem_le_of_notMem Nat.zero_lt_one (notMem_empty 1)) (minPosNotMem_pos _)

@[simp]
lemma minPosNotMem_singleton_zero : minPosNotMem ({0} : Finset ℕ) = 1 :=
  le_antisymm (minPosNotMem_le_of_notMem Nat.zero_lt_one (by simp)) (minPosNotMem_pos _)

/-- If `1 ∈ I`, then `2 ≤ minPosNotMem I`. -/
theorem two_le_minPosNotMem_of_one_mem {I : Finset ℕ} (h1 : 1 ∈ I) :
    2 ≤ minPosNotMem I := by
  have hpos := minPosNotMem_pos I
  have hne : minPosNotMem I ≠ 1 := fun heq ↦ notMem_minPosNotMem I (heq ▸ h1)
  omega

/-! ### De Bruijn's Block Decomposition Theorem -/

/-- If `0 < n` and `IsRangeAddDirectSum n I J`, then `minPosNotMem I ≤ n`. -/
theorem IsRangeAddDirectSum.minPosNotMem_le {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) : minPosNotMem I ≤ n :=
  minPosNotMem_le_of_lt hn (fun _ ha ↦ h.lt_of_mem_left hn ha)

/-- If `0 < n`, `IsRangeAddDirectSum n I J`, and `minPosNotMem I < n`, then
`minPosNotMem I ∈ J`. -/
theorem IsRangeAddDirectSum.minPosNotMem_mem_right {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) (hrn : minPosNotMem I < n) :
    minPosNotMem I ∈ J := by
  set r := minPosNotMem I
  obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, _⟩ := h.1 r hrn
  rw [mem_product] at hab
  have hb_ne_zero : b ≠ 0 := by
    rintro rfl
    have har : a = r := by omega
    have hrI : r ∈ I := har ▸ hab.1
    exact notMem_minPosNotMem I hrI
  have hbr : b ≤ r := by omega
  rcases eq_or_lt_of_le hbr with rfl | hlt
  · exact hab.2
  · have hbI : b ∈ I := mem_of_pos_of_lt_minPosNotMem (Nat.pos_of_ne_zero hb_ne_zero) hlt
    have hb_inter : b ∈ I ∩ J := mem_inter.mpr ⟨hbI, hab.2⟩
    rw [h.inter_eq_singleton_zero hn, mem_singleton] at hb_inter
    exact absurd hb_inter hb_ne_zero

/-- Simultaneous strong induction below `n`: every `m < n` in `J` is divisible by
`r = minPosNotMem I`, and `m ∈ I ↔ r * (m / r) ∈ I`. -/
private theorem IsRangeAddDirectSum.inductive_blocks {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) :
    ∀ m, m < n →
      (m ∈ J → minPosNotMem I ∣ m) ∧
      (m ∈ I ↔ minPosNotMem I * (m / minPosNotMem I) ∈ I) := by
  set r := minPosNotMem I
  have hr_pos : 0 < r := minPosNotMem_pos I
  have h0I : 0 ∈ I := h.zero_mem_left hn
  have h0J : 0 ∈ J := h.zero_mem_right hn
  have hrangeI : range r ⊆ I := range_minPosNotMem_subset h0I
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmn
    set q := m / r
    set s := m % r
    have hs_lt : s < r := Nat.mod_lt m hr_pos
    have hm_eq : r * q + s = m := Nat.div_add_mod m r
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · have hmq : r * q = m := by omega
      exact ⟨fun _ ↦ ⟨q, hmq.symm⟩, by rw [hmq]⟩
    · have hrq_lt_m : r * q < m := by omega
      have hrq_lt_n : r * q < n := lt_trans hrq_lt_m hmn
      obtain ⟨⟨a₀, b₀⟩, ⟨hab₀, hsum₀⟩, _⟩ := h.1 (r * q) hrq_lt_n
      rw [mem_product] at hab₀
      have hb₀_lt_m : b₀ < m := by omega
      have hb₀_dvd : r ∣ b₀ := (ih b₀ hb₀_lt_m (lt_trans hb₀_lt_m hmn)).1 hab₀.2
      obtain ⟨k₀, hk₀⟩ := hb₀_dvd
      have ha₀_dvd : r ∣ a₀ := by
        have hsub : r * q - r * k₀ = a₀ := by omega
        exact ⟨q - k₀, by rw [Nat.mul_sub, hsub]⟩
      obtain ⟨q₀, hq₀⟩ := ha₀_dvd
      rcases Nat.eq_zero_or_pos b₀ with rfl | hb₀_pos
      · -- Case `b₀ = 0`, so `r * q = a₀ ∈ I`.
        have hrqI : r * q ∈ I := by
          have ha₀_eq : a₀ = r * q := by omega
          exact ha₀_eq ▸ hab₀.1
        have hm_notJ : m ∉ J := by
          intro hmJ
          rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
          · have hms : m = s := by
              rw [hq0, Nat.mul_zero, Nat.zero_add] at hm_eq
              exact hm_eq.symm
            have hmI : m ∈ I := hrangeI (mem_range.mpr (hms ▸ hs_lt))
            have hm_inter : m ∈ I ∩ J := mem_inter.mpr ⟨hmI, hmJ⟩
            rw [h.inter_eq_singleton_zero hn, mem_singleton] at hm_inter
            omega
          · have hr_lt_n : r < n := by
              have : r ≤ r * q := Nat.le_mul_of_pos_right r hq_pos
              omega
            have hrJ : r ∈ J := h.minPosNotMem_mem_right hn hr_lt_n
            have hrsI : r - s ∈ I := hrangeI (mem_range.mpr (by omega))
            have heq := h.injOn_add
              (show (r * q, r) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) from
                mem_coe.mpr (mem_product.mpr ⟨hrqI, hrJ⟩))
              (show (r - s, m) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) from
                mem_coe.mpr (mem_product.mpr ⟨hrsI, hmJ⟩))
              (by dsimp; omega)
            have hrm : r = m := congrArg Prod.snd heq
            have : r ≤ r * q := Nat.le_mul_of_pos_right r hq_pos
            omega
        refine ⟨fun hmJ ↦ absurd hmJ hm_notJ, ⟨fun _ ↦ hrqI, fun _ ↦ ?_⟩⟩
        -- Show `m ∈ I` from `r * q ∈ I` and `m ∉ J`.
        obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, _⟩ := h.1 m hmn
        rw [mem_product] at hab
        rcases Nat.eq_zero_or_pos b with rfl | hb_pos
        · have ham : a = m := by omega
          exact ham ▸ hab.1
        · exfalso
          have hb_ne_m : b ≠ m := fun hbm ↦ hm_notJ (hbm ▸ hab.2)
          have hb_lt_m : b < m := by omega
          have ha_lt_m : a < m := by omega
          have hb_dvd : r ∣ b := (ih b hb_lt_m (lt_trans hb_lt_m hmn)).1 hab.2
          obtain ⟨k, hk⟩ := hb_dvd
          have ha_block : r * (a / r) ∈ I :=
            (ih a ha_lt_m (lt_trans ha_lt_m hmn)).2.mp hab.1
          have ha_mod : a % r = s := by
            have hmod := congrArg (· % r) hsum
            dsimp at hmod
            rw [hk, Nat.add_mul_mod_self_left] at hmod
            exact hmod
          have ha_div_eq : r * (a / r) + b = r * q := by
            have := Nat.div_add_mod a r
            omega
          have heq := h.injOn_add
            (show (r * (a / r), b) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) from
              mem_coe.mpr (mem_product.mpr ⟨ha_block, hab.2⟩))
            (show (r * q, 0) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) from
              mem_coe.mpr (mem_product.mpr ⟨hrqI, h0J⟩))
            (by dsimp; omega)
          have hb0 : b = 0 := congrArg Prod.snd heq
          omega
      · -- Case `b₀ > 0`, so `(a₀ + s, b₀)` is the unique representation of `m`.
        have ha₀s_lt_m : a₀ + s < m := by omega
        have ha₀s_div : (a₀ + s) / r = q₀ := by
          rw [hq₀, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt hs_lt, add_zero]
        have ha₀sI : a₀ + s ∈ I := by
          have hiff := (ih (a₀ + s) ha₀s_lt_m (lt_trans ha₀s_lt_m hmn)).2
          rw [ha₀s_div, ← hq₀] at hiff
          exact hiff.mpr hab₀.1
        have hmem_pair : (a₀ + s, b₀) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) :=
          mem_coe.mpr (mem_product.mpr ⟨ha₀sI, hab₀.2⟩)
        have hm_notJ : m ∉ J := by
          intro hmJ
          have heq := h.injOn_add hmem_pair
            (show (0, m) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) from
              mem_coe.mpr (mem_product.mpr ⟨h0I, hmJ⟩))
            (by dsimp; omega)
          have : b₀ = m := congrArg Prod.snd heq
          omega
        have hm_notI : m ∉ I := by
          intro hmI
          have heq := h.injOn_add hmem_pair
            (show (m, 0) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) from
              mem_coe.mpr (mem_product.mpr ⟨hmI, h0J⟩))
            (by dsimp; omega)
          have : b₀ = 0 := congrArg Prod.snd heq
          omega
        have hrq_notI : r * q ∉ I := by
          intro hrqI
          have heq := h.injOn_add
            (show (a₀, b₀) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) from
              mem_coe.mpr (mem_product.mpr hab₀))
            (show (r * q, 0) ∈ (↑(I ×ˢ J) : Set (ℕ × ℕ)) from
              mem_coe.mpr (mem_product.mpr ⟨hrqI, h0J⟩))
            (by dsimp; omega)
          have : b₀ = 0 := congrArg Prod.snd heq
          omega
        exact ⟨fun hmJ ↦ absurd hmJ hm_notJ, ⟨fun hmI ↦ absurd hmI hm_notI,
          fun hrqI ↦ absurd hrqI hrq_notI⟩⟩

/-- De Bruijn's divisibility of the right factor: every element of `J` is a multiple of
`minPosNotMem I`. -/
theorem IsRangeAddDirectSum.minPosNotMem_dvd_of_mem_right {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) {b : ℕ} (hb : b ∈ J) :
    minPosNotMem I ∣ b :=
  (h.inductive_blocks hn b (h.lt_of_mem_right hn hb)).1 hb

/-- De Bruijn's interval divisibility: `minPosNotMem I` divides `n`. -/
theorem IsRangeAddDirectSum.minPosNotMem_dvd {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) : minPosNotMem I ∣ n := by
  set r := minPosNotMem I
  have hr_pos : 0 < r := minPosNotMem_pos I
  have hr_le : r ≤ n := h.minPosNotMem_le hn
  set q := n / r
  set s := n % r
  have hs_lt : s < r := Nat.mod_lt n hr_pos
  have hn_eq : r * q + s = n := Nat.div_add_mod n r
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · exact ⟨q, by omega⟩
  · exfalso
    have hrq_lt_n : r * q < n := by omega
    obtain ⟨⟨a₀, b₀⟩, ⟨hab₀, hsum₀⟩, _⟩ := h.1 (r * q) hrq_lt_n
    rw [mem_product] at hab₀
    rcases Nat.eq_zero_or_pos b₀ with rfl | hb₀_pos
    · have hrqI : r * q ∈ I := by
        have ha₀_eq : a₀ = r * q := by omega
        exact ha₀_eq ▸ hab₀.1
      have hq_pos : 0 < q := Nat.div_pos hr_le hr_pos
      have hr_lt_n : r < n := by
        have : r ≤ r * q := Nat.le_mul_of_pos_right r hq_pos
        omega
      have hrJ : r ∈ J := h.minPosNotMem_mem_right hn hr_lt_n
      have hsum_lt : r * q + r < n := h.2 (r * q) hrqI r hrJ
      omega
    · have hb₀_dvd : r ∣ b₀ := h.minPosNotMem_dvd_of_mem_right hn hab₀.2
      obtain ⟨k₀, hk₀⟩ := hb₀_dvd
      have ha₀_dvd : r ∣ a₀ := by
        have hsub : r * q - r * k₀ = a₀ := by omega
        exact ⟨q - k₀, by rw [Nat.mul_sub, hsub]⟩
      obtain ⟨q₀, hq₀⟩ := ha₀_dvd
      have ha₀s_lt_n : a₀ + s < n := by omega
      have ha₀s_div : (a₀ + s) / r = q₀ := by
        rw [hq₀, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt hs_lt, add_zero]
      have ha₀sI : a₀ + s ∈ I := by
        have hiff := (h.inductive_blocks hn (a₀ + s) ha₀s_lt_n).2
        rw [ha₀s_div, ← hq₀] at hiff
        exact hiff.mpr hab₀.1
      have hsum_lt : (a₀ + s) + b₀ < n := h.2 (a₀ + s) ha₀sI b₀ hab₀.2
      omega

/-- De Bruijn's block invariance: for every `q` and every `s < minPosNotMem I`,
`minPosNotMem I * q + s ∈ I ↔ minPosNotMem I * q ∈ I`. -/
theorem IsRangeAddDirectSum.mul_add_mem_left_iff {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) (q : ℕ) {s : ℕ} (hs : s < minPosNotMem I) :
    minPosNotMem I * q + s ∈ I ↔ minPosNotMem I * q ∈ I := by
  set r := minPosNotMem I
  have hr_pos : 0 < r := minPosNotMem_pos I
  obtain ⟨k, hk⟩ := h.minPosNotMem_dvd hn
  change n = r * k at hk
  by_cases hqk : q < k
  · have hlt_n : r * q + s < n := by
      have h1 : r * (q + 1) ≤ r * k := Nat.mul_le_mul_left r hqk
      have h2 : r * q + s < r * (q + 1) := by rw [Nat.mul_add, mul_one]; omega
      omega
    have hdiv : (r * q + s) / r = q := by
      rw [Nat.mul_add_div hr_pos, Nat.div_eq_of_lt hs, add_zero]
    have hiff := (h.inductive_blocks hn (r * q + s) hlt_n).2
    rwa [hdiv] at hiff
  · have hge : n ≤ r * q := by
      have : r * k ≤ r * q := Nat.mul_le_mul_left r (Nat.le_of_not_lt hqk)
      omega
    have h1 : r * q + s ∉ I := fun hmem ↦ by
      have := h.lt_of_mem_left hn hmem
      omega
    have h2 : r * q ∉ I := fun hmem ↦ by
      have := h.lt_of_mem_left hn hmem
      omega
    exact ⟨fun hm ↦ absurd hm h1, fun hm ↦ absurd hm h2⟩

/-- Whenever `minPosNotMem I * q ∈ I`, the entire block `minPosNotMem I * q + s` (`s < r`) stays
strictly below `n`. -/
theorem IsRangeAddDirectSum.mul_add_lt_of_mul_mem_left {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) {q s : ℕ}
    (hq : minPosNotMem I * q ∈ I) (hs : s < minPosNotMem I) :
    minPosNotMem I * q + s < n :=
  h.lt_of_mem_left hn ((h.mul_add_mem_left_iff hn q hs).mpr hq)

/-- Quotient reduction in de Bruijn's theorem: dividing out `r = minPosNotMem I` yields an additive
direct-sum decomposition of `Finset.range (n / r)`. -/
theorem IsRangeAddDirectSum.quotient {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) :
    IsRangeAddDirectSum (n / minPosNotMem I)
      ((range (n / minPosNotMem I)).filter (fun q ↦ minPosNotMem I * q ∈ I))
      (J.image (· / minPosNotMem I)) := by
  set r := minPosNotMem I
  set I' := (range (n / r)).filter (fun q ↦ r * q ∈ I)
  set J' := J.image (· / r)
  have hr_pos : 0 < r := minPosNotMem_pos I
  have hmul_div : r * (n / r) = n := Nat.mul_div_cancel' (h.minPosNotMem_dvd hn)
  have hJ'_mul : ∀ b' ∈ J', r * b' ∈ J := by
    intro b' hb'
    obtain ⟨b, hbJ, rfl⟩ := mem_image.mp hb'
    rwa [Nat.mul_div_cancel' (h.minPosNotMem_dvd_of_mem_right hn hbJ)]
  refine ⟨fun x' hx' ↦ ?_, fun a' ha' b' hb' ↦ ?_⟩
  · have hrx'_lt : r * x' < n := by
      rw [← hmul_div]
      exact Nat.mul_lt_mul_of_pos_left hx' hr_pos
    obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, huniq⟩ := h.1 (r * x') hrx'_lt
    rw [mem_product] at hab
    have hb_dvd : r ∣ b := h.minPosNotMem_dvd_of_mem_right hn hab.2
    have hb_eq : r * (b / r) = b := Nat.mul_div_cancel' hb_dvd
    have ha_dvd : r ∣ a := by
      obtain ⟨k, hk⟩ := hb_dvd
      have hsub : r * x' - r * k = a := by omega
      exact ⟨x' - k, by rw [Nat.mul_sub, hsub]⟩
    have ha_eq : r * (a / r) = a := Nat.mul_div_cancel' ha_dvd
    have ha_div_lt : a / r < n / r := by
      have ha_lt : r * (a / r) < r * (n / r) := by
        rw [ha_eq, hmul_div]
        exact h.lt_of_mem_left hn hab.1
      exact Nat.lt_of_mul_lt_mul_left ha_lt
    have ha'_mem : a / r ∈ I' := mem_filter.mpr ⟨mem_range.mpr ha_div_lt, ha_eq.symm ▸ hab.1⟩
    have hb'_mem : b / r ∈ J' := mem_image.mpr ⟨b, hab.2, rfl⟩
    have hsum' : a / r + b / r = x' := by
      apply Nat.eq_of_mul_eq_mul_left hr_pos
      rw [Nat.mul_add, ha_eq, hb_eq, hsum]
    refine ⟨(a / r, b / r), ⟨mem_product.mpr ⟨ha'_mem, hb'_mem⟩, hsum'⟩,
      fun ⟨a₁, b₁⟩ ⟨h₁, hs₁⟩ ↦ ?_⟩
    rw [mem_product] at h₁
    have ha₁I : r * a₁ ∈ I := (mem_filter.mp h₁.1).2
    have hb₁J : r * b₁ ∈ J := hJ'_mul b₁ h₁.2
    have hmul_sum : r * a₁ + r * b₁ = r * x' := by rw [← Nat.mul_add, hs₁]
    have heq := huniq (r * a₁, r * b₁) ⟨mem_product.mpr ⟨ha₁I, hb₁J⟩, hmul_sum⟩
    have hfst : r * a₁ = a := congrArg Prod.fst heq
    have hsnd : r * b₁ = b := congrArg Prod.snd heq
    have ha₁_eq : a₁ = a / r := Nat.eq_of_mul_eq_mul_left hr_pos (hfst.trans ha_eq.symm)
    have hb₁_eq : b₁ = b / r := Nat.eq_of_mul_eq_mul_left hr_pos (hsnd.trans hb_eq.symm)
    exact Prod.ext ha₁_eq hb₁_eq
  · have haI : r * a' ∈ I := (mem_filter.mp ha').2
    have hbJ : r * b' ∈ J := hJ'_mul b' hb'
    have hlt : r * (a' + b') < r * (n / r) := by
      rw [Nat.mul_add, hmul_div]
      exact h.2 (r * a') haI (r * b') hbJ
    exact Nat.lt_of_mul_lt_mul_left hlt

/-- Exact reconstruction of `I` from its quotient `I'` as a union of complete blocks of length
`minPosNotMem I`. -/
theorem IsRangeAddDirectSum.eq_biUnion_quotient_left {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) :
    I = (((range (n / minPosNotMem I)).filter (fun q ↦ minPosNotMem I * q ∈ I)) ×ˢ
      range (minPosNotMem I)).image (fun p ↦ minPosNotMem I * p.1 + p.2) := by
  set r := minPosNotMem I
  have hr_pos : 0 < r := minPosNotMem_pos I
  have hmul_div : r * (n / r) = n := Nat.mul_div_cancel' (h.minPosNotMem_dvd hn)
  ext a
  simp only [mem_image, mem_product, mem_filter, mem_range]
  constructor
  · intro haI
    have ha_lt : a < n := h.lt_of_mem_left hn haI
    have hq_lt : a / r < n / r := by
      apply Nat.lt_of_mul_lt_mul_left (a := r)
      have := Nat.div_add_mod a r
      omega
    have hs_lt : a % r < r := Nat.mod_lt a hr_pos
    have hrqI : r * (a / r) ∈ I := by
      have hiff := h.mul_add_mem_left_iff hn (a / r) hs_lt
      rw [Nat.div_add_mod a r] at hiff
      exact hiff.mp haI
    exact ⟨(a / r, a % r), ⟨⟨hq_lt, hrqI⟩, hs_lt⟩, Nat.div_add_mod a r⟩
  · rintro ⟨⟨q, s⟩, ⟨⟨_, hrqI⟩, hs_lt⟩, rfl⟩
    exact (h.mul_add_mem_left_iff hn q hs_lt).mpr hrqI

/-- Exact reconstruction of `J` from its quotient `J'` by scaling by `minPosNotMem I`. -/
theorem IsRangeAddDirectSum.eq_image_mul_quotient_right {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) :
    J = (J.image (· / minPosNotMem I)).image (minPosNotMem I * ·) := by
  set r := minPosNotMem I
  ext b
  simp only [mem_image]
  constructor
  · intro hbJ
    exact ⟨b / r, ⟨b, hbJ, rfl⟩, Nat.mul_div_cancel' (h.minPosNotMem_dvd_of_mem_right hn hbJ)⟩
  · rintro ⟨_, ⟨b₀, hb₀J, rfl⟩, rfl⟩
    rwa [Nat.mul_div_cancel' (h.minPosNotMem_dvd_of_mem_right hn hb₀J)]

/-- **De Bruijn's Block Decomposition Theorem**: given `0 < n` and `IsRangeAddDirectSum n I J`,
setting `r = minPosNotMem I`, we have:
1. `0 < r` and `r ≤ n`, with `r < n → r ∈ J`;
2. `r` divides every element of `J` and divides `n`;
3. `I` is invariant on every residue block `{r * q, ..., r * q + r - 1}`;
4. the quotient pair `(I', J')` is an additive direct-sum decomposition of `range (n / r)`; and
5. `I` and `J` are exactly reconstructed from `(I', J')` and `r`. -/
theorem IsRangeAddDirectSum.deBruijn {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) :
    let r := minPosNotMem I
    let I' := (range (n / r)).filter (fun q ↦ r * q ∈ I)
    let J' := J.image (· / r)
    0 < r ∧ r ≤ n ∧ (r < n → r ∈ J) ∧ (∀ b ∈ J, r ∣ b) ∧ r ∣ n ∧
      (∀ q s : ℕ, s < r → (r * q + s ∈ I ↔ r * q ∈ I)) ∧
      IsRangeAddDirectSum (n / r) I' J' ∧
      I = (I' ×ˢ range r).image (fun p ↦ r * p.1 + p.2) ∧
      J = J'.image (r * ·) :=
  ⟨minPosNotMem_pos I, h.minPosNotMem_le hn, h.minPosNotMem_mem_right hn,
    fun _ hb ↦ h.minPosNotMem_dvd_of_mem_right hn hb, h.minPosNotMem_dvd hn,
    fun q _ hs ↦ h.mul_add_mem_left_iff hn q hs, h.quotient hn,
    h.eq_biUnion_quotient_left hn, h.eq_image_mul_quotient_right hn⟩

/-- If `0 < n`, `IsRangeAddDirectSum n I J`, and `1 ∈ I`, then `r = minPosNotMem I` satisfies
`2 ≤ r`, `Finset.range r ⊆ I`, and `r ∣ n`. -/
theorem IsRangeAddDirectSum.two_le_minPosNotMem_of_one_mem {n : ℕ} {I J : Finset ℕ}
    (h : IsRangeAddDirectSum n I J) (hn : 0 < n) (h1 : 1 ∈ I) :
    2 ≤ minPosNotMem I ∧ range (minPosNotMem I) ⊆ I ∧ minPosNotMem I ∣ n :=
  ⟨PaperLib.Finset.two_le_minPosNotMem_of_one_mem h1,
    range_minPosNotMem_subset (h.zero_mem_left hn), h.minPosNotMem_dvd hn⟩

/-- Converse block inflation: if `0 < r` and `(I', J')` is an additive direct-sum decomposition of
`Finset.range m`, then inflating each element of `I'` into a length-`r` block and scaling `J'` by
`r` produces an additive direct-sum decomposition of `Finset.range (r * m)`. -/
theorem isRangeAddDirectSum_blockInflate {r m : ℕ} {I' J' : Finset ℕ}
    (hr : 0 < r) (h : IsRangeAddDirectSum m I' J') :
    IsRangeAddDirectSum (r * m)
      ((I' ×ˢ range r).image (fun p ↦ r * p.1 + p.2))
      (J'.image (r * ·)) := by
  set I := (I' ×ˢ range r).image (fun p ↦ r * p.1 + p.2)
  set J := J'.image (r * ·)
  refine ⟨fun x hx ↦ ?_, fun a ha b hb ↦ ?_⟩
  · have hq_lt : x / r < m := by
      apply Nat.lt_of_mul_lt_mul_left (a := r)
      have := Nat.div_add_mod x r
      omega
    have hs_lt : x % r < r := Nat.mod_lt x hr
    obtain ⟨⟨a', b'⟩, ⟨hab', hsum'⟩, huniq'⟩ := h.1 (x / r) hq_lt
    rw [mem_product] at hab'
    have haI : r * a' + x % r ∈ I :=
      mem_image.mpr ⟨(a', x % r), mem_product.mpr ⟨hab'.1, mem_range.mpr hs_lt⟩, rfl⟩
    have hbJ : r * b' ∈ J := mem_image.mpr ⟨b', hab'.2, rfl⟩
    have hsum : (r * a' + x % r) + r * b' = x := by
      have h1 : r * a' + r * b' = r * (x / r) := by rw [← Nat.mul_add, hsum']
      have h2 := Nat.div_add_mod x r
      omega
    refine ⟨(r * a' + x % r, r * b'), ⟨mem_product.mpr ⟨haI, hbJ⟩, hsum⟩,
      fun ⟨a₁, b₁⟩ ⟨h₁, hs₁⟩ ↦ ?_⟩
    rw [mem_product] at h₁
    obtain ⟨⟨q₁, s₁⟩, hqs₁, rfl⟩ := mem_image.mp h₁.1
    rw [mem_product, mem_range] at hqs₁
    obtain ⟨b₁', hb₁', rfl⟩ := mem_image.mp h₁.2
    dsimp at hs₁
    have hsum_eq : r * (q₁ + b₁') + s₁ = x := by rw [Nat.mul_add]; omega
    have hs₁_eq : s₁ = x % r := by
      have hmod := congrArg (· % r) hsum_eq
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqs₁.2] at hmod
      exact hmod
    have hq₁_sum : q₁ + b₁' = x / r := by
      have hdiv := congrArg (· / r) hsum_eq
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hqs₁.2, add_zero] at hdiv
      exact hdiv
    have heq' := huniq' (q₁, b₁') ⟨mem_product.mpr ⟨hqs₁.1, hb₁'⟩, hq₁_sum⟩
    have hq₁_eq : q₁ = a' := congrArg Prod.fst heq'
    have hb₁'_eq : b₁' = b' := congrArg Prod.snd heq'
    subst hq₁_eq; subst hs₁_eq; subst hb₁'_eq
    rfl
  · obtain ⟨⟨q, s⟩, hqs, rfl⟩ := mem_image.mp ha
    rw [mem_product, mem_range] at hqs
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    dsimp
    have hlt : q + b' < m := h.2 q hqs.1 b' hb'
    have hmul : r * (q + b' + 1) ≤ r * m := Nat.mul_le_mul_left r hlt
    have hstep : (r * q + s) + r * b' < r * (q + b' + 1) := by
      rw [Nat.mul_add, Nat.mul_add, mul_one]
      omega
    omega

/-! ### Positive Witnesses and Sharpness Counterexamples -/

/-- Positive mixed-radix witness on `range 6`: `{0, 1} ⊕ {0, 2, 4} = range 6`. -/
theorem isRangeAddDirectSum_six_two :
    IsRangeAddDirectSum 6 {0, 1} {0, 2, 4} := by
  have h := isRangeAddDirectSum_blockInflate (r := 2) (m := 3) (by decide)
    (isRangeAddDirectSum_singleton_zero_left 3)
  have hI : (({0} : Finset ℕ) ×ˢ range 2).image (fun p ↦ 2 * p.1 + p.2) = {0, 1} := by decide
  have hJ : (range 3).image (2 * ·) = {0, 2, 4} := by decide
  rwa [hI, hJ] at h

/-- Minimal positive gap witness: `minPosNotMem ({0, 1} : Finset ℕ) = 2`. -/
theorem minPosNotMem_pair_zero_one : minPosNotMem ({0, 1} : Finset ℕ) = 2 := by
  have h : ({0, 1} : Finset ℕ) = range 2 := by decide
  rw [h]
  exact minPosNotMem_range (by decide)

/-- Positive mixed-radix witness on `range 6`: `{0, 1, 2} ⊕ {0, 3} = range 6`. -/
theorem isRangeAddDirectSum_six_three :
    IsRangeAddDirectSum 6 {0, 1, 2} {0, 3} := by
  have h := isRangeAddDirectSum_blockInflate (r := 3) (m := 2) (by decide)
    (isRangeAddDirectSum_singleton_zero_left 2)
  have hI : (({0} : Finset ℕ) ×ˢ range 3).image (fun p ↦ 3 * p.1 + p.2) = {0, 1, 2} := by decide
  have hJ : (range 2).image (3 * ·) = {0, 3} := by decide
  rwa [hI, hJ] at h

/-- Minimal positive gap witness: `minPosNotMem ({0, 1, 2} : Finset ℕ) = 3`. -/
theorem minPosNotMem_triple_zero_one_two : minPosNotMem ({0, 1, 2} : Finset ℕ) = 3 := by
  have h : ({0, 1, 2} : Finset ℕ) = range 3 := by decide
  rw [h]
  exact minPosNotMem_range (by decide)

/-- Trivial boundary witness on `range 6` with minimal positive gap `1`. -/
theorem isRangeAddDirectSum_six_trivial :
    IsRangeAddDirectSum 6 {0} (range 6) ∧ minPosNotMem ({0} : Finset ℕ) = 1 :=
  ⟨isRangeAddDirectSum_singleton_zero_left 6, minPosNotMem_singleton_zero⟩

/-- Negative sharpness witness: `{0, 1}` and `{0, 1, 2}` fail uniqueness at `1 = 1 + 0 = 0 + 1`. -/
theorem not_isRangeAddDirectSum_nonunique :
    ¬ IsRangeAddDirectSum 4 {0, 1} {0, 1, 2} := by
  intro h
  have heq := h.injOn_add
    (show (1, 0) ∈ (↑(({0, 1} : Finset ℕ) ×ˢ ({0, 1, 2} : Finset ℕ)) : Set (ℕ × ℕ)) by
      rw [mem_coe]; decide)
    (show (0, 1) ∈ (↑(({0, 1} : Finset ℕ) ×ˢ ({0, 1, 2} : Finset ℕ)) : Set (ℕ × ℕ)) by
      rw [mem_coe]; decide)
    (by decide)
  exact absurd (congrArg Prod.fst heq) (by decide)

/-- Negative sharpness witness: `{0, 1}` and `{0, 3}` fail the upper-bound condition at
`1 + 3 = 4`. -/
theorem not_isRangeAddDirectSum_out_of_range :
    ¬ IsRangeAddDirectSum 4 {0, 1} {0, 3} := by
  intro h
  have hlt := h.2 1 (by decide) 3 (by decide)
  omega

/-- Negative sharpness witness: `{1}` and `{0}` fail existence at `0` for `n = 2`. -/
theorem not_isRangeAddDirectSum_missing_zero :
    ¬ IsRangeAddDirectSum 2 {1} {0} := by
  intro h
  have h0 : (0 : ℕ) ∈ ({1} : Finset ℕ) := h.zero_mem_left (by decide)
  exact absurd h0 (by decide)

end PaperLib.Finset
