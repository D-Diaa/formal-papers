module

public import PaperLib.Combinatorics.Additive.FreimanDifference
public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Stability of Dense Sum-Free Subsets of Integer Intervals

This module proves the Deshouillers--Freiman--Sós--Temkin sum-free stability theorem for subsets
of `{1, ..., n}` under standard Lean axioms, combining elementary interval-translation,
reflection, sumset, and difference-set bounds with Freiman's `3k - 4` theorem for integer
difference sets (`PaperLib.Combinatorics.Additive.FreimanDifference`) and the extremal
half-density bound for sum-free sets (`PaperLib.Combinatorics.Additive.SumFree`).

For every sum-free subset `S ⊆ {1, ..., n}`, at least one of the following three structural
alternatives holds:
1. `5 * #S ≤ 2 * n + 5` (equivalently `(#S : ℝ) ≤ (2 / 5) * n + 1`),
2. `S` consists exclusively of odd integers (`∀ x ∈ S, Odd x`), or
3. `S` is nonempty and `#S ≤ min S` (so `S` lies in the upper tail `{#S, ..., n}`).

Moreover, the density constant `2 / 5` is asymptotically sharp: for every `k ≥ 1` and
`n = 5 * k + 3`, the `{2, 3} mod 5` residue set `Finset.modFiveTwoThree n` is sum-free in
`{1, ..., n}`, has size `2 * k + 2 = (2 * n + 4) / 5 > (2 / 5) * n`, contains the even element
`2`, and satisfies `min S = 2 < #S`.

## Main declarations

- `Finset.card_le_or_odd_or_le_min_of_subset_Icc_isSumFree`: Deshouillers--Freiman--Sós--Temkin
  sum-free stability theorem in exact natural-number form (`5 * #S ≤ 2 * n + 5`).
- `Finset.card_le_or_odd_or_forall_le_of_subset_Icc_isSumFree`: quantifier-unfolded variant with
  `S.Nonempty ∧ ∀ x ∈ S, #S ≤ x`.
- `Finset.card_le_two_fifths_add_one_or_odd_or_le_min_of_subset_Icc_isSumFree`: real-valued
  formulation `(#S : ℝ) ≤ (2 : ℝ) / 5 * (n : ℝ) + 1`.
- `Finset.odd_or_le_min_of_subset_Icc_isSumFree_of_gt`: strict-density structural dichotomy above
  `2 * n + 5 < 5 * #S`.
- `Finset.modFiveTwoThree`, `Finset.modFiveTwoThree_def`, `Finset.mem_modFiveTwoThree`,
  `Finset.isSumFree_modFiveTwoThree`, `Finset.card_modFiveTwoThree_five_mul_add_three`,
  `Finset.sharpness_modFiveTwoThree`: the `{2, 3} mod 5` extremal family witnessing sharpness of
  the `2 / 5` density threshold.
-/

public section

open scoped Pointwise

namespace Finset

/-! ### Private interval, sumset, and difference-set helpers -/

private lemma two_mul_notMem_of_mem_isSumFree {S : Finset ℕ} {m : ℕ}
    (hm : m ∈ S) (hS : Set.IsSumFree (S : Set ℕ)) :
    2 * m ∉ S := by
  intro h2m
  exact hS hm hm (by simpa [two_mul] using h2m)

private lemma card_inter_Icc_le (S : Finset ℕ) (a b : ℕ) :
    #(S ∩ Icc a b) ≤ b + 1 - a := by
  have h : #(S ∩ Icc a b) ≤ #(Icc a b) := card_le_card inter_subset_right
  rwa [Nat.card_Icc] at h

private lemma card_inter_Icc_split (S : Finset ℕ) {a k b : ℕ} (hak : a ≤ k + 1) (hkb : k ≤ b) :
    #(S ∩ Icc a b) = #(S ∩ Icc a k) + #(S ∩ Icc (k + 1) b) := by
  have hpart : S ∩ Icc a b = (S ∩ Icc a k) ∪ (S ∩ Icc (k + 1) b) := by
    ext x
    simp only [mem_inter, mem_union, mem_Icc]
    constructor
    · rintro ⟨hxS, h1, h2⟩
      by_cases hxk : x ≤ k
      · exact Or.inl ⟨hxS, h1, hxk⟩
      · exact Or.inr ⟨hxS, by omega, h2⟩
    · rintro (⟨hxS, h1, h2⟩ | ⟨hxS, h1, h2⟩)
      · exact ⟨hxS, h1, by omega⟩
      · exact ⟨hxS, by omega, h2⟩
  have hdisj : Disjoint (S ∩ Icc a k) (S ∩ Icc (k + 1) b) := by
    refine disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    have := (mem_Icc.mp (mem_inter.mp hx1).2).2
    have := (mem_Icc.mp (mem_inter.mp hx2).2).1
    omega
  rw [hpart, card_union_of_disjoint hdisj]

private lemma inter_Icc_eq_inter_Icc_add_one {S : Finset ℕ} {a b : ℕ} (ha : a ∉ S) :
    S ∩ Icc a b = S ∩ Icc (a + 1) b := by
  ext x
  simp only [mem_inter, mem_Icc]
  refine ⟨fun ⟨hxS, h1, h2⟩ ↦ ⟨hxS, ?_, h2⟩, fun ⟨hxS, h1, h2⟩ ↦ ⟨hxS, by omega, h2⟩⟩
  have hne : x ≠ a := fun h ↦ ha (h ▸ hxS)
  omega

private lemma card_inter_Icc_add_shift_le {S : Finset ℕ} {m : ℕ}
    (hm : m ∈ S) (hS : Set.IsSumFree (S : Set ℕ)) (a b : ℕ) :
    #(S ∩ Icc a b) + #(S ∩ Icc (a + m) (b + m)) ≤ b + 1 - a := by
  set U := S ∩ Icc a b
  set V := S ∩ Icc (a + m) (b + m)
  set T := V.image (· - m)
  have hT_sub : T ⊆ Icc a b := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_inter.mp hx).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hT_card : #T = #V := by
    refine card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h ↦ ?_
    have := (mem_Icc.mp (mem_inter.mp hx₁).2).1
    have := (mem_Icc.mp (mem_inter.mp hx₂).2).1
    omega
  have hdisj : Disjoint U T := by
    refine disjoint_right.mpr fun y hyT hyU ↦ ?_
    obtain ⟨x, hxV, rfl⟩ := mem_image.mp hyT
    obtain ⟨hxS, hxI⟩ := mem_inter.mp hxV
    have hyS : x - m ∈ S := (mem_inter.mp hyU).1
    have hm_le : m ≤ x := le_trans (Nat.le_add_left m a) (mem_Icc.mp hxI).1
    have hsum : (x - m) + m = x := Nat.sub_add_cancel hm_le
    exact hS hyS hm (by simpa only [hsum, mem_coe] using hxS)
  have hle : #(U ∪ T) ≤ #(Icc a b) :=
    card_le_card (union_subset inter_subset_right hT_sub)
  rw [card_union_of_disjoint hdisj, hT_card, Nat.card_Icc] at hle
  exact hle

private lemma card_inter_Icc_add_reflect_le {S : Finset ℕ} {M : ℕ}
    (hM : M ∈ S) (hS : Set.IsSumFree (S : Set ℕ)) {a b c d : ℕ}
    (hbd : d ≤ M) (hlo : a ≤ M - d) (hhi : M - c ≤ b) :
    #(S ∩ Icc a b) + #(S ∩ Icc c d) ≤ b + 1 - a := by
  set U := S ∩ Icc a b
  set V := S ∩ Icc c d
  set T := V.image (M - ·)
  have hT_sub : T ⊆ Icc a b := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_inter.mp hx).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hT_card : #T = #V := by
    refine card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h ↦ ?_
    have := (mem_Icc.mp (mem_inter.mp hx₁).2).2
    have := (mem_Icc.mp (mem_inter.mp hx₂).2).2
    omega
  have hdisj : Disjoint U T := by
    refine disjoint_right.mpr fun y hyT hyU ↦ ?_
    obtain ⟨x, hxV, rfl⟩ := mem_image.mp hyT
    obtain ⟨hxS, hxI⟩ := mem_inter.mp hxV
    have hyS : M - x ∈ S := (mem_inter.mp hyU).1
    have hx_le : x ≤ M := le_trans (mem_Icc.mp hxI).2 hbd
    have hsum : (M - x) + x = M := Nat.sub_add_cancel hx_le
    exact hS hyS hxS (by simpa only [hsum, mem_coe] using hM)
  have hle : #(U ∪ T) ≤ #(Icc a b) :=
    card_le_card (union_subset inter_subset_right hT_sub)
  rw [card_union_of_disjoint hdisj, hT_card, Nat.card_Icc] at hle
  exact hle

private lemma two_mul_card_le_card_add_add_one {X : Finset ℕ} (hX : X.Nonempty) :
    2 * #X ≤ #(X + X) + 1 := by
  set x₀ := X.min' hX
  set x₁ := X.max' hX
  set S₁ := X.image (x₀ + ·)
  set S₂ := X.image (· + x₁)
  have hS₁_sub : S₁ ⊆ X + X := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact add_mem_add (min'_mem X hX) hx
  have hS₂_sub : S₂ ⊆ X + X := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact add_mem_add hx (max'_mem X hX)
  have hS₁_card : #S₁ = #X := card_image_of_injective X fun _ _ h ↦ by omega
  have hS₂_card : #S₂ = #X := card_image_of_injective X fun _ _ h ↦ by omega
  have hinter : S₁ ∩ S₂ = {x₀ + x₁} := by
    ext z
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hz₁, hz₂⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz₁
      obtain ⟨v, hv, huv⟩ := mem_image.mp hz₂
      have := le_max' X u hu
      have := min'_le X v hv
      omega
    · rintro rfl
      exact ⟨mem_image_of_mem _ (max'_mem X hX), mem_image_of_mem _ (min'_mem X hX)⟩
  have hcard_union : #(S₁ ∪ S₂) + 1 = 2 * #X := by
    have h := card_union_add_card_inter S₁ S₂
    rw [hS₁_card, hS₂_card, hinter, card_singleton] at h
    omega
  have hle : #(S₁ ∪ S₂) ≤ #(X + X) := card_le_card (union_subset hS₁_sub hS₂_sub)
  omega

private lemma two_mul_card_add_card_le_of_sumset_subset_Icc {S X Y : Finset ℕ} {L U : ℕ}
    (hS : Set.IsSumFree (S : Set ℕ)) (hXne : X.Nonempty)
    (hXS : X ⊆ S) (hYS : Y ⊆ S)
    (hXX : ∀ x ∈ X, ∀ y ∈ X, L ≤ x + y ∧ x + y ≤ U)
    (hY : Y ⊆ Icc L U) :
    2 * #X + #Y ≤ U + 2 - L := by
  obtain ⟨x₀, hx₀⟩ := hXne
  have hLU : L ≤ U := by
    have ⟨h1, h2⟩ := hXX x₀ hx₀ x₀ hx₀
    omega
  have hXX_sub : X + X ⊆ Icc L U := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    exact mem_Icc.mpr (hXX x hx y hy)
  have hdisj : Disjoint (X + X) Y := by
    refine disjoint_left.mpr fun z hzXX hzY ↦ ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hzXX
    exact hS (hXS hx) (hXS hy) (hYS hzY)
  have h2X := two_mul_card_le_card_add_add_one ⟨x₀, hx₀⟩
  have hunion : #((X + X) ∪ Y) ≤ #(Icc L U) := card_le_card (union_subset hXX_sub hY)
  rw [card_union_of_disjoint hdisj, Nat.card_Icc] at hunion
  omega

private lemma card_add_card_add_card_le_of_diff_subset_Icc {S X Y Z : Finset ℕ} {L U : ℕ}
    (hS : Set.IsSumFree (S : Set ℕ)) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hXS : X ⊆ S) (hYS : Y ⊆ S) (hZS : Z ⊆ S)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, y ≤ x ∧ L ≤ x - y ∧ x - y ≤ U)
    (hZ : Z ⊆ Icc L U) :
    #X + #Y + #Z ≤ U + 2 - L := by
  set x₀ := X.min' hXne
  set y₀ := Y.min' hYne
  have hx₀ : x₀ ∈ X := min'_mem X hXne
  have hy₀ : y₀ ∈ Y := min'_mem Y hYne
  have hLU : L ≤ U := by
    have ⟨_, h1, h2⟩ := hXY x₀ hx₀ y₀ hy₀
    omega
  set D := (X ×ˢ Y).image fun p ↦ p.1 - p.2
  have hD_sub : D ⊆ Icc L U := by
    intro z hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hz
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have ⟨_, h1, h2⟩ := hXY x hx y hy
    exact mem_Icc.mpr ⟨h1, h2⟩
  have hdisj : Disjoint D Z := by
    refine disjoint_left.mpr fun z hzD hzZ ↦ ?_
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hzD
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hyx : y ≤ x := (hXY x hx y hy).1
    have hsum : (x - y) + y = x := Nat.sub_add_cancel hyx
    exact hS (hZS hzZ) (hYS hy) (by simpa only [hsum, mem_coe] using hXS hx)
  set D₁ := X.image (· - y₀)
  set D₂ := Y.image (x₀ - ·)
  have hD₁_sub : D₁ ⊆ D := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨(x, y₀), mem_product.mpr ⟨hx, hy₀⟩, rfl⟩
  have hD₂_sub : D₂ ⊆ D := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨(x₀, y), mem_product.mpr ⟨hx₀, hy⟩, rfl⟩
  have hD₁_card : #D₁ = #X := by
    refine card_image_of_injOn fun u hu v hv h ↦ ?_
    have := (hXY u hu y₀ hy₀).1
    have := (hXY v hv y₀ hy₀).1
    omega
  have hD₂_card : #D₂ = #Y := by
    refine card_image_of_injOn fun u hu v hv h ↦ ?_
    have := (hXY x₀ hx₀ u hu).1
    have := (hXY x₀ hx₀ v hv).1
    omega
  have hinter : D₁ ∩ D₂ = {x₀ - y₀} := by
    ext z
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hz₁, hz₂⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz₁
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hz₂
      have := min'_le X x hx
      have := min'_le Y y hy
      have := (hXY x hx y₀ hy₀).1
      have := (hXY x₀ hx₀ y hy).1
      omega
    · rintro rfl
      exact ⟨mem_image_of_mem _ hx₀, mem_image_of_mem _ hy₀⟩
  have hcard_D : #X + #Y ≤ #D + 1 := by
    have h := card_union_add_card_inter D₁ D₂
    rw [hD₁_card, hD₂_card, hinter, card_singleton] at h
    have hle : #(D₁ ∪ D₂) ≤ #D := card_le_card (union_subset hD₁_sub hD₂_sub)
    omega
  have hunion : #(D ∪ Z) ≤ #(Icc L U) := card_le_card (union_subset hD_sub hZ)
  rw [card_union_of_disjoint hdisj, Nat.card_Icc] at hunion
  omega

/-! ### Five-regime analysis on `[m, M]` -/

private lemma dfst_regime_one {S : Finset ℕ} {m M : ℕ}
    (hSmM : S ⊆ Icc m M) (h1 : M < 2 * m) :
    #S ≤ m := by
  have hle : #S ≤ #(Icc m M) := card_le_card hSmM
  rw [Nat.card_Icc] at hle
  omega

private lemma dfst_regime_two {S : Finset ℕ} {m M : ℕ}
    (hm : m ∈ S) (hSmM : S ⊆ Icc m M) (hS : Set.IsSumFree (S : Set ℕ))
    (hm_pos : 1 ≤ m) (hlo : 2 * m ≤ M) (hhi : M < 3 * m) :
    #S ≤ m := by
  have hpart : #S = #(S ∩ Icc m (M - m)) + #(S ∩ Icc (M - m + 1) (2 * m - 1)) +
      #(S ∩ Icc (2 * m) M) := by
    conv_lhs => rw [← inter_eq_left.mpr hSmM]
    rw [card_inter_Icc_split S (k := 2 * m - 1) (by omega) (by omega),
      card_inter_Icc_split S (k := M - m) (by omega) (by omega),
      show 2 * m - 1 + 1 = 2 * m by omega]
  have hshift : #(S ∩ Icc m (M - m)) + #(S ∩ Icc (2 * m) M) ≤ M - m + 1 - m := by
    simpa only [show m + m = 2 * m by omega, show M - m + m = M by omega] using
      card_inter_Icc_add_shift_le hm hS m (M - m)
  have hmid := card_inter_Icc_le S (M - m + 1) (2 * m - 1)
  omega

private lemma dfst_regime_three {S : Finset ℕ} {m M : ℕ}
    (hm : m ∈ S) (hM : M ∈ S) (hSmM : S ⊆ Icc m M) (hS : Set.IsSumFree (S : Set ℕ))
    (hm_pos : 1 ≤ m) (hlo : 3 * m ≤ M) (hhi : M < 4 * m) :
    5 * #S ≤ 2 * M + 5 := by
  set f := M / 2
  have hpart : #S = #(S ∩ Icc m f) + #(S ∩ Icc (f + 1) (2 * m - 1)) + #(S ∩ Icc (2 * m) M) := by
    conv_lhs => rw [← inter_eq_left.mpr hSmM]
    rw [card_inter_Icc_split S (k := 2 * m - 1) (by omega) (by omega),
      card_inter_Icc_split S (k := f) (by omega) (by omega),
      show 2 * m - 1 + 1 = 2 * m by omega]
  have hm_S1 : m ∈ S ∩ Icc m f := mem_inter.mpr ⟨hm, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  -- (a) `2 * k₁ + k₃ ≤ M + 2 - 2 * m`
  have ha : 2 * #(S ∩ Icc m f) + #(S ∩ Icc (2 * m) M) ≤ M + 2 - 2 * m := by
    refine two_mul_card_add_card_le_of_sumset_subset_Icc hS ⟨m, hm_S1⟩
      inter_subset_left inter_subset_left (fun x hx y hy ↦ ?_) inter_subset_right
    have ⟨hx1, hx2⟩ := mem_Icc.mp (mem_inter.mp hx).2
    have ⟨hy1, hy2⟩ := mem_Icc.mp (mem_inter.mp hy).2
    omega
  -- (b) `k₂ + k₃ ≤ m`
  have hb : #(S ∩ Icc (f + 1) (2 * m - 1)) + #(S ∩ Icc (2 * m) M) ≤ m := by
    have hsplit_23 : #(S ∩ Icc (f + 1) M) =
        #(S ∩ Icc (f + 1) (2 * m - 1)) + #(S ∩ Icc (2 * m) M) := by
      rw [card_inter_Icc_split S (k := 2 * m - 1) (by omega) (by omega),
        show 2 * m - 1 + 1 = 2 * m by omega]
    have hsplit_U : #(S ∩ Icc (f + 1) M) =
        #(S ∩ Icc (f + 1) (M - m)) + #(S ∩ Icc (M - m + 1) (f + m)) +
          #(S ∩ Icc (f + 1 + m) (M - m + m)) := by
      rw [card_inter_Icc_split S (k := f + m) (by omega) (by omega),
        card_inter_Icc_split S (k := M - m) (by omega) (by omega),
        show f + m + 1 = f + 1 + m by omega, show M - m + m = M by omega]
    have hshiftU := card_inter_Icc_add_shift_le hm hS (f + 1) (M - m)
    have hmidU := card_inter_Icc_le S (M - m + 1) (f + m)
    omega
  -- (c) `k₁ + k₂ ≤ f + 1 - m`
  have hc : #(S ∩ Icc m f) + #(S ∩ Icc (f + 1) (2 * m - 1)) ≤ f + 1 - m :=
    card_inter_Icc_add_reflect_le hM hS (by omega) (by omega) (by omega)
  -- (d) `k₂ ≤ 2 * m - 1 - f`
  have hd := card_inter_Icc_le S (f + 1) (2 * m - 1)
  omega

private lemma dfst_regime_four {S : Finset ℕ} {m M : ℕ}
    (hm : m ∈ S) (hM : M ∈ S) (hSmM : S ⊆ Icc m M) (hS : Set.IsSumFree (S : Set ℕ))
    (hm_pos : 1 ≤ m) (hlo : 4 * m ≤ M) (hhi : M < 5 * m) :
    5 * #S ≤ 2 * M + 5 := by
  set r := M - 4 * m
  have hM_eq : M = 4 * m + r := by omega
  have hr_lt : r < m := by omega
  have h2m_notMem : 2 * m ∉ S := two_mul_notMem_of_mem_isSumFree hm hS
  have hpart : #S =
      #(S ∩ Icc m (m + r)) + #(S ∩ Icc (m + r + 1) (2 * m - 1)) +
      #(S ∩ Icc (2 * m) (2 * m + r)) + #(S ∩ Icc (2 * m + r + 1) (3 * m - 1)) +
      #(S ∩ Icc (3 * m) (3 * m + r)) + #(S ∩ Icc (3 * m + r + 1) (4 * m - 1)) +
      #(S ∩ Icc (4 * m) (4 * m + r)) := by
    conv_lhs => rw [← inter_eq_left.mpr hSmM, hM_eq]
    rw [card_inter_Icc_split S (k := 4 * m - 1) (by omega) (by omega),
      card_inter_Icc_split S (k := 3 * m + r) (by omega) (by omega),
      card_inter_Icc_split S (k := 3 * m - 1) (by omega) (by omega),
      card_inter_Icc_split S (k := 2 * m + r) (by omega) (by omega),
      card_inter_Icc_split S (k := 2 * m - 1) (by omega) (by omega),
      card_inter_Icc_split S (k := m + r) (by omega) (by omega),
      show 2 * m - 1 + 1 = 2 * m by omega, show 3 * m - 1 + 1 = 3 * m by omega,
      show 4 * m - 1 + 1 = 4 * m by omega]
  have hmA₁ : m ∈ S ∩ Icc m (m + r) := mem_inter.mpr ⟨hm, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  by_cases hC₁ : (S ∩ Icc (m + r + 1) (2 * m - 1)).Nonempty
  · -- Case `c₁ ≥ 1`: combine the 6 linear inequalities on `(a₁, a₂, a₃, a₄, c₁, c₂, c₃)`.
    obtain ⟨y₀, hy₀⟩ := hC₁
    have hy₀I := mem_Icc.mp (mem_inter.mp hy₀).2
    have hshift12 : #(S ∩ Icc m (m + r)) + #(S ∩ Icc (2 * m) (2 * m + r)) ≤ r + 1 := by
      have h := card_inter_Icc_add_shift_le hm hS m (m + r)
      rw [show m + m = 2 * m by omega, show m + r + m = 2 * m + r by omega] at h
      omega
    have hshift34 : #(S ∩ Icc (3 * m) (3 * m + r)) + #(S ∩ Icc (4 * m) (4 * m + r)) ≤ r + 1 := by
      have h := card_inter_Icc_add_shift_le hm hS (3 * m) (3 * m + r)
      rw [show 3 * m + m = 4 * m by omega, show 3 * m + r + m = 4 * m + r by omega] at h
      omega
    have hshiftC23 :
        #(S ∩ Icc (2 * m + r + 1) (3 * m - 1)) + #(S ∩ Icc (3 * m + r + 1) (4 * m - 1)) ≤
          m - 1 - r := by
      have h := card_inter_Icc_add_shift_le hm hS (2 * m + r + 1) (3 * m - 1)
      rw [show 2 * m + r + 1 + m = 3 * m + r + 1 by omega,
        show 3 * m - 1 + m = 4 * m - 1 by omega] at h
      omega
    -- (b) Sumset of `S ∩ [m, 2m - 1]` inside `[2m, 4m - 1]`.
    have hb : 2 * (#(S ∩ Icc m (m + r)) + #(S ∩ Icc (m + r + 1) (2 * m - 1))) +
        (#(S ∩ Icc (2 * m) (2 * m + r)) + #(S ∩ Icc (2 * m + r + 1) (3 * m - 1)) +
          #(S ∩ Icc (3 * m) (3 * m + r)) + #(S ∩ Icc (3 * m + r + 1) (4 * m - 1))) ≤
        2 * m + 1 := by
      have hm_S1 : m ∈ S ∩ Icc m (2 * m - 1) :=
        mem_inter.mpr ⟨hm, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      have hsum := two_mul_card_add_card_le_of_sumset_subset_Icc hS ⟨m, hm_S1⟩
        inter_subset_left (Y := S ∩ Icc (2 * m) (4 * m - 1)) inter_subset_left
        (fun x hx y hy ↦ by
          have ⟨hx1, hx2⟩ := mem_Icc.mp (mem_inter.mp hx).2
          have ⟨hy1, hy2⟩ := mem_Icc.mp (mem_inter.mp hy).2
          omega)
        inter_subset_right
      have hsplit_X : #(S ∩ Icc m (2 * m - 1)) =
          #(S ∩ Icc m (m + r)) + #(S ∩ Icc (m + r + 1) (2 * m - 1)) :=
        card_inter_Icc_split S (k := m + r) (by omega) (by omega)
      have hsplit_Y : #(S ∩ Icc (2 * m) (4 * m - 1)) =
          #(S ∩ Icc (2 * m) (2 * m + r)) + #(S ∩ Icc (2 * m + r + 1) (3 * m - 1)) +
          #(S ∩ Icc (3 * m) (3 * m + r)) + #(S ∩ Icc (3 * m + r + 1) (4 * m - 1)) := by
        rw [card_inter_Icc_split S (k := 3 * m + r) (by omega) (by omega),
          card_inter_Icc_split S (k := 3 * m - 1) (by omega) (by omega),
          card_inter_Icc_split S (k := 2 * m + r) (by omega) (by omega),
          show 3 * m - 1 + 1 = 3 * m by omega]
      omega
    -- (c) Sumset of `S ∩ C₁` inside `[2m + 2r + 2, 4m - 1]`.
    have hc : 2 * #(S ∩ Icc (m + r + 1) (2 * m - 1)) +
        #(S ∩ Icc (3 * m + r + 1) (4 * m - 1)) ≤ 2 * m - 2 * r - 1 := by
      have hC₃_Icc : S ∩ Icc (3 * m + r + 1) (4 * m - 1) ⊆ Icc (2 * m + 2 * r + 2) (4 * m - 1) := by
        intro x hx
        have ⟨h1, h2⟩ := mem_Icc.mp (mem_inter.mp hx).2
        exact mem_Icc.mpr ⟨by omega, h2⟩
      have hsum := two_mul_card_add_card_le_of_sumset_subset_Icc hS ⟨y₀, hy₀⟩
        inter_subset_left inter_subset_left
        (fun x hx y hy ↦ by
          have ⟨hx1, hx2⟩ := mem_Icc.mp (mem_inter.mp hx).2
          have ⟨hy1, hy2⟩ := mem_Icc.mp (mem_inter.mp hy).2
          omega)
        hC₃_Icc
      omega
    -- (d) Difference set `(S ∩ A₄) - (S ∩ C₁)` inside `[2m + 1, 3m - 1]`.
    have hd : #(S ∩ Icc (4 * m) (4 * m + r)) + #(S ∩ Icc (m + r + 1) (2 * m - 1)) +
        (#(S ∩ Icc (2 * m) (2 * m + r)) + #(S ∩ Icc (2 * m + r + 1) (3 * m - 1))) ≤ m := by
      have hMA₄ : M ∈ S ∩ Icc (4 * m) (4 * m + r) :=
        mem_inter.mpr ⟨hM, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hdiff := card_add_card_add_card_le_of_diff_subset_Icc hS ⟨M, hMA₄⟩ ⟨y₀, hy₀⟩
        inter_subset_left inter_subset_left
        (Z := S ∩ Icc (2 * m + 1) (3 * m - 1)) inter_subset_left
        (fun x hx y hy ↦ by
          have ⟨hx1, hx2⟩ := mem_Icc.mp (mem_inter.mp hx).2
          have ⟨hy1, hy2⟩ := mem_Icc.mp (mem_inter.mp hy).2
          omega)
        inter_subset_right
      have hZ_eq : #(S ∩ Icc (2 * m + 1) (3 * m - 1)) =
          #(S ∩ Icc (2 * m) (2 * m + r)) + #(S ∩ Icc (2 * m + r + 1) (3 * m - 1)) := by
        rw [← inter_Icc_eq_inter_Icc_add_one h2m_notMem,
          card_inter_Icc_split S (k := 2 * m + r) (by omega) (by omega)]
      omega
    omega
  · -- Case `c₁ = 0`: difference set `(S ∩ (C₃ ∪ A₄)) - (S ∩ A₁)` inside `[2m + 1, 3m + r]`.
    have hC₁_zero : #(S ∩ Icc (m + r + 1) (2 * m - 1)) = 0 :=
      card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hC₁)
    have hM_top : M ∈ S ∩ Icc (3 * m + r + 1) (4 * m + r) :=
      mem_inter.mpr ⟨hM, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hdiff := card_add_card_add_card_le_of_diff_subset_Icc hS ⟨M, hM_top⟩ ⟨m, hmA₁⟩
      inter_subset_left inter_subset_left
      (Z := S ∩ Icc (2 * m + 1) (3 * m + r)) inter_subset_left
      (fun x hx y hy ↦ by
        have ⟨hx1, hx2⟩ := mem_Icc.mp (mem_inter.mp hx).2
        have ⟨hy1, hy2⟩ := mem_Icc.mp (mem_inter.mp hy).2
        omega)
      inter_subset_right
    have hX_split : #(S ∩ Icc (3 * m + r + 1) (4 * m + r)) =
        #(S ∩ Icc (3 * m + r + 1) (4 * m - 1)) + #(S ∩ Icc (4 * m) (4 * m + r)) := by
      rw [card_inter_Icc_split S (k := 4 * m - 1) (by omega) (by omega),
        show 4 * m - 1 + 1 = 4 * m by omega]
    have hZ_split : #(S ∩ Icc (2 * m + 1) (3 * m + r)) =
        #(S ∩ Icc (2 * m) (2 * m + r)) + #(S ∩ Icc (2 * m + r + 1) (3 * m - 1)) +
          #(S ∩ Icc (3 * m) (3 * m + r)) := by
      rw [← inter_Icc_eq_inter_Icc_add_one h2m_notMem,
        card_inter_Icc_split S (k := 3 * m - 1) (by omega) (by omega),
        card_inter_Icc_split S (k := 2 * m + r) (by omega) (by omega),
        show 3 * m - 1 + 1 = 3 * m by omega]
    omega

private lemma card_le_div_add_one_of_dvd_sub {S : Finset ℕ} {m M d : ℕ}
    (hSmM : S ⊆ Icc m M) (hdvd : ∀ s ∈ S, d ∣ s - m) :
    #S ≤ (M - m) / d + 1 := by
  set Q := S.image fun s ↦ (s - m) / d
  have hQ_sub : Q ⊆ range ((M - m) / d + 1) := by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
    have ⟨hsm, hsM⟩ := mem_Icc.mp (hSmM hs)
    have hle : (s - m) / d ≤ (M - m) / d := Nat.div_le_div_right (by omega)
    exact mem_range.mpr (by omega)
  have hQ_card : #Q = #S := by
    refine card_image_of_injOn fun s₁ hs₁ s₂ hs₂ h ↦ ?_
    have hm1 : m ≤ s₁ := (mem_Icc.mp (hSmM hs₁)).1
    have hm2 : m ≤ s₂ := (mem_Icc.mp (hSmM hs₂)).1
    have hd1 : d * ((s₁ - m) / d) = s₁ - m := Nat.mul_div_cancel' (hdvd s₁ hs₁)
    have hd2 : d * ((s₂ - m) / d) = s₂ - m := Nat.mul_div_cancel' (hdvd s₂ hs₂)
    have hmul : d * ((s₁ - m) / d) = d * ((s₂ - m) / d) := congrArg (d * ·) h
    omega
  have hle := card_le_card hQ_sub
  rwa [hQ_card, card_range] at hle

private lemma card_le_half_div_two_of_two_dvd_sub_of_exists_even {S : Finset ℕ} {m M : ℕ}
    (hSmM : S ⊆ Icc m M) (hm_pos : 1 ≤ m) (hS : Set.IsSumFree (S : Set ℕ))
    (hdvd : ∀ s ∈ S, 2 ∣ s - m) (heven : ∃ x₀ ∈ S, Even x₀) :
    #S ≤ (M / 2 + 1) / 2 := by
  obtain ⟨x₀, hx₀S, hx₀_even⟩ := heven
  have hx₀_ge : m ≤ x₀ := (mem_Icc.mp (hSmM hx₀S)).1
  have hall_two_dvd : ∀ s ∈ S, 2 ∣ s := by
    intro s hs
    have hsm : m ≤ s := (mem_Icc.mp (hSmM hs)).1
    obtain ⟨u, hu⟩ := hx₀_even
    obtain ⟨v, hv⟩ := hdvd x₀ hx₀S
    obtain ⟨w, hw⟩ := hdvd s hs
    exact ⟨u - v + w, by omega⟩
  set S' := S.image (· / 2)
  have hS'_card : #S' = #S := by
    refine card_image_of_injOn fun s₁ hs₁ s₂ hs₂ h ↦ ?_
    have h1 := Nat.mul_div_cancel' (hall_two_dvd s₁ hs₁)
    have h2 := Nat.mul_div_cancel' (hall_two_dvd s₂ hs₂)
    omega
  have hS'_sub : S' ⊆ Icc 1 (M / 2) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    have ⟨hsm, hsM⟩ := mem_Icc.mp (hSmM hs)
    obtain ⟨k, hk⟩ := hall_two_dvd s hs
    exact mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hsM⟩
  have hS'_sf : Set.IsSumFree (S' : Set ℕ) := by
    intro a' ha' b' hb' hab'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
    obtain ⟨c, hc, hc_eq⟩ := mem_image.mp hab'
    have ha2 := Nat.mul_div_cancel' (hall_two_dvd a ha)
    have hb2 := Nat.mul_div_cancel' (hall_two_dvd b hb)
    have hc2 := Nat.mul_div_cancel' (hall_two_dvd c hc)
    have habc : a + b = c := by omega
    exact hS ha hb (by simpa only [habc, mem_coe] using hc)
  rw [← hS'_card]
  exact card_le_half_of_subset_Icc_isSumFree hS'_sub hS'_sf

private lemma card_sub_self_intCast_add_two_mul_card_le {S : Finset ℕ} {M : ℕ}
    (hne : S.Nonempty) (hS1M : S ⊆ Icc 1 M) (hS : Set.IsSumFree (S : Set ℕ)) :
    #((S.image (Nat.cast : ℕ → ℤ)) - (S.image (Nat.cast : ℕ → ℤ))) + 2 * #S ≤ 2 * M + 1 := by
  set A : Finset ℤ := S.image Nat.cast
  set D := A - A
  set D_pos := D.filter fun z : ℤ ↦ 0 < z
  set D_neg := D.filter fun z : ℤ ↦ z < 0
  obtain ⟨s₀, hs₀⟩ := hne
  have h0D : (0 : ℤ) ∈ D :=
    mem_sub.mpr ⟨(s₀ : ℤ), mem_image_of_mem _ hs₀, (s₀ : ℤ), mem_image_of_mem _ hs₀, sub_self _⟩
  have hpart : D = insert 0 (D_pos ∪ D_neg) := by
    ext z
    simp only [D_pos, D_neg, mem_insert, mem_union, mem_filter]
    constructor
    · intro hz
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · exact Or.inr (Or.inr ⟨hz, hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hz, hgt⟩)
    · rintro (rfl | ⟨hz, _⟩ | ⟨hz, _⟩)
      · exact h0D
      · exact hz
      · exact hz
  have h0_notMem : (0 : ℤ) ∉ D_pos ∪ D_neg := by
    simp only [D_pos, D_neg, mem_union, mem_filter]
    omega
  have hdisj_pn : Disjoint D_pos D_neg := disjoint_left.mpr fun z h1 h2 ↦ by
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hneg_eq : D_neg = D_pos.image Neg.neg := by
    ext z
    simp only [D_pos, D_neg, mem_filter, mem_image]
    constructor
    · rintro ⟨hzD, hz_lt⟩
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_sub.mp hzD
      exact ⟨a₂ - a₁, ⟨sub_mem_sub ha₂ ha₁, by omega⟩, by omega⟩
    · rintro ⟨w, ⟨hwD, hw_pos⟩, rfl⟩
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_sub.mp hwD
      exact ⟨by simpa [neg_sub] using sub_mem_sub ha₂ ha₁, by omega⟩
  have hD_neg_card : #D_neg = #D_pos := by
    rw [hneg_eq]
    exact card_image_of_injective _ neg_injective
  have hD_card : #D = 1 + 2 * #D_pos := by
    rw [hpart, card_insert_of_notMem h0_notMem, card_union_of_disjoint hdisj_pn, hD_neg_card]
    omega
  set P : Finset ℕ := D_pos.image Int.toNat
  have hP_card : #P = #D_pos := by
    refine card_image_of_injOn fun z₁ hz₁ z₂ hz₂ h ↦ ?_
    have h1 : 0 < z₁ := (mem_filter.mp hz₁).2
    have h2 : 0 < z₂ := (mem_filter.mp hz₂).2
    have := Int.toNat_of_nonneg h1.le
    have := Int.toNat_of_nonneg h2.le
    omega
  have hP_sub : P ⊆ Icc 1 M := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    obtain ⟨hzD, hz_pos⟩ := mem_filter.mp hz
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_sub.mp hzD
    obtain ⟨s₁, hs₁, rfl⟩ := mem_image.mp ha₁
    obtain ⟨s₂, hs₂, rfl⟩ := mem_image.mp ha₂
    have ⟨_, hs₁M⟩ := mem_Icc.mp (hS1M hs₁)
    have ⟨hs₂1, _⟩ := mem_Icc.mp (hS1M hs₂)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hdisj_PS : Disjoint P S := by
    refine disjoint_left.mpr fun k hkP hkS ↦ ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hkP
    obtain ⟨hzD, hz_pos⟩ := mem_filter.mp hz
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_sub.mp hzD
    obtain ⟨s₁, hs₁, rfl⟩ := mem_image.mp ha₁
    obtain ⟨s₂, hs₂, rfl⟩ := mem_image.mp ha₂
    have hsum : ((s₁ : ℤ) - (s₂ : ℤ)).toNat + s₂ = s₁ := by omega
    exact hS hkS hs₂ (by simpa only [hsum, mem_coe] using hs₁)
  have hunion : #(P ∪ S) ≤ #(Icc 1 M) := card_le_card (union_subset hP_sub hS1M)
  rw [card_union_of_disjoint hdisj_PS, hP_card, Nat.card_Icc] at hunion
  omega

private lemma dfst_regime_five {S : Finset ℕ}
    (hne : S.Nonempty) (hS1 : ∀ s ∈ S, 1 ≤ s) (hS : Set.IsSumFree (S : Set ℕ))
    (h5 : 5 * S.min' hne ≤ S.max' hne) :
    5 * #S ≤ 2 * S.max' hne + 5 ∨ ∀ x ∈ S, Odd x := by
  set m := S.min' hne
  set M := S.max' hne
  have hm : m ∈ S := min'_mem S hne
  have hm_pos : 1 ≤ m := hS1 m hm
  have hSmM : S ⊆ Icc m M := fun s hs ↦ mem_Icc.mpr ⟨min'_le S s hs, le_max' S s hs⟩
  have hS1M : S ⊆ Icc 1 M := fun s hs ↦ mem_Icc.mpr ⟨hS1 s hs, le_max' S s hs⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hcard_gt, x₀, hx₀S, hx₀_even⟩ := hnot
  -- Step 1: Rule out common divisors `d ≥ 2` of `S - m`.
  have hcop_nat : ∀ d : ℕ, 2 ≤ d → ¬ ∀ s ∈ S, d ∣ s - m := by
    intro d hd hdvd
    by_cases hd3 : 3 ≤ d
    · have hle_d := card_le_div_add_one_of_dvd_sub hSmM hdvd
      have hdiv_le : (M - m) / d ≤ M / 3 :=
        le_trans (Nat.div_le_div_left hd3 (by omega)) (Nat.div_le_div_right (by omega))
      omega
    · have hd2 : d = 2 := by omega
      subst hd2
      have hle2 := card_le_half_div_two_of_two_dvd_sub_of_exists_even hSmM hm_pos hS hdvd
        ⟨x₀, hx₀S, hx₀_even⟩
      omega
  -- Step 2: Embed `S` into `ℤ` and invoke Freiman's `3k - 4` theorem.
  set A : Finset ℤ := S.image Nat.cast
  have hneA : A.Nonempty := hne.image Nat.cast
  have hA_card : #A = #S := card_image_of_injective S Nat.cast_injective
  have hA_min : A.min' hneA = (m : ℤ) := by
    refine le_antisymm (min'_le A (m : ℤ) (mem_image_of_mem _ hm))
      (le_min' A hneA _ fun a ha ↦ ?_)
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
    exact Int.ofNat_le.mpr (min'_le S s hs)
  have hA_max : A.max' hneA = (M : ℤ) := by
    refine le_antisymm (max'_le A hneA _ fun a ha ↦ ?_)
      (le_max' A (M : ℤ) (mem_image_of_mem _ (max'_mem S hne)))
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
    exact Int.ofNat_le.mpr (le_max' S s hs)
  have hcop_int : ∀ d : ℕ, 2 ≤ d → ¬ ∀ a ∈ A, (d : ℤ) ∣ a - A.min' hneA := by
    intro d hd hdvd
    refine hcop_nat d hd fun s hs ↦ ?_
    have hd_int := hdvd (s : ℤ) (mem_image_of_mem _ hs)
    rw [hA_min, ← Int.ofNat_sub (min'_le S s hs)] at hd_int
    exact Int.ofNat_dvd.mp hd_int
  have hdiff_bound : #(A - A) + 2 * #S ≤ 2 * M + 1 :=
    card_sub_self_intCast_add_two_mul_card_le hne hS1M hS
  have hle_3k4 : #(A - A) ≤ 3 * #A - 4 := by
    rw [hA_card]
    omega
  have hfreiman := max_sub_min_le_card_sub_self_sub_card hneA hcop_int hle_3k4
  rw [hA_max, hA_min, hA_card] at hfreiman
  omega

/-! ### Deshouillers--Freiman--Sós--Temkin sum-free stability -/

/-- **Deshouillers--Freiman--Sós--Temkin sum-free stability theorem** (exact natural-number form):
every sum-free subset `S ⊆ {1, ..., n}` satisfies at least one of the three alternatives:
1. `5 * #S ≤ 2 * n + 5`,
2. every element of `S` is odd (`∀ x ∈ S, Odd x`), or
3. `S` is nonempty and `#S ≤ S.min' hne`. -/
theorem card_le_or_odd_or_le_min_of_subset_Icc_isSumFree {n : ℕ} {S : Finset ℕ}
    (hSn : S ⊆ Finset.Icc 1 n) (hS : Set.IsSumFree (S : Set ℕ)) :
    5 * #S ≤ 2 * n + 5 ∨ (∀ x ∈ S, Odd x) ∨ ∃ hne : S.Nonempty, #S ≤ S.min' hne := by
  by_cases hcard1 : #S ≤ 1
  · left; omega
  · have hne : S.Nonempty := card_pos.mp (by omega)
    set m := S.min' hne
    set M := S.max' hne
    have hm : m ∈ S := min'_mem S hne
    have hM : M ∈ S := max'_mem S hne
    have hm_pos : 1 ≤ m := (mem_Icc.mp (hSn hm)).1
    have hM_le_n : M ≤ n := (mem_Icc.mp (hSn hM)).2
    have hSmM : S ⊆ Icc m M := fun s hs ↦ mem_Icc.mpr ⟨min'_le S s hs, le_max' S s hs⟩
    by_cases h1 : M < 2 * m
    · exact Or.inr (Or.inr ⟨hne, dfst_regime_one hSmM h1⟩)
    · by_cases h2 : M < 3 * m
      · exact Or.inr (Or.inr ⟨hne, dfst_regime_two hm hSmM hS hm_pos (by omega) h2⟩)
      · by_cases h3 : M < 4 * m
        · have hbound := dfst_regime_three hm hM hSmM hS hm_pos (by omega) h3
          left; omega
        · by_cases h4 : M < 5 * m
          · have hbound := dfst_regime_four hm hM hSmM hS hm_pos (by omega) h4
            left; omega
          · rcases dfst_regime_five hne (fun s hs ↦ (mem_Icc.mp (hSn hs)).1) hS (by omega) with
              hbound | hodd
            · left; omega
            · exact Or.inr (Or.inl hodd)

/-- Quantifier-unfolded form of the Deshouillers--Freiman--Sós--Temkin sum-free stability theorem:
for every sum-free subset `S ⊆ {1, ..., n}`, either `5 * #S ≤ 2 * n + 5`, every element of `S` is
odd, or `S` is nonempty and every element of `S` is at least `#S`. -/
theorem card_le_or_odd_or_forall_le_of_subset_Icc_isSumFree {n : ℕ} {S : Finset ℕ}
    (hSn : S ⊆ Finset.Icc 1 n) (hS : Set.IsSumFree (S : Set ℕ)) :
    5 * #S ≤ 2 * n + 5 ∨ (∀ x ∈ S, Odd x) ∨ (S.Nonempty ∧ ∀ x ∈ S, #S ≤ x) := by
  rcases card_le_or_odd_or_le_min_of_subset_Icc_isSumFree hSn hS with h | h | ⟨hne, hle⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hne, fun x hx ↦ le_trans hle (min'_le S x hx)⟩)

/-- Real-valued form of the Deshouillers--Freiman--Sós--Temkin sum-free stability theorem: every
sum-free subset `S ⊆ {1, ..., n}` satisfies `(#S : ℝ) ≤ (2 / 5) * n + 1`, consists exclusively of
odd integers, or is nonempty with `#S ≤ S.min' hne`. -/
theorem card_le_two_fifths_add_one_or_odd_or_le_min_of_subset_Icc_isSumFree {n : ℕ} {S : Finset ℕ}
    (hSn : S ⊆ Finset.Icc 1 n) (hS : Set.IsSumFree (S : Set ℕ)) :
    (#S : ℝ) ≤ (2 : ℝ) / 5 * (n : ℝ) + 1 ∨
      (∀ x ∈ S, Odd x) ∨ ∃ hne : S.Nonempty, #S ≤ S.min' hne := by
  rcases card_le_or_odd_or_le_min_of_subset_Icc_isSumFree hSn hS with h | h | h
  · left
    have hcast : ((5 * #S : ℕ) : ℝ) ≤ ((2 * n + 5 : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at hcast
    have h5 : (0 : ℝ) < 5 := by exact_mod_cast (by decide : 0 < 5)
    have h5ne : (5 : ℝ) ≠ 0 := h5.ne'
    have hmul : (5 : ℝ) * ((2 : ℝ) / 5 * (n : ℝ) + 1) = 2 * (n : ℝ) + 5 := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h5ne, mul_one]
    exact le_of_mul_le_mul_left (hmul ▸ hcast) h5
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Structural dichotomy for dense sum-free subsets of `{1, ..., n}`: if `S ⊆ {1, ..., n}` is
sum-free and satisfies `2 * n + 5 < 5 * #S`, then either `S` consists exclusively of odd integers
or `S` is nonempty with `#S ≤ S.min' hne`. -/
theorem odd_or_le_min_of_subset_Icc_isSumFree_of_gt {n : ℕ} {S : Finset ℕ}
    (hSn : S ⊆ Finset.Icc 1 n) (hS : Set.IsSumFree (S : Set ℕ))
    (hcard : 2 * n + 5 < 5 * #S) :
    (∀ x ∈ S, Odd x) ∨ ∃ hne : S.Nonempty, #S ≤ S.min' hne := by
  rcases card_le_or_odd_or_le_min_of_subset_Icc_isSumFree hSn hS with h | h | h
  · omega
  · exact Or.inl h
  · exact Or.inr h

/-! ### Sharpness of the `2 / 5` density threshold: the `{2, 3} mod 5` family -/

/-- The subset `{x ∈ {1, ..., n} | x % 5 = 2 ∨ x % 5 = 3}`, which is sum-free of density
approaching `2 / 5` while containing even integers and small elements. -/
def modFiveTwoThree (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun x ↦ x % 5 = 2 ∨ x % 5 = 3

/-- Definitional unfolding of `Finset.modFiveTwoThree`. -/
theorem modFiveTwoThree_def (n : ℕ) :
    modFiveTwoThree n = (Finset.Icc 1 n).filter fun x ↦ x % 5 = 2 ∨ x % 5 = 3 := by
  rfl

/-- Membership characterization for `Finset.modFiveTwoThree`. -/
@[simp, grind =]
theorem mem_modFiveTwoThree {n x : ℕ} :
    x ∈ modFiveTwoThree n ↔ 1 ≤ x ∧ x ≤ n ∧ (x % 5 = 2 ∨ x % 5 = 3) := by
  rw [modFiveTwoThree_def, mem_filter, mem_Icc, and_assoc]

/-- For every `n : ℕ`, `Finset.modFiveTwoThree n` is a sum-free subset of `ℕ`. -/
theorem isSumFree_modFiveTwoThree (n : ℕ) :
    Set.IsSumFree (modFiveTwoThree n : Set ℕ) := by
  intro a ha b hb hab
  simp only [mem_coe, mem_modFiveTwoThree] at ha hb hab
  omega

/-- Exact cardinality evaluation `#(Finset.modFiveTwoThree (5 * k + 3)) = 2 * k + 2`. -/
theorem card_modFiveTwoThree_five_mul_add_three (k : ℕ) :
    #(modFiveTwoThree (5 * k + 3)) = 2 * k + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    set tail : Finset ℕ := ({5 * k + 7, 5 * k + 8} : Finset ℕ)
    have hsplit : modFiveTwoThree (5 * (k + 1) + 3) = modFiveTwoThree (5 * k + 3) ∪ tail := by
      ext x
      simp only [mem_modFiveTwoThree, tail, mem_union, mem_insert, mem_singleton]
      omega
    have hdisj : Disjoint (modFiveTwoThree (5 * k + 3)) tail := by
      refine disjoint_right.mpr fun x hxt hx ↦ ?_
      simp only [tail, mem_insert, mem_singleton, mem_modFiveTwoThree] at hxt hx
      omega
    have htail_card : #tail = 2 := card_pair (by omega)
    rw [hsplit, card_union_of_disjoint hdisj, ih, htail_card]
    omega

/-- **Sharpness of the `2 / 5` density constant**: for every `k ≥ 1`, setting `n = 5 * k + 3` and
`S = Finset.modFiveTwoThree n` produces a sum-free subset `S ⊆ {1, ..., n}` with
`5 * #S = 2 * n + 4` (so `(2 / 5) * n < #S`), containing an even element (`2 ∈ S`) and satisfying
`S.min' hne < #S`. -/
theorem sharpness_modFiveTwoThree {k : ℕ} (hk : 1 ≤ k) :
    let n := 5 * k + 3
    let S := modFiveTwoThree n
    S ⊆ Finset.Icc 1 n ∧
      Set.IsSumFree (S : Set ℕ) ∧
      (2 : ℝ) / 5 * (n : ℝ) < (#S : ℝ) ∧
      5 * #S = 2 * n + 4 ∧
      (∃ x ∈ S, Even x) ∧
      ∃ hne : S.Nonempty, S.min' hne < #S := by
  intro n S
  have hsub : S ⊆ Finset.Icc 1 n := by
    dsimp only [S]
    rw [modFiveTwoThree_def]
    exact filter_subset _ _
  have hcard : #S = 2 * k + 2 := card_modFiveTwoThree_five_mul_add_three k
  have h5card : 5 * #S = 2 * n + 4 := by omega
  have hreal : (2 : ℝ) / 5 * (n : ℝ) < (#S : ℝ) := by
    have hlt_nat : 2 * n < 5 * #S := by omega
    have hcast : ((2 * n : ℕ) : ℝ) < ((5 * #S : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_nat
    push_cast at hcast
    have h5 : (0 : ℝ) < 5 := by exact_mod_cast (by decide : 0 < 5)
    have h5ne : (5 : ℝ) ≠ 0 := h5.ne'
    have hmul : (5 : ℝ) * ((2 : ℝ) / 5 * (n : ℝ)) = 2 * (n : ℝ) := by
      rw [← mul_assoc, mul_div_cancel₀ _ h5ne]
    exact lt_of_mul_lt_mul_left (hmul ▸ hcast) h5.le
  have h2S : 2 ∈ S := mem_modFiveTwoThree.mpr ⟨by omega, by omega, Or.inl rfl⟩
  have hne : S.Nonempty := ⟨2, h2S⟩
  have hmin_le : S.min' hne ≤ 2 := min'_le S 2 h2S
  refine ⟨hsub, isSumFree_modFiveTwoThree n, hreal, h5card, ⟨2, h2S, ⟨1, rfl⟩⟩, hne, by omega⟩

end Finset
