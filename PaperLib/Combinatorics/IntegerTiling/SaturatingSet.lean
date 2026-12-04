module

public import PaperLib.Combinatorics.IntegerTiling.Cuboid

import PaperLib.Combinatorics.IntegerTiling.ArrayCoord
import Mathlib.Tactic.Linarith

/-!
# Periodic Integer Tilings: Saturating Sets, Geometric Spans, and Enhanced Divisor Exclusion

This module develops localized box counts, pair divisor sets, saturating sets, geometric spans
and bispans, and enhanced divisor exclusion for periodic integer tilings in
$\mathbb{Z}/M\mathbb{Z}$:

1. **Localized boxes and pair divisor sets (`ZMod.restrictedSetBox`, `ZMod.pairDivSetAt`,
   `ZMod.pairDivSet`)**: restriction of $N$-boxes $\mathbb{A}^N[x]$ to masks $A \cap X$,
   complement/union splitting, $\mathrm{Div}_N(A_1, A_2)$, and tiling exclusion
   $\mathrm{Div}(A_1, A_2) \cap \mathrm{Div}(B) \subseteq \{M\}$ for $A_1, A_2 \subseteq A$.
2. **Saturating sets (`ZMod.pairSaturatingSet`, `ZMod.saturatingSet`)**: the $(x, y)$-pair
   and $x$-saturating sets $\mathcal{S}(A, B; x, y)$ and $\mathcal{S}(A, B; x)$, singleton
   collapse on $A$, localized box-inner invariance
   $\langle \mathbb{A}^M|_X[x], \mathbb{B}^M[y] \rangle_M = 1$ for
   $\mathcal{S}(A, B; x, y) \subseteq X$, nonemptiness of $\mathcal{S}(A, B; x, y)$, and the
   totient identity $\mathbb{A}_m^M[x] \mathbb{B}_m^M[y] = \varphi(M / m)$ for
   $\mathcal{S}(A, B; x, y) \subseteq \{a\}$.
3. **Geometric spans and bispans (`ZMod.geomSpan`, `ZMod.geomBispan`)**:
   $\mathrm{Span}(x, x')$ and
   $\mathrm{Bispan}(x, x') = \mathrm{Span}(x, x') \cup \mathrm{Span}(x', x)$, prime-quotient plane
   collapse, $\gcd$-invariance outside $\mathrm{Bispan}(x, x')$, shift containment
   $\mathcal{S}(A, B; x', y) \subseteq \mathcal{S}(A, B; x, y) \cup \mathrm{Bispan}(x, x')$,
   and off-tile localization $\mathcal{S}(A, B; x) \subseteq \mathrm{Bispan}(x, a)$ for
   $x \notin A$.
4. **Enhanced divisor exclusion (`ZMod.IsTiling.enhanced_divisor_exclusion`)**: simultaneous
   vanishing $\mathbb{A}_m^M[x] \mathbb{A}_{m'}^M[x] \mathbb{B}_m^M[y]
   \mathbb{B}_{m'}^M[y] = 0$ for divisors $m, m' \mid M$ with $(m, m') \ne (M, M)$ sharing no
   non-maximal $p$-adic valuation.
5. **Concrete witnesses on `ZMod 6` and `ZMod 12`**: off-tile localization, non-member sharpness,
   nontrivial totient product saturation, and enhanced divisor exclusion witnesses.

## Main declarations

* `ZMod.restrictedSetBox`, `ZMod.restrictedSetBox_add_sdiff`,
  `ZMod.restrictedSetBox_union_of_disjoint`, `ZMod.pairDivSetAt`, `ZMod.pairDivSet`,
  `ZMod.IsTiling.pairDivSet_inter_divSet_subset`: localized boxes and pair divisor exclusion.
* `ZMod.pairSaturatingSet`, `ZMod.saturatingSet`, `ZMod.IsTiling.saturatingSet_mem_eq_singleton`,
  `ZMod.IsTiling.pairSaturatingSet_mem_eq_singleton`,
  `ZMod.IsTiling.boxInner_restrictedSetBox_of_pairSaturatingSet_subset`,
  `ZMod.IsTiling.pairSaturatingSet_nonempty`,
  `ZMod.IsTiling.setBox_mul_eq_totient_of_pairSaturatingSet_subset_singleton`: saturating sets,
  localized box inner products, nonemptiness, and singleton totient products.
* `ZMod.geomSpan`, `ZMod.geomBispan`, `ZMod.geomBispan_eq_union_plane_of_gcd_eq_div_prime`,
  `ZMod.gcd_val_sub_eq_of_notMem_geomBispan`, `ZMod.pairSaturatingSet_subset_union_geomBispan`,
  `ZMod.IsTiling.saturatingSet_subset_geomBispan_of_notMem`,
  `ZMod.IsTiling.pairSaturatingSet_subset_geomBispan_of_notMem`: geometric spans and containment.
* `ZMod.IsTiling.enhanced_divisor_exclusion_not_exists`,
  `ZMod.IsTiling.enhanced_divisor_exclusion`: enhanced divisor exclusion in
  $\mathbb{Z}/M\mathbb{Z}$.
* `ZMod.saturatingSet_and_not_subset_geomBispan_self_zmod_six_witness`,
  `ZMod.pairSaturatingSet_notMem_right_witness_zmod_twelve`,
  `ZMod.setBox_mul_eq_totient_zmod_twelve_witness`,
  `ZMod.enhanced_divisor_exclusion_zmod_twelve_witness`: concrete witnesses.
-/

@[expose] public section

namespace ZMod

/-! ### Localized Box Counts and Localized Divisor Sets -/

section RestrictedBoxAndPairDivSet

variable {M : ℕ}

/-- The $N$-box of $A \subseteq \mathbb{Z}/M\mathbb{Z}$ localized to a mask $X \subseteq
\mathbb{Z}/M\mathbb{Z}$, defined by `setBox N (A ∩ X) x m`. -/
def restrictedSetBox (N : ℕ) (A X : Finset (ZMod M)) (x : ZMod M) (m : ℕ) : ℝ :=
  setBox N (A ∩ X) x m

theorem restrictedSetBox_def (N : ℕ) (A X : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    restrictedSetBox N A X x m = setBox N (A ∩ X) x m := rfl

/-- Functional equality identifying `restrictedSetBox N A X x` with `setBox N (A ∩ X) x`. -/
theorem restrictedSetBox_eq_setBox_inter (N : ℕ) (A X : Finset (ZMod M)) (x : ZMod M) :
    restrictedSetBox N A X x = setBox N (A ∩ X) x := rfl

/-- Every entry of `restrictedSetBox N A X x` is nonnegative. -/
theorem restrictedSetBox_nonneg (N : ℕ) (A X : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    0 ≤ restrictedSetBox N A X x m := setBox_nonneg N (A ∩ X) x m

/-- Localizing `setBox N A x` to $X$ does not increase any entry. -/
theorem restrictedSetBox_le_setBox (N : ℕ) (A X : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    restrictedSetBox N A X x m ≤ setBox N A x m := by
  rw [restrictedSetBox_def, setBox_def, setBox_def, Nat.cast_le]
  exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)

/-- If $A \subseteq X$, then `restrictedSetBox N A X x` equals `setBox N A x`. -/
theorem restrictedSetBox_eq_setBox_of_subset {N : ℕ} {A X : Finset (ZMod M)} (hAX : A ⊆ X)
    (x : ZMod M) : restrictedSetBox N A X x = setBox N A x := by
  rw [restrictedSetBox_eq_setBox_inter, Finset.inter_eq_left.mpr hAX]

@[simp, grind =]
theorem restrictedSetBox_empty_right (N : ℕ) (A : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    restrictedSetBox N A ∅ x m = 0 := by simp [restrictedSetBox_def, setBox_def]

/-- Positivity of `restrictedSetBox N A X x m` characterizes an element $a \in A \cap X$ with
$\gcd(\mathrm{val}(x - a), N) = m$. -/
theorem restrictedSetBox_pos_iff (N : ℕ) (A X : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    0 < restrictedSetBox N A X x m ↔ ∃ a ∈ A ∩ X, Nat.gcd (x - a).val N = m :=
  setBox_pos_iff N (A ∩ X) x m

/-- For $N \ne 0$, the entry sum of `restrictedSetBox N A X x` equals $|A \cap X|$. -/
theorem boxEntrySum_restrictedSetBox (N : ℕ) [NeZero N] (A X : Finset (ZMod M)) (x : ZMod M) :
    boxEntrySum N (restrictedSetBox N A X x) = ((A ∩ X).card : ℝ) := by
  rw [restrictedSetBox_eq_setBox_inter, boxEntrySum_setBox]

/-- Splitting `setBox N A x m` across $X$ and $A \setminus X$. -/
theorem restrictedSetBox_add_setBox_sdiff (N : ℕ) (A X : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    restrictedSetBox N A X x m + setBox N (A \ X) x m = setBox N A x m := by
  rw [restrictedSetBox_def, setBox_def, setBox_def, setBox_def, ← Nat.cast_add]
  congr 1
  have hdisj : Disjoint ((A ∩ X).filter fun a ↦ Nat.gcd (x - a).val N = m)
      ((A \ X).filter fun a ↦ Nat.gcd (x - a).val N = m) :=
    Finset.disjoint_left.mpr fun _ ha₁ ha₂ ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha₂).1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp ha₁).1).2
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union]
  congr 2; ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

/-- Splitting `setBox N A x m` across complementary masks $X$ and `Finset.univ \ X`. -/
theorem restrictedSetBox_add_sdiff [NeZero M] (N : ℕ) (A X : Finset (ZMod M)) (x : ZMod M)
    (m : ℕ) :
    restrictedSetBox N A X x m + restrictedSetBox N A (Finset.univ \ X) x m = setBox N A x m := by
  have hinter : A ∩ (Finset.univ \ X) = A \ X := by
    ext a; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [restrictedSetBox_def N A (Finset.univ \ X), hinter]
  exact restrictedSetBox_add_setBox_sdiff N A X x m

/-- Additivity of `restrictedSetBox N A` over disjoint unions of masks $X$ and $Y$. -/
theorem restrictedSetBox_union_of_disjoint (N : ℕ) (A : Finset (ZMod M)) {X Y : Finset (ZMod M)}
    (hXY : Disjoint X Y) (x : ZMod M) (m : ℕ) :
    restrictedSetBox N A (X ∪ Y) x m =
      restrictedSetBox N A X x m + restrictedSetBox N A Y x m := by
  rw [restrictedSetBox_def, restrictedSetBox_def, restrictedSetBox_def, setBox_def, setBox_def,
    setBox_def, ← Nat.cast_add]
  congr 1
  have hdisj : Disjoint ((A ∩ X).filter fun a ↦ Nat.gcd (x - a).val N = m)
      ((A ∩ Y).filter fun a ↦ Nat.gcd (x - a).val N = m) :=
    Finset.disjoint_left.mpr fun _ haX haY ↦
      Finset.disjoint_left.mp hXY
        (Finset.mem_inter.mp (Finset.mem_filter.mp haX).1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp haY).1).2
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union,
    ← Finset.inter_union_distrib_left]

/-- The scale-$N$ pair divisor set $\mathrm{Div}_N(A_1, A_2) =
\{\gcd(\mathrm{val}(a_1 - a_2), N) : a_1 \in A_1,\, a_2 \in A_2\}$. -/
def pairDivSetAt (N : ℕ) (A₁ A₂ : Finset (ZMod M)) : Finset ℕ :=
  (A₁ ×ˢ A₂).image fun p ↦ Nat.gcd (p.1 - p.2).val N

theorem pairDivSetAt_def (N : ℕ) (A₁ A₂ : Finset (ZMod M)) :
    pairDivSetAt N A₁ A₂ = (A₁ ×ˢ A₂).image fun p ↦ Nat.gcd (p.1 - p.2).val N := rfl

/-- The full-period pair divisor set $\mathrm{Div}(A_1, A_2) = \mathrm{Div}_M(A_1, A_2)$. -/
def pairDivSet (A₁ A₂ : Finset (ZMod M)) : Finset ℕ := pairDivSetAt M A₁ A₂

theorem pairDivSet_def (A₁ A₂ : Finset (ZMod M)) :
    pairDivSet A₁ A₂ = pairDivSetAt M A₁ A₂ := rfl

@[simp, grind =]
theorem mem_pairDivSetAt_iff {N : ℕ} {A₁ A₂ : Finset (ZMod M)} {d : ℕ} :
    d ∈ pairDivSetAt N A₁ A₂ ↔ ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, Nat.gcd (a₁ - a₂).val N = d := by
  simp only [pairDivSetAt_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a₁, a₂, ⟨h₁, h₂⟩, hd⟩ ↦ ⟨a₁, h₁, a₂, h₂, hd⟩,
    fun ⟨a₁, h₁, a₂, h₂, hd⟩ ↦ ⟨a₁, a₂, ⟨h₁, h₂⟩, hd⟩⟩

@[simp, grind =]
theorem mem_pairDivSet_iff {A₁ A₂ : Finset (ZMod M)} {d : ℕ} :
    d ∈ pairDivSet A₁ A₂ ↔ ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, Nat.gcd (a₁ - a₂).val M = d :=
  mem_pairDivSetAt_iff

/-- Diagonal scale-$N$ pair divisor set `pairDivSetAt N A A` equals `divSetAt N A`. -/
theorem pairDivSetAt_self (N : ℕ) (A : Finset (ZMod M)) :
    pairDivSetAt N A A = divSetAt N A := by ext d; simp [mem_divSetAt_iff]

/-- Diagonal full-period pair divisor set `pairDivSet A A` equals `divSet A`. -/
theorem pairDivSet_self (A : Finset (ZMod M)) : pairDivSet A A = divSet A :=
  pairDivSetAt_self M A

/-- When $N \mid M$ ($M \ne 0$), `pairDivSetAt N` is symmetric in its two subset arguments. -/
theorem pairDivSetAt_comm [NeZero M] {N : ℕ} (hNM : N ∣ M) (A₁ A₂ : Finset (ZMod M)) :
    pairDivSetAt N A₁ A₂ = pairDivSetAt N A₂ A₁ := by
  ext d; simp only [mem_pairDivSetAt_iff]
  exact ⟨fun ⟨a₁, h₁, a₂, h₂, hd⟩ ↦ ⟨a₂, h₂, a₁, h₁, (gcd_val_sub_comm hNM a₁ a₂).symm.trans hd⟩,
    fun ⟨a₂, h₂, a₁, h₁, hd⟩ ↦ ⟨a₁, h₁, a₂, h₂, (gcd_val_sub_comm hNM a₂ a₁).symm.trans hd⟩⟩

/-- When $M \ne 0$, `pairDivSet` is symmetric in its two subset arguments. -/
theorem pairDivSet_comm [NeZero M] (A₁ A₂ : Finset (ZMod M)) :
    pairDivSet A₁ A₂ = pairDivSet A₂ A₁ := pairDivSetAt_comm dvd_rfl A₁ A₂

/-- Monotonicity of `pairDivSetAt N`: if $A_1 \subseteq A$ and $A_2 \subseteq A$, then
$\mathrm{Div}_N(A_1, A_2) \subseteq \mathrm{Div}_N(A)$. -/
theorem pairDivSetAt_subset_divSetAt_of_subset {N : ℕ} {A₁ A₂ A : Finset (ZMod M)}
    (h₁ : A₁ ⊆ A) (h₂ : A₂ ⊆ A) : pairDivSetAt N A₁ A₂ ⊆ divSetAt N A := by
  intro d hd; rcases mem_pairDivSetAt_iff.mp hd with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  exact mem_divSetAt_iff.mpr ⟨a₁, h₁ ha₁, a₂, h₂ ha₂, rfl⟩

/-- If $A_1 \subseteq A$ and $A_2 \subseteq A$, then $\mathrm{Div}(A_1, A_2) \subseteq
\mathrm{Div}(A)$. -/
theorem pairDivSet_subset_divSet_of_subset {A₁ A₂ A : Finset (ZMod M)} (h₁ : A₁ ⊆ A)
    (h₂ : A₂ ⊆ A) : pairDivSet A₁ A₂ ⊆ divSet A :=
  pairDivSetAt_subset_divSetAt_of_subset h₁ h₂

/-- Localized Sands divisor exclusion: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) and
$A_1, A_2 \subseteq A$, then $\mathrm{Div}(A_1, A_2) \cap \mathrm{Div}(B) \subseteq \{M\}$. -/
theorem IsTiling.pairDivSet_inter_divSet_subset [NeZero M] {A B A₁ A₂ : Finset (ZMod M)}
    (h : IsTiling A B) (h₁ : A₁ ⊆ A) (h₂ : A₂ ⊆ A) :
    pairDivSet A₁ A₂ ∩ divSet B ⊆ {M} := by
  rw [← h.divSet_inter_eq_singleton]
  exact Finset.inter_subset_inter_right (pairDivSet_subset_divSet_of_subset h₁ h₂)

end RestrictedBoxAndPairDivSet

/-! ### Saturating Sets and Localized Box Identities -/

section SaturatingSets

variable {M : ℕ}

/-- The $(x, y)$-pair saturating set $\mathcal{S}(A, B; x, y) =
\{a \in A : \exists b \in B,\, \gcd(\mathrm{val}(x - a), M) = \gcd(\mathrm{val}(y - b), M)\}$. -/
def pairSaturatingSet (A B : Finset (ZMod M)) (x y : ZMod M) : Finset (ZMod M) :=
  A.filter fun a ↦ ∃ b ∈ B, Nat.gcd (x - a).val M = Nat.gcd (y - b).val M

theorem pairSaturatingSet_def (A B : Finset (ZMod M)) (x y : ZMod M) :
    pairSaturatingSet A B x y =
      A.filter fun a ↦ ∃ b ∈ B, Nat.gcd (x - a).val M = Nat.gcd (y - b).val M := rfl

/-- The $x$-saturating set $\mathcal{S}(A, B; x) =
\{a \in A : \gcd(\mathrm{val}(x - a), M) \in \mathrm{Div}(B)\}$. -/
def saturatingSet (A B : Finset (ZMod M)) (x : ZMod M) : Finset (ZMod M) :=
  A.filter fun a ↦ Nat.gcd (x - a).val M ∈ divSet B

theorem saturatingSet_def (A B : Finset (ZMod M)) (x : ZMod M) :
    saturatingSet A B x = A.filter fun a ↦ Nat.gcd (x - a).val M ∈ divSet B := rfl

@[simp, grind =]
theorem mem_pairSaturatingSet_iff {A B : Finset (ZMod M)} {x y a : ZMod M} :
    a ∈ pairSaturatingSet A B x y ↔
      a ∈ A ∧ ∃ b ∈ B, Nat.gcd (x - a).val M = Nat.gcd (y - b).val M := by
  simp [pairSaturatingSet_def]

@[simp, grind =]
theorem mem_saturatingSet_iff {A B : Finset (ZMod M)} {x a : ZMod M} :
    a ∈ saturatingSet A B x ↔ a ∈ A ∧ Nat.gcd (x - a).val M ∈ divSet B := by
  simp [saturatingSet_def]

/-- `pairSaturatingSet A B x y` is a subset of $A$. -/
theorem pairSaturatingSet_subset (A B : Finset (ZMod M)) (x y : ZMod M) :
    pairSaturatingSet A B x y ⊆ A := Finset.filter_subset _ _

/-- `saturatingSet A B x` is a subset of $A$. -/
theorem saturatingSet_subset (A B : Finset (ZMod M)) (x : ZMod M) :
    saturatingSet A B x ⊆ A := Finset.filter_subset _ _

/-- When $y \in B$, `pairSaturatingSet A B x y` is contained in `saturatingSet A B x`. -/
theorem pairSaturatingSet_subset_saturatingSet {A B : Finset (ZMod M)} {x y : ZMod M}
    (hy : y ∈ B) : pairSaturatingSet A B x y ⊆ saturatingSet A B x := by
  intro a ha; rcases mem_pairSaturatingSet_iff.mp ha with ⟨haA, b, hbB, hgcd⟩
  exact mem_saturatingSet_iff.mpr ⟨haA, hgcd ▸ mem_divSet_iff.mpr ⟨y, hy, b, hbB, rfl⟩⟩

/-- `saturatingSet A B x` is the union of `pairSaturatingSet A B x b` over $b \in B$. -/
theorem saturatingSet_eq_biUnion_pairSaturatingSet (A B : Finset (ZMod M)) (x : ZMod M) :
    saturatingSet A B x = B.biUnion fun b ↦ pairSaturatingSet A B x b := by
  ext a
  simp only [mem_saturatingSet_iff, Finset.mem_biUnion, mem_pairSaturatingSet_iff, mem_divSet_iff]
  exact ⟨fun ⟨haA, y, hyB, b, hbB, hgcd⟩ ↦ ⟨y, hyB, haA, b, hbB, hgcd.symm⟩,
    fun ⟨y, hyB, haA, b, hbB, hgcd⟩ ↦ ⟨haA, y, hyB, b, hbB, hgcd.symm⟩⟩

/-- For $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) and $a \in A$, the $a$-saturating set
collapses to the singleton $\{a\}$. -/
theorem IsTiling.saturatingSet_mem_eq_singleton [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {a : ZMod M} (ha : a ∈ A) : saturatingSet A B a = {a} := by
  ext a'; simp only [mem_saturatingSet_iff, Finset.mem_singleton]
  refine ⟨fun ⟨ha'A, hdivB⟩ ↦ ?_, ?_⟩
  · have hmem : Nat.gcd (a - a').val M ∈ divSet A ∩ divSet B :=
      Finset.mem_inter.mpr ⟨mem_divSet_iff.mpr ⟨a, ha, a', ha'A, rfl⟩, hdivB⟩
    rw [h.divSet_inter_eq_singleton, Finset.mem_singleton] at hmem
    have hval0 : (a - a').val = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Nat.gcd_eq_right_iff_dvd.mp hmem) (val_lt _)
    exact (sub_eq_zero.mp ((val_eq_zero _).mp hval0)).symm
  · rintro rfl; refine ⟨ha, ?_⟩; simpa using self_mem_divSet_of_nonempty h.nonempty_right

/-- For $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$), $a \in A$, and $b \in B$, the pair
saturating set `pairSaturatingSet A B a b` collapses to the singleton $\{a\}$. -/
theorem IsTiling.pairSaturatingSet_mem_eq_singleton [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {a b : ZMod M} (ha : a ∈ A) (hb : b ∈ B) :
    pairSaturatingSet A B a b = {a} := by
  refine Finset.Subset.antisymm ?_ ?_
  · rw [← h.saturatingSet_mem_eq_singleton ha]; exact pairSaturatingSet_subset_saturatingSet hb
  · intro a' ha'; rw [Finset.mem_singleton] at ha'; subst ha'
    exact mem_pairSaturatingSet_iff.mpr ⟨ha, b, hb, by simp⟩

/-- Localization of the box inner product: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$)
and $\mathcal{S}(A, B; x, y) \subseteq X$, then
$\langle \mathbb{A}^M|_X[x], \mathbb{B}^M[y] \rangle_M = 1$. -/
theorem IsTiling.boxInner_restrictedSetBox_of_pairSaturatingSet_subset [NeZero M]
    {A B X : Finset (ZMod M)} (h : IsTiling A B) {x y : ZMod M}
    (hsub : pairSaturatingSet A B x y ⊆ X) :
    boxInner M (restrictedSetBox M A X x) (setBox M B y) = 1 := by
  have hsplit : setBox M A x =
      restrictedSetBox M A X x + restrictedSetBox M A (Finset.univ \ X) x := by
    ext m; exact (restrictedSetBox_add_sdiff M A X x m).symm
  have hbox := h.boxInner_setBox_self x y
  rw [hsplit, boxInner_add_left] at hbox
  have hcomp : boxInner M (restrictedSetBox M A (Finset.univ \ X) x) (setBox M B y) = 0 := by
    rw [boxInner_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmA : restrictedSetBox M A (Finset.univ \ X) x m = 0
    · simp [hmA]
    · obtain ⟨a, ha_inter, ha_gcd⟩ := (restrictedSetBox_pos_iff _ _ _ _ _).mp
        (lt_of_le_of_ne (restrictedSetBox_nonneg _ _ _ _ _) (Ne.symm hmA))
      rcases Finset.mem_inter.mp ha_inter with ⟨haA, ha_sdiff⟩
      by_cases hmB : setBox M B y m = 0
      · simp [hmB]
      · obtain ⟨b, hbB, hb_gcd⟩ := (setBox_pos_iff _ _ _ _).mp
          (lt_of_le_of_ne (setBox_nonneg _ _ _ _) (Ne.symm hmB))
        exact absurd (hsub (mem_pairSaturatingSet_iff.mpr
          ⟨haA, b, hbB, ha_gcd.trans hb_gcd.symm⟩)) (Finset.mem_sdiff.mp ha_sdiff).2
  linarith

/-- Nonemptiness of pair saturating sets: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$),
then $\mathcal{S}(A, B; x, y)$ is nonempty for every $x, y \in \mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.pairSaturatingSet_nonempty [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    (x y : ZMod M) : (pairSaturatingSet A B x y).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have h1 := h.boxInner_restrictedSetBox_of_pairSaturatingSet_subset (X := ∅) hempty.subset
  have h0 : restrictedSetBox M A ∅ x = 0 := by ext m; exact restrictedSetBox_empty_right M A x m
  rw [h0, boxInner_zero_left] at h1
  exact zero_ne_one h1

/-- Singleton saturation product: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) and
$\mathcal{S}(A, B; x, y) \subseteq \{a\}$, then $m := \gcd(\mathrm{val}(x - a), M)$ satisfies
$m \mid M$, $\mathbb{A}_m^M[x] \mathbb{B}_m^M[y] = \varphi(M / m)$, and
$m \in \mathrm{Div}_M(\{y\}, B)$ (moreover $a \in A$ and $\mathbb{A}_m^M[x] = 1$). -/
theorem IsTiling.setBox_mul_eq_totient_of_pairSaturatingSet_subset_singleton [NeZero M]
    {A B : Finset (ZMod M)} (h : IsTiling A B) {x y a : ZMod M}
    (hsub : pairSaturatingSet A B x y ⊆ {a}) :
    Nat.gcd (x - a).val M ∣ M ∧
      setBox M A x (Nat.gcd (x - a).val M) * setBox M B y (Nat.gcd (x - a).val M) =
        (Nat.totient (M / Nat.gcd (x - a).val M) : ℝ) ∧
      Nat.gcd (x - a).val M ∈ pairDivSetAt M {y} B := by
  obtain ⟨a₀, ha₀⟩ := h.pairSaturatingSet_nonempty x y
  have ha₀_eq : a₀ = a := Finset.mem_singleton.mp (hsub ha₀)
  subst ha₀_eq
  rcases mem_pairSaturatingSet_iff.mp ha₀ with ⟨haA, b, hbB, hgcd_eq⟩
  set m := Nat.gcd (x - a₀).val M
  have hm_dvd : m ∣ M := Nat.gcd_dvd_right _ _
  have hdiv_mem : m ∈ pairDivSetAt M {y} B :=
    mem_pairDivSetAt_iff.mpr ⟨y, Finset.mem_singleton_self y, b, hbB, hgcd_eq.symm⟩
  have hsetBoxA : setBox M A x m = 1 := by
    have hfilt : (A.filter fun a' ↦ Nat.gcd (x - a').val M = m) = {a₀} := by
      ext a'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨ha'A, ha'gcd⟩ ↦ Finset.mem_singleton.mp (hsub
        (mem_pairSaturatingSet_iff.mpr ⟨ha'A, b, hbB, ha'gcd.trans hgcd_eq⟩)),
        by rintro rfl; exact ⟨haA, rfl⟩⟩
    rw [setBox_def, hfilt, Finset.card_singleton, Nat.cast_one]
  have hbox1 := h.boxInner_restrictedSetBox_of_pairSaturatingSet_subset hsub
  have hinter : A ∩ ({a₀} : Finset (ZMod M)) = {a₀} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr haA)
  have hrestr_m : restrictedSetBox M A {a₀} x m = 1 := by
    rw [restrictedSetBox_def, hinter, setBox_def,
      Finset.filter_eq_self.mpr fun _ hm ↦ (Finset.mem_singleton.mp hm).symm ▸ rfl]
    simp
  have hrestr_ne : ∀ m' ≠ m, restrictedSetBox M A {a₀} x m' = 0 := fun m' hm' ↦ by
    rw [restrictedSetBox_def, hinter, setBox_def, Finset.filter_eq_empty_iff.mpr
      fun _ hm hEq ↦ hm' ((Finset.mem_singleton.mp hm ▸ hEq).symm)]
    simp
  have hm_mem : m ∈ M.divisors := Nat.mem_divisors.mpr ⟨hm_dvd, NeZero.ne M⟩
  rw [boxInner_def, Finset.sum_eq_single m] at hbox1
  · rw [hrestr_m, one_mul] at hbox1
    have hq_pos : 0 < M / m :=
      Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hm_dvd) (Nat.pos_of_mem_divisors hm_mem)
    have htot_ne : (Nat.totient (M / m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
    exact ⟨hm_dvd, by rw [hsetBoxA, one_mul, (div_eq_one_iff_eq htot_ne).mp hbox1], hdiv_mem⟩
  · intro m' _ hm'; rw [hrestr_ne m' hm', zero_mul, zero_div]
  · exact fun hnot ↦ absurd hm_mem hnot

end SaturatingSets

/-! ### Geometric Spans and Bispans -/

section GeometricSpanAndBispan

variable {M : ℕ}

/-- The geometric span $\mathrm{Span}(x, x')$ from $x$ toward $x'$ in $\mathbb{Z}/M\mathbb{Z}$,
given by $\bigcup_{p \mid M : v_p(\gcd(\mathrm{val}(x - x'), M)) < v_p(M)}
\Pi(x, p^{v_p(\gcd(\mathrm{val}(x - x'), M)) + 1})$. -/
def geomSpan [NeZero M] (x x' : ZMod M) : Finset (ZMod M) :=
  (M.primeFactors.filter fun p ↦
      (Nat.gcd (x - x').val M).factorization p < M.factorization p).biUnion
    fun p ↦ plane p ((Nat.gcd (x - x').val M).factorization p + 1) x

theorem geomSpan_def [NeZero M] (x x' : ZMod M) :
    geomSpan x x' =
      (M.primeFactors.filter fun p ↦
          (Nat.gcd (x - x').val M).factorization p < M.factorization p).biUnion
        fun p ↦ plane p ((Nat.gcd (x - x').val M).factorization p + 1) x :=
  rfl

/-- The symmetric geometric bispan $\mathrm{Bispan}(x, x') = \mathrm{Span}(x, x') \cup
\mathrm{Span}(x', x)$ in $\mathbb{Z}/M\mathbb{Z}$. -/
def geomBispan [NeZero M] (x x' : ZMod M) : Finset (ZMod M) :=
  geomSpan x x' ∪ geomSpan x' x

theorem geomBispan_def [NeZero M] (x x' : ZMod M) :
    geomBispan x x' = geomSpan x x' ∪ geomSpan x' x :=
  rfl

@[simp, grind =]
theorem mem_geomSpan_iff [NeZero M] {x x' z : ZMod M} :
    z ∈ geomSpan x x' ↔
      ∃ p ∈ M.primeFactors,
        (Nat.gcd (x - x').val M).factorization p < M.factorization p ∧
          z ∈ plane p ((Nat.gcd (x - x').val M).factorization p + 1) x := by
  simp only [geomSpan_def, Finset.mem_biUnion, Finset.mem_filter]
  exact ⟨fun ⟨p, ⟨hp, hlt⟩, hz⟩ ↦ ⟨p, hp, hlt, hz⟩, fun ⟨p, hp, hlt, hz⟩ ↦ ⟨p, ⟨hp, hlt⟩, hz⟩⟩

@[simp, grind =]
theorem mem_geomBispan_iff [NeZero M] {x x' z : ZMod M} :
    z ∈ geomBispan x x' ↔ z ∈ geomSpan x x' ∨ z ∈ geomSpan x' x := by
  simp [geomBispan_def]

/-- Symmetry of the geometric bispan `geomBispan`. -/
theorem geomBispan_comm [NeZero M] (x x' : ZMod M) : geomBispan x x' = geomBispan x' x :=
  Finset.union_comm _ _

@[simp, grind =]
theorem geomSpan_self [NeZero M] (x : ZMod M) : geomSpan x x = ∅ := by
  ext z
  simp

@[simp, grind =]
theorem geomBispan_self [NeZero M] (x : ZMod M) : geomBispan x x = ∅ := by
  simp [geomBispan_def]

/-- Every point $x \ne x'$ lies in its own geometric span $\mathrm{Span}(x, x')$. -/
theorem mem_geomSpan_self_of_ne [NeZero M] {x x' : ZMod M} (hne : x ≠ x') :
    x ∈ geomSpan x x' := by
  have hsub_ne : x - x' ≠ 0 := sub_ne_zero.mpr hne
  have hg_lt : Nat.gcd (x - x').val M < M :=
    (Nat.gcd_le_left _ (Nat.pos_of_ne_zero ((val_ne_zero _).mpr hsub_ne))).trans_lt (val_lt _)
  have hg_ne : Nat.gcd (x - x').val M ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
  have hex : ∃ p ∈ M.primeFactors,
      (Nat.gcd (x - x').val M).factorization p < M.factorization p := by
    by_contra hnot
    push Not at hnot
    have hdvd : M ∣ Nat.gcd (x - x').val M := by
      rw [← Nat.factorization_le_iff_dvd (NeZero.ne M) hg_ne]
      intro p
      by_cases hp : p ∈ M.primeFactors
      · exact hnot p hp
      · have hfac0 : M.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [hfac0]
        exact Nat.zero_le _
    exact hg_lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne) hdvd)
  rcases hex with ⟨p, hp, hlt⟩
  exact mem_geomSpan_iff.mpr ⟨p, hp, hlt, by rw [plane_def]; exact self_mem_grid x _⟩

/-- Every point $x \ne x'$ lies in $\mathrm{Bispan}(x, x')$. -/
theorem mem_geomBispan_self_of_ne [NeZero M] {x x' : ZMod M} (hne : x ≠ x') :
    x ∈ geomBispan x x' :=
  mem_geomBispan_iff.mpr (Or.inl (mem_geomSpan_self_of_ne hne))

/-- Every point $x' \ne x$ lies in $\mathrm{Bispan}(x, x')$. -/
theorem mem_geomBispan_right_of_ne [NeZero M] {x x' : ZMod M} (hne : x ≠ x') :
    x' ∈ geomBispan x x' :=
  mem_geomBispan_iff.mpr (Or.inr (mem_geomSpan_self_of_ne hne.symm))

private lemma factorization_div_prime_lt_iff {p : ℕ} (hp : p.Prime) (hpM : p ∣ M) [NeZero M]
    (q : ℕ) :
    ((M / p).factorization q < M.factorization q ↔ q = p) ∧
      (q = p → (M / p).factorization q + 1 = M.factorization p) := by
  have hMp_ne : M / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos).ne'
  have hfac_eq : M.factorization q = p.factorization q + (M / p).factorization q := by
    have hmul : M = p * (M / p) := (Nat.mul_div_cancel' hpM).symm
    conv_lhs => rw [hmul]
    rw [Nat.factorization_mul hp.ne_zero hMp_ne, Finsupp.add_apply]
  rw [hp.factorization, Finsupp.single_apply] at hfac_eq
  by_cases hqp : q = p
  · subst hqp
    simp only [↓reduceIte] at hfac_eq
    exact ⟨⟨fun _ ↦ rfl, fun _ ↦ by lia⟩, fun _ ↦ by lia⟩
  · have hne : p ≠ q := Ne.symm hqp
    simp only [hne, ↓reduceIte, zero_add] at hfac_eq
    exact ⟨⟨fun hlt ↦ absurd hlt (by lia), fun h ↦ absurd h hqp⟩, fun h ↦ absurd h hqp⟩

/-- When $\gcd(\mathrm{val}(x - x'), M) = M / p$ for a prime $p \mid M$, $\mathrm{Bispan}(x, x')$
is the union of the two codimension-$1$ planes $\Pi(x, p^{v_p(M)}) \cup \Pi(x', p^{v_p(M)})$. -/
theorem geomBispan_eq_union_plane_of_gcd_eq_div_prime [NeZero M] {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) {x x' : ZMod M} (hgcd : Nat.gcd (x - x').val M = M / p) :
    geomBispan x x' = plane p (M.factorization p) x ∪ plane p (M.factorization p) x' := by
  have hgcd' : Nat.gcd (x' - x).val M = M / p := by
    rwa [gcd_val_sub_comm dvd_rfl x' x]
  have hp_mem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpM, NeZero.ne M⟩
  have hspan : ∀ u v : ZMod M, Nat.gcd (u - v).val M = M / p →
      geomSpan u v = plane p (M.factorization p) u := fun u v huv ↦ by
    ext z
    simp only [mem_geomSpan_iff, huv]
    refine ⟨fun ⟨q, _, hlt, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨hiff, hplus⟩ := factorization_div_prime_lt_iff hp hpM q
      obtain rfl := hiff.mp hlt
      rwa [hplus rfl] at hz
    · obtain ⟨hiff, hplus⟩ := factorization_div_prime_lt_iff hp hpM p
      exact ⟨p, hp_mem, hiff.mpr rfl, by rwa [hplus rfl]⟩
  rw [geomBispan_def, hspan x x' hgcd, hspan x' x hgcd']

/-- Outside the geometric bispan $\mathrm{Bispan}(x, x')$, the $M$-gcd distance from $x$ coincides
with the $M$-gcd distance from $x'$. -/
theorem gcd_val_sub_eq_of_notMem_geomBispan [NeZero M] {x x' z : ZMod M}
    (hz : z ∉ geomBispan x x') :
    Nat.gcd (x - z).val M = Nat.gcd (x' - z).val M := by
  have hz1 : z ∉ geomSpan x x' := fun h ↦ hz (mem_geomBispan_iff.mpr (Or.inl h))
  have hz2 : z ∉ geomSpan x' x := fun h ↦ hz (mem_geomBispan_iff.mpr (Or.inr h))
  have hM_ne : M ≠ 0 := NeZero.ne M
  set g := Nat.gcd (x - x').val M
  set g₁ := Nat.gcd (x - z).val M
  set g₂ := Nat.gcd (x' - z).val M
  have hg_ne : g ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
  have hg₁_ne : g₁ ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
  have hg₂_ne : g₂ ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
  have hg' : Nat.gcd (x' - x).val M = g := gcd_val_sub_comm dvd_rfl x' x
  rw [show g₁ = ∏ p ∈ M.primeFactors, p ^ g₁.factorization p from
        gcd_val_sub_eq_prod_pow_factorization x z,
      show g₂ = ∏ p ∈ M.primeFactors, p ^ g₂.factorization p from
        gcd_val_sub_eq_prod_pow_factorization x' z]
  refine Finset.prod_congr rfl fun p hp ↦ congrArg (p ^ ·) ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  set k := g.factorization p
  set n := M.factorization p
  have hk_le : k ≤ n := (Nat.factorization_le_iff_dvd hg_ne hM_ne).mpr (Nat.gcd_dvd_right _ _) p
  have hg₁_le : g₁.factorization p ≤ n :=
    (Nat.factorization_le_iff_dvd hg₁_ne hM_ne).mpr (Nat.gcd_dvd_right _ _) p
  have hg₂_le : g₂.factorization p ≤ n :=
    (Nat.factorization_le_iff_dvd hg₂_ne hM_ne).mpr (Nat.gcd_dvd_right _ _) p
  have hpow_le_iff : ∀ (u : ZMod M) (r : ℕ), r ≤ n →
      (r ≤ (Nat.gcd (u - z).val M).factorization p ↔ z ∈ plane p r u) := fun u r hr ↦ by
    have hgu_ne : Nat.gcd (u - z).val M ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
    have hpr_M : p ^ r ∣ M := (pow_dvd_pow p hr).trans (Nat.ordProj_dvd M p)
    rw [← hp_prime.pow_dvd_iff_le_factorization hgu_ne, Nat.dvd_gcd_iff, and_iff_left hpr_M,
      plane_def, mem_grid_iff_dvd_val_sub hpr_M]
  have hagree : ∀ r ≤ k, r ≤ g₁.factorization p ↔ r ≤ g₂.factorization p := fun r hr ↦ by
    have hrn : r ≤ n := hr.trans hk_le
    have hpr_M : p ^ r ∣ M := (pow_dvd_pow p hrn).trans (Nat.ordProj_dvd M p)
    have hpr_xx' : p ^ r ∣ (x - x').val :=
      ((pow_dvd_pow p hr).trans (Nat.ordProj_dvd g p)).trans (Nat.gcd_dvd_left _ _)
    have hx'_mem : x' ∈ grid x (p ^ r) := (mem_grid_iff_dvd_val_sub hpr_M).mpr hpr_xx'
    rw [hpow_le_iff x r hrn, hpow_le_iff x' r hrn, plane_def, plane_def,
      grid_eq_of_mem hpr_M hx'_mem]
  have hg₁_le_k : g₁.factorization p ≤ k := by
    rcases eq_or_lt_of_le hk_le with hkn | hlt
    · exact hkn ▸ hg₁_le
    · by_contra hgt
      have hsucc_le : k + 1 ≤ n := hlt
      have hz_plane : z ∈ plane p (k + 1) x := (hpow_le_iff x (k + 1) hsucc_le).mp (by lia)
      exact hz1 (mem_geomSpan_iff.mpr ⟨p, hp, hlt, hz_plane⟩)
  have hg₂_le_k : g₂.factorization p ≤ k := by
    rcases eq_or_lt_of_le hk_le with hkn | hlt
    · exact hkn ▸ hg₂_le
    · by_contra hgt
      have hsucc_le : k + 1 ≤ n := hlt
      have hz_plane : z ∈ plane p (k + 1) x' := (hpow_le_iff x' (k + 1) hsucc_le).mp (by lia)
      exact hz2 (mem_geomSpan_iff.mpr ⟨p, hp, by rwa [hg'], by rwa [hg']⟩)
  exact le_antisymm ((hagree (g₁.factorization p) hg₁_le_k).mp le_rfl)
    ((hagree (g₂.factorization p) hg₂_le_k).mpr le_rfl)

/-- Universal shift containment: for any $A, B \subseteq \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) and
$x, x', y \in \mathbb{Z}/M\mathbb{Z}$, $\mathcal{S}(A, B; x', y) \subseteq
\mathcal{S}(A, B; x, y) \cup \mathrm{Bispan}(x, x')$. -/
theorem pairSaturatingSet_subset_union_geomBispan [NeZero M] (A B : Finset (ZMod M))
    (x x' y : ZMod M) :
    pairSaturatingSet A B x' y ⊆ pairSaturatingSet A B x y ∪ geomBispan x x' := by
  intro a ha
  by_cases ha_bispan : a ∈ geomBispan x x'
  · exact Finset.mem_union_right _ ha_bispan
  · rcases mem_pairSaturatingSet_iff.mp ha with ⟨haA, b, hbB, hgcd⟩
    refine Finset.mem_union_left _ (mem_pairSaturatingSet_iff.mpr ⟨haA, b, hbB, ?_⟩)
    rw [gcd_val_sub_eq_of_notMem_geomBispan ha_bispan]
    exact hgcd

/-- Off-tile localization of saturating sets: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$), $x \notin A$, and $a \in A$, then
$\mathcal{S}(A, B; x) \subseteq \mathrm{Bispan}(x, a)$. -/
theorem IsTiling.saturatingSet_subset_geomBispan_of_notMem [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {x a : ZMod M} (hx : x ∉ A) (ha : a ∈ A) :
    saturatingSet A B x ⊆ geomBispan x a := by
  intro a' ha'
  by_contra ha'_not
  rcases mem_saturatingSet_iff.mp ha' with ⟨ha'A, hdivB⟩
  have hgcd_eq : Nat.gcd (x - a').val M = Nat.gcd (a - a').val M :=
    gcd_val_sub_eq_of_notMem_geomBispan ha'_not
  have hmem : Nat.gcd (a - a').val M ∈ divSet A ∩ divSet B :=
    Finset.mem_inter.mpr ⟨mem_divSet_iff.mpr ⟨a, ha, a', ha'A, rfl⟩, hgcd_eq ▸ hdivB⟩
  rw [h.divSet_inter_eq_singleton, Finset.mem_singleton] at hmem
  have hval0 : (a - a').val = 0 :=
    Nat.eq_zero_of_dvd_of_lt (Nat.gcd_eq_right_iff_dvd.mp hmem) (val_lt _)
  have ha'a : a' = a := (sub_eq_zero.mp ((val_eq_zero _).mp hval0)).symm
  have hxa : x ≠ a := fun hxeq ↦ hx (hxeq ▸ ha)
  subst ha'a
  exact ha'_not (mem_geomBispan_right_of_ne hxa)

/-- Off-tile localization of pair saturating sets: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$), $x \notin A$, $a \in A$, and $y \in B$, then
$\mathcal{S}(A, B; x, y) \subseteq \mathrm{Bispan}(x, a)$. -/
theorem IsTiling.pairSaturatingSet_subset_geomBispan_of_notMem [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {x a y : ZMod M} (hx : x ∉ A) (ha : a ∈ A) (hy : y ∈ B) :
    pairSaturatingSet A B x y ⊆ geomBispan x a :=
  (pairSaturatingSet_subset_saturatingSet hy).trans
    (h.saturatingSet_subset_geomBispan_of_notMem hx ha)

end GeometricSpanAndBispan

/-! ### Enhanced Divisor Exclusion -/

section EnhancedDivisorExclusion

variable {M : ℕ}

private lemma factorization_gcd_sub_eq_min [NeZero M] {p m m' : ℕ} (hp : p.Prime)
    (hm : m ∣ M) (hm' : m' ∣ M)
    (hfac_p : m.factorization p ≠ m'.factorization p ∨
      (m.factorization p = M.factorization p ∧ m'.factorization p = M.factorization p))
    {x a a' : ZMod M} (ha : Nat.gcd (a - x).val M = m) (ha' : Nat.gcd (a' - x).val M = m') :
    (Nat.gcd (a - a').val M).factorization p = min (m.factorization p) (m'.factorization p) := by
  have hM_ne : M ≠ 0 := NeZero.ne M
  have hm_ne : m ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hm (NeZero.pos M))
  have hm'_ne : m' ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hm' (NeZero.pos M))
  have hg_ne : Nat.gcd (a - a').val M ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
  have hmn : m.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hm_ne hM_ne).mpr hm p
  have hm'n : m'.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hm'_ne hM_ne).mpr hm' p
  have hgn : (Nat.gcd (a - a').val M).factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hg_ne hM_ne).mpr (Nat.gcd_dvd_right _ _) p
  have ha_swap : Nat.gcd (x - a).val M = m := (gcd_val_sub_comm dvd_rfl x a).trans ha
  have ha'_swap : Nat.gcd (x - a').val M = m' := (gcd_val_sub_comm dvd_rfl x a').trans ha'
  have hgrid_iff : ∀ (u v : ZMod M) (s : ℕ), s ≤ M.factorization p →
      (s ≤ (Nat.gcd (u - v).val M).factorization p ↔ v ∈ grid u (p ^ s)) := fun u v s hs ↦ by
    have hguv_ne : Nat.gcd (u - v).val M ≠ 0 := (Nat.gcd_pos_of_pos_right _ (NeZero.pos M)).ne'
    have hps_M : p ^ s ∣ M := (pow_dvd_pow p hs).trans (Nat.ordProj_dvd M p)
    rw [← hp.pow_dvd_iff_le_factorization hguv_ne, Nat.dvd_gcd_iff, and_iff_left hps_M,
      mem_grid_iff_dvd_val_sub hps_M]
  set r := min (m.factorization p) (m'.factorization p)
  have hrn : r ≤ M.factorization p := min_le_of_left_le hmn
  have hge : r ≤ (Nat.gcd (a - a').val M).factorization p := by
    have ha_mem : a ∈ grid x (p ^ r) :=
      (hgrid_iff x a r hrn).mp (ha_swap ▸ min_le_left _ _)
    have ha'_mem : a' ∈ grid x (p ^ r) :=
      (hgrid_iff x a' r hrn).mp (ha'_swap ▸ min_le_right _ _)
    have hps_M : p ^ r ∣ M := (pow_dvd_pow p hrn).trans (Nat.ordProj_dvd M p)
    have ha'a : a' ∈ grid a (p ^ r) := by
      rwa [grid_eq_of_mem hps_M ha_mem]
    exact (hgrid_iff a a' r hrn).mpr ha'a
  have hle : (Nat.gcd (a - a').val M).factorization p ≤ r := by
    have hlt_bound : ∀ {u u' : ZMod M} {d d' : ℕ},
        d ∣ M → d' ∣ M → Nat.gcd (x - u).val M = d → Nat.gcd (x - u').val M = d' →
          d.factorization p < d'.factorization p →
          (Nat.gcd (u - u').val M).factorization p ≤ d.factorization p := by
      intro u u' d d' hd hd' hu hu' hlt
      have hd'_ne : d' ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd' (NeZero.pos M))
      have hd'n : d'.factorization p ≤ M.factorization p :=
        (Nat.factorization_le_iff_dvd hd'_ne hM_ne).mpr hd' p
      have hsucc_le : d.factorization p + 1 ≤ M.factorization p := lt_of_lt_of_le hlt hd'n
      have hps_M : p ^ (d.factorization p + 1) ∣ M :=
        (pow_dvd_pow p hsucc_le).trans (Nat.ordProj_dvd M p)
      have hu'_mem : u' ∈ grid x (p ^ (d.factorization p + 1)) :=
        (hgrid_iff x u' (d.factorization p + 1) hsucc_le).mp (by rw [hu']; exact hlt)
      by_contra hnot
      have hu'_u : u' ∈ grid u (p ^ (d.factorization p + 1)) :=
        (hgrid_iff u u' (d.factorization p + 1) hsucc_le).mp (by lia)
      have hu_mem : u ∈ grid x (p ^ (d.factorization p + 1)) := by
        rw [← grid_eq_of_mem hps_M hu'_mem, grid_eq_of_mem hps_M hu'_u]
        exact self_mem_grid u _
      have hcontra := (hgrid_iff x u (d.factorization p + 1) hsucc_le).mpr hu_mem
      rw [hu] at hcontra
      lia
    rcases hfac_p with hne | ⟨hmM, hm'M⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [show r = m.factorization p from min_eq_left hlt.le]
        exact hlt_bound hm hm' ha_swap ha'_swap hlt
      · rw [show r = m'.factorization p from min_eq_right hgt.le, gcd_val_sub_comm dvd_rfl a a']
        exact hlt_bound hm' hm ha'_swap ha_swap hgt
    · rw [show r = M.factorization p by simp [r, hmM, hm'M]]
      exact hgn
  exact le_antisymm hle hge

/-- **Enhanced divisor exclusion** (existential form): if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$) and $m, m' \mid M$ satisfy $(m, m') \ne (M, M)$ and for every prime $p \mid M$ either
$v_p(m) \ne v_p(m')$ or $v_p(m) = v_p(m') = v_p(M)$, then no $x, y \in \mathbb{Z}/M\mathbb{Z}$
can realize both $m$ and $m'$ simultaneously in $A - x$ and $B - y$. -/
theorem IsTiling.enhanced_divisor_exclusion_not_exists [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) {m m' : ℕ} (hm : m ∣ M) (hm' : m' ∣ M) (hne : m ≠ M ∨ m' ≠ M)
    (hfac : ∀ p ∈ M.primeFactors, m.factorization p ≠ m'.factorization p ∨
      (m.factorization p = M.factorization p ∧ m'.factorization p = M.factorization p))
    (x y : ZMod M) :
    ¬ ∃ a ∈ A, ∃ a' ∈ A, ∃ b ∈ B, ∃ b' ∈ B,
      Nat.gcd (a - x).val M = m ∧ Nat.gcd (b - y).val M = m ∧
        Nat.gcd (a' - x).val M = m' ∧ Nat.gcd (b' - y).val M = m' := by
  rintro ⟨a, haA, a', ha'A, b, hbB, b', hb'B, ha, hb, ha', hb'⟩
  have hgcd_eq : Nat.gcd (a - a').val M = Nat.gcd (b - b').val M := by
    rw [gcd_val_sub_eq_prod_pow_factorization a a', gcd_val_sub_eq_prod_pow_factorization b b']
    refine Finset.prod_congr rfl fun p hp ↦ congrArg (p ^ ·) ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact (factorization_gcd_sub_eq_min hp_prime hm hm' (hfac p hp) ha ha').trans
      (factorization_gcd_sub_eq_min hp_prime hm hm' (hfac p hp) hb hb').symm
  have hdiv_mem : Nat.gcd (a - a').val M ∈ divSet A ∩ divSet B :=
    Finset.mem_inter.mpr ⟨mem_divSet_iff.mpr ⟨a, haA, a', ha'A, rfl⟩,
      mem_divSet_iff.mpr ⟨b, hbB, b', hb'B, hgcd_eq.symm⟩⟩
  rw [h.divSet_inter_eq_singleton, Finset.mem_singleton] at hdiv_mem
  have hM_ne : M ≠ 0 := NeZero.ne M
  have hm_ne : m ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hm (NeZero.pos M))
  have hm'_ne : m' ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hm' (NeZero.pos M))
  have hfac_eq : ∀ d : ℕ, d ∣ M → d ≠ 0 →
      (∀ p ∈ M.primeFactors, d.factorization p = M.factorization p) → d = M := by
    intro d hdM hd0 hdp
    refine Nat.dvd_antisymm hdM ?_
    rw [← Nat.factorization_le_iff_dvd hM_ne hd0]
    intro p
    by_cases hp : p ∈ M.primeFactors
    · exact (hdp p hp).ge
    · have hfac0 : M.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hfac0]; exact Nat.zero_le _
  have hmin_eq : ∀ p ∈ M.primeFactors,
      min (m.factorization p) (m'.factorization p) = M.factorization p := fun p hp ↦ by
    rw [← factorization_gcd_sub_eq_min (Nat.prime_of_mem_primeFactors hp) hm hm'
      (hfac p hp) ha ha', hdiv_mem]
  have hm_eq : m = M := hfac_eq m hm hm_ne fun p hp ↦ le_antisymm
    ((Nat.factorization_le_iff_dvd hm_ne hM_ne).mpr hm p) (hmin_eq p hp ▸ min_le_left _ _)
  have hm'_eq : m' = M := hfac_eq m' hm' hm'_ne fun p hp ↦ le_antisymm
    ((Nat.factorization_le_iff_dvd hm'_ne hM_ne).mpr hm' p) (hmin_eq p hp ▸ min_le_right _ _)
  exact hne.elim (fun h ↦ h hm_eq) (fun h ↦ h hm'_eq)

/-- **Enhanced divisor exclusion**: under the hypotheses of
`IsTiling.enhanced_divisor_exclusion_not_exists`,
$\mathbb{A}_m^M[x]\,\mathbb{A}_{m'}^M[x]\,\mathbb{B}_m^M[y]\,\mathbb{B}_{m'}^M[y] = 0$
for all $x, y \in \mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.enhanced_divisor_exclusion [NeZero M] {A B : Finset (ZMod M)} (h : IsTiling A B)
    {m m' : ℕ} (hm : m ∣ M) (hm' : m' ∣ M) (hne : m ≠ M ∨ m' ≠ M)
    (hfac : ∀ p ∈ M.primeFactors, m.factorization p ≠ m'.factorization p ∨
      (m.factorization p = M.factorization p ∧ m'.factorization p = M.factorization p))
    (x y : ZMod M) :
    setBox M A x m * setBox M A x m' * setBox M B y m * setBox M B y m' = 0 := by
  by_contra hne0
  have hpos_of_ne : ∀ (C : Finset (ZMod M)) (z : ZMod M) (d : ℕ),
      setBox M C z d ≠ 0 → ∃ c ∈ C, Nat.gcd (c - z).val M = d := fun C z d h0 ↦ by
    obtain ⟨c, hcC, hcgcd⟩ :=
      (setBox_pos_iff M C z d).mp (lt_of_le_of_ne (setBox_nonneg M C z d) (Ne.symm h0))
    exact ⟨c, hcC, (gcd_val_sub_comm dvd_rfl c z).trans hcgcd⟩
  obtain ⟨a, haA, ha⟩ := hpos_of_ne A x m fun h0 ↦ hne0 (by simp [h0])
  obtain ⟨a', ha'A, ha'⟩ := hpos_of_ne A x m' fun h0 ↦ hne0 (by simp [h0])
  obtain ⟨b, hbB, hb⟩ := hpos_of_ne B y m fun h0 ↦ hne0 (by simp [h0])
  obtain ⟨b', hb'B, hb'⟩ := hpos_of_ne B y m' fun h0 ↦ hne0 (by simp [h0])
  exact h.enhanced_divisor_exclusion_not_exists hm hm' hne hfac x y
    ⟨a, haA, a', ha'A, b, hbB, b', hb'B, ha, hb, ha', hb'⟩

end EnhancedDivisorExclusion

/-! ### Concrete Witnesses on `ZMod 6` and `ZMod 12` -/

section SaturatingSetWitnesses

private lemma factorization_twelve_two : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization]
  simp

private lemma enhanced_cond_four_six_twelve :
    ∀ p ∈ (12 : ℕ).primeFactors,
      (4 : ℕ).factorization p ≠ (6 : ℕ).factorization p ∨
        ((4 : ℕ).factorization p = (12 : ℕ).factorization p ∧
          (6 : ℕ).factorization p = (12 : ℕ).factorization p) := by
  have hpf : (12 : ℕ).primeFactors = {2, 3} := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    rfl
  have h4_2 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.prime_two.factorization_pow]; simp
  have h4_3 : (4 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h6_2 : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  have h6_3 : (6 : ℕ).factorization 3 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  intro p hp
  rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> left <;> omega

/-- Positive and sharpness witnesses on $\mathbb{Z}/6\mathbb{Z}$ for `IsTiling` saturating-set
localization: with $A = \{0, 3\}$ and $B = \{0, 1, 2\}$, $A \oplus B = \mathbb{Z}/6\mathbb{Z}$,
$\mathcal{S}(A, B; 1) \subseteq \mathrm{Bispan}(1, 0)$ (off-tile localization), whereas for
$x = 0 \in A$ and $a = 0$, $\mathcal{S}(A, B; 0) = \{0\}$ and $\mathcal{S}(A, B; 0, 0) = \{0\}$
while $\mathrm{Bispan}(0, 0) = \emptyset$. -/
theorem saturatingSet_and_not_subset_geomBispan_self_zmod_six_witness :
    ∃ A B : Finset (ZMod 6), IsTiling A B ∧
      (1 : ZMod 6) ∉ A ∧ (0 : ZMod 6) ∈ A ∧ (0 : ZMod 6) ∈ B ∧
      saturatingSet A B 1 ⊆ geomBispan (1 : ZMod 6) 0 ∧
      saturatingSet A B 0 = {0} ∧
      pairSaturatingSet A B 0 0 = {0} ∧
      ¬ saturatingSet A B 0 ⊆ geomBispan (0 : ZMod 6) 0 ∧
      ¬ pairSaturatingSet A B 0 0 ⊆ geomBispan (0 : ZMod 6) 0 := by
  let A : Finset (ZMod 6) := {0, 3}
  let B : Finset (ZMod 6) := {0, 1, 2}
  have htil : IsTiling A B := by
    rw [isTiling_iff_weightConv_setWeight]; ext z; fin_cases z <;> decide
  have hsat0 : saturatingSet A B 0 = {0} := htil.saturatingSet_mem_eq_singleton (by decide)
  have hpsat0 : pairSaturatingSet A B 0 0 = {0} :=
    htil.pairSaturatingSet_mem_eq_singleton (by decide) (by decide)
  exact ⟨A, B, htil, by decide, by decide, by decide,
    htil.saturatingSet_subset_geomBispan_of_notMem (by decide) (by decide),
    hsat0, hpsat0, by rw [hsat0, geomBispan_self]; decide,
    by rw [hpsat0, geomBispan_self]; decide⟩

/-- Sharpness witness on $\mathbb{Z}/12\mathbb{Z}$ showing that $y \in B$ is necessary in
`IsTiling.pairSaturatingSet_subset_geomBispan_of_notMem`: for $A = \{0, 1\}$ and
$B = \{0, 2, 4, 6, 8, 10\}$, $A \oplus B = \mathbb{Z}/12\mathbb{Z}$, $6 \notin A$, $0 \in A$,
$\mathrm{Bispan}(6, 0) = \{0, 2, 4, 6, 8, 10\}$ via
`geomBispan_eq_union_plane_of_gcd_eq_div_prime`, $\mathcal{S}(A, B; 6) = \{0\} \subseteq
\mathrm{Bispan}(6, 0)$, yet for $y = 1 \notin B$,
$1 \in \mathcal{S}(A, B; 6, 1) \setminus \mathrm{Bispan}(6, 0)$. -/
theorem pairSaturatingSet_notMem_right_witness_zmod_twelve :
    ∃ A B : Finset (ZMod 12), IsTiling A B ∧
      (6 : ZMod 12) ∉ A ∧ (0 : ZMod 12) ∈ A ∧ (1 : ZMod 12) ∉ B ∧
      geomBispan (6 : ZMod 12) 0 = {0, 2, 4, 6, 8, 10} ∧
      saturatingSet A B 6 ⊆ geomBispan (6 : ZMod 12) 0 ∧
      (1 : ZMod 12) ∈ pairSaturatingSet A B 6 1 ∧
      ¬ pairSaturatingSet A B 6 1 ⊆ geomBispan (6 : ZMod 12) 0 := by
  let A : Finset (ZMod 12) := {0, 1}
  let B : Finset (ZMod 12) := {0, 2, 4, 6, 8, 10}
  have htil : IsTiling A B := by
    rw [isTiling_iff_weightConv_setWeight]; ext z; fin_cases z <;> decide
  have hbispan : geomBispan (6 : ZMod 12) 0 = {0, 2, 4, 6, 8, 10} := by
    rw [geomBispan_eq_union_plane_of_gcd_eq_div_prime Nat.prime_two (by decide) (by decide),
      factorization_twelve_two, plane_def, plane_def, Finset.ext_iff]
    simp only [Finset.mem_union, mem_grid_iff_mod_eq (by decide : 2 ^ 2 ∣ 12)]
    decide
  have h1_mem : (1 : ZMod 12) ∈ pairSaturatingSet A B 6 1 :=
    mem_pairSaturatingSet_iff.mpr ⟨by decide, 0, by decide, by decide⟩
  have h1_not : (1 : ZMod 12) ∉ geomBispan (6 : ZMod 12) 0 := by rw [hbispan]; decide
  exact ⟨A, B, htil, by decide, by decide, by decide, hbispan,
    htil.saturatingSet_subset_geomBispan_of_notMem (by decide) (by decide), h1_mem,
    fun hsub ↦ h1_not (hsub h1_mem)⟩

/-- Nontrivial singleton-saturation witness on $\mathbb{Z}/12\mathbb{Z}$ with $m = 2 < 12$ and
$\varphi(12 / 2) = 2 > 1$: for $A = \{0, 1\}$ and $B = \{0, 2, 4, 6, 8, 10\}$,
$\mathcal{S}(A, B; 2, 0) = \{0\}$, $\mathbb{A}_2^{12}[2] = 1$, $\mathbb{B}_2^{12}[0] = 2$, and
$\mathbb{A}_2^{12}[2]\,\mathbb{B}_2^{12}[0] = 2 = \varphi(12 / 2)$. -/
theorem setBox_mul_eq_totient_zmod_twelve_witness :
    ∃ A B : Finset (ZMod 12), IsTiling A B ∧
      pairSaturatingSet A B 2 0 = {0} ∧
      setBox 12 A 2 2 = 1 ∧
      setBox 12 B 0 2 = 2 ∧
      setBox 12 A 2 2 * setBox 12 B 0 2 = (Nat.totient (12 / 2) : ℝ) ∧
      2 ∈ pairDivSetAt 12 {0} B := by
  let A : Finset (ZMod 12) := {0, 1}
  let B : Finset (ZMod 12) := {0, 2, 4, 6, 8, 10}
  have htil : IsTiling A B := by
    rw [isTiling_iff_weightConv_setWeight]; ext z; fin_cases z <;> decide
  have hpsat : pairSaturatingSet A B 2 0 = {0} := by
    rw [Finset.ext_iff]; simp only [mem_pairSaturatingSet_iff, Finset.mem_singleton]; decide
  have hres := htil.setBox_mul_eq_totient_of_pairSaturatingSet_subset_singleton
    (x := 2) (y := 0) (a := 0) (hpsat ▸ Finset.Subset.rfl)
  rw [show Nat.gcd ((2 : ZMod 12) - 0).val 12 = 2 by decide] at hres
  have hcA : (A.filter fun a ↦ Nat.gcd ((2 : ZMod 12) - a).val 12 = 2).card = 1 := by decide
  have hcB : (B.filter fun b ↦ Nat.gcd ((0 : ZMod 12) - b).val 12 = 2).card = 2 := by decide
  exact ⟨A, B, htil, hpsat, by rw [setBox_def, hcA, Nat.cast_one],
    by rw [setBox_def, hcB, Nat.cast_ofNat], hres.2.1, hres.2.2⟩

/-- Positive and non-tiling witnesses on $\mathbb{Z}/12\mathbb{Z}$ for
`IsTiling.enhanced_divisor_exclusion` at incomparable divisors $m = 4, m' = 6$:
(1) for the tiling $A = \{0, 1, 6, 7\}$, $B = \{0, 2, 4\}$, we have
$\mathbb{A}_6^{12}[0] > 0$ and $\mathbb{B}_4^{12}[0] > 0$, while
$\mathbb{A}_4^{12}[0]\,\mathbb{A}_6^{12}[0]\,\mathbb{B}_4^{12}[0]\,\mathbb{B}_6^{12}[0] = 0$;
(2) for the non-tiling pair $A' = \{0, 4, 6\}$, $B' = \{0, 2, 4, 6\}$ with $|A'|\,|B'| = 12$, the
same product is strictly positive ($= 2 \ne 0$). -/
theorem enhanced_divisor_exclusion_zmod_twelve_witness :
    (∃ A B : Finset (ZMod 12), IsTiling A B ∧
      0 < setBox 12 A 0 6 ∧ 0 < setBox 12 B 0 4 ∧
      setBox 12 A 0 4 * setBox 12 A 0 6 * setBox 12 B 0 4 * setBox 12 B 0 6 = 0) ∧
    (∃ A' B' : Finset (ZMod 12), A'.card * B'.card = 12 ∧ ¬ IsTiling A' B' ∧
      setBox 12 A' 0 4 * setBox 12 A' 0 6 * setBox 12 B' 0 4 * setBox 12 B' 0 6 ≠ 0) := by
  refine ⟨?_, ?_⟩
  · let A : Finset (ZMod 12) := {0, 1, 6, 7}
    let B : Finset (ZMod 12) := {0, 2, 4}
    have htil : IsTiling A B := by
      rw [isTiling_iff_weightConv_setWeight]; ext z; fin_cases z <;> decide
    exact ⟨A, B, htil, (setBox_pos_iff 12 A 0 6).mpr ⟨6, by decide, by decide⟩,
      (setBox_pos_iff 12 B 0 4).mpr ⟨4, by decide, by decide⟩,
      htil.enhanced_divisor_exclusion (m := 4) (m' := 6) (by decide) (by decide)
        (Or.inl (by decide)) enhanced_cond_four_six_twelve 0 0⟩
  · let A' : Finset (ZMod 12) := {0, 4, 6}
    let B' : Finset (ZMod 12) := {0, 2, 4, 6}
    have hprod_pos :
        0 < setBox 12 A' 0 4 * setBox 12 A' 0 6 * setBox 12 B' 0 4 * setBox 12 B' 0 6 :=
      mul_pos (mul_pos (mul_pos ((setBox_pos_iff 12 A' 0 4).mpr ⟨4, by decide, by decide⟩)
        ((setBox_pos_iff 12 A' 0 6).mpr ⟨6, by decide, by decide⟩))
        ((setBox_pos_iff 12 B' 0 4).mpr ⟨4, by decide, by decide⟩))
        ((setBox_pos_iff 12 B' 0 6).mpr ⟨6, by decide, by decide⟩)
    exact ⟨A', B', by decide, fun htil ↦ hprod_pos.ne' (htil.enhanced_divisor_exclusion
      (m := 4) (m' := 6) (by decide) (by decide) (Or.inl (by decide))
      enhanced_cond_four_six_twelve 0 0), hprod_pos.ne'⟩

end SaturatingSetWitnesses

end ZMod
