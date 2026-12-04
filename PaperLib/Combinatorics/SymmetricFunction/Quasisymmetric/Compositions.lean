module

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Cyclic Shifts, Subset Indexing, and Cyclic Compositions

This module develops 1-based modular cyclic shifts on `[n] = Finset.Icc 1 n`, the classical
bijection $\Phi : 2^{[n-1]} \xrightarrow{\sim} \mathrm{Comp}_n$ between subsets of `[n - 1]` and
strong compositions of $n$, cyclic rotations of strong compositions, and the cyclic gap map
$\psi : 2_0^{[n]} \to \mathrm{Comp}_n$ inducing the bijection
$\Psi : c2_0^{[n]} \xrightarrow{\sim} \mathrm{cComp}_n$.

## Main declarations

- **1-based modular cyclic shifts on `[n]`**: `PaperLib.Nat.cyclicShiftMod`,
  `PaperLib.Nat.cyclicShiftMod_def`, `PaperLib.Nat.cyclicShiftMod_mem_Icc`,
  `PaperLib.Nat.cyclicShiftMod_zero`, `PaperLib.Nat.cyclicShiftMod_add`,
  `PaperLib.Nat.cyclicShiftMod_natCast_self`, `PaperLib.Nat.cyclicShiftMod_neg_self`,
  `PaperLib.Nat.injOn_cyclicShiftMod_Icc`, `PaperLib.Nat.cyclicShiftModEquiv`,
  `PaperLib.Finset.cyclicShiftIcc`, `PaperLib.Finset.cyclicShiftIcc_def`,
  `PaperLib.Finset.cyclicShiftIcc_subset_Icc`, `PaperLib.Finset.mem_cyclicShiftIcc_iff`,
  `PaperLib.Finset.cyclicShiftIcc_zero`, `PaperLib.Finset.cyclicShiftIcc_add`,
  `PaperLib.Finset.card_cyclicShiftIcc`, `PaperLib.Finset.cyclicShiftIcc_empty`,
  `PaperLib.Finset.cyclicShiftIcc_union`, `PaperLib.Finset.cyclicShiftIcc_inter`,
  `PaperLib.Finset.cyclicShiftIcc_sdiff`, `PaperLib.Finset.cyclicShiftIcc_symmDiff`,
  `PaperLib.Quasisymmetric.NonemptySubsetIcc`, `PaperLib.Quasisymmetric.IsCyclicShiftSubset`,
  `PaperLib.Quasisymmetric.cyclicShiftSubsetSetoid`,
  `PaperLib.Quasisymmetric.CyclicNonemptySubset`.
- **Subset-composition bijection $\Phi$**: `PaperLib.Quasisymmetric.subsetIccCompEquiv`,
  `PaperLib.Quasisymmetric.subsetToComp`, `PaperLib.Quasisymmetric.compToSubset`,
  `PaperLib.Quasisymmetric.length_subsetToComp`, `PaperLib.Quasisymmetric.blocks_subsetToComp`,
  `PaperLib.Quasisymmetric.compToSubset_eq_image_sizeUpTo`.
- **Cyclic compositions and cyclic gap bijection $\Psi$**: `PaperLib.Composition.rotate`,
  `PaperLib.Composition.IsCyclicShift`, `PaperLib.Composition.cyclicShiftSetoid`,
  `PaperLib.Quasisymmetric.CyclicComposition`, `PaperLib.Quasisymmetric.nonemptySubsetToComp`,
  `PaperLib.Quasisymmetric.subsetToComp_cyclicShiftIcc_neg_getElem`,
  `PaperLib.Quasisymmetric.image_subsetToComp_cyclicShiftIcc_neg`,
  `PaperLib.Quasisymmetric.isCyclicShift_nonemptySubsetToComp`,
  `PaperLib.Quasisymmetric.cyclicSubsetCompEquiv`.
-/

public section

open scoped symmDiff

namespace PaperLib

/-! ### 1. 1-Based Modular Cyclic Shifts on `Finset.Icc 1 n` -/

namespace Nat

/-- The 1-based modular cyclic shift $\tau_{n, i}(e) = ((i + e - 1) \bmod n) + 1 \in [1, n]$ of
`e : ℕ` by `i : ℤ` modulo `n` (returning `e` when `n = 0`). -/
def cyclicShiftMod (n : ℕ) (i : ℤ) (e : ℕ) : ℕ :=
  if n = 0 then e else ((i + (e : ℤ) - 1) % (n : ℤ)).toNat + 1

/-- Definitional unfolding of `Nat.cyclicShiftMod`. -/
theorem cyclicShiftMod_def (n : ℕ) (i : ℤ) (e : ℕ) :
    cyclicShiftMod n i e = if n = 0 then e else ((i + (e : ℤ) - 1) % (n : ℤ)).toNat + 1 := by
  rfl

@[simp]
theorem cyclicShiftMod_zero_left (i : ℤ) (e : ℕ) : cyclicShiftMod 0 i e = e := by rfl

private theorem cyclicShiftMod_of_pos {n : ℕ} (hn : 0 < n) (i : ℤ) (e : ℕ) :
    cyclicShiftMod n i e = ((i + (e : ℤ) - 1) % (n : ℤ)).toNat + 1 :=
  ite_eq_right hn.ne'

protected theorem coe_cyclicShiftMod_sub_one {n : ℕ} (hn : 0 < n) (i : ℤ) (e : ℕ) :
    (cyclicShiftMod n i e : ℤ) - 1 = (i + (e : ℤ) - 1) % (n : ℤ) := by
  have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have h0 : 0 ≤ (i + (e : ℤ) - 1) % (n : ℤ) := Int.emod_nonneg _ hn'.ne'
  rw [cyclicShiftMod_of_pos hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    Int.toNat_of_nonneg h0]

/-- For `0 < n`, `Nat.cyclicShiftMod n i e` always lies in `Finset.Icc 1 n`. -/
theorem cyclicShiftMod_mem_Icc {n : ℕ} (hn : 0 < n) (i : ℤ) (e : ℕ) :
    cyclicShiftMod n i e ∈ Finset.Icc 1 n := by
  have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have h0 : 0 ≤ (i + (e : ℤ) - 1) % (n : ℤ) := Int.emod_nonneg _ hn'.ne'
  have hlt : (i + (e : ℤ) - 1) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn'
  rw [Finset.mem_Icc, cyclicShiftMod_of_pos hn]
  omega

/-- Shifting an element of `Finset.Icc 1 n` by `0` leaves it fixed. -/
@[simp, grind =]
theorem cyclicShiftMod_zero {n e : ℕ} (he : e ∈ Finset.Icc 1 n) :
    cyclicShiftMod n 0 e = e := by
  rw [Finset.mem_Icc] at he
  rw [cyclicShiftMod_of_pos (by omega), zero_add, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- Group action composition law for `Nat.cyclicShiftMod`. -/
@[simp, grind =]
theorem cyclicShiftMod_add (n : ℕ) (i j : ℤ) (e : ℕ) :
    cyclicShiftMod n i (cyclicShiftMod n j e) = cyclicShiftMod n (i + j) e := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · rw [cyclicShiftMod_of_pos hn i, cyclicShiftMod_of_pos hn (i + j)]
    congr 2
    calc
      (i + (cyclicShiftMod n j e : ℤ) - 1) % (n : ℤ)
          = (i + ((cyclicShiftMod n j e : ℤ) - 1)) % (n : ℤ) := by congr 1; omega
      _ = (i + (j + (e : ℤ) - 1) % (n : ℤ)) % (n : ℤ) := by
          rw [Nat.coe_cyclicShiftMod_sub_one hn j e]
      _ = (i + (j + (e : ℤ) - 1)) % (n : ℤ) := Int.add_emod_emod _ _ _
      _ = (i + j + (e : ℤ) - 1) % (n : ℤ) := by congr 1; omega

/-- Shifting by `i % n` agrees with shifting by `i`. -/
theorem cyclicShiftMod_emod (n : ℕ) (i : ℤ) (e : ℕ) :
    cyclicShiftMod n (i % (n : ℤ)) e = cyclicShiftMod n i e := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · rw [cyclicShiftMod_of_pos hn, cyclicShiftMod_of_pos hn]
    congr 2
    calc
      (i % (n : ℤ) + (e : ℤ) - 1) % (n : ℤ)
          = (((e : ℤ) - 1) + i % (n : ℤ)) % (n : ℤ) := by congr 1; omega
      _ = (((e : ℤ) - 1) + i) % (n : ℤ) := Int.add_emod_emod _ _ _
      _ = (i + (e : ℤ) - 1) % (n : ℤ) := by congr 1; omega

/-- Shifting an element of `Finset.Icc 1 n` by `(n : ℤ)` leaves it fixed. -/
@[simp, grind =]
theorem cyclicShiftMod_natCast_self {n e : ℕ} (he : e ∈ Finset.Icc 1 n) :
    cyclicShiftMod n (n : ℤ) e = e := by
  rw [← cyclicShiftMod_emod, Int.emod_self, cyclicShiftMod_zero he]

/-- Shifting `e` by `-(e : ℤ)` modulo `n > 0` lands at `n` ($e - e \equiv n$ in $[1, n]$). -/
@[simp, grind =]
theorem cyclicShiftMod_neg_self {n : ℕ} (hn : 0 < n) (e : ℕ) :
    cyclicShiftMod n (-(e : ℤ)) e = n := by
  rw [cyclicShiftMod_of_pos hn]
  have h1 : -(e : ℤ) + (e : ℤ) - 1 = ((n : ℤ) - 1) + (-1) * (n : ℤ) := by omega
  rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- Shifting by `-i` after `i` is the identity on `Finset.Icc 1 n`. -/
theorem cyclicShiftMod_neg_cancel_left {n : ℕ} (i : ℤ) {e : ℕ} (he : e ∈ Finset.Icc 1 n) :
    cyclicShiftMod n (-i) (cyclicShiftMod n i e) = e := by
  rw [cyclicShiftMod_add, neg_add_cancel, cyclicShiftMod_zero he]

/-- Shifting by `i` after `-i` is the identity on `Finset.Icc 1 n`. -/
theorem cyclicShiftMod_neg_cancel_right {n : ℕ} (i : ℤ) {e : ℕ} (he : e ∈ Finset.Icc 1 n) :
    cyclicShiftMod n i (cyclicShiftMod n (-i) e) = e := by
  rw [cyclicShiftMod_add, add_neg_cancel, cyclicShiftMod_zero he]

/-- `Nat.cyclicShiftMod n i` is injective on `Finset.Icc 1 n`. -/
theorem injOn_cyclicShiftMod_Icc (n : ℕ) (i : ℤ) :
    Set.InjOn (cyclicShiftMod n i) (Finset.Icc 1 n : Set ℕ) := fun a ha b hb hab ↦ by
  have h := congrArg (cyclicShiftMod n (-i)) hab
  rwa [cyclicShiftMod_neg_cancel_left i ha, cyclicShiftMod_neg_cancel_left i hb] at h

/-- Bundled permutation of `{x // x ∈ Finset.Icc 1 n}` induced by `Nat.cyclicShiftMod n i`. -/
def cyclicShiftModEquiv {n : ℕ} (hn : 0 < n) (i : ℤ) :
    {x : ℕ // x ∈ Finset.Icc 1 n} ≃ {x : ℕ // x ∈ Finset.Icc 1 n} where
  toFun x := ⟨cyclicShiftMod n i x.1, cyclicShiftMod_mem_Icc hn i x.1⟩
  invFun x := ⟨cyclicShiftMod n (-i) x.1, cyclicShiftMod_mem_Icc hn (-i) x.1⟩
  left_inv x := Subtype.ext (cyclicShiftMod_neg_cancel_left i x.2)
  right_inv x := Subtype.ext (cyclicShiftMod_neg_cancel_right i x.2)

@[simp]
theorem coe_cyclicShiftModEquiv_apply {n : ℕ} (hn : 0 < n) (i : ℤ)
    (x : {x : ℕ // x ∈ Finset.Icc 1 n}) :
    ((cyclicShiftModEquiv hn i x : {x : ℕ // x ∈ Finset.Icc 1 n}) : ℕ) =
      cyclicShiftMod n i x.1 := by
  rfl

@[simp]
theorem cyclicShiftModEquiv_symm_apply {n : ℕ} (hn : 0 < n) (i : ℤ)
    (x : {x : ℕ // x ∈ Finset.Icc 1 n}) :
    (cyclicShiftModEquiv hn i).symm x = cyclicShiftModEquiv hn (-i) x := by
  rfl

end Nat

namespace Finset

open _root_.Finset

/-- The 1-based modular cyclic shift $i + E = \{\tau_{n, i}(e) \mid e \in E\} \subseteq [1, n]$ of
a finite set `E : Finset ℕ` by `i : ℤ`. -/
def cyclicShiftIcc (n : ℕ) (i : ℤ) (E : Finset ℕ) : Finset ℕ :=
  E.image (Nat.cyclicShiftMod n i)

/-- Definitional unfolding of `Finset.cyclicShiftIcc`. -/
theorem cyclicShiftIcc_def (n : ℕ) (i : ℤ) (E : Finset ℕ) :
    cyclicShiftIcc n i E = E.image (Nat.cyclicShiftMod n i) := by
  rfl

/-- For `0 < n`, `Finset.cyclicShiftIcc n i E` is a subset of `Finset.Icc 1 n`. -/
@[simp]
theorem cyclicShiftIcc_subset_Icc {n : ℕ} (hn : 0 < n) (i : ℤ) (E : Finset ℕ) :
    cyclicShiftIcc n i E ⊆ Icc 1 n := by
  intro x hx
  rcases mem_image.mp hx with ⟨e, _, rfl⟩
  exact Nat.cyclicShiftMod_mem_Icc hn i e

/-- Membership in `Finset.cyclicShiftIcc n i E` for `E ⊆ Icc 1 n` and `x ∈ Icc 1 n` is equivalent
to `Nat.cyclicShiftMod n (-i) x ∈ E`. -/
@[simp, grind =]
theorem mem_cyclicShiftIcc_iff {n : ℕ} {i : ℤ} {E : Finset ℕ} (hE : E ⊆ Icc 1 n)
    {x : ℕ} (hx : x ∈ Icc 1 n) :
    x ∈ cyclicShiftIcc n i E ↔ Nat.cyclicShiftMod n (-i) x ∈ E := by
  rw [cyclicShiftIcc_def, mem_image]
  exact ⟨fun ⟨e, he, h⟩ ↦ h ▸ (Nat.cyclicShiftMod_neg_cancel_left i (hE he)).symm ▸ he,
    fun h ↦ ⟨Nat.cyclicShiftMod n (-i) x, h, Nat.cyclicShiftMod_neg_cancel_right i hx⟩⟩

/-- Shifting a subset `E ⊆ Icc 1 n` by `0` leaves `E` fixed. -/
@[simp, grind =]
theorem cyclicShiftIcc_zero {n : ℕ} {E : Finset ℕ} (hE : E ⊆ Icc 1 n) :
    cyclicShiftIcc n 0 E = E := by
  ext x
  rw [cyclicShiftIcc_def, mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rwa [Nat.cyclicShiftMod_zero (hE he)]
  · intro hx
    exact ⟨x, hx, Nat.cyclicShiftMod_zero (hE hx)⟩

/-- Group action composition law for `Finset.cyclicShiftIcc`. -/
@[simp, grind =]
theorem cyclicShiftIcc_add {n : ℕ} (i j : ℤ) (E : Finset ℕ) :
    cyclicShiftIcc n i (cyclicShiftIcc n j E) = cyclicShiftIcc n (i + j) E := by
  simp only [cyclicShiftIcc_def, image_image]
  exact image_congr fun e _ ↦ Nat.cyclicShiftMod_add n i j e

/-- Shifting `E` by `i % n` agrees with shifting by `i`. -/
theorem cyclicShiftIcc_emod (n : ℕ) (i : ℤ) (E : Finset ℕ) :
    cyclicShiftIcc n (i % (n : ℤ)) E = cyclicShiftIcc n i E :=
  image_congr fun e _ ↦ Nat.cyclicShiftMod_emod n i e

/-- Shifting `E ⊆ Icc 1 n` by `(n : ℤ)` leaves `E` fixed. -/
@[simp]
theorem cyclicShiftIcc_natCast_self {n : ℕ} {E : Finset ℕ} (hE : E ⊆ Icc 1 n) :
    cyclicShiftIcc n (n : ℤ) E = E := by
  rw [← cyclicShiftIcc_emod, Int.emod_self, cyclicShiftIcc_zero hE]

/-- Shifting by `-i` after `i` is the identity on subsets of `Icc 1 n`. -/
theorem cyclicShiftIcc_neg_cancel_left {n : ℕ} (i : ℤ) {E : Finset ℕ} (hE : E ⊆ Icc 1 n) :
    cyclicShiftIcc n (-i) (cyclicShiftIcc n i E) = E := by
  rw [cyclicShiftIcc_add, neg_add_cancel, cyclicShiftIcc_zero hE]

/-- Shifting by `i` after `-i` is the identity on subsets of `Icc 1 n`. -/
theorem cyclicShiftIcc_neg_cancel_right {n : ℕ} (i : ℤ) {E : Finset ℕ} (hE : E ⊆ Icc 1 n) :
    cyclicShiftIcc n i (cyclicShiftIcc n (-i) E) = E := by
  rw [cyclicShiftIcc_add, add_neg_cancel, cyclicShiftIcc_zero hE]

/-- `Finset.cyclicShiftIcc` preserves cardinality on subsets of `Icc 1 n`. -/
@[simp, grind =]
theorem card_cyclicShiftIcc {n : ℕ} (i : ℤ) {E : Finset ℕ} (hE : E ⊆ Icc 1 n) :
    (cyclicShiftIcc n i E).card = E.card :=
  card_image_of_injOn ((Nat.injOn_cyclicShiftMod_Icc n i).mono hE)

@[simp, grind =]
theorem cyclicShiftIcc_empty (n : ℕ) (i : ℤ) : cyclicShiftIcc n i ∅ = ∅ :=
  image_empty _

@[simp]
theorem cyclicShiftIcc_singleton (n : ℕ) (i : ℤ) (e : ℕ) :
    cyclicShiftIcc n i {e} = {Nat.cyclicShiftMod n i e} :=
  image_singleton _ _

@[simp]
theorem cyclicShiftIcc_nonempty {n : ℕ} {i : ℤ} {E : Finset ℕ} :
    (cyclicShiftIcc n i E).Nonempty ↔ E.Nonempty :=
  image_nonempty

/-- `Finset.cyclicShiftIcc` commutes with finite unions. -/
@[simp, grind =]
theorem cyclicShiftIcc_union (n : ℕ) (i : ℤ) (E₁ E₂ : Finset ℕ) :
    cyclicShiftIcc n i (E₁ ∪ E₂) = cyclicShiftIcc n i E₁ ∪ cyclicShiftIcc n i E₂ :=
  image_union _ _

/-- `Finset.cyclicShiftIcc` commutes with intersections of subsets of `Icc 1 n`. -/
@[simp, grind =]
theorem cyclicShiftIcc_inter {n : ℕ} (i : ℤ) {E₁ E₂ : Finset ℕ}
    (hE₁ : E₁ ⊆ Icc 1 n) (hE₂ : E₂ ⊆ Icc 1 n) :
    cyclicShiftIcc n i (E₁ ∩ E₂) = cyclicShiftIcc n i E₁ ∩ cyclicShiftIcc n i E₂ :=
  image_inter_of_injOn E₁ E₂
    ((Nat.injOn_cyclicShiftMod_Icc n i).mono (Set.union_subset hE₁ hE₂))

/-- `Finset.cyclicShiftIcc` commutes with set difference on subsets of `Icc 1 n`. -/
@[simp, grind =]
theorem cyclicShiftIcc_sdiff {n : ℕ} (i : ℤ) {E₁ E₂ : Finset ℕ}
    (hE₁ : E₁ ⊆ Icc 1 n) (hE₂ : E₂ ⊆ Icc 1 n) :
    cyclicShiftIcc n i (E₁ \ E₂) = cyclicShiftIcc n i E₁ \ cyclicShiftIcc n i E₂ := by
  ext x
  by_cases hx : x ∈ Icc 1 n
  · rw [mem_sdiff, mem_cyclicShiftIcc_iff (sdiff_subset.trans hE₁) hx, mem_sdiff,
      mem_cyclicShiftIcc_iff hE₁ hx, mem_cyclicShiftIcc_iff hE₂ hx]
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_image.mp h with ⟨e, he, rfl⟩
      have he' := mem_Icc.mp (hE₁ (sdiff_subset he))
      exact absurd (Nat.cyclicShiftMod_mem_Icc (by omega) i e) hx
    · rcases mem_image.mp (mem_sdiff.mp h).1 with ⟨e, he, rfl⟩
      have he' := mem_Icc.mp (hE₁ he)
      exact absurd (Nat.cyclicShiftMod_mem_Icc (by omega) i e) hx

/-- `Finset.cyclicShiftIcc` commutes with symmetric difference on subsets of `Icc 1 n`. -/
@[simp, grind =]
theorem cyclicShiftIcc_symmDiff {n : ℕ} (i : ℤ) {E₁ E₂ : Finset ℕ}
    (hE₁ : E₁ ⊆ Icc 1 n) (hE₂ : E₂ ⊆ Icc 1 n) :
    cyclicShiftIcc n i (E₁ ∆ E₂) = cyclicShiftIcc n i E₁ ∆ cyclicShiftIcc n i E₂ := by
  rw [Finset.symmDiff_def, Finset.symmDiff_def, cyclicShiftIcc_union,
    cyclicShiftIcc_sdiff i hE₁ hE₂, cyclicShiftIcc_sdiff i hE₂ hE₁]

end Finset

/-! ### 2. Cyclic Equivalence of Nonempty Subsets ($c2_0^{[n]}$) -/

namespace Quasisymmetric

/-- The finite carrier $2_0^{[n]}$ of nonempty subsets of `Finset.Icc 1 n`. -/
abbrev NonemptySubsetIcc (n : ℕ) : Type :=
  {E : Finset ℕ // E ⊆ Finset.Icc 1 n ∧ E.Nonempty}

/-- Canonical finite enumeration of `NonemptySubsetIcc n` as a filtered powerset of `Icc 1 n`. -/
scoped instance instFintypeNonemptySubsetIcc (n : ℕ) : Fintype (NonemptySubsetIcc n) :=
  Fintype.ofEquiv
    {E : Finset ℕ // E ∈ (Finset.Icc 1 n).powerset.filter Finset.Nonempty}
    { toFun := fun x ↦ ⟨x.1, ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp x.2).1,
        (Finset.mem_filter.mp x.2).2⟩⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr x.2.1, x.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Cyclic-shift action on `NonemptySubsetIcc n`. -/
def NonemptySubsetIcc.shift {n : ℕ} (i : ℤ) (E : NonemptySubsetIcc n) : NonemptySubsetIcc n :=
  ⟨Finset.cyclicShiftIcc n i E.1, by
    rcases E.2.2 with ⟨e, he⟩
    have he' := Finset.mem_Icc.mp (E.2.1 he)
    exact ⟨Finset.cyclicShiftIcc_subset_Icc (by omega) i E.1,
      Finset.cyclicShiftIcc_nonempty.mpr E.2.2⟩⟩

@[simp]
theorem NonemptySubsetIcc.coe_shift {n : ℕ} (i : ℤ) (E : NonemptySubsetIcc n) :
    (NonemptySubsetIcc.shift i E).1 = Finset.cyclicShiftIcc n i E.1 := by
  rfl

/-- Two nonempty subsets of `Finset.Icc 1 n` are cyclic shifts of each other if one is obtained
from the other via `Finset.cyclicShiftIcc n i` for some `i : ℤ`. -/
def IsCyclicShiftSubset {n : ℕ} (E₁ E₂ : NonemptySubsetIcc n) : Prop :=
  ∃ i : ℤ, Finset.cyclicShiftIcc n i E₁.1 = E₂.1

/-- Definitional unfolding of `Quasisymmetric.IsCyclicShiftSubset`. -/
theorem isCyclicShiftSubset_def {n : ℕ} (E₁ E₂ : NonemptySubsetIcc n) :
    IsCyclicShiftSubset E₁ E₂ = (∃ i : ℤ, Finset.cyclicShiftIcc n i E₁.1 = E₂.1) := by
  rfl

/-- Equivalence between integer shifts and bounded shifts in `Finset.Icc 1 n`. -/
@[simp, grind =]
theorem isCyclicShiftSubset_iff_exists_mem_Icc {n : ℕ} (E₁ E₂ : NonemptySubsetIcc n) :
    IsCyclicShiftSubset E₁ E₂ ↔
      ∃ k ∈ Finset.Icc 1 n, Finset.cyclicShiftIcc n (k : ℤ) E₁.1 = E₂.1 := by
  rcases E₁.2.2 with ⟨e, he⟩
  have he' := Finset.mem_Icc.mp (E₁.2.1 he)
  have hn : 0 < n := by omega
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨(k : ℤ), hk⟩⟩
  let k := Nat.cyclicShiftMod n i n
  refine ⟨k, Nat.cyclicShiftMod_mem_Icc hn i n, ?_⟩
  have hk_mod : (k : ℤ) % (n : ℤ) = i % (n : ℤ) := by
    calc
      (k : ℤ) % (n : ℤ) = (1 + ((k : ℤ) - 1)) % (n : ℤ) := by congr 1; omega
      _ = (1 + (i + (n : ℤ) - 1) % (n : ℤ)) % (n : ℤ) := by
          rw [Nat.coe_cyclicShiftMod_sub_one hn i n]
      _ = (1 + (i + (n : ℤ) - 1)) % (n : ℤ) := Int.add_emod_emod _ _ _
      _ = (i + 1 * (n : ℤ)) % (n : ℤ) := by congr 1; omega
      _ = i % (n : ℤ) := Int.add_mul_emod_self_right _ _ _
  rw [← Finset.cyclicShiftIcc_emod n (k : ℤ), hk_mod, Finset.cyclicShiftIcc_emod, hi]

@[refl]
theorem IsCyclicShiftSubset.refl {n : ℕ} (E : NonemptySubsetIcc n) : IsCyclicShiftSubset E E :=
  ⟨0, Finset.cyclicShiftIcc_zero E.2.1⟩

@[symm]
theorem IsCyclicShiftSubset.symm {n : ℕ} {E₁ E₂ : NonemptySubsetIcc n}
    (h : IsCyclicShiftSubset E₁ E₂) : IsCyclicShiftSubset E₂ E₁ := by
  rcases h with ⟨i, hi⟩
  exact ⟨-i, by rw [← hi, Finset.cyclicShiftIcc_neg_cancel_left i E₁.2.1]⟩

@[trans]
theorem IsCyclicShiftSubset.trans {n : ℕ} {E₁ E₂ E₃ : NonemptySubsetIcc n}
    (h₁₂ : IsCyclicShiftSubset E₁ E₂) (h₂₃ : IsCyclicShiftSubset E₂ E₃) :
    IsCyclicShiftSubset E₁ E₃ := by
  rcases h₁₂ with ⟨i, hi⟩
  rcases h₂₃ with ⟨j, hj⟩
  exact ⟨j + i, by rw [← hj, ← hi, Finset.cyclicShiftIcc_add j i E₁.1]⟩

/-- Decidability of `IsCyclicShiftSubset`. -/
instance instDecidableRelIsCyclicShiftSubset (n : ℕ) :
    DecidableRel (IsCyclicShiftSubset (n := n)) :=
  fun E₁ E₂ ↦ decidable_of_iff' _ (isCyclicShiftSubset_iff_exists_mem_Icc E₁ E₂)

/-- The cyclic-shift `Setoid` on nonempty subsets of `Finset.Icc 1 n`. -/
@[expose, instance_reducible]
def cyclicShiftSubsetSetoid (n : ℕ) : Setoid (NonemptySubsetIcc n) where
  r := IsCyclicShiftSubset
  iseqv := ⟨IsCyclicShiftSubset.refl, IsCyclicShiftSubset.symm, IsCyclicShiftSubset.trans⟩

attribute [scoped instance] cyclicShiftSubsetSetoid

section
open scoped PaperLib.Quasisymmetric

@[scoped simp]
theorem cyclicShiftSubsetSetoid_rel {n : ℕ} (E₁ E₂ : NonemptySubsetIcc n) :
    (E₁ ≈ E₂) ↔ IsCyclicShiftSubset E₁ E₂ :=
  Iff.rfl

/-- Decidability of cyclic-shift equivalence on nonempty subsets of `[n]`. -/
scoped instance instDecidableRelCyclicShiftSubsetSetoid (n : ℕ) :
    DecidableRel ((· ≈ ·) : NonemptySubsetIcc n → NonemptySubsetIcc n → Prop) :=
  instDecidableRelIsCyclicShiftSubset n

end

/-- The quotient $c2_0^{[n]}$ of nonempty subsets of `[n]` modulo 1-based cyclic shifts. -/
abbrev CyclicNonemptySubset (n : ℕ) : Type :=
  Quotient (cyclicShiftSubsetSetoid n)

instance instDecidableEqCyclicNonemptySubset (n : ℕ) : DecidableEq (CyclicNonemptySubset n) :=
  @Quotient.decidableEq _ (cyclicShiftSubsetSetoid n) (instDecidableRelCyclicShiftSubsetSetoid n)

instance instFintypeCyclicNonemptySubset (n : ℕ) : Fintype (CyclicNonemptySubset n) :=
  @Quotient.fintype _ (instFintypeNonemptySubsetIcc n) (cyclicShiftSubsetSetoid n)
    (instDecidableRelCyclicShiftSubsetSetoid n)

/-! ### 3. Subset-Composition Bijection $\Phi : 2^{[n-1]} \simeq \mathrm{Comp}_n$ -/

/-- Auxiliary equivalence between `{E : Finset ℕ // E ⊆ Finset.Icc 1 m}` and `Finset (Fin m)` via
1-based shifting $j \leftrightarrow j + 1$. -/
def subsetIccEquivFinsetFin (m : ℕ) :
    {E : Finset ℕ // E ⊆ Finset.Icc 1 m} ≃ Finset (Fin m) where
  toFun E := Finset.univ.filter fun j : Fin m ↦ (j : ℕ) + 1 ∈ E.1
  invFun s := ⟨s.image fun j : Fin m ↦ (j : ℕ) + 1, fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  left_inv E := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun hx ↦ ?_⟩
    have hx' := Finset.mem_Icc.mp (E.2 hx)
    exact ⟨⟨x - 1, by omega⟩, by simpa [Nat.sub_add_cancel hx'.1] using hx,
      Nat.sub_add_cancel hx'.1⟩
  right_inv s := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨a, ha, haj⟩ ↦ Fin.ext (by omega : (a : ℕ) = j) ▸ ha, fun hj ↦ ⟨j, hj, rfl⟩⟩

/-- The natural bijection $\Phi : 2^{[n-1]} \xrightarrow{\sim} \mathrm{Comp}_n$ between subsets of
`Finset.Icc 1 (n - 1)` and strong compositions of `n`. -/
def subsetIccCompEquiv (n : ℕ) :
    {E : Finset ℕ // E ⊆ Finset.Icc 1 (n - 1)} ≃ Composition n :=
  (subsetIccEquivFinsetFin (n - 1)).trans
    ((compositionAsSetEquiv n).symm.trans (compositionEquiv n).symm)

/-- Totalized map $\Phi(E \cap [n - 1]) \in \mathrm{Comp}_n$ sending any `E : Finset ℕ` to the
composition of `n` determined by `E ∩ Finset.Icc 1 (n - 1)`. -/
def subsetToComp (n : ℕ) (E : Finset ℕ) : Composition n :=
  subsetIccCompEquiv n ⟨E ∩ Finset.Icc 1 (n - 1), Finset.inter_subset_right⟩

/-- Definitional unfolding of `Quasisymmetric.subsetToComp`. -/
theorem subsetToComp_def (n : ℕ) (E : Finset ℕ) :
    subsetToComp n E =
      subsetIccCompEquiv n ⟨E ∩ Finset.Icc 1 (n - 1), Finset.inter_subset_right⟩ := by
  rfl

/-- Inverse map $\Phi^{-1} : \mathrm{Comp}_n \to \mathrm{Finset}\,\mathbb{N}$ sending a composition
$\alpha = (\alpha_1, \dots, \alpha_{k+1}) \vDash n$ to its set of strict internal prefix sums
$\{\alpha_1, \alpha_1 + \alpha_2, \dots, \alpha_1 + \dots + \alpha_k\} \subseteq [n - 1]$. -/
def compToSubset {n : ℕ} (c : Composition n) : Finset ℕ :=
  ((subsetIccCompEquiv n).symm c).1

/-- Definitional unfolding of `Quasisymmetric.compToSubset`. -/
theorem compToSubset_def {n : ℕ} (c : Composition n) :
    compToSubset c = ((subsetIccCompEquiv n).symm c).1 := by
  rfl

@[simp]
theorem compToSubset_subset_Icc {n : ℕ} (c : Composition n) :
    compToSubset c ⊆ Finset.Icc 1 (n - 1) :=
  ((subsetIccCompEquiv n).symm c).2

theorem subsetIccCompEquiv_apply (n : ℕ)
    (E : {E : Finset ℕ // E ⊆ Finset.Icc 1 (n - 1)}) :
    subsetIccCompEquiv n E = subsetToComp n E.1 := by
  rw [subsetToComp_def]
  exact congrArg (subsetIccCompEquiv n) (Subtype.ext (Finset.inter_eq_left.mpr E.2).symm)

@[simp]
theorem coe_subsetIccCompEquiv_symm_apply {n : ℕ} (c : Composition n) :
    ((subsetIccCompEquiv n).symm c).1 = compToSubset c := by
  rfl

@[simp]
theorem compToSubset_subsetToComp (n : ℕ) (E : Finset ℕ) :
    compToSubset (subsetToComp n E) = E ∩ Finset.Icc 1 (n - 1) := by
  rw [compToSubset_def, subsetToComp_def, Equiv.symm_apply_apply]

theorem compToSubset_subsetToComp_of_subset {n : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 (n - 1)) :
    compToSubset (subsetToComp n E) = E := by
  rw [compToSubset_subsetToComp, Finset.inter_eq_left.mpr hE]

@[simp]
theorem subsetToComp_compToSubset {n : ℕ} (c : Composition n) :
    subsetToComp n (compToSubset c) = c := by
  rw [← subsetIccCompEquiv_apply n ⟨compToSubset c, compToSubset_subset_Icc c⟩]
  have h : (⟨compToSubset c, compToSubset_subset_Icc c⟩ :
      {E : Finset ℕ // E ⊆ Finset.Icc 1 (n - 1)}) = (subsetIccCompEquiv n).symm c := rfl
  rw [h, Equiv.apply_symm_apply]

@[simp]
theorem subsetToComp_inter_Icc (n : ℕ) (E : Finset ℕ) :
    subsetToComp n (E ∩ Finset.Icc 1 (n - 1)) = subsetToComp n E := by
  rw [subsetToComp_def, subsetToComp_def]
  congr 1
  apply Subtype.ext
  change E ∩ Finset.Icc 1 (n - 1) ∩ Finset.Icc 1 (n - 1) = E ∩ Finset.Icc 1 (n - 1)
  rw [Finset.inter_assoc, Finset.inter_self]

/-- Exact characterization of `compToSubset c` as the set of strict internal partial sums
`{c.sizeUpTo 1, ..., c.sizeUpTo (c.length - 1)}`. -/
theorem compToSubset_eq_image_sizeUpTo {n : ℕ} (c : Composition n) :
    compToSubset c = (Finset.Ico 1 c.length).image c.sizeUpTo := by
  by_cases hn : 0 < n
  · rw [compToSubset_def]
    ext x
    simp only [subsetIccCompEquiv, Equiv.symm_trans_apply, compositionEquiv, Equiv.coe_fn_symm_mk,
      Equiv.symm_symm, compositionAsSetEquiv, subsetIccEquivFinsetFin, Equiv.coe_fn_mk,
      Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simp only [Set.toFinset_ofPred, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj_mem : (⟨1 + (j : ℕ), by omega⟩ : Fin (n + 1)) ∈ c.boundaries := hj
      rcases Finset.mem_map.mp hj_mem with ⟨i, _, hi_eq⟩
      have hval : c.sizeUpTo i.1 = (j : ℕ) + 1 := by
        have := congrArg Fin.val hi_eq
        change c.sizeUpTo i.1 = 1 + (j : ℕ) at this
        omega
      have hi0 : i.1 ≠ 0 := fun h0 ↦ by rw [h0, c.sizeUpTo_zero] at hval; omega
      have hil : i.1 < c.length := by
        by_contra hge
        have hlen : i.1 = c.length := by omega
        rw [hlen, c.sizeUpTo_length] at hval; omega
      exact ⟨i.1, ⟨by omega, hil⟩, hval⟩
    · rintro ⟨i, ⟨hi1, hil⟩, rfl⟩
      have hpos : 0 < c.sizeUpTo i :=
        lt_of_lt_of_le (by simpa using c.sizeUpTo_strict_mono (by omega : 0 < c.length))
          (c.monotone_sizeUpTo hi1)
      have hlt_n : c.sizeUpTo i < n := by
        calc
          c.sizeUpTo i < c.sizeUpTo (i + 1) := c.sizeUpTo_strict_mono hil
          _ ≤ c.sizeUpTo c.length := c.monotone_sizeUpTo (by omega)
          _ = n := c.sizeUpTo_length
      refine ⟨⟨c.sizeUpTo i - 1, by omega⟩, ?_, by simp; omega⟩
      simp only [Set.toFinset_ofPred, Finset.mem_filter, Finset.mem_univ, true_and]
      change (⟨1 + (c.sizeUpTo i - 1), by omega⟩ : Fin (n + 1)) ∈ c.boundaries
      refine Finset.mem_map.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      change c.sizeUpTo i = 1 + (c.sizeUpTo i - 1)
      omega
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [c.length_eq_zero.mpr rfl]
    simpa using Finset.subset_empty.mp (by simpa using compToSubset_subset_Icc c)

/-- The number of parts of `subsetToComp n E` is `(E ∩ Finset.Icc 1 (n - 1)).card + 1`. -/
@[simp]
theorem length_subsetToComp {n : ℕ} (hn : 0 < n) (E : Finset ℕ) :
    (subsetToComp n E).length = (E ∩ Finset.Icc 1 (n - 1)).card + 1 := by
  have hc := compToSubset_subsetToComp n E
  rw [compToSubset_eq_image_sizeUpTo] at hc
  set c := subsetToComp n E
  have hinj : Set.InjOn c.sizeUpTo (Finset.Ico 1 c.length) := fun a ha b hb hab ↦ by
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (lt_of_lt_of_le (c.sizeUpTo_strict_mono ha.2)
        (c.monotone_sizeUpTo (by omega))).ne
    · rfl
    · exact absurd hab.symm (lt_of_lt_of_le (c.sizeUpTo_strict_mono hb.2)
        (c.monotone_sizeUpTo (by omega))).ne
  have hcard := congrArg Finset.card hc
  rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at hcard
  have hpos : 0 < c.length := c.length_pos_of_pos hn
  omega

theorem length_subsetToComp_of_subset {n : ℕ} (hn : 0 < n) {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 (n - 1)) :
    (subsetToComp n E).length = E.card + 1 := by
  rw [length_subsetToComp hn, Finset.inter_eq_left.mpr hE]

/-- Consecutive gap list `(e₁ - 0, e₂ - e₁, ..., n - eₖ)` of a sorted subset of `[n - 1]`. -/
def gapBlocksOfSorted (n : ℕ) (s : List ℕ) : List ℕ :=
  List.zipWith (· - ·) (s ++ [n]) (0 :: s)

private theorem length_gapBlocksOfSorted (n : ℕ) (s : List ℕ) :
    (gapBlocksOfSorted n s).length = s.length + 1 := by
  simp [gapBlocksOfSorted]

private theorem sum_take_gapBlocksOfSorted {n : ℕ} {s : List ℕ}
    (hs_pair : List.Pairwise (· < ·) s) (hs_lt : ∀ x ∈ s, x < n) :
    ∀ i (hi : i ≤ s.length + 1),
      ((gapBlocksOfSorted n s).take i).sum = ((0 :: (s ++ [n]))[i]'(by simp; omega)) := by
  have hle_pair : List.Pairwise (· ≤ ·) (0 :: (s ++ [n])) := by
    rw [List.pairwise_cons, List.pairwise_append]
    exact ⟨fun _ _ ↦ Nat.zero_le _, hs_pair.imp le_of_lt, List.pairwise_singleton _ _,
      fun a ha b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact (hs_lt a ha).le⟩
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < (gapBlocksOfSorted n s).length := by rw [length_gapBlocksOfSorted]; omega
    rw [List.sum_take_succ _ _ hi', ih (by omega)]
    simp only [gapBlocksOfSorted, List.getElem_zipWith]
    have h1 : (0 :: s)[i]'(by simp; omega) = (0 :: (s ++ [n]))[i]'(by simp; omega) := by
      change (0 :: s)[i]'(by simp; omega) = ((0 :: s) ++ [n])[i]'(by simp; omega)
      rw [List.getElem_append_left (by simp; omega)]
    have h2 : (s ++ [n])[i]'(by simp; omega) = (0 :: (s ++ [n]))[i + 1]'(by simp; omega) := rfl
    rw [h1, h2]
    exact Nat.add_sub_of_le
      (List.pairwise_iff_getElem.mp hle_pair i (i + 1) (by simp; omega) (by simp; omega) (by omega))

/-- Exact gap characterization of `subsetToComp`: for `s = (E ∩ Icc 1 (n - 1)).sort (· ≤ ·) =
[e₁, ..., eₖ]`, `(subsetToComp n E).blocks` equals `[e₁ - 0, e₂ - e₁, ..., eₖ - eₖ₋₁, n - eₖ]`. -/
theorem blocks_subsetToComp {n : ℕ} (hn : 0 < n) (E : Finset ℕ) :
    (subsetToComp n E).blocks =
      gapBlocksOfSorted n ((E ∩ Finset.Icc 1 (n - 1)).sort (· ≤ ·)) := by
  set F := E ∩ Finset.Icc 1 (n - 1)
  set s := F.sort (· ≤ ·)
  set c := subsetToComp n E
  have hs_pair : List.Pairwise (· < ·) s := F.sortedLT_sort.pairwise
  have hs_lt : ∀ x ∈ s, x < n := fun x hx ↦ by
    have := Finset.mem_Icc.mp (Finset.mem_inter.mp ((F.mem_sort (· ≤ ·)).mp hx)).2; omega
  have hs_len : s.length = F.card := F.length_sort (· ≤ ·)
  have hlen : c.blocks.length = (gapBlocksOfSorted n s).length := by
    rw [c.blocks_length, length_subsetToComp hn, length_gapBlocksOfSorted, hs_len]
  refine List.eq_of_sum_take_eq hlen fun i hi ↦ ?_
  rw [c.blocks_length, length_subsetToComp hn, ← hs_len] at hi
  rw [sum_take_gapBlocksOfSorted hs_pair hs_lt i hi]
  change c.sizeUpTo i = (0 :: (s ++ [n]))[i]'(by simp; omega)
  rcases eq_or_lt_of_le hi with rfl | hilt
  · have hlen_c : c.length = s.length + 1 := by rw [length_subsetToComp hn, hs_len]
    have lhs_eq : c.sizeUpTo (s.length + 1) = n := by rw [← hlen_c, c.sizeUpTo_length]
    rw [lhs_eq]; simp
  · rcases i with _ | j
    · simp
    · have hj : j < s.length := by omega
      have hcs : (Finset.Ico 1 c.length).image c.sizeUpTo = F := by
        rw [← compToSubset_eq_image_sizeUpTo, compToSubset_subsetToComp]
      have hlen_c : c.length = s.length + 1 := by rw [length_subsetToComp hn, hs_len]
      have h_emb : F.orderEmbOfFin rfl ⟨j, by omega⟩ = s[j] :=
        F.orderEmbOfFin_apply rfl ⟨j, by omega⟩
      have h_rhs : (0 :: (s ++ [n]))[j + 1]'(by simp; omega) = s[j] := by
        change ((0 :: s) ++ [n])[j + 1]'(by simp; omega) = s[j]
        rw [List.getElem_append_left (by simp; omega)]; rfl
      rw [h_rhs, ← h_emb]
      let g : Fin F.card ↪o ℕ :=
        OrderEmbedding.ofStrictMono (fun k : Fin F.card ↦ c.sizeUpTo (k.1 + 1)) fun a b hab ↦ by
          change a.1 < b.1 at hab
          exact lt_of_lt_of_le (c.sizeUpTo_strict_mono (by omega))
            (c.monotone_sizeUpTo (by omega))
      have hg_eq : g = F.orderEmbOfFin rfl := by
        refine Finset.orderEmbOfFin_unique' rfl fun k ↦ ?_
        have hmem : c.sizeUpTo (k.1 + 1) ∈ (Finset.Ico 1 c.length).image c.sizeUpTo :=
          Finset.mem_image.mpr ⟨k.1 + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
        rwa [hcs] at hmem
      rw [← hg_eq]; rfl

theorem blocks_subsetToComp_of_subset {n : ℕ} (hn : 0 < n) {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 (n - 1)) :
    (subsetToComp n E).blocks = gapBlocksOfSorted n (E.sort (· ≤ ·)) := by
  rw [blocks_subsetToComp hn, Finset.inter_eq_left.mpr hE]

end Quasisymmetric

/-! ### 4. Cyclic Shifts of Compositions ($\mathrm{cComp}_n$) -/

namespace Composition

/-- Rotate the block list of a strong composition `c : Composition n` cyclically by `k` steps. -/
def rotate {n : ℕ} (c : Composition n) (k : ℕ) : Composition n where
  blocks := c.blocks.rotate k
  blocks_pos hi := c.blocks_pos (List.mem_rotate.mp hi)
  blocks_sum := by rw [(List.rotate_perm c.blocks k).sum_eq, c.blocks_sum]

/-- Definitional unfolding of `(rotate c k).blocks`. -/
@[simp, grind =]
theorem rotate_blocks {n : ℕ} (c : Composition n) (k : ℕ) :
    (rotate c k).blocks = c.blocks.rotate k := by
  rfl

@[simp]
theorem rotate_length {n : ℕ} (c : Composition n) (k : ℕ) :
    (rotate c k).length = c.length :=
  List.length_rotate c.blocks k

@[simp]
theorem rotate_zero {n : ℕ} (c : Composition n) : rotate c 0 = c := by ext1; simp

@[simp]
theorem rotate_rotate {n : ℕ} (c : Composition n) (k m : ℕ) :
    rotate (rotate c k) m = rotate c (k + m) := by ext1; simp [List.rotate_rotate]

@[simp]
theorem rotate_mod {n : ℕ} (c : Composition n) (k : ℕ) :
    rotate c (k % c.length) = rotate c k := by ext1; simp [List.rotate_mod]

@[simp]
theorem rotate_length_self {n : ℕ} (c : Composition n) : rotate c c.length = c := by ext1; simp

/-- Two compositions `c₁, c₂ : Composition n` are cyclic shifts of each other if their block lists
are cyclic rotations (`List.IsRotated c₁.blocks c₂.blocks`). -/
@[expose]
def IsCyclicShift {n : ℕ} (c₁ c₂ : Composition n) : Prop :=
  List.IsRotated c₁.blocks c₂.blocks

/-- Definitional unfolding of `PaperLib.Composition.IsCyclicShift`. -/
theorem isCyclicShift_def {n : ℕ} (c₁ c₂ : Composition n) :
    IsCyclicShift c₁ c₂ = List.IsRotated c₁.blocks c₂.blocks := by
  rfl

/-- `c₁` and `c₂` are cyclic shifts if and only if `∃ k, rotate c₁ k = c₂`. -/
@[grind =]
theorem isCyclicShift_iff {n : ℕ} {c₁ c₂ : Composition n} :
    IsCyclicShift c₁ c₂ ↔ ∃ k : ℕ, rotate c₁ k = c₂ := by
  simp [IsCyclicShift, List.IsRotated, Composition.ext_iff]

@[refl]
theorem IsCyclicShift.refl {n : ℕ} (c : Composition n) : IsCyclicShift c c :=
  List.IsRotated.refl _

@[symm]
theorem IsCyclicShift.symm {n : ℕ} {c₁ c₂ : Composition n} (h : IsCyclicShift c₁ c₂) :
    IsCyclicShift c₂ c₁ :=
  List.IsRotated.symm h

@[trans]
theorem IsCyclicShift.trans {n : ℕ} {c₁ c₂ c₃ : Composition n}
    (h₁₂ : IsCyclicShift c₁ c₂) (h₂₃ : IsCyclicShift c₂ c₃) : IsCyclicShift c₁ c₃ :=
  List.IsRotated.trans h₁₂ h₂₃

theorem IsCyclicShift.length_eq {n : ℕ} {c₁ c₂ : Composition n} (h : IsCyclicShift c₁ c₂) :
    c₁.length = c₂.length :=
  h.perm.length_eq

theorem isCyclicShift_rotate {n : ℕ} (c : Composition n) (k : ℕ) :
    IsCyclicShift c (rotate c k) :=
  isCyclicShift_iff.mpr ⟨k, rfl⟩

/-- Decidability of `PaperLib.Composition.IsCyclicShift`. -/
instance instDecidableRelIsCyclicShift (n : ℕ) : DecidableRel (IsCyclicShift (n := n)) :=
  fun c₁ c₂ ↦ List.isRotatedDecidable c₁.blocks c₂.blocks

/-- The cyclic-rotation `Setoid` on `Composition n`. -/
@[expose, instance_reducible]
def cyclicShiftSetoid (n : ℕ) : Setoid (Composition n) where
  r := IsCyclicShift
  iseqv := ⟨IsCyclicShift.refl, IsCyclicShift.symm, IsCyclicShift.trans⟩

attribute [scoped instance] cyclicShiftSetoid

section
open scoped PaperLib.Composition

@[scoped simp]
theorem cyclicShiftSetoid_rel {n : ℕ} (c₁ c₂ : Composition n) :
    (c₁ ≈ c₂) ↔ IsCyclicShift c₁ c₂ :=
  Iff.rfl

/-- Decidability of cyclic-rotation equivalence on `Composition n`. -/
scoped instance instDecidableRelCyclicShiftSetoid (n : ℕ) :
    DecidableRel ((· ≈ ·) : Composition n → Composition n → Prop) :=
  instDecidableRelIsCyclicShift n

end

end Composition

/-! ### 5. Cyclic Gap Map $\psi$ and Bijection $\Psi : c2_0^{[n]} \simeq \mathrm{cComp}_n$ -/

namespace Quasisymmetric

/-- The quotient $\mathrm{cComp}_n$ of strong compositions of `n` modulo cyclic rotations. -/
abbrev CyclicComposition (n : ℕ) : Type :=
  Quotient (Composition.cyclicShiftSetoid n)

instance instDecidableEqCyclicComposition (n : ℕ) : DecidableEq (CyclicComposition n) :=
  @Quotient.decidableEq _ (Composition.cyclicShiftSetoid n)
    (Composition.instDecidableRelCyclicShiftSetoid n)

instance instFintypeCyclicComposition (n : ℕ) : Fintype (CyclicComposition n) :=
  @Quotient.fintype _ _ (Composition.cyclicShiftSetoid n)
    (Composition.instDecidableRelCyclicShiftSetoid n)

/-- Cyclic gap list `[e₂ - e₁, ..., eₖ - eₖ₋₁, e₁ + n - eₖ]` of a nonempty sorted list
`s = [e₁, ..., eₖ]` in `[1, n]`. -/
def cyclicGapBlocks (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | e₁ :: rest => List.zipWith (· - ·) (rest ++ [e₁ + n]) (e₁ :: rest)

private theorem length_cyclicGapBlocks (n : ℕ) (s : List ℕ) :
    (cyclicGapBlocks n s).length = s.length := by
  cases s <;> simp [cyclicGapBlocks]

/-- Positivity and sum of `cyclicGapBlocks n s` for a nonempty strictly increasing list in
`Finset.Icc 1 n`. -/
theorem cyclicGapBlocks_pos_and_sum {n : ℕ} {s : List ℕ}
    (hs_ne : s ≠ []) (hs_pair : List.Pairwise (· < ·) s)
    (hs_mem : ∀ x ∈ s, x ∈ Finset.Icc 1 n) :
    (∀ b ∈ cyclicGapBlocks n s, 0 < b) ∧ (cyclicGapBlocks n s).sum = n := by
  cases s with
  | nil => exact absurd rfl hs_ne
  | cons e₁ rest =>
    have he₁_bounds := Finset.mem_Icc.mp (hs_mem e₁ List.mem_cons_self)
    rcases List.pairwise_cons.mp hs_pair with ⟨he₁_lt, hrest_pair⟩
    have hlt_pair : List.Pairwise (· < ·) (e₁ :: (rest ++ [e₁ + n])) := by
      rw [List.pairwise_cons, List.pairwise_append]
      refine ⟨fun x hx ↦ ?_, hrest_pair, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact he₁_lt x hx
        · rw [List.mem_singleton] at hx; subst hx; omega
      · rw [List.mem_singleton] at hb; subst hb
        have := Finset.mem_Icc.mp (hs_mem a (List.mem_cons_of_mem _ ha)); omega
    constructor
    · intro b hb
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      simp only [cyclicGapBlocks, List.getElem_zipWith]
      have hlen_r : k < rest.length + 1 := by simpa [cyclicGapBlocks] using hk
      have h1 : (e₁ :: rest)[k]'(by simp; omega) =
          (e₁ :: (rest ++ [e₁ + n]))[k]'(by simp; omega) := by
        change (e₁ :: rest)[k]'(by simp; omega) = ((e₁ :: rest) ++ [e₁ + n])[k]'(by simp; omega)
        rw [List.getElem_append_left (by simp; omega)]
      have hlt := List.pairwise_iff_getElem.mp hlt_pair k (k + 1)
        (by simp; omega) (by simp; omega) (by omega)
      rw [h1]
      change 0 < (e₁ :: (rest ++ [e₁ + n]))[k + 1]'(by simp; omega) -
        (e₁ :: (rest ++ [e₁ + n]))[k]'(by simp; omega)
      omega
    · suffices htake : ∀ i (hi : i ≤ rest.length + 1),
          ((cyclicGapBlocks n (e₁ :: rest)).take i).sum + e₁ =
            (e₁ :: (rest ++ [e₁ + n]))[i]'(by simp; omega) by
        have hfull := htake (rest.length + 1) le_rfl
        rw [List.take_of_length_le (by simp [cyclicGapBlocks])] at hfull
        have hrhs : (e₁ :: (rest ++ [e₁ + n]))[rest.length + 1]'(by simp) = e₁ + n := by simp
        rw [hrhs] at hfull; omega
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have hi' : i < (cyclicGapBlocks n (e₁ :: rest)).length := by simp [cyclicGapBlocks]; omega
        rw [List.sum_take_succ _ _ hi', add_right_comm, ih (by omega)]
        simp only [cyclicGapBlocks, List.getElem_zipWith]
        have h1 : (e₁ :: rest)[i]'(by simp; omega) =
            (e₁ :: (rest ++ [e₁ + n]))[i]'(by simp; omega) := by
          change (e₁ :: rest)[i]'(by simp; omega) = ((e₁ :: rest) ++ [e₁ + n])[i]'(by simp; omega)
          rw [List.getElem_append_left (by simp; omega)]
        have hlt := List.pairwise_iff_getElem.mp hlt_pair i (i + 1)
          (by simp; omega) (by simp; omega) (by omega)
        rw [h1]
        exact Nat.add_sub_of_le hlt.le

/-- The cyclic gap map $\psi : 2_0^{[n]} \to \mathrm{Comp}_n$ sending a nonempty subset
$E = \{e_1 < e_2 < \dots < e_k\} \subseteq [n]$ to the composition
$(e_2 - e_1, \dots, e_k - e_{k-1}, e_1 + n - e_k)$. -/
def nonemptySubsetToComp {n : ℕ} (E : NonemptySubsetIcc n) : Composition n where
  blocks := cyclicGapBlocks n (E.1.sort (· ≤ ·))
  blocks_pos {b} hb :=
    (cyclicGapBlocks_pos_and_sum
      (List.ne_nil_of_length_pos (by rw [E.1.length_sort]; exact Finset.card_pos.mpr E.2.2))
      E.1.sortedLT_sort.pairwise
      (fun x hx ↦ E.2.1 ((E.1.mem_sort (· ≤ ·)).mp hx))).1 b hb
  blocks_sum :=
    (cyclicGapBlocks_pos_and_sum
      (List.ne_nil_of_length_pos (by rw [E.1.length_sort]; exact Finset.card_pos.mpr E.2.2))
      E.1.sortedLT_sort.pairwise
      (fun x hx ↦ E.2.1 ((E.1.mem_sort (· ≤ ·)).mp hx))).2

/-- Definitional unfolding of `(nonemptySubsetToComp E).blocks`. -/
theorem blocks_nonemptySubsetToComp {n : ℕ} (E : NonemptySubsetIcc n) :
    (nonemptySubsetToComp E).blocks = cyclicGapBlocks n (E.1.sort (· ≤ ·)) := by
  rfl

/-- The number of parts of `nonemptySubsetToComp E` equals `E.1.card`. -/
@[simp]
theorem length_nonemptySubsetToComp {n : ℕ} (E : NonemptySubsetIcc n) :
    (nonemptySubsetToComp E).length = E.1.card := by
  change (cyclicGapBlocks n (E.1.sort (· ≤ ·))).length = E.1.card
  rw [length_cyclicGapBlocks, E.1.length_sort]

/-- Explicit evaluation of `Nat.cyclicShiftMod n (-e) x` for `e, x ∈ Finset.Icc 1 n`. -/
private theorem cyclicShiftMod_neg_of_mem_Icc {n e x : ℕ}
    (he : e ∈ Finset.Icc 1 n) (hx : x ∈ Finset.Icc 1 n) :
    Nat.cyclicShiftMod n (-(e : ℤ)) x = if e < x then x - e else x + n - e := by
  have he' := Finset.mem_Icc.mp he
  have hx' := Finset.mem_Icc.mp hx
  have hn : 0 < n := by omega
  rw [Nat.cyclicShiftMod_def, ite_eq_right hn.ne']
  split_ifs with hlt
  · have h1 : -(e : ℤ) + (x : ℤ) - 1 = (x : ℤ) - (e : ℤ) - 1 := by omega
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · have h1 : -(e : ℤ) + (x : ℤ) - 1 = ((x : ℤ) + (n : ℤ) - (e : ℤ) - 1) + (-1) * (n : ℤ) := by
      omega
    rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- Pure list-combinatorial identity connecting the sorted list of `(E - eᵣ) ∩ [n - 1]` and
`r`-step rotation of `cyclicGapBlocks`. -/
private theorem gapBlocksOfSorted_shifted_eq_rotate_cyclicGapBlocks {n : ℕ}
    {s : List ℕ} (hs_pair : List.Pairwise (· < ·) s) (hs_mem : ∀ x ∈ s, x ∈ Finset.Icc 1 n)
    {r : ℕ} (hr : r < s.length) :
    let t := (s.drop (r + 1)).map (fun x ↦ x - s[r]) ++ (s.take r).map (fun x ↦ x + n - s[r])
    List.Pairwise (· < ·) t ∧
      (∀ x ∈ t, x ∈ Finset.Icc 1 (n - 1)) ∧
      gapBlocksOfSorted n t = (cyclicGapBlocks n s).rotate r := by
  intro t
  have hs_lt_idx : ∀ {i j : ℕ} (hi : i < s.length) (hj : j < s.length), i < j → s[i] < s[j] :=
    fun hi hj hij ↦ List.pairwise_iff_getElem.mp hs_pair _ _ hi hj hij
  have hsr_mem := Finset.mem_Icc.mp (hs_mem s[r] (List.getElem_mem hr))
  have ht_sort_mem : List.Pairwise (· < ·) t ∧ ∀ x ∈ t, x ∈ Finset.Icc 1 (n - 1) := by
    have hp1 : List.Pairwise (· < ·) ((s.drop (r + 1)).map (fun x ↦ x - s[r])) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map, List.length_drop] at hi hj
      simp only [List.getElem_map, List.getElem_drop]
      have h1 := hs_lt_idx hr (by omega) (by omega : r < r + 1 + i)
      have h2 := hs_lt_idx (by omega) (by omega) (by omega : r + 1 + i < r + 1 + j)
      omega
    have hp2 : List.Pairwise (· < ·) ((s.take r).map (fun x ↦ x + n - s[r])) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map, List.length_take] at hi hj
      simp only [List.getElem_map, List.getElem_take]
      have h1 := hs_lt_idx (by omega) (by omega) hij
      have _h2 := hs_lt_idx (by omega) hr (by omega : j < r)
      omega
    have hcross : ∀ a ∈ (s.drop (r + 1)).map (fun x ↦ x - s[r]),
        ∀ b ∈ (s.take r).map (fun x ↦ x + n - s[r]), a < b := by
      intro a ha b hb
      rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
      have hxm := Finset.mem_Icc.mp (hs_mem x (List.mem_of_mem_drop hx))
      have hym := Finset.mem_Icc.mp (hs_mem y (List.mem_of_mem_take hy))
      omega
    refine ⟨List.pairwise_append.mpr ⟨hp1, hp2, hcross⟩, fun z hz ↦ ?_⟩
    rcases List.mem_append.mp hz with hz1 | hz2
    · rcases List.mem_map.mp hz1 with ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_drop] at hi
      rw [List.getElem_drop, Finset.mem_Icc]
      have hgt := hs_lt_idx hr (by omega) (by omega : r < r + 1 + i)
      have hxm := Finset.mem_Icc.mp (hs_mem s[r + 1 + i] (List.getElem_mem (by omega)))
      omega
    · rcases List.mem_map.mp hz2 with ⟨y, hy, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_take] at hj
      rw [List.getElem_take, Finset.mem_Icc]
      have hlt := hs_lt_idx (by omega) hr (by omega : j < r)
      have hym := Finset.mem_Icc.mp (hs_mem (s[j]'(by omega)) (List.getElem_mem (by omega)))
      omega
  refine ⟨ht_sort_mem.1, ht_sort_mem.2, ?_⟩
  cases hs_eq : s with
  | nil => rw [hs_eq] at hr; simp at hr
  | cons e₁ rest =>
    set c := s[r]
    set B := s.drop (r + 1)
    set A := s.take r
    have hc_le : ∀ x ∈ B ++ A.map (· + n), c ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with hxB | hxA
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxB
        rw [List.length_drop] at hi
        rw [List.getElem_drop]
        exact (hs_lt_idx hr (by omega) (by omega : r < r + 1 + i)).le
      · rcases List.mem_map.mp hxA with ⟨y, hyA, rfl⟩
        have hym := Finset.mem_Icc.mp (hs_mem y (List.mem_of_mem_take hyA))
        omega
    have ht_eq : t = (B ++ A.map (· + n)).map (· - c) := by
      dsimp only [t, B, A, c]
      rw [List.map_append, List.map_map]; rfl
    have htop_eq : t ++ [n] = (B ++ A.map (· + n) ++ [c + n]).map (· - c) := by
      rw [ht_eq, List.map_append]; simp
    have hbot_eq : 0 :: t = (c :: (B ++ A.map (· + n))).map (· - c) := by
      rw [ht_eq]; simp
    have hzip_shift : gapBlocksOfSorted n t =
        List.zipWith (· - ·) (B ++ A.map (· + n) ++ [c + n]) (c :: (B ++ A.map (· + n))) := by
      rw [gapBlocksOfSorted, htop_eq, hbot_eq]
      set L₁ := B ++ A.map (· + n) ++ [c + n]
      set L₂ := c :: (B ++ A.map (· + n))
      have hlen_zip : L₁.length = L₂.length := by
        simp only [L₁, L₂, List.length_append, List.length_map, List.length_cons, List.length_nil]
      refine List.ext_getElem (by simp [hlen_zip]) fun k hk₁ hk₂ ↦ ?_
      have hk_L₂ : k < L₂.length := by
        simp only [List.length_zipWith, hlen_zip, min_self] at hk₂; exact hk₂
      have hk_L₁ : k < L₁.length := hlen_zip ▸ hk_L₂
      simp only [List.getElem_zipWith, List.getElem_map]
      have hc_le_k : c ≤ L₂[k] := by
        rcases List.mem_cons.mp (List.getElem_mem hk_L₂) with h_eq | hk_mem
        · omega
        · exact hc_le _ hk_mem
      have _hc_le_k1 : c ≤ L₁[k] := by
        rcases List.mem_append.mp (List.getElem_mem hk_L₁) with hk_mem | hk_end
        · exact hc_le _ hk_mem
        · rw [List.mem_singleton] at hk_end; omega
      omega
    rw [hzip_shift]
    change _ = (List.zipWith (· - ·) (rest ++ [e₁ + n]) (e₁ :: rest)).rotate r
    rcases r with _ | r'
    · have hA : A = [] := by simp [A]
      have hc_e1 : c = e₁ := by simp [c, hs_eq]
      have hB : B = rest := by simp [B, hs_eq]
      simp [hA, hc_e1, hB]
    · have hr'_lt : r' < rest.length := by simp [hs_eq] at hr; omega
      have hA : A = e₁ :: rest.take r' := by simp [A, hs_eq]
      have hc_eq : c = rest[r'] := by simp [c, hs_eq]
      have hB : B = rest.drop (r' + 1) := by simp [B, hs_eq]
      have hrot1 : (rest ++ [e₁ + n]).rotate (r' + 1) =
          (B ++ [e₁ + n]) ++ (rest.take r' ++ [c]) := by
        rw [List.rotate_eq_drop_append_take (by simp; omega),
          List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
          List.take_succ_eq_append_getElem hr'_lt, ← hB, ← hc_eq]
      have hrot2 : (e₁ :: rest).rotate (r' + 1) = (c :: B) ++ (e₁ :: rest.take r') := by
        rw [List.rotate_eq_drop_append_take (by simp; omega)]
        have hdrop_split : rest.drop r' = c :: B := by
          rw [hc_eq, hB]; exact (List.cons_getElem_drop_succ (h := hr'_lt)).symm
        change rest.drop r' ++ (e₁ :: rest.take r') = (c :: B) ++ (e₁ :: rest.take r')
        rw [hdrop_split]
      rw [List.zipWith_rotate_distrib (· - ·) (rest ++ [e₁ + n]) (e₁ :: rest) (r' + 1) (by simp),
        hrot1, hrot2]
      have hlhs_split : B ++ A.map (· + n) ++ [c + n] =
          (B ++ [e₁ + n]) ++ (rest.take r' ++ [c]).map (· + n) := by
        rw [hA]; simp [List.append_assoc]
      have hlhs_bot : c :: (B ++ A.map (· + n)) =
          (c :: B) ++ (e₁ :: rest.take r').map (· + n) := by
        rw [hA]; simp
      rw [hlhs_split, hlhs_bot, List.zipWith_append (by simp), List.zipWith_append (by simp)]
      congr 1
      set U := rest.take r' ++ [c]
      set V := e₁ :: rest.take r'
      have hUV : U.length = V.length := by simp [U, V]
      refine List.ext_getElem (by simp [hUV]) fun j hj₁ hj₂ ↦ ?_
      simp only [List.getElem_zipWith, List.getElem_map]
      omega

private theorem sort_cyclicShiftIcc_neg_inter_Icc {n : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 n) {r : ℕ} (hr : r < (E.sort (· ≤ ·)).length) :
    let s := E.sort (· ≤ ·)
    ((Finset.cyclicShiftIcc n (-(s[r] : ℤ)) E) ∩ Finset.Icc 1 (n - 1)).sort (· ≤ ·) =
      (s.drop (r + 1)).map (fun x ↦ x - s[r]) ++ (s.take r).map (fun x ↦ x + n - s[r]) := by
  intro s
  have hr' : r < s.length := hr
  have hs_pair : List.Pairwise (· < ·) s := E.sortedLT_sort.pairwise
  have hs_lt_idx : ∀ {i j : ℕ} (hi : i < s.length) (hj : j < s.length), i < j → s[i] < s[j] :=
    fun hi hj hij ↦ List.pairwise_iff_getElem.mp hs_pair _ _ hi hj hij
  have hs_mem : ∀ x ∈ s, x ∈ Finset.Icc 1 n := fun x hx ↦ hE ((E.mem_sort (· ≤ ·)).mp hx)
  obtain ⟨ht_pair, ht_mem, _⟩ :=
    gapBlocksOfSorted_shifted_eq_rotate_cyclicGapBlocks hs_pair hs_mem hr'
  set t := (s.drop (r + 1)).map (fun x ↦ x - s[r]) ++ (s.take r).map (fun x ↦ x + n - s[r])
  set F := Finset.cyclicShiftIcc n (-(s[r] : ℤ)) E ∩ Finset.Icc 1 (n - 1)
  have ht_nodup : t.Nodup := ht_pair.nodup
  have ht_toFinset : t.toFinset = F := by
    ext y
    rw [List.mem_toFinset]
    constructor
    · intro hy
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ?_, ht_mem y hy⟩
      rcases List.mem_append.mp hy with hy1 | hy2
      · rcases List.mem_map.mp hy1 with ⟨x, hx, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_drop] at hi
        rw [List.getElem_drop]
        have hx_in_E : s[r + 1 + i] ∈ E := (E.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        refine ⟨s[r + 1 + i], hx_in_E, ?_⟩
        rw [cyclicShiftMod_neg_of_mem_Icc (hs_mem _ (List.getElem_mem hr')) (hE hx_in_E),
          ite_eq_left (hs_lt_idx hr' (by omega) (by omega : r < r + 1 + i))]
      · rcases List.mem_map.mp hy2 with ⟨x, hx, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have htake_len : (s.take r).length = r := List.length_take_of_le hr'.le
        rw [htake_len] at hj
        rw [List.getElem_take]
        have hx_in_E : s[j]'(by omega) ∈ E := (E.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        refine ⟨s[j]'(by omega), hx_in_E, ?_⟩
        have hlt := hs_lt_idx (by omega : j < s.length) hr' hj
        have hnot : ¬ s[r] < s[j]'(by omega) := not_lt.mpr hlt.le
        rw [cyclicShiftMod_neg_of_mem_Icc (hs_mem _ (List.getElem_mem hr')) (hE hx_in_E),
          ite_eq_right hnot]
    · intro hy
      rcases Finset.mem_inter.mp hy with ⟨hy_sh, hy_Icc⟩
      rcases Finset.mem_image.mp hy_sh with ⟨x, hxE, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((E.mem_sort (· ≤ ·)).mpr hxE)
      have hj' : j < s.length := hj
      have hsr_Icc := hs_mem s[r] (List.getElem_mem hr')
      have hsr_pos := Finset.mem_Icc.mp hsr_Icc
      rcases lt_trichotomy j r with hlt | rfl | hgt
      · have hsj_lt := hs_lt_idx hj' hr' hlt
        have hnot : ¬ s[r] < s[j] := not_lt.mpr hsj_lt.le
        rw [cyclicShiftMod_neg_of_mem_Icc hsr_Icc (hE hxE), ite_eq_right hnot]
        exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_take_iff_getElem.mpr
          ⟨j, by omega, rfl⟩))
      · rw [Nat.cyclicShiftMod_neg_self (by omega)] at hy_Icc
        have := Finset.mem_Icc.mp hy_Icc; omega
      · have hsr_lt := hs_lt_idx hr' hj' hgt
        rw [cyclicShiftMod_neg_of_mem_Icc hsr_Icc (hE hxE), ite_eq_left hsr_lt]
        refine List.mem_append_left _ (List.mem_map_of_mem ?_)
        exact List.mem_drop_iff_getElem.mpr ⟨j - (r + 1), by omega, by congr 1; omega⟩
  rw [← ht_toFinset]
  exact (List.toFinset_sort (· ≤ ·) ht_nodup).mpr (ht_pair.imp le_of_lt)

/-- **Bridge between $\psi$ and $\Phi$**: for `0 < n`, `E ⊆ Finset.Icc 1 n`, and the `r`-th element
`e = (E.sort (· ≤ ·))[r]` (`0 ≤ r < E.card`), shifting `E` by `-e` and applying `subsetToComp`
yields `Composition.rotate (nonemptySubsetToComp E) r`. -/
theorem subsetToComp_cyclicShiftIcc_neg_getElem {n : ℕ} (hn : 0 < n) {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 n) {r : ℕ} (hr : r < (E.sort (· ≤ ·)).length) :
    let e := (E.sort (· ≤ ·))[r]
    subsetToComp n (Finset.cyclicShiftIcc n (-(e : ℤ)) E) =
      Composition.rotate (nonemptySubsetToComp
        ⟨E, hE, ⟨e, (E.mem_sort (· ≤ ·)).mp (List.getElem_mem hr)⟩⟩) r := by
  intro e
  ext1
  rw [blocks_subsetToComp hn, Composition.rotate_blocks, blocks_nonemptySubsetToComp,
    sort_cyclicShiftIcc_neg_inter_Icc hE hr]
  exact (gapBlocksOfSorted_shifted_eq_rotate_cyclicGapBlocks
    E.sortedLT_sort.pairwise (fun x hx ↦ hE ((E.mem_sort (· ≤ ·)).mp hx)) hr).2.2

/-- Index-free version of the $\psi$–$\Phi$ bridge: for every `e ∈ E` (`E ⊆ Finset.Icc 1 n`),
`subsetToComp n (Finset.cyclicShiftIcc n (-e) E)` equals
`Composition.rotate (nonemptySubsetToComp ...) r` at `r = (E.sort (· ≤ ·)).idxOf e < E.card`. -/
theorem subsetToComp_cyclicShiftIcc_neg_mem {n : ℕ} (hn : 0 < n) {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 n) {e : ℕ} (he : e ∈ E) :
    let r := (E.sort (· ≤ ·)).idxOf e
    r < E.card ∧
      subsetToComp n (Finset.cyclicShiftIcc n (-(e : ℤ)) E) =
        Composition.rotate (nonemptySubsetToComp ⟨E, hE, ⟨e, he⟩⟩) r := by
  intro r
  have hr_lt : r < (E.sort (· ≤ ·)).length :=
    List.idxOf_lt_length_of_mem ((E.mem_sort (· ≤ ·)).mpr he)
  have hr_card : r < E.card := by rwa [E.length_sort] at hr_lt
  have hget : (E.sort (· ≤ ·))[r] = e := List.getElem_idxOf hr_lt
  refine ⟨hr_card, ?_⟩
  have hmain := subsetToComp_cyclicShiftIcc_neg_getElem hn hE hr_lt
  dsimp only at hmain
  have hsub : (⟨E, hE, ⟨(E.sort (· ≤ ·))[r],
      (E.mem_sort (· ≤ ·)).mp (List.getElem_mem hr_lt)⟩⟩ : NonemptySubsetIcc n) =
      ⟨E, hE, ⟨e, he⟩⟩ := rfl
  rw [hsub, hget] at hmain
  exact hmain

/-- Bijective enumeration of rotations (for AGRR Lemma 2.5): mapping `r ∈ Finset.range E.card` to
`(E.sort (· ≤ ·))[r]` identifies the multiset over `e ∈ E` of
`subsetToComp n (Finset.cyclicShiftIcc n (-e) E)` with the `E.card` rotations of
`nonemptySubsetToComp E`. -/
theorem image_subsetToComp_cyclicShiftIcc_neg {n : ℕ} (hn : 0 < n) (E : NonemptySubsetIcc n) :
    E.1.val.map (fun e : ℕ ↦ subsetToComp n (Finset.cyclicShiftIcc n (-(e : ℤ)) E.1)) =
      (Multiset.range E.1.card).map (fun r ↦ Composition.rotate (nonemptySubsetToComp E) r) := by
  have hsort : (E.1.sort (· ≤ ·) : Multiset ℕ) = E.1.val := E.1.sort_eq (· ≤ ·)
  have hlen : (E.1.sort (· ≤ ·)).length = E.1.card := E.1.length_sort (· ≤ ·)
  rw [← hsort, ← hlen]
  change (((E.1.sort (· ≤ ·)).map fun e : ℕ ↦
      subsetToComp n (Finset.cyclicShiftIcc n (-(e : ℤ)) E.1)) : Multiset (Composition n)) =
    (((List.range (E.1.sort (· ≤ ·)).length).map fun r ↦
      Composition.rotate (nonemptySubsetToComp E) r) : Multiset (Composition n))
  congr 1
  refine List.ext_getElem (by simp) fun r hr₁ hr₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact subsetToComp_cyclicShiftIcc_neg_getElem hn E.2.1 (by simpa using hr₁)

/-- Equivariance of `nonemptySubsetToComp`: cyclic-shift-equivalent nonempty subsets map to
cyclic-shift-equivalent compositions. -/
theorem isCyclicShift_nonemptySubsetToComp {n : ℕ} (hn : 0 < n) {E₁ E₂ : NonemptySubsetIcc n}
    (h : IsCyclicShiftSubset E₁ E₂) :
    Composition.IsCyclicShift (nonemptySubsetToComp E₁) (nonemptySubsetToComp E₂) := by
  rcases h with ⟨i, hi⟩
  rcases E₂.2.2 with ⟨e₂, he₂⟩
  let e₁ := Nat.cyclicShiftMod n (-i) e₂
  have he₁ : e₁ ∈ E₁.1 :=
    (Finset.mem_cyclicShiftIcc_iff E₁.2.1 (E₂.2.1 he₂)).mp (hi ▸ he₂)
  have hshift_eq : Finset.cyclicShiftIcc n (-(e₁ : ℤ)) E₁.1 =
      Finset.cyclicShiftIcc n (-(e₂ : ℤ)) E₂.1 := by
    rw [← hi, Finset.cyclicShiftIcc_add]
    have hmod : (-(e₂ : ℤ) + i) % (n : ℤ) = (-(e₁ : ℤ)) % (n : ℤ) := by
      have h1 : (e₁ : ℤ) % (n : ℤ) = (-i + (e₂ : ℤ)) % (n : ℤ) := by
        calc
          (e₁ : ℤ) % (n : ℤ) = (1 + ((e₁ : ℤ) - 1)) % (n : ℤ) := by congr 1; omega
          _ = (1 + (-i + (e₂ : ℤ) - 1) % (n : ℤ)) % (n : ℤ) := by
              rw [Nat.coe_cyclicShiftMod_sub_one hn (-i) e₂]
          _ = (1 + (-i + (e₂ : ℤ) - 1)) % (n : ℤ) := Int.add_emod_emod _ _ _
          _ = (-i + (e₂ : ℤ)) % (n : ℤ) := by congr 1; omega
      calc
        (-(e₂ : ℤ) + i) % (n : ℤ) = ((-1) * ((-i + (e₂ : ℤ)) % (n : ℤ))) % (n : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; omega
        _ = ((-1) * ((e₁ : ℤ) % (n : ℤ))) % (n : ℤ) := by rw [h1]
        _ = (-(e₁ : ℤ)) % (n : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; omega
    rw [← Finset.cyclicShiftIcc_emod n (-(e₂ : ℤ) + i), hmod, Finset.cyclicShiftIcc_emod]
  have hb₁ := (subsetToComp_cyclicShiftIcc_neg_mem hn E₁.2.1 he₁).2
  have hb₂ := (subsetToComp_cyclicShiftIcc_neg_mem hn E₂.2.1 he₂).2
  let r₁ := (E₁.1.sort (· ≤ ·)).idxOf e₁
  let r₂ := (E₂.1.sort (· ≤ ·)).idxOf e₂
  have hrot_eq : Composition.rotate (nonemptySubsetToComp E₁) r₁ =
      Composition.rotate (nonemptySubsetToComp E₂) r₂ :=
    hb₁.symm.trans (hshift_eq ▸ hb₂)
  exact (Composition.isCyclicShift_rotate _ r₁).trans
    (hrot_eq ▸ (Composition.isCyclicShift_rotate _ r₂).symm)

/-- Converse injectivity on cyclic equivalence classes: if `nonemptySubsetToComp E₁` and
`nonemptySubsetToComp E₂` are cyclic rotations, then `E₁` and `E₂` are cyclic shifts in `[n]`. -/
theorem isCyclicShiftSubset_of_isCyclicShift_nonemptySubsetToComp {n : ℕ} (hn : 0 < n)
    {E₁ E₂ : NonemptySubsetIcc n}
    (h : Composition.IsCyclicShift (nonemptySubsetToComp E₁) (nonemptySubsetToComp E₂)) :
    IsCyclicShiftSubset E₁ E₂ := by
  rcases E₂.2.2 with ⟨e₂, he₂⟩
  have hb₂ := (subsetToComp_cyclicShiftIcc_neg_mem hn E₂.2.1 he₂).2
  let r₂ := (E₂.1.sort (· ≤ ·)).idxOf e₂
  rcases Composition.isCyclicShift_iff.mp h with ⟨k, hk⟩
  let r₁ := (k + r₂) % E₁.1.card
  have hr₁_lt : r₁ < (E₁.1.sort (· ≤ ·)).length := by
    rw [E₁.1.length_sort]; exact Nat.mod_lt _ (Finset.card_pos.mpr E₁.2.2)
  have hrot_eq : Composition.rotate (nonemptySubsetToComp E₁) r₁ =
      Composition.rotate (nonemptySubsetToComp E₂) r₂ := by
    dsimp only [r₁]
    rw [← length_nonemptySubsetToComp E₁, Composition.rotate_mod,
      ← Composition.rotate_rotate, hk]
  let e₁ := (E₁.1.sort (· ≤ ·))[r₁]
  have hb₁ := subsetToComp_cyclicShiftIcc_neg_getElem hn E₁.2.1 hr₁_lt
  have hsub_eq : subsetToComp n (Finset.cyclicShiftIcc n (-(e₁ : ℤ)) E₁.1) =
      subsetToComp n (Finset.cyclicShiftIcc n (-(e₂ : ℤ)) E₂.1) :=
    hb₁.trans (hrot_eq.trans hb₂.symm)
  have hinter_eq : Finset.cyclicShiftIcc n (-(e₁ : ℤ)) E₁.1 ∩ Finset.Icc 1 (n - 1) =
      Finset.cyclicShiftIcc n (-(e₂ : ℤ)) E₂.1 ∩ Finset.Icc 1 (n - 1) := by
    simpa using congrArg compToSubset hsub_eq
  have he₁_mem : e₁ ∈ E₁.1 := (E₁.1.mem_sort (· ≤ ·)).mp (List.getElem_mem hr₁_lt)
  have hn_mem₁ : n ∈ Finset.cyclicShiftIcc n (-(e₁ : ℤ)) E₁.1 :=
    Finset.mem_image.mpr ⟨e₁, he₁_mem, Nat.cyclicShiftMod_neg_self hn e₁⟩
  have hn_mem₂ : n ∈ Finset.cyclicShiftIcc n (-(e₂ : ℤ)) E₂.1 :=
    Finset.mem_image.mpr ⟨e₂, he₂, Nat.cyclicShiftMod_neg_self hn e₂⟩
  have hdecomp : ∀ {S : Finset ℕ}, S ⊆ Finset.Icc 1 n → n ∈ S →
      S = (S ∩ Finset.Icc 1 (n - 1)) ∪ {n} := fun {S} hS hnS ↦ by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun h ↦ h.1) fun h ↦ h ▸ hnS⟩
    have := Finset.mem_Icc.mp (hS hx)
    exact eq_or_ne x n |>.elim Or.inr fun hne ↦ Or.inl ⟨hx, by omega, by omega⟩
  have hfull_eq : Finset.cyclicShiftIcc n (-(e₁ : ℤ)) E₁.1 =
      Finset.cyclicShiftIcc n (-(e₂ : ℤ)) E₂.1 := by
    rw [hdecomp (Finset.cyclicShiftIcc_subset_Icc hn _ _) hn_mem₁,
      hdecomp (Finset.cyclicShiftIcc_subset_Icc hn _ _) hn_mem₂, hinter_eq]
  refine ⟨(e₂ : ℤ) - (e₁ : ℤ), ?_⟩
  rw [sub_eq_add_neg, ← Finset.cyclicShiftIcc_add, hfull_eq,
    Finset.cyclicShiftIcc_neg_cancel_right (e₂ : ℤ) E₂.2.1]

/-- Auxiliary map sending a strong composition `c : Composition n` (`0 < n`) to the nonempty
subset `compToSubset c ∪ {n} ∈ 2_0^{[n]}`. -/
def compToNonemptySubset {n : ℕ} (hn : 0 < n) (c : Composition n) : NonemptySubsetIcc n :=
  ⟨compToSubset c ∪ {n},
    Finset.union_subset
      ((compToSubset_subset_Icc c).trans (Finset.Icc_subset_Icc_right (Nat.sub_le n 1)))
      (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)),
    ⟨n, Finset.mem_union_right _ (Finset.mem_singleton_self n)⟩⟩

/-- Auxiliary right-inverse equivalence witness: `nonemptySubsetToComp` maps `compToNonemptySubset`
to a cyclic shift of `c`. -/
theorem isCyclicShift_nonemptySubsetToComp_compToNonemptySubset {n : ℕ} (hn : 0 < n)
    (c : Composition n) :
    Composition.IsCyclicShift (nonemptySubsetToComp (compToNonemptySubset hn c)) c := by
  let E := compToNonemptySubset hn c
  have hn_mem : n ∈ E.1 := Finset.mem_union_right _ (Finset.mem_singleton_self n)
  have hrot := (subsetToComp_cyclicShiftIcc_neg_mem hn E.2.1 hn_mem).2
  have hshift_n : Finset.cyclicShiftIcc n (-(n : ℤ)) E.1 = E.1 := by
    rw [← Finset.cyclicShiftIcc_emod, Int.neg_emod_self, Finset.cyclicShiftIcc_zero E.2.1]
  have hinter : E.1 ∩ Finset.Icc 1 (n - 1) = compToSubset c := by
    ext x
    simp only [E, compToNonemptySubset, Finset.mem_inter, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_Icc]
    refine ⟨?_, fun hx ↦ ⟨Or.inl hx, Finset.mem_Icc.mp (compToSubset_subset_Icc c hx)⟩⟩
    rintro ⟨hx | rfl, _, hle⟩
    · exact hx
    · omega
  have hsub : subsetToComp n (Finset.cyclicShiftIcc n (-(n : ℤ)) E.1) = c := by
    rw [hshift_n, ← subsetToComp_inter_Icc n E.1, hinter, subsetToComp_compToSubset c]
  exact Composition.isCyclicShift_iff.mpr ⟨_, hrot.symm.trans hsub⟩

/-- `compToNonemptySubset` respects cyclic shifts of compositions. -/
theorem isCyclicShiftSubset_compToNonemptySubset {n : ℕ} (hn : 0 < n)
    {c₁ c₂ : Composition n} (h : Composition.IsCyclicShift c₁ c₂) :
    IsCyclicShiftSubset (compToNonemptySubset hn c₁) (compToNonemptySubset hn c₂) :=
  isCyclicShiftSubset_of_isCyclicShift_nonemptySubsetToComp hn <|
    (isCyclicShift_nonemptySubsetToComp_compToNonemptySubset hn c₁).trans <|
      h.trans (isCyclicShift_nonemptySubsetToComp_compToNonemptySubset hn c₂).symm

/-- The induced bijection $\Psi : c2_0^{[n]} \xrightarrow{\sim} \mathrm{cComp}_n$ between cyclic
equivalence classes of nonempty subsets of `[n]` and cyclic equivalence classes of compositions of
`n`. -/
def cyclicSubsetCompEquiv {n : ℕ} (hn : 0 < n) :
    CyclicNonemptySubset n ≃ CyclicComposition n where
  toFun := Quotient.map nonemptySubsetToComp fun _ _ h ↦
    isCyclicShift_nonemptySubsetToComp hn h
  invFun := Quotient.map (compToNonemptySubset hn) fun _ _ h ↦
    isCyclicShiftSubset_compToNonemptySubset hn h
  left_inv := Quotient.ind fun E ↦ Quotient.sound <|
    isCyclicShiftSubset_of_isCyclicShift_nonemptySubsetToComp hn
      (isCyclicShift_nonemptySubsetToComp_compToNonemptySubset hn (nonemptySubsetToComp E))
  right_inv := Quotient.ind fun c ↦ Quotient.sound <|
    isCyclicShift_nonemptySubsetToComp_compToNonemptySubset hn c

@[simp]
theorem cyclicSubsetCompEquiv_mk {n : ℕ} (hn : 0 < n) (E : NonemptySubsetIcc n) :
    cyclicSubsetCompEquiv hn ⟦E⟧ = ⟦nonemptySubsetToComp E⟧ := by
  rfl

@[simp]
theorem cyclicSubsetCompEquiv_symm_mk {n : ℕ} (hn : 0 < n) (c : Composition n) :
    (cyclicSubsetCompEquiv hn).symm ⟦c⟧ = ⟦compToNonemptySubset hn c⟧ := by
  rfl

/-! ### 6. Concrete Benchmark Sanity Checks ($n = 4$) -/

/-- Shifting `{2, 4} ⊆ [4]` by `+1` yields `{1, 3}`. -/
theorem cyclicShiftIcc_four_two_four :
    Finset.cyclicShiftIcc 4 1 ({2, 4} : Finset ℕ) = {1, 3} := by
  decide

private theorem sort_one_three : ({1, 3} : Finset ℕ).sort (· ≤ ·) = [1, 3] := by
  have h1 : ([1, 3] : List ℕ).Nodup := by decide
  have h2 : List.Pairwise (· ≤ ·) [1, 3] := by decide
  simpa using (List.toFinset_sort (· ≤ ·) h1).mpr h2

/-- For $n = 4$ and $E = \{1, 3\} \subseteq [3]$, $\Phi(\{1, 3\}) = (1, 2, 1)$. -/
theorem blocks_subsetToComp_four_one_three :
    (subsetToComp 4 ({1, 3} : Finset ℕ)).blocks = [1, 2, 1] := by
  rw [blocks_subsetToComp_of_subset (by decide) (by decide), sort_one_three]
  rfl

/-- For $n = 4$ and $E = \{1, 3\} \in 2_0^{[4]}$, $\psi(\{1, 3\}) = (2, 2)$. -/
theorem blocks_nonemptySubsetToComp_four_one_three :
    (nonemptySubsetToComp
      (⟨{1, 3}, by decide, ⟨1, by decide⟩⟩ : NonemptySubsetIcc 4)).blocks = [2, 2] := by
  rw [blocks_nonemptySubsetToComp, sort_one_three]
  rfl

/-- In $c2_0^{[4]}$, `{1, 3}` and `{2, 4}` represent the same cyclic shift class, whereas `{1, 2}`
lies in a distinct class. -/
theorem cyclicNonemptySubset_four_equiv_and_ne :
    (⟦⟨{2, 4}, by decide, ⟨2, by decide⟩⟩⟧ : CyclicNonemptySubset 4) =
      ⟦⟨{1, 3}, by decide, ⟨1, by decide⟩⟩⟧ ∧
    (⟦⟨{1, 2}, by decide, ⟨1, by decide⟩⟩⟧ : CyclicNonemptySubset 4) ≠
      ⟦⟨{1, 3}, by decide, ⟨1, by decide⟩⟩⟧ := by
  refine ⟨Quotient.sound ⟨1, cyclicShiftIcc_four_two_four⟩, fun h ↦ ?_⟩
  have hrel : IsCyclicShiftSubset (n := 4) ⟨{1, 2}, by decide, ⟨1, by decide⟩⟩
      ⟨{1, 3}, by decide, ⟨1, by decide⟩⟩ := Quotient.exact h
  rw [isCyclicShiftSubset_iff_exists_mem_Icc] at hrel
  revert hrel
  decide

end Quasisymmetric

end PaperLib
