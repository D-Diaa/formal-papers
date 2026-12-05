module

public import PaperLib.Combinatorics.SetFamily.SeparatingHash.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Multi-Coordinate Perfect Hashing and Ternary Trifference Codes

Foundational theory, translation averaging, structural recursions, and exact small-length witnesses
for generalized $m$-trifference codes and multi-coordinate perfect hash families.

## Main definitions

* `PaperLib.HashFamily.IsPerfectHashFamilyWithDist`: multi-coordinate `t`-perfect hash family
  requiring at least `m` injective coordinates on every `t`-element subset of columns, generalizing
  `PaperLib.HashFamily.IsPerfectHashFamily` (`m = 1`).
* `PaperLib.HashFamily.TrifferAt`, `PaperLib.HashFamily.trifferCount`,
  `PaperLib.HashFamily.IsTrifferent`: coordinatewise three-way distinction, trifference count,
  and generalized `m`-trifferent sets over arbitrary alphabets, with `ZMod 3` characterizations,
  `Finset` coercion APIs, and translation invariance.
* `PaperLib.HashFamily.trifferentNumber`, `PaperLib.HashFamily.trifferentNumberWithin`: extremal
  sizes `T(n, m)` and `T_S(n, m)` with attainment, `sSup` characterizations, and monotonicity.

## Main results

* `PaperLib.HashFamily.trifferentNumber_mul_card_le_trifferentNumberWithin_mul_pow` and
  `PaperLib.HashFamily.trifferentNumber_div_pow_le_trifferentNumberWithin_div_card`: translation
  averaging (`S`-set) bounds.
* `PaperLib.HashFamily.trifferentNumber_self`, `PaperLib.HashFamily.trifferentNumber_le_sub_one`,
  `PaperLib.HashFamily.trifferentNumber_div_one_le`,
  `PaperLib.HashFamily.two_mul_trifferentNumber_le_three_mul_sub_one`,
  `PaperLib.HashFamily.two_thirds_trifferentNumber_le_sub_one`: elementary recursions for `T(n, m)`.
* `PaperLib.HashFamily.trifferentNumber_one_one`, `PaperLib.HashFamily.trifferentNumber_two_one`,
  `PaperLib.HashFamily.trifferentNumber_three_one`,
  `PaperLib.HashFamily.exists_isTrifferent_nontrivial`,
  `PaperLib.HashFamily.exists_not_isTrifferent_nontrivial`: concrete `[Nontrivial]` exact values
  and separation witnesses.

## References

* J. Körner and K. Marton, *New Bounds for Perfect Hashing via Information Theory*, European J.
  Combin. (1988), doi:10.1016/s0195-6698(88)80048-9.
* S. Bhandari and A. Khetan, *Improved Upper Bound for the Size of a Trifferent Code*,
  Combinatorica (2024), doi:10.1007/s00493-024-00130-2.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2008,
  doi:10.1002/9780470277331.
-/

public section

open Finset Function

namespace PaperLib.HashFamily

/-! ### Multi-coordinate perfect hash families -/

section PerfectWithDist

variable {ι α : Type*}

/-- A finite set `F` of columns is a `t`-perfect hash family with distance `m` if every
`t`-element subset `S ⊆ F` has at least `m` coordinates on which evaluation is injective on `S`. -/
def IsPerfectHashFamilyWithDist (F : Finset (ι → α)) (t m : ℕ) : Prop :=
  ∀ S ⊆ F, S.card = t →
    ∃ I : Finset ι, I.card = m ∧ ∀ i ∈ I, Set.InjOn (fun c ↦ c i) (S : Set (ι → α))

/-- Unfolding lemma for `PaperLib.HashFamily.IsPerfectHashFamilyWithDist`. -/
theorem isPerfectHashFamilyWithDist_def (F : Finset (ι → α)) (t m : ℕ) :
    IsPerfectHashFamilyWithDist F t m ↔
      ∀ S ⊆ F, S.card = t →
        ∃ I : Finset ι, I.card = m ∧ ∀ i ∈ I, Set.InjOn (fun c ↦ c i) (S : Set (ι → α)) := by
  rfl

/-- Characterization of `IsPerfectHashFamilyWithDist` via filtered coordinate cardinality. -/
theorem isPerfectHashFamilyWithDist_iff_card_filter [Fintype ι]
    (F : Finset (ι → α)) (t m : ℕ) :
    IsPerfectHashFamilyWithDist F t m ↔
      ∀ S ⊆ F, S.card = t →
        let _ := Classical.propDecidable
        m ≤ #(Finset.univ.filter fun i : ι ↦ Set.InjOn (fun c ↦ c i) (S : Set (ι → α))) := by
  let _ := Classical.propDecidable
  refine ⟨fun h S hS hcard ↦ ?_, fun h S hS hcard ↦ ?_⟩
  · obtain ⟨I, hIcard, hI⟩ := h S hS hcard
    rw [← hIcard]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI i hi⟩
  · obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (h S hS hcard)
    exact ⟨I, hIcard, fun i hi ↦ (Finset.mem_filter.mp (hIsub hi)).2⟩

/-- Downward closure of `IsPerfectHashFamilyWithDist` in the column family. -/
theorem IsPerfectHashFamilyWithDist.mono {F F' : Finset (ι → α)} {t m : ℕ}
    (hF : IsPerfectHashFamilyWithDist F t m) (hsub : F' ⊆ F) :
    IsPerfectHashFamilyWithDist F' t m :=
  fun S hS hcard ↦ hF S (hS.trans hsub) hcard

/-- Monotonicity of `IsPerfectHashFamilyWithDist` in the separation parameter `m`. -/
theorem IsPerfectHashFamilyWithDist.mono_dist {F : Finset (ι → α)} {t m₁ m₂ : ℕ}
    (hF : IsPerfectHashFamilyWithDist F t m₂) (hm : m₁ ≤ m₂) :
    IsPerfectHashFamilyWithDist F t m₁ := fun S hS hcard ↦ by
  obtain ⟨I, hIcard, hI⟩ := hF S hS hcard
  obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq (hIcard ▸ hm)
  exact ⟨I', hI'card, fun i hi ↦ hI i (hI'sub hi)⟩

/-- Every hash family is a `t`-perfect hash family with distance `0`. -/
@[simp]
theorem isPerfectHashFamilyWithDist_zero (F : Finset (ι → α)) (t : ℕ) :
    IsPerfectHashFamilyWithDist F t 0 :=
  fun _ _ _ ↦ ⟨∅, Finset.card_empty, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- Distance-`1` multi-coordinate `t`-perfect hashing is equivalent to `IsPerfectHashFamily`. -/
@[simp, grind =]
theorem isPerfectHashFamilyWithDist_one_iff (F : Finset (ι → α)) (t : ℕ) :
    IsPerfectHashFamilyWithDist F t 1 ↔ IsPerfectHashFamily F t := by
  rw [isPerfectHashFamily_def, isPerfectHashFamilyWithDist_def]
  constructor
  · intro h S hS hcard
    obtain ⟨I, hIcard, hI⟩ := h S hS hcard
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hIcard
    exact ⟨i, hI i (hi ▸ Finset.mem_singleton_self i)⟩
  · intro h S hS hcard
    obtain ⟨i, hi⟩ := h S hS hcard
    exact ⟨{i}, Finset.card_singleton i, fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hi⟩

end PerfectWithDist

/-! ### Ternary trifference predicates and properties -/

section TrifferCore

variable {ι α : Type*}

/-- Words `x, y, z : ι → α` triffer at `i` if `x i`, `y i`, and `z i` are pairwise distinct. -/
def TrifferAt (x y z : ι → α) (i : ι) : Prop := x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i

/-- Unfolding lemma for `PaperLib.HashFamily.TrifferAt`. -/
theorem trifferAt_def (x y z : ι → α) (i : ι) :
    TrifferAt x y z i ↔ x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i := by
  rfl

/-- Symmetry of `TrifferAt` in the first two arguments. -/
theorem TrifferAt.symm₁₂ {x y z : ι → α} {i : ι} (h : TrifferAt x y z i) : TrifferAt y x z i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Symmetry of `TrifferAt` in the last two arguments. -/
theorem TrifferAt.symm₂₃ {x y z : ι → α} {i : ι} (h : TrifferAt x y z i) : TrifferAt x z y i :=
  ⟨h.2.2, h.2.1.symm, h.1⟩

/-- Symmetry of `TrifferAt` in the first and third arguments. -/
theorem TrifferAt.symm₁₃ {x y z : ι → α} {i : ι} (h : TrifferAt x y z i) : TrifferAt z y x i :=
  ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

/-- Commutativity of `TrifferAt` in the first two arguments. -/
theorem trifferAt_comm₁₂ (x y z : ι → α) (i : ι) : TrifferAt x y z i ↔ TrifferAt y x z i :=
  ⟨TrifferAt.symm₁₂, TrifferAt.symm₁₂⟩

/-- Commutativity of `TrifferAt` in the last two arguments. -/
theorem trifferAt_comm₂₃ (x y z : ι → α) (i : ι) : TrifferAt x y z i ↔ TrifferAt x z y i :=
  ⟨TrifferAt.symm₂₃, TrifferAt.symm₂₃⟩

/-- Commutativity of `TrifferAt` in the first and third arguments. -/
theorem trifferAt_comm₁₃ (x y z : ι → α) (i : ι) : TrifferAt x y z i ↔ TrifferAt z y x i :=
  ⟨TrifferAt.symm₁₃, TrifferAt.symm₁₃⟩

/-- Left translation preserves `TrifferAt` in any additive group. -/
@[simp]
theorem trifferAt_add_left [AddGroup α] (v x y z : ι → α) (i : ι) :
    TrifferAt (v + x) (v + y) (v + z) i ↔ TrifferAt x y z i := by
  simp only [trifferAt_def, Pi.add_apply, ne_eq, add_right_inj]

private lemma zmod3_triff_iff_univ (a b c : ZMod 3) :
    (a ≠ b ∧ b ≠ c ∧ a ≠ c) ↔ ({a, b, c} : Set (ZMod 3)) = Set.univ := by
  have hcov : ∀ x y z w : ZMod 3, x ≠ y ∧ y ≠ z ∧ x ≠ z → w = x ∨ w = y ∨ w = z := by decide
  have hne : ∀ x y z : ZMod 3, (∀ w : ZMod 3, w = x ∨ w = y ∨ w = z) → x ≠ y ∧ y ≠ z ∧ x ≠ z := by
    decide
  refine ⟨fun h ↦ ?_, fun h ↦ hne a b c fun w ↦ ?_⟩
  · ext w; simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcov a b c w h
  · have hw : w ∈ ({a, b, c} : Set (ZMod 3)) := h ▸ Set.mem_univ w
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hw

private lemma zmod3_triff_iff_ne_sum (a b c : ZMod 3) :
    (a ≠ b ∧ b ≠ c ∧ a ≠ c) ↔ (a ≠ b ∧ a + b + c = 0) := by
  revert a b c; decide

/-- Over `ZMod 3`, three words triffer at `i` iff their values at `i` cover `ZMod 3`. -/
theorem trifferAt_zmod3_iff_set_eq_univ (x y z : ι → ZMod 3) (i : ι) :
    TrifferAt x y z i ↔ ({x i, y i, z i} : Set (ZMod 3)) = Set.univ :=
  zmod3_triff_iff_univ (x i) (y i) (z i)

/-- Over `ZMod 3`, if `x, y, z` triffer at `i` then `x i + y i + z i = 0`. -/
theorem TrifferAt.zmod3_sum_eq_zero {x y z : ι → ZMod 3} {i : ι} (h : TrifferAt x y z i) :
    x i + y i + z i = 0 := ((zmod3_triff_iff_ne_sum (x i) (y i) (z i)).mp h).2

/-- Over `ZMod 3`, `x, y, z` triffer at `i` iff `x i ≠ y i` and `x i + y i + z i = 0`. -/
theorem trifferAt_zmod3_iff_ne_and_sum_eq_zero (x y z : ι → ZMod 3) (i : ι) :
    TrifferAt x y z i ↔ x i ≠ y i ∧ x i + y i + z i = 0 :=
  zmod3_triff_iff_ne_sum (x i) (y i) (z i)

/-- Over `ZMod 3`, given `x i ≠ y i`, `x, y, z` triffer at `i` iff `x i + y i + z i = 0`. -/
theorem trifferAt_zmod3_iff_sum_eq_zero_of_ne {x y z : ι → ZMod 3} {i : ι} (hne : x i ≠ y i) :
    TrifferAt x y z i ↔ x i + y i + z i = 0 :=
  (trifferAt_zmod3_iff_ne_and_sum_eq_zero x y z i).trans (and_iff_right hne)

/-- The number of coordinates `i : ι` at which `x, y, z : ι → α` triffer. -/
def trifferCount [Fintype ι] [DecidableEq α] (x y z : ι → α) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i).card

/-- Unfolding lemma for `PaperLib.HashFamily.trifferCount`. -/
theorem trifferCount_def [Fintype ι] [DecidableEq α] (x y z : ι → α) :
    trifferCount x y z = (Finset.univ.filter fun i ↦ x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i).card := by
  rfl

/-- `trifferCount x y z` in terms of `TrifferAt`. -/
theorem trifferCount_eq_card_filter_trifferAt [Fintype ι] [DecidableEq α] (x y z : ι → α) :
    trifferCount x y z =
      let _ := Classical.propDecidable; (Finset.univ.filter fun i ↦ TrifferAt x y z i).card := by
  rw [trifferCount_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, trifferAt_def]

/-- `trifferCount x y z` is at most `Fintype.card ι`. -/
theorem trifferCount_le_card [Fintype ι] [DecidableEq α] (x y z : ι → α) :
    trifferCount x y z ≤ Fintype.card ι :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Symmetry of `trifferCount` in the first two arguments. -/
theorem trifferCount_comm₁₂ [Fintype ι] [DecidableEq α] (x y z : ι → α) :
    trifferCount x y z = trifferCount y x z := by
  simp only [trifferCount_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

/-- Symmetry of `trifferCount` in the last two arguments. -/
theorem trifferCount_comm₂₃ [Fintype ι] [DecidableEq α] (x y z : ι → α) :
    trifferCount x y z = trifferCount x z y := by
  simp only [trifferCount_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

/-- Symmetry of `trifferCount` in the first and third arguments. -/
theorem trifferCount_comm₁₃ [Fintype ι] [DecidableEq α] (x y z : ι → α) :
    trifferCount x y z = trifferCount z y x := by
  simp only [trifferCount_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

@[simp] theorem trifferCount_self_left [Fintype ι] [DecidableEq α] (x z : ι → α) :
    trifferCount x x z = 0 := by simp [trifferCount_def]

@[simp] theorem trifferCount_self_mid [Fintype ι] [DecidableEq α] (x y : ι → α) :
    trifferCount x y y = 0 := by simp [trifferCount_def]

@[simp] theorem trifferCount_self_right [Fintype ι] [DecidableEq α] (x y : ι → α) :
    trifferCount x y x = 0 := by simp [trifferCount_def]

/-- Left translation invariance of `trifferCount` in an additive group. -/
@[simp]
theorem trifferCount_add_left [Fintype ι] [AddGroup α] [DecidableEq α] (v x y z : ι → α) :
    trifferCount (v + x) (v + y) (v + z) = trifferCount x y z := by
  simp [trifferCount_def, Pi.add_apply]

/-- Positivity of `trifferCount` is equivalent to the existence of a triffering coordinate. -/
theorem trifferCount_pos_iff [Fintype ι] [DecidableEq α] (x y z : ι → α) :
    0 < trifferCount x y z ↔ ∃ i : ι, TrifferAt x y z i := by
  rw [trifferCount_def, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and, trifferAt_def]

/-- A set `C : Set (ι → α)` is *`m`-trifferent* if any three pairwise distinct words in `C`
triffer in at least `m` coordinates. -/
def IsTrifferent [Fintype ι] (C : Set (ι → α)) (m : ℕ) : Prop :=
  let _ := Classical.decEq α
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z → m ≤ trifferCount x y z

/-- Unfolding lemma for `PaperLib.HashFamily.IsTrifferent` using `Classical.decEq`. -/
theorem isTrifferent_def [Fintype ι] (C : Set (ι → α)) (m : ℕ) :
    IsTrifferent C m ↔
      let _ := Classical.decEq α
      ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z → m ≤ trifferCount x y z := by
  rfl

private lemma trifferCount_congr_decidable [Fintype ι] (inst₁ inst₂ : DecidableEq α)
    (x y z : ι → α) : @trifferCount ι α _ inst₁ x y z = @trifferCount ι α _ inst₂ x y z := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- Logical characterization of `PaperLib.HashFamily.IsTrifferent` with `[DecidableEq α]`. -/
@[grind =]
theorem isTrifferent_iff [Fintype ι] [DecidableEq α] (C : Set (ι → α)) (m : ℕ) :
    IsTrifferent C m ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z → m ≤ trifferCount x y z := by
  simp only [isTrifferent_def]
  simp_rw [trifferCount_congr_decidable (Classical.decEq α) inferInstance]

/-- `Finset` coercion characterization of `PaperLib.HashFamily.IsTrifferent`. -/
@[simp, grind =]
theorem isTrifferent_coe [Fintype ι] [DecidableEq α] (F : Finset (ι → α)) (m : ℕ) :
    IsTrifferent (F : Set (ι → α)) m ↔
      ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x ≠ y → y ≠ z → x ≠ z → m ≤ trifferCount x y z := by
  simpa only [Finset.mem_coe] using isTrifferent_iff (F : Set (ι → α)) m

/-- Decidability of `IsTrifferent (F : Set (ι → α)) m` for finite sets `F`. -/
instance IsTrifferent.instDecidable [Fintype ι] [DecidableEq α]
    {F : Finset (ι → α)} {m : ℕ} : Decidable (IsTrifferent (F : Set (ι → α)) m) :=
  decidable_of_iff
    (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x ≠ y → y ≠ z → x ≠ z → m ≤ trifferCount x y z)
    (isTrifferent_coe F m).symm

/-- Downward closure of `IsTrifferent` under subsets. -/
theorem IsTrifferent.mono [Fintype ι] {C₁ C₂ : Set (ι → α)} {m : ℕ}
    (hC₂ : IsTrifferent C₂ m) (hsub : C₁ ⊆ C₂) : IsTrifferent C₁ m :=
  fun x hx y hy z hz ↦ hC₂ x (hsub hx) y (hsub hy) z (hsub hz)

/-- Monotonicity of `IsTrifferent` in the separation parameter `m`. -/
theorem IsTrifferent.mono_dist [Fintype ι] {C : Set (ι → α)} {m₁ m₂ : ℕ}
    (hC : IsTrifferent C m₂) (hm : m₁ ≤ m₂) : IsTrifferent C m₁ :=
  fun x hx y hy z hz hxy hyz hxz ↦ hm.trans (hC x hx y hy z hz hxy hyz hxz)

@[simp] theorem isTrifferent_zero [Fintype ι] (C : Set (ι → α)) : IsTrifferent C 0 :=
  fun _ _ _ _ _ _ _ _ _ ↦ Nat.zero_le _

@[simp] theorem isTrifferent_empty [Fintype ι] (m : ℕ) : IsTrifferent (∅ : Set (ι → α)) m :=
  fun _ hx ↦ False.elim hx

@[simp] theorem isTrifferent_singleton [Fintype ι] (x : ι → α) (m : ℕ) :
    IsTrifferent ({x} : Set (ι → α)) m := fun _ ha _ hb _ _ hab ↦ by
  rw [Set.mem_singleton_iff] at ha hb; exact False.elim (hab (ha.trans hb.symm))

@[simp] theorem isTrifferent_pair [Fintype ι] (x y : ι → α) (m : ℕ) :
    IsTrifferent ({x, y} : Set (ι → α)) m := fun _ ha _ hb _ hc hab hbc hac ↦ by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp_all

/-- Any `Finset` of size at most `2` is vacuously `m`-trifferent for all `m`. -/
theorem isTrifferent_of_card_le_two [Fintype ι] {F : Finset (ι → α)} (hF : F.card ≤ 2) (m : ℕ) :
    IsTrifferent (F : Set (ι → α)) m := by
  classical
  intro x hx y hy z hz hxy hyz hxz
  have hsub : ({x, y, z} : Finset (ι → α)) ⊆ F := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact Finset.mem_coe.mp ‹_›
  have h3 : ({x, y, z} : Finset (ι → α)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]; simp [hxy, hxz]
  have hle := Finset.card_le_card hsub; omega

private lemma injOn_triple_iff_trifferAt {x y z : ι → α} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (i : ι) :
    Set.InjOn (fun c : ι → α ↦ c i) ({x, y, z} : Set (ι → α)) ↔ TrifferAt x y z i := by
  simp only [Set.InjOn, Set.mem_insert_iff, Set.mem_singleton_iff, trifferAt_def]
  refine ⟨fun hinj ↦ ⟨fun h ↦ hxy (hinj (.inl rfl) (.inr (.inl rfl)) h),
    fun h ↦ hyz (hinj (.inr (.inl rfl)) (.inr (.inr rfl)) h),
    fun h ↦ hxz (hinj (.inl rfl) (.inr (.inr rfl)) h)⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ a ha b hb hab
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | rfl | exact False.elim (h1 hab) | exact False.elim (h1 hab.symm) |
      exact False.elim (h2 hab) | exact False.elim (h2 hab.symm) |
      exact False.elim (h3 hab) | exact False.elim (h3 hab.symm)

/-- For finite sets of columns, `m`-trifference coincides with
`IsPerfectHashFamilyWithDist F 3 m`. -/
theorem isTrifferent_coe_iff_isPerfectHashFamilyWithDist [Fintype ι] (F : Finset (ι → α))
    (m : ℕ) : IsTrifferent (F : Set (ι → α)) m ↔ IsPerfectHashFamilyWithDist F 3 m := by
  classical
  rw [isTrifferent_coe, isPerfectHashFamilyWithDist_iff_card_filter]
  refine ⟨fun h S hS hcard ↦ ?_, fun h x hx y hy z hz hxy hyz hxz ↦ ?_⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    refine (h x (hS (by simp)) y (hS (by simp)) z (hS (by simp)) hxy hyz hxz).trans_eq ?_
    rw [trifferCount_def]; congr 1; ext i
    simpa [Finset.coe_insert, Finset.coe_singleton, trifferAt_def] using
      (injOn_triple_iff_trifferAt hxy hyz hxz i).symm
  · let S : Finset (ι → α) := {x, y, z}
    have hSsub : S ⊆ F := fun w hw ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]; simp [hxy, hxz]
    refine (h S hSsub hScard).trans_eq ?_
    rw [trifferCount_def]; congr 1; ext i
    simpa [S, Finset.coe_insert, Finset.coe_singleton, trifferAt_def] using
      injOn_triple_iff_trifferAt hxy hyz hxz i

/-- For finite sets of columns, `1`-trifference coincides with `IsPerfectHashFamily F 3`. -/
theorem isTrifferent_coe_one_iff_isPerfectHashFamily [Fintype ι] (F : Finset (ι → α)) :
    IsTrifferent (F : Set (ι → α)) 1 ↔ IsPerfectHashFamily F 3 := by
  rw [isTrifferent_coe_iff_isPerfectHashFamilyWithDist, isPerfectHashFamilyWithDist_one_iff]

/-- Left translation preserves `IsTrifferent` in any additive group. -/
theorem IsTrifferent.add_left [Fintype ι] [AddGroup α] {C : Set (ι → α)} {m : ℕ}
    (hC : IsTrifferent C m) (v : ι → α) : IsTrifferent ((v + ·) '' C) m := by
  classical
  rw [isTrifferent_iff] at hC ⊢
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz
  rw [trifferCount_add_left]
  exact hC x hx y hy z hz (fun h ↦ hxy (congrArg (v + ·) h))
    (fun h ↦ hyz (congrArg (v + ·) h)) (fun h ↦ hxz (congrArg (v + ·) h))

/-- Left translation invariance of `IsTrifferent`. -/
theorem isTrifferent_image_add_left [Fintype ι] [AddGroup α] (v : ι → α) (C : Set (ι → α))
    (m : ℕ) : IsTrifferent ((v + ·) '' C) m ↔ IsTrifferent C m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_left v⟩
  have hback := h.add_left (-v)
  have himg : (-v + ·) '' ((v + ·) '' C) = C := by ext x; simp
  rwa [himg] at hback

/-- Preimage left translation invariance of `IsTrifferent` (simp-normal form). -/
@[simp]
theorem isTrifferent_preimage_add_left [Fintype ι] [AddGroup α] (v : ι → α) (C : Set (ι → α))
    (m : ℕ) : IsTrifferent ((v + ·) ⁻¹' C) m ↔ IsTrifferent C m := by
  have himg : (v + ·) ⁻¹' C = (-v + ·) '' C := by
    ext x
    exact ⟨fun hx ↦ ⟨v + x, hx, by simp⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [himg]
  exact isTrifferent_image_add_left (-v) C m

end TrifferCore

/-! ### Extremal trifference numbers and translation averaging -/

section ExtremalTrifference

/-- The generalized ternary `m`-trifference number `T(n, m)`: the largest cardinality of an
`m`-trifferent subset of `Fin n → ZMod 3`. -/
noncomputable def trifferentNumber (n m : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Fin n → ZMod 3),
    F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m}

/-- Unfolding lemma for `PaperLib.HashFamily.trifferentNumber`. -/
theorem trifferentNumber_def (n m : ℕ) :
    trifferentNumber n m =
      sSup {k : ℕ | ∃ F : Finset (Fin n → ZMod 3),
        F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m} := by
  rfl

/-- Realizable cardinalities of `m`-trifferent sets in `Fin n → ZMod 3` are at most `3 ^ n`. -/
theorem bddAbove_trifferentNumber (n m : ℕ) :
    BddAbove {k : ℕ | ∃ F : Finset (Fin n → ZMod 3),
      F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m} :=
  ⟨3 ^ n, fun _ ⟨F, h, _⟩ ↦ h ▸ (Finset.card_le_card (Finset.subset_univ F)).trans
    (by simp [ZMod.card])⟩

/-- Realizable cardinalities of `m`-trifferent sets in `Fin n → ZMod 3` contain `0`. -/
theorem nonempty_trifferentNumber (n m : ℕ) :
    {k : ℕ | ∃ F : Finset (Fin n → ZMod 3),
      F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m}.Nonempty :=
  ⟨0, ∅, Finset.card_empty, by simp⟩

/-- Every `m`-trifferent `Finset` in `Fin n → ZMod 3` has size at most `trifferentNumber n m`. -/
theorem IsTrifferent.card_le_trifferentNumber {n m : ℕ} {F : Finset (Fin n → ZMod 3)}
    (hF : IsTrifferent (F : Set (Fin n → ZMod 3)) m) : F.card ≤ trifferentNumber n m :=
  le_csSup (bddAbove_trifferentNumber n m) ⟨F, rfl, hF⟩

/-- Every `m`-trifferent `Set` in `Fin n → ZMod 3` (including `Submodule`s) has `ncard` at most
`trifferentNumber n m`. -/
theorem IsTrifferent.ncard_le_trifferentNumber {n m : ℕ} {C : Set (Fin n → ZMod 3)}
    (hC : IsTrifferent C m) : C.ncard ≤ trifferentNumber n m := by
  classical
  have hfin : C.Finite := Set.toFinite C
  have hcoe : (hfin.toFinset : Set (Fin n → ZMod 3)) = C := Set.Finite.coe_toFinset hfin
  have hcard : C.ncard = hfin.toFinset.card := by
    calc C.ncard = (hfin.toFinset : Set (Fin n → ZMod 3)).ncard := by rw [hcoe]
      _ = hfin.toFinset.card := Set.ncard_coe_finset hfin.toFinset
  rw [hcard]; rw [← hcoe] at hC; exact hC.card_le_trifferentNumber

/-- Attainment of `trifferentNumber n m` by a finite `m`-trifferent set. -/
theorem exists_card_eq_trifferentNumber (n m : ℕ) :
    ∃ F : Finset (Fin n → ZMod 3),
      F.card = trifferentNumber n m ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m :=
  Nat.sSup_mem (nonempty_trifferentNumber n m) (bddAbove_trifferentNumber n m)

/-- Characterization of lower bounds on `trifferentNumber n m`. -/
theorem le_trifferentNumber_iff (n m k : ℕ) :
    k ≤ trifferentNumber n m ↔
      ∃ F : Finset (Fin n → ZMod 3), F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m := by
  refine ⟨fun hk ↦ ?_, fun ⟨F, hcard, hF⟩ ↦ hcard ▸ hF.card_le_trifferentNumber⟩
  obtain ⟨F, hcard, hF⟩ := exists_card_eq_trifferentNumber n m
  obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq (hcard ▸ hk)
  exact ⟨F', hF'card, hF.mono (Finset.coe_subset.mpr hF'sub)⟩

/-- `Set.ncard` supremum characterization of `trifferentNumber n m`. -/
theorem trifferentNumber_eq_sSup_ncard (n m : ℕ) :
    trifferentNumber n m =
      sSup {k : ℕ | ∃ C : Set (Fin n → ZMod 3), C.ncard = k ∧ IsTrifferent C m} := by
  classical
  have hset : {k : ℕ | ∃ F : Finset (Fin n → ZMod 3),
      F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m} =
      {k : ℕ | ∃ C : Set (Fin n → ZMod 3), C.ncard = k ∧ IsTrifferent C m} := by
    ext k
    refine ⟨fun ⟨F, h, hF⟩ ↦ ⟨_, h ▸ Set.ncard_coe_finset F, hF⟩, fun ⟨C, h, hC⟩ ↦ ?_⟩
    have hfin : C.Finite := Set.toFinite C
    refine ⟨hfin.toFinset, ?_, by rwa [Set.Finite.coe_toFinset]⟩
    rw [← h, ← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset]
  rw [trifferentNumber_def, hset]

/-- Trivial upper bound `trifferentNumber n m ≤ 3 ^ n`. -/
theorem trifferentNumber_le_pow (n m : ℕ) : trifferentNumber n m ≤ 3 ^ n := by
  obtain ⟨F, hcard, _⟩ := exists_card_eq_trifferentNumber n m
  exact hcard ▸ (Finset.card_le_card (Finset.subset_univ F)).trans (by simp [ZMod.card])

/-- Antitonicity of `trifferentNumber n m` in the distance parameter `m`. -/
theorem trifferentNumber_anti_dist (n : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    trifferentNumber n m₂ ≤ trifferentNumber n m₁ := by
  obtain ⟨F, hcard, hF⟩ := exists_card_eq_trifferentNumber n m₂
  exact hcard ▸ (hF.mono_dist hm).card_le_trifferentNumber

/-- For `m = 0`, all `3 ^ n` ternary words form a `0`-trifferent set. -/
@[simp, grind =]
theorem trifferentNumber_zero_dist (n : ℕ) : trifferentNumber n 0 = 3 ^ n := by
  refine le_antisymm (trifferentNumber_le_pow n 0) ?_
  simpa [ZMod.card] using
    @IsTrifferent.card_le_trifferentNumber n 0 Finset.univ (isTrifferent_zero _)

/-- For `m = 1`, `trifferentNumber n 1` equals `maxPerfectSize n 3 3`. -/
theorem trifferentNumber_eq_maxPerfectSize (n : ℕ) :
    trifferentNumber n 1 = maxPerfectSize n 3 3 := by
  simp only [trifferentNumber_def, maxPerfectSize_def,
    isTrifferent_coe_one_iff_isPerfectHashFamily]
  rfl

/-- Relative generalized `m`-trifference number `T_S(n, m)` restricted to subsets of `S`. -/
noncomputable def trifferentNumberWithin {n : ℕ} (S : Finset (Fin n → ZMod 3)) (m : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Fin n → ZMod 3),
    F ⊆ S ∧ F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m}

/-- Unfolding lemma for `PaperLib.HashFamily.trifferentNumberWithin`. -/
theorem trifferentNumberWithin_def {n : ℕ} (S : Finset (Fin n → ZMod 3)) (m : ℕ) :
    trifferentNumberWithin S m =
      sSup {k : ℕ | ∃ F : Finset (Fin n → ZMod 3),
        F ⊆ S ∧ F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m} := by
  rfl

/-- Realizable cardinalities of `m`-trifferent subsets of `S` are bounded above by `S.card`. -/
theorem bddAbove_trifferentNumberWithin {n : ℕ} (S : Finset (Fin n → ZMod 3)) (m : ℕ) :
    BddAbove {k : ℕ | ∃ F : Finset (Fin n → ZMod 3),
      F ⊆ S ∧ F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m} :=
  ⟨S.card, fun _ ⟨_, hFS, h, _⟩ ↦ h ▸ Finset.card_le_card hFS⟩

/-- Realizable cardinalities of `m`-trifferent subsets of `S` contain `0`. -/
theorem nonempty_trifferentNumberWithin {n : ℕ} (S : Finset (Fin n → ZMod 3)) (m : ℕ) :
    {k : ℕ | ∃ F : Finset (Fin n → ZMod 3),
      F ⊆ S ∧ F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset S, Finset.card_empty, by simp⟩

/-- Every `m`-trifferent subset `F ⊆ S` has size at most `trifferentNumberWithin S m`. -/
theorem IsTrifferent.card_le_trifferentNumberWithin {n m : ℕ} {S F : Finset (Fin n → ZMod 3)}
    (hFS : F ⊆ S) (hF : IsTrifferent (F : Set (Fin n → ZMod 3)) m) :
    F.card ≤ trifferentNumberWithin S m :=
  le_csSup (bddAbove_trifferentNumberWithin S m) ⟨F, hFS, rfl, hF⟩

/-- Attainment of `trifferentNumberWithin S m` by a subset `F ⊆ S`. -/
theorem exists_subset_card_eq_trifferentNumberWithin {n : ℕ}
    (S : Finset (Fin n → ZMod 3)) (m : ℕ) :
    ∃ F : Finset (Fin n → ZMod 3),
      F ⊆ S ∧ F.card = trifferentNumberWithin S m ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m :=
  Nat.sSup_mem (nonempty_trifferentNumberWithin S m) (bddAbove_trifferentNumberWithin S m)

/-- Characterization of lower bounds on `trifferentNumberWithin S m`. -/
theorem le_trifferentNumberWithin_iff {n : ℕ} (S : Finset (Fin n → ZMod 3)) (m k : ℕ) :
    k ≤ trifferentNumberWithin S m ↔
      ∃ F : Finset (Fin n → ZMod 3),
        F ⊆ S ∧ F.card = k ∧ IsTrifferent (F : Set (Fin n → ZMod 3)) m := by
  refine ⟨fun hk ↦ ?_, fun ⟨F, hFS, hcard, hF⟩ ↦ hcard ▸ hF.card_le_trifferentNumberWithin hFS⟩
  obtain ⟨F, hFS, hcard, hF⟩ := exists_subset_card_eq_trifferentNumberWithin S m
  obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq (hcard ▸ hk)
  exact ⟨F', hF'sub.trans hFS, hF'card, hF.mono (Finset.coe_subset.mpr hF'sub)⟩

/-- Upper bound `trifferentNumberWithin S m ≤ S.card`. -/
theorem trifferentNumberWithin_le_card {n : ℕ} (S : Finset (Fin n → ZMod 3)) (m : ℕ) :
    trifferentNumberWithin S m ≤ S.card := by
  obtain ⟨F, hFS, hcard, _⟩ := exists_subset_card_eq_trifferentNumberWithin S m
  exact hcard ▸ Finset.card_le_card hFS

/-- Monotonicity of `trifferentNumberWithin` in the host set `S`. -/
theorem trifferentNumberWithin_mono {n : ℕ} {S₁ S₂ : Finset (Fin n → ZMod 3)} (hS : S₁ ⊆ S₂)
    (m : ℕ) : trifferentNumberWithin S₁ m ≤ trifferentNumberWithin S₂ m := by
  obtain ⟨F, hFS₁, hcard, hF⟩ := exists_subset_card_eq_trifferentNumberWithin S₁ m
  exact hcard ▸ hF.card_le_trifferentNumberWithin (hFS₁.trans hS)

/-- Antitonicity of `trifferentNumberWithin` in the distance parameter `m`. -/
theorem trifferentNumberWithin_anti_dist {n : ℕ} (S : Finset (Fin n → ZMod 3)) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) : trifferentNumberWithin S m₂ ≤ trifferentNumberWithin S m₁ := by
  obtain ⟨F, hFS, hcard, hF⟩ := exists_subset_card_eq_trifferentNumberWithin S m₂
  exact hcard ▸ (hF.mono_dist hm).card_le_trifferentNumberWithin hFS

@[simp, grind =]
theorem trifferentNumberWithin_empty (n m : ℕ) :
    trifferentNumberWithin (∅ : Finset (Fin n → ZMod 3)) m = 0 :=
  Nat.eq_zero_of_le_zero ((trifferentNumberWithin_le_card _ _).trans_eq Finset.card_empty)

@[simp, grind =]
theorem trifferentNumberWithin_univ (n m : ℕ) :
    trifferentNumberWithin (Finset.univ : Finset (Fin n → ZMod 3)) m = trifferentNumber n m := by
  simp only [trifferentNumberWithin_def, trifferentNumber_def, Finset.subset_univ, true_and]

/-- Division-free `S`-set translation averaging bound: `T(n, m) * |S| ≤ T_S(n, m) * 3 ^ n`. -/
theorem trifferentNumber_mul_card_le_trifferentNumberWithin_mul_pow {n m : ℕ}
    (S : Finset (Fin n → ZMod 3)) :
    trifferentNumber n m * S.card ≤ trifferentNumberWithin S m * 3 ^ n := by
  classical
  obtain ⟨C, hCcard, hC⟩ := exists_card_eq_trifferentNumber n m
  have htriff_img : ∀ v : Fin n → ZMod 3,
      IsTrifferent ((C.image (v + ·) : Finset (Fin n → ZMod 3)) : Set (Fin n → ZMod 3)) m :=
    fun v ↦ by
      have h := (isTrifferent_image_add_left v (C : Set (Fin n → ZMod 3)) m).mpr hC
      rwa [← Finset.coe_image] at h
  have hsum_le :
      ∑ v : Fin n → ZMod 3, ((C.image (v + ·)) ∩ S).card ≤ trifferentNumberWithin S m * 3 ^ n := by
    calc ∑ v : Fin n → ZMod 3, ((C.image (v + ·)) ∩ S).card
        ≤ ∑ _v : Fin n → ZMod 3, trifferentNumberWithin S m := Finset.sum_le_sum fun v _ ↦
          IsTrifferent.card_le_trifferentNumberWithin Finset.inter_subset_right
            ((htriff_img v).mono (Finset.coe_subset.mpr Finset.inter_subset_left))
      _ = trifferentNumberWithin S m * 3 ^ n := by simp [ZMod.card, mul_comm]
  have hfiber : ∀ v : Fin n → ZMod 3,
      ((C.image (v + ·)) ∩ S).card = (C.filter fun c ↦ v + c ∈ S).card := fun v ↦ by
    have himg : (C.filter fun c ↦ v + c ∈ S).image (v + ·) = (C.image (v + ·)) ∩ S := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      refine ⟨?_, ?_⟩
      · rintro ⟨c, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨c, h1, rfl⟩, h2⟩
      · rintro ⟨⟨c, h1, rfl⟩, h2⟩; exact ⟨c, ⟨h1, h2⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (add_right_injective v)]
  have hsum_eq :
      ∑ v : Fin n → ZMod 3, ((C.image (v + ·)) ∩ S).card = trifferentNumber n m * S.card := by
    simp_rw [hfiber, Finset.card_filter]; rw [Finset.sum_comm]
    have hconst : ∀ c : Fin n → ZMod 3,
        (∑ v : Fin n → ZMod 3, if v + c ∈ S then 1 else 0) = S.card := fun c ↦ by
      have hcomp := Equiv.sum_comp (Equiv.addRight c)
        (fun w : Fin n → ZMod 3 ↦ if w ∈ S then 1 else 0)
      change (∑ v : Fin n → ZMod 3, if v + c ∈ S then 1 else 0) = _ at hcomp
      rw [hcomp, ← Finset.card_filter]; congr 1; ext w; simp
    simp_rw [hconst, Finset.sum_const, smul_eq_mul, hCcard]
  exact hsum_eq ▸ hsum_le

/-- Real-ratio `S`-set translation averaging bound: `T(n, m) / 3 ^ n ≤ T_S(n, m) / |S|`. -/
theorem trifferentNumber_div_pow_le_trifferentNumberWithin_div_card {n m : ℕ}
    {S : Finset (Fin n → ZMod 3)} (hS : S.Nonempty) :
    (trifferentNumber n m : ℝ) / (3 : ℝ) ^ n ≤ (trifferentNumberWithin S m : ℝ) / (S.card : ℝ) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ h3_pos hS_pos]
  exact_mod_cast trifferentNumber_mul_card_le_trifferentNumberWithin_mul_pow (m := m) S

end ExtremalTrifference

/-! ### Elementary recursions for `trifferentNumber` -/

section Recursions

private def constWords (n : ℕ) : Finset (Fin n → ZMod 3) :=
  Finset.univ.image fun a : ZMod 3 ↦ fun _ : Fin n ↦ a

private lemma card_constWords {n : ℕ} (hn : 1 ≤ n) : (constWords n).card = 3 := by
  have hinj : Function.Injective (fun a : ZMod 3 ↦ fun _ : Fin n ↦ a) :=
    fun a b h ↦ congrFun h ⟨0, hn⟩
  rw [constWords, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

private lemma isTrifferent_constWords (n : ℕ) :
    IsTrifferent (constWords n : Set (Fin n → ZMod 3)) n := by
  classical
  rw [isTrifferent_coe]
  rintro _ hx _ hy _ hz hab hbc hac
  rw [constWords, Finset.mem_image] at hx hy hz
  rcases hx with ⟨a, _, rfl⟩; rcases hy with ⟨b, _, rfl⟩; rcases hz with ⟨c, _, rfl⟩
  have h1 : a ≠ b := fun h ↦ hab (by subst h; rfl)
  have h2 : b ≠ c := fun h ↦ hbc (by subst h; rfl)
  have h3 : a ≠ c := fun h ↦ hac (by subst h; rfl)
  rw [trifferCount_def]
  have hfilt : (Finset.univ.filter fun _ : Fin n ↦ a ≠ b ∧ b ≠ c ∧ a ≠ c) = Finset.univ := by
    ext i; simp [h1, h2, h3]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

private lemma exists_third_mem {α : Type*} {F : Finset α}
    (hF : 3 ≤ F.card) {x y : α} (hx : x ∈ F) (_hy : y ∈ F) :
    ∃ z ∈ F, z ≠ x ∧ z ≠ y := by
  classical
  have hne : ((F.erase x).erase y).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_erase_of_mem hx
    have h2 : (F.erase x).card - 1 ≤ ((F.erase x).erase y).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨z, hz⟩ := hne
  exact ⟨z, (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2,
    (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1, (Finset.mem_erase.mp hz).1⟩

private def puncture {n : ℕ} (x : Fin n → ZMod 3) : Fin (n - 1) → ZMod 3 :=
  fun j ↦ x (Fin.castLE (Nat.sub_le n 1) j)

private lemma trifferCount_le_puncture_add {n : ℕ} (hn : 1 ≤ n) (x y z : Fin n → ZMod 3) :
    trifferCount x y z ≤ trifferCount (puncture x) (puncture y) (puncture z) + 1 := by
  classical
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  rw [trifferCount_def, trifferCount_def]
  let S := Finset.univ.filter fun i : Fin n ↦ x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i
  let T := Finset.univ.filter fun j : Fin (n - 1) ↦
    puncture x j ≠ puncture y j ∧ puncture y j ≠ puncture z j ∧ puncture x j ≠ puncture z j
  have hSsub : S ⊆ T.image (Fin.castLE (Nat.sub_le n 1)) ∪ {iLast} := fun i hi ↦ by
    by_cases hil : i = iLast
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hil)
    · have hlt : i.val < n - 1 := by have : i.val ≠ n - 1 := fun h ↦ hil (Fin.ext h); omega
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
          Fin.ext rfl⟩)
  exact (Finset.card_le_card hSsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (by simp)))

private lemma trifferCount_le_puncture_of_not_triff {n : ℕ} (hn : 1 ≤ n)
    (x y z : Fin n → ZMod 3) (hnot : ¬ TrifferAt x y z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    trifferCount x y z ≤ trifferCount (puncture x) (puncture y) (puncture z) := by
  classical
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  rw [trifferCount_def, trifferCount_def]
  let S := Finset.univ.filter fun i : Fin n ↦ x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i
  let T := Finset.univ.filter fun j : Fin (n - 1) ↦
    puncture x j ≠ puncture y j ∧ puncture y j ≠ puncture z j ∧ puncture x j ≠ puncture z j
  have hSsub : S ⊆ T.image (Fin.castLE (Nat.sub_le n 1)) := fun i hi ↦ by
    have hlt : i.val < n - 1 := by
      change ¬ TrifferAt x y z iLast at hnot
      have hne : i ≠ iLast := fun hil ↦ hnot (hil ▸ (Finset.mem_filter.mp hi).2)
      have : i.val ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega
    exact Finset.mem_image.mpr
      ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
        Fin.ext rfl⟩
  exact (Finset.card_le_card hSsub).trans Finset.card_image_le

private lemma trifferCount_puncture_eq_zero {n : ℕ} {x y : Fin n → ZMod 3}
    (hp : puncture x = puncture y) (z : Fin n → ZMod 3) :
    trifferCount (puncture x) (puncture y) (puncture z) = 0 := by
  rw [hp, trifferCount_self_left]

/-- For every `1 ≤ n`, `T(n, n) = 3`. -/
theorem trifferentNumber_self {n : ℕ} (hn : 1 ≤ n) : trifferentNumber n n = 3 := by
  classical
  refine le_antisymm ?_
    ((card_constWords hn) ▸ (isTrifferent_constWords n).card_le_trifferentNumber)
  obtain ⟨F, hcard, hF⟩ := exists_card_eq_trifferentNumber n n
  rw [← hcard]
  by_contra hgt; push Not at hgt
  let i0 : Fin n := ⟨0, hn⟩
  have hlt : Fintype.card (ZMod 3) < Fintype.card F := by rw [ZMod.card, Fintype.card_coe]; omega
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne_sub, heq0⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun w : F ↦ w.1 i0) hlt
  obtain ⟨z, hzF, hzx, hzy⟩ := exists_third_mem (by omega) hx hy
  rw [isTrifferent_coe] at hF
  have hle := hF x hx y hy z hzF (fun h ↦ hne_sub (Subtype.ext h)) hzy.symm hzx.symm
  rw [trifferCount_def] at hle
  have hsub : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i) ⊆
      Finset.univ.erase i0 := fun i hi ↦
    Finset.mem_erase.mpr ⟨fun heqi ↦ (Finset.mem_filter.mp hi).2.1 (heqi ▸ heq0), Finset.mem_univ i⟩
  have hcard_le := (Finset.card_le_card hsub).trans (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin])
  omega

/-- Coordinate puncturing recursion: for `2 ≤ m ≤ n`, `T(n, m) ≤ T(n - 1, m - 1)`. -/
theorem trifferentNumber_le_sub_one {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    trifferentNumber n m ≤ trifferentNumber (n - 1) (m - 1) := by
  classical
  obtain ⟨F, hcard, hF⟩ := exists_card_eq_trifferentNumber n m
  rw [← hcard]
  by_cases hsmall : F.card ≤ 2
  · have h3 := ((isTrifferent_constWords (n - 1)).mono_dist
      (by omega : m - 1 ≤ n - 1)).card_le_trifferentNumber
    rw [card_constWords (by omega)] at h3; omega
  · push Not at hsmall
    rw [isTrifferent_coe] at hF
    have hπ_inj : Set.InjOn (puncture (n := n)) (F : Set (Fin n → ZMod 3)) := by
      intro x hx y hy hπxy; by_contra hxy
      obtain ⟨z, hzF, hzx, hzy⟩ := exists_third_mem (by omega) hx hy
      have h1 := hF x hx y hy z hzF hxy hzy.symm hzx.symm
      have h2 := trifferCount_le_puncture_add (by omega : 1 ≤ n) x y z
      rw [trifferCount_puncture_eq_zero hπxy z] at h2; omega
    have himg : IsTrifferent
        ((F.image (puncture (n := n)) : Finset (Fin (n - 1) → ZMod 3)) :
          Set (Fin (n - 1) → ZMod 3)) (m - 1) := by
      rw [isTrifferent_coe]
      rintro _ hx' _ hy' _ hz' hx'y' hy'z' hx'z'
      rcases Finset.mem_image.mp hx' with ⟨x, hxF, rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hyF, rfl⟩
      rcases Finset.mem_image.mp hz' with ⟨z, hzF, rfl⟩
      have h1 := hF x hxF y hyF z hzF (fun h ↦ hx'y' (congrArg _ h))
        (fun h ↦ hy'z' (congrArg _ h)) (fun h ↦ hx'z' (congrArg _ h))
      have h2 := trifferCount_le_puncture_add (by omega : 1 ≤ n) x y z
      omega
    rw [← Finset.card_image_of_injOn hπ_inj]
    exact himg.card_le_trifferentNumber

/-- Repetition lower bound: for `1 ≤ m ≤ n` with `m ∣ n`, `T(n / m, 1) ≤ T(n, m)`. -/
theorem trifferentNumber_div_one_le {n m : ℕ} (hm : 1 ≤ m) (_hmn : m ≤ n) (hdvd : m ∣ n) :
    trifferentNumber (n / m) 1 ≤ trifferentNumber n m := by
  classical
  set k := n / m
  have hmk : m * k = n := Nat.mul_div_cancel' hdvd
  obtain ⟨F, hcard, hF⟩ := exists_card_eq_trifferentNumber k 1
  rw [← hcard]
  let e : Fin m × Fin k ≃ Fin n := finProdFinEquiv.trans (Equiv.cast (congrArg Fin hmk))
  let rep : (Fin k → ZMod 3) → (Fin n → ZMod 3) := fun x i ↦ x (e.symm i).2
  have hrep_inj : Function.Injective rep := fun x y hxy ↦ by
    funext j; have heq := congrFun hxy (e (⟨0, hm⟩, j)); dsimp only [rep] at heq
    rwa [e.symm_apply_apply] at heq
  have himg : IsTrifferent
      ((F.image rep : Finset (Fin n → ZMod 3)) : Set (Fin n → ZMod 3)) m := by
    rw [isTrifferent_coe] at hF ⊢
    rintro _ hx' _ hy' _ hz' hx'y' hy'z' hx'z'
    rcases Finset.mem_image.mp hx' with ⟨x, hxF, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hyF, rfl⟩
    rcases Finset.mem_image.mp hz' with ⟨z, hzF, rfl⟩
    obtain ⟨j, hj⟩ := (trifferCount_pos_iff x y z).mp (hF x hxF y hyF z hzF
      (fun h ↦ hx'y' (congrArg rep h)) (fun h ↦ hy'z' (congrArg rep h))
      (fun h ↦ hx'z' (congrArg rep h)))
    rw [trifferAt_def] at hj
    let imgJ : Finset (Fin n) := Finset.univ.image (fun q : Fin m ↦ e (q, j))
    have himgJ_card : imgJ.card = m := by
      rw [Finset.card_image_of_injective _ fun q₁ q₂ h ↦
        congrArg Prod.fst (e.injective h), Finset.card_univ, Fintype.card_fin]
    have hsub : imgJ ⊆ Finset.univ.filter fun i : Fin n ↦
        rep x i ≠ rep y i ∧ rep y i ≠ rep z i ∧ rep x i ≠ rep z i := fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨q, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [rep] using hj⟩
    rw [trifferCount_def]
    exact himgJ_card ▸ Finset.card_le_card hsub
  rw [← Finset.card_image_of_injective F hrep_inj]
  exact himg.card_le_trifferentNumber

/-- Deletion-puncturing recursion: for `1 ≤ m < n`, `2 * T(n, m) ≤ 3 * T(n - 1, m)`. -/
theorem two_mul_trifferentNumber_le_three_mul_sub_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    2 * trifferentNumber n m ≤ 3 * trifferentNumber (n - 1) m := by
  classical
  obtain ⟨F, hcard, hF⟩ := exists_card_eq_trifferentNumber n m
  rw [← hcard]
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let bucket : ZMod 3 → Finset (Fin n → ZMod 3) := fun a ↦ F.filter fun x ↦ x iLast = a
  have hsum : ∑ a : ZMod 3, (bucket a).card = F.card := by
    have hpart : F = Finset.univ.biUnion bucket := by ext x; simp [bucket]
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun x ha hb ↦
      hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)]
  obtain ⟨a₀, _, ha₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod 3))
    (fun a ↦ (bucket a).card) ⟨0, Finset.mem_univ 0⟩
  have h3a₀ : 3 * (bucket a₀).card ≤ F.card := calc
    3 * (bucket a₀).card = ∑ _a : ZMod 3, (bucket a₀).card := by simp [ZMod.card]
    _ ≤ ∑ a : ZMod 3, (bucket a).card := Finset.sum_le_sum fun a ha ↦ ha₀_min a ha
    _ = F.card := hsum
  let F' : Finset (Fin n → ZMod 3) := F \ bucket a₀
  have hF'add : F'.card + (bucket a₀).card = F.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ F)
  have h2F_le_3F' : 2 * F.card ≤ 3 * F'.card := by omega
  by_cases hsmall : F'.card ≤ 2
  · have h3 := ((isTrifferent_constWords (n - 1)).mono_dist
      (by omega : m ≤ n - 1)).card_le_trifferentNumber
    rw [card_constWords (by omega)] at h3; omega
  · push Not at hsmall
    have hnot_triff : ∀ x ∈ F', ∀ y ∈ F', ∀ z ∈ F', ¬ TrifferAt x y z iLast := by
      intro x hx y hy z hz htr
      have hm := ((trifferAt_zmod3_iff_set_eq_univ x y z iLast).mp htr) ▸ Set.mem_univ a₀
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h | h | h
      · exact (Finset.mem_sdiff.mp hx).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h.symm⟩)
      · exact (Finset.mem_sdiff.mp hy).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, h.symm⟩)
      · exact (Finset.mem_sdiff.mp hz).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, h.symm⟩)
    have hF'triff : IsTrifferent (F' : Set (Fin n → ZMod 3)) m :=
      hF.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
    rw [isTrifferent_coe] at hF'triff
    have hπ_inj : Set.InjOn (puncture (n := n)) (F' : Set (Fin n → ZMod 3)) := by
      intro x hx y hy hπxy; by_contra hxy
      obtain ⟨z, hzF', hzx, hzy⟩ := exists_third_mem (by omega) hx hy
      have h1 := hF'triff x hx y hy z hzF' hxy hzy.symm hzx.symm
      have h2 := trifferCount_le_puncture_of_not_triff (by omega : 1 ≤ n) x y z
        (hnot_triff x hx y hy z hzF')
      rw [trifferCount_puncture_eq_zero hπxy z] at h2; omega
    have himg : IsTrifferent
        ((F'.image (puncture (n := n)) : Finset (Fin (n - 1) → ZMod 3)) :
          Set (Fin (n - 1) → ZMod 3)) m := by
      rw [isTrifferent_coe]
      rintro _ hx' _ hy' _ hz' hx'y' hy'z' hx'z'
      rcases Finset.mem_image.mp hx' with ⟨x, hxF', rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hyF', rfl⟩
      rcases Finset.mem_image.mp hz' with ⟨z, hzF', rfl⟩
      have h1 := hF'triff x hxF' y hyF' z hzF' (fun h ↦ hx'y' (congrArg _ h))
        (fun h ↦ hy'z' (congrArg _ h)) (fun h ↦ hx'z' (congrArg _ h))
      exact h1.trans (trifferCount_le_puncture_of_not_triff (by omega : 1 ≤ n) x y z
        (hnot_triff x hxF' y hyF' z hzF'))
    have hle_max : F'.card ≤ trifferentNumber (n - 1) m := by
      rw [← Finset.card_image_of_injOn hπ_inj]; exact himg.card_le_trifferentNumber
    omega

/-- Real-ratio deletion-puncturing recursion: for `1 ≤ m < n`,
`(2 / 3 : ℝ) * T(n, m) ≤ T(n - 1, m)`. -/
theorem two_thirds_trifferentNumber_le_sub_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (2 / 3 : ℝ) * (trifferentNumber n m : ℝ) ≤ (trifferentNumber (n - 1) m : ℝ) := by
  have hnat : (2 : ℝ) * (trifferentNumber n m : ℝ) ≤ 3 * (trifferentNumber (n - 1) m : ℝ) := by
    exact_mod_cast two_mul_trifferentNumber_le_three_mul_sub_one hm hmn
  linarith

end Recursions

/-! ### Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

/-- Exact value `T(1, 1) = 3`. -/
theorem trifferentNumber_one_one : trifferentNumber 1 1 = 3 :=
  trifferentNumber_self le_rfl

/-- Exact value `T(2, 1) = 4`, attained by `{(0, 0), (0, 1), (1, 2), (2, 2)}`. -/
theorem trifferentNumber_two_one : trifferentNumber 2 1 = 4 := by
  refine le_antisymm ?_ ?_
  · have hrec := two_mul_trifferentNumber_le_three_mul_sub_one (n := 2) (m := 1) le_rfl (by omega)
    rw [trifferentNumber_one_one] at hrec
    omega
  · let w : Fin 4 → Fin 2 → ZMod 3 :=
      ![![0, 0], ![0, 1], ![1, 2], ![2, 2]]
    have hwinj : Function.Injective w := by decide
    let F : Finset (Fin 2 → ZMod 3) := Finset.univ.image w
    have hFcard : F.card = 4 := by
      rw [Finset.card_image_of_injective _ hwinj, Finset.card_univ, Fintype.card_fin]
    have hFtriff : IsTrifferent (F : Set (Fin 2 → ZMod 3)) 1 := by
      rw [isTrifferent_coe]
      rintro _ hx _ hy _ hz hxy hyz hxz
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
      have hdec : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c → 1 ≤ trifferCount (w a) (w b) (w c) := by
        decide
      exact hdec a b c (fun h ↦ hxy (congrArg w h)) (fun h ↦ hyz (congrArg w h))
        (fun h ↦ hxz (congrArg w h))
    exact hFcard ▸ hFtriff.card_le_trifferentNumber

/-- Exact value `T(3, 1) = 6`, attained by
`{(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 1), (2, 1, 2), (2, 2, 0)}`. -/
theorem trifferentNumber_three_one : trifferentNumber 3 1 = 6 := by
  refine le_antisymm ?_ ?_
  · have hrec := two_mul_trifferentNumber_le_three_mul_sub_one (n := 3) (m := 1) le_rfl (by omega)
    rw [trifferentNumber_two_one] at hrec
    omega
  · let w : Fin 6 → Fin 3 → ZMod 3 :=
      ![![0, 0, 0], ![0, 1, 1], ![1, 0, 2], ![1, 2, 1], ![2, 1, 2], ![2, 2, 0]]
    have hwinj : Function.Injective w := by decide
    let F : Finset (Fin 3 → ZMod 3) := Finset.univ.image w
    have hFcard : F.card = 6 := by
      rw [Finset.card_image_of_injective _ hwinj, Finset.card_univ, Fintype.card_fin]
    have hFtriff : IsTrifferent (F : Set (Fin 3 → ZMod 3)) 1 := by
      rw [isTrifferent_coe]
      rintro _ hx _ hy _ hz hxy hyz hxz
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
      have hdec : ∀ a b c : Fin 6, a ≠ b → b ≠ c → a ≠ c → 1 ≤ trifferCount (w a) (w b) (w c) := by
        decide
      exact hdec a b c (fun h ↦ hxy (congrArg w h)) (fun h ↦ hyz (congrArg w h))
        (fun h ↦ hxz (congrArg w h))
    exact hFcard ▸ hFtriff.card_le_trifferentNumber

/-- Positive nontriviality witness: there exists a `1`-trifferent set in `Fin 3 → ZMod 3` of
cardinality `6`. -/
theorem exists_isTrifferent_nontrivial :
    ∃ F : Finset (Fin 3 → ZMod 3), F.card = 6 ∧ IsTrifferent (F : Set (Fin 3 → ZMod 3)) 1 :=
  trifferentNumber_three_one ▸ exists_card_eq_trifferentNumber 3 1

/-- Negative nontriviality witness: not every subset of `Fin 2 → ZMod 3` of size at least `2` is
`1`-trifferent (e.g., `Finset.univ` has size `9 > 4 = T(2, 1)`). -/
theorem exists_not_isTrifferent_nontrivial :
    ∃ F : Finset (Fin 2 → ZMod 3), 2 ≤ F.card ∧ ¬ IsTrifferent (F : Set (Fin 2 → ZMod 3)) 1 := by
  refine ⟨Finset.univ, by simp [ZMod.card], fun h ↦ ?_⟩
  have hle := h.card_le_trifferentNumber
  rw [trifferentNumber_two_one] at hle
  simp [ZMod.card] at hle

end ConcreteWitnesses

end PaperLib.HashFamily
