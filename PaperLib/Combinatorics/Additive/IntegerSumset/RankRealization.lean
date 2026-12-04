module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Additive.NathansonSarkozy

/-!
# Rank Normalization and Relative Sumset Sizes

This module formalizes tuple rank normalization and Kravitz's realization theorem for finite-horizon
and asymptotic relative sumset sizes.

## Main declarations

* `PaperLib.Fin.rankNormalize`: coordinate-wise rank normalization of an integer `n`-tuple.
* `PaperLib.Fin.rankNormalize_def`, `PaperLib.Fin.one_le_rankNormalize`,
  `PaperLib.Fin.rankNormalize_le_card`:
  definitional unfolding and range bounds `1 ≤ rankNormalize u i ≤ n`.
* `PaperLib.Fin.rankNormalize_le_iff`, `PaperLib.Fin.rankNormalize_lt_iff`,
  `PaperLib.Fin.rankNormalize_eq_entry_iff`:
  order-preservation equivalences for rank normalization.
* `PaperLib.Fin.rankNormalize_eq_iff`, `PaperLib.Fin.rankNormalize_rankNormalize`,
  `PaperLib.Fin.rankNormalize_perm`, `PaperLib.Fin.rankNormalize_comp_perm`,
  `PaperLib.Fin.rankNormalize_add_const`, `PaperLib.Fin.rankNormalize_smul_pos`,
  `PaperLib.Fin.rankNormalize_const_mul`: equality criterion, idempotence, permutation formulas,
  and positive affine invariance.
* `PaperLib.Fin.rankNormalize_benchmark_one`, `PaperLib.Fin.rankNormalize_benchmark_two`:
  concrete evaluation benchmarks.
* `PaperLib.Finset.exists_nat_tuple_rankNormalize_nsmul_eq`,
  `PaperLib.Finset.exists_tuple_rankNormalize_nsmul_eq`:
  Kravitz's realization theorem prescribing the relative order of `(#(h • A i))` for all
  `1 ≤ h ≤ m` and all `h > m`.
-/

public section

open scoped Pointwise BigOperators

namespace PaperLib.Fin

/-- Rank normalization of an integer tuple `u : Fin n → ℤ`: entry `i` is the number of distinct
values of `u` that are `≤ u i`. -/
@[expose] def rankNormalize {n : ℕ} (u : Fin n → ℤ) : Fin n → ℕ :=
  fun i ↦ ((Finset.univ.image u).filter (· ≤ u i)).card

/-- Definitional unfolding of `PaperLib.Fin.rankNormalize` at coordinate `i`. -/
theorem rankNormalize_def {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    rankNormalize u i = ((Finset.univ.image u).filter (· ≤ u i)).card := rfl

/-- Every entry of `PaperLib.Fin.rankNormalize u` is at least `1`. -/
theorem one_le_rankNormalize {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    1 ≤ rankNormalize u i := by
  rw [rankNormalize_def, Finset.one_le_card]
  exact ⟨u i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), le_rfl⟩⟩

/-- Every entry of `PaperLib.Fin.rankNormalize u` is at most the tuple length `n`. -/
theorem rankNormalize_le_card {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    rankNormalize u i ≤ n := by
  rw [rankNormalize_def]
  calc ((Finset.univ.image u).filter (· ≤ u i)).card ≤ (Finset.univ.image u).card :=
      Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Finset.card_fin n

/-- `PaperLib.Fin.rankNormalize` preserves and reflects `≤` between coordinates. -/
@[simp, grind =]
theorem rankNormalize_le_iff {n : ℕ} (u : Fin n → ℤ) (i j : Fin n) :
    rankNormalize u i ≤ rankNormalize u j ↔ u i ≤ u j := by
  constructor
  · intro hle; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.image u).filter (· ≤ u j) ⊂
        (Finset.univ.image u).filter (· ≤ u i) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), le_rfl⟩,
          fun hmem ↦ absurd (Finset.mem_filter.mp hmem).2 (not_le_of_gt hlt)⟩
      · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hlt.le⟩
    have hlt_card : rankNormalize u j < rankNormalize u i := Finset.card_lt_card hsub
    omega
  · intro hij; rw [rankNormalize_def, rankNormalize_def]
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hij⟩

/-- `PaperLib.Fin.rankNormalize` preserves and reflects `<` between coordinates. -/
@[simp, grind =]
theorem rankNormalize_lt_iff {n : ℕ} (u : Fin n → ℤ) (i j : Fin n) :
    rankNormalize u i < rankNormalize u j ↔ u i < u j := by
  rw [← not_le, rankNormalize_le_iff, not_le]

/-- `PaperLib.Fin.rankNormalize` preserves and reflects equality between coordinates. -/
@[simp, grind =]
theorem rankNormalize_eq_entry_iff {n : ℕ} (u : Fin n → ℤ) (i j : Fin n) :
    rankNormalize u i = rankNormalize u j ↔ u i = u j := by
  simp only [le_antisymm_iff, rankNormalize_le_iff]

/-- Two tuples have the same `PaperLib.Fin.rankNormalize` if and only if they induce the same
preorder on `Fin n`. -/
theorem rankNormalize_eq_iff {n : ℕ} (u v : Fin n → ℤ) :
    rankNormalize u = rankNormalize v ↔ ∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j := by
  constructor
  · intro h i j; rw [← rankNormalize_le_iff u i j, ← rankNormalize_le_iff v i j, h]
  · intro h
    ext i
    classical
    rw [rankNormalize_def, rankNormalize_def]
    refine Finset.card_bij
      (fun x hx ↦ v (Finset.mem_image.mp (Finset.mem_filter.mp hx).1).choose) ?_ ?_ ?_
    · intro x hx
      have hx_img := (Finset.mem_filter.mp hx).1
      set k := (Finset.mem_image.mp hx_img).choose
      have hk_eq : u k = x := (Finset.mem_image.mp hx_img).choose_spec.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ k),
        (h k i).mp (hk_eq.symm ▸ (Finset.mem_filter.mp hx).2)⟩
    · intro x₁ hx₁ x₂ hx₂ hveq
      have hx₁_img := (Finset.mem_filter.mp hx₁).1; have hx₂_img := (Finset.mem_filter.mp hx₂).1
      set k₁ := (Finset.mem_image.mp hx₁_img).choose; set k₂ := (Finset.mem_image.mp hx₂_img).choose
      have hk₁ : u k₁ = x₁ := (Finset.mem_image.mp hx₁_img).choose_spec.2
      have hk₂ : u k₂ = x₂ := (Finset.mem_image.mp hx₂_img).choose_spec.2
      rw [← hk₁, ← hk₂, le_antisymm ((h k₁ k₂).mpr (le_of_eq hveq))
        ((h k₂ k₁).mpr (le_of_eq hveq.symm))]
    · intro y hy; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
      have hxk : u k ∈ (Finset.univ.image u).filter (· ≤ u i) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem u (Finset.mem_univ k), (h k i).mpr (Finset.mem_filter.mp hy).2⟩
      refine ⟨u k, hxk, ?_⟩
      have hx_img := (Finset.mem_filter.mp hxk).1
      set k' := (Finset.mem_image.mp hx_img).choose
      have hk' : u k' = u k := (Finset.mem_image.mp hx_img).choose_spec.2
      exact le_antisymm ((h k' k).mp (le_of_eq hk')) ((h k k').mp (le_of_eq hk'.symm))

/-- `PaperLib.Fin.rankNormalize` is idempotent (after casting back to `ℤ`). -/
@[simp]
theorem rankNormalize_rankNormalize {n : ℕ} (u : Fin n → ℤ) :
    rankNormalize (fun i ↦ (rankNormalize u i : ℤ)) = rankNormalize u := by
  rw [rankNormalize_eq_iff]; intro i j; simp only [Nat.cast_le, rankNormalize_le_iff]

/-- Rank normalization of a 1-indexed permutation `i ↦ (σ i : ℤ) + 1` recovers the permutation
values `i ↦ (σ i : ℕ) + 1`. -/
theorem rankNormalize_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rankNormalize (fun i ↦ ((σ i : ℕ) + 1 : ℤ)) = fun i ↦ (σ i : ℕ) + 1 := by
  ext i; rw [rankNormalize_def]
  have himg : (Finset.univ.image (fun j ↦ ((σ j : ℕ) + 1 : ℤ))).filter
      (· ≤ ((σ i : ℕ) + 1 : ℤ)) =
      (Finset.Icc 1 ((σ i : ℕ) + 1)).image (Nat.cast : ℕ → ℤ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩; exact ⟨(σ j : ℕ) + 1, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      have hm_lt : m - 1 < n := by have := (σ i).isLt; omega
      refine ⟨⟨σ.symm ⟨m - 1, hm_lt⟩, ?_⟩, by omega⟩
      simp only [Equiv.apply_symm_apply]; omega
  rw [himg, Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega

/-- Reindexing an integer tuple by a permutation commutes with `PaperLib.Fin.rankNormalize`. -/
theorem rankNormalize_comp_perm {n : ℕ} (u : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    rankNormalize (u ∘ σ) = rankNormalize u ∘ σ := by
  ext i; rw [Function.comp_apply, rankNormalize_def, rankNormalize_def]; congr 2; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- Adding a constant to every coordinate leaves `PaperLib.Fin.rankNormalize` unchanged. -/
@[simp]
theorem rankNormalize_add_const {n : ℕ} (u : Fin n → ℤ) (c : ℤ) :
    rankNormalize (fun i ↦ u i + c) = rankNormalize u := by
  rw [rankNormalize_eq_iff]; intro i j; omega

/-- Scaling an integer tuple by a positive scalar leaves `PaperLib.Fin.rankNormalize` unchanged. -/
theorem rankNormalize_smul_pos {n : ℕ} (u : Fin n → ℤ) {c : ℤ} (hc : 0 < c) :
    rankNormalize (c • u) = rankNormalize u := by
  rw [rankNormalize_eq_iff]; intro i j
  simp only [Pi.smul_apply, smul_eq_mul, mul_le_mul_iff_right₀ hc]

/-- Multiplying every coordinate by a positive integer constant leaves `PaperLib.Fin.rankNormalize`
unchanged. -/
theorem rankNormalize_const_mul {n : ℕ} (u : Fin n → ℤ) {c : ℤ} (hc : 0 < c) :
    rankNormalize (fun i ↦ c * u i) = rankNormalize u :=
  rankNormalize_smul_pos u hc

/-- Benchmark check: `rankNormalize ![7, 3, 2, 9, 3, 5] = ![4, 2, 1, 5, 2, 3]`. -/
theorem rankNormalize_benchmark_one :
    rankNormalize ![7, 3, 2, 9, 3, 5] = ![4, 2, 1, 5, 2, 3] := by decide

/-- Benchmark check: `rankNormalize ![9, 7, 8, 9, 7, 8] = ![3, 1, 2, 3, 1, 2]`. -/
theorem rankNormalize_benchmark_two :
    rankNormalize ![9, 7, 8, 9, 7, 8] = ![3, 1, 2, 3, 1, 2] := by decide

end PaperLib.Fin

/-! ### Kravitz's realization theorem for relative sumset sizes -/

namespace PaperLib.Finset

open _root_.Finset
open PaperLib.Fin

section SumsetHelpers

private lemma zero_mem_nsmul_nat {A : Finset ℕ} (h0 : 0 ∈ A) (h : ℕ) : 0 ∈ h • A := by
  induction h with
  | zero => rw [zero_nsmul]; exact Finset.mem_zero.mpr rfl
  | succ k ih => rw [succ_nsmul]; exact add_zero (0 : ℕ) ▸ add_mem_add ih h0

private lemma mul_mem_nsmul_of_mem {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) (k : ℕ) :
    k * a ∈ k • A := by
  induction k with
  | zero => rw [zero_mul, zero_nsmul]; exact Finset.mem_zero.mpr rfl
  | succ k ih => rw [succ_nsmul, add_mul, one_mul]; exact add_mem_add ih ha

private lemma nsmul_mem_le {A : Finset ℕ} {M : ℕ} (hA : ∀ x ∈ A, x ≤ M) (h : ℕ) :
    ∀ y ∈ h • A, y ≤ h * M := by
  induction h with
  | zero => rw [zero_nsmul, zero_mul]; intro y hy; rw [Finset.mem_zero.mp hy]
  | succ k ih =>
    intro y hy; rw [succ_nsmul, mem_add] at hy; obtain ⟨y₁, hy₁, a, ha, rfl⟩ := hy
    have := ih y₁ hy₁; have := hA a ha; rw [add_mul, one_mul]; omega

private lemma nsmul_mem_ge {A : Finset ℕ} {m : ℕ} (hA : ∀ x ∈ A, m ≤ x) (h : ℕ) :
    ∀ y ∈ h • A, h * m ≤ y := by
  induction h with
  | zero => rw [zero_nsmul, zero_mul]; intro y _; exact Nat.zero_le y
  | succ k ih =>
    intro y hy; rw [succ_nsmul, mem_add] at hy; obtain ⟨y₁, hy₁, a, ha, rfl⟩ := hy
    have := ih y₁ hy₁; have := hA a ha; rw [add_mul, one_mul]; omega

private lemma nsmul_image_mul (c : ℕ) (A : Finset ℕ) (h : ℕ) :
    h • (A.image (c * ·)) = (h • A).image (c * ·) := by
  induction h with
  | zero => rw [zero_nsmul, zero_nsmul]; ext x; simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ih]
    change (k • A).image (AddMonoidHom.mulLeft c) + A.image (AddMonoidHom.mulLeft c) =
      (k • A + A).image (AddMonoidHom.mulLeft c)
    rw [← image_add (AddMonoidHom.mulLeft c)]

private lemma nsmul_image_add (c : ℕ) (A : Finset ℕ) (h : ℕ) :
    h • (A.image (c + ·)) = (h • A).image (h * c + ·) := by
  induction h with
  | zero => rw [zero_nsmul, zero_nsmul, zero_mul]; ext x; simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ih]; ext z; simp only [mem_add, mem_image]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, w, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨y + a, ⟨y, hy, a, ha, rfl⟩, by ring⟩
    · rintro ⟨s, ⟨y, hy, a, ha, rfl⟩, rfl⟩
      exact ⟨k * c + y, ⟨y, hy, rfl⟩, c + a, ⟨a, ha, rfl⟩, by ring⟩

private lemma nsmul_image_sub {D : ℕ} {A : Finset ℕ} (hA : ∀ x ∈ A, x ≤ D) (h : ℕ) :
    h • (A.image (D - ·)) = (h • A).image (h * D - ·) := by
  induction h with
  | zero => rw [zero_nsmul, zero_nsmul, zero_mul]; ext x; simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ih]; ext z; simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
      have := nsmul_mem_le hA k y hy; have := hA a ha
      refine ⟨y + a, ⟨y, hy, a, ha, rfl⟩, ?_⟩; rw [add_mul, one_mul]; omega
    · rintro ⟨_, ⟨y, hy, a, ha, rfl⟩, rfl⟩
      have := nsmul_mem_le hA k y hy; have := hA a ha
      refine ⟨k * D - y, ⟨y, hy, rfl⟩, D - a, ⟨a, ha, rfl⟩, ?_⟩; rw [add_mul, one_mul]; omega

private lemma nsmul_union_eq_biUnion (S₁ S₂ : Finset ℕ) (h : ℕ) :
    h • (S₁ ∪ S₂) = (Icc 0 h).biUnion (fun j ↦ (h - j) • S₁ + j • S₂) := by
  induction h with
  | zero => ext x; simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, ih]; ext z; simp only [mem_add, mem_union, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨x, ⟨j, ⟨_, hj⟩, x₁, hx₁, x₂, hx₂, rfl⟩, y, hy₁ | hy₂, rfl⟩
      · refine ⟨j, ⟨Nat.zero_le _, by omega⟩, x₁ + y, ?_, x₂, hx₂, by omega⟩
        rw [show k + 1 - j = (k - j) + 1 by omega, succ_nsmul]; exact add_mem_add hx₁ hy₁
      · refine ⟨j + 1, ⟨Nat.zero_le _, by omega⟩, x₁, ?_, x₂ + y, ?_, by omega⟩
        · rwa [show k + 1 - (j + 1) = k - j by omega]
        · rw [succ_nsmul]; exact add_mem_add hx₂ hy₂
    · rintro ⟨j, ⟨_, hj⟩, x₁, hx₁, x₂, hx₂, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rw [Nat.sub_zero, succ_nsmul, mem_add] at hx₁
        obtain ⟨x₁', hx₁', y, hy, rfl⟩ := hx₁
        exact ⟨x₁' + x₂, ⟨0, ⟨le_rfl, Nat.zero_le _⟩, x₁', hx₁', x₂, hx₂, rfl⟩,
          y, Or.inl hy, by omega⟩
      · rw [show j = (j - 1) + 1 by omega, succ_nsmul, mem_add] at hx₂
        obtain ⟨x₂', hx₂', y, hy, rfl⟩ := hx₂
        have hx₁' : x₁ ∈ (k - (j - 1)) • S₁ := by rwa [show k - (j - 1) = k + 1 - j by omega]
        exact ⟨x₁ + x₂', ⟨j - 1, ⟨Nat.zero_le _, by omega⟩, x₁, hx₁', x₂', hx₂', rfl⟩,
          y, Or.inr hy, by omega⟩

private lemma card_biUnion_of_strictMono {s : Finset ℕ} {F : ℕ → Finset ℕ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ x ∈ F i, ∀ y ∈ F j, x < y) :
    #(s.biUnion F) = ∑ j ∈ s, #(F j) := by
  refine card_biUnion fun i hi j hj hij ↦ ?_
  change Disjoint (F i) (F j); rw [disjoint_left]; intro z hzi hzj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact lt_irrefl z (hsep i hi j hj hlt z hzi z hzj)
  · exact lt_irrefl z (hsep j hj i hi hgt z hzj z hzi)

private lemma biUnion_Icc_eq_Icc (l r : ℕ → ℕ) (m : ℕ)
    (hlr : ∀ k ≤ m, l k ≤ r k) (hl_mono : ∀ k < m, l 0 ≤ l (k + 1))
    (hr_mono : ∀ k < m, r k ≤ r (k + 1)) (hover : ∀ k < m, l (k + 1) ≤ r k + 1) :
    (Icc 0 m).biUnion (fun k ↦ Icc (l k) (r k)) = Icc (l 0) (r m) := by
  induction m with
  | zero => ext x; simp
  | succ k ih =>
    have hsplit : Icc 0 (k + 1) = insert (k + 1) (Icc 0 k) := by
      ext t; simp only [mem_insert, mem_Icc]; omega
    have hk_ih := ih (fun j hj ↦ hlr j (by omega)) (fun j hj ↦ hl_mono j (by omega))
      (fun j hj ↦ hr_mono j (by omega)) (fun j hj ↦ hover j (by omega))
    rw [hsplit, biUnion_insert, hk_ih]
    have := hlr 0 (by omega); have := hlr (k + 1) (by omega)
    have := hl_mono k (by omega); have := hr_mono k (by omega); have := hover k (by omega)
    ext x; simp only [mem_union, mem_Icc]; omega

end SumsetHelpers

section CapSet

private def capSet (L a : ℕ) (Y : Finset ℕ) : Finset ℕ :=
  Icc 0 L ∪ Icc (a - L) a ∪ Y.image (L + 1 + ·)

private def capConst (h L D : ℕ) : ℕ :=
  (h * L + (h - 1) * (D + 1) + 2) + ∑ j ∈ Icc 1 h, (j * L + (h - j) * (L + 1 + D) + 1)

private lemma zero_mem_capSet {L a : ℕ} {Y : Finset ℕ} : 0 ∈ capSet L a Y :=
  mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨le_rfl, Nat.zero_le L⟩))

private lemma capSet_Y_bounds {W : Finset ℕ} {M h_max L a : ℕ}
    (h0W : 0 ∈ W) (hhmax : 1 ≤ h_max) (hL : 2 * (h_max * (h_max * M + 2) + 1) ≤ L)
    (ha_lo : (h_max + 1) * L + h_max * (h_max * M + 2) < a) :
    let D := h_max * M + 1
    let Y := (insert D W).image (D - ·)
    0 ∈ Y ∧ D ∈ Y ∧ (∀ y ∈ Y, y ≤ D) ∧ D + 1 ≤ L ∧ h_max * D ≤ L ∧ L ≤ a := by
  intro D Y
  have hD_le : D + 1 ≤ h_max * (D + 1) := Nat.le_mul_of_pos_left (D + 1) hhmax
  have h2 : h_max * (h_max * M + 2) = h_max * (D + 1) := by dsimp only [D]
  have hL1 : L ≤ (h_max + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  refine ⟨mem_image.mpr ⟨D, mem_insert_self D W, Nat.sub_self D⟩,
    mem_image.mpr ⟨0, mem_insert_of_mem h0W, Nat.sub_zero D⟩, ?_, by omega, ?_, by omega⟩
  · intro y hy; obtain ⟨w, _, rfl⟩ := mem_image.mp hy; exact Nat.sub_le D w
  · nlinarith

private lemma nsmul_capSet_eq_Icc_of_gt {W : Finset ℕ} {M h_max L a : ℕ}
    (h0W : 0 ∈ W) (hhmax : 1 ≤ h_max) (hL : 2 * (h_max * (h_max * M + 2) + 1) ≤ L)
    (ha_lo : (h_max + 1) * L + h_max * (h_max * M + 2) < a)
    (ha_hi : a ≤ (h_max + 2) * L) {h : ℕ} (hh : h_max + 1 ≤ h) :
    h • capSet L a ((insert (h_max * M + 1) W).image (h_max * M + 1 - ·)) = Icc 0 (h * a) := by
  set D := h_max * M + 1
  set Y := (insert D W).image (D - ·)
  obtain ⟨_, _, hY_le, hD1_le_L, _, hLa⟩ := capSet_Y_bounds h0W hhmax hL ha_lo
  have hS_sub : capSet L a Y ⊆ Icc 0 a := by
    intro x hx; simp only [capSet, mem_union, mem_Icc, mem_image] at hx
    rcases hx with (⟨hx0, hxL⟩ | ⟨_, hxa⟩) | ⟨y, hy, rfl⟩
    · exact mem_Icc.mpr ⟨hx0, hxL.trans hLa⟩
    · exact mem_Icc.mpr ⟨Nat.zero_le x, hxa⟩
    · have := hY_le y hy
      have := Nat.mul_le_mul_right L (by omega : 2 ≤ h_max + 1)
      exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  apply Subset.antisymm
  · exact (nsmul_subset_nsmul_left hS_sub).trans (nsmul_Icc_nat (Nat.zero_le a) h).le
  · have hbi : h • (Icc 0 L ∪ Icc (a - L) a) =
        (Icc 0 h).biUnion fun j ↦ Icc (j * (a - L)) (j * a + (h - j) * L) := by
      rw [nsmul_union_eq_biUnion]; refine biUnion_congr rfl fun j _ ↦ ?_
      rw [nsmul_Icc_nat (Nat.zero_le L), Nat.mul_zero, nsmul_Icc_nat (Nat.sub_le a L),
        Icc_add_Icc_nat (Nat.zero_le _) (Nat.mul_le_mul_left j (Nat.sub_le a L)),
        Nat.zero_add, add_comm ((h - j) * L) (j * a)]
    have hcover : (Icc 0 h).biUnion (fun j ↦ Icc (j * (a - L)) (j * a + (h - j) * L)) =
        Icc 0 (h * a) := by
      have h_eq := biUnion_Icc_eq_Icc (fun j ↦ j * (a - L)) (fun j ↦ j * a + (h - j) * L) h
        (fun j _ ↦ Nat.le_trans (Nat.mul_le_mul_left j (Nat.sub_le a L)) (Nat.le_add_right _ _))
        (fun j _ ↦ by rw [zero_mul]; exact Nat.zero_le _)
        (fun j hj ↦ by
          rw [show h - j = (h - (j + 1)) + 1 by omega, add_mul, one_mul, add_mul, one_mul]; omega)
        (fun j hj ↦ by
          have ha_le := le_trans ha_hi (Nat.mul_le_mul_right L (by omega : h_max + 2 ≤ h + 1))
          have hk1 : (h - j) * L + (j + 1) * L = (h + 1) * L := by rw [← add_mul]; congr 1; omega
          have hsub_add : (j + 1) * (a - L) + (j + 1) * L = j * a + a := by
            rw [← mul_add, Nat.sub_add_cancel hLa, add_mul, one_mul]
          omega)
      simpa only [zero_mul, Nat.sub_self, add_zero] using h_eq
    rw [← hcover, ← hbi]; exact nsmul_subset_nsmul_left subset_union_left

private lemma mem_nsmul_insert_le {D : ℕ} {W : Finset ℕ} {k s : ℕ}
    (hs : s ∈ k • insert D W) (hsD : s ≤ D) :
    s ∈ k • W ∨ (1 ≤ k ∧ s = D) := by
  induction k generalizing s with
  | zero => rw [zero_nsmul] at hs ⊢; exact Or.inl hs
  | succ k ih =>
    rw [succ_nsmul, mem_add] at hs; obtain ⟨s₁, hs₁, a, ha, rfl⟩ := hs
    rcases ih hs₁ (by omega : s₁ ≤ D) with hs₁W | ⟨_, rfl⟩
    · rcases mem_insert.mp ha with rfl | haW
      · exact Or.inr ⟨Nat.succ_pos k, by omega⟩
      · exact Or.inl (by rw [succ_nsmul]; exact add_mem_add hs₁W haW)
    · exact Or.inr ⟨Nat.succ_pos k, by omega⟩

private lemma capSet_prefix_biUnion_eq {Y : Finset ℕ} {D h_max L h : ℕ}
    (h0Y : 0 ∈ Y) (hDY : D ∈ Y) (hY_le : ∀ y ∈ Y, y ≤ D)
    (hL : h_max * D ≤ L ∧ h ≤ L) (hh2 : 2 ≤ h) (hhmax : h ≤ h_max) :
    (Icc 0 (h - 1)).biUnion (fun k ↦ (h - k) • Icc 0 L + k • Y.image (L + 1 + ·)) =
      Icc 0 (h * L + (h - 1) * (D + 1)) := by
  set Z := Y.image (L + 1 + ·)
  have hZ_ge : ∀ z ∈ Z, L + 1 ≤ z := fun z hz ↦ by obtain ⟨_, _, rfl⟩ := mem_image.mp hz; omega
  have hZ_le : ∀ z ∈ Z, z ≤ L + 1 + D := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; have := hY_le y hy; omega
  have hLZ1 : L + 1 ∈ Z := mem_image.mpr ⟨0, h0Y, by omega⟩
  have hLZD : L + 1 + D ∈ Z := mem_image.mpr ⟨D, hDY, rfl⟩
  have h_slice : ∀ k ∈ Icc 0 (h - 1),
      (h - k) • Icc 0 L + k • Z = Icc (k * (L + 1)) (h * L + k * (D + 1)) := by
    intro k hk; have hk_le : k ≤ h - 1 := (mem_Icc.mp hk).2
    have h_hk_add : (h - k) * L + k * L = h * L := by
      rw [← add_mul, Nat.sub_add_cancel (by omega : k ≤ h)]
    apply Subset.antisymm
    · intro x hx; rw [mem_add] at hx; obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
      rw [nsmul_Icc_nat (Nat.zero_le L), Nat.mul_zero, mem_Icc] at hx₁
      have := nsmul_mem_ge hZ_ge k x₂ hx₂; have := nsmul_mem_le hZ_le k x₂ hx₂
      have hr : (h - k) * L + k * (L + 1 + D) = h * L + k * (D + 1) := by
        calc (h - k) * L + k * (L + 1 + D) = ((h - k) * L + k * L) + k * (D + 1) := by ring
          _ = h * L + k * (D + 1) := by rw [h_hk_add]
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x hx; obtain ⟨hxlo, hxhi⟩ := mem_Icc.mp hx
      have hkD_le : k * D ≤ (h - k) * L := by
        have := Nat.mul_le_mul_right D (by omega : k ≤ h_max)
        have := Nat.le_mul_of_pos_left L (by omega : 0 < h - k); omega
      have h_sub : ∀ c ∈ Z, Icc (k * c) (k * c + (h - k) * L) ⊆ (h - k) • Icc 0 L + k • Z := by
        intro c hc y hy; obtain ⟨_, _⟩ := mem_Icc.mp hy
        rw [nsmul_Icc_nat (Nat.zero_le L), Nat.mul_zero]
        exact mem_add.mpr ⟨y - k * c, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
          k * c, mul_mem_nsmul_of_mem hc k, by omega⟩
      by_cases hx_mid : x ≤ k * (L + 1) + (h - k) * L
      · exact h_sub (L + 1) hLZ1 (mem_Icc.mpr ⟨hxlo, hx_mid⟩)
      · have h_rhs : k * (L + 1 + D) + (h - k) * L = h * L + k * (D + 1) := by
          calc k * (L + 1 + D) + (h - k) * L = ((h - k) * L + k * L) + k * (D + 1) := by ring
            _ = h * L + k * (D + 1) := by rw [h_hk_add]
        have hx_ge : k * (L + 1 + D) ≤ x := by rw [mul_add k (L + 1) D]; omega
        exact h_sub (L + 1 + D) hLZD (mem_Icc.mpr ⟨hx_ge, by omega⟩)
  rw [biUnion_congr rfl h_slice]
  have h_eq := biUnion_Icc_eq_Icc (fun k ↦ k * (L + 1)) (fun k ↦ h * L + k * (D + 1)) (h - 1)
    (fun k hk ↦ by
      have := Nat.mul_le_mul_right L (by omega : k ≤ h)
      have := Nat.le_mul_of_pos_right k (by omega : 0 < D + 1); rw [mul_add, mul_one]; omega)
    (fun _ _ ↦ by rw [zero_mul]; exact Nat.zero_le _)
    (fun k _ ↦ by rw [add_mul, one_mul]; omega)
    (fun k hk ↦ by
      have := Nat.mul_le_mul_right L (by omega : k + 1 ≤ h - 1)
      have : (k + 1) * (L + 1) = (k + 1) * L + (k + 1) := by ring
      have : (h - 1) * L + L = h * L := by
        nth_rw 2 [← one_mul L]; rw [← add_mul, Nat.sub_add_cancel (by omega : 1 ≤ h)]
      omega)
  simpa only [zero_mul] using h_eq

private lemma card_nsmul_capSet_prefix {W : Finset ℕ} {M h_max L : ℕ}
    (h0W : 0 ∈ W) (hhmax : 1 ≤ h_max) (hWM : ∀ x ∈ W, x ≤ M)
    (hL : 2 * (h_max * (h_max * M + 2) + 1) ≤ L) {h : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ h_max) :
    #(h • (Icc 0 L ∪ ((insert (h_max * M + 1) W).image (h_max * M + 1 - ·)).image
      (L + 1 + ·))) = (h * L + (h - 1) * (h_max * M + 2) + 2) + #(h • W) := by
  set D := h_max * M + 1; set W_hat := insert D W
  set Y := W_hat.image (D - ·); set Z := Y.image (L + 1 + ·)
  have hMD : M < D := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left M hhmax)
  have hW_hat_le : ∀ w ∈ W_hat, w ≤ D := fun w hw ↦ by
    rcases mem_insert.mp hw with rfl | hwW; exacts [le_rfl, (hWM w hwW).trans hMD.le]
  obtain ⟨h0Y, hDY, hY_le, _, h_hmaxD_le_L, _⟩ :=
    capSet_Y_bounds h0W hhmax hL (a := (h_max + 1) * L + h_max * (h_max * M + 2) + 1) (by omega)
  have hD_notin_W : D ∉ W := fun hDW ↦ absurd (hWM D hDW) (not_le_of_gt hMD)
  have hhD_notin : D ∉ h • W := fun hDhW ↦ by
    have := nsmul_mem_le hWM h D hDhW; have := Nat.mul_le_mul_right M hh2; omega
  have hhD_mem : D ∈ h • W_hat := by
    have h1 : 1 * D ∈ 1 • W_hat := mul_mem_nsmul_of_mem (mem_insert_self D W) 1
    have h0 : (h - 1) * 0 ∈ (h - 1) • W_hat := mul_mem_nsmul_of_mem (mem_insert_of_mem h0W) (h - 1)
    have hsum := add_mem_add h1 h0
    rwa [← add_nsmul, show 1 + (h - 1) = h by omega, one_mul, mul_zero, add_zero] at hsum
  have h_filter_W : (h • W_hat).filter (· ≤ D) = insert D (h • W) := by
    ext s; simp only [mem_filter, mem_insert]
    refine ⟨fun ⟨hs, hsD⟩ ↦ (mem_nsmul_insert_le hs hsD).elim Or.inr (fun ⟨_, h⟩ ↦ Or.inl h),
      fun hs ↦ ?_⟩
    rcases hs with rfl | hsW
    · exact ⟨hhD_mem, le_rfl⟩
    · have := nsmul_mem_le hWM h s hsW; have := Nat.mul_le_mul_right M hh2
      exact ⟨nsmul_subset_nsmul_left (subset_insert D W) hsW, by omega⟩
  rcases Nat.eq_or_lt_of_le hh1 with rfl | hh2_ge
  · rw [one_nsmul, one_nsmul, one_mul, Nat.sub_self, zero_mul, add_zero]
    have hdisj : Disjoint (Icc 0 L) Z := by
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx2; have := (mem_Icc.mp hx1).2; omega
    have hcardZ : #Z = #Y := card_image_of_injOn fun _ _ _ _ hxy ↦ by omega
    have hcardY : #Y = #W_hat := card_image_of_injOn fun x hx y hy hxy ↦ by
      have := hW_hat_le x hx; have := hW_hat_le y hy; omega
    rw [card_union_of_disjoint hdisj, Nat.card_Icc, Nat.sub_zero, hcardZ, hcardY,
      card_insert_of_notMem hD_notin_W]; omega
  · have hh_le_L : h ≤ L := by
      have := Nat.le_mul_of_pos_right h_max (by omega : 0 < h_max * M + 2); omega
    set B₀ := h * L + (h - 1) * (D + 1)
    have h_split_S0 : h • (Icc 0 L ∪ Z) = Icc 0 B₀ ∪ h • Z := by
      rw [nsmul_union_eq_biUnion]
      have h_ins : Icc 0 h = insert h (Icc 0 (h - 1)) := by
        ext k; simp only [mem_insert, mem_Icc]; omega
      rw [h_ins, biUnion_insert, capSet_prefix_biUnion_eq h0Y hDY hY_le ⟨h_hmaxD_le_L, hh_le_L⟩
        hh2_ge hh2, Nat.sub_self, zero_nsmul, zero_add, union_comm]
    have h_union_eq : Icc 0 B₀ ∪ h • Z = Icc 0 B₀ ∪ (h • Z).filter (B₀ < ·) := by
      ext x; by_cases hx : x ≤ B₀
      · simp [hx]
      · simp [hx, not_le.mp hx]
    have h_disj : Disjoint (Icc 0 B₀) ((h • Z).filter (B₀ < ·)) := by
      rw [disjoint_left]; intro x hx1 hx2
      have := (mem_Icc.mp hx1).2; have := (mem_filter.mp hx2).2; omega
    have hhZ_eq : h • Z = (h • W_hat).image (fun s ↦ h * (L + 1 + D) - s) := by
      change h • (Y.image (L + 1 + ·)) = _; rw [nsmul_image_add (L + 1) Y h]
      change (h • (W_hat.image (D - ·))).image (h * (L + 1) + ·) = _
      rw [nsmul_image_sub hW_hat_le h, image_image]; refine image_congr fun s hs ↦ ?_
      have := nsmul_mem_le hW_hat_le h s hs
      have := Nat.mul_le_mul_left h (by omega : D ≤ L + 1 + D)
      have h_mul : h * (L + 1 + D) = h * (L + 1) + h * D := by ring
      dsimp only [Function.comp_apply]; omega
    have h_sum_D : h * (L + 1 + D) = B₀ + D + 1 := by
      have h1 : h * (D + 1) = (h - 1) * (D + 1) + (D + 1) := by
        calc h * (D + 1) = ((h - 1) + 1) * (D + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ h)]
          _ = (h - 1) * (D + 1) + (D + 1) := by rw [add_mul, one_mul]
      dsimp only [B₀]
      calc h * (L + 1 + D) = h * L + h * (D + 1) := by ring
        _ = h * L + (h - 1) * (D + 1) + D + 1 := by rw [h1]; ring
    have h_filter_Z : (h • Z).filter (B₀ < ·) =
        ((h • W_hat).filter (· ≤ D)).image (fun s ↦ h * (L + 1 + D) - s) := by
      rw [hhZ_eq]; ext x; simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hx_gt⟩
        have := nsmul_mem_le hW_hat_le h s hs; rw [h_sum_D] at hx_gt
        exact ⟨s, ⟨hs, by omega⟩, rfl⟩
      · rintro ⟨s, ⟨hs, hsD⟩, rfl⟩; refine ⟨⟨s, hs, rfl⟩, ?_⟩; rw [h_sum_D]; omega
    have h_inj : ((h • W_hat).filter (· ≤ D) : Set ℕ).InjOn (fun s ↦ h * (L + 1 + D) - s) := by
      intro s₁ hs₁ s₂ hs₂ h_eq
      have := (mem_filter.mp hs₁).2; have := (mem_filter.mp hs₂).2
      dsimp only at h_eq; rw [h_sum_D] at h_eq; omega
    rw [h_split_S0, h_union_eq, card_union_of_disjoint h_disj, Nat.card_Icc, Nat.sub_zero,
      h_filter_Z, card_image_of_injOn h_inj, h_filter_W, card_insert_of_notMem hhD_notin]
    omega

private lemma capSet_slices_disjoint {S₀ : Finset ℕ} {D h_max L a h : ℕ}
    (hS₀_le : ∀ x ∈ S₀, x ≤ L + 1 + D) (hLa : L ≤ a)
    (ha_lo : (h_max + 1) * L + h_max * (D + 1) < a) (hh2 : h ≤ h_max) :
    ∀ j₁ ∈ Icc 0 h, ∀ j₂ ∈ Icc 0 h, j₁ < j₂ →
      ∀ x ∈ (h - j₁) • S₀ + j₁ • Icc (a - L) a,
      ∀ y ∈ (h - j₂) • S₀ + j₂ • Icc (a - L) a, x < y := by
  intro j₁ hj₁ j₂ _ hjlt x hx y hy
  have hj₁_le : j₁ ≤ h := (mem_Icc.mp hj₁).2
  rw [mem_add] at hx hy; obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx; obtain ⟨y₁, _, y₂, hy₂, rfl⟩ := hy
  have := nsmul_mem_le hS₀_le (h - j₁) x₁ hx₁
  have := nsmul_mem_le (fun z hz ↦ (mem_Icc.mp hz).2) j₁ x₂ hx₂
  have := nsmul_mem_ge (fun z hz ↦ (mem_Icc.mp hz).1) j₂ y₂ hy₂
  have h_j_le : (j₁ + 1) * (a - L) ≤ j₂ * (a - L) := Nat.mul_le_mul_right (a - L) (by omega)
  have h_sub_add : (j₁ + 1) * (a - L) + (j₁ + 1) * L = j₁ * a + a := by
    rw [← mul_add, Nat.sub_add_cancel hLa, add_mul, one_mul]
  have h_bound : (h + 1) * L + (h - j₁) * (D + 1) < a := by
    have := Nat.mul_le_mul_right L (by omega : h + 1 ≤ h_max + 1)
    have := Nat.mul_le_mul_right (D + 1) (by omega : h - j₁ ≤ h_max); omega
  have h_hk : (h - j₁) * L + (j₁ + 1) * L = (h + 1) * L := by rw [← add_mul]; congr 1; omega
  have h_lhs : (h - j₁) * (L + 1 + D) + j₁ * a + (j₁ + 1) * L =
      j₁ * a + ((h + 1) * L + (h - j₁) * (D + 1)) := by
    calc (h - j₁) * (L + 1 + D) + j₁ * a + (j₁ + 1) * L
        = j₁ * a + (((h - j₁) * L + (j₁ + 1) * L) + (h - j₁) * (D + 1)) := by ring
      _ = j₁ * a + ((h + 1) * L + (h - j₁) * (D + 1)) := by rw [h_hk]
  omega

private lemma capSet_pos_slice_card {Z : Finset ℕ} {D L a h j : ℕ}
    (hZ_le : ∀ z ∈ Z, z ≤ L + 1 + D) (hLZD : L + 1 + D ∈ Z) (hD1 : D + 1 ≤ L)
    (hLa : L ≤ a) (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    #((h - j) • (Icc 0 L ∪ Z) + j • Icc (a - L) a) =
      j * L + (h - j) * (L + 1 + D) + 1 := by
  set S₀ := Icc 0 L ∪ Z; set I₂ := Icc (a - L) a
  have hS₀_le : ∀ x ∈ S₀, x ≤ L + 1 + D := fun x hx ↦ by
    rcases mem_union.mp hx with hx1 | hx2
    · exact by have := (mem_Icc.mp hx1).2; omega
    · exact hZ_le x hx2
  have h_eq : (h - j) • S₀ + j • I₂ = Icc (j * (a - L)) (j * a + (h - j) * (L + 1 + D)) := by
    apply Subset.antisymm
    · intro x hx; rw [mem_add] at hx; obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
      have := nsmul_mem_le hS₀_le (h - j) x₁ hx₁
      have := nsmul_mem_ge (fun z hz ↦ (mem_Icc.mp hz).1) j x₂ hx₂
      have := nsmul_mem_le (fun z hz ↦ (mem_Icc.mp hz).2) j x₂ hx₂
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · have h_piece : ∀ k ≤ h - j,
          Icc (j * (a - L) + k * (L + 1 + D)) (j * a + k * (L + 1 + D) + (h - j - k) * L) ⊆
          (h - j) • S₀ + j • I₂ := by
        intro k hk z hz; obtain ⟨_, _⟩ := mem_Icc.mp hz; set d := k * (L + 1 + D)
        have h_mid : z - d ∈ (h - j - k) • Icc 0 L + j • I₂ := by
          rw [nsmul_Icc_nat (Nat.zero_le L), Nat.mul_zero, nsmul_Icc_nat (Nat.sub_le a L),
            Icc_add_Icc_nat (Nat.zero_le _) (Nat.mul_le_mul_left j (Nat.sub_le a L)),
            Nat.zero_add, add_comm ((h - j - k) * L)]
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        obtain ⟨u, hu, v, hv, huv⟩ := mem_add.mp h_mid
        have hu' : u ∈ (h - j - k) • S₀ := nsmul_subset_nsmul_left subset_union_left hu
        have hd : d ∈ k • S₀ := mul_mem_nsmul_of_mem (mem_union_right _ hLZD) k
        have h_sum : (h - j - k) • S₀ + k • S₀ = (h - j) • S₀ := by
          rw [← add_nsmul, Nat.sub_add_cancel hk]
        rw [← h_sum]; exact mem_add.mpr ⟨u + d, add_mem_add hu' hd, v, hv, by omega⟩
      have h_cover := biUnion_Icc_eq_Icc (fun k ↦ j * (a - L) + k * (L + 1 + D))
        (fun k ↦ j * a + k * (L + 1 + D) + (h - j - k) * L) (h - j)
        (fun k _ ↦ Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left j (Nat.sub_le a L)) _)
          (Nat.le_add_right _ _))
        (fun k _ ↦ by omega)
        (fun k hk ↦ by
          rw [show h - j - k = (h - j - (k + 1)) + 1 by omega, add_mul, one_mul, add_mul, one_mul]
          omega)
        (fun k hk ↦ by
          have hj_eq : j * (a - L) + j * L = j * a := by rw [← mul_add, Nat.sub_add_cancel hLa]
          have h_L2 : L + 1 + D ≤ j * L + (h - j - k) * L := by
            rw [← add_mul]
            exact le_trans (by omega) (Nat.mul_le_mul_right L (by omega : 2 ≤ j + (h - j - k)))
          rw [add_mul, one_mul]; omega)
      intro x hx
      have hx' : x ∈ Icc (j * (a - L) + 0 * (L + 1 + D))
          (j * a + (h - j) * (L + 1 + D) + (h - j - (h - j)) * L) := by
        simpa [Nat.sub_self] using hx
      rw [← h_cover, mem_biUnion] at hx'; obtain ⟨k, hk, hxk⟩ := hx'
      exact h_piece k (mem_Icc.mp hk).2 hxk
  rw [h_eq, Nat.card_Icc]
  have hj_eq : j * (a - L) + j * L = j * a := by rw [← mul_add, Nat.sub_add_cancel hLa]
  omega

private lemma card_nsmul_capSet {W : Finset ℕ} {M h_max L a : ℕ}
    (h0W : 0 ∈ W) (hhmax : 1 ≤ h_max) (hWM : ∀ x ∈ W, x ≤ M)
    (hL : 2 * (h_max * (h_max * M + 2) + 1) ≤ L)
    (ha_lo : (h_max + 1) * L + h_max * (h_max * M + 2) < a)
    {h : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ h_max) :
    #(h • capSet L a ((insert (h_max * M + 1) W).image (h_max * M + 1 - ·))) =
      capConst h L (h_max * M + 1) + #(h • W) := by
  set D := h_max * M + 1; set Y := (insert D W).image (D - ·)
  set Z := Y.image (L + 1 + ·); set S₀ := Icc 0 L ∪ Z; set I₂ := Icc (a - L) a
  obtain ⟨_, hDY, hY_le, hD1_le_L, _, hLa⟩ := capSet_Y_bounds h0W hhmax hL ha_lo
  have hLZD : L + 1 + D ∈ Z := mem_image.mpr ⟨D, hDY, rfl⟩
  have hZ_le : ∀ z ∈ Z, z ≤ L + 1 + D := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; have := hY_le y hy; omega
  have hS₀_le : ∀ x ∈ S₀, x ≤ L + 1 + D := fun x hx ↦ by
    rcases mem_union.mp hx with hx1 | hx2
    · exact by have := (mem_Icc.mp hx1).2; omega
    · exact hZ_le x hx2
  have ha_lo' : (h_max + 1) * L + h_max * (D + 1) < a := by
    have : h_max * (h_max * M + 2) = h_max * (D + 1) := by ring
    omega
  have h_slices : h • capSet L a Y = (Icc 0 h).biUnion (fun j ↦ (h - j) • S₀ + j • I₂) := by
    rw [capSet, union_assoc, union_comm I₂ Z, ← union_assoc]; exact nsmul_union_eq_biUnion S₀ I₂ h
  have h_card_bi : #(h • capSet L a Y) = ∑ j ∈ Icc 0 h, #((h - j) • S₀ + j • I₂) := by
    rw [h_slices]; exact card_biUnion_of_strictMono (capSet_slices_disjoint hS₀_le hLa ha_lo' hh2)
  have h_split_sum : ∑ j ∈ Icc 0 h, #((h - j) • S₀ + j • I₂) =
      #(h • S₀) + ∑ j ∈ Icc 1 h, #((h - j) • S₀ + j • I₂) := by
    have h_ins : Icc 0 h = insert 0 (Icc 1 h) := by ext j; simp only [mem_insert, mem_Icc]; omega
    rw [h_ins, sum_insert (by simp), Nat.sub_zero, zero_nsmul, add_zero]
  have h_pos_slice : ∀ j ∈ Icc 1 h,
      #((h - j) • S₀ + j • I₂) = j * L + (h - j) * (L + 1 + D) + 1 := fun j hj ↦
    capSet_pos_slice_card hZ_le hLZD hD1_le_L hLa (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  rw [h_card_bi, h_split_sum, sum_congr rfl h_pos_slice,
    card_nsmul_capSet_prefix h0W hhmax hWM hL hh1 hh2, capConst]; ring

end CapSet

section GapPair

private def gapPair (h₀ : ℕ) : Finset ℕ × Finset ℕ :=
  if h₀ = 1 then (Icc 0 4, {0, 1, 3, 4})
  else
    let D₀ := h₀ * (h₀ + 1) + 1
    let L₀ := 2 * (h₀ * (D₀ + 1) + 1)
    let a₀ := (h₀ + 2) * L₀
    (capSet L₀ a₀ ((insert D₀ ({0, 1, h₀ + 1} : Finset ℕ)).image (D₀ - ·)),
     capSet L₀ a₀ ((insert D₀ ({0, 1, h₀} : Finset ℕ)).image (D₀ - ·)))

private lemma nsmul_triple_zero_one (b h : ℕ) :
    h • ({0, 1, b} : Finset ℕ) = (Icc 0 h).biUnion (fun k ↦ Icc (k * b) (k * b + (h - k))) := by
  have h_eq : ({0, 1, b} : Finset ℕ) = Icc 0 1 ∪ {b} := by
    ext x; simp only [mem_insert, mem_singleton, mem_union, mem_Icc]; omega
  rw [h_eq, nsmul_union_eq_biUnion]; refine biUnion_congr rfl fun k _ ↦ ?_
  rw [nsmul_Icc_nat (Nat.zero_le 1), Nat.mul_zero, mul_one, nsmul_singleton, smul_eq_mul]
  have h_sing : ({k * b} : Finset ℕ) = Icc (k * b) (k * b) := by ext t; simp [le_antisymm_iff]
  rw [h_sing, Icc_add_Icc_nat (Nat.zero_le _) le_rfl, Nat.zero_add, add_comm]

private lemma card_nsmul_triple_of_lt {b h : ℕ} (hb : h < b) :
    #(h • ({0, 1, b} : Finset ℕ)) = ∑ k ∈ Icc 0 h, (h - k + 1) := by
  rw [nsmul_triple_zero_one, card_biUnion_of_strictMono]
  · refine sum_congr rfl fun k _ ↦ ?_; rw [Nat.card_Icc]; omega
  · intro i hi j _ hij x hx y hy
    have := (mem_Icc.mp hi).2; have := (mem_Icc.mp hx).2; have := (mem_Icc.mp hy).1
    have : i * b + (h - i) < (i + 1) * b := by rw [add_mul, one_mul]; omega
    have : (i + 1) * b ≤ j * b := Nat.mul_le_mul_right b (by omega); omega

private lemma card_nsmul_triple_self {b : ℕ} (hb : 2 ≤ b) :
    #(b • ({0, 1, b} : Finset ℕ)) + 1 = ∑ k ∈ Icc 0 b, (b - k + 1) := by
  rw [nsmul_triple_zero_one]
  have h_split : Icc 0 b = {0, 1} ∪ Icc 2 b := by
    ext k; simp only [mem_union, mem_insert, mem_singleton, mem_Icc]; omega
  have h_front : ({0, 1} : Finset ℕ).biUnion (fun k ↦ Icc (k * b) (k * b + (b - k))) =
      Icc 0 (2 * b - 1) := by
    rw [biUnion_insert, singleton_biUnion, zero_mul, Nat.zero_add, Nat.sub_zero, one_mul]
    ext x; simp only [mem_union, mem_Icc]; omega
  have h_disj : Disjoint (Icc 0 (2 * b - 1))
      ((Icc 2 b).biUnion (fun k ↦ Icc (k * b) (k * b + (b - k)))) := by
    rw [disjoint_left]; intro x hx1 hx2; obtain ⟨k, hk, hxk⟩ := mem_biUnion.mp hx2
    have := (mem_Icc.mp hx1).2; have := (mem_Icc.mp hxk).1
    have := Nat.mul_le_mul_right b (mem_Icc.mp hk).1; omega
  have h_back_sep : ∀ i ∈ Icc 2 b, ∀ j ∈ Icc 2 b, i < j →
      ∀ x ∈ Icc (i * b) (i * b + (b - i)), ∀ y ∈ Icc (j * b) (j * b + (b - j)), x < y := by
    intro i hi j _ hij x hx y hy
    have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hx).2; have := (mem_Icc.mp hy).1
    have : i * b + (b - i) < (i + 1) * b := by rw [add_mul, one_mul]; omega
    have := Nat.mul_le_mul_right b (by omega : i + 1 ≤ j); omega
  have h_sum_split : ∑ k ∈ Icc 0 b, (b - k + 1) = (b + 1) + b + ∑ k ∈ Icc 2 b, (b - k + 1) := by
    have h_ins : Icc 0 b = insert 0 (insert 1 (Icc 2 b)) := by
      ext k; simp only [mem_insert, mem_Icc]; omega
    rw [h_ins, sum_insert (by simp), sum_insert (by simp)]; simp only [Nat.sub_zero]; omega
  have h_back_card : ∑ k ∈ Icc 2 b, #(Icc (k * b) (k * b + (b - k))) =
      ∑ k ∈ Icc 2 b, (b - k + 1) := sum_congr rfl fun k _ ↦ by rw [Nat.card_Icc]; omega
  rw [h_split, union_biUnion, h_front, card_union_of_disjoint h_disj, Nat.card_Icc, Nat.sub_zero,
    card_biUnion_of_strictMono h_back_sep, h_back_card, ← h_split, h_sum_split]; omega

private lemma gapPair_spec {h₀ : ℕ} (hh₀ : 1 ≤ h₀) :
    let P := (gapPair h₀).1; let Q := (gapPair h₀).2
    0 ∈ P ∧ 0 ∈ Q ∧ #(h₀ • P) = #(h₀ • Q) + 1 ∧
      ∀ h : ℕ, 1 ≤ h → h ≠ h₀ → #(h • P) = #(h • Q) := by
  by_cases hh1 : h₀ = 1
  · subst hh1; simp only [gapPair, ↓reduceIte]
    refine ⟨by decide, by decide, by decide, fun h hh1 hne ↦ ?_⟩
    have hh2 : 2 ≤ h := by omega
    have hP_eq : h • Icc 0 4 = Icc 0 (4 * h) := by
      rw [nsmul_Icc_nat (by omega), mul_zero, mul_comm]
    have hQ_eq : h • ({0, 1, 3, 4} : Finset ℕ) = Icc 0 (4 * h) := by
      clear hh1 hne hP_eq
      induction h, hh2 using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [succ_nsmul, ih]; apply Subset.antisymm
        · calc Icc 0 (4 * k) + ({0, 1, 3, 4} : Finset ℕ) ⊆ Icc 0 (4 * k) + Icc 0 4 :=
              add_subset_add_left (by decide)
            _ = Icc 0 (4 * (k + 1)) := by
              rw [Icc_add_Icc_nat (Nat.zero_le _) (by omega), Nat.zero_add]; ring_nf
        · intro x hx; obtain ⟨hx0, _⟩ := mem_Icc.mp hx
          by_cases hx4 : x ≤ 4 * k
          · exact mem_add.mpr ⟨x, mem_Icc.mpr ⟨hx0, hx4⟩, 0, by decide, add_zero x⟩
          · exact mem_add.mpr ⟨x - 4, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
              4, by decide, by omega⟩
    rw [hP_eq, hQ_eq]
  · have hh2 : 2 ≤ h₀ := by omega
    simp only [gapPair, hh1, ↓reduceIte]
    set D₀ := h₀ * (h₀ + 1) + 1; set L₀ := 2 * (h₀ * (D₀ + 1) + 1); set a₀ := (h₀ + 2) * L₀
    set Z₁ : Finset ℕ := {0, 1, h₀ + 1}; set Z₂ : Finset ℕ := {0, 1, h₀}
    have hZ₁_le : ∀ x ∈ Z₁, x ≤ h₀ + 1 := fun x hx ↦ by
      simp only [Z₁, mem_insert, mem_singleton] at hx; omega
    have hZ₂_le : ∀ x ∈ Z₂, x ≤ h₀ + 1 := fun x hx ↦ by
      simp only [Z₂, mem_insert, mem_singleton] at hx; omega
    have hD_eq : h₀ * (h₀ + 1) + 2 = D₀ + 1 := by dsimp only [D₀]
    have hL_bound : 2 * (h₀ * (h₀ * (h₀ + 1) + 2) + 1) ≤ L₀ := by rw [hD_eq]
    have ha_bound : (h₀ + 1) * L₀ + h₀ * (h₀ * (h₀ + 1) + 2) < a₀ := by
      calc (h₀ + 1) * L₀ + h₀ * (h₀ * (h₀ + 1) + 2)
          < (h₀ + 1) * L₀ + L₀ := Nat.add_lt_add_left (by rw [hD_eq]; dsimp only [L₀]; omega) _
        _ = a₀ := by dsimp only [a₀]; ring
    have hP_card := card_nsmul_capSet (by simp [Z₁] : 0 ∈ Z₁) hh₀ hZ₁_le hL_bound ha_bound
      hh₀ le_rfl
    have hQ_card := card_nsmul_capSet (by simp [Z₂] : 0 ∈ Z₂) hh₀ hZ₂_le hL_bound ha_bound
      hh₀ le_rfl
    have hZ_diff : #(h₀ • Z₁) = #(h₀ • Z₂) + 1 := by
      rw [card_nsmul_triple_of_lt (Nat.lt_succ_self h₀), ← card_nsmul_triple_self hh2]
    refine ⟨zero_mem_capSet, zero_mem_capSet, ?_, fun h hh1' hne ↦ ?_⟩
    · change #(h₀ • capSet L₀ a₀ ((insert D₀ Z₁).image (D₀ - ·))) =
        #(h₀ • capSet L₀ a₀ ((insert D₀ Z₂).image (D₀ - ·))) + 1
      dsimp only [D₀] at hP_card hQ_card ⊢; rw [hP_card, hQ_card, hZ_diff]; omega
    · change #(h • capSet L₀ a₀ ((insert D₀ Z₁).image (D₀ - ·))) =
        #(h • capSet L₀ a₀ ((insert D₀ Z₂).image (D₀ - ·)))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hP_c := card_nsmul_capSet (by simp [Z₁] : 0 ∈ Z₁) hh₀ hZ₁_le hL_bound ha_bound
          hh1' hlt.le
        have hQ_c := card_nsmul_capSet (by simp [Z₂] : 0 ∈ Z₂) hh₀ hZ₂_le hL_bound ha_bound
          hh1' hlt.le
        have hZ_eq : #(h • Z₁) = #(h • Z₂) := by
          rw [card_nsmul_triple_of_lt (by omega), card_nsmul_triple_of_lt hlt]
        dsimp only [D₀] at hP_c hQ_c ⊢; rw [hP_c, hQ_c, hZ_eq]
      · have hP_Icc := nsmul_capSet_eq_Icc_of_gt (by simp [Z₁] : 0 ∈ Z₁) hh₀ hL_bound ha_bound
          le_rfl hgt
        have hQ_Icc := nsmul_capSet_eq_Icc_of_gt (by simp [Z₂] : 0 ∈ Z₂) hh₀ hL_bound ha_bound
          le_rfl hgt
        dsimp only [D₀] at hP_Icc hQ_Icc ⊢; rw [hP_Icc, hQ_Icc]

end GapPair

section DigitSum

private def digitSum (B : ℕ) {T : ℕ} (S : Fin T → Finset ℕ) : Finset ℕ :=
  ∑ t : Fin T, (S t).image (B ^ (t : ℕ) * ·)

private lemma zero_mem_digitSum (B : ℕ) {T : ℕ} {S : Fin T → Finset ℕ} (h0 : ∀ t, 0 ∈ S t) :
    0 ∈ digitSum B S := by
  induction T with
  | zero => simp [digitSum, Finset.mem_zero]
  | succ k ih =>
    rw [digitSum, Fin.sum_univ_castSucc]
    exact add_zero (0 : ℕ) ▸ add_mem_add (ih fun t ↦ h0 t.castSucc)
      (mem_image.mpr ⟨0, h0 (Fin.last k), mul_zero _⟩)

private lemma digitSum_lt_and_card (B : ℕ) (hB : 1 ≤ B) {T : ℕ} (H : Fin T → Finset ℕ)
    (hH : ∀ t, ∀ x ∈ H t, x < B) :
    (∀ x ∈ digitSum B H, x < B ^ T) ∧ #(digitSum B H) = ∏ t : Fin T, #(H t) := by
  induction T with
  | zero => simp [digitSum, Finset.mem_zero]
  | succ k ih =>
    have h_split : digitSum B H =
        digitSum B (H ∘ Fin.castSucc) + (H (Fin.last k)).image (B ^ k * ·) := by
      rw [digitSum, Fin.sum_univ_castSucc]; rfl
    obtain ⟨ih_lt, ih_card⟩ := ih (H ∘ Fin.castSucc) fun t x hx ↦ hH t.castSucc x hx
    set L_set := digitSum B (H ∘ Fin.castSucc); set H_last := H (Fin.last k)
    have h_prod_eq : L_set + H_last.image (B ^ k * ·) =
        (L_set ×ˢ H_last).image (fun p ↦ p.1 + B ^ k * p.2) := by
      ext z; simp only [mem_add, mem_image, mem_product]
      constructor
      · rintro ⟨x, hx, y, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨(x, d), ⟨hx, hd⟩, rfl⟩
      · rintro ⟨⟨x, d⟩, ⟨hx, hd⟩, rfl⟩; exact ⟨x, hx, B ^ k * d, ⟨d, hd, rfl⟩, rfl⟩
    have h_inj : ((L_set ×ˢ H_last : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).InjOn
        (fun p ↦ p.1 + B ^ k * p.2) := by
      rintro ⟨x₁, d₁⟩ hp₁ ⟨x₂, d₂⟩ hp₂ h_eq
      rw [mem_coe, mem_product] at hp₁ hp₂
      have h_mod := congrArg (· % B ^ k) h_eq; dsimp only at h_mod
      rw [add_comm x₁, add_comm x₂, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (ih_lt x₁ hp₁.1), Nat.mod_eq_of_lt (ih_lt x₂ hp₂.1)] at h_mod
      subst h_mod
      have hd_eq := Nat.mul_left_cancel (Nat.pow_pos hB) (Nat.add_left_cancel h_eq)
      subst hd_eq; rfl
    constructor
    · intro z hz; rw [h_split, h_prod_eq, mem_image] at hz
      obtain ⟨⟨x, d⟩, hp, rfl⟩ := hz; rw [mem_product] at hp
      have hx := ih_lt x hp.1
      have h_mul : B ^ k * (d + 1) ≤ B ^ k * B :=
        Nat.mul_le_mul_left (B ^ k) (hH (Fin.last k) d hp.2)
      rw [pow_succ]; nlinarith
    · rw [h_split, h_prod_eq, card_image_of_injOn h_inj, card_product, ih_card,
        Fin.prod_univ_castSucc]; rfl

private lemma nsmul_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Finset ℕ) (h : ℕ) :
    h • (∑ i ∈ s, f i) = ∑ i ∈ s, h • f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, nsmul_add, ih]

private lemma card_nsmul_digitSum {B K h_max : ℕ} (hB : h_max * K + 1 ≤ B) {T : ℕ}
    (S : Fin T → Finset ℕ) (hS : ∀ t, ∀ x ∈ S t, x < K) {h : ℕ} (hh : h ≤ h_max) :
    #(h • digitSum B S) = ∏ t : Fin T, #(h • S t) := by
  have h_eq : h • digitSum B S = digitSum B (fun t ↦ h • S t) := by
    rw [digitSum, nsmul_sum_finset]
    exact sum_congr rfl fun t _ ↦ nsmul_image_mul (B ^ (t : ℕ)) (S t) h
  rw [h_eq]
  refine (digitSum_lt_and_card B (by omega : 1 ≤ B) (fun t ↦ h • S t) fun t y hy ↦ ?_).2
  rcases Nat.eq_zero_or_pos K with rfl | _
  · rcases Nat.eq_zero_or_pos h with rfl | hh_pos
    · rw [zero_nsmul] at hy; rw [Finset.mem_zero.mp hy]; omega
    · have h_empty : S t = ∅ := eq_empty_of_forall_notMem fun x hx ↦ absurd (hS t x hx) (by omega)
      rw [show h = (h - 1) + 1 by omega, succ_nsmul, h_empty, add_empty] at hy
      exact absurd hy (notMem_empty y)
  · have hy_le := nsmul_mem_le (fun x hx ↦ show x ≤ K - 1 from by have := hS t x hx; omega) h y hy
    have := Nat.mul_le_mul_left h (Nat.sub_le K 1)
    have := Nat.mul_le_mul_right K hh; omega

end DigitSum

section Realization

private lemma prod_ite_card_mono {n p q₀ a b : ℕ} (hq₀ : 1 ≤ q₀) (hqp : q₀ < p)
    (ha : a ≤ n) (hb : b ≤ n) :
    p ^ a * q₀ ^ (n - a) ≤ p ^ b * q₀ ^ (n - b) ↔ a ≤ b := by
  have hq_pos : 0 < q₀ := hq₀; have hp_pos : 0 < p := lt_of_lt_of_le hq_pos hqp.le
  constructor
  · intro h_le; by_contra hlt; push Not at hlt
    have h_split_a : a = b + (a - b) := by omega
    have h_split_nb : n - b = (n - a) + (a - b) := by omega
    have h_pow_lt : q₀ ^ (a - b) < p ^ (a - b) := Nat.pow_lt_pow_left hqp (by omega)
    have h_pos : 0 < p ^ b * q₀ ^ (n - a) := Nat.mul_pos (Nat.pow_pos hp_pos) (Nat.pow_pos hq_pos)
    have h_eq1 : p ^ b * q₀ ^ (n - b) = (p ^ b * q₀ ^ (n - a)) * q₀ ^ (a - b) := by
      nth_rw 1 [h_split_nb]; rw [pow_add, mul_assoc]
    have h_eq2 : p ^ a * q₀ ^ (n - a) = (p ^ b * q₀ ^ (n - a)) * p ^ (a - b) := by
      nth_rw 1 [h_split_a]; rw [pow_add]; ring
    rw [h_eq1, h_eq2] at h_le
    exact absurd h_le (not_le_of_gt (Nat.mul_lt_mul_of_pos_left h_pow_lt h_pos))
  · intro hab
    have h_split_b : b = a + (b - a) := by omega
    have h_split_na : n - a = (n - b) + (b - a) := by omega
    have h_pow_le := Nat.pow_le_pow_left hqp.le (b - a)
    have h_eq1 : p ^ a * q₀ ^ (n - a) = (p ^ a * q₀ ^ (n - b)) * q₀ ^ (b - a) := by
      nth_rw 1 [h_split_na]; rw [pow_add, mul_assoc]
    have h_eq2 : p ^ b * q₀ ^ (n - b) = (p ^ a * q₀ ^ (n - b)) * p ^ (b - a) := by
      nth_rw 1 [h_split_b]; rw [pow_add]; ring
    rw [h_eq1, h_eq2]; exact Nat.mul_le_mul_left _ h_pow_le

private lemma prod_fin_ite_lt {n : ℕ} (r p q₀ : ℕ) (hr : r ≤ n) :
    (∏ q : Fin n, if (q : ℕ) < r then p else q₀) = p ^ r * q₀ ^ (n - r) := by
  have h_part := prod_ite (s := (univ : Finset (Fin n))) (p := fun q ↦ (q : ℕ) < r)
    (fun _ ↦ p) (fun _ ↦ q₀)
  have h_filter_eq : (univ.filter (fun q : Fin n ↦ (q : ℕ) < r)) = univ.image (Fin.castLE hr) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff]
    exact ⟨fun hq ↦ ⟨⟨q, hq⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
  have h_card_lt : #(univ.filter (fun q : Fin n ↦ (q : ℕ) < r)) = r := by
    rw [h_filter_eq, card_image_of_injective _ (Fin.castLE_injective hr), card_fin]
  have h_card_ge : #(univ.filter (fun q : Fin n ↦ ¬(q : ℕ) < r)) = n - r := by
    have h_sum := Finset.card_filter_add_card_filter_not (fun q : Fin n ↦ (q : ℕ) < r)
      (s := univ)
    rw [card_fin, h_card_lt] at h_sum; omega
  rw [h_part, prod_const, prod_const, h_card_lt, h_card_ge]

private lemma wTuple_rank_iff {n m B K_pair : ℕ} (hB : B = m * K_pair + 1)
    (P Q : Fin m → Finset ℕ) (u : Fin m → Fin n → ℤ)
    (hP_spec : ∀ r : Fin m, 0 ∈ P r ∧ 0 ∈ Q r ∧
      #(((r : ℕ) + 1) • P r) = #(((r : ℕ) + 1) • Q r) + 1 ∧
      ∀ h : ℕ, 1 ≤ h → h ≠ (r : ℕ) + 1 → #(h • P r) = #(h • Q r))
    (hPQ_lt : ∀ r : Fin m, (∀ x ∈ P r, x < K_pair) ∧ (∀ x ∈ Q r, x < K_pair))
    {h : ℕ} (hh1 : 1 ≤ h) (hh2 : h ≤ m) (i j : Fin n) :
    let u' := fun r ↦ rankNormalize (u r)
    let W := fun k ↦ digitSum B fun t : Fin (m * n) ↦
      let rq := finProdFinEquiv.symm t; if (rq.2 : ℕ) < u' rq.1 k then P rq.1 else Q rq.1
    #(h • W i) ≤ #(h • W j) ↔ u ⟨h - 1, by omega⟩ i ≤ u ⟨h - 1, by omega⟩ j := by
  intro u' W
  set h₀ : Fin m := ⟨h - 1, by omega⟩
  have hh₀_val : (h₀ : ℕ) + 1 = h := Nat.sub_add_cancel hh1
  have hS_lt : ∀ k t, ∀ x ∈ (fun t : Fin (m * n) ↦
      let rq := finProdFinEquiv.symm t
      if (rq.2 : ℕ) < u' rq.1 k then P rq.1 else Q rq.1) t, x < K_pair := by
    intro k t x hx; dsimp only at hx; split_ifs at hx; exacts [(hPQ_lt _).1 x hx, (hPQ_lt _).2 x hx]
  have h_card_W : ∀ k : Fin n, #(h • W k) = (∏ r ∈ univ.erase h₀, #(h • Q r) ^ n) *
      (#(h • P h₀) ^ (u' h₀ k) * #(h • Q h₀) ^ (n - u' h₀ k)) := by
    intro k
    rw [card_nsmul_digitSum (by rw [hB]) _ (hS_lt k) hh2,
      (Fintype.prod_equiv finProdFinEquiv
        (fun p ↦ #(h • (let rq := finProdFinEquiv.symm (finProdFinEquiv p)
          if (rq.2 : ℕ) < u' rq.1 k then P rq.1 else Q rq.1)))
        (fun t ↦ #(h • (let rq := finProdFinEquiv.symm t
          if (rq.2 : ℕ) < u' rq.1 k then P rq.1 else Q rq.1)))
        fun t ↦ by simp).symm,
      Fintype.prod_prod_type]
    have h_simp : ∀ r : Fin m, ∀ q : Fin n,
        #(h • (let rq := finProdFinEquiv.symm (finProdFinEquiv (r, q))
          if (rq.2 : ℕ) < u' rq.1 k then P rq.1 else Q rq.1)) =
        if (q : ℕ) < u' r k then #(h • P r) else #(h • Q r) := fun r q ↦ by
      rw [Equiv.symm_apply_apply]; dsimp only; split_ifs <;> rfl
    simp_rw [h_simp]
    rw [← mul_prod_erase univ (fun r ↦ ∏ q : Fin n,
      if (q : ℕ) < u' r k then #(h • P r) else #(h • Q r)) (mem_univ h₀), mul_comm]
    congr 1
    · refine prod_congr rfl fun r hr ↦ ?_
      have h_neq : h ≠ (r : ℕ) + 1 := fun heq ↦ ne_of_mem_erase hr (Fin.ext (by omega))
      have hPQ_eq := (hP_spec r).2.2.2 h hh1 h_neq
      calc (∏ q : Fin n, if (q : ℕ) < u' r k then #(h • P r) else #(h • Q r))
          = ∏ _q : Fin n, #(h • Q r) := prod_congr rfl fun q _ ↦ by
            split_ifs <;> [exact hPQ_eq; rfl]
        _ = #(h • Q r) ^ n := by simp
    · exact prod_fin_ite_lt (u' h₀ k) #(h • P h₀) #(h • Q h₀) (rankNormalize_le_card _ _)
  have hC_pos : 0 < ∏ r ∈ univ.erase h₀, #(h • Q r) ^ n := Nat.pos_of_ne_zero
    (prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero n
      (card_pos.mpr ⟨0, zero_mem_nsmul_nat (hP_spec r).2.1 h⟩).ne')
  have hq_ge1 : 1 ≤ #(h • Q h₀) := card_pos.mpr ⟨0, zero_mem_nsmul_nat (hP_spec h₀).2.1 h⟩
  have hqp : #(h • Q h₀) < #(h • P h₀) := by
    have h_eq := (hP_spec h₀).2.2.1; rw [hh₀_val] at h_eq; omega
  rw [h_card_W i, h_card_W j, Nat.mul_le_mul_left_iff hC_pos,
    prod_ite_card_mono hq_ge1 hqp (rankNormalize_le_card _ _) (rankNormalize_le_card _ _)]
  exact rankNormalize_le_iff (u h₀) i j

/-- **Kravitz's Realization Theorem (`ℕ` form)**: for `n ≥ 1`, `m ≥ 1`, `u : Fin m → Fin n → ℤ`,
and `uInf : Fin n → ℤ`, there exist nonempty finite sets `A : Fin n → Finset ℕ` such that
`PaperLib.Fin.rankNormalize (fun i ↦ (#(h • A i) : ℤ)) = PaperLib.Fin.rankNormalize (u ⟨h - 1, _⟩)`
for all `1 ≤ h ≤ m`, and
`PaperLib.Fin.rankNormalize (fun i ↦ (#(h • A i) : ℤ)) = PaperLib.Fin.rankNormalize uInf`
for all `h > m`. -/
theorem exists_nat_tuple_rankNormalize_nsmul_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u : Fin m → Fin n → ℤ) (uInf : Fin n → ℤ) :
    ∃ A : Fin n → Finset ℕ, (∀ i, (A i).Nonempty) ∧
      (∀ h : ℕ, 1 ≤ h → ∀ (hh : h ≤ m),
        rankNormalize (fun i ↦ (#(h • A i) : ℤ)) =
          rankNormalize (u ⟨h - 1, by omega⟩)) ∧
      (∀ h : ℕ, m < h →
        rankNormalize (fun i ↦ (#(h • A i) : ℤ)) = rankNormalize uInf) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set P : Fin m → Finset ℕ := fun r ↦ (gapPair ((r : ℕ) + 1)).1
  set Q : Fin m → Finset ℕ := fun r ↦ (gapPair ((r : ℕ) + 1)).2
  have hP_spec : ∀ r : Fin m, 0 ∈ P r ∧ 0 ∈ Q r ∧
      #(((r : ℕ) + 1) • P r) = #(((r : ℕ) + 1) • Q r) + 1 ∧
      ∀ h : ℕ, 1 ≤ h → h ≠ (r : ℕ) + 1 → #(h • P r) = #(h • Q r) :=
    fun r ↦ gapPair_spec (Nat.succ_pos (r : ℕ))
  set K_pair : ℕ := univ.sup (fun r : Fin m ↦ max ((P r).sup id) ((Q r).sup id)) + 1
  have hPQ_lt : ∀ r : Fin m, (∀ x ∈ P r, x < K_pair) ∧ (∀ x ∈ Q r, x < K_pair) := fun r ↦
    ⟨fun x hx ↦ Nat.lt_succ_of_le ((le_sup (f := id) hx).trans ((le_max_left _ _).trans
      (le_sup (f := fun s : Fin m ↦ max ((P s).sup id) ((Q s).sup id)) (mem_univ r)))),
     fun x hx ↦ Nat.lt_succ_of_le ((le_sup (f := id) hx).trans ((le_max_right _ _).trans
      (le_sup (f := fun s : Fin m ↦ max ((P s).sup id) ((Q s).sup id)) (mem_univ r))))⟩
  set B := m * K_pair + 1
  set W : Fin n → Finset ℕ := fun i ↦ digitSum B fun t : Fin (m * n) ↦
    let rq := finProdFinEquiv.symm t
    if (rq.2 : ℕ) < rankNormalize (u rq.1) i then P rq.1 else Q rq.1
  have h0W : ∀ i, 0 ∈ W i := fun i ↦ zero_mem_digitSum B fun t ↦ by
    dsimp only; split_ifs; exacts [(hP_spec _).1, (hP_spec _).2.1]
  set M_W := univ.sup (fun i : Fin n ↦ (W i).sup id)
  have hWM : ∀ i, ∀ x ∈ W i, x ≤ M_W := fun i x hx ↦
    (le_sup (f := id) hx).trans (le_sup (f := fun j : Fin n ↦ (W j).sup id) (mem_univ i))
  set D := m * M_W + 1; set uInfImg := univ.image uInf
  have huInf_ne : uInfImg.Nonempty := univ_nonempty.image uInf
  set uMin := uInfImg.min' huInf_ne; set uMax := uInfImg.max' huInf_ne
  have huMin_le : ∀ i : Fin n, uMin ≤ uInf i :=
    fun i ↦ min'_le uInfImg (uInf i) (mem_image_of_mem uInf (mem_univ i))
  have hle_uMax : ∀ i : Fin n, uInf i ≤ uMax :=
    fun i ↦ le_max' uInfImg (uInf i) (mem_image_of_mem uInf (mem_univ i))
  set K_inf := Int.natAbs (uMax - uMin) + 1
  set L := 2 * (m * (D + 1) + K_inf + 1)
  set a : Fin n → ℕ := fun i ↦ (m + 2) * L - K_inf + Int.natAbs (uInf i - uMin)
  have hK_le_L : K_inf ≤ L := by dsimp only [L]; omega
  have hD_eq : m * M_W + 2 = D + 1 := by dsimp only [D]
  have hL_bound : 2 * (m * (m * M_W + 2) + 1) ≤ L := by rw [hD_eq]; dsimp only [L]; omega
  have ha_lo : ∀ i, (m + 1) * L + m * (m * M_W + 2) < a i := fun i ↦ by
    rw [hD_eq]; have : m * (D + 1) + K_inf < L := by dsimp only [L]; omega
    have : (m + 2) * L = (m + 1) * L + L := by ring
    dsimp only [a]; omega
  have ha_hi : ∀ i, a i ≤ (m + 2) * L := fun i ↦ by
    have : (Int.natAbs (uInf i - uMin) : ℤ) = uInf i - uMin :=
      Int.natAbs_of_nonneg (sub_nonneg.mpr (huMin_le i))
    have : uInf i - uMin ≤ uMax - uMin := sub_le_sub_right (hle_uMax i) uMin
    have : K_inf ≤ (m + 2) * L := le_trans hK_le_L (Nat.le_mul_of_pos_left L (by omega))
    dsimp only [a]; omega
  set A : Fin n → Finset ℕ := fun i ↦ capSet L (a i) ((insert D (W i)).image (D - ·))
  refine ⟨A, fun i ↦ ⟨0, zero_mem_capSet⟩, ?_, ?_⟩
  · intro h hh1 hh2; rw [rankNormalize_eq_iff]; intro i j
    have hAi := card_nsmul_capSet (h0W i) hm (hWM i) hL_bound (ha_lo i) hh1 hh2
    have hAj := card_nsmul_capSet (h0W j) hm (hWM j) hL_bound (ha_lo j) hh1 hh2
    dsimp only [A, D] at hAi hAj ⊢
    rw [Nat.cast_le, hAi, hAj, Nat.add_le_add_iff_left]
    exact wTuple_rank_iff rfl P Q u hP_spec hPQ_lt hh1 hh2 i j
  · intro h hh; rw [rankNormalize_eq_iff]; intro i j
    have hAi := nsmul_capSet_eq_Icc_of_gt (h0W i) hm hL_bound (ha_lo i) (ha_hi i) hh
    have hAj := nsmul_capSet_eq_Icc_of_gt (h0W j) hm hL_bound (ha_lo j) (ha_hi j) hh
    dsimp only [A, D] at hAi hAj ⊢
    rw [hAi, hAj, Nat.card_Icc, Nat.sub_zero, Nat.card_Icc, Nat.sub_zero, Nat.cast_le,
      Nat.add_le_add_iff_right, Nat.mul_le_mul_left_iff (by omega : 0 < h)]
    have : K_inf ≤ (m + 2) * L := le_trans hK_le_L (Nat.le_mul_of_pos_left L (by omega))
    have : (Int.natAbs (uInf i - uMin) : ℤ) = uInf i - uMin :=
      Int.natAbs_of_nonneg (sub_nonneg.mpr (huMin_le i))
    have : (Int.natAbs (uInf j - uMin) : ℤ) = uInf j - uMin :=
      Int.natAbs_of_nonneg (sub_nonneg.mpr (huMin_le j))
    dsimp only [a]; omega

private lemma card_nsmul_image_natCast (A : Finset ℕ) (h : ℕ) :
    #(h • A.image (Nat.castAddMonoidHom ℤ)) = #(h • A) := by
  have h_eq : h • A.image (Nat.castAddMonoidHom ℤ) =
      (h • A).image (Nat.castAddMonoidHom ℤ) := by
    induction h with
    | zero => rw [zero_nsmul, zero_nsmul]; ext x; simp [Finset.mem_zero]
    | succ k ih => rw [succ_nsmul, succ_nsmul, ih, ← image_add (Nat.castAddMonoidHom ℤ)]
  rw [h_eq]
  exact card_image_of_injective _ fun x y hxy ↦ Nat.cast_injective hxy

/-- **Kravitz's Realization Theorem**: for `n ≥ 1`, `m ≥ 1`, `u : Fin m → Fin n → ℤ`, and
`uInf : Fin n → ℤ`, there exist nonempty finite sets `A : Fin n → Finset ℤ` such that
`PaperLib.Fin.rankNormalize (fun i ↦ (#(h • A i) : ℤ)) = PaperLib.Fin.rankNormalize (u ⟨h - 1, _⟩)`
for all `1 ≤ h ≤ m`, and
`PaperLib.Fin.rankNormalize (fun i ↦ (#(h • A i) : ℤ)) = PaperLib.Fin.rankNormalize uInf`
for all `h > m`. -/
theorem exists_tuple_rankNormalize_nsmul_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u : Fin m → Fin n → ℤ) (uInf : Fin n → ℤ) :
    ∃ A : Fin n → Finset ℤ, (∀ i, (A i).Nonempty) ∧
      (∀ h : ℕ, 1 ≤ h → ∀ (hh : h ≤ m),
        rankNormalize (fun i ↦ (#(h • A i) : ℤ)) =
          rankNormalize (u ⟨h - 1, by omega⟩)) ∧
      (∀ h : ℕ, m < h →
        rankNormalize (fun i ↦ (#(h • A i) : ℤ)) = rankNormalize uInf) := by
  obtain ⟨A, hAne, hfin, hinf⟩ := exists_nat_tuple_rankNormalize_nsmul_eq hn hm u uInf
  refine ⟨fun i ↦ (A i).image (Nat.castAddMonoidHom ℤ), fun i ↦ (hAne i).image _, ?_, ?_⟩
  · intro h hh1 hh2; simpa only [card_nsmul_image_natCast] using hfin h hh1 hh2
  · intro h hh; simpa only [card_nsmul_image_natCast] using hinf h hh

end Realization

end PaperLib.Finset

end
