/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Data.Finsupp.Defs
public import TauCeti.Analysis.Normed.Lp.Basis

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Plegma Families, Finite $\ell_p$ Norms, Block Sequences, and Asymptotic Models

This module provides the foundational combinatorial, norm, and asymptotic-model infrastructure for
asymptotic $\ell_p$ Banach space theory:

1. **Plegma and strict plegma families**: `PaperLib.Finset.IsPlegma`,
   `PaperLib.Finset.IsStrictPlegma`, `PaperLib.Finset.IsPlegmaOn`,
   `PaperLib.Finset.IsStrictPlegmaOn`, `PaperLib.Finset.strictPlegmaOfFinset`, and existence of
   strict plegma families inside arbitrary infinite subsets of $\mathbb{N}$.
2. **Finite $\ell_p$ norms**: `PaperLib.NormedSpace.lpFinNorm`,
   `PaperLib.NormedSpace.lpFinsuppNorm`, `PaperLib.NormedSpace.lpFinProdNorm`, homogeneity,
   monotonicity, zero characterizations, and exact isometric identification on canonical finitely
   supported `ℓ^p` vectors.
3. **Block sequences and normalized families**: `PaperLib.NormedSpace.IsSchauderBlockSequence`,
   `PaperLib.NormedSpace.IsSuccessiveBlocks`, `PaperLib.NormedSpace.normalizedBlockSeqs`, and
   `PaperLib.NormedSpace.normalizedWeaklyNullSeqs`.
4. **Asymptotic models (Halbeisen–Odell)**: `PaperLib.NormedSpace.GeneratesAsymptoticModel`,
   `PaperLib.NormedSpace.IsEquivSequences`, `PaperLib.NormedSpace.AdmitsUniqueAsymptoticModel`,
   `PaperLib.NormedSpace.AdmitsAsymptoticModelEquivLp`, universe-polymorphic equivalence transfer,
   and `PaperLib.NormedSpace.AdmitsAsymptoticModelEquivLp.admitsUniqueAsymptoticModel`.

## Main declarations

- `PaperLib.Finset.IsPlegma`, `PaperLib.Finset.IsStrictPlegma`, `PaperLib.Finset.IsPlegmaOn`,
  `PaperLib.Finset.IsStrictPlegmaOn`, `PaperLib.Finset.strictPlegmaOfFinset`,
  `PaperLib.Finset.exists_strictPlegmaOn_of_infinite`
- `PaperLib.NormedSpace.lpFinNorm`, `PaperLib.NormedSpace.lpFinsuppNorm`,
  `PaperLib.NormedSpace.lpFinProdNorm`
- `PaperLib.NormedSpace.IsSchauderBlockSequence`, `PaperLib.NormedSpace.IsSuccessiveBlocks`,
  `PaperLib.NormedSpace.normalizedBlockSeqs`, `PaperLib.NormedSpace.normalizedWeaklyNullSeqs`
- `PaperLib.NormedSpace.GeneratesAsymptoticModel`, `PaperLib.NormedSpace.IsEquivSequences`,
  `PaperLib.NormedSpace.AdmitsUniqueAsymptoticModel`,
  `PaperLib.NormedSpace.AdmitsAsymptoticModelEquivLp`,
  `PaperLib.NormedSpace.AdmitsUniqueAsymptoticModel.isEquivSequences`,
  `PaperLib.NormedSpace.AdmitsAsymptoticModelEquivLp.equiv_lp`,
  `PaperLib.NormedSpace.AdmitsAsymptoticModelEquivLp.isEquivSequences_lp`,
  `PaperLib.NormedSpace.AdmitsAsymptoticModelEquivLp.admitsUniqueAsymptoticModel`
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib

/-! ### 1. Plegma and Strict Plegma Families -/

namespace Finset

section Plegma

/-- A tuple family `s : Fin l → Fin k → ℕ` is a *plegma* (`\mathrm{Plm}_l([\mathbb{N}]^k)`) if
each row `s i` is strictly increasing, earlier columns lie strictly below later columns, and
entries within each column are nondecreasing in the row index. -/
@[expose] def IsPlegma {l k : ℕ} (s : Fin l → Fin k → ℕ) : Prop :=
  (∀ i : Fin l, StrictMono (s i)) ∧
    (∀ i₁ i₂ : Fin l, ∀ {j₁ j₂ : Fin k}, j₁ < j₂ → s i₁ j₁ < s i₂ j₂) ∧
    (∀ {i₁ i₂ : Fin l} (j : Fin k), i₁ < i₂ → s i₁ j ≤ s i₂ j)

/-- Definitional equality for `PaperLib.Finset.IsPlegma`. -/
theorem isPlegma_def {l k : ℕ} (s : Fin l → Fin k → ℕ) :
    IsPlegma s = ((∀ i : Fin l, StrictMono (s i)) ∧
      (∀ i₁ i₂ : Fin l, ∀ {j₁ j₂ : Fin k}, j₁ < j₂ → s i₁ j₁ < s i₂ j₂) ∧
      (∀ {i₁ i₂ : Fin l} (j : Fin k), i₁ < i₂ → s i₁ j ≤ s i₂ j)) := rfl

/-- Characterization of `PaperLib.Finset.IsPlegma`. -/
@[grind =]
theorem isPlegma_iff {l k : ℕ} {s : Fin l → Fin k → ℕ} :
    IsPlegma s ↔ (∀ i : Fin l, StrictMono (s i)) ∧
      (∀ i₁ i₂ : Fin l, ∀ {j₁ j₂ : Fin k}, j₁ < j₂ → s i₁ j₁ < s i₂ j₂) ∧
      (∀ {i₁ i₂ : Fin l} (j : Fin k), i₁ < i₂ → s i₁ j ≤ s i₂ j) := Iff.rfl

/-- A tuple family `s : Fin l → Fin k → ℕ` is a *strict plegma* (`\mathrm{S\text{-}Plm}_l`) if
each row `s i` is strictly increasing, earlier columns lie strictly below later columns, and
entries within each column are strictly increasing in the row index. -/
@[expose] def IsStrictPlegma {l k : ℕ} (s : Fin l → Fin k → ℕ) : Prop :=
  (∀ i : Fin l, StrictMono (s i)) ∧
    (∀ i₁ i₂ : Fin l, ∀ {j₁ j₂ : Fin k}, j₁ < j₂ → s i₁ j₁ < s i₂ j₂) ∧
    (∀ {i₁ i₂ : Fin l} (j : Fin k), i₁ < i₂ → s i₁ j < s i₂ j)

/-- Definitional equality for `PaperLib.Finset.IsStrictPlegma`. -/
theorem isStrictPlegma_def {l k : ℕ} (s : Fin l → Fin k → ℕ) :
    IsStrictPlegma s = ((∀ i : Fin l, StrictMono (s i)) ∧
      (∀ i₁ i₂ : Fin l, ∀ {j₁ j₂ : Fin k}, j₁ < j₂ → s i₁ j₁ < s i₂ j₂) ∧
      (∀ {i₁ i₂ : Fin l} (j : Fin k), i₁ < i₂ → s i₁ j < s i₂ j)) := rfl

/-- Characterization of `PaperLib.Finset.IsStrictPlegma`. -/
@[grind =]
theorem isStrictPlegma_iff {l k : ℕ} {s : Fin l → Fin k → ℕ} :
    IsStrictPlegma s ↔ (∀ i : Fin l, StrictMono (s i)) ∧
      (∀ i₁ i₂ : Fin l, ∀ {j₁ j₂ : Fin k}, j₁ < j₂ → s i₁ j₁ < s i₂ j₂) ∧
      (∀ {i₁ i₂ : Fin l} (j : Fin k), i₁ < i₂ → s i₁ j < s i₂ j) := Iff.rfl

/-- A tuple family `s : Fin l → Fin k → ℕ` is a *plegma in `M`* if it is a plegma in `M`. -/
@[expose] def IsPlegmaOn (M : Set ℕ) {l k : ℕ} (s : Fin l → Fin k → ℕ) : Prop :=
  IsPlegma s ∧ ∀ i j, s i j ∈ M

/-- Characterization of `PaperLib.Finset.IsPlegmaOn`. -/
@[grind =] theorem isPlegmaOn_iff {M : Set ℕ} {l k : ℕ} {s : Fin l → Fin k → ℕ} :
    IsPlegmaOn M s ↔ IsPlegma s ∧ ∀ i j, s i j ∈ M := Iff.rfl

/-- A tuple family `s : Fin l → Fin k → ℕ` is a *strict plegma in `M`* if it is a strict plegma
taking all values in `M : Set ℕ`. -/
@[expose] def IsStrictPlegmaOn (M : Set ℕ) {l k : ℕ} (s : Fin l → Fin k → ℕ) : Prop :=
  IsStrictPlegma s ∧ ∀ i j, s i j ∈ M

/-- Characterization of `PaperLib.Finset.IsStrictPlegmaOn`. -/
@[grind =] theorem isStrictPlegmaOn_iff {M : Set ℕ} {l k : ℕ} {s : Fin l → Fin k → ℕ} :
    IsStrictPlegmaOn M s ↔ IsStrictPlegma s ∧ ∀ i j, s i j ∈ M := Iff.rfl

/-- Every strict plegma family is a plegma family. -/
theorem IsStrictPlegma.isPlegma {l k : ℕ} {s : Fin l → Fin k → ℕ} (hs : IsStrictPlegma s) :
    IsPlegma s := ⟨hs.1, hs.2.1, fun _ h ↦ (hs.2.2 _ h).le⟩

/-- Composing a plegma family with a strictly increasing map yields a plegma family. -/
theorem IsPlegma.comp_strictMono {l k : ℕ} {s : Fin l → Fin k → ℕ} (hs : IsPlegma s)
    {m : ℕ → ℕ} (hm : StrictMono m) : IsPlegma (fun i j ↦ m (s i j)) :=
  ⟨fun i ↦ hm.comp (hs.1 i), fun i₁ i₂ _ _ h ↦ hm (hs.2.1 i₁ i₂ h),
    fun j h ↦ hm.monotone (hs.2.2 j h)⟩

/-- Composing a strict plegma family with a strictly increasing map yields a strict plegma. -/
theorem IsStrictPlegma.comp_strictMono {l k : ℕ} {s : Fin l → Fin k → ℕ} (hs : IsStrictPlegma s)
    {m : ℕ → ℕ} (hm : StrictMono m) : IsStrictPlegma (fun i j ↦ m (s i j)) :=
  ⟨fun i ↦ hm.comp (hs.1 i), fun i₁ i₂ _ _ h ↦ hm (hs.2.1 i₁ i₂ h),
    fun j h ↦ hm (hs.2.2 j h)⟩

/-- Every entry of a plegma family is bounded below by its `(0, 0)` entry. -/
theorem IsPlegma.le_of_zero_le {l k : ℕ} {s : Fin l → Fin k → ℕ} (hs : IsPlegma s)
    {k₀ : ℕ} (hl : 0 < l) (hk : 0 < k) (h0 : k₀ ≤ s ⟨0, hl⟩ ⟨0, hk⟩)
    (i : Fin l) (j : Fin k) : k₀ ≤ s i j := by
  refine h0.trans ?_
  rcases eq_or_ne j ⟨0, hk⟩ with rfl | hj
  · rcases eq_or_ne i ⟨0, hl⟩ with rfl | hi
    · exact le_rfl
    · exact hs.2.2 ⟨0, hk⟩ (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)))
  · exact (hs.2.1 ⟨0, hl⟩ i (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)))).le

/-- Entries of a strict plegma strictly increase in column-major lexicographic order. -/
theorem IsStrictPlegma.lt_of_lex {l k : ℕ} {s : Fin l → Fin k → ℕ} (hs : IsStrictPlegma s)
    {i₁ i₂ : Fin l} {j₁ j₂ : Fin k} (h : j₁ < j₂ ∨ j₁ = j₂ ∧ i₁ < i₂) : s i₁ j₁ < s i₂ j₂ := by
  rcases h with hj | ⟨rfl, hi⟩
  · exact hs.2.1 i₁ i₂ hj
  · exact hs.2.2 j₁ hi

/-- A strict plegma family is injective as a map on `Fin l × Fin k`. -/
theorem IsStrictPlegma.injective_prod {l k : ℕ} {s : Fin l → Fin k → ℕ} (hs : IsStrictPlegma s) :
    Function.Injective (fun p : Fin l × Fin k ↦ s p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
  · exact absurd heq (hs.lt_of_lex (Or.inl hj)).ne
  · rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · exact absurd heq (hs.lt_of_lex (Or.inr ⟨rfl, hi⟩)).ne
    · rfl
    · exact absurd heq.symm (hs.lt_of_lex (Or.inr ⟨rfl, hi⟩)).ne
  · exact absurd heq.symm (hs.lt_of_lex (Or.inl hj)).ne

/-- The range of a strict plegma of shape `l × k` has cardinality `k * l`. -/
theorem IsStrictPlegma.toFinset_card {l k : ℕ} {s : Fin l → Fin k → ℕ} (hs : IsStrictPlegma s) :
    (Finset.univ.image (fun p : Fin l × Fin k ↦ s p.1 p.2)).card = k * l := by
  rw [Finset.card_image_of_injective _ hs.injective_prod, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- A `Finset ℕ` of cardinality `k * l` arranges canonically into a strict plegma of shape
`l × k`. -/
@[expose] def strictPlegmaOfFinset {l k : ℕ} (A : Finset ℕ) (hA : A.card = k * l) :
    Fin l → Fin k → ℕ :=
  fun i j ↦ A.orderEmbOfFin hA ⟨j.1 * l + i.1, by
    have hj : j.1 + 1 ≤ k := j.2
    calc j.1 * l + i.1 < j.1 * l + l := Nat.add_lt_add_left i.2 _
      _ = (j.1 + 1) * l := by ring
      _ ≤ k * l := Nat.mul_le_mul_right l hj⟩

/-- `strictPlegmaOfFinset A hA` is a strict plegma taking values in `A`. -/
theorem isStrictPlegmaOn_strictPlegmaOfFinset {l k : ℕ} (A : Finset ℕ) (hA : A.card = k * l) :
    IsStrictPlegmaOn (A : Set ℕ) (strictPlegmaOfFinset A hA) := by
  refine ⟨⟨fun i _ _ h ↦ ?_, fun i₁ i₂ _ _ h ↦ ?_, fun {i₁ i₂} j h ↦ ?_⟩, fun i j ↦ ?_⟩
  · apply (A.orderEmbOfFin hA).strictMono
    exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h i.pos) i.1)
  · apply (A.orderEmbOfFin hA).strictMono
    have hj : _ + 1 ≤ _ := h
    change _ * l + i₁.1 < _ * l + i₂.1
    calc _ * l + i₁.1 < _ * l + l := Nat.add_lt_add_left i₁.2 _
      _ = (_ + 1) * l := by ring
      _ ≤ _ * l := Nat.mul_le_mul_right l hj
      _ ≤ _ * l + i₂.1 := Nat.le_add_right _ _
  · exact (A.orderEmbOfFin hA).strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h _))
  · exact Finset.orderEmbOfFin_mem A hA _

/-- Recovering a strict plegma from the finite set of its entries via `strictPlegmaOfFinset`. -/
theorem strictPlegmaOfFinset_image_eq {l k : ℕ} {s : Fin l → Fin k → ℕ}
    (hs : IsStrictPlegma s) :
    strictPlegmaOfFinset (Finset.univ.image (fun p : Fin l × Fin k ↦ s p.1 p.2))
      hs.toFinset_card = s := by
  classical
  ext i j
  let g : Fin (k * l) → ℕ := fun idx ↦
    have hl : 0 < l := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact i.elim0)
    s ⟨idx.1 % l, Nat.mod_lt _ hl⟩ ⟨idx.1 / l, Nat.div_lt_of_lt_mul (mul_comm k l ▸ idx.2)⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    have _hl : 0 < l := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact i.elim0)
    rcases lt_or_eq_of_le (Nat.div_le_div_right (a := a.1) (b := b.1) hab.le) with hlt | heq
    · exact hs.lt_of_lex (Or.inl (Fin.mk_lt_mk.mpr hlt))
    · refine hs.lt_of_lex (Or.inr ⟨Fin.ext heq, Fin.mk_lt_mk.mpr ?_⟩)
      have hab' : a.1 < b.1 := hab
      rw [← Nat.div_add_mod a.1 l, ← Nat.div_add_mod b.1 l, heq] at hab'
      exact Nat.lt_of_add_lt_add_left hab'
  have heq_emb := Finset.orderEmbOfFin_unique hs.toFinset_card
    (fun idx ↦ Finset.mem_image.mpr ⟨(_, _), Finset.mem_univ _, rfl⟩) hg_mono
  have hval := congrFun heq_emb ⟨j.1 * l + i.1, by
    have hj : j.1 + 1 ≤ k := j.2
    calc j.1 * l + i.1 < j.1 * l + l := Nat.add_lt_add_left i.2 _
      _ = (j.1 + 1) * l := by ring
      _ ≤ k * l := Nat.mul_le_mul_right l hj⟩
  rw [strictPlegmaOfFinset, ← hval]; dsimp only [g]
  have hmod : (j.1 * l + i.1) % l = i.1 := Nat.mul_add_mod_of_lt i.2
  have hdiv : (j.1 * l + i.1) / l = j.1 := by
    rw [mul_comm j.1 l, Nat.mul_add_div i.pos, Nat.div_eq_of_lt i.2, add_zero]
  congr 1 <;> exact Fin.ext (by first | exact hmod | exact hdiv)

/-- A single-column family is a strict plegma iff its column is strictly increasing. -/
theorem isStrictPlegma_finOne_iff {n : ℕ} {s : Fin n → Fin 1 → ℕ} :
    IsStrictPlegma s ↔ StrictMono (fun i : Fin n ↦ s i 0) := by
  refine ⟨fun hs _ _ h ↦ hs.2.2 0 h, fun hm ↦ ⟨fun i a b h ↦ ?_, fun _ _ a b h ↦ ?_, ?_⟩⟩
  · exfalso; omega
  · exfalso; omega
  · intro i₁ i₂ j h; rw [Fin.eq_zero j]; exact hm h

/-- Every infinite `M ⊆ ℕ` contains a strict plegma of shape `l × k` bounded below by `k₀`. -/
theorem exists_strictPlegmaOn_of_infinite {M : Set ℕ} (hM : M.Infinite) (l k k₀ : ℕ) :
    ∃ s : Fin l → Fin k → ℕ, IsStrictPlegmaOn M s ∧ ∀ i j, k₀ ≤ s i j := by
  have hdiff : (M \ Set.Iio k₀).Infinite := hM.sdiff (Set.finite_Iio k₀)
  have hMtail : (M ∩ Set.Ici k₀).Infinite := hdiff.mono fun x (hx : x ∈ M \ Set.Iio k₀) ↦
    ⟨hx.1, Set.mem_Ici.mpr (not_lt.mp (Set.mem_Iio.not.mp hx.2))⟩
  obtain ⟨A, hAM, hAcard⟩ := hMtail.exists_subset_card_eq (k * l)
  refine ⟨strictPlegmaOfFinset A hAcard, ?_, fun i j ↦ ?_⟩
  · have h := isStrictPlegmaOn_strictPlegmaOfFinset A hAcard
    exact ⟨h.1, fun i j ↦ (hAM (h.2 i j)).1⟩
  · exact (hAM ((isStrictPlegmaOn_strictPlegmaOfFinset A hAcard).2 i j)).2

end Plegma

end Finset

/-! ### 2. Finite $\ell^p$ Norms and Sequence Spaces -/

namespace NormedSpace

section LpFinNorm

/-- The finite $\ell^p$ norm `(\sum_i |a_i|^p)^{1/p}` for `0 < p` (and `0` otherwise). -/
@[expose] noncomputable def lpFinNorm (p : ℝ) {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  if 0 < p then (∑ i : ι, |a i| ^ p) ^ (1 / p) else 0

/-- The finite-support $\ell^p$ norm on `ℕ →₀ ℝ`. -/
@[expose] noncomputable def lpFinsuppNorm (p : ℝ) (a : ℕ →₀ ℝ) : ℝ :=
  if 0 < p then (∑ i ∈ a.support, |a i| ^ p) ^ (1 / p) else 0

/-- The finite product $\ell^p$ norm on `Fin l → Fin n → ℝ`. -/
@[expose] noncomputable def lpFinProdNorm (p : ℝ) {l n : ℕ} (a : Fin l → Fin n → ℝ) : ℝ :=
  lpFinNorm p (Function.uncurry a)

/-- Explicit formula for `lpFinNorm p a` when `0 < p`. -/
lemma lpFinNorm_of_pos {p : ℝ} (hp : 0 < p) {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    lpFinNorm p a = (∑ i : ι, |a i| ^ p) ^ (1 / p) := by simp [lpFinNorm, hp]

/-- Explicit double-sum formula for `lpFinProdNorm p a` when `0 < p`. -/
lemma lpFinProdNorm_of_pos {p : ℝ} (hp : 0 < p) {l n : ℕ} (a : Fin l → Fin n → ℝ) :
    lpFinProdNorm p a = (∑ i : Fin l, ∑ j : Fin n, |a i j| ^ p) ^ (1 / p) := by
  rw [lpFinProdNorm, lpFinNorm_of_pos hp, Fintype.sum_prod_type]; rfl

/-- Explicit formula for `lpFinsuppNorm p a` when `0 < p`. -/
lemma lpFinsuppNorm_of_pos {p : ℝ} (hp : 0 < p) (a : ℕ →₀ ℝ) :
    lpFinsuppNorm p a = (∑ i ∈ a.support, |a i| ^ p) ^ (1 / p) := by simp [lpFinsuppNorm, hp]

/-- The finite `\ell_p` norm is nonnegative. -/
lemma lpFinNorm_nonneg (p : ℝ) {ι : Type*} [Fintype ι] (a : ι → ℝ) : 0 ≤ lpFinNorm p a := by
  by_cases hp : 0 < p
  · rw [lpFinNorm_of_pos hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  · simp [lpFinNorm, hp]

/-- The finite product `\ell_p` norm is nonnegative. -/
lemma lpFinProdNorm_nonneg (p : ℝ) {l n : ℕ} (a : Fin l → Fin n → ℝ) : 0 ≤ lpFinProdNorm p a :=
  lpFinNorm_nonneg p _

/-- The finite-support `\ell_p` norm is nonnegative. -/
lemma lpFinsuppNorm_nonneg (p : ℝ) (a : ℕ →₀ ℝ) : 0 ≤ lpFinsuppNorm p a := by
  by_cases hp : 0 < p
  · rw [lpFinsuppNorm_of_pos hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  · simp [lpFinsuppNorm, hp]

/-- The finite `\ell_p` norm of the zero vector is `0`. -/
lemma lpFinNorm_zero (p : ℝ) {ι : Type*} [Fintype ι] : lpFinNorm p (0 : ι → ℝ) = 0 := by
  by_cases hp : 0 < p
  · rw [lpFinNorm_of_pos hp]; simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]
  · simp [lpFinNorm, hp]

/-- The finite product `\ell_p` norm of the zero matrix is `0`. -/
lemma lpFinProdNorm_zero (p : ℝ) {l n : ℕ} : lpFinProdNorm p (0 : Fin l → Fin n → ℝ) = 0 :=
  lpFinNorm_zero p

/-- The finite-support `\ell_p` norm of `0` is `0`. -/
lemma lpFinsuppNorm_zero (p : ℝ) : lpFinsuppNorm p 0 = 0 := by
  by_cases hp : 0 < p
  · rw [lpFinsuppNorm_of_pos hp]; simp [Real.zero_rpow (inv_ne_zero hp.ne')]
  · simp [lpFinsuppNorm, hp]

/-- Positive homogeneity of `lpFinNorm`. -/
lemma lpFinNorm_smul (p r : ℝ) {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    lpFinNorm p (fun i ↦ r * a i) = |r| * lpFinNorm p a := by
  by_cases hp : 0 < p
  · rw [lpFinNorm_of_pos hp, lpFinNorm_of_pos hp]
    have hmul : ∑ i : ι, |r * a i| ^ p = |r| ^ p * ∑ i : ι, |a i| ^ p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_mul, Real.mul_rpow (abs_nonneg r) (abs_nonneg (a i))]
    rw [hmul, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg r) _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg r), mul_one_div_cancel hp.ne', Real.rpow_one]
  · simp [lpFinNorm, hp]

/-- Positive homogeneity of `lpFinProdNorm`. -/
lemma lpFinProdNorm_smul (p r : ℝ) {l n : ℕ} (a : Fin l → Fin n → ℝ) :
    lpFinProdNorm p (fun i j ↦ r * a i j) = |r| * lpFinProdNorm p a :=
  lpFinNorm_smul p r (Function.uncurry a)

/-- Each coordinate is bounded in absolute value by `lpFinNorm p a` for `0 < p`. -/
lemma abs_apply_le_lpFinNorm {p : ℝ} (hp : 0 < p) {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (i : ι) : |a i| ≤ lpFinNorm p a := by
  rw [lpFinNorm_of_pos hp]
  have hle : |a i| ^ p ≤ ∑ j : ι, |a j| ^ p :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (a j)) _) (Finset.mem_univ i)
  calc |a i| = (|a i| ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (∑ j : ι, |a j| ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle (one_div_pos.mpr hp).le

/-- Each matrix entry is bounded in absolute value by `lpFinProdNorm p a` for `0 < p`. -/
lemma abs_apply_le_lpFinProdNorm {p : ℝ} (hp : 0 < p) {l n : ℕ}
    (a : Fin l → Fin n → ℝ) (i : Fin l) (j : Fin n) : |a i j| ≤ lpFinProdNorm p a :=
  abs_apply_le_lpFinNorm hp (Function.uncurry a) (i, j)

/-- For `0 < p`, `lpFinNorm p a = 0` iff `a = 0`. -/
lemma lpFinNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    lpFinNorm p a = 0 ↔ a = 0 :=
  ⟨fun h ↦ funext fun i ↦ abs_nonpos_iff.mp ((abs_apply_le_lpFinNorm hp a i).trans h.le),
    fun h ↦ h ▸ lpFinNorm_zero p⟩

/-- For `0 < p`, `lpFinProdNorm p a = 0` iff `a = 0`. -/
lemma lpFinProdNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {l n : ℕ} (a : Fin l → Fin n → ℝ) :
    lpFinProdNorm p a = 0 ↔ a = 0 := by
  rw [lpFinProdNorm, lpFinNorm_eq_zero_iff hp]
  exact ⟨fun h ↦ funext₂ fun i j ↦ congrFun h (i, j), fun h ↦ by subst h; rfl⟩

/-- Monotonicity of `lpFinNorm` under coordinatewise domination of absolute values. -/
lemma lpFinNorm_mono {p : ℝ} (hp : 0 < p) {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (h : ∀ i, |a i| ≤ |b i|) : lpFinNorm p a ≤ lpFinNorm p b := by
  rw [lpFinNorm_of_pos hp, lpFinNorm_of_pos hp]
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (h i) hp.le)
    (one_div_pos.mpr hp).le

/-- The `\ell_p` norm of the all-ones vector in `ℝ^n` equals `n ^ (1 / p)` for `0 < p`. -/
lemma lpFinNorm_const_one {p : ℝ} (hp : 0 < p) (n : ℕ) :
    lpFinNorm p (fun _ : Fin n ↦ (1 : ℝ)) = (n : ℝ) ^ (1 / p) := by
  rw [lpFinNorm_of_pos hp]; simp

/-- Invariance of `lpFinNorm` under reindexing along an equality `m = n`. -/
lemma lpFinNorm_cast {p : ℝ} {m n : ℕ} (h : m = n) (a : Fin m → ℝ) :
    lpFinNorm p (fun i : Fin n ↦ a ⟨i.1, h ▸ i.2⟩) = lpFinNorm p a := by
  by_cases hp : 0 < p
  · rw [lpFinNorm_of_pos hp, lpFinNorm_of_pos hp]; congr 1
    exact Finset.sum_bij (fun i _ ↦ ⟨i.1, h ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h' ↦ Fin.ext (Fin.mk.inj h'))
      (fun j _ ↦ ⟨⟨j.1, h.symm ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  · simp [lpFinNorm, hp]

/-- Agreement of `lpFinsuppNorm` with `lpFinNorm` on `Fin n` when the support lies below `n`. -/
lemma lpFinsuppNorm_eq_lpFinNorm_of_lt (p : ℝ) {a : ℕ →₀ ℝ} {n : ℕ}
    (hn : ∀ i ∈ a.support, i < n) :
    lpFinsuppNorm p a = lpFinNorm p (fun i : Fin n ↦ a i.1) := by
  by_cases hp : 0 < p
  · rw [lpFinsuppNorm_of_pos hp, lpFinNorm_of_pos hp]; congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ |a i| ^ p) n]
    refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (hn i hi)) fun i _ hi ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hi, abs_zero, Real.zero_rpow hp.ne']
  · simp [lpFinsuppNorm, lpFinNorm, hp]

/-- The `lp` norm of a finite linear combination of unit vectors equals `lpFinsuppNorm`. -/
lemma lp_norm_finsupp_sum_single_eq_lpFinsuppNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ →₀ ℝ) :
    ‖∑ i ∈ a.support, a i • lp.single p i (1 : ℝ)‖ = lpFinsuppNorm p.toReal a := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hsum : ∑ i ∈ a.support, a i • lp.single p i (1 : ℝ) =
      ∑ i ∈ a.support, lp.single p i (a i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hsum, lpFinsuppNorm_of_pos hp0]
  have hres := congrArg (· ^ (1 / p.toReal)) (lp.norm_sum_single hp0 (fun i : ℕ ↦ a i) a.support)
  simpa only [Real.norm_eq_abs, ← Real.rpow_mul (norm_nonneg _),
    mul_one_div_cancel hp0.ne', Real.rpow_one] using hres

end LpFinNorm

/-! ### 3. Block Sequences and Normalized Families -/

section BlockSequences

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A sequence `x : ℕ → X` is a *block sequence* with respect to a Schauder basis `b` of `X` if
there exists a strictly increasing `p : ℕ → ℕ` with `x k ∈ span {b i | p k ≤ i < p (k + 1)}`. -/
@[expose] def IsSchauderBlockSequence (b : SchauderBasis ℝ X) (x : ℕ → X) : Prop :=
  ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ k : ℕ, x k ∈ Submodule.span ℝ (b '' Set.Ico (p k) (p (k + 1)))

/-- Definitional equality for `PaperLib.NormedSpace.IsSchauderBlockSequence`. -/
theorem isSchauderBlockSequence_def (b : SchauderBasis ℝ X) (x : ℕ → X) :
    IsSchauderBlockSequence b x = (∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ k : ℕ, x k ∈ Submodule.span ℝ (b '' Set.Ico (p k) (p (k + 1)))) := rfl

/-- Characterization of `PaperLib.NormedSpace.IsSchauderBlockSequence`. -/
@[grind =] theorem isSchauderBlockSequence_iff {b : SchauderBasis ℝ X} {x : ℕ → X} :
    IsSchauderBlockSequence b x ↔ ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ k : ℕ, x k ∈ Submodule.span ℝ (b '' Set.Ico (p k) (p (k + 1))) := Iff.rfl

/-- Coordinate characterization of a block sequence with respect to a Schauder basis. -/
theorem isSchauderBlockSequence_iff_exists_strictMono_coord {b : SchauderBasis ℝ X} {x : ℕ → X} :
    IsSchauderBlockSequence b x ↔
      ∃ p : ℕ → ℕ, StrictMono p ∧
        ∀ k : ℕ, (∀ i ∉ Set.Ico (p k) (p (k + 1)), b.coord i (x k) = 0) ∧
          x k = ∑ i ∈ Finset.Ico (p k) (p (k + 1)), b.coord i (x k) • b i := by
  constructor
  · rintro ⟨p, hp, hx⟩; refine ⟨p, hp, fun k ↦ ?_⟩
    have hmem := hx k
    rw [← Finset.coe_Ico (p k) (p (k + 1)), ← GeneralSchauderBasis.range_proj_eq_span] at hmem
    obtain ⟨y, hy⟩ := hmem
    have hcoord (i : ℕ) : b.coord i (x k) =
        if i ∈ Finset.Ico (p k) (p (k + 1)) then b.coord i y else 0 := by
      rw [← hy, ContinuousLinearMap.coe_coe, GeneralSchauderBasis.proj_apply, map_sum]
      classical
      simp only [map_smul, b.ortho, smul_eq_mul, Pi.single_apply]
      split_ifs with hi
      · exact (Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
          (fun h ↦ absurd hi h)).trans (by simp)
      · exact Finset.sum_eq_zero fun j hj ↦ by simp [show i ≠ j from fun h ↦ hi (h ▸ hj)]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [hcoord i]; split_ifs with hi'
      · exact absurd (Finset.mem_Ico.mp hi') hi
      · rfl
    · conv_lhs => rw [← hy, ContinuousLinearMap.coe_coe, GeneralSchauderBasis.proj_apply]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hcoord i]; split_ifs; rfl
  · rintro ⟨p, hp, hx⟩; refine ⟨p, hp, fun k ↦ ?_⟩
    rw [(hx k).2]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Ico.mp hi, rfl⟩)

/-- Every subsequence of a Schauder block sequence is again a Schauder block sequence. -/
theorem IsSchauderBlockSequence.comp_strictMono {b : SchauderBasis ℝ X} {x : ℕ → X}
    (hx : IsSchauderBlockSequence b x) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsSchauderBlockSequence b (x ∘ σ) := by
  obtain ⟨p, hp, hmem⟩ := hx
  refine ⟨p ∘ σ, hp.comp hσ, fun k ↦ Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
    (hmem (σ k))⟩
  exact ⟨hi.1, hi.2.trans_le (hp.monotone (Nat.succ_le_of_lt (hσ (Nat.lt_succ_self k))))⟩

/-- A finite tuple `x : Fin n → X` consists of *successive blocks* of `b` supported at or above
`N : ℕ` if `∃ p : Fin (n + 1) → ℕ, StrictMono p ∧ N ≤ p 0` with each `x k` in
`span {b i | p k ≤ i < p (k + 1)}`. -/
@[expose] def IsSuccessiveBlocks (b : SchauderBasis ℝ X) (N : ℕ) {n : ℕ} (x : Fin n → X) : Prop :=
  ∃ p : Fin (n + 1) → ℕ, StrictMono p ∧ N ≤ p 0 ∧
    ∀ k : Fin n, x k ∈ Submodule.span ℝ (b '' Set.Ico (p k.castSucc) (p k.succ))

/-- Definitional equality for `PaperLib.NormedSpace.IsSuccessiveBlocks`. -/
theorem isSuccessiveBlocks_def (b : SchauderBasis ℝ X) (N : ℕ) {n : ℕ} (x : Fin n → X) :
    IsSuccessiveBlocks b N x = (∃ p : Fin (n + 1) → ℕ, StrictMono p ∧ N ≤ p 0 ∧
      ∀ k : Fin n, x k ∈ Submodule.span ℝ (b '' Set.Ico (p k.castSucc) (p k.succ))) := rfl

/-- Characterization of `PaperLib.NormedSpace.IsSuccessiveBlocks`. -/
@[grind =] theorem isSuccessiveBlocks_iff {b : SchauderBasis ℝ X} {N n : ℕ} {x : Fin n → X} :
    IsSuccessiveBlocks b N x ↔ ∃ p : Fin (n + 1) → ℕ, StrictMono p ∧ N ≤ p 0 ∧
      ∀ k : Fin n, x k ∈ Submodule.span ℝ (b '' Set.Ico (p k.castSucc) (p k.succ)) := Iff.rfl

/-- Coordinatewise scalar multiples of successive blocks remain successive blocks. -/
theorem IsSuccessiveBlocks.smul {b : SchauderBasis ℝ X} {N n : ℕ} {x : Fin n → X}
    (hx : IsSuccessiveBlocks b N x) (a : Fin n → ℝ) :
    IsSuccessiveBlocks b N (fun k ↦ a k • x k) := by
  obtain ⟨p, hp, hp0, hmem⟩ := hx
  exact ⟨p, hp, hp0, fun k ↦ Submodule.smul_mem _ (a k) (hmem k)⟩

/-- The family `\mathscr{F}_b(X)` of normalized block sequences of `b`. -/
@[expose] def normalizedBlockSeqs (b : SchauderBasis ℝ X) : Set (ℕ → X) :=
  {x | IsSchauderBlockSequence b x ∧ ∀ n : ℕ, ‖x n‖ = 1}

/-- Membership characterization for `PaperLib.NormedSpace.normalizedBlockSeqs`. -/
@[grind =] theorem mem_normalizedBlockSeqs_iff {b : SchauderBasis ℝ X} {x : ℕ → X} :
    x ∈ normalizedBlockSeqs b ↔ IsSchauderBlockSequence b x ∧ ∀ n : ℕ, ‖x n‖ = 1 := Iff.rfl

/-- `normalizedBlockSeqs b` is closed under passing to subsequences. -/
theorem normalizedBlockSeqs_comp_strictMono {b : SchauderBasis ℝ X} {x : ℕ → X}
    (hx : x ∈ normalizedBlockSeqs b) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    (x ∘ σ) ∈ normalizedBlockSeqs b :=
  ⟨hx.1.comp_strictMono hσ, fun n ↦ hx.2 (σ n)⟩

end BlockSequences

section WeaklyNullSeqs

/-- The family `\mathscr{F}_0(X)` of normalized weakly null sequences in `X`. -/
@[expose] def normalizedWeaklyNullSeqs (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (ℕ → X) :=
  {x | (∀ n : ℕ, ‖x n‖ = 1) ∧ Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0)}

/-- Membership characterization for `PaperLib.NormedSpace.normalizedWeaklyNullSeqs`. -/
@[grind =] theorem mem_normalizedWeaklyNullSeqs_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : ℕ → X} :
    x ∈ normalizedWeaklyNullSeqs X ↔
      (∀ n : ℕ, ‖x n‖ = 1) ∧ Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0) := Iff.rfl

/-- `normalizedWeaklyNullSeqs X` is closed under passing to subsequences. -/
theorem normalizedWeaklyNullSeqs_comp_strictMono {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : ℕ → X}
    (hx : x ∈ normalizedWeaklyNullSeqs X) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    (x ∘ σ) ∈ normalizedWeaklyNullSeqs X :=
  ⟨fun n ↦ hx.1 (σ n), hx.2.comp hσ.tendsto_atTop⟩

end WeaklyNullSeqs

/-! ### 4. Asymptotic Models (Halbeisen–Odell) -/

namespace InducedFinsuppAux

private structure SeqSpace (α : Type) (tag : Type*) : Type where
  val : α →₀ ℝ

private def seqEquiv (α : Type) (tag : Type*) : SeqSpace α tag ≃ (α →₀ ℝ) where
  toFun := SeqSpace.val
  invFun := SeqSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instAddCommGroup (α : Type) (tag : Type*) :
    AddCommGroup (SeqSpace α tag) := (seqEquiv α tag).addCommGroup

private noncomputable instance instModule (α : Type) (tag : Type*) :
    Module ℝ (SeqSpace α tag) where
  smul r x := ⟨r • x.val⟩
  one_smul x := by rcases x with ⟨_⟩; exact congrArg SeqSpace.mk (one_smul ℝ _)
  mul_smul r s x := by rcases x with ⟨_⟩; exact congrArg SeqSpace.mk (mul_smul r s _)
  smul_zero r := congrArg SeqSpace.mk (smul_zero r)
  smul_add r x y := by
    rcases x with ⟨_⟩; rcases y with ⟨_⟩; exact congrArg SeqSpace.mk (smul_add r _ _)
  add_smul r s x := by rcases x with ⟨_⟩; exact congrArg SeqSpace.mk (add_smul r s _)
  zero_smul x := by rcases x with ⟨_⟩; exact congrArg SeqSpace.mk (zero_smul ℝ _)

@[simp] private lemma smul_mk (α : Type) (tag : Type*) (r : ℝ) (x : α →₀ ℝ) :
    r • (⟨x⟩ : SeqSpace α tag) = ⟨r • x⟩ := rfl

private lemma sum_mk (α : Type) (tag : Type*) {ι : Type*} (s : Finset ι) (f : ι → (α →₀ ℝ)) :
    (∑ i ∈ s, (⟨f i⟩ : SeqSpace α tag)) = ⟨∑ i ∈ s, f i⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih]; rfl

private noncomputable def inducedSeminorm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) : AddGroupSeminorm (SeqSpace ℕ (PLift E)) where
  toFun x := ‖x.val.sum fun i r ↦ r • e i‖
  map_zero' := by simp [show (0 : SeqSpace ℕ (PLift E)).val = 0 from rfl]
  add_le' x y := by
    change ‖(x.val + y.val).sum fun i r ↦ r • e i‖ ≤
      ‖x.val.sum fun i r ↦ r • e i‖ + ‖y.val.sum fun i r ↦ r • e i‖
    rw [Finsupp.sum_add_index' (f := x.val) (g := y.val) (h := fun i r ↦ r • e i)
      (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)]
    exact norm_add_le _ _
  neg' x := by
    change ‖(-x.val).sum fun i r ↦ r • e i‖ = ‖x.val.sum fun i r ↦ r • e i‖
    have hneg : (-x.val).sum (fun i r ↦ r • e i) = -(x.val.sum fun i r ↦ r • e i) := by
      simp only [Finsupp.sum, Finsupp.support_neg, Finsupp.coe_neg, Pi.neg_apply, neg_smul,
        Finset.sum_neg_distrib]
    rw [hneg, norm_neg]

end InducedFinsuppAux

section AsymptoticModels

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An array `x : ℕ → ℕ → X` *generates an asymptotic model* `e : ℕ → E` if for every
`ε > 0` and `n : ℕ` there exists `k₀ : ℕ` such that for all strictly increasing `k : Fin n → ℕ`
with `k₀ ≤ k i` and all `a : Fin n → ℝ` with `|a i| ≤ 1`,
`|‖∑ i, a i • x i.1 (k i)‖ - ‖∑ i, a i • e i.1‖| < ε`. -/
@[expose] def GeneratesAsymptoticModel (x : ℕ → ℕ → X) {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (e : ℕ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ k₀ : ℕ, ∀ k : Fin n → ℕ,
    StrictMono k → (∀ i : Fin n, k₀ ≤ k i) →
    ∀ a : Fin n → ℝ, (∀ i : Fin n, |a i| ≤ 1) →
      |‖∑ i : Fin n, a i • x i.1 (k i)‖ - ‖∑ i : Fin n, a i • e i.1‖| < ε

/-- Definitional equality for `PaperLib.NormedSpace.GeneratesAsymptoticModel`. -/
theorem generatesAsymptoticModel_def (x : ℕ → ℕ → X) {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (e : ℕ → E) :
    GeneratesAsymptoticModel x e = (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ k₀ : ℕ, ∀ k : Fin n → ℕ,
      StrictMono k → (∀ i : Fin n, k₀ ≤ k i) → ∀ a : Fin n → ℝ, (∀ i : Fin n, |a i| ≤ 1) →
        |‖∑ i : Fin n, a i • x i.1 (k i)‖ - ‖∑ i : Fin n, a i • e i.1‖| < ε) := rfl

/-- Characterization of `PaperLib.NormedSpace.GeneratesAsymptoticModel`. -/
@[grind =] theorem generatesAsymptoticModel_iff {x : ℕ → ℕ → X} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {e : ℕ → E} :
    GeneratesAsymptoticModel x e ↔ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ k₀ : ℕ, ∀ k : Fin n → ℕ,
      StrictMono k → (∀ i : Fin n, k₀ ≤ k i) → ∀ a : Fin n → ℝ, (∀ i : Fin n, |a i| ≤ 1) →
        |‖∑ i : Fin n, a i • x i.1 (k i)‖ - ‖∑ i : Fin n, a i • e i.1‖| < ε := Iff.rfl

/-- Passing to a common subsequence along columns preserves the generated asymptotic model. -/
theorem GeneratesAsymptoticModel.comp_strictMono {x : ℕ → ℕ → X} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {e : ℕ → E}
    (hx : GeneratesAsymptoticModel x e) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    GeneratesAsymptoticModel (fun i j ↦ x i (σ j)) e := by
  intro ε hε n; obtain ⟨k₀, hk₀⟩ := hx ε hε n
  exact ⟨k₀, fun k hk hk0 a ha ↦
    hk₀ (σ ∘ k) (hσ.comp hk) (fun i ↦ (hk0 i).trans (hσ.id_le (k i))) a ha⟩

/-- An asymptotic model generated by a normalized array consists of unit vectors. -/
theorem GeneratesAsymptoticModel.norm_eq_one {x : ℕ → ℕ → X} (hx_norm : ∀ i j, ‖x i j‖ = 1)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {e : ℕ → E}
    (he : GeneratesAsymptoticModel x e) (i : ℕ) : ‖e i‖ = 1 := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_; rw [Real.dist_eq]
  obtain ⟨k₀, hk₀⟩ := he ε hε (i + 1)
  let a : Fin (i + 1) → ℝ := fun r ↦ if r.1 = i then 1 else 0
  have happrox := hk₀ (fun r ↦ k₀ + r.1) (fun _ _ h ↦ Nat.add_lt_add_left h k₀)
    (fun r ↦ Nat.le_add_right _ _) a fun r ↦ by dsimp [a]; split_ifs <;> norm_num
  have h1 : ∑ r : Fin (i + 1), a r • x r.1 (k₀ + r.1) = x i (k₀ + i) :=
    (Finset.sum_eq_single ⟨i, Nat.lt_succ_self i⟩
      (fun r _ hr ↦ by simp [a, Fin.ext_iff.not.mp hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [a])
  have h2 : ∑ r : Fin (i + 1), a r • e r.1 = e i :=
    (Finset.sum_eq_single ⟨i, Nat.lt_succ_self i⟩
      (fun r _ hr ↦ by simp [a, Fin.ext_iff.not.mp hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [a])
  rw [h1, hx_norm, h2, abs_sub_comm] at happrox; exact happrox.le

/-- Two sequences `e₁ : ℕ → E₁` and `e₂ : ℕ → E₂` are *`C`-equivalent* if `0 < C` and
`C⁻¹ * ‖∑ aᵢ e₁ i‖ ≤ ‖∑ aᵢ e₂ i‖ ≤ C * ‖∑ aᵢ e₁ i‖` for every `a : ℕ →₀ ℝ`. -/
@[expose] def IsEquivSequences {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e₁ : ℕ → E₁) (e₂ : ℕ → E₂) (C : ℝ) : Prop :=
  0 < C ∧ ∀ a : ℕ →₀ ℝ, C⁻¹ * ‖∑ i ∈ a.support, a i • e₁ i‖ ≤ ‖∑ i ∈ a.support, a i • e₂ i‖ ∧
    ‖∑ i ∈ a.support, a i • e₂ i‖ ≤ C * ‖∑ i ∈ a.support, a i • e₁ i‖

/-- Definitional equality for `PaperLib.NormedSpace.IsEquivSequences`. -/
theorem isEquivSequences_def {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e₁ : ℕ → E₁) (e₂ : ℕ → E₂) (C : ℝ) :
    IsEquivSequences e₁ e₂ C = (0 < C ∧ ∀ a : ℕ →₀ ℝ,
      C⁻¹ * ‖∑ i ∈ a.support, a i • e₁ i‖ ≤ ‖∑ i ∈ a.support, a i • e₂ i‖ ∧
        ‖∑ i ∈ a.support, a i • e₂ i‖ ≤ C * ‖∑ i ∈ a.support, a i • e₁ i‖) := rfl

/-- Characterization of `PaperLib.NormedSpace.IsEquivSequences`. -/
@[grind =] theorem isEquivSequences_iff {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {e₁ : ℕ → E₁} {e₂ : ℕ → E₂} {C : ℝ} :
    IsEquivSequences e₁ e₂ C ↔ 0 < C ∧ ∀ a : ℕ →₀ ℝ,
      C⁻¹ * ‖∑ i ∈ a.support, a i • e₁ i‖ ≤ ‖∑ i ∈ a.support, a i • e₂ i‖ ∧
        ‖∑ i ∈ a.support, a i • e₂ i‖ ≤ C * ‖∑ i ∈ a.support, a i • e₁ i‖ := Iff.rfl

/-- Every sequence is `1`-equivalent to itself. -/
theorem IsEquivSequences.refl {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) : IsEquivSequences e e 1 := ⟨zero_lt_one, fun a ↦ by simp⟩

/-- Equivalence of sequences is symmetric with the same constant. -/
theorem IsEquivSequences.symm {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] {e₁ : ℕ → E₁} {e₂ : ℕ → E₂} {C : ℝ}
    (h : IsEquivSequences e₁ e₂ C) : IsEquivSequences e₂ e₁ C :=
  ⟨h.1, fun a ↦ ⟨(inv_mul_le_iff₀ h.1).mpr (h.2 a).2, (inv_mul_le_iff₀ h.1).mp (h.2 a).1⟩⟩

/-- Transitivity of sequence equivalence with multiplicative constants. -/
theorem IsEquivSequences.trans {E₁ E₂ E₃ : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] [SeminormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {e₁ : ℕ → E₁} {e₂ : ℕ → E₂} {e₃ : ℕ → E₃} {C₁ C₂ : ℝ}
    (h₁₂ : IsEquivSequences e₁ e₂ C₁) (h₂₃ : IsEquivSequences e₂ e₃ C₂) :
    IsEquivSequences e₁ e₃ (C₁ * C₂) := by
  refine ⟨mul_pos h₁₂.1 h₂₃.1, fun a ↦ ⟨?_, ?_⟩⟩
  · calc (C₁ * C₂)⁻¹ * ‖∑ i ∈ a.support, a i • e₁ i‖
        = C₂⁻¹ * (C₁⁻¹ * ‖∑ i ∈ a.support, a i • e₁ i‖) := by
          rw [mul_inv, mul_comm C₁⁻¹ C₂⁻¹, mul_assoc]
      _ ≤ C₂⁻¹ * ‖∑ i ∈ a.support, a i • e₂ i‖ :=
          mul_le_mul_of_nonneg_left (h₁₂.2 a).1 (inv_pos.mpr h₂₃.1).le
      _ ≤ ‖∑ i ∈ a.support, a i • e₃ i‖ := (h₂₃.2 a).1
  · calc ‖∑ i ∈ a.support, a i • e₃ i‖ ≤ C₂ * ‖∑ i ∈ a.support, a i • e₂ i‖ := (h₂₃.2 a).2
      _ ≤ C₂ * (C₁ * ‖∑ i ∈ a.support, a i • e₁ i‖) :=
          mul_le_mul_of_nonneg_left (h₁₂.2 a).2 h₂₃.1.le
      _ = (C₁ * C₂) * ‖∑ i ∈ a.support, a i • e₁ i‖ := by ring

/-- Existence of `C`-equivalence is equivalent to two-sided positive norm bounds. -/
theorem isEquivSequences_iff_exists_bounds {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e₁ : ℕ → E₁) (e₂ : ℕ → E₂) :
    (∃ C : ℝ, IsEquivSequences e₁ e₂ C) ↔ ∃ c > 0, ∃ C > 0, ∀ a : ℕ →₀ ℝ,
      c * ‖∑ i ∈ a.support, a i • e₁ i‖ ≤ ‖∑ i ∈ a.support, a i • e₂ i‖ ∧
        ‖∑ i ∈ a.support, a i • e₂ i‖ ≤ C * ‖∑ i ∈ a.support, a i • e₁ i‖ := by
  constructor
  · rintro ⟨C, hC, h⟩; exact ⟨C⁻¹, inv_pos.mpr hC, C, hC, h⟩
  · rintro ⟨c, hc, C, _, h⟩
    refine ⟨max c⁻¹ C, lt_max_of_lt_left (inv_pos.mpr hc), fun a ↦ ⟨?_, ?_⟩⟩
    · have hi := inv_anti₀ (inv_pos.mpr hc) (le_max_left c⁻¹ C); rw [inv_inv] at hi
      exact (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans (h a).1
    · exact (h a).2.trans (mul_le_mul_of_nonneg_right (le_max_right c⁻¹ C) (norm_nonneg _))

end AsymptoticModels

section AsymptoticModelsDefs

/-- A normed space `X` *admits a unique asymptotic model* with respect to `F` if any two arrays in
`F` generating asymptotic models generate equivalent sequences. -/
@[expose] def AdmitsUniqueAsymptoticModel (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Set (ℕ → X)) : Prop :=
  ∀ (x₁ x₂ : ℕ → ℕ → X), (∀ i, x₁ i ∈ F) → (∀ i, x₂ i ∈ F) →
    ∀ {E₁ E₂ : Type} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e₁ : ℕ → E₁) (e₂ : ℕ → E₂),
      GeneratesAsymptoticModel x₁ e₁ → GeneratesAsymptoticModel x₂ e₂ →
        ∃ C : ℝ, IsEquivSequences e₁ e₂ C

/-- Characterization of `PaperLib.NormedSpace.AdmitsUniqueAsymptoticModel`. -/
@[grind =] theorem admitsUniqueAsymptoticModel_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : Set (ℕ → X)} :
    AdmitsUniqueAsymptoticModel X F ↔
      ∀ (x₁ x₂ : ℕ → ℕ → X), (∀ i, x₁ i ∈ F) → (∀ i, x₂ i ∈ F) →
        ∀ {E₁ E₂ : Type} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
          [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e₁ : ℕ → E₁) (e₂ : ℕ → E₂),
          GeneratesAsymptoticModel x₁ e₁ → GeneratesAsymptoticModel x₂ e₂ →
            ∃ C : ℝ, IsEquivSequences e₁ e₂ C := Iff.rfl

/-- A normed space `X` *admits asymptotic models uniformly equivalent to `\ell_p`* (`1 ≤ p`) with
respect to `F` if `1 ≤ p` and there exist `c, C > 0` such that every asymptotic model generated by
an array in `F` is `(c, C)`-equivalent to the `\ell_p` unit basis. -/
@[expose] def AdmitsAsymptoticModelEquivLp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Set (ℕ → X)) (p : ℝ) : Prop :=
  1 ≤ p ∧ ∃ c > 0, ∃ C > 0,
    ∀ (x : ℕ → ℕ → X), (∀ i, x i ∈ F) →
      ∀ {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : ℕ → E),
        GeneratesAsymptoticModel x e → ∀ a : ℕ →₀ ℝ,
          c * lpFinsuppNorm p a ≤ ‖∑ i ∈ a.support, a i • e i‖ ∧
            ‖∑ i ∈ a.support, a i • e i‖ ≤ C * lpFinsuppNorm p a

/-- Characterization of `PaperLib.NormedSpace.AdmitsAsymptoticModelEquivLp`. -/
@[grind =] theorem admitsAsymptoticModelEquivLp_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : Set (ℕ → X)} {p : ℝ} :
    AdmitsAsymptoticModelEquivLp X F p ↔ 1 ≤ p ∧ ∃ c > 0, ∃ C > 0,
      ∀ (x : ℕ → ℕ → X), (∀ i, x i ∈ F) →
        ∀ {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : ℕ → E),
          GeneratesAsymptoticModel x e → ∀ a : ℕ →₀ ℝ,
            c * lpFinsuppNorm p a ≤ ‖∑ i ∈ a.support, a i • e i‖ ∧
              ‖∑ i ∈ a.support, a i • e i‖ ≤ C * lpFinsuppNorm p a := Iff.rfl

end AsymptoticModelsDefs

section AsymptoticModels

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_induced_typeZero_asymptoticModel {x : ℕ → ℕ → X}
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : ℕ → E)
    (he : GeneratesAsymptoticModel x e) :
    ∃ (E₀ : Type) (instG : SeminormedAddCommGroup E₀) (instM : @NormedSpace ℝ E₀ _ instG)
      (e₀ : ℕ → E₀), @GeneratesAsymptoticModel X _ _ x E₀ instG instM e₀ ∧
        ∀ a : ℕ →₀ ℝ,
          @norm E₀ instG.toNorm (∑ i ∈ a.support, a i • e₀ i) = ‖∑ i ∈ a.support, a i • e i‖ := by
  classical
  let _ : SeminormedAddCommGroup (InducedFinsuppAux.SeqSpace ℕ (PLift E)) :=
    (InducedFinsuppAux.inducedSeminorm e).toSeminormedAddCommGroup
  let _ : NormedSpace ℝ (InducedFinsuppAux.SeqSpace ℕ (PLift E)) :=
    { norm_smul_le := fun r z ↦ by
        change ‖(r • z.val).sum fun i s ↦ s • e i‖ ≤ ‖r‖ * ‖z.val.sum fun i s ↦ s • e i‖
        have h1 : (r • z.val).sum (fun i s ↦ s • e i) = r • (z.val.sum fun i s ↦ s • e i) := by
          rcases eq_or_ne r 0 with rfl | hr0
          · simp
          · simp only [Finsupp.sum, Finsupp.support_smul_eq hr0, Finsupp.coe_smul, Pi.smul_apply,
              smul_eq_mul, Finset.smul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_smul r _ _
        rw [h1, norm_smul] }
  let e₀ : ℕ → InducedFinsuppAux.SeqSpace ℕ (PLift E) := fun i ↦ ⟨Finsupp.single i 1⟩
  have hsmul (r : ℝ) (i : ℕ) : r • e₀ i = ⟨Finsupp.single i r⟩ := by
    rw [InducedFinsuppAux.smul_mk]; congr 1; ext j; simp [Finsupp.single_apply]
  have hnorm (a : ℕ →₀ ℝ) : ‖∑ i ∈ a.support, a i • e₀ i‖ = ‖∑ i ∈ a.support, a i • e i‖ := by
    have hsum : (∑ i ∈ a.support, a i • e₀ i) = ⟨a⟩ := by
      simp_rw [hsmul, InducedFinsuppAux.sum_mk]; congr 1; ext k
      simp only [Finset.sum_apply', Finsupp.single_apply]
      by_cases hk : k ∈ a.support
      · exact (Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
          (fun h ↦ absurd hk h)).trans (by simp)
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]
    rw [hsum]; rfl
  refine ⟨InducedFinsuppAux.SeqSpace ℕ (PLift E), inferInstance, inferInstance, e₀, ?_, hnorm⟩
  intro ε hε n; obtain ⟨k₀, hk₀⟩ := he ε hε n
  refine ⟨k₀, fun k hk hk0 a ha ↦ ?_⟩
  let c : ℕ →₀ ℝ := ∑ i : Fin n, Finsupp.single i.1 (a i)
  have hc_apply (m : ℕ) : c m = if hm : m < n then a ⟨m, hm⟩ else 0 := by
    simp only [c, Finset.sum_apply', Finsupp.single_apply]; split_ifs with hm
    · exact (Finset.sum_eq_single ⟨m, hm⟩ (fun r _ hr ↦ by simp [Fin.ext_iff.not.mp hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
    · exact Finset.sum_eq_zero fun r _ ↦ by simp [show r.1 ≠ m by omega]
  have hce : (∑ i : Fin n, a i • e₀ i.1) = ⟨c⟩ := by
    simp_rw [hsmul, InducedFinsuppAux.sum_mk]; rfl
  have hnorm_eq : ‖∑ i : Fin n, a i • e₀ i.1‖ = ‖∑ i : Fin n, a i • e i.1‖ := by
    rw [hce]; change ‖c.sum fun i r ↦ r • e i‖ = ‖∑ i : Fin n, a i • e i.1‖; congr 1
    have hsupp : c.support ⊆ Finset.range n := fun m hm ↦ Finset.mem_range.mpr <| by
      by_contra! hge; exact (Finsupp.mem_support_iff.mp hm) (by simp [hc_apply, not_lt.mpr hge])
    rw [Finsupp.sum]
    refine (Finset.sum_subset hsupp fun m _ hm ↦ by
      rw [Finsupp.notMem_support_iff.mp hm, zero_smul]).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ c i • e i) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc_apply, dite_eq_left_of_eq_true (eq_true i.2)]
  rw [hnorm_eq]; exact hk₀ k hk hk0 a ha

/-- Unique asymptotic models yield equivalence for models in arbitrary universes. -/
theorem AdmitsUniqueAsymptoticModel.isEquivSequences {F : Set (ℕ → X)}
    (hX : AdmitsUniqueAsymptoticModel X F) {x₁ x₂ : ℕ → ℕ → X} (hx₁ : ∀ i, x₁ i ∈ F)
    (hx₂ : ∀ i, x₂ i ∈ F) {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] {e₁ : ℕ → E₁} {e₂ : ℕ → E₂}
    (he₁ : GeneratesAsymptoticModel x₁ e₁) (he₂ : GeneratesAsymptoticModel x₂ e₂) :
    ∃ C : ℝ, IsEquivSequences e₁ e₂ C := by
  obtain ⟨E₁', _, _, e₁', he₁', hnorm₁⟩ := exists_induced_typeZero_asymptoticModel e₁ he₁
  obtain ⟨E₂', _, _, e₂', he₂', hnorm₂⟩ := exists_induced_typeZero_asymptoticModel e₂ he₂
  obtain ⟨C, hC, hbound⟩ := hX x₁ x₂ hx₁ hx₂ e₁' e₂' he₁' he₂'
  exact ⟨C, hC, fun a ↦ by rw [← hnorm₁ a, ← hnorm₂ a]; exact hbound a⟩

/-- Universe-polymorphic `(c, C)`-`\ell_p` equivalence for asymptotic models in `F`. -/
theorem AdmitsAsymptoticModelEquivLp.equiv_lp {F : Set (ℕ → X)} {p : ℝ}
    (hX : AdmitsAsymptoticModelEquivLp X F p) :
    ∃ c > 0, ∃ C > 0, ∀ (x : ℕ → ℕ → X), (∀ i, x i ∈ F) →
      ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : ℕ → E),
        GeneratesAsymptoticModel x e → ∀ a : ℕ →₀ ℝ,
          c * lpFinsuppNorm p a ≤ ‖∑ i ∈ a.support, a i • e i‖ ∧
            ‖∑ i ∈ a.support, a i • e i‖ ≤ C * lpFinsuppNorm p a := by
  obtain ⟨_, c, hc, C, hC, hbound⟩ := hX
  refine ⟨c, hc, C, hC, fun x hx E _ _ e he a ↦ ?_⟩
  obtain ⟨E', _, _, e', he', hnorm⟩ := exists_induced_typeZero_asymptoticModel e he
  rw [← hnorm a]; exact hbound x hx e' he' a

/-- Uniform equivalence of all asymptotic models in `F` to the canonical `lp` unit basis. -/
theorem AdmitsAsymptoticModelEquivLp.isEquivSequences_lp {F : Set (ℕ → X)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hX : AdmitsAsymptoticModelEquivLp X F p.toReal) :
    ∃ C > 0, ∀ (x : ℕ → ℕ → X), (∀ i, x i ∈ F) →
      ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : ℕ → E),
        GeneratesAsymptoticModel x e →
          IsEquivSequences e (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) hp) C := by
  obtain ⟨c, hc, C, hC, hbound⟩ := hX.equiv_lp
  refine ⟨max c⁻¹ C, lt_max_of_lt_left (inv_pos.mpr hc), fun x hx E _ _ e he ↦
    ⟨lt_max_of_lt_left (inv_pos.mpr hc), fun a ↦ ?_⟩⟩
  simp only [lp.unconditionalBasis_apply]
  rw [lp_norm_finsupp_sum_single_eq_lpFinsuppNorm hp a]
  have ⟨hlow, hupp⟩ := hbound x hx e he a
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hC (le_max_right c⁻¹ C)) (norm_nonneg _)).trans
    ((inv_mul_le_iff₀ hC).mpr hupp), ((le_inv_mul_iff₀ hc).mpr hlow).trans
    (mul_le_mul_of_nonneg_right (le_max_left c⁻¹ C) (norm_nonneg _))⟩

/-- Uniform `\ell_p`-equivalence of asymptotic models implies uniqueness of asymptotic models. -/
theorem AdmitsAsymptoticModelEquivLp.admitsUniqueAsymptoticModel
    {F : Set (ℕ → X)} {p : ℝ} (hX : AdmitsAsymptoticModelEquivLp X F p) :
    AdmitsUniqueAsymptoticModel X F := by
  obtain ⟨_, c, hc, C, hC, hbound⟩ := hX
  intro x₁ x₂ hx₁ hx₂ E₁ _ _ E₂ _ _ e₁ e₂ he₁ he₂
  rw [isEquivSequences_iff_exists_bounds]
  refine ⟨c / C, div_pos hc hC, C / c, div_pos hC hc, fun a ↦ ⟨?_, ?_⟩⟩
  · have h1 := (hbound x₁ hx₁ e₁ he₁ a).2; have h2 := (hbound x₂ hx₂ e₂ he₂ a).1
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]; nlinarith [lpFinsuppNorm_nonneg p a]
  · have h1 := (hbound x₁ hx₁ e₁ he₁ a).1; have h2 := (hbound x₂ hx₂ e₂ he₂ a).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith [lpFinsuppNorm_nonneg p a]

end AsymptoticModels

end NormedSpace

end PaperLib
