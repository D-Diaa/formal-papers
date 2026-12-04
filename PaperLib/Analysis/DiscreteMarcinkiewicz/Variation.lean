module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.MixedDiff

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Discrete Marcinkiewicz Dyadic Variation Operators

Establishes the exact total and local discrete Marcinkiewicz variation operators on `Fin d → ℤ`
matching `lp37.tex:1529–1702`:

* `ZMod.eraseMax`, `ZMod.sumOrSup`, `ZMod.sumOrSupLocal`: 1D sum-or-sup operators
  $\sum_{\nu \in A}^\beta$ and $\sum_{\nu \in A}^{\beta, 1}$.
* `ZMod.iterSumOrSup`, `ZMod.iterSumOrSupLocal`: iterated $d$-dimensional sum-or-sup operators
  with nonnegativity, monotonicity, empty-block vanishing, subadditivity, and multiplicative
  factorization on nonnegative tensor products (`ZMod.iterSumOrSup_prod`,
  `ZMod.iterSumOrSupLocal_prod`).
* `ZMod.dyadicBlockLocalVar`, `ZMod.dyadicBlockVar`, `ZMod.dyadicLocalVar`, `ZMod.dyadicVar`:
  blockwise and uniform local/total Marcinkiewicz variation.
* Core structural theorems:
  - pointwise dominance `ZMod.norm_le_dyadicLocalVar`,
  - blockwise congruence `ZMod.dyadicBlockLocalVar_congr` (`lp37.tex` Lemma `z22c`),
  - evaluation at the origin `ZMod.dyadicBlockLocalVar_zero` (`lp37.tex` Lemma `z22`),
  - local-to-total dominance `ZMod.dyadicLocalVar_le_dyadicVar`,
  - periodic local-to-total comparison `ZMod.dyadicVar_le_four_pow_mul_localVar`
    (`lp37.tex` Lemma `y31`).

## Main declarations

* `ZMod.eraseMax`, `ZMod.eraseMax_subset`, `ZMod.eraseMax_Icc`.
* `ZMod.sumOrSup`, `ZMod.sumOrSupLocal`, `ZMod.iterSumOrSup`, `ZMod.iterSumOrSupLocal`.
* `ZMod.iterSumOrSup_prod`, `ZMod.iterSumOrSupLocal_prod`.
* `ZMod.dyadicBlockLocalVar`, `ZMod.dyadicBlockVar`, `ZMod.dyadicLocalVar`, `ZMod.dyadicVar`.
* `ZMod.norm_le_dyadicLocalVar`, `ZMod.dyadicBlockLocalVar_congr`,
  `ZMod.dyadicBlockLocalVar_zero`, `ZMod.dyadicLocalVar_le_dyadicVar`,
  `ZMod.dyadicVar_le_four_pow_mul_localVar`.
-/

public section

open scoped BigOperators ComplexConjugate ZMod

namespace ZMod

section DyadicVariation

/-! ### 1. Erasing the Maximum and 1D Sum-or-Sup Operators -/

/-- Remove the maximum element of a finite set of integers (`∅` if already empty). -/
def eraseMax (A : Finset ℤ) : Finset ℤ :=
  if hA : A.Nonempty then A.erase (A.max' hA) else ∅

theorem eraseMax_def (A : Finset ℤ) :
    eraseMax A = if hA : A.Nonempty then A.erase (A.max' hA) else ∅ := by rfl

theorem eraseMax_subset (A : Finset ℤ) : eraseMax A ⊆ A := by
  rw [eraseMax_def]; split_ifs with h
  · exact Finset.erase_subset _ _
  · exact Finset.empty_subset _

@[simp]
theorem eraseMax_empty : eraseMax ∅ = ∅ := by simp [eraseMax_def]

@[simp]
theorem eraseMax_singleton (x : ℤ) : eraseMax {x} = ∅ := by
  rw [eraseMax_def]; simp

theorem eraseMax_Icc {l r : ℤ} (hlr : l ≤ r) :
    eraseMax (Finset.Icc l r) = Finset.Ico l r := by
  have hne : (Finset.Icc l r).Nonempty := ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩⟩
  have hmax : (Finset.Icc l r).max' hne = r :=
    le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).2)
      (Finset.le_max' _ r (Finset.mem_Icc.mpr ⟨hlr, le_rfl⟩))
  rw [eraseMax_def, dite_eq_left_of_eq_true (eq_true hne), hmax]
  ext ν; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]; omega

/-- 1D paper operator $\sum_{\nu \in A}^\beta$: sum for `b = true`, supremum for `b = false`
(`0` on empty sets). -/
noncomputable def sumOrSup (b : Bool) (A : Finset ℤ) (g : ℤ → ℝ) : ℝ :=
  if b then ∑ ν ∈ A, g ν else if hA : A.Nonempty then A.sup' hA g else 0

theorem sumOrSup_def (b : Bool) (A : Finset ℤ) (g : ℤ → ℝ) :
    sumOrSup b A g =
      if b then ∑ ν ∈ A, g ν else if hA : A.Nonempty then A.sup' hA g else 0 := by rfl

/-- 1D local paper operator $\sum_{\nu \in A}^{\beta, 1}$: sum over `eraseMax A` for `b = true`,
supremum over `A` for `b = false` (`0` on empty sets). -/
noncomputable def sumOrSupLocal (b : Bool) (A : Finset ℤ) (g : ℤ → ℝ) : ℝ :=
  if b then ∑ ν ∈ eraseMax A, g ν else if hA : A.Nonempty then A.sup' hA g else 0

theorem sumOrSupLocal_def (b : Bool) (A : Finset ℤ) (g : ℤ → ℝ) :
    sumOrSupLocal b A g =
      if b then ∑ ν ∈ eraseMax A, g ν else if hA : A.Nonempty then A.sup' hA g else 0 := by rfl

theorem sumOrSup_nonneg {b : Bool} {A : Finset ℤ} {g : ℤ → ℝ}
    (hg : ∀ ν ∈ A, 0 ≤ g ν) : 0 ≤ sumOrSup b A g := by
  rw [sumOrSup_def]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hne
    · rcases hne with ⟨ν, hν⟩; exact (hg ν hν).trans (Finset.le_sup' g hν)
    · exact le_rfl
  · simp only [↓reduceIte]; exact Finset.sum_nonneg hg

theorem sumOrSupLocal_nonneg {b : Bool} {A : Finset ℤ} {g : ℤ → ℝ}
    (hg : ∀ ν ∈ A, 0 ≤ g ν) : 0 ≤ sumOrSupLocal b A g := by
  rw [sumOrSupLocal_def]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hne
    · rcases hne with ⟨ν, hν⟩; exact (hg ν hν).trans (Finset.le_sup' g hν)
    · exact le_rfl
  · simp only [↓reduceIte]; exact Finset.sum_nonneg fun ν hν ↦ hg ν (eraseMax_subset A hν)

@[simp]
theorem sumOrSup_empty (b : Bool) (g : ℤ → ℝ) : sumOrSup b ∅ g = 0 := by
  cases b <;> simp [sumOrSup_def]

@[simp]
theorem sumOrSupLocal_empty (b : Bool) (g : ℤ → ℝ) : sumOrSupLocal b ∅ g = 0 := by
  cases b <;> simp [sumOrSupLocal_def]

theorem sumOrSup_zero (b : Bool) (A : Finset ℤ) : sumOrSup b A (fun _ ↦ 0) = 0 := by
  rw [sumOrSup_def]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with h
    · exact le_antisymm (Finset.sup'_le h _ fun _ _ ↦ le_rfl)
        (let ⟨_, hx⟩ := h; Finset.le_sup' (fun _ : ℤ ↦ (0 : ℝ)) hx)
    · rfl
  · simp

theorem sumOrSupLocal_zero (b : Bool) (A : Finset ℤ) : sumOrSupLocal b A (fun _ ↦ 0) = 0 := by
  rw [sumOrSupLocal_def]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with h
    · exact le_antisymm (Finset.sup'_le h _ fun _ _ ↦ le_rfl)
        (let ⟨_, hx⟩ := h; Finset.le_sup' (fun _ : ℤ ↦ (0 : ℝ)) hx)
    · rfl
  · simp

theorem sumOrSup_mono {b : Bool} {A : Finset ℤ} {f g : ℤ → ℝ}
    (h : ∀ ν ∈ A, f ν ≤ g ν) : sumOrSup b A f ≤ sumOrSup b A g := by
  rw [sumOrSup_def, sumOrSup_def]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hne
    · exact Finset.sup'_le hne _ fun ν hν ↦ (h ν hν).trans (Finset.le_sup' g hν)
    · exact le_rfl
  · simp only [↓reduceIte]; exact Finset.sum_le_sum h

theorem sumOrSupLocal_mono {b : Bool} {A : Finset ℤ} {f g : ℤ → ℝ}
    (h : ∀ ν ∈ A, f ν ≤ g ν) : sumOrSupLocal b A f ≤ sumOrSupLocal b A g := by
  rw [sumOrSupLocal_def, sumOrSupLocal_def]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hne
    · exact Finset.sup'_le hne _ fun ν hν ↦ (h ν hν).trans (Finset.le_sup' g hν)
    · exact le_rfl
  · simp only [↓reduceIte]; exact Finset.sum_le_sum fun ν hν ↦ h ν (eraseMax_subset A hν)

theorem sumOrSupLocal_le_sumOrSup {b : Bool} {A : Finset ℤ} {g : ℤ → ℝ}
    (hg : ∀ ν ∈ A, 0 ≤ g ν) : sumOrSupLocal b A g ≤ sumOrSup b A g := by
  rw [sumOrSupLocal_def, sumOrSup_def]; cases b
  · simp
  · simp only [↓reduceIte]
    exact Finset.sum_le_sum_of_subset_of_nonneg (eraseMax_subset A) fun ν hν _ ↦ hg ν hν

theorem sumOrSup_mul_right {b : Bool} {A : Finset ℤ} {g : ℤ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    sumOrSup b A (fun ν ↦ g ν * c) = sumOrSup b A g * c := by
  rw [sumOrSup_def, sumOrSup_def]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hne
    · refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hne _ fun ν hν ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' g hν) hc
      · rcases Finset.exists_mem_eq_sup' hne g with ⟨ν₀, hν₀, heq⟩
        rw [heq]; exact Finset.le_sup' (fun ν ↦ g ν * c) hν₀
    · simp
  · simp only [↓reduceIte, Finset.sum_mul]

theorem sumOrSupLocal_mul_right {b : Bool} {A : Finset ℤ} {g : ℤ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    sumOrSupLocal b A (fun ν ↦ g ν * c) = sumOrSupLocal b A g * c := by
  rw [sumOrSupLocal_def, sumOrSupLocal_def]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hne
    · refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hne _ fun ν hν ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' g hν) hc
      · rcases Finset.exists_mem_eq_sup' hne g with ⟨ν₀, hν₀, heq⟩
        rw [heq]; exact Finset.le_sup' (fun ν ↦ g ν * c) hν₀
    · simp
  · simp only [↓reduceIte, Finset.sum_mul]

theorem sumOrSup_add_le (b : Bool) (A : Finset ℤ) (f g : ℤ → ℝ) :
    sumOrSup b A (fun ν ↦ f ν + g ν) ≤ sumOrSup b A f + sumOrSup b A g := by
  rw [sumOrSup_def, sumOrSup_def, sumOrSup_def]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hne
    · exact Finset.sup'_le hne _ fun ν hν ↦
        add_le_add (Finset.le_sup' f hν) (Finset.le_sup' g hν)
    · simp
  · simp only [↓reduceIte, Finset.sum_add_distrib, le_rfl]

theorem sumOrSupLocal_add_le (b : Bool) (A : Finset ℤ) (f g : ℤ → ℝ) :
    sumOrSupLocal b A (fun ν ↦ f ν + g ν) ≤ sumOrSupLocal b A f + sumOrSupLocal b A g := by
  rw [sumOrSupLocal_def, sumOrSupLocal_def, sumOrSupLocal_def]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with hne
    · exact Finset.sup'_le hne _ fun ν hν ↦
        add_le_add (Finset.le_sup' f hν) (Finset.le_sup' g hν)
    · simp
  · simp only [↓reduceIte, Finset.sum_add_distrib, le_rfl]

theorem sumOrSupLocal_finset_sum_le {ι : Type*} (s : Finset ι) (b : Bool) (A : Finset ℤ)
    (f : ι → ℤ → ℝ) :
    sumOrSupLocal b A (fun ν ↦ ∑ i ∈ s, f i ν) ≤ ∑ i ∈ s, sumOrSupLocal b A (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sumOrSupLocal_zero]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (sumOrSupLocal_add_le b A (f a) (fun ν ↦ ∑ i ∈ t, f i ν)).trans
      (add_le_add le_rfl ih)

/-! ### 2. Iterated Multi-Dimensional Sum-or-Sup Operators -/

/-- Iterated multi-dimensional total variation operator
$\sum_{\nu_1 \in A_1}^{\alpha_1} \cdots \sum_{\nu_d \in A_d}^{\alpha_d} g(\nu)$. -/
noncomputable def iterSumOrSup :
    ∀ {d : ℕ}, (Fin d → Bool) → (Fin d → Finset ℤ) → ((Fin d → ℤ) → ℝ) → ℝ
  | 0, _, _, g => g Fin.elim0
  | _ + 1, α, A, g =>
    sumOrSup (α 0) (A 0) fun ν₀ ↦
      iterSumOrSup (fun i ↦ α i.succ) (fun i ↦ A i.succ) (fun ν' ↦ g (Fin.cons ν₀ ν'))

/-- Iterated multi-dimensional local variation operator
$\sum_{\nu_1 \in A_1}^{\alpha_1, 1} \cdots \sum_{\nu_d \in A_d}^{\alpha_d, 1} g(\nu)$. -/
noncomputable def iterSumOrSupLocal :
    ∀ {d : ℕ}, (Fin d → Bool) → (Fin d → Finset ℤ) → ((Fin d → ℤ) → ℝ) → ℝ
  | 0, _, _, g => g Fin.elim0
  | _ + 1, α, A, g =>
    sumOrSupLocal (α 0) (A 0) fun ν₀ ↦
      iterSumOrSupLocal (fun i ↦ α i.succ) (fun i ↦ A i.succ) (fun ν' ↦ g (Fin.cons ν₀ ν'))

theorem iterSumOrSup_zero (α : Fin 0 → Bool) (A : Fin 0 → Finset ℤ) (g : (Fin 0 → ℤ) → ℝ) :
    iterSumOrSup α A g = g Fin.elim0 := by rfl

theorem iterSumOrSup_succ {d : ℕ} (α : Fin (d + 1) → Bool) (A : Fin (d + 1) → Finset ℤ)
    (g : (Fin (d + 1) → ℤ) → ℝ) :
    iterSumOrSup α A g =
      sumOrSup (α 0) (A 0) fun ν₀ ↦
        iterSumOrSup (fun i ↦ α i.succ) (fun i ↦ A i.succ) (fun ν' ↦ g (Fin.cons ν₀ ν')) := by rfl

theorem iterSumOrSupLocal_zero (α : Fin 0 → Bool) (A : Fin 0 → Finset ℤ) (g : (Fin 0 → ℤ) → ℝ) :
    iterSumOrSupLocal α A g = g Fin.elim0 := by rfl

theorem iterSumOrSupLocal_succ {d : ℕ} (α : Fin (d + 1) → Bool) (A : Fin (d + 1) → Finset ℤ)
    (g : (Fin (d + 1) → ℤ) → ℝ) :
    iterSumOrSupLocal α A g =
      sumOrSupLocal (α 0) (A 0) fun ν₀ ↦
        iterSumOrSupLocal (fun i ↦ α i.succ) (fun i ↦ A i.succ) (fun ν' ↦ g (Fin.cons ν₀ ν')) := by
  rfl

theorem iterSumOrSup_nonneg {d : ℕ} (α : Fin d → Bool) (A : Fin d → Finset ℤ)
    {g : (Fin d → ℤ) → ℝ} (hg : ∀ ν, (∀ i, ν i ∈ A i) → 0 ≤ g ν) :
    0 ≤ iterSumOrSup α A g := by
  induction d with
  | zero => exact hg Fin.elim0 fun i ↦ i.elim0
  | succ d ih =>
    rw [iterSumOrSup_succ]
    exact sumOrSup_nonneg fun ν₀ hν₀ ↦ ih _ _ fun ν' hν' ↦
      hg (Fin.cons ν₀ ν') (Fin.forall_fin_succ.mpr ⟨hν₀, hν'⟩)

theorem iterSumOrSupLocal_nonneg {d : ℕ} (α : Fin d → Bool) (A : Fin d → Finset ℤ)
    {g : (Fin d → ℤ) → ℝ} (hg : ∀ ν, (∀ i, ν i ∈ A i) → 0 ≤ g ν) :
    0 ≤ iterSumOrSupLocal α A g := by
  induction d with
  | zero => exact hg Fin.elim0 fun i ↦ i.elim0
  | succ d ih =>
    rw [iterSumOrSupLocal_succ]
    exact sumOrSupLocal_nonneg fun ν₀ hν₀ ↦ ih _ _ fun ν' hν' ↦
      hg (Fin.cons ν₀ ν') (Fin.forall_fin_succ.mpr ⟨hν₀, hν'⟩)

theorem iterSumOrSup_eq_zero_of_empty {d : ℕ} (α : Fin d → Bool) (A : Fin d → Finset ℤ)
    (g : (Fin d → ℤ) → ℝ) {i : Fin d} (hi : A i = ∅) :
    iterSumOrSup α A g = 0 := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    rw [iterSumOrSup_succ]
    refine Fin.cases (fun h0 ↦ by rw [h0, sumOrSup_empty]) (fun j hj ↦ ?_) i hi
    have hzero : ∀ ν₀, iterSumOrSup (fun k ↦ α k.succ) (fun k ↦ A k.succ)
        (fun ν' ↦ g (Fin.cons ν₀ ν')) = 0 := fun ν₀ ↦ ih _ _ _ hj
    simp_rw [hzero]; exact sumOrSup_zero (α 0) (A 0)

theorem iterSumOrSupLocal_eq_zero_of_empty {d : ℕ} (α : Fin d → Bool) (A : Fin d → Finset ℤ)
    (g : (Fin d → ℤ) → ℝ) {i : Fin d} (hi : A i = ∅) :
    iterSumOrSupLocal α A g = 0 := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    rw [iterSumOrSupLocal_succ]
    refine Fin.cases (fun h0 ↦ by rw [h0, sumOrSupLocal_empty]) (fun j hj ↦ ?_) i hi
    have hzero : ∀ ν₀, iterSumOrSupLocal (fun k ↦ α k.succ) (fun k ↦ A k.succ)
        (fun ν' ↦ g (Fin.cons ν₀ ν')) = 0 := fun ν₀ ↦ ih _ _ _ hj
    simp_rw [hzero]; exact sumOrSupLocal_zero (α 0) (A 0)

theorem iterSumOrSup_mono {d : ℕ} (α : Fin d → Bool) (A : Fin d → Finset ℤ)
    {f g : (Fin d → ℤ) → ℝ} (h : ∀ ν, (∀ i, ν i ∈ A i) → f ν ≤ g ν) :
    iterSumOrSup α A f ≤ iterSumOrSup α A g := by
  induction d with
  | zero => exact h Fin.elim0 fun i ↦ i.elim0
  | succ d ih =>
    rw [iterSumOrSup_succ, iterSumOrSup_succ]
    exact sumOrSup_mono fun ν₀ hν₀ ↦ ih _ _ fun ν' hν' ↦
      h (Fin.cons ν₀ ν') (Fin.forall_fin_succ.mpr ⟨hν₀, hν'⟩)

theorem iterSumOrSupLocal_mono {d : ℕ} (α : Fin d → Bool) (A : Fin d → Finset ℤ)
    {f g : (Fin d → ℤ) → ℝ} (h : ∀ ν, (∀ i, ν i ∈ A i) → f ν ≤ g ν) :
    iterSumOrSupLocal α A f ≤ iterSumOrSupLocal α A g := by
  induction d with
  | zero => exact h Fin.elim0 fun i ↦ i.elim0
  | succ d ih =>
    rw [iterSumOrSupLocal_succ, iterSumOrSupLocal_succ]
    exact sumOrSupLocal_mono fun ν₀ hν₀ ↦ ih _ _ fun ν' hν' ↦
      h (Fin.cons ν₀ ν') (Fin.forall_fin_succ.mpr ⟨hν₀, hν'⟩)

theorem iterSumOrSupLocal_le_iterSumOrSup {d : ℕ} (α : Fin d → Bool) (A : Fin d → Finset ℤ)
    {g : (Fin d → ℤ) → ℝ} (hg : ∀ ν, (∀ i, ν i ∈ A i) → 0 ≤ g ν) :
    iterSumOrSupLocal α A g ≤ iterSumOrSup α A g := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [iterSumOrSupLocal_succ, iterSumOrSup_succ]
    refine (sumOrSupLocal_le_sumOrSup fun ν₀ hν₀ ↦ iterSumOrSupLocal_nonneg _ _ fun ν' hν' ↦
      hg (Fin.cons ν₀ ν') (Fin.forall_fin_succ.mpr ⟨hν₀, hν'⟩)).trans ?_
    exact sumOrSup_mono fun ν₀ hν₀ ↦ ih _ _ fun ν' hν' ↦
      hg (Fin.cons ν₀ ν') (Fin.forall_fin_succ.mpr ⟨hν₀, hν'⟩)

theorem iterSumOrSup_add_le {d : ℕ} (α : Fin d → Bool) (A : Fin d → Finset ℤ)
    (f g : (Fin d → ℤ) → ℝ) :
    iterSumOrSup α A (fun ν ↦ f ν + g ν) ≤ iterSumOrSup α A f + iterSumOrSup α A g := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [iterSumOrSup_succ, iterSumOrSup_succ, iterSumOrSup_succ]
    exact (sumOrSup_mono fun ν₀ _ ↦ ih _ _ _ _).trans (sumOrSup_add_le _ _ _ _)

private lemma iterSumOrSup_mul_left {m : ℕ} (β : Fin m → Bool) (B : Fin m → Finset ℤ)
    (c : ℝ) (hc : 0 ≤ c) (h : (Fin m → ℤ) → ℝ) :
    iterSumOrSup β B (fun ν' ↦ c * h ν') = c * iterSumOrSup β B h := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [iterSumOrSup_succ, iterSumOrSup_succ]
    have hfun : (fun t ↦ iterSumOrSup (fun i ↦ β i.succ) (fun i ↦ B i.succ)
        (fun y' ↦ c * h (Fin.cons t y'))) =
        fun t ↦ iterSumOrSup (fun i ↦ β i.succ) (fun i ↦ B i.succ)
          (fun y' ↦ h (Fin.cons t y')) * c := by
      ext t; rw [ihm _ _ _, mul_comm]
    rw [hfun, sumOrSup_mul_right hc, mul_comm]

private lemma iterSumOrSupLocal_mul_left {m : ℕ} (β : Fin m → Bool) (B : Fin m → Finset ℤ)
    (c : ℝ) (hc : 0 ≤ c) (h : (Fin m → ℤ) → ℝ) :
    iterSumOrSupLocal β B (fun ν' ↦ c * h ν') = c * iterSumOrSupLocal β B h := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [iterSumOrSupLocal_succ, iterSumOrSupLocal_succ]
    have hfun : (fun t ↦ iterSumOrSupLocal (fun i ↦ β i.succ) (fun i ↦ B i.succ)
        (fun y' ↦ c * h (Fin.cons t y'))) =
        fun t ↦ iterSumOrSupLocal (fun i ↦ β i.succ) (fun i ↦ B i.succ)
          (fun y' ↦ h (Fin.cons t y')) * c := by
      ext t; rw [ihm _ _ _, mul_comm]
    rw [hfun, sumOrSupLocal_mul_right hc, mul_comm]

/-- Multiplicative factorization of `iterSumOrSup` on nonnegative tensor products. -/
theorem iterSumOrSup_prod {d : ℕ} (α : Fin d → Bool) (A : Fin d → Finset ℤ)
    (f : Fin d → ℤ → ℝ) (hf : ∀ (i : Fin d) (ν : ℤ), ν ∈ A i → 0 ≤ f i ν) :
    iterSumOrSup α A (fun ν ↦ ∏ i : Fin d, f i (ν i)) =
      ∏ i : Fin d, sumOrSup (α i) (A i) (f i) := by
  induction d with
  | zero => simp [iterSumOrSup_zero]
  | succ d ih =>
    rw [iterSumOrSup_succ, Fin.prod_univ_succ]
    have hnn : 0 ≤ ∏ i : Fin d, sumOrSup (α i.succ) (A i.succ) (f i.succ) :=
      Finset.prod_nonneg fun i _ ↦ sumOrSup_nonneg fun ν hν ↦ hf i.succ ν hν
    have hinner : ∀ ν₀ ∈ A 0,
        iterSumOrSup (fun i ↦ α i.succ) (fun i ↦ A i.succ)
          (fun ν' ↦ ∏ i : Fin (d + 1), f i ((Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i)) =
        f 0 ν₀ * ∏ i : Fin d, sumOrSup (α i.succ) (A i.succ) (f i.succ) := fun ν₀ hν₀ ↦ by
      have hfac : (fun ν' : Fin d → ℤ ↦
            ∏ i : Fin (d + 1), f i ((Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i)) =
          fun ν' ↦ f 0 ν₀ * ∏ i : Fin d, f i.succ (ν' i) := by
        ext ν'; exact Fin.prod_univ_succ (fun i ↦ f i ((Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i))
      rw [hfac, iterSumOrSup_mul_left _ _ _ (hf 0 ν₀ hν₀),
        ih (fun i ↦ α i.succ) (fun i ↦ A i.succ) (fun i ↦ f i.succ) (fun i ν hν ↦ hf i.succ ν hν)]
    have hcongr : sumOrSup (α 0) (A 0) (fun ν₀ ↦
        iterSumOrSup (fun i ↦ α i.succ) (fun i ↦ A i.succ)
          (fun ν' ↦ ∏ i : Fin (d + 1), f i ((Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i))) =
        sumOrSup (α 0) (A 0) (fun ν₀ ↦
          f 0 ν₀ * ∏ i : Fin d, sumOrSup (α i.succ) (A i.succ) (f i.succ)) :=
      le_antisymm (sumOrSup_mono fun ν₀ hν₀ ↦ (hinner ν₀ hν₀).le)
        (sumOrSup_mono fun ν₀ hν₀ ↦ (hinner ν₀ hν₀).ge)
    rw [hcongr, sumOrSup_mul_right hnn]

/-- Multiplicative factorization of `iterSumOrSupLocal` on nonnegative tensor products. -/
theorem iterSumOrSupLocal_prod {d : ℕ} (α : Fin d → Bool) (A : Fin d → Finset ℤ)
    (f : Fin d → ℤ → ℝ) (hf : ∀ (i : Fin d) (ν : ℤ), ν ∈ A i → 0 ≤ f i ν) :
    iterSumOrSupLocal α A (fun ν ↦ ∏ i : Fin d, f i (ν i)) =
      ∏ i : Fin d, sumOrSupLocal (α i) (A i) (f i) := by
  induction d with
  | zero => simp [iterSumOrSupLocal_zero]
  | succ d ih =>
    rw [iterSumOrSupLocal_succ, Fin.prod_univ_succ]
    have hnn : 0 ≤ ∏ i : Fin d, sumOrSupLocal (α i.succ) (A i.succ) (f i.succ) :=
      Finset.prod_nonneg fun i _ ↦ sumOrSupLocal_nonneg fun ν hν ↦ hf i.succ ν hν
    have hinner : ∀ ν₀ ∈ A 0,
        iterSumOrSupLocal (fun i ↦ α i.succ) (fun i ↦ A i.succ)
          (fun ν' ↦ ∏ i : Fin (d + 1), f i ((Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i)) =
        f 0 ν₀ * ∏ i : Fin d, sumOrSupLocal (α i.succ) (A i.succ) (f i.succ) := fun ν₀ hν₀ ↦ by
      have hfac : (fun ν' : Fin d → ℤ ↦
            ∏ i : Fin (d + 1), f i ((Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i)) =
          fun ν' ↦ f 0 ν₀ * ∏ i : Fin d, f i.succ (ν' i) := by
        ext ν'; exact Fin.prod_univ_succ (fun i ↦ f i ((Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i))
      rw [hfac, iterSumOrSupLocal_mul_left _ _ _ (hf 0 ν₀ hν₀),
        ih (fun i ↦ α i.succ) (fun i ↦ A i.succ) (fun i ↦ f i.succ) (fun i ν hν ↦ hf i.succ ν hν)]
    have hcongr : sumOrSupLocal (α 0) (A 0) (fun ν₀ ↦
        iterSumOrSupLocal (fun i ↦ α i.succ) (fun i ↦ A i.succ)
          (fun ν' ↦ ∏ i : Fin (d + 1), f i ((Fin.cons ν₀ ν' : Fin (d + 1) → ℤ) i))) =
        sumOrSupLocal (α 0) (A 0) (fun ν₀ ↦
          f 0 ν₀ * ∏ i : Fin d, sumOrSupLocal (α i.succ) (A i.succ) (f i.succ)) :=
      le_antisymm (sumOrSupLocal_mono fun ν₀ hν₀ ↦ (hinner ν₀ hν₀).le)
        (sumOrSupLocal_mono fun ν₀ hν₀ ↦ (hinner ν₀ hν₀).ge)
    rw [hcongr, sumOrSupLocal_mul_right hnn]

/-! ### 3. Blockwise and Uniform Marcinkiewicz Variations -/

/-- Local Marcinkiewicz variation $\mathrm{lvar}(a, k)$ on the dyadic block
$\prod_i (D(k_i) \cap I_L)$, matching `lp37.tex:1550–1554`. -/
noncomputable def dyadicBlockLocalVar (d L : ℕ) (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : ℝ :=
  (Finset.univ : Finset (Fin d → Bool)).sup' Finset.univ_nonempty fun α ↦
    iterSumOrSupLocal α (fun i ↦ dyadicBlock L (k i)) (fun ν ↦ ‖mixedFwdDiff α a ν‖)

theorem dyadicBlockLocalVar_def (d L : ℕ) (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    dyadicBlockLocalVar d L a k =
      (Finset.univ : Finset (Fin d → Bool)).sup' Finset.univ_nonempty fun α ↦
        iterSumOrSupLocal α (fun i ↦ dyadicBlock L (k i)) (fun ν ↦ ‖mixedFwdDiff α a ν‖) := by rfl

/-- Total Marcinkiewicz variation on the single dyadic block $\prod_i (D(k_i) \cap I_L)$. -/
noncomputable def dyadicBlockVar (d L : ℕ) (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : ℝ :=
  (Finset.univ : Finset (Fin d → Bool)).sup' Finset.univ_nonempty fun α ↦
    iterSumOrSup α (fun i ↦ dyadicBlock L (k i)) (fun ν ↦ ‖mixedFwdDiff α a ν‖)

theorem dyadicBlockVar_def (d L : ℕ) (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    dyadicBlockVar d L a k =
      (Finset.univ : Finset (Fin d → Bool)).sup' Finset.univ_nonempty fun α ↦
        iterSumOrSup α (fun i ↦ dyadicBlock L (k i)) (fun ν ↦ ‖mixedFwdDiff α a ν‖) := by rfl

/-- Uniform local Marcinkiewicz variation $\sup_{k \in \mathbb{Z}^d} \mathrm{lvar}(a, k)$. -/
noncomputable def dyadicLocalVar (d L : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ :=
  if h : (activeDyadicTuples d L).Nonempty then
    (activeDyadicTuples d L).sup' h (dyadicBlockLocalVar d L a)
  else 0

theorem dyadicLocalVar_def (d L : ℕ) (a : (Fin d → ℤ) → ℂ) :
    dyadicLocalVar d L a =
      if h : (activeDyadicTuples d L).Nonempty then
        (activeDyadicTuples d L).sup' h (dyadicBlockLocalVar d L a)
      else 0 := by rfl

/-- Discrete Marcinkiewicz total variation $\mathrm{var}(a)$, matching `lp37.tex:1529–1532`. -/
noncomputable def dyadicVar (d L : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ :=
  if h : (activeDyadicTuples d L).Nonempty then
    (activeDyadicTuples d L).sup' h (dyadicBlockVar d L a)
  else 0

theorem dyadicVar_def (d L : ℕ) (a : (Fin d → ℤ) → ℂ) :
    dyadicVar d L a =
      if h : (activeDyadicTuples d L).Nonempty then
        (activeDyadicTuples d L).sup' h (dyadicBlockVar d L a)
      else 0 := by rfl

theorem dyadicBlockLocalVar_nonneg (d L : ℕ) (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    0 ≤ dyadicBlockLocalVar d L a k :=
  (iterSumOrSupLocal_nonneg (fun _ ↦ false) _ fun _ _ ↦ norm_nonneg _).trans
    (Finset.le_sup' (fun α ↦ iterSumOrSupLocal α (fun i ↦ dyadicBlock L (k i))
      (fun ν ↦ ‖mixedFwdDiff α a ν‖)) (Finset.mem_univ (fun _ ↦ false)))

theorem dyadicBlockVar_nonneg (d L : ℕ) (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    0 ≤ dyadicBlockVar d L a k :=
  (iterSumOrSup_nonneg (fun _ ↦ false) _ fun _ _ ↦ norm_nonneg _).trans
    (Finset.le_sup' (fun α ↦ iterSumOrSup α (fun i ↦ dyadicBlock L (k i))
      (fun ν ↦ ‖mixedFwdDiff α a ν‖)) (Finset.mem_univ (fun _ ↦ false)))

theorem dyadicLocalVar_nonneg (d L : ℕ) (a : (Fin d → ℤ) → ℂ) :
    0 ≤ dyadicLocalVar d L a := by
  rw [dyadicLocalVar_def]; split_ifs with h
  · rcases h with ⟨k, hk⟩
    exact (dyadicBlockLocalVar_nonneg d L a k).trans (Finset.le_sup' _ hk)
  · exact le_rfl

theorem dyadicVar_nonneg (d L : ℕ) (a : (Fin d → ℤ) → ℂ) :
    0 ≤ dyadicVar d L a := by
  rw [dyadicVar_def]; split_ifs with h
  · rcases h with ⟨k, hk⟩
    exact (dyadicBlockVar_nonneg d L a k).trans (Finset.le_sup' _ hk)
  · exact le_rfl

theorem dyadicBlockLocalVar_le_dyadicBlockVar (d L : ℕ) (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    dyadicBlockLocalVar d L a k ≤ dyadicBlockVar d L a k := by
  rw [dyadicBlockLocalVar_def, dyadicBlockVar_def]
  refine Finset.sup'_le _ _ fun α _ ↦ ?_
  exact (iterSumOrSupLocal_le_iterSumOrSup α _ fun _ _ ↦ norm_nonneg _).trans
    (Finset.le_sup' (f := fun β ↦ iterSumOrSup β (fun i ↦ dyadicBlock L (k i))
      (fun ν ↦ ‖mixedFwdDiff β a ν‖)) (Finset.mem_univ α))

theorem dyadicLocalVar_le_dyadicVar (d L : ℕ) (a : (Fin d → ℤ) → ℂ) :
    dyadicLocalVar d L a ≤ dyadicVar d L a := by
  rw [dyadicLocalVar_def, dyadicVar_def]
  split_ifs with h
  · exact Finset.sup'_le h _ fun k hk ↦
      (dyadicBlockLocalVar_le_dyadicBlockVar d L a k).trans (Finset.le_sup' _ hk)
  · exact le_rfl

theorem dyadicBlockLocalVar_le_dyadicLocalVar (d L : ℕ) (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    dyadicBlockLocalVar d L a k ≤ dyadicLocalVar d L a := by
  by_cases hk : k ∈ activeDyadicTuples d L
  · rw [dyadicLocalVar_def, dite_eq_left_of_eq_true (eq_true ⟨k, hk⟩)]
    exact Finset.le_sup' (dyadicBlockLocalVar d L a) hk
  · rw [mem_activeDyadicTuples_iff] at hk; push Not at hk; rcases hk with ⟨i, hi⟩
    have hemp : dyadicBlock L (k i) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp ((mem_activeDyadicIndices_iff L (k i)).not.mp hi)
    have h0 : dyadicBlockLocalVar d L a k = 0 :=
      le_antisymm (by
        rw [dyadicBlockLocalVar_def]
        exact Finset.sup'_le _ _ fun α _ ↦ (iterSumOrSupLocal_eq_zero_of_empty α _ _ hemp).le)
        (dyadicBlockLocalVar_nonneg d L a k)
    rw [h0]; exact dyadicLocalVar_nonneg d L a

theorem dyadicBlockVar_le_dyadicVar (d L : ℕ) (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    dyadicBlockVar d L a k ≤ dyadicVar d L a := by
  by_cases hk : k ∈ activeDyadicTuples d L
  · rw [dyadicVar_def, dite_eq_left_of_eq_true (eq_true ⟨k, hk⟩)]
    exact Finset.le_sup' (dyadicBlockVar d L a) hk
  · rw [mem_activeDyadicTuples_iff] at hk; push Not at hk; rcases hk with ⟨i, hi⟩
    have hemp : dyadicBlock L (k i) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp ((mem_activeDyadicIndices_iff L (k i)).not.mp hi)
    have h0 : dyadicBlockVar d L a k = 0 :=
      le_antisymm (by
        rw [dyadicBlockVar_def]
        exact Finset.sup'_le _ _ fun α _ ↦ (iterSumOrSup_eq_zero_of_empty α _ _ hemp).le)
        (dyadicBlockVar_nonneg d L a k)
    rw [h0]; exact dyadicVar_nonneg d L a

theorem norm_le_iterSumOrSupLocal_false {d : ℕ} (A : Fin d → Finset ℤ)
    (g : (Fin d → ℤ) → ℝ) {ν : Fin d → ℤ} (hν : ∀ i : Fin d, ν i ∈ A i) :
    g ν ≤ iterSumOrSupLocal (fun _ ↦ false) A g := by
  induction d with
  | zero =>
    rw [iterSumOrSupLocal_zero]
    exact le_of_eq (congrArg g (Subsingleton.elim ν Fin.elim0))
  | succ d ih =>
    rw [iterSumOrSupLocal_succ, sumOrSupLocal_def]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : (A 0).Nonempty := ⟨ν 0, hν 0⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    have h1 := ih (fun i ↦ A i.succ) (fun y' ↦ g (Fin.cons (ν 0) y')) (fun i ↦ hν i.succ)
    have htail : (fun i : Fin d ↦ ν i.succ) = Fin.tail ν := rfl
    have hcons : g (Fin.cons (ν 0) (fun i ↦ ν i.succ)) = g ν := by
      rw [htail, Fin.cons_self_tail]
    rw [hcons] at h1
    exact h1.trans (Finset.le_sup' (fun ν₀ ↦ iterSumOrSupLocal (fun _ ↦ false)
      (fun i ↦ A i.succ) (fun y' ↦ g (Fin.cons ν₀ y'))) (hν 0))

theorem norm_le_dyadicLocalVar {d L : ℕ} (a : (Fin d → ℤ) → ℂ)
    {ν : Fin d → ℤ} (hν : ∀ i : Fin d, ν i ∈ symmInterval L) :
    ‖a ν‖ ≤ dyadicLocalVar d L a := by
  have hk : ∀ i : Fin d, ∃ ℓ ∈ activeDyadicIndices L, ν i ∈ dyadicBlock L ℓ := fun i ↦ by
    have hm := hν i
    rw [← biUnion_dyadicBlock_eq_symmInterval L, Finset.mem_biUnion] at hm
    exact hm
  choose k _ hk_mem using hk
  have h1 : ‖a ν‖ ≤ iterSumOrSupLocal (fun _ ↦ false) (fun i ↦ dyadicBlock L (k i))
      (fun μ ↦ ‖mixedFwdDiff (fun _ ↦ false) a μ‖) := by
    have h := norm_le_iterSumOrSupLocal_false (fun i ↦ dyadicBlock L (k i))
      (fun μ ↦ ‖mixedFwdDiff (fun _ ↦ false) a μ‖) hk_mem
    simpa [mixedFwdDiff_false] using h
  exact h1.trans ((Finset.le_sup' (f := fun α ↦ iterSumOrSupLocal α
    (fun i ↦ dyadicBlock L (k i)) (fun μ ↦ ‖mixedFwdDiff α a μ‖))
    (Finset.mem_univ (fun _ ↦ false))).trans (dyadicBlockLocalVar_le_dyadicLocalVar d L a k))

/-! ### 4. Structural Properties of Local Variation (`z22c`, `z22`, `y31`) -/

/-- Congruence of `dyadicBlockLocalVar` (`lp37.tex` Lemma `z22c`): if `f` and `g` agree on
$\prod_i (D(k_i) \cap I_L)$, then `dyadicBlockLocalVar d L f k = dyadicBlockLocalVar d L g k`. -/
theorem dyadicBlockLocalVar_congr {d L : ℕ} (hL : 1 ≤ L) {f g : (Fin d → ℤ) → ℂ}
    {k : Fin d → ℤ} (hfg : ∀ ν : Fin d → ℤ, (∀ i : Fin d, ν i ∈ dyadicBlock L (k i)) →
      f ν = g ν) :
    dyadicBlockLocalVar d L f k = dyadicBlockLocalVar d L g k := by
  by_cases hk : k ∈ activeDyadicTuples d L
  · rw [dyadicBlockLocalVar_def, dyadicBlockLocalVar_def]
    congr 1; ext α
    have hstep : ∀ (m : ℕ) (β : Fin m → Bool) (A : Fin m → Finset ℤ)
        (p q : (Fin m → ℤ) → ℝ),
        (∀ ν, (∀ i, (β i = true → ν i ∈ eraseMax (A i)) ∧ (β i = false → ν i ∈ A i)) →
          p ν = q ν) →
        iterSumOrSupLocal β A p = iterSumOrSupLocal β A q := by
      intro m; induction m with
      | zero => intro _ _ p q hpq; exact hpq Fin.elim0 fun i ↦ i.elim0
      | succ m ihm =>
        intro β A p q hpq
        rw [iterSumOrSupLocal_succ, iterSumOrSupLocal_succ, sumOrSupLocal_def, sumOrSupLocal_def]
        cases hb : β 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs with hne
          · refine le_antisymm (Finset.sup'_le hne _ fun ν₀ hν₀ ↦ ?_)
              (Finset.sup'_le hne _ fun ν₀ hν₀ ↦ ?_)
            · have heq := ihm _ _ _ _ fun ν' hν' ↦
                hpq (Fin.cons ν₀ ν') (Fin.forall_fin_succ.mpr
                  ⟨⟨fun h ↦ by simp [hb] at h, fun _ ↦ hν₀⟩, hν'⟩)
              rw [heq]; exact Finset.le_sup' (fun t ↦ iterSumOrSupLocal _ _ (fun y' ↦ q _)) hν₀
            · have heq := ihm _ _ _ _ fun ν' hν' ↦
                hpq (Fin.cons ν₀ ν') (Fin.forall_fin_succ.mpr
                  ⟨⟨fun h ↦ by simp [hb] at h, fun _ ↦ hν₀⟩, hν'⟩)
              rw [← heq]; exact Finset.le_sup' (fun t ↦ iterSumOrSupLocal _ _ (fun y' ↦ p _)) hν₀
          · rfl
        · simp only [↓reduceIte]
          exact Finset.sum_congr rfl fun ν₀ hν₀ ↦ ihm _ _ _ _ fun ν' hν' ↦
            hpq (Fin.cons ν₀ ν') (Fin.forall_fin_succ.mpr
              ⟨⟨fun _ ↦ hν₀, fun h ↦ by simp [hb] at h⟩, hν'⟩)
    refine hstep d α (fun i ↦ dyadicBlock L (k i)) _ _ fun ν hν ↦ ?_
    congr 1
    refine mixedFwdDiff_congr α fun μ hμ ↦ hfg μ fun i ↦ ?_
    have hne : (dyadicBlock L (k i)).Nonempty :=
      (mem_activeDyadicIndices_iff L (k i)).mp ((mem_activeDyadicTuples_iff d L k).mp hk i)
    have heq := dyadicBlock_eq_Icc_min_max hL hne
    rcases hμ i with heqi | ⟨hαi, hsucc⟩
    · rw [heqi]; cases hb : α i
      · exact (hν i).2 hb
      · exact eraseMax_subset _ ((hν i).1 hb)
    · have hm := (hν i).1 hαi
      rw [heq, eraseMax_Icc (Finset.min'_le _ _ (Finset.max'_mem _ hne)), Finset.mem_Ico] at hm
      rw [heq, Finset.mem_Icc, hsucc]; omega
  · rw [mem_activeDyadicTuples_iff] at hk; push Not at hk; rcases hk with ⟨i, hi⟩
    have hemp : dyadicBlock L (k i) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp ((mem_activeDyadicIndices_iff L (k i)).not.mp hi)
    have h0 : ∀ a : (Fin d → ℤ) → ℂ, dyadicBlockLocalVar d L a k = 0 := fun a ↦
      le_antisymm (by
        rw [dyadicBlockLocalVar_def]
        exact Finset.sup'_le _ _ fun α _ ↦ (iterSumOrSupLocal_eq_zero_of_empty α _ _ hemp).le)
        (dyadicBlockLocalVar_nonneg d L a k)
    rw [h0 f, h0 g]

/-- Local variation at the origin (`lp37.tex` Lemma `z22`): for $L \ge 1$,
`dyadicBlockLocalVar d L a 0 = ‖a 0‖`. -/
theorem dyadicBlockLocalVar_zero {d L : ℕ} (hL : 1 ≤ L) (a : (Fin d → ℤ) → ℂ) :
    dyadicBlockLocalVar d L a 0 = ‖a 0‖ := by
  have hblk : ∀ i : Fin d, dyadicBlock L ((0 : Fin d → ℤ) i) = {0} := fun _ ↦
    dyadicBlock_zero_of_pos hL
  refine le_antisymm ?_ ?_
  · rw [dyadicBlockLocalVar_def]
    refine Finset.sup'_le _ _ fun α _ ↦ ?_
    by_cases hfalse : α = fun _ ↦ false
    · subst hfalse
      have heval : ∀ (m : ℕ) (g : (Fin m → ℤ) → ℝ),
          iterSumOrSupLocal (fun _ ↦ false) (fun _ ↦ {0}) g = g 0 := by
        intro m; induction m with
        | zero => intro g; rw [iterSumOrSupLocal_zero]; congr 1; exact Subsingleton.elim _ _
        | succ m ih =>
          intro g
          rw [iterSumOrSupLocal_succ, sumOrSupLocal_def]
          simp only [Bool.false_eq_true, ↓reduceIte,
            dite_eq_left_of_eq_true (eq_true (Finset.singleton_nonempty (0 : ℤ))),
            Finset.sup'_singleton, ih]
          congr 1; ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      simp_rw [hblk, mixedFwdDiff_false]
      rw [heval d (fun ν ↦ ‖a ν‖)]
    · have hex : ∃ i : Fin d, α i = true := by
        by_contra hall; push Not at hall
        exact hfalse (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
      rcases hex with ⟨i₀, hi₀⟩
      have hzero : ∀ (m : ℕ) (β : Fin m → Bool) (g : (Fin m → ℤ) → ℝ) (i : Fin m),
          β i = true → iterSumOrSupLocal β (fun _ ↦ {0}) g = 0 := by
        intro m; induction m with
        | zero => intro _ _ i; exact i.elim0
        | succ m ih =>
          intro β g i hi; rw [iterSumOrSupLocal_succ]
          refine Fin.cases (fun h0 ↦ by rw [sumOrSupLocal_def, h0]; simp) (fun j hj ↦ ?_) i hi
          have hinner : ∀ ν₀, iterSumOrSupLocal (fun k ↦ β k.succ) (fun _ ↦ {0})
              (fun y' ↦ g (Fin.cons ν₀ y')) = 0 := fun ν₀ ↦ ih _ _ j hj
          simp_rw [hinner]; exact sumOrSupLocal_zero (β 0) {0}
      simp_rw [hblk]
      rw [hzero d α _ i₀ hi₀]; exact norm_nonneg _
  · have h1 : ‖a 0‖ ≤ iterSumOrSupLocal (fun _ ↦ false)
        (fun i : Fin d ↦ dyadicBlock L ((0 : Fin d → ℤ) i))
        (fun ν ↦ ‖mixedFwdDiff (fun _ ↦ false) a ν‖) := by
      have h := norm_le_iterSumOrSupLocal_false (fun i : Fin d ↦ dyadicBlock L ((0 : Fin d → ℤ) i))
        (fun ν ↦ ‖mixedFwdDiff (fun _ ↦ false) a ν‖) (ν := (0 : Fin d → ℤ))
        (fun i ↦ by rw [hblk i]; exact Finset.mem_singleton_self 0)
      simpa only [mixedFwdDiff_false] using h
    rw [dyadicBlockLocalVar_def]
    exact h1.trans (Finset.le_sup' (f := fun α ↦ iterSumOrSupLocal α
      (fun i ↦ dyadicBlock L ((0 : Fin d → ℤ) i)) (fun ν ↦ ‖mixedFwdDiff α a ν‖))
      (Finset.mem_univ (fun _ ↦ false)))

private noncomputable def bdryOp (L : ℕ) (A : Finset ℤ) (g : ℤ → ℝ) : ℝ :=
  if hA : A.Nonempty then
    let r := A.max' hA
    g r + g (symmRep L ((r + 1 : ℤ) : ZMod (2 * L)))
  else 0

private lemma bdryOp_of_nonempty {L : ℕ} {A : Finset ℤ} (hA : A.Nonempty) (g : ℤ → ℝ) :
    bdryOp L A g = g (A.max' hA) + g (symmRep L ((A.max' hA + 1 : ℤ) : ZMod (2 * L))) := by
  unfold bdryOp; rw [dite_eq_left_of_eq_true (eq_true hA)]

private noncomputable def iterMixedOp (L : ℕ) : ∀ {d : ℕ}, (Fin d → Bool) → (Fin d → Bool) →
    (Fin d → Finset ℤ) → ((Fin d → ℤ) → ℝ) → ℝ
  | 0, _, _, _, g => g Fin.elim0
  | _ + 1, α, s, A, g =>
    if s 0 then
      sumOrSupLocal (α 0) (A 0) fun ν₀ ↦
        iterMixedOp L (fun i ↦ α i.succ) (fun i ↦ s i.succ) (fun i ↦ A i.succ)
          (fun ν' ↦ g (Fin.cons ν₀ ν'))
    else
      bdryOp L (A 0) fun ν₀ ↦
        iterMixedOp L (fun i ↦ α i.succ) (fun i ↦ s i.succ) (fun i ↦ A i.succ)
          (fun ν' ↦ g (Fin.cons ν₀ ν'))

private lemma iterMixedOp_succ_true {L d : ℕ} (α s : Fin (d + 1) → Bool) (hs : s 0 = true)
    (A : Fin (d + 1) → Finset ℤ) (g : (Fin (d + 1) → ℤ) → ℝ) :
    iterMixedOp L α s A g =
      sumOrSupLocal (α 0) (A 0) fun ν₀ ↦
        iterMixedOp L (fun i ↦ α i.succ) (fun i ↦ s i.succ) (fun i ↦ A i.succ)
          (fun ν' ↦ g (Fin.cons ν₀ ν')) := by
  change (if s 0 then _ else _) = _; simp [hs]

private lemma iterMixedOp_succ_false {L d : ℕ} (α s : Fin (d + 1) → Bool) (hs : s 0 = false)
    (A : Fin (d + 1) → Finset ℤ) (g : (Fin (d + 1) → ℤ) → ℝ) :
    iterMixedOp L α s A g =
      bdryOp L (A 0) fun ν₀ ↦
        iterMixedOp L (fun i ↦ α i.succ) (fun i ↦ s i.succ) (fun i ↦ A i.succ)
          (fun ν' ↦ g (Fin.cons ν₀ ν')) := by
  change (if s 0 then _ else _) = _; simp [hs]

private lemma iterMixedOp_nonneg {L d : ℕ} (α s : Fin d → Bool) (A : Fin d → Finset ℤ)
    {g : (Fin d → ℤ) → ℝ} (hg : ∀ ν, 0 ≤ g ν) :
    0 ≤ iterMixedOp L α s A g := by
  induction d with
  | zero => exact hg Fin.elim0
  | succ d ih =>
    cases hs0 : s 0
    · rw [iterMixedOp_succ_false α s hs0]
      unfold bdryOp; split_ifs
      · exact add_nonneg (ih _ _ _ fun _ ↦ hg _) (ih _ _ _ fun _ ↦ hg _)
      · exact le_rfl
    · rw [iterMixedOp_succ_true α s hs0]
      exact sumOrSupLocal_nonneg fun ν₀ _ ↦ ih _ _ _ fun ν' ↦ hg _

private lemma iterSumOrSup_le_sum_iterMixedOp {L d : ℕ} (hL : 1 ≤ L)
    (a : (Fin d → ℤ) → ℂ) (ha : IsPeriodic2L L a) (α : Fin d → Bool)
    (A : Fin d → Finset ℤ) (hA : ∀ i, (A i).Nonempty) :
    iterSumOrSup α A (fun ν ↦ ‖mixedFwdDiff α a ν‖) ≤
      ∑ s : Fin d → Bool, iterMixedOp L α s A
        (fun ν ↦ ‖mixedFwdDiff (fun i ↦ α i && s i) a ν‖) := by
  have : NeZero (2 * L) := ⟨by omega⟩
  induction d with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    rw [huniq, Finset.sum_singleton]
    exact le_of_eq (by simp [iterSumOrSup_zero, iterMixedOp, mixedFwdDiff_zero])
  | succ d ih =>
    have hsum_split : ∀ (F : (Fin (d + 1) → Bool) → ℝ),
        ∑ s : Fin (d + 1) → Bool, F s =
          (∑ s' : Fin d → Bool, F (Fin.cons true s')) +
            (∑ s' : Fin d → Bool, F (Fin.cons false s')) := fun F ↦ by
      have heq : ∑ s : Fin (d + 1) → Bool, F s =
          ∑ p : Bool × (Fin d → Bool), F (Fin.cons p.1 p.2) :=
        Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool)).symm
          F (fun p ↦ F (Fin.cons p.1 p.2)) fun s ↦ by
            change F s = F (Fin.cons (s 0) (Fin.tail s)); rw [Fin.cons_self_tail]
      rw [heq, Fintype.sum_prod_type, Fintype.sum_bool]
    have hslice_per : ∀ (c : ℤ), IsPeriodic2L L (fun y' : Fin d → ℤ ↦ a (Fin.cons c y')) := by
      intro c
      rw [isPeriodic2L_def]
      intro ν' i
      have h := (isPeriodic2L_def L a).mp ha (Fin.cons c ν') i.succ
      have hupd : Function.update (Fin.cons c ν' : Fin (d + 1) → ℤ) i.succ
          ((Fin.cons c ν' : Fin (d + 1) → ℤ) i.succ + (2 * L : ℤ)) =
          (Fin.cons c (Function.update ν' i (ν' i + (2 * L : ℤ))) : Fin (d + 1) → ℤ) := by
        ext j; refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm])
          (fun m ↦ by by_cases hm : m = i <;> simp [hm]) j
      simpa [hupd] using h
    rw [hsum_split]
    have hnn_false : 0 ≤ ∑ s' : Fin d → Bool,
        iterMixedOp L α (Fin.cons false s') A
          (fun ν ↦ ‖mixedFwdDiff (fun i ↦ α i && (Fin.cons false s' : Fin (d + 1) → Bool) i)
            a ν‖) :=
      Finset.sum_nonneg fun s' _ ↦ iterMixedOp_nonneg _ _ _ fun _ ↦ norm_nonneg _
    cases hα0 : α 0
    · refine le_trans ?_ (le_add_of_nonneg_right hnn_false)
      rw [iterSumOrSup_succ, hα0, sumOrSup_def]
      simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left_of_eq_true (eq_true (hA 0))]
      have hsub : ∀ ν₀ ∈ A 0,
          iterSumOrSup (fun i ↦ α i.succ) (fun i ↦ A i.succ)
            (fun y' ↦ ‖mixedFwdDiff α a (Fin.cons ν₀ y')‖) ≤
          ∑ s' : Fin d → Bool, iterMixedOp L (fun i ↦ α i.succ) s' (fun i ↦ A i.succ)
            (fun y' ↦ ‖mixedFwdDiff (fun i ↦ α i.succ && s' i)
              (fun z' ↦ a (Fin.cons ν₀ z')) y'‖) := fun ν₀ _ ↦ by
        have hrew : (fun y' ↦ ‖mixedFwdDiff α a (Fin.cons ν₀ y')‖) =
            fun y' ↦ ‖mixedFwdDiff (fun i ↦ α i.succ) (fun z' ↦ a (Fin.cons ν₀ z')) y'‖ := by
          ext y'; rw [mixedFwdDiff_cons_false α hα0]
        rw [hrew]
        exact ih (fun z' ↦ a (Fin.cons ν₀ z')) (hslice_per ν₀) (fun i ↦ α i.succ)
          (fun i ↦ A i.succ) (fun i ↦ hA i.succ)
      have hsup := sumOrSupLocal_finset_sum_le (Finset.univ : Finset (Fin d → Bool)) false (A 0)
        (fun s' ν₀ ↦ iterMixedOp L (fun i ↦ α i.succ) s' (fun i ↦ A i.succ)
          (fun y' ↦ ‖mixedFwdDiff (fun i ↦ α i.succ && s' i)
            (fun z' ↦ a (Fin.cons ν₀ z')) y'‖))
      rw [sumOrSupLocal_def] at hsup
      simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left_of_eq_true (eq_true (hA 0))] at hsup
      have h1 : (A 0).sup' (hA 0) (fun ν₀ ↦ iterSumOrSup (fun i ↦ α i.succ) (fun i ↦ A i.succ)
            (fun y' ↦ ‖mixedFwdDiff α a (Fin.cons ν₀ y')‖)) ≤
          (A 0).sup' (hA 0) (fun ν₀ ↦ ∑ s' : Fin d → Bool,
            iterMixedOp L (fun i ↦ α i.succ) s' (fun i ↦ A i.succ)
              (fun y' ↦ ‖mixedFwdDiff (fun i ↦ α i.succ && s' i)
                (fun z' ↦ a (Fin.cons ν₀ z')) y'‖)) :=
        Finset.sup'_le (hA 0) _ fun ν₀ hν₀ ↦ (hsub ν₀ hν₀).trans
          (Finset.le_sup' (fun ν₀ ↦ ∑ s' : Fin d → Bool,
            iterMixedOp L (fun i ↦ α i.succ) s' (fun i ↦ A i.succ)
              (fun y' ↦ ‖mixedFwdDiff (fun i ↦ α i.succ && s' i)
                (fun z' ↦ a (Fin.cons ν₀ z')) y'‖)) hν₀)
      refine (h1.trans hsup).trans_eq (Finset.sum_congr rfl fun s' _ ↦ ?_)
      rw [iterMixedOp_succ_true α (Fin.cons true s') (by simp), hα0]
      congr 1; ext ν₀
      have hfn_eq : (fun y' ↦ ‖mixedFwdDiff (fun i ↦ α i.succ && s' i)
            (fun z' ↦ a (Fin.cons ν₀ z')) y'‖) =
          fun y' ↦ ‖mixedFwdDiff
            (fun i ↦ α i && (Fin.cons true s' : Fin (d + 1) → Bool) i)
            a (Fin.cons ν₀ y')‖ := by
        ext y'
        have h0' : (fun i : Fin (d + 1) ↦
            α i && (Fin.cons true s' : Fin (d + 1) → Bool) i) 0 = false := by simp [hα0]
        rw [mixedFwdDiff_cons_false _ h0']; rfl
      rw [hfn_eq]; rfl
    · rw [iterSumOrSup_succ, hα0, sumOrSup_def]
      simp only [↓reduceIte]
      set r := (A 0).max' (hA 0)
      have hr_mem : r ∈ A 0 := Finset.max'_mem _ (hA 0)
      have hsplit : ∑ ν₀ ∈ A 0,
            iterSumOrSup (fun i ↦ α i.succ) (fun i ↦ A i.succ)
              (fun y' ↦ ‖mixedFwdDiff α a (Fin.cons ν₀ y')‖) =
          (∑ ν₀ ∈ eraseMax (A 0),
            iterSumOrSup (fun i ↦ α i.succ) (fun i ↦ A i.succ)
              (fun y' ↦ ‖mixedFwdDiff α a (Fin.cons ν₀ y')‖)) +
          iterSumOrSup (fun i ↦ α i.succ) (fun i ↦ A i.succ)
            (fun y' ↦ ‖mixedFwdDiff α a (Fin.cons r y')‖) := by
        have herase : eraseMax (A 0) = (A 0).erase r := by
          rw [eraseMax_def, dite_eq_left_of_eq_true (eq_true (hA 0))]
        rw [herase]
        exact (Finset.add_sum_erase (A 0) (fun ν₀ ↦ iterSumOrSup (fun i ↦ α i.succ)
          (fun i ↦ A i.succ) (fun y' ↦ ‖mixedFwdDiff α a (Fin.cons ν₀ y')‖)) hr_mem).symm.trans
          (add_comm _ _)
      rw [hsplit]
      refine add_le_add ?_ ?_
      · have hterm : ∀ ν₀ ∈ eraseMax (A 0),
            iterSumOrSup (fun i ↦ α i.succ) (fun i ↦ A i.succ)
              (fun y' ↦ ‖mixedFwdDiff α a (Fin.cons ν₀ y')‖) ≤
            ∑ s' : Fin d → Bool, iterMixedOp L (fun i ↦ α i.succ) s' (fun i ↦ A i.succ)
              (fun y' ↦ ‖mixedFwdDiff
                (fun i ↦ α i && (Fin.cons true s' : Fin (d + 1) → Bool) i)
                a (Fin.cons ν₀ y')‖) := by
          intro ν₀ _
          have hper : IsPeriodic2L L
              (fun z' : Fin d → ℤ ↦ a (Fin.cons (ν₀ + 1) z') - a (Fin.cons ν₀ z')) := by
            rw [isPeriodic2L_def]; intro y' i
            have h1 := (isPeriodic2L_def L _).mp (hslice_per (ν₀ + 1)) y' i
            have h2 := (isPeriodic2L_def L _).mp (hslice_per ν₀) y' i
            rw [h1, h2]
          have hrew : (fun y' ↦ ‖mixedFwdDiff α a (Fin.cons ν₀ y')‖) =
              fun y' ↦ ‖mixedFwdDiff (fun i ↦ α i.succ)
                (fun z' ↦ a (Fin.cons (ν₀ + 1) z') - a (Fin.cons ν₀ z')) y'‖ := by
            ext y'; rw [mixedFwdDiff_cons_true α hα0]
          rw [hrew]
          refine (ih _ hper (fun i ↦ α i.succ) (fun i ↦ A i.succ) (fun i ↦ hA i.succ)).trans_eq ?_
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          congr 1; ext y'
          have h0' : (fun i : Fin (d + 1) ↦
              α i && (Fin.cons true s' : Fin (d + 1) → Bool) i) 0 = true := by simp [hα0]
          rw [mixedFwdDiff_cons_true _ h0']; rfl
        refine (Finset.sum_le_sum hterm).trans_eq ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [iterMixedOp_succ_true α (Fin.cons true s') (by simp), hα0, sumOrSupLocal_def]
        simp only [↓reduceIte]
        rfl
      · set r' : ℤ := symmRep L ((r + 1 : ℤ) : ZMod (2 * L))
        have ha_r' : ∀ y' : Fin d → ℤ, a (Fin.cons (r + 1) y') = a (Fin.cons r' y') := fun y' ↦
          isPeriodic2L_eq_of_cast_eq ha fun i ↦
            Fin.cases (by simp [r', intCast_symmRep]) (fun j ↦ by simp) i
        have hpt : ∀ y' : Fin d → ℤ,
            ‖mixedFwdDiff α a (Fin.cons r y')‖ ≤
              ‖mixedFwdDiff (fun i ↦ α i.succ) (fun z' ↦ a (Fin.cons r z')) y'‖ +
              ‖mixedFwdDiff (fun i ↦ α i.succ) (fun z' ↦ a (Fin.cons r' z')) y'‖ := fun y' ↦ by
          rw [mixedFwdDiff_cons_true α hα0]
          have hfun : (fun z' ↦ a (Fin.cons (r + 1) z') - a (Fin.cons r z')) =
              fun z' ↦ a (Fin.cons r' z') - a (Fin.cons r z') := by ext z'; rw [ha_r' z']
          rw [hfun, mixedFwdDiff_sub]
          exact (norm_sub_le _ _).trans_eq (add_comm _ _)
        have htri := (iterSumOrSup_mono (fun i ↦ α i.succ) (fun i ↦ A i.succ)
          fun y' _ ↦ hpt y').trans (iterSumOrSup_add_le _ _ _ _)
        have h1 := ih (fun z' ↦ a (Fin.cons r z')) (hslice_per r) (fun i ↦ α i.succ)
          (fun i ↦ A i.succ) (fun i ↦ hA i.succ)
        have h2 := ih (fun z' ↦ a (Fin.cons r' z')) (hslice_per r') (fun i ↦ α i.succ)
          (fun i ↦ A i.succ) (fun i ↦ hA i.succ)
        refine (htri.trans (add_le_add h1 h2)).trans_eq ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [iterMixedOp_succ_false α (Fin.cons false s') (by simp), bdryOp_of_nonempty (hA 0)]
        have h0' : (fun i : Fin (d + 1) ↦
            α i && (Fin.cons false s' : Fin (d + 1) → Bool) i) 0 = false := by simp
        have heq_slice : ∀ c : ℤ,
            iterMixedOp L (fun i ↦ α i.succ) s' (fun i ↦ A i.succ)
              (fun y' ↦ ‖mixedFwdDiff (fun i ↦ α i.succ && s' i)
                (fun z' ↦ a (Fin.cons c z')) y'‖) =
            iterMixedOp L (fun i ↦ α i.succ)
              (fun i ↦ (Fin.cons false s' : Fin (d + 1) → Bool) i.succ) (fun i ↦ A i.succ)
              (fun y' ↦ ‖mixedFwdDiff
                (fun i ↦ α i && (Fin.cons false s' : Fin (d + 1) → Bool) i)
                a (Fin.cons c y')‖) := fun c ↦ by
          have hfn : (fun y' ↦ ‖mixedFwdDiff (fun i ↦ α i.succ && s' i)
                (fun z' ↦ a (Fin.cons c z')) y'‖) =
              fun y' ↦ ‖mixedFwdDiff
                (fun i ↦ α i && (Fin.cons false s' : Fin (d + 1) → Bool) i)
                a (Fin.cons c y')‖ := by
            ext y'; rw [mixedFwdDiff_cons_false _ h0']; rfl
          rw [hfn]; rfl
        exact congrArg₂ (· + ·) (heq_slice r) (heq_slice r')

private lemma iterMixedOp_le_sum_local {L : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (β t : Fin m → Bool) (B : Fin m → Finset ℤ),
      (∀ i, B i ⊆ symmInterval L) → (∀ i, (B i).Nonempty) →
      (∀ i, ∃ k_i, B i = dyadicBlock L k_i) →
      ∃ (ι : Type) (_ : Fintype ι) (K : ι → Fin m → ℤ),
        Fintype.card ι ≤ 2 ^ m ∧
        ∀ (h : (Fin m → ℤ) → ℝ),
          iterMixedOp L β t B h ≤
            ∑ τ : ι, iterSumOrSupLocal (fun i ↦ β i && t i)
              (fun i ↦ dyadicBlock L (K τ i)) h := by
  intro m; induction m with
  | zero =>
    intro β t B _ _ _
    exact ⟨Unit, inferInstance, fun _ ↦ Fin.elim0, by simp, fun h ↦ by
      simp [iterMixedOp, iterSumOrSupLocal_zero]⟩
  | succ m ihm =>
    intro β t B hBs hBne hBblk
    rcases ihm (fun i ↦ β i.succ) (fun i ↦ t i.succ) (fun i ↦ B i.succ)
      (fun i ↦ hBs i.succ) (fun i ↦ hBne i.succ) (fun i ↦ hBblk i.succ) with
      ⟨ι, inst, K, hcard, hle⟩
    cases ht0 : t 0
    · set r := (B 0).max' (hBne 0)
      set r' := symmRep L ((r + 1 : ℤ) : ZMod (2 * L))
      have hr_in : r ∈ symmInterval L := hBs 0 (Finset.max'_mem _ (hBne 0))
      have hr'_in : r' ∈ symmInterval L := symmRep_mem_symmInterval hL _
      rw [← biUnion_dyadicBlock_eq_symmInterval L, Finset.mem_biUnion] at hr_in hr'_in
      rcases hr_in with ⟨ℓ₁, _, hℓ₁⟩
      rcases hr'_in with ⟨ℓ₂, _, hℓ₂⟩
      refine ⟨Bool × ι, inferInstance,
        fun p ↦ Fin.cons (if p.1 then ℓ₁ else ℓ₂) (K p.2), ?_, fun h ↦ ?_⟩
      · rw [Fintype.card_prod, Fintype.card_bool, pow_succ']; omega
      · rw [iterMixedOp_succ_false β t ht0, bdryOp_of_nonempty (hBne 0)]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        refine add_le_add ?_ ?_
        · refine (hle (fun y' ↦ h (Fin.cons r y'))).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
          rw [iterSumOrSupLocal_succ, sumOrSupLocal_def]
          have h0f : (β 0 && t 0) = false := by simp [ht0]
          have hne₁ : (dyadicBlock L ℓ₁).Nonempty := ⟨r, hℓ₁⟩
          simp only [h0f, Bool.false_eq_true, ↓reduceIte, Fin.cons_zero]
          rw [dite_eq_left_of_eq_true (eq_true hne₁)]
          exact Finset.le_sup' (fun ν₀ ↦ iterSumOrSupLocal (fun i ↦ β i.succ && t i.succ)
            (fun i ↦ dyadicBlock L (K τ i)) (fun y' ↦ h (Fin.cons ν₀ y'))) hℓ₁
        · refine (hle (fun y' ↦ h (Fin.cons r' y'))).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
          rw [iterSumOrSupLocal_succ, sumOrSupLocal_def]
          have h0f : (β 0 && t 0) = false := by simp [ht0]
          have hne₂ : (dyadicBlock L ℓ₂).Nonempty := ⟨r', hℓ₂⟩
          simp only [h0f, Bool.false_eq_true, ↓reduceIte, Fin.cons_zero]
          rw [dite_eq_left_of_eq_true (eq_true hne₂)]
          exact Finset.le_sup' (fun ν₀ ↦ iterSumOrSupLocal (fun i ↦ β i.succ && t i.succ)
            (fun i ↦ dyadicBlock L (K τ i)) (fun y' ↦ h (Fin.cons ν₀ y'))) hℓ₂
    · rcases hBblk 0 with ⟨k₀, hk₀⟩
      refine ⟨ι, inst, fun τ ↦ Fin.cons k₀ (K τ), ?_, fun h ↦ ?_⟩
      · have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · rw [iterMixedOp_succ_true β t ht0]
        refine (sumOrSupLocal_mono fun ν₀ _ ↦ hle (fun y' ↦ h (Fin.cons ν₀ y'))).trans ?_
        refine (sumOrSupLocal_finset_sum_le Finset.univ (β 0) (B 0) _).trans_eq ?_
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [iterSumOrSupLocal_succ]
        have h0t : (β 0 && t 0) = β 0 := by simp [ht0]
        simp only [h0t, Fin.cons_zero, Fin.cons_succ, ← hk₀]

private lemma iterMixedOp_le_two_pow_mul {L d : ℕ} (hL : 1 ≤ L)
    (α s : Fin d → Bool) (A : Fin d → Finset ℤ)
    (hA_sub : ∀ i, A i ⊆ symmInterval L) (hA_ne : ∀ i, (A i).Nonempty)
    (hA_blk : ∀ i, ∃ k_i, A i = dyadicBlock L k_i)
    (M : ℝ) (hM : 0 ≤ M)
    (g : (Fin d → ℤ) → ℝ)
    (hg_bound : ∀ k : Fin d → ℤ,
      iterSumOrSupLocal (fun i ↦ α i && s i) (fun i ↦ dyadicBlock L (k i)) g ≤ M) :
    iterMixedOp L α s A g ≤ (2 : ℝ) ^ d * M := by
  rcases iterMixedOp_le_sum_local hL d α s A hA_sub hA_ne hA_blk with ⟨ι, inst, K, hcard, hle⟩
  calc iterMixedOp L α s A g
    _ ≤ ∑ τ : ι, iterSumOrSupLocal (fun i ↦ α i && s i)
          (fun i ↦ dyadicBlock L (K τ i)) g := hle g
    _ ≤ ∑ _τ : ι, M := Finset.sum_le_sum fun τ _ ↦ hg_bound (K τ)
    _ = (Fintype.card ι : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ d * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        exact_mod_cast hcard

/-- Local-to-total variation comparison (`lp37.tex` Lemma `y31`): for $L \ge 1$ and any
$2L$-periodic symbol $a$, `dyadicVar d L a ≤ 4 ^ d * dyadicLocalVar d L a`. -/
theorem dyadicVar_le_four_pow_mul_localVar {d L : ℕ} (hL : 1 ≤ L)
    {a : (Fin d → ℤ) → ℂ} (ha : IsPeriodic2L L a) :
    dyadicVar d L a ≤ (4 : ℝ) ^ d * dyadicLocalVar d L a := by
  have hne := activeDyadicTuples_nonempty d hL
  rw [dyadicVar_def, dite_eq_left_of_eq_true (eq_true hne)]
  refine Finset.sup'_le hne _ fun k hk ↦ ?_
  rw [dyadicBlockVar_def]
  refine Finset.sup'_le _ _ fun α _ ↦ ?_
  have hAne : ∀ i : Fin d, (dyadicBlock L (k i)).Nonempty := fun i ↦
    (mem_activeDyadicIndices_iff L (k i)).mp ((mem_activeDyadicTuples_iff d L k).mp hk i)
  have h1 := iterSumOrSup_le_sum_iterMixedOp hL a ha α (fun i ↦ dyadicBlock L (k i)) hAne
  have h2 : ∑ s : Fin d → Bool, iterMixedOp L α s (fun i ↦ dyadicBlock L (k i))
      (fun ν ↦ ‖mixedFwdDiff (fun i ↦ α i && s i) a ν‖) ≤
      ∑ _s : Fin d → Bool, (2 : ℝ) ^ d * dyadicLocalVar d L a := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    refine iterMixedOp_le_two_pow_mul hL α s (fun i ↦ dyadicBlock L (k i))
      (fun i ↦ dyadicBlock_subset_symmInterval L (k i)) hAne (fun i ↦ ⟨k i, rfl⟩)
      (dyadicLocalVar d L a) (dyadicLocalVar_nonneg d L a) _ fun k' ↦ ?_
    exact (Finset.le_sup' (f := fun β ↦ iterSumOrSupLocal β (fun i ↦ dyadicBlock L (k' i))
      (fun ν ↦ ‖mixedFwdDiff β a ν‖)) (Finset.mem_univ (fun i ↦ α i && s i))).trans
      (dyadicBlockLocalVar_le_dyadicLocalVar d L a k')
  refine h1.trans (h2.trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  congr 1
  have h4 : ((2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ d = (4 : ℝ) ^ d := by
    push_cast; rw [← mul_pow]; norm_num
  exact h4

end DyadicVariation

end ZMod
