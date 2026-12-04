module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Multi-Indices, Graded Reverse-Lexicographic Order, and Charted Jets

This module develops the multi-index combinatorics and coordinate-chart jet spaces over a
nontrivially normed field `𝕜`:

1. **Symmetric and jet multi-indices (`SymMultiIndex`, `JetMultiIndex`)**: multi-indices
   `α : Fin n → ℕ` of fixed weight `∑ i, α i = h` or bounded weight `∑ i, α i ≤ h`, exact
   binomial cardinalities `Nat.choose (n + h - 1) h` and `Nat.choose (n + h) h`, the step
   increment `SymMultiIndex.ad`, and the graded reverse-lexicographic order (`grrevlexEquiv`).
2. **Charted higher-order jets (`ChartJet`, `chartJetOfSection`)**: the vector space of jets of
   order `h`, truncation `ChartJet.trunc`, top-order symbol inclusions `ChartJet.ofSymbol` and
   `ChartJet.ofTopSymbol`, exact sequence `0 → S^h → J^h → J^{h-1} → 0`, first-jet embedding
   `ChartJet.toFirstJet`, Schwarz derivative compatibility for `C^{h+1}` sections, and analytic
   germ uniqueness over `[NontriviallyNormedField 𝕜]`.

## Main declarations

* `DifferentialOperator.SymMultiIndex`, `DifferentialOperator.JetMultiIndex`,
  `DifferentialOperator.card_symMultiIndex`, `DifferentialOperator.card_jetMultiIndex`,
  `DifferentialOperator.grrevlexEquiv`.
* `DifferentialOperator.ChartJet`, `DifferentialOperator.ChartJet.trunc`,
  `DifferentialOperator.ChartJet.ofSymbol`, `DifferentialOperator.ChartJet.ofTopSymbol`,
  `DifferentialOperator.ChartJet.toFirstJet`, `DifferentialOperator.iteratedPartialDeriv`,
  `DifferentialOperator.chartJetOfSection`,
  `DifferentialOperator.eqOn_zero_of_analyticAt_of_forall_chartJet_eq_zero`.
-/
@[expose] public section

noncomputable section

open Filter Module Set Topology
open scoped ContDiff BigOperators

namespace DifferentialOperator

/-! ### Symmetric multi-indices and graded reverse-lexicographic order -/

/-- A multi-index `α : Fin n → ℕ` of total weight `h`. -/
@[ext]
structure SymMultiIndex (n h : ℕ) where
  /-- Component exponents. -/
  val : Fin n → ℕ
  /-- Total degree condition `∑ i, val i = h`. -/
  sum_eq : ∑ i, val i = h

namespace SymMultiIndex

instance instCoeFun (n h : ℕ) : CoeFun (SymMultiIndex n h) (fun _ ↦ Fin n → ℕ) where
  coe := SymMultiIndex.val

@[simp]
theorem coe_mk {n h : ℕ} (val : Fin n → ℕ) (sum_eq : ∑ i, val i = h) :
    ((⟨val, sum_eq⟩ : SymMultiIndex n h) : Fin n → ℕ) = val :=
  rfl

/-- Every coordinate of a weight-`h` multi-index is at most `h`. -/
theorem apply_le {n h : ℕ} (α : SymMultiIndex n h) (i : Fin n) : α i ≤ h := by
  calc
    α i ≤ ∑ j : Fin n, α j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = h := α.sum_eq

/-- Coordinate-bound embedding into `Fin n → Fin (h + 1)`. -/
def toFinTuple {n h : ℕ} (α : SymMultiIndex n h) : Fin n → Fin (h + 1) :=
  fun i ↦ ⟨α i, Nat.lt_succ_of_le (α.apply_le i)⟩

theorem toFinTuple_injective (n h : ℕ) :
    Function.Injective (toFinTuple (n := n) (h := h)) := by
  intro α β hEq
  ext i
  exact congrArg Fin.val (congrFun hEq i)

instance instFintype (n h : ℕ) : Fintype (SymMultiIndex n h) :=
  Fintype.ofInjective (toFinTuple (n := n) (h := h)) (toFinTuple_injective n h)

/-- The unique multi-index of weight `0`. -/
def zero (n : ℕ) : SymMultiIndex n 0 where
  val := 0
  sum_eq := by simp

@[simp]
theorem zero_apply (n : ℕ) (i : Fin n) : zero n i = 0 :=
  rfl

instance instUniqueZero (n : ℕ) : Unique (SymMultiIndex n 0) where
  default := zero n
  uniq α := by
    ext i
    exact Nat.eq_zero_of_le_zero (α.apply_le i)

/-- The `i`-th unit multi-index of weight `1`. -/
def single {n : ℕ} (i : Fin n) : SymMultiIndex n 1 where
  val := (Pi.single i 1 : Fin n → ℕ)
  sum_eq := by simp

@[simp]
theorem single_apply {n : ℕ} (i j : Fin n) : single i j = (Pi.single i 1 : Fin n → ℕ) j :=
  rfl

/-- Increment the `i`-th exponent of `α` by `1`. -/
def ad {n h : ℕ} (i : Fin n) (α : SymMultiIndex n h) : SymMultiIndex n (h + 1) where
  val := α.val + (Pi.single i 1 : Fin n → ℕ)
  sum_eq := by
    simp [Pi.add_apply, Finset.sum_add_distrib, α.sum_eq]

@[simp]
theorem ad_apply {n h : ℕ} (i : Fin n) (α : SymMultiIndex n h) (j : Fin n) :
    α.ad i j = α j + (Pi.single i 1 : Fin n → ℕ) j :=
  rfl

/-- Componentwise sum of multi-indices of weights `h₁` and `h₂`. -/
def add {n h₁ h₂ : ℕ} (α : SymMultiIndex n h₁) (β : SymMultiIndex n h₂) :
    SymMultiIndex n (h₁ + h₂) where
  val := α.val + β.val
  sum_eq := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, α.sum_eq, β.sum_eq]

@[simp]
theorem add_apply {n h₁ h₂ : ℕ} (α : SymMultiIndex n h₁) (β : SymMultiIndex n h₂) (j : Fin n) :
    (α.add β) j = α j + β j :=
  rfl

/-- Cast a multi-index along an equality of weights. -/
def cast {n h₁ h₂ : ℕ} (hh : h₁ = h₂) (α : SymMultiIndex n h₁) : SymMultiIndex n h₂ where
  val := α.val
  sum_eq := hh ▸ α.sum_eq

@[simp]
theorem cast_apply {n h₁ h₂ : ℕ} (hh : h₁ = h₂) (α : SymMultiIndex n h₁) (j : Fin n) :
    α.cast hh j = α j :=
  rfl

@[simp]
theorem cast_rfl {n h : ℕ} (α : SymMultiIndex n h) : α.cast rfl = α := by
  ext j
  rfl

theorem ad_add {n h₁ h₂ : ℕ} (i : Fin n) (α : SymMultiIndex n h₁) (β : SymMultiIndex n h₂) :
    (α.ad i).add β = ((α.add β).ad i).cast (by omega) := by
  ext j
  simp [add_right_comm]

theorem add_ad {n h₁ h₂ : ℕ} (α : SymMultiIndex n h₁) (i : Fin n) (β : SymMultiIndex n h₂) :
    α.add (β.ad i) = ((α.add β).ad i).cast (by omega) := by
  ext j
  simp [add_assoc]

/-- Every multi-index of positive weight `h + 1` arises by incrementing some coordinate of a
weight-`h` multi-index. -/
theorem exists_ad {n h : ℕ} (γ : SymMultiIndex n (h + 1)) :
    ∃ (i : Fin n) (α : SymMultiIndex n h), α.ad i = γ := by
  have hpos : 0 < ∑ i : Fin n, γ i := by
    rw [γ.sum_eq]
    exact Nat.succ_pos h
  have hne : ∃ i : Fin n, γ i ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hpos
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, ⟨fun j ↦ if j = i then γ j - 1 else γ j, ?_⟩, ?_⟩
  · have hsum1 :
        ∑ j : Fin n, (if j = i then γ j - 1 else γ j) =
          (γ i - 1) + ∑ j ∈ Finset.univ.erase i, γ j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1]
    have hsum2 : ∑ j : Fin n, γ j = γ i + ∑ j ∈ Finset.univ.erase i, γ j := by
      rw [← Finset.add_sum_erase _ (fun j ↦ γ j) (Finset.mem_univ i)]
    have hγ := γ.sum_eq
    omega
  · ext j
    by_cases hji : j = i
    · subst hji
      simp only [ad_apply, ↓reduceIte, Pi.single_eq_same]
      omega
    · simp [ad_apply, hji]

/-- Canonical decomposition of a positive-weight multi-index into `(i, α)` with `α.ad i = γ`. -/
def splitAd {n h : ℕ} (γ : SymMultiIndex n (h + 1)) : Fin n × SymMultiIndex n h :=
  ⟨(exists_ad γ).choose, (exists_ad γ).choose_spec.choose⟩

theorem splitAd_spec {n h : ℕ} (γ : SymMultiIndex n (h + 1)) :
    (splitAd γ).2.ad (splitAd γ).1 = γ :=
  (exists_ad γ).choose_spec.choose_spec

/-- Pascal decomposition
`SymMultiIndex (n + 1) (h + 1) ≃ SymMultiIndex n (h + 1) ⊕ SymMultiIndex (n + 1) h`. -/
def succEquivSum (n h : ℕ) :
    SymMultiIndex (n + 1) (h + 1) ≃ SymMultiIndex n (h + 1) ⊕ SymMultiIndex (n + 1) h where
  toFun γ :=
    if h0 : γ 0 = 0 then
      Sum.inl ⟨Fin.tail γ.val, by
        have hs := γ.sum_eq
        rw [Fin.sum_univ_succ, h0, zero_add] at hs
        exact hs⟩
    else
      Sum.inr ⟨Function.update γ.val 0 (γ 0 - 1), by
        have hs := γ.sum_eq
        rw [Fin.sum_univ_succ] at hs
        rw [Fin.sum_univ_succ]
        simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
          Function.update_of_ne]
        omega⟩
  invFun
    | Sum.inl α => ⟨Fin.cons 0 α.val, by simp [Fin.sum_univ_succ, α.sum_eq]⟩
    | Sum.inr β => β.ad 0
  left_inv γ := by
    by_cases h0 : γ 0 = 0
    · simp only [h0, ↓reduceDIte]
      ext j
      refine Fin.cases ?_ ?_ j
      · simpa using h0.symm
      · intro i
        simp [Fin.tail]
    · simp only [h0, ↓reduceDIte]
      ext j
      refine Fin.cases ?_ ?_ j
      · simp only [SymMultiIndex.ad_apply, Function.update_self, Pi.single_eq_same]
        omega
      · intro i
        simp [SymMultiIndex.ad_apply, Fin.succ_ne_zero]
  right_inv x := by
    rcases x with α | β
    · simp only [Fin.cons_zero, ↓reduceDIte, Sum.inl.injEq]
      ext i
      rfl
    · have hne : (β.ad 0) 0 ≠ 0 := by simp [SymMultiIndex.ad_apply]
      simp only [hne, ↓reduceDIte, Sum.inr.injEq]
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [SymMultiIndex.ad_apply]
      · intro i
        simp [SymMultiIndex.ad_apply, Fin.succ_ne_zero]

end SymMultiIndex

/-- The number of multi-indices of weight `h` in `n` variables is `Nat.choose (n + h - 1) h`. -/
theorem card_symMultiIndex : ∀ n h : ℕ, Fintype.card (SymMultiIndex n h) = Nat.choose (n + h - 1) h
  | 0, 0 => by simp
  | 0, h + 1 => by
    have hempty : IsEmpty (SymMultiIndex 0 (h + 1)) := ⟨fun α ↦ by
      have hs := α.sum_eq
      simp at hs⟩
    have h0 : Fintype.card (SymMultiIndex 0 (h + 1)) = 0 := Fintype.card_eq_zero_iff.mpr hempty
    rw [h0]
    simp
  | n + 1, 0 => by simp
  | n + 1, h + 1 => by
    rw [Fintype.card_congr (SymMultiIndex.succEquivSum n h), Fintype.card_sum,
      card_symMultiIndex n (h + 1), card_symMultiIndex (n + 1) h]
    rw [show n + (h + 1) - 1 = n + h by omega,
      show n + 1 + h - 1 = n + h by omega,
      show n + 1 + (h + 1) - 1 = (n + h) + 1 by omega,
      Nat.choose_succ_succ, Nat.add_comm]

/-- A multi-index of total weight at most `h`, packaged by its degree `ℓ ≤ h` and weight-`ℓ`
multi-index. -/
abbrev JetMultiIndex (n h : ℕ) :=
  Σ ℓ : Fin (h + 1), SymMultiIndex n ℓ

/-- For `1 ≤ n`, the number of multi-indices in `n` variables of total weight at most `h` is
`Nat.choose (n + h) h`. -/
theorem card_jetMultiIndex {n : ℕ} (_hn : 1 ≤ n) (h : ℕ) :
    Fintype.card (JetMultiIndex n h) = Nat.choose (n + h) h := by
  rw [Fintype.card_sigma]
  have hsum : ∀ m : ℕ, ∑ ℓ ∈ Finset.range (m + 1), Nat.choose (n + ℓ - 1) ℓ =
      Nat.choose (n + m) m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      rw [show n + (m + 1) - 1 = n + m by omega,
        show n + (m + 1) = (n + m) + 1 by omega,
        Nat.choose_succ_succ]
  simpa [Fin.sum_univ_eq_sum_range (fun ℓ ↦ Nat.choose (n + ℓ - 1) ℓ), card_symMultiIndex] using
    hsum h

/-- Graded reverse-lexicographic strict order on `SymMultiIndex n ℓ`: `α < β` iff at the highest
index `i` where `α i ≠ β i`, we have `α i < β i`. -/
def SymMultiIndex.grrevlexLT {n ℓ : ℕ} (α β : SymMultiIndex n ℓ) : Prop :=
  ∃ i : Fin n, α i < β i ∧ ∀ j : Fin n, i < j → α j = β j

instance SymMultiIndex.instLinearOrder (n ℓ : ℕ) : LinearOrder (SymMultiIndex n ℓ) where
  lt := SymMultiIndex.grrevlexLT
  le α β := α = β ∨ SymMultiIndex.grrevlexLT α β
  le_refl α := Or.inl rfl
  le_trans α β γ h1 h2 := by
    rcases h1 with rfl | ⟨i₁, hi₁, htail₁⟩
    · exact h2
    · rcases h2 with rfl | ⟨i₂, hi₂, htail₂⟩
      · exact Or.inr ⟨i₁, hi₁, htail₁⟩
      · refine Or.inr ?_
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · refine ⟨i₂, ?_, fun j hj ↦ (htail₁ j (hlt.trans hj)).trans (htail₂ j hj)⟩
          rw [htail₁ i₂ hlt]
          exact hi₂
        · exact ⟨i₁, hi₁.trans hi₂, fun j hj ↦ (htail₁ j hj).trans (htail₂ j hj)⟩
        · refine ⟨i₁, ?_, fun j hj ↦ (htail₁ j hj).trans (htail₂ j (hgt.trans hj))⟩
          rw [← htail₂ i₁ hgt]
          exact hi₁
  lt_iff_le_not_ge α β := by
    constructor
    · rintro ⟨i, hi, htail⟩
      refine ⟨Or.inr ⟨i, hi, htail⟩, ?_⟩
      rintro (rfl | ⟨i', hi', htail'⟩)
      · omega
      · rcases lt_trichotomy i i' with hlt | rfl | hgt
        · have := htail i' hlt
          omega
        · omega
        · have := htail' i hgt
          omega
    · rintro ⟨rfl | hlt, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact hlt
  le_antisymm α β h1 h2 := by
    rcases h1 with rfl | ⟨i₁, hi₁, htail₁⟩
    · rfl
    · rcases h2 with rfl | ⟨i₂, hi₂, htail₂⟩
      · rfl
      · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · have := htail₁ i₂ hlt; omega
        · omega
        · have := htail₂ i₁ hgt; omega
  le_total α β := by
    by_cases heq : α = β
    · exact Or.inl (Or.inl heq)
    · have hne : ∃ i : Fin n, α i ≠ β i := by
        by_contra hall
        push Not at hall
        exact heq (SymMultiIndex.ext (funext hall))
      let S := Finset.univ.filter (fun i : Fin n ↦ α i ≠ β i)
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let m := S.max' hSne
      have hm_mem : m ∈ S := Finset.max'_mem S hSne
      have hm_ne : α m ≠ β m := (Finset.mem_filter.mp hm_mem).2
      have htail : ∀ j : Fin n, m < j → α j = β j := by
        intro j hj
        by_contra hjne
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
        exact not_lt_of_ge (Finset.le_max' S j hjS) hj
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · exact Or.inl (Or.inr ⟨m, hlt, htail⟩)
      · exact Or.inr (Or.inr ⟨m, hgt, fun j hj ↦ (htail j hj).symm⟩)
  toDecidableLE := Classical.decRel _

/-- Graded reverse-lexicographic linear order on `JetMultiIndex n h`: ordered first by degree `ℓ`,
then by `SymMultiIndex.grrevlexLT`. -/
instance JetMultiIndex.instLinearOrder (n h : ℕ) : LinearOrder (JetMultiIndex n h) where
  lt := Sigma.Lex (· < ·) (fun _ ↦ SymMultiIndex.grrevlexLT)
  le a b := a = b ∨ Sigma.Lex (· < ·) (fun _ ↦ SymMultiIndex.grrevlexLT) a b
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · refine Or.inr ?_
        cases h1 with
        | left _ _ hlt1 =>
          cases h2 with
          | left _ _ hlt2 => exact Sigma.Lex.left _ _ (hlt1.trans hlt2)
          | right _ _ => exact Sigma.Lex.left _ _ hlt1
        | right a₁ a₂ hlt1 =>
          cases h2 with
          | left _ _ hlt2 => exact Sigma.Lex.left _ _ hlt2
          | right _ a₃ hlt2 =>
            change SymMultiIndex.grrevlexLT a₁ a₂ at hlt1
            change SymMultiIndex.grrevlexLT a₂ a₃ at hlt2
            exact Sigma.Lex.right (r := (· < ·)) (s := fun _ ↦ SymMultiIndex.grrevlexLT)
              a₁ a₃ (lt_trans (α := SymMultiIndex n _) hlt1 hlt2)
  lt_iff_le_not_ge a b := by
    constructor
    · intro hlt
      refine ⟨Or.inr hlt, ?_⟩
      rintro (rfl | hgt)
      · cases hlt with
        | left _ _ h1 => exact lt_irrefl _ h1
        | right _ _ h1 => exact lt_irrefl (α := SymMultiIndex n _) _ h1
      · cases hlt with
        | left _ _ h1 =>
          cases hgt with
          | left _ _ h2 => exact lt_asymm h1 h2
          | right _ _ _ => exact lt_irrefl _ h1
        | right _ _ h1 =>
          cases hgt with
          | left _ _ h2 => exact lt_irrefl _ h2
          | right _ _ h2 => exact lt_asymm (α := SymMultiIndex n _) h1 h2
    · rintro ⟨rfl | hlt, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact hlt
  le_antisymm a b h1 h2 := by
    rcases h1 with rfl | h1
    · rfl
    · rcases h2 with rfl | h2
      · rfl
      · exfalso
        cases h1 with
        | left _ _ hlt1 =>
          cases h2 with
          | left _ _ hlt2 => exact lt_asymm hlt1 hlt2
          | right _ _ _ => exact lt_irrefl _ hlt1
        | right _ _ h1 =>
          cases h2 with
          | left _ _ h2 => exact lt_irrefl _ h2
          | right _ _ h2 => exact lt_asymm (α := SymMultiIndex n _) h1 h2
  le_total a b := by
    rcases a with ⟨ℓ₁, α₁⟩
    rcases b with ⟨ℓ₂, α₂⟩
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
    · exact Or.inl (Or.inr (Sigma.Lex.left _ _ hlt))
    · rcases lt_trichotomy α₁ α₂ with hα | rfl | hα
      · exact Or.inl (Or.inr (Sigma.Lex.right (r := (· < ·))
          (s := fun _ ↦ SymMultiIndex.grrevlexLT) α₁ α₂ hα))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr (Sigma.Lex.right (r := (· < ·))
          (s := fun _ ↦ SymMultiIndex.grrevlexLT) α₂ α₁ hα))
    · exact Or.inr (Or.inr (Sigma.Lex.left _ _ hgt))
  toDecidableLE := Classical.decRel _

/-- The canonical graded reverse-lexicographic enumeration
`Fin (Nat.choose (n + h) h) ≃o JetMultiIndex n h` (Lehmann's bijection `LL`). -/
def grrevlexEquiv {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    Fin (Nat.choose (n + h) h) ≃o JetMultiIndex n h :=
  Fintype.orderIsoFinOfCardEq (JetMultiIndex n h) (card_jetMultiIndex hn h)

/-- Degree monotonicity of `grrevlexEquiv`: if `t₁ ≤ t₂`, then `|LL(t₁)| ≤ |LL(t₂)|`. -/
theorem grrevlexEquiv_fst_mono {n : ℕ} (hn : 1 ≤ n) (h : ℕ)
    {t₁ t₂ : Fin (Nat.choose (n + h) h)} (ht : t₁ ≤ t₂) :
    (grrevlexEquiv hn h t₁).1 ≤ (grrevlexEquiv hn h t₂).1 := by
  have hlex : grrevlexEquiv hn h t₁ ≤ grrevlexEquiv hn h t₂ :=
    (grrevlexEquiv hn h).monotone ht
  rcases le_iff_eq_or_lt.mp hlex with heq | hlt
  · exact le_of_eq (congrArg Sigma.fst heq)
  · change Sigma.Lex (· < ·) (fun _ ↦ SymMultiIndex.grrevlexLT)
      (grrevlexEquiv hn h t₁) (grrevlexEquiv hn h t₂) at hlt
    generalize grrevlexEquiv hn h t₁ = a at hlt
    generalize grrevlexEquiv hn h t₂ = b at hlt
    cases hlt with
    | left _ _ h1 => exact h1.le
    | right _ _ _ => exact le_rfl

/-- `LL(0)` is the zero multi-index of weight `0`. -/
theorem grrevlexEquiv_zero {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    grrevlexEquiv hn h ⟨0, Nat.choose_pos (Nat.le_add_left h n)⟩ =
      ⟨0, SymMultiIndex.zero n⟩ := by
  have hmin : ∀ x : JetMultiIndex n h, (⟨0, SymMultiIndex.zero n⟩ : JetMultiIndex n h) ≤ x := by
    rintro ⟨ℓ, α⟩
    rcases eq_or_ne ℓ 0 with rfl | hne
    · have hα : α = SymMultiIndex.zero n := by
        ext i
        exact Nat.eq_zero_of_le_zero (α.apply_le i)
      rw [hα]
    · exact Or.inr (Sigma.Lex.left _ _ (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)))
  have hle := hmin (grrevlexEquiv hn h ⟨0, Nat.choose_pos (Nat.le_add_left h n)⟩)
  have hge : grrevlexEquiv hn h ⟨0, Nat.choose_pos (Nat.le_add_left h n)⟩ ≤
      ⟨0, SymMultiIndex.zero n⟩ := by
    have h0 :
        ⟨0, Nat.choose_pos (Nat.le_add_left h n)⟩ ≤
          (grrevlexEquiv hn h).symm ⟨0, SymMultiIndex.zero n⟩ :=
      Nat.zero_le _
    simpa using (grrevlexEquiv hn h).monotone h0
  exact le_antisymm hge hle

/-! ### Iterated coordinate partial derivatives and charted higher-order jets -/

section ChartCalculus

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Directional partial derivative along the `i`-th basis vector `b i`. -/
def partialDeriv {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) (s : E → F) (z : E) : F :=
  fderiv 𝕜 s z (b i)

/-- Defining formula for `partialDeriv`. -/
theorem partialDeriv_def {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) (s : E → F) (z : E) :
    partialDeriv b i s z = fderiv 𝕜 s z (b i) :=
  rfl

/-- Local congruence for `partialDeriv` on functions agreeing near `z`. -/
theorem partialDeriv_congr_of_eventuallyEq {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n)
    {s₁ s₂ : E → F} {z : E} (h : s₁ =ᶠ[𝓝 z] s₂) :
    partialDeriv b i s₁ z = partialDeriv b i s₂ z := by
  simp only [partialDeriv_def]
  rw [h.fderiv_eq]

theorem partialDeriv_add {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) {s₁ s₂ : E → F} {z : E}
    (hs₁ : DifferentiableAt 𝕜 s₁ z) (hs₂ : DifferentiableAt 𝕜 s₂ z) :
    partialDeriv b i (s₁ + s₂) z = partialDeriv b i s₁ z + partialDeriv b i s₂ z := by
  simp [partialDeriv, fderiv_add hs₁ hs₂]

theorem partialDeriv_smul_const {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) (c : 𝕜)
    {s : E → F} {z : E} (hs : DifferentiableAt 𝕜 s z) :
    partialDeriv b i (c • s) z = c • partialDeriv b i s z := by
  simp [partialDeriv, fderiv_const_smul hs c]

theorem partialDeriv_smul {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) {a : E → 𝕜} {s : E → F}
    {z : E} (ha : DifferentiableAt 𝕜 a z) (hs : DifferentiableAt 𝕜 s z) :
    partialDeriv b i (fun y ↦ a y • s y) z =
      partialDeriv b i a z • s z + a z • partialDeriv b i s z := by
  change fderiv 𝕜 (a • s) z (b i) = _
  rw [fderiv_smul ha hs]
  simp [partialDeriv, add_comm]

theorem partialDeriv_comm {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i j : Fin n) {s : E → F} {z : E}
    (hs : ContDiffAt 𝕜 2 s z) :
    partialDeriv b i (partialDeriv b j s) z = partialDeriv b j (partialDeriv b i s) z := by
  have h1 : fderiv 𝕜 (fun y ↦ fderiv 𝕜 s y (b j)) z (b i) =
      fderiv 𝕜 (fderiv 𝕜 s) z (b i) (b j) := by
    have hd : DifferentiableAt 𝕜 (fderiv 𝕜 s) z :=
      (hs.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [fderiv_clm_apply hd (differentiableAt_const (b j))]
    simp
  have h2 : fderiv 𝕜 (fun y ↦ fderiv 𝕜 s y (b i)) z (b j) =
      fderiv 𝕜 (fderiv 𝕜 s) z (b j) (b i) := by
    have hd : DifferentiableAt 𝕜 (fderiv 𝕜 s) z :=
      (hs.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [fderiv_clm_apply hd (differentiableAt_const (b i))]
    simp
  unfold partialDeriv
  rw [h1, h2]
  exact hs.isSymmSndFDerivAt (by simp) (b i) (b j)

/-- Apply `partialDeriv b i` repeatedly `m` times. -/
def iterPartialDeriv1 {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) : ℕ → (E → F) → (E → F)
  | 0, s => s
  | m + 1, s => partialDeriv b i (iterPartialDeriv1 b i m s)

@[simp]
theorem iterPartialDeriv1_zero {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) (s : E → F) :
    iterPartialDeriv1 b i 0 s = s :=
  rfl

@[simp]
theorem iterPartialDeriv1_succ {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) (m : ℕ) (s : E → F) :
    iterPartialDeriv1 b i (m + 1) s = partialDeriv b i (iterPartialDeriv1 b i m s) :=
  rfl

private theorem iterPartialDeriv1_congr_of_eventuallyEq {n : ℕ} (b : Basis (Fin n) 𝕜 E)
    (i : Fin n) (r : ℕ) :
    ∀ {f g : E → F} {z : E}, f =ᶠ[𝓝 z] g →
      iterPartialDeriv1 b i r f z = iterPartialDeriv1 b i r g z := by
  induction r with
  | zero => intro f g z hfg; exact hfg.eq_of_nhds
  | succ r ihr =>
    intro f g z hfg
    rw [iterPartialDeriv1_succ, iterPartialDeriv1_succ]
    have hfg' : iterPartialDeriv1 b i r f =ᶠ[𝓝 z] iterPartialDeriv1 b i r g := by
      obtain ⟨U, hUV, hU_open, hzU⟩ := eventually_nhds_iff.mp hfg
      exact eventually_nhds_iff.mpr
        ⟨U, fun y hy ↦ ihr (eventually_nhds_iff.mpr ⟨U, hUV, hU_open, hy⟩), hU_open, hzU⟩
    exact partialDeriv_congr_of_eventuallyEq b i hfg'

theorem contDiffAt_partialDeriv {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) {r : WithTop ℕ∞}
    {s : E → F} {z : E} (hs : ContDiffAt 𝕜 (r + 1) s z) :
    ContDiffAt 𝕜 r (partialDeriv b i s) z :=
  (hs.fderiv_right le_rfl).clm_apply contDiffAt_const

theorem contDiffAt_iterPartialDeriv1 {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) (m : ℕ)
    {r : WithTop ℕ∞} {s : E → F} {z : E} (hs : ContDiffAt 𝕜 (r + m) s z) :
    ContDiffAt 𝕜 r (iterPartialDeriv1 b i m s) z := by
  induction m generalizing r with
  | zero => simpa using hs
  | succ m ih =>
    rw [iterPartialDeriv1_succ]
    refine contDiffAt_partialDeriv b i (ih ?_)
    simpa [add_assoc, add_left_comm, add_comm] using hs

theorem partialDeriv_iterPartialDeriv1_comm {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i j : Fin n)
    (m : ℕ) {s : E → F} {z : E} (hs : ContDiffAt 𝕜 (m + 2) s z) :
    partialDeriv b i (iterPartialDeriv1 b j m s) z =
      iterPartialDeriv1 b j m (partialDeriv b i s) z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [iterPartialDeriv1_succ, iterPartialDeriv1_succ]
    have hs_m : ContDiffAt 𝕜 ((m + 2 : ℕ) : WithTop ℕ∞) s z :=
      hs.of_le (by exact_mod_cast (show m + 2 ≤ m + 1 + 2 by omega))
    have hcont : ContDiffAt 𝕜 2 (iterPartialDeriv1 b j m s) z := by
      refine contDiffAt_iterPartialDeriv1 b j m ?_
      simpa [Nat.cast_add, add_comm] using hs_m
    rw [partialDeriv_comm b i j hcont]
    have hd : ∀ᶠ y in 𝓝 z, ContDiffAt 𝕜 ((m : WithTop ℕ∞) + 2) s y :=
      (hs_m.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))).mono fun y hy ↦ by
        simpa [Nat.cast_add] using hy
    have heq : partialDeriv b i (iterPartialDeriv1 b j m s) =ᶠ[𝓝 z]
        iterPartialDeriv1 b j m (partialDeriv b i s) :=
      hd.mono fun y hy ↦ ih hy
    simp only [partialDeriv]
    exact congrFun (congrArg DFunLike.coe heq.fderiv_eq) (b j)

/-- Iterated partial derivative `∂^α s` for a multi-index `α : SymMultiIndex n h`, computed by
applying `∂_0^{α_0} ⋯ ∂_{n-1}^{α_{n-1}}`. -/
def iteratedPartialDeriv {n h : ℕ} (b : Basis (Fin n) 𝕜 E) (α : SymMultiIndex n h)
    (s : E → F) (z : E) : F :=
  (Fin.foldl n (fun acc i ↦ iterPartialDeriv1 b i (α i) acc) s) z

theorem iteratedPartialDeriv_def {n h : ℕ} (b : Basis (Fin n) 𝕜 E) (α : SymMultiIndex n h)
    (s : E → F) (z : E) :
    iteratedPartialDeriv b α s z =
      (Fin.foldl n (fun acc i ↦ iterPartialDeriv1 b i (α i) acc) s) z :=
  rfl

/-- At the zero multi-index, `iteratedPartialDeriv` evaluates to `s z`. -/
@[simp]
theorem iteratedPartialDeriv_zero {n : ℕ} (b : Basis (Fin n) 𝕜 E) (s : E → F) (z : E) :
    iteratedPartialDeriv b (SymMultiIndex.zero n) s z = s z := by
  have hconst : ∀ m : ℕ, Fin.foldl m (fun acc (_ : Fin m) ↦ acc) s = s := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Fin.foldl_succ_last, ih]
  simp only [iteratedPartialDeriv, SymMultiIndex.zero_apply, iterPartialDeriv1_zero, hconst]

/-- Helper folding `iterPartialDeriv1` over the first `m` coordinates. -/
private def foldPartialDeriv {n : ℕ} (b : Basis (Fin n) 𝕜 E) (c : Fin n → ℕ) :
    (m : ℕ) → m ≤ n → (E → F) → (E → F)
  | 0, _, s => s
  | m + 1, hm, s =>
    iterPartialDeriv1 b ⟨m, hm⟩ (c ⟨m, hm⟩) (foldPartialDeriv b c m (Nat.le_of_succ_le hm) s)

private theorem foldPartialDeriv_eq_fin_foldl {n : ℕ} (b : Basis (Fin n) 𝕜 E) (c : Fin n → ℕ)
    (m : ℕ) (hm : m ≤ n) (s : E → F) :
    foldPartialDeriv b c m hm s =
      Fin.foldl m (fun acc i ↦ iterPartialDeriv1 b ⟨i, Nat.lt_of_lt_of_le i.2 hm⟩
        (c ⟨i, Nat.lt_of_lt_of_le i.2 hm⟩) acc) s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldPartialDeriv, ih (Nat.le_of_succ_le hm), Fin.foldl_succ_last]
    rfl

private theorem contDiffAt_foldPartialDeriv {n : ℕ} (b : Basis (Fin n) 𝕜 E) (c : Fin n → ℕ)
    (m : ℕ) (hm : m ≤ n) {r : WithTop ℕ∞} {s : E → F} {z : E}
    (hs : ContDiffAt 𝕜 (r + (∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm⟩ : ℕ)) s z) :
    ContDiffAt 𝕜 r (foldPartialDeriv b c m hm s) z := by
  induction m generalizing r with
  | zero => simpa [foldPartialDeriv] using hs
  | succ m ih =>
    rw [foldPartialDeriv]
    refine contDiffAt_iterPartialDeriv1 b ⟨m, hm⟩ (c ⟨m, hm⟩) (ih (Nat.le_of_succ_le hm) ?_)
    have hsum :
        (∑ j : Fin (m + 1), c ⟨j, Nat.lt_of_lt_of_le j.2 hm⟩) =
          (∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩) + c ⟨m, hm⟩ := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum, Nat.cast_add] at hs
    simpa [add_assoc, add_left_comm, add_comm] using hs

theorem contDiffAt_iteratedPartialDeriv {n h : ℕ} (b : Basis (Fin n) 𝕜 E)
    (α : SymMultiIndex n h) {r : WithTop ℕ∞} {s : E → F} {z : E}
    (hs : ContDiffAt 𝕜 (r + h) s z) :
    ContDiffAt 𝕜 r (iteratedPartialDeriv b α s) z := by
  have heq : iteratedPartialDeriv b α s = foldPartialDeriv b α.val n le_rfl s := by
    funext y
    rw [iteratedPartialDeriv, foldPartialDeriv_eq_fin_foldl]
  rw [heq]
  refine contDiffAt_foldPartialDeriv b α.val n le_rfl ?_
  simpa [α.sum_eq] using hs

private theorem partialDeriv_foldPartialDeriv {n : ℕ} (b : Basis (Fin n) 𝕜 E) (c : Fin n → ℕ)
    (i : Fin n) (m : ℕ) (hm : m ≤ n) (hi : (i : ℕ) < m) {s : E → F} {z : E}
    (hs : ContDiffAt 𝕜 ((∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm⟩ : ℕ) + 2) s z) :
    partialDeriv b i (foldPartialDeriv b c m hm s) z =
      foldPartialDeriv b (c + Pi.single i 1) m hm s z := by
  induction m generalizing z with
  | zero => omega
  | succ m ih =>
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    have hsum :
        (∑ j : Fin (m + 1), c ⟨j, Nat.lt_of_lt_of_le j.2 hm⟩) =
          (∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩) + c ⟨m, hm⟩ := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hinner : ContDiffAt 𝕜 (c ⟨m, hm⟩ + 2) (foldPartialDeriv b c m hm' s) z := by
      refine contDiffAt_foldPartialDeriv b c m hm' ?_
      rw [hsum, Nat.cast_add] at hs
      simpa [add_assoc, add_left_comm, add_comm] using hs
    rw [foldPartialDeriv, foldPartialDeriv]
    by_cases hmi : (⟨m, hm⟩ : Fin n) = i
    · subst hmi
      simp only [Pi.add_apply, Pi.single_eq_same, iterPartialDeriv1_succ]
      have hne : ∀ j : Fin m, (⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩ : Fin n) ≠ ⟨m, hm⟩ := by
        intro j hj
        have : (j : ℕ) = m := congrArg Fin.val hj
        omega
      have hcongr :
          foldPartialDeriv b (c + Pi.single ⟨m, hm⟩ 1) m hm' s =
            foldPartialDeriv b c m hm' s := by
        rw [foldPartialDeriv_eq_fin_foldl, foldPartialDeriv_eq_fin_foldl]
        congr 1
        funext acc j
        simp [Pi.single_eq_of_ne (hne j)]
      rw [hcongr]
    · have him : (i : ℕ) < m := by
        have hne_val : m ≠ (i : ℕ) := fun h ↦ hmi (Fin.ext h)
        omega
      simp only [Pi.add_apply, Pi.single_eq_of_ne hmi, add_zero]
      rw [partialDeriv_iterPartialDeriv1_comm b i ⟨m, hm⟩ (c ⟨m, hm⟩) hinner]
      have hd : ∀ᶠ y in 𝓝 z,
          ContDiffAt 𝕜 (((∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩ : ℕ) : WithTop ℕ∞) + 2)
            s y := by
        have hs' :
            ContDiffAt 𝕜 (((∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩ : ℕ) + 2 +
              c ⟨m, hm⟩ : ℕ) : WithTop ℕ∞) s z := by
          rw [hsum] at hs
          simpa [Nat.cast_add, add_assoc, add_left_comm, add_comm] using hs
        refine (hs'.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))).mono fun y hy ↦ ?_
        have hy' : ContDiffAt 𝕜
            (((∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩ : ℕ) + 2 : ℕ) : WithTop ℕ∞) s y :=
          hy.of_le (by exact_mod_cast (show (∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩) + 2 ≤
            (∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩) + 2 + c ⟨m, hm⟩ by omega))
        simpa [Nat.cast_add] using hy'
      have heq : partialDeriv b i (foldPartialDeriv b c m hm' s) =ᶠ[𝓝 z]
          foldPartialDeriv b (c + Pi.single i 1) m hm' s :=
        hd.mono fun y hy ↦ ih hm' him hy
      exact iterPartialDeriv1_congr_of_eventuallyEq b ⟨m, hm⟩ (c ⟨m, hm⟩) heq

/-- Incrementing `α` at coordinate `i` differentiates `iteratedPartialDeriv b α s` along `b i`. -/
theorem partialDeriv_iteratedPartialDeriv {n h : ℕ} (b : Basis (Fin n) 𝕜 E)
    (i : Fin n) (α : SymMultiIndex n h) {s : E → F} {z : E}
    (hs : ContDiffAt 𝕜 (h + 2) s z) :
    partialDeriv b i (iteratedPartialDeriv b α s) z =
      iteratedPartialDeriv b (α.ad i) s z := by
  have heq1 : iteratedPartialDeriv b α s = foldPartialDeriv b α.val n le_rfl s := by
    funext y
    rw [iteratedPartialDeriv, foldPartialDeriv_eq_fin_foldl]
  have heq2 : iteratedPartialDeriv b (α.ad i) s =
      foldPartialDeriv b (α.val + Pi.single i 1) n le_rfl s := by
    funext y
    rw [iteratedPartialDeriv, foldPartialDeriv_eq_fin_foldl]
    rfl
  rw [heq1, heq2]
  refine partialDeriv_foldPartialDeriv b α.val i n le_rfl i.2 ?_
  simpa [α.sum_eq] using hs

private theorem foldPartialDeriv_partialDeriv_comm {n : ℕ} (b : Basis (Fin n) 𝕜 E)
    (c : Fin n → ℕ) (i : Fin n) (m : ℕ) (hm : m ≤ n) {s : E → F} {z : E}
    (hs : ContDiffAt 𝕜 ((∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm⟩ : ℕ) + 2) s z) :
    foldPartialDeriv b c m hm (partialDeriv b i s) z =
      partialDeriv b i (foldPartialDeriv b c m hm s) z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    have hsum :
        (∑ j : Fin (m + 1), c ⟨j, Nat.lt_of_lt_of_le j.2 hm⟩) =
          (∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩) + c ⟨m, hm⟩ := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hinner : ContDiffAt 𝕜 (c ⟨m, hm⟩ + 2) (foldPartialDeriv b c m hm' s) z := by
      refine contDiffAt_foldPartialDeriv b c m hm' ?_
      rw [hsum, Nat.cast_add] at hs
      simpa [add_assoc, add_left_comm, add_comm] using hs
    have hd : ∀ᶠ y in 𝓝 z,
        ContDiffAt 𝕜 (((∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩ : ℕ) : WithTop ℕ∞) + 2)
          s y := by
      have hs' :
          ContDiffAt 𝕜 (((∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩ : ℕ) + 2 +
            c ⟨m, hm⟩ : ℕ) : WithTop ℕ∞) s z := by
        rw [hsum] at hs
        simpa [Nat.cast_add, add_assoc, add_left_comm, add_comm] using hs
      refine (hs'.eventually (WithTop.coe_inj.ne.mpr (ENat.natCast_ne_top _))).mono fun y hy ↦ ?_
      have hy' : ContDiffAt 𝕜
          (((∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩ : ℕ) + 2 : ℕ) : WithTop ℕ∞) s y :=
        hy.of_le (by exact_mod_cast (show (∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩) + 2 ≤
          (∑ j : Fin m, c ⟨j, Nat.lt_of_lt_of_le j.2 hm'⟩) + 2 + c ⟨m, hm⟩ by omega))
      simpa [Nat.cast_add] using hy'
    have heq : foldPartialDeriv b c m hm' (partialDeriv b i s) =ᶠ[𝓝 z]
        partialDeriv b i (foldPartialDeriv b c m hm' s) :=
      hd.mono fun y hy ↦ ih hm' hy
    rw [foldPartialDeriv, foldPartialDeriv,
      iterPartialDeriv1_congr_of_eventuallyEq b ⟨m, hm⟩ (c ⟨m, hm⟩) heq,
      ← partialDeriv_iterPartialDeriv1_comm b i ⟨m, hm⟩ (c ⟨m, hm⟩) hinner]

/-- For a `C^{h + 2}` function, `∂^α` and `∂_i` commute. -/
theorem iteratedPartialDeriv_partialDeriv_comm {n h : ℕ} (b : Basis (Fin n) 𝕜 E)
    (i : Fin n) (α : SymMultiIndex n h) {s : E → F} {z : E}
    (hs : ContDiffAt 𝕜 (h + 2) s z) :
    iteratedPartialDeriv b α (partialDeriv b i s) z =
      partialDeriv b i (iteratedPartialDeriv b α s) z := by
  have heq1 : iteratedPartialDeriv b α (partialDeriv b i s) =
      foldPartialDeriv b α.val n le_rfl (partialDeriv b i s) := by
    funext y
    rw [iteratedPartialDeriv, foldPartialDeriv_eq_fin_foldl]
  have heq2 : iteratedPartialDeriv b α s = foldPartialDeriv b α.val n le_rfl s := by
    funext y
    rw [iteratedPartialDeriv, foldPartialDeriv_eq_fin_foldl]
  rw [heq1, heq2]
  refine foldPartialDeriv_partialDeriv_comm b α.val i n le_rfl ?_
  simpa [α.sum_eq] using hs

/-- The vector space of charted `h`-jets in `n` variables with fiber `F`. -/
abbrev ChartJet (n : ℕ) (F : Type*) (h : ℕ) : Type _ :=
  ∀ ℓ : Fin (h + 1), SymMultiIndex n ℓ → F

namespace ChartJet

/-- Truncation `J^{h + 1} → J^h` forgetting the top-order derivatives. -/
def trunc {n h : ℕ} : ChartJet n F (h + 1) →ₗ[𝕜] ChartJet n F h where
  toFun J ℓ α := J ℓ.castSucc α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem trunc_apply {n h : ℕ} (J : ChartJet n F (h + 1)) (ℓ : Fin (h + 1))
    (α : SymMultiIndex n ℓ) :
    trunc (𝕜 := 𝕜) J ℓ α = J ℓ.castSucc α :=
  rfl

/-- Inclusion of top-order symbols `S^{h + 1} → J^{h + 1}` with vanishing lower-order jets. -/
def ofSymbol {n h : ℕ} : (SymMultiIndex n (h + 1) → F) →ₗ[𝕜] ChartJet n F (h + 1) where
  toFun ξ ℓ α :=
    if hℓ : (ℓ : ℕ) = h + 1 then
      ξ (α.cast hℓ)
    else
      0
  map_add' ξ₁ ξ₂ := by
    ext ℓ α
    by_cases hℓ : (ℓ : ℕ) = h + 1 <;> simp [hℓ]
  map_smul' c ξ := by
    ext ℓ α
    by_cases hℓ : (ℓ : ℕ) = h + 1 <;> simp [hℓ]

/-- General component evaluation of `ChartJet.ofSymbol`. -/
theorem ofSymbol_apply {n h : ℕ} (ξ : SymMultiIndex n (h + 1) → F)
    (ℓ : Fin (h + 2)) (α : SymMultiIndex n ℓ) :
    ofSymbol (𝕜 := 𝕜) ξ ℓ α =
      if hℓ : (ℓ : ℕ) = h + 1 then ξ (α.cast hℓ) else 0 :=
  rfl

@[simp]
theorem ofSymbol_apply_last {n h : ℕ} (ξ : SymMultiIndex n (h + 1) → F)
    (α : SymMultiIndex n (h + 1)) :
    ofSymbol (𝕜 := 𝕜) ξ ⟨h + 1, Nat.lt_succ_self (h + 1)⟩ α = ξ α := by
  simp [ofSymbol, SymMultiIndex.cast_rfl]

@[simp]
theorem ofSymbol_apply_castSucc {n h : ℕ} (ξ : SymMultiIndex n (h + 1) → F)
    (ℓ : Fin (h + 1)) (α : SymMultiIndex n ℓ) :
    ofSymbol (𝕜 := 𝕜) ξ ℓ.castSucc α = 0 := by
  have hne : (ℓ : ℕ) ≠ h + 1 := by omega
  simp [ofSymbol, hne]

theorem ofSymbol_injective (n h : ℕ) :
    Function.Injective (ofSymbol (𝕜 := 𝕜) (F := F) (n := n) (h := h)) := by
  intro ξ₁ ξ₂ hEq
  ext α
  have h1 := congrFun (congrFun hEq ⟨h + 1, Nat.lt_succ_self (h + 1)⟩) α
  simpa using h1

theorem trunc_surjective (n h : ℕ) :
    Function.Surjective (trunc (𝕜 := 𝕜) (F := F) (n := n) (h := h)) := by
  intro J
  refine ⟨fun ℓ α ↦ if hℓ : (ℓ : ℕ) ≤ h then J ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ α else 0, ?_⟩
  ext ℓ α
  have hle : (ℓ : ℕ) ≤ h := Nat.le_of_lt_succ ℓ.2
  simp [trunc, hle]

@[simp]
theorem trunc_comp_ofSymbol (n h : ℕ) :
    (trunc (𝕜 := 𝕜) (F := F) (n := n) (h := h)).comp ofSymbol = 0 := by
  ext ξ ℓ α
  simp [trunc]

theorem mem_ker_trunc_iff_mem_range_ofSymbol {n h : ℕ} (J : ChartJet n F (h + 1)) :
    J ∈ LinearMap.ker (trunc (𝕜 := 𝕜) (F := F) (n := n) (h := h)) ↔
      J ∈ LinearMap.range (ofSymbol (𝕜 := 𝕜) (F := F) (n := n) (h := h)) := by
  constructor
  · intro hker
    rw [LinearMap.mem_ker] at hker
    refine ⟨J ⟨h + 1, Nat.lt_succ_self (h + 1)⟩, ?_⟩
    funext ℓ
    refine Fin.lastCases (motive := fun ℓ ↦ ofSymbol (𝕜 := 𝕜)
      (J ⟨h + 1, Nat.lt_succ_self (h + 1)⟩) ℓ = J ℓ) ?_ ?_ ℓ
    · ext α
      exact ofSymbol_apply_last (𝕜 := 𝕜) _ α
    · intro ℓ'
      ext α
      have h0 : J ℓ'.castSucc α = 0 := congrFun (congrFun hker ℓ') α
      simp only [ofSymbol_apply_castSucc, h0]
  · rintro ⟨ξ, rfl⟩
    rw [LinearMap.mem_ker]
    ext ℓ α
    simp only [trunc_apply, ofSymbol_apply_castSucc, Pi.zero_apply]

/-- Canonical embedding `J^{h + 1} → J^h × (E →L[𝕜] J^h)` into the first jet bundle of `J^h`. -/
def toFirstJet [FiniteDimensional 𝕜 E] {n h : ℕ} (b : Basis (Fin n) 𝕜 E) :
    ChartJet n F (h + 1) →ₗ[𝕜] ChartJet n F h × (E →L[𝕜] ChartJet n F h) where
  toFun J :=
    (trunc (𝕜 := 𝕜) J,
      ∑ i : Fin n,
        LinearMap.toContinuousLinearMap
          ((b.coord i).smulRight
            (fun (ℓ : Fin (h + 1)) (α : SymMultiIndex n ℓ) ↦
              J ⟨ℓ + 1, Nat.succ_lt_succ ℓ.2⟩ (α.ad i))))
  map_add' J₁ J₂ := by
    ext <;> simp [Finset.sum_add_distrib]
  map_smul' c J := by
    ext <;> simp [Finset.smul_sum, smul_smul, mul_comm]

theorem toFirstJet_apply [FiniteDimensional 𝕜 E] {n h : ℕ} (b : Basis (Fin n) 𝕜 E)
    (J : ChartJet n F (h + 1)) :
    toFirstJet (𝕜 := 𝕜) b J =
      (trunc (𝕜 := 𝕜) J,
        ∑ i : Fin n,
          LinearMap.toContinuousLinearMap
            ((b.coord i).smulRight
              (fun (ℓ : Fin (h + 1)) (α : SymMultiIndex n ℓ) ↦
                J ⟨ℓ + 1, Nat.succ_lt_succ ℓ.2⟩ (α.ad i)))) :=
  rfl

theorem toFirstJet_injective [FiniteDimensional 𝕜 E] {n h : ℕ}
    (b : Basis (Fin n) 𝕜 E) :
    Function.Injective (toFirstJet (𝕜 := 𝕜) (F := F) (h := h) b) := by
  intro J₁ J₂ hEq
  have h1 : trunc (𝕜 := 𝕜) J₁ = trunc (𝕜 := 𝕜) J₂ := congrArg Prod.fst hEq
  have h2 := congrArg Prod.snd hEq
  funext ℓ
  refine Fin.lastCases (motive := fun ℓ ↦ J₁ ℓ = J₂ ℓ) ?_ ?_ ℓ
  · ext α
    obtain ⟨i, α₀, rfl⟩ := α.exists_ad
    have hi := congrFun (congrFun (congrArg (fun L ↦ L (b i)) h2) ⟨h, Nat.lt_succ_self h⟩) α₀
    simp only [toFirstJet, LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_sum,
      Finset.sum_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.smulRight_apply,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, ite_smul,
      zero_smul, one_smul, ite_apply, Pi.zero_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hi
    simpa [Fin.last] using hi
  · intro ℓ'
    ext α
    exact congrFun (congrFun h1 ℓ') α

end ChartJet

/-- The `h`-jet of a section `s : E → F` at `z : E` in the basis `b`. -/
def chartJetOfSection {n : ℕ} (b : Basis (Fin n) 𝕜 E) (s : E → F) (z : E) (h : ℕ) :
    ChartJet n F h :=
  fun _ α ↦ iteratedPartialDeriv b α s z

@[simp]
theorem chartJetOfSection_apply {n : ℕ} (b : Basis (Fin n) 𝕜 E) (s : E → F) (z : E) (h : ℕ)
    (ℓ : Fin (h + 1)) (α : SymMultiIndex n ℓ) :
    chartJetOfSection b s z h ℓ α = iteratedPartialDeriv b α s z :=
  rfl

/-- For a `C^{h + 1}` section `s`, the first jet of `z ↦ chartJetOfSection b s z h` equals the
image of `chartJetOfSection b s z (h + 1)` under `ChartJet.toFirstJet b`. -/
theorem toFirstJet_chartJetOfSection [FiniteDimensional 𝕜 E] {n h : ℕ}
    (b : Basis (Fin n) 𝕜 E) {s : E → F} {z : E}
    (hs : ContDiffAt 𝕜 (h + 2) s z) :
    ChartJet.toFirstJet b (chartJetOfSection b s z (h + 1)) =
      (chartJetOfSection b s z h, fderiv 𝕜 (fun y ↦ chartJetOfSection b s y h) z) := by
  refine Prod.ext rfl ?_
  ext v ℓ α
  have hdiff : ∀ (ℓ' : Fin (h + 1)) (α' : SymMultiIndex n ℓ'),
      DifferentiableAt 𝕜 (fun y ↦ iteratedPartialDeriv b α' s y) z := by
    intro ℓ' α'
    refine (contDiffAt_iteratedPartialDeriv b α' (r := 1) ?_).differentiableAt one_ne_zero
    have hℓ' : (ℓ' : ℕ) ≤ h := Nat.le_of_lt_succ ℓ'.2
    exact hs.of_le (by exact_mod_cast (show 1 + (ℓ' : ℕ) ≤ h + 2 by omega))
  have hlin : fderiv 𝕜 (fun y ↦ iteratedPartialDeriv b α s y) z v =
      ∑ i : Fin n, b.repr v i • partialDeriv b i (iteratedPartialDeriv b α s) z := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, partialDeriv]
  have hpi : fderiv 𝕜 (fun y ↦ chartJetOfSection b s y h) z v ℓ α =
      fderiv 𝕜 (fun y ↦ iteratedPartialDeriv b α s y) z v := by
    have hd : ∀ ℓ' : Fin (h + 1),
        DifferentiableAt 𝕜 (fun y (α' : SymMultiIndex n ℓ') ↦ iteratedPartialDeriv b α' s y) z := by
      intro ℓ'
      rw [differentiableAt_pi]
      exact hdiff ℓ'
    have h1 := congrFun (congrArg (fun L : E →L[𝕜] ChartJet n F h ↦ L v ℓ) (fderiv_pi hd)) α
    have h2 := congrArg (fun L : E →L[𝕜] (SymMultiIndex n ℓ → F) ↦ L v α) (fderiv_pi (hdiff ℓ))
    exact h1.trans h2
  rw [hpi, hlin]
  simp only [ChartJet.toFirstJet, LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_sum,
    Finset.sum_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.smulRight_apply,
    Basis.coord_apply, Pi.smul_apply, chartJetOfSection_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine (partialDeriv_iteratedPartialDeriv b i α ?_).symm
  have hℓ : (ℓ : ℕ) ≤ h := Nat.le_of_lt_succ ℓ.2
  exact hs.of_le (by exact_mod_cast (show (ℓ : ℕ) + 2 ≤ h + 2 by omega))

private theorem partialDeriv_fderiv_comm {n : ℕ} (b : Basis (Fin n) 𝕜 E) (i : Fin n) {s : E → F}
    {z : E} (hs : ContDiffAt 𝕜 2 s z) (v : E) :
    partialDeriv b i (fun y ↦ fderiv 𝕜 s y v) z = fderiv 𝕜 (partialDeriv b i s) z v := by
  have h1 : fderiv 𝕜 (fun y ↦ fderiv 𝕜 s y v) z (b i) = fderiv 𝕜 (fderiv 𝕜 s) z (b i) v := by
    have hd : DifferentiableAt 𝕜 (fderiv 𝕜 s) z :=
      (hs.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have h2 : fderiv 𝕜 (fun y ↦ fderiv 𝕜 s y (b i)) z v = fderiv 𝕜 (fderiv 𝕜 s) z v (b i) := by
    have hd : DifferentiableAt 𝕜 (fderiv 𝕜 s) z :=
      (hs.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [fderiv_clm_apply hd (differentiableAt_const (b i))]
    simp
  change fderiv 𝕜 (fun y ↦ fderiv 𝕜 s y v) z (b i) =
    fderiv 𝕜 (fun y ↦ fderiv 𝕜 s y (b i)) z v
  rw [h1, h2]
  exact hs.isSymmSndFDerivAt (by simp) (b i) v

private theorem fin_foldl_const {α : Type*} (n : ℕ) (a : α) :
    Fin.foldl n (fun acc _ ↦ acc) a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.foldl_succ_last, ih]

private theorem iteratedFDeriv_congr_of_eventuallyEq (k : ℕ) {g₁ g₂ : E → G} {z : E}
    (h : g₁ =ᶠ[𝓝 z] g₂) :
    iteratedFDeriv 𝕜 k g₁ z = iteratedFDeriv 𝕜 k g₂ z := by
  simp only [← iteratedFDerivWithin_univ]
  exact (h.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq h.eq_of_nhds k

private theorem iteratedFDeriv_clm_apply_const (k : ℕ) {g : E → E →L[𝕜] G} {z : E}
    (hg : ContDiffAt 𝕜 k g z) (u : E) (w : Fin k → E) :
    iteratedFDeriv 𝕜 k (fun y ↦ g y u) z w = iteratedFDeriv 𝕜 k g z w u := by
  have h := congrFun (congrArg DFunLike.coe
    ((ContinuousLinearMap.apply 𝕜 G u).iteratedFDeriv_comp_left hg le_rfl)) w
  exact h

private theorem iteratedFDeriv_eq_zero_of_contDiffAt_omega {n : ℕ} (b : Basis (Fin n) 𝕜 E)
    (m : ℕ) {s : E → F} {z₀ : E} (hs : ContDiffAt 𝕜 ω s z₀)
    (hjet : ∀ h : ℕ, chartJetOfSection b s z₀ h = 0) :
    iteratedFDeriv 𝕜 m s z₀ = 0 := by
  induction m generalizing s with
  | zero =>
    ext v
    have h0 := congrFun (congrFun (hjet 0) ⟨0, Nat.lt_succ_self 0⟩) (SymMultiIndex.zero n)
    change (Fin.foldl n (fun acc i ↦ iterPartialDeriv1 b i 0 acc) s) z₀ = 0 at h0
    simp only [iterPartialDeriv1_zero, fin_foldl_const] at h0
    exact h0
  | succ m ih =>
    ext v
    have hupd : (iteratedFDeriv 𝕜 m (fderiv 𝕜 s) z₀ (Fin.init v))
        (∑ i : Fin n, b.repr (v (Fin.last m)) i • b i) =
        ∑ i : Fin n, b.repr (v (Fin.last m)) i •
          (iteratedFDeriv 𝕜 m (fderiv 𝕜 s) z₀ (Fin.init v)) (b i) := by
      have hlin : ∀ (S : Finset (Fin n)),
          (iteratedFDeriv 𝕜 m (fderiv 𝕜 s) z₀ (Fin.init v))
              (∑ i ∈ S, b.repr (v (Fin.last m)) i • b i) =
            ∑ i ∈ S, b.repr (v (Fin.last m)) i •
              (iteratedFDeriv 𝕜 m (fderiv 𝕜 s) z₀ (Fin.init v)) (b i) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ihS =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, map_smul, ihS]
      exact hlin Finset.univ
    rw [iteratedFDeriv_succ_apply_right, ← b.sum_repr (v (Fin.last m)), hupd]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfi_cont : ContDiffAt 𝕜 ω (partialDeriv b i s) z₀ :=
      contDiffAt_partialDeriv b i (r := ω) (by simpa using hs)
    have hfi_jet : ∀ h : ℕ, chartJetOfSection b (partialDeriv b i s) z₀ h = 0 := by
      intro h
      ext ℓ α
      rw [chartJetOfSection_apply,
        iteratedPartialDeriv_partialDeriv_comm b i α (hs.of_le (by simp)),
        partialDeriv_iteratedPartialDeriv b i α (hs.of_le (by simp))]
      have h1 := congrFun (congrFun (hjet (h + 1)) ⟨ℓ + 1, Nat.succ_lt_succ ℓ.2⟩) (α.ad i)
      simpa [chartJetOfSection] using h1
    have hih : iteratedFDeriv 𝕜 m (partialDeriv b i s) z₀ (Fin.init v) = 0 := by
      simpa using DFunLike.congr_fun (ih hfi_cont hfi_jet) (Fin.init v)
    have hcomm : iteratedFDeriv 𝕜 m (fderiv 𝕜 s) z₀ (Fin.init v) (b i) =
        iteratedFDeriv 𝕜 m (partialDeriv b i s) z₀ (Fin.init v) := by
      have hcomm1 : ∀ (k : ℕ) (f : E → F), ContDiffAt 𝕜 ω f z₀ →
          ∀ w : Fin k → E,
            iteratedFDeriv 𝕜 k (fderiv 𝕜 f) z₀ w (b i) =
              iteratedFDeriv 𝕜 k (partialDeriv b i f) z₀ w := by
        intro k
        induction k with
        | zero => intro f _ w; rfl
        | succ k ihk =>
          intro f hf w
          rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
          have hev_f : ∀ᶠ y in 𝓝 z₀, ContDiffAt 𝕜 2 f y :=
            (hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ω)).eventually (by simp)
          have hswap : partialDeriv b i (fun y ↦ fderiv 𝕜 f y (w (Fin.last k))) =ᶠ[𝓝 z₀]
              fun y ↦ fderiv 𝕜 (partialDeriv b i f) y (w (Fin.last k)) :=
            hev_f.mono fun y hy ↦ partialDeriv_fderiv_comm b i hy (w (Fin.last k))
          have h1 : iteratedFDeriv 𝕜 k (fderiv 𝕜 (fderiv 𝕜 f)) z₀ (Fin.init w)
              (w (Fin.last k)) =
              iteratedFDeriv 𝕜 k (fderiv 𝕜 (fun y ↦ fderiv 𝕜 f y (w (Fin.last k)))) z₀
                (Fin.init w) := by
            have hclm : fderiv 𝕜 (fun y ↦ fderiv 𝕜 f y (w (Fin.last k))) =ᶠ[𝓝 z₀]
                fun y ↦ fderiv 𝕜 (fderiv 𝕜 f) y (w (Fin.last k)) := by
              refine (hev_f.and ((hf.fderiv_right (m := 2) (by simp)).eventually (by simp))).mono
                fun y ⟨hy_f, hy_df⟩ ↦ ?_
              rw [fderiv_clm_apply (hy_df.differentiableAt (by simp)) (differentiableAt_const _)]
              ext u
              simpa using hy_f.isSymmSndFDerivAt (by simp) u (w (Fin.last k))
            have hd2 : ContDiffAt 𝕜 k (fderiv 𝕜 (fderiv 𝕜 f)) z₀ :=
              ((hf.fderiv_right (m := ω) (by simp)).fderiv_right (m := k) (by simp))
            rw [← iteratedFDeriv_clm_apply_const k hd2 (w (Fin.last k)) (Fin.init w),
              iteratedFDeriv_congr_of_eventuallyEq k hclm]
          have h2 : iteratedFDeriv 𝕜 k (fderiv 𝕜 (partialDeriv b i f)) z₀ (Fin.init w)
              (w (Fin.last k)) =
              iteratedFDeriv 𝕜 k (fun y ↦ fderiv 𝕜 (partialDeriv b i f) y (w (Fin.last k))) z₀
                (Fin.init w) := by
            have hpf : ContDiffAt 𝕜 ω (partialDeriv b i f) z₀ :=
              contDiffAt_partialDeriv b i (r := ω) (by simpa using hf)
            have hd2 : ContDiffAt 𝕜 k (fderiv 𝕜 (partialDeriv b i f)) z₀ :=
              hpf.fderiv_right (m := k) (by simp)
            exact (iteratedFDeriv_clm_apply_const k hd2 (w (Fin.last k)) (Fin.init w)).symm
          rw [h1, h2, ihk (fun y ↦ fderiv 𝕜 f y (w (Fin.last k)))
            ((hf.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const)
            (Fin.init w), iteratedFDeriv_congr_of_eventuallyEq k hswap]
      exact hcomm1 m s hs (Fin.init v)
    rw [hcomm, hih, smul_zero]

/-- Over `[RCLike 𝕜]` and `[CompleteSpace F]`, an analytic function `s : E → F` whose
charted jets of all orders vanish at `z₀` vanishes on a neighborhood of `z₀`. -/
theorem eqOn_zero_of_analyticAt_of_forall_chartJet_eq_zero
    [CompleteSpace F] {n : ℕ} (b : Basis (Fin n) 𝕜 E)
    {s : E → F} {z₀ : E} (hs : AnalyticAt 𝕜 s z₀)
    (hjet : ∀ h : ℕ, chartJetOfSection b s z₀ h = 0) :
    s =ᶠ[𝓝 z₀] 0 := by
  obtain ⟨p, r, hr⟩ := hs
  have hp_diag : ∀ (m : ℕ) (y : E), p m (fun _ ↦ y) = 0 := by
    intro m y
    have hsum := hr.iteratedFDeriv_eq_sum_of_completeSpace (n := m) (fun _ ↦ y)
    rw [iteratedFDeriv_eq_zero_of_contDiffAt_omega b m hr.analyticAt.contDiffAt hjet] at hsum
    simp only [zero_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin] at hsum
    rw [← Nat.cast_smul_eq_nsmul 𝕜, eq_comm, smul_eq_zero] at hsum
    exact hsum.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hball : ∀ y ∈ Metric.eball z₀ r, s y = 0 := by
    intro y hy
    have hy' : y - z₀ ∈ Metric.eball 0 r := by simpa [eDist_eq_eNorm_sub] using hy
    have hsum := hr.hasSum hy'
    have hzero : HasSum (fun m ↦ p m (fun _ ↦ y - z₀)) 0 := by
      simp [hp_diag]
    have hu := hsum.unique hzero
    simpa using hu
  exact Filter.eventuallyEq_of_mem (Metric.eball_mem_nhds z₀ hr.r_pos) hball

/-- Inclusion of top-order symbols `S^h → J^h` for any `h ≥ 1`. -/
def ChartJet.ofTopSymbol {n h : ℕ} (_hh : 1 ≤ h) :
    (SymMultiIndex n h → F) →ₗ[𝕜] ChartJet n F h where
  toFun ξ ℓ α :=
    if hℓ : (ℓ : ℕ) = h then
      ξ (α.cast hℓ)
    else
      0
  map_add' ξ₁ ξ₂ := by
    ext ℓ α
    by_cases hℓ : (ℓ : ℕ) = h <;> simp [hℓ]
  map_smul' c ξ := by
    ext ℓ α
    by_cases hℓ : (ℓ : ℕ) = h <;> simp [hℓ]

/-- General component evaluation of `ChartJet.ofTopSymbol`. -/
theorem ChartJet.ofTopSymbol_apply {n h : ℕ} (hh : 1 ≤ h)
    (ξ : SymMultiIndex n h → F) (ℓ : Fin (h + 1)) (α : SymMultiIndex n ℓ) :
    ChartJet.ofTopSymbol (𝕜 := 𝕜) hh ξ ℓ α =
      if hℓ : (ℓ : ℕ) = h then ξ (α.cast hℓ) else 0 :=
  rfl

end ChartCalculus

end DifferentialOperator

end
