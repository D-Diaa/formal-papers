/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Discrete and Endpoint Opposite-Endpoint Rearrangements

One-dimensional rearrangement inequalities and exact inverse-square integrals on bounded intervals:

1. **Discrete antitone rearrangement**: Among disjoint finite subsets `P₁, P₂ ⊆ Icc N₁ N₂` of
   integers with fixed cardinalities, `∑ k ∈ P₁, ∑ m ∈ P₂, φ |k - m|` for an antitone kernel `φ`
   on `(0, ∞)` is minimized when `P₁` occupies `[N₁, N₁ + #P₁)` and `P₂` occupies
   `(N₂ - #P₂, N₂]`.
2. **Continuous opposite-endpoint rearrangement**: The Lebesgue-integral analogue in `ℝ≥0∞` for
   disjoint measurable subsets `A, B ⊆ (x, y)`, together with its specialization to `(s - t)⁻²`.
3. **Exact inverse-square double integrals**: Closed-form logarithmic evaluations of
   `∫⁻ s in Ioo u₀ u₁, ∫⁻ t in Ioo v₀ v₁, (s ± t)⁻²` on separated intervals, the opposite-endpoint
   formula on `(x, x + a) × (y - b, y)` (`a + b < y - x`), and divergence to `⊤` at `a + b = y - x`.

## Main declarations

- `MeasureTheory.sum_sum_antitoneOn_Ico_Ioc_le_Icc`: discrete opposite-endpoint rearrangement on
  `Finset ℤ`.
- `MeasureTheory.lintegral_antitoneOn_Ioo_rearrangement`: continuous opposite-endpoint
  rearrangement for antitone kernels on `ℝ≥0∞`.
- `MeasureTheory.lintegral_inv_sq_rearrangement_Ioo`: specialization to `(s - t)⁻²`.
- `MeasureTheory.lintegral_Ioo_separated_inv_sq`,
  `MeasureTheory.lintegral_Ioo_separated_add_inv_sq`,
  `MeasureTheory.lintegral_Ioo_left_right_inv_sq`,
  `MeasureTheory.lintegral_Ioo_left_right_inv_sq_eq_top`: exact inverse-square double-integral
  identities and endpoint divergence.
- `MeasureTheory.discrete_rearrangement_strict_witness`: strict discrete rearrangement witness on
  `[0, 3]`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology
open scoped ENNReal NNReal Interval

/-! ### Private discrete rearrangement helpers -/

section Helpers

private lemma monotone_strictMono_fin_add_le {q : ℕ} (e : Fin q ↪o ℤ) (a k : ℕ)
    (hak : a + k < q) : e ⟨a, by omega⟩ + (k : ℤ) ≤ e ⟨a + k, hak⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : (⟨a + k, by omega⟩ : Fin q) < ⟨a + (k + 1), hak⟩ := by
      simp [Fin.lt_def]
    have hstep : e ⟨a + k, by omega⟩ + 1 ≤ e ⟨a + (k + 1), hak⟩ := e.strictMono hlt
    have ih' := ih (by omega)
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    linarith

private lemma discrete_rearrangement_swap
    {M : Type*} [AddCommMonoid M] (φ : ℝ → M) (N₁ N₂ : ℤ) (p₁ p₂ : ℕ) :
    ∑ k ∈ Finset.Ico N₁ (N₁ + p₁), ∑ m ∈ Finset.Ioc (N₂ - p₂) N₂, φ |(k - m : ℝ)| =
      ∑ k ∈ Finset.Ico N₁ (N₁ + p₂), ∑ m ∈ Finset.Ioc (N₂ - p₁) N₂, φ |(k - m : ℝ)| := by
  rw [Finset.sum_comm]
  refine Finset.sum_bij (i := fun m _ ↦ N₁ + N₂ - m) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Ioc] at hm; rw [Finset.mem_Ico]; omega
  · intro _ _ _ _ h; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨N₁ + N₂ - k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m _
    refine Finset.sum_bij (i := fun k _ ↦ N₁ + N₂ - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ioc]; omega
    · intro _ _ _ _ h; omega
    · intro l hl; rw [Finset.mem_Ioc] at hl
      exact ⟨N₁ + N₂ - l, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _
      have heq : ((N₁ + N₂ - m : ℤ) : ℝ) - ((N₁ + N₂ - k : ℤ) : ℝ) = -((m : ℝ) - (k : ℝ)) := by
        push_cast; ring
      rw [heq, abs_neg, abs_sub_comm]

private lemma sum_sum_antitoneOn_Ico_Ioc_step
    {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {φ : ℝ → M} (hφ : AntitoneOn φ (Ioi 0)) {n : ℕ}
    (ih : ∀ {N₁ N₂ : ℤ} {P₁ P₂ : Finset ℤ},
      P₁.card + P₂.card ≤ n → Disjoint P₁ P₂ →
      (P₁ : Set ℤ) ⊆ Icc N₁ N₂ → (P₂ : Set ℤ) ⊆ Icc N₁ N₂ →
      ∑ k ∈ Finset.Ico N₁ (N₁ + P₁.card), ∑ m ∈ Finset.Ioc (N₂ - P₂.card) N₂, φ |(k - m : ℝ)| ≤
        ∑ k ∈ P₁, ∑ m ∈ P₂, φ |(k - m : ℝ)|)
    {N₁ N₂ : ℤ} {A B : Finset ℤ}
    (hc : A.card + B.card ≤ n + 1) (hd : Disjoint A B)
    (hAs : (A : Set ℤ) ⊆ Icc N₁ N₂) (hBs : (B : Set ℤ) ⊆ Icc N₁ N₂)
    (hAne : A.Nonempty) (hbA : (A ∪ B).min' (hAne.mono Finset.subset_union_left) ∈ A) :
    ∑ k ∈ Finset.Ico N₁ (N₁ + A.card), ∑ m ∈ Finset.Ioc (N₂ - B.card) N₂, φ |(k - m : ℝ)| ≤
      ∑ k ∈ A, ∑ m ∈ B, φ |(k - m : ℝ)| := by
  set b₀ := (A ∪ B).min' (hAne.mono Finset.subset_union_left)
  have hb_Icc : b₀ ∈ Icc N₁ N₂ := hAs hbA
  have hb_lt_A : ∀ k ∈ A.erase b₀, b₀ < k := fun k hk ↦
    lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_union_left B (Finset.mem_of_mem_erase hk)))
      (Finset.ne_of_mem_erase hk).symm
  have hb_lt_B : ∀ m ∈ B, b₀ < m := fun m hm ↦
    lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_union_right A hm))
      (fun h ↦ (Finset.disjoint_left.mp hd hbA) (h ▸ hm))
  have hA'_sub : ((A.erase b₀ : Finset ℤ) : Set ℤ) ⊆ Icc (N₁ + 1) N₂ := fun k hk ↦
    ⟨by linarith [hb_Icc.1, hb_lt_A k hk], (hAs (Finset.mem_of_mem_erase hk)).2⟩
  have hB_sub : (B : Set ℤ) ⊆ Icc (N₁ + 1) N₂ := fun m hm ↦
    ⟨by linarith [hb_Icc.1, hb_lt_B m hm], (hBs hm).2⟩
  have hcard' : (A.erase b₀).card + B.card ≤ n := by
    rw [Finset.card_erase_of_mem hbA]; have := hAne.card_pos; omega
  have hih := ih hcard' (hd.mono_left (Finset.erase_subset _ _)) hA'_sub hB_sub
  have hcard_eq : N₁ + 1 + ((A.erase b₀).card : ℤ) = N₁ + (A.card : ℤ) := by
    rw [Finset.card_erase_of_mem hbA]; have := hAne.card_pos; omega
  rw [hcard_eq] at hih
  have hIco_split : Finset.Ico N₁ (N₁ + (A.card : ℤ)) =
      insert N₁ (Finset.Ico (N₁ + 1) (N₁ + (A.card : ℤ))) := by
    have := hAne.card_pos; ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hN1_nmem : N₁ ∉ Finset.Ico (N₁ + 1) (N₁ + (A.card : ℤ)) := by
    simp only [Finset.mem_Ico]; omega
  set q := B.card
  have hN12 : N₁ ≤ N₂ := hb_Icc.1.trans hb_Icc.2
  have hB_in_Ioc : B ⊆ Finset.Ioc N₁ N₂ := fun m hm ↦
    Finset.mem_Ioc.mpr ⟨by linarith [hb_Icc.1, hb_lt_B m hm], (hBs hm).2⟩
  have hq_le : (q : ℤ) ≤ N₂ - N₁ := by
    have hcard_le := Finset.card_le_card hB_in_Ioc
    rw [Int.card_Ioc] at hcard_le; omega
  let e : Fin q ↪o ℤ := B.orderEmbOfFin rfl
  have hB_sum : ∑ m ∈ B, φ |(b₀ - m : ℝ)| = ∑ i : Fin q, φ |(b₀ - e i : ℝ)| := by
    symm
    refine Finset.sum_bij (i := fun i _ ↦ e i) (fun i _ ↦ Finset.orderEmbOfFin_mem B rfl i)
      (fun _ _ _ _ h ↦ e.injective h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    refine ⟨(B.orderIsoOfFin rfl).symm ⟨m, hm⟩, Finset.mem_univ _, ?_⟩
    simp [e, ← Finset.coe_orderIsoOfFin_apply]
  have hIoc_sum : ∑ m ∈ Finset.Ioc (N₂ - (q : ℤ)) N₂, φ |(N₁ - m : ℝ)| =
      ∑ i : Fin q, φ |(N₁ - ((N₂ + 1 - (q : ℤ) + (i.1 : ℤ) : ℤ) : ℝ))| := by
    symm
    refine Finset.sum_bij (i := fun i _ ↦ N₂ + 1 - (q : ℤ) + (i.1 : ℤ))
      (fun i _ ↦ Finset.mem_Ioc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_Ioc] at hm
    exact ⟨⟨(m - (N₂ + 1 - (q : ℤ))).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  have hslice : ∑ m ∈ Finset.Ioc (N₂ - (q : ℤ)) N₂, φ |(N₁ - m : ℝ)| ≤
      ∑ m ∈ B, φ |(b₀ - m : ℝ)| := by
    rw [hB_sum, hIoc_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hei_mem : e i ∈ B := Finset.orderEmbOfFin_mem B rfl i
    have hei_gt : b₀ < e i := hb_lt_B (e i) hei_mem
    have hei_hi : e i ≤ N₂ + 1 - (q : ℤ) + (i.1 : ℤ) := by
      have hk := monotone_strictMono_fin_add_le e i.1 (q - 1 - i.1) (by omega)
      have hlast : e ⟨i.1 + (q - 1 - i.1), by omega⟩ ≤ N₂ :=
        (hBs (Finset.orderEmbOfFin_mem B rfl ⟨i.1 + (q - 1 - i.1), by omega⟩)).2
      have hi_eq : (⟨i.1, i.isLt⟩ : Fin q) = i := rfl
      rw [hi_eq] at hk
      have hcast : ((q - 1 - i.1 : ℕ) : ℤ) = (q : ℤ) - 1 - (i.1 : ℤ) := by omega
      linarith
    have hpos1 : (0 : ℝ) < (e i : ℝ) - (b₀ : ℝ) := by exact_mod_cast (sub_pos.mpr hei_gt)
    have hle1 : (e i : ℝ) - (b₀ : ℝ) ≤ ((N₂ + 1 - (q : ℤ) + (i.1 : ℤ) : ℤ) : ℝ) - (N₁ : ℝ) := by
      have hN1_le_b : N₁ ≤ b₀ := hb_Icc.1
      have : e i - b₀ ≤ N₂ + 1 - (q : ℤ) + (i.1 : ℤ) - N₁ := by omega
      exact_mod_cast this
    have hpos2 : (0 : ℝ) < ((N₂ + 1 - (q : ℤ) + (i.1 : ℤ) : ℤ) : ℝ) - (N₁ : ℝ) :=
      lt_of_lt_of_le hpos1 hle1
    have hle2 := hφ hpos1 hpos2 hle1
    rw [abs_sub_comm (b₀ : ℝ), abs_of_pos hpos1, abs_sub_comm (N₁ : ℝ), abs_of_pos hpos2]
    exact hle2
  calc
    ∑ k ∈ Finset.Ico N₁ (N₁ + A.card), ∑ m ∈ Finset.Ioc (N₂ - B.card) N₂, φ |(k - m : ℝ)|
        = ∑ m ∈ Finset.Ioc (N₂ - B.card) N₂, φ |(N₁ - m : ℝ)| +
            ∑ k ∈ Finset.Ico (N₁ + 1) (N₁ + A.card),
              ∑ m ∈ Finset.Ioc (N₂ - B.card) N₂, φ |(k - m : ℝ)| := by
      rw [hIco_split, Finset.sum_insert hN1_nmem]
    _ ≤ ∑ m ∈ B, φ |(b₀ - m : ℝ)| + ∑ k ∈ A.erase b₀, ∑ m ∈ B, φ |(k - m : ℝ)| :=
      add_le_add hslice hih
    _ = ∑ k ∈ A, ∑ m ∈ B, φ |(k - m : ℝ)| :=
      Finset.add_sum_erase A (fun k ↦ ∑ m ∈ B, φ |(k - m : ℝ)|) hbA

private lemma sum_sum_antitoneOn_Ico_Ioc_aux
    {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {φ : ℝ → M} (hφ : AntitoneOn φ (Ioi 0)) :
    ∀ n : ℕ, ∀ {N₁ N₂ : ℤ} {P₁ P₂ : Finset ℤ},
      P₁.card + P₂.card ≤ n →
      Disjoint P₁ P₂ → (P₁ : Set ℤ) ⊆ Icc N₁ N₂ → (P₂ : Set ℤ) ⊆ Icc N₁ N₂ →
      ∑ k ∈ Finset.Ico N₁ (N₁ + P₁.card), ∑ m ∈ Finset.Ioc (N₂ - P₂.card) N₂, φ |(k - m : ℝ)| ≤
        ∑ k ∈ P₁, ∑ m ∈ P₂, φ |(k - m : ℝ)| := by
  intro n
  induction n with
  | zero =>
    intro N₁ N₂ P₁ P₂ hcard _ _ _
    have h1 : P₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h1; simp
  | succ n ih =>
    intro N₁ N₂ P₁ P₂ hcard hdisj hP₁ hP₂
    by_cases hne1 : P₁ = ∅
    · subst hne1; simp
    by_cases hne2 : P₂ = ∅
    · subst hne2; simp
    have h1_ne : P₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne1
    have h2_ne : P₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne2
    let b := (P₁ ∪ P₂).min' (h1_ne.mono Finset.subset_union_left)
    rcases Finset.mem_union.mp
        (Finset.min'_mem _ (h1_ne.mono Finset.subset_union_left)) with hb₁ | hb₂
    · exact sum_sum_antitoneOn_Ico_Ioc_step hφ (@ih) hcard hdisj hP₁ hP₂ h1_ne hb₁
    · rw [discrete_rearrangement_swap φ N₁ N₂ P₁.card P₂.card]
      have hcomm : (P₂ ∪ P₁).min' (h2_ne.mono Finset.subset_union_left) ∈ P₂ := by
        have hmin_eq : (P₂ ∪ P₁).min' (h2_ne.mono Finset.subset_union_left) = b := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_union_left P₁ hb₂)
          · refine Finset.min'_le _ _ ?_
            exact Finset.mem_union.mpr (Or.symm (Finset.mem_union.mp (Finset.min'_mem (P₂ ∪ P₁)
              (h2_ne.mono Finset.subset_union_left))))
        simpa only [hmin_eq] using hb₂
      have hst := sum_sum_antitoneOn_Ico_Ioc_step hφ (@ih)
        (by omega) hdisj.symm hP₂ hP₁ h2_ne hcomm
      refine hst.trans_eq ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [abs_sub_comm]

end Helpers

/-! ### Discrete antitone rearrangement -/

section DiscreteRearrangement

/-- **Discrete opposite-endpoint rearrangement**: for any antitone kernel `φ : ℝ → M` on `(0, ∞)`
taking values in an ordered commutative monoid `M` (such as `ℝ` or `ℝ≥0∞`) and any disjoint finite
subsets `P₁, P₂ ⊆ [N₁, N₂]` of integers, the interaction sum `∑ k ∈ P₁, ∑ m ∈ P₂, φ |k - m|` is
minimized when `P₁` occupies `[N₁, N₁ + #P₁)` and `P₂` occupies `(N₂ - #P₂, N₂]`. -/
theorem sum_sum_antitoneOn_Ico_Ioc_le_Icc
    {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {φ : ℝ → M} (hφ : AntitoneOn φ (Ioi 0)) {N₁ N₂ : ℤ} {P₁ P₂ : Finset ℤ}
    (hdisj : Disjoint P₁ P₂) (hP₁ : (P₁ : Set ℤ) ⊆ Icc N₁ N₂) (hP₂ : (P₂ : Set ℤ) ⊆ Icc N₁ N₂) :
    ∑ k ∈ Finset.Ico N₁ (N₁ + P₁.card), ∑ m ∈ Finset.Ioc (N₂ - P₂.card) N₂, φ |(k - m : ℝ)| ≤
      ∑ k ∈ P₁, ∑ m ∈ P₂, φ |(k - m : ℝ)| :=
  sum_sum_antitoneOn_Ico_Ioc_aux hφ (P₁.card + P₂.card) le_rfl hdisj hP₁ hP₂

/-- Strict discrete opposite-endpoint rearrangement witness on `[0, 3]`:
`P₁ = {0, 2}` and `P₂ = {1, 3}` give `29 / 18 < 28 / 9`. -/
theorem discrete_rearrangement_strict_witness :
    ∑ k ∈ Finset.Ico (0 : ℤ) (0 + ({0, 2} : Finset ℤ).card),
      ∑ m ∈ Finset.Ioc (3 - ({1, 3} : Finset ℤ).card) 3, (1 / |(k - m : ℝ)| ^ 2) <
      ∑ k ∈ ({0, 2} : Finset ℤ), ∑ m ∈ ({1, 3} : Finset ℤ), (1 / |(k - m : ℝ)| ^ 2) := by
  have h1 : Finset.Ico (0 : ℤ) (0 + ({0, 2} : Finset ℤ).card) = {0, 1} := by decide
  have h2 : Finset.Ioc (3 - ({1, 3} : Finset ℤ).card) 3 = {2, 3} := by decide
  rw [h1, h2]
  norm_num [Finset.sum_pair]

end DiscreteRearrangement

/-! ### Continuous endpoint rearrangement on bounded intervals -/

section ContinuousRearrangement

private lemma exists_compact_core_gt {x y : ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (hAx : A ⊆ Ioo x y) {a' : ℝ} (ha'₀ : 0 < a') (ha' : a' < (volume A).toReal) :
    ∃ K ⊆ A, IsCompact K ∧ K.Nonempty ∧ volume K ≠ ⊤ ∧ a' < (volume K).toReal := by
  have hmA_ne : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hAx)
  have hη : ENNReal.ofReal (((volume A).toReal - a') / 2) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ := hA.exists_isCompact_sdiff_lt hmA_ne hη
  have hmK_ne : volume K ≠ ⊤ := ne_top_of_le_ne_top hmA_ne (measure_mono hK_sub)
  have hmK_gt : ENNReal.ofReal a' < volume K := by
    have hle : volume A ≤ volume K + volume (A \ K) :=
      calc volume A ≤ volume (K ∪ (A \ K)) := measure_mono fun t ht ↦ by
            by_cases h : t ∈ K <;> simp [ht, h]
        _ ≤ volume K + volume (A \ K) := measure_union_le _ _
    have hA_eq : volume A = ENNReal.ofReal (volume A).toReal := (ENNReal.ofReal_toReal hmA_ne).symm
    have hlt_sub :
        ENNReal.ofReal ((volume A).toReal - ((volume A).toReal - a') / 2) < volume K := by
      rw [ENNReal.ofReal_sub _ (by linarith)]
      have h1 : ENNReal.ofReal (volume A).toReal <
          volume K + ENNReal.ofReal (((volume A).toReal - a') / 2) := by
        rw [← hA_eq]; exact hle.trans_lt (ENNReal.add_lt_add_left hmK_ne hK_lt)
      exact ENNReal.sub_lt_of_lt_add (ENNReal.ofReal_le_ofReal (by linarith)) h1
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans hlt_sub
  have hK_real_gt : a' < (volume K).toReal := by
    simpa [ENNReal.toReal_ofReal ha'₀.le] using ENNReal.toReal_strict_mono hmK_ne hmK_gt
  have hK_ne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, measure_empty] at hmK_gt
    simp only [not_lt_zero] at hmK_gt
  exact ⟨K, hK_sub, hK_comp, hK_ne, hmK_ne, hK_real_gt⟩

private lemma lintegral_biUnion_finset_prod (P Q : Finset ℤ) (J : ℤ → Set ℝ)
    (hJ_meas : ∀ k, MeasurableSet (J k)) (hJ_disj : Pairwise fun k m ↦ Disjoint (J k) (J m))
    (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p in (⋃ k ∈ P, J k) ×ˢ (⋃ m ∈ Q, J m), f p ∂(volume.prod volume) =
      ∑ k ∈ P, ∑ m ∈ Q, ∫⁻ p in J k ×ˢ J m, f p ∂(volume.prod volume) := by
  have hunion : (⋃ k ∈ P, J k) ×ˢ (⋃ m ∈ Q, J m) = ⋃ q ∈ P ×ˢ Q, J q.1 ×ˢ J q.2 := by
    ext ⟨s, t⟩
    simp only [mem_prod, mem_iUnion, exists_prop, Finset.mem_product]
    exact ⟨fun ⟨⟨k, hk, hs⟩, ⟨m, hm, ht⟩⟩ ↦ ⟨(k, m), ⟨hk, hm⟩, hs, ht⟩,
      fun ⟨⟨k, m⟩, ⟨hk, hm⟩, hs, ht⟩ ↦ ⟨⟨k, hk, hs⟩, ⟨m, hm, ht⟩⟩⟩
  have hdisj_prod :
      ((P ×ˢ Q : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).PairwiseDisjoint fun q ↦ J q.1 ×ˢ J q.2 := by
    rintro ⟨k₁, m₁⟩ _ ⟨k₂, m₂⟩ _ hne
    rcases ne_or_eq k₁ k₂ with hk | rfl
    · exact (hJ_disj hk).set_prod_left (J m₁) (J m₂)
    · have hm : m₁ ≠ m₂ := fun h ↦ hne (congrArg (k₁, ·) h)
      exact (hJ_disj hm).set_prod_right (J k₁) (J k₁)
  rw [hunion, lintegral_biUnion_finset hdisj_prod (fun q _ ↦ (hJ_meas q.1).prod (hJ_meas q.2)),
    Finset.sum_product]

private lemma grid_interval_props {x y : ℝ} (hxy : x < y) {N : ℕ} (hN_pos : 0 < N) :
    let h := (y - x) / (N : ℝ)
    let J : ℤ → Set ℝ := fun k ↦ Ico (x + (k : ℝ) * h) (x + ((k : ℝ) + 1) * h)
    (∀ k, MeasurableSet (J k)) ∧ (Pairwise fun k m ↦ Disjoint (J k) (J m)) ∧
      (∀ k, volume (J k) = ENNReal.ofReal h) ∧
      (Ioo x y ⊆ ⋃ k ∈ Finset.Ico (0 : ℤ) (N : ℤ), J k) := by
  intro h J
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hN_pos)
  refine ⟨fun _ ↦ measurableSet_Ico, fun k m hne ↦ ?_, fun k ↦ ?_, fun t ht ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hkm | hmk
    · refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_le.mpr ht1.2 ?_
      have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
      nlinarith [ht2.1]
    · refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_le.mpr ht2.2 ?_
      have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
      nlinarith [ht1.1]
  · rw [Real.volume_Ico]; congr 1; ring
  · set k : ℤ := ⌊(t - x) / h⌋
    have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr ht.1.le) hh_pos.le)
    have hkN : k < (N : ℤ) := Int.floor_lt.mpr (by
      rw [div_lt_iff₀ hh_pos]; push_cast
      calc t - x < y - x := by linarith [ht.2]
        _ = (N : ℝ) * h := by dsimp [h]; field_simp)
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk0, hkN⟩, ?_⟩
    have hfl := Int.floor_le ((t - x) / h)
    have hlt := Int.lt_floor_add_one ((t - x) / h)
    rw [le_div_iff₀ hh_pos] at hfl
    rw [div_lt_iff₀ hh_pos] at hlt
    exact ⟨by linarith, by linarith⟩

private lemma exists_grid_approx_rearrangement
    {x y : ℝ} (hxy : x < y)
    {K_A K_B : Set ℝ} (hK_A_comp : IsCompact K_A) (hK_B_comp : IsCompact K_B)
    (hK_A_ne : K_A.Nonempty) (hK_B_ne : K_B.Nonempty)
    (hK_A_sub : K_A ⊆ Ioo x y) (hK_B_sub : K_B ⊆ Ioo x y) (hK_disj : Disjoint K_A K_B)
    {φ₀ : ℝ → ℝ≥0∞} (hφ₀_anti : Antitone φ₀) (hφ₀_meas : Measurable φ₀)
    (hφ₀_fin : ∀ r ∈ Ioi (0 : ℝ), φ₀ r ≠ ⊤)
    {a' b' : ℝ} (ha' : a' < (volume K_A).toReal) (hb' : b' < (volume K_B).toReal)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (N : ℕ) (P₁ P₂ : Finset ℤ),
      0 < N ∧ Disjoint P₁ P₂ ∧
      (P₁ : Set ℤ) ⊆ Icc (0 : ℤ) ((N : ℤ) - 1) ∧
      (P₂ : Set ℤ) ⊆ Icc (0 : ℤ) ((N : ℤ) - 1) ∧
      a' < ((P₁.card : ℝ) - 1) * ((y - x) / N) ∧
      b' < ((P₂.card : ℝ) - 1) * ((y - x) / N) ∧
      ∑ k ∈ P₁, ∑ m ∈ P₂,
          ENNReal.ofReal (((y - x) / N) ^ 2) *
            φ₀ ((|(k - m : ℝ)| + 1) * ((y - x) / N)) ≤
        ∫⁻ p in K_A ×ˢ K_B, φ₀ |p.1 - p.2| ∂(volume.prod volume) + ε := by
  have hmK_A_ne : volume K_A ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono hK_A_sub)
  have hmK_B_ne : volume K_B ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono hK_B_sub)
  obtain ⟨⟨s₀, t₀⟩, hp₀, hmin⟩ := (hK_A_comp.prod hK_B_comp).exists_isMinOn (hK_A_ne.prod hK_B_ne)
    (continuous_fst.sub continuous_snd).abs.continuousOn
  set δ₁ := |s₀ - t₀|
  have hδ₁_pos : 0 < δ₁ := abs_pos.mpr (sub_ne_zero.mpr fun h ↦
    Set.disjoint_left.mp hK_disj hp₀.1 (h ▸ hp₀.2))
  have hdist_K : ∀ s ∈ K_A, ∀ t ∈ K_B, δ₁ ≤ |s - t| := fun s hs t ht ↦
    isMinOn_iff.mp hmin (s, t) ⟨hs, ht⟩
  have hM_fin : φ₀ (δ₁ / 2) ≠ ⊤ := hφ₀_fin (δ₁ / 2) (half_pos hδ₁_pos)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε
  set M_real : ℝ := (φ₀ (δ₁ / 2)).toReal + 1
  have hM_lt : φ₀ (δ₁ / 2) ≤ ENNReal.ofReal M_real := by
    rw [← ENNReal.ofReal_toReal hM_fin]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hM_pos : 0 < M_real := by linarith [ENNReal.toReal_nonneg (a := φ₀ (δ₁ / 2))]
  set η' : ℝ := (ε : ℝ) / (2 * M_real * (y - x + 1))
  have hη'_pos : 0 < η' := div_pos hε_pos (mul_pos (mul_pos two_pos hM_pos) (by linarith))
  have hη'_ne : ENNReal.ofReal η' ≠ 0 := (ENNReal.ofReal_pos.mpr hη'_pos).ne'
  obtain ⟨U₁', hU₁'_sup, hU₁'_open, _, hU₁'_lt⟩ :=
    hK_A_comp.measurableSet.exists_isOpen_sdiff_lt hmK_A_ne (ε := ENNReal.ofReal η') hη'_ne
  obtain ⟨U₂', hU₂'_sup, hU₂'_open, _, hU₂'_lt⟩ :=
    hK_B_comp.measurableSet.exists_isOpen_sdiff_lt hmK_B_ne (ε := ENNReal.ofReal η') hη'_ne
  let U₁ := U₁' ∩ Ioo x y
  let U₂ := U₂' ∩ Ioo x y
  have hU₁_sup : K_A ⊆ U₁ := subset_inter hU₁'_sup hK_A_sub
  have hU₂_sup : K_B ⊆ U₂ := subset_inter hU₂'_sup hK_B_sub
  have hU₁_lt : volume (U₁ \ K_A) < ENNReal.ofReal η' :=
    lt_of_le_of_lt (measure_mono (sdiff_subset_sdiff_left inter_subset_left)) hU₁'_lt
  have hU₂_lt : volume (U₂ \ K_B) < ENNReal.ofReal η' :=
    lt_of_le_of_lt (measure_mono (sdiff_subset_sdiff_left inter_subset_left)) hU₂'_lt
  obtain ⟨d₁, hd₁_pos, hd₁⟩ :=
    hK_A_comp.exists_cthickening_subset_open (hU₁'_open.inter isOpen_Ioo) hU₁_sup
  obtain ⟨d₂, hd₂_pos, hd₂⟩ :=
    hK_B_comp.exists_cthickening_subset_open (hU₂'_open.inter isOpen_Ioo) hU₂_sup
  set h_bound := min (min (δ₁ / 4) (min d₁ d₂))
    (min (((volume K_A).toReal - a') / 2) (((volume K_B).toReal - b') / 2))
  have hh_bound_pos : 0 < h_bound :=
    lt_min (lt_min (by linarith) (lt_min hd₁_pos hd₂_pos)) (lt_min (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt ((y - x) / h_bound)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (y - x) / h_bound := div_pos (sub_pos.mpr hxy) hh_bound_pos
    exact_mod_cast this.trans hN
  set h : ℝ := (y - x) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hN_pos)
  have hh_lt : h < h_bound := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos), mul_comm]
    exact (div_lt_iff₀ hh_bound_pos).mp hN
  have hh_δ : h < δ₁ / 4 := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_d₁ : h < d₁ :=
    hh_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_d₂ : h < d₂ :=
    hh_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hh_a' : h < ((volume K_A).toReal - a') / 2 :=
    hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_b' : h < ((volume K_B).toReal - b') / 2 :=
    hh_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let J : ℤ → Set ℝ := fun k ↦ Ico (x + (k : ℝ) * h) (x + ((k : ℝ) + 1) * h)
  obtain ⟨hJ_meas, hJ_disj, hJ_vol, hJ_cover⟩ := grid_interval_props hxy hN_pos
  change ∀ k, MeasurableSet (J k) at hJ_meas
  change Pairwise fun k m ↦ Disjoint (J k) (J m) at hJ_disj
  change ∀ k, volume (J k) = ENNReal.ofReal h at hJ_vol
  let idx := Finset.Ico (0 : ℤ) (N : ℤ)
  change Ioo x y ⊆ ⋃ k ∈ idx, J k at hJ_cover
  classical
  let P₁ : Finset ℤ := idx.filter fun k ↦ (K_A ∩ J k).Nonempty
  let P₂ : Finset ℤ := idx.filter fun k ↦ (K_B ∩ J k).Nonempty
  let G₁ : Set ℝ := ⋃ k ∈ P₁, J k
  let G₂ : Set ℝ := ⋃ m ∈ P₂, J m
  have hG₁_meas : MeasurableSet G₁ := MeasurableSet.biUnion P₁.countable_toSet fun k _ ↦ hJ_meas k
  have hG₂_meas : MeasurableSet G₂ := MeasurableSet.biUnion P₂.countable_toSet fun m _ ↦ hJ_meas m
  have hK_A_G₁ : K_A ⊆ G₁ := fun t ht ↦ by
    obtain ⟨k, hki, htk⟩ := mem_iUnion₂.mp (hJ_cover (hK_A_sub ht))
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hki, ⟨t, ht, htk⟩⟩, htk⟩
  have hK_B_G₂ : K_B ⊆ G₂ := fun t ht ↦ by
    obtain ⟨m, hmi, htm⟩ := mem_iUnion₂.mp (hJ_cover (hK_B_sub ht))
    exact mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr ⟨hmi, ⟨t, ht, htm⟩⟩, htm⟩
  have hG₁_U₁ : G₁ ⊆ U₁ := fun t ht ↦ by
    obtain ⟨k, hk, htk⟩ := mem_iUnion₂.mp ht
    obtain ⟨s, hsA, hsk⟩ := (Finset.mem_filter.mp hk).2
    have hdist : dist t s ≤ d₁ := by
      rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [htk.1, hsk.2], by linarith [htk.2, hsk.1]⟩).trans hh_d₁.le
    exact hd₁ (Metric.mem_cthickening_of_dist_le t s d₁ K_A hsA hdist)
  have hG₂_U₂ : G₂ ⊆ U₂ := fun t ht ↦ by
    obtain ⟨m, hm, htm⟩ := mem_iUnion₂.mp ht
    obtain ⟨s, hsB, hsm⟩ := (Finset.mem_filter.mp hm).2
    have hdist : dist t s ≤ d₂ := by
      rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [htm.1, hsm.2], by linarith [htm.2, hsm.1]⟩).trans hh_d₂.le
    exact hd₂ (Metric.mem_cthickening_of_dist_le t s d₂ K_B hsB hdist)
  have hP_disj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    obtain ⟨s, hsA, hsk⟩ := (Finset.mem_filter.mp hk1).2
    obtain ⟨t, htB, htk⟩ := (Finset.mem_filter.mp hk2).2
    have hst : |s - t| ≤ h := abs_le.mpr ⟨by linarith [hsk.1, htk.2], by linarith [hsk.2, htk.1]⟩
    linarith [hdist_K s hsA t htB]
  have hG₁₂_sep : ∀ s ∈ G₁, ∀ t ∈ G₂, δ₁ / 2 ≤ |s - t| := fun s hs t ht ↦ by
    obtain ⟨k, hk, hsk⟩ := mem_iUnion₂.mp hs
    obtain ⟨m, hm, htm⟩ := mem_iUnion₂.mp ht
    obtain ⟨s₁, hs₁A, hs₁k⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨t₁, ht₁B, ht₁m⟩ := (Finset.mem_filter.mp hm).2
    have hss₁ : |s₁ - s| ≤ h := abs_le.mpr
      ⟨by linarith [hs₁k.1, hsk.2], by linarith [hs₁k.2, hsk.1]⟩
    have htt₁ : |t - t₁| ≤ h := abs_le.mpr
      ⟨by linarith [htm.1, ht₁m.2], by linarith [htm.2, ht₁m.1]⟩
    have htri : |s₁ - t₁| ≤ |s₁ - s| + |s - t| + |t - t₁| := by
      calc |s₁ - t₁| = |(s₁ - s) + (s - t) + (t - t₁)| := by ring_nf
        _ ≤ |(s₁ - s) + (s - t)| + |t - t₁| := abs_add_le _ _
        _ ≤ |s₁ - s| + |s - t| + |t - t₁| := by linarith [abs_add_le (s₁ - s) (s - t)]
    linarith [hdist_K s₁ hs₁A t₁ ht₁B]
  have hm_diff_prod : volume.prod volume ((G₁ ×ˢ G₂) \ (K_A ×ˢ K_B)) ≤
      ENNReal.ofReal ε / ENNReal.ofReal M_real := by
    have hsub : (G₁ ×ˢ G₂) \ (K_A ×ˢ K_B) ⊆ ((U₁ \ K_A) ×ˢ Ioo x y) ∪ (Ioo x y ×ˢ (U₂ \ K_B)) := by
      rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hnot⟩
      by_cases hsK : s ∈ K_A
      · right; exact ⟨(hG₁_U₁ hs).2, hG₂_U₂ ht, fun htb ↦ hnot ⟨hsK, htb⟩⟩
      · left; exact ⟨⟨hG₁_U₁ hs, hsK⟩, (hG₂_U₂ ht).2⟩
    calc volume.prod volume ((G₁ ×ˢ G₂) \ (K_A ×ˢ K_B))
        ≤ volume.prod volume (((U₁ \ K_A) ×ˢ Ioo x y) ∪ (Ioo x y ×ˢ (U₂ \ K_B))) :=
          measure_mono hsub
      _ ≤ volume.prod volume ((U₁ \ K_A) ×ˢ Ioo x y) +
            volume.prod volume (Ioo x y ×ˢ (U₂ \ K_B)) := measure_union_le _ _
      _ = volume (U₁ \ K_A) * volume (Ioo x y) + volume (Ioo x y) * volume (U₂ \ K_B) := by
        rw [Measure.prod_prod, Measure.prod_prod]
      _ ≤ ENNReal.ofReal η' * ENNReal.ofReal (y - x) +
            ENNReal.ofReal (y - x) * ENNReal.ofReal η' := by
        rw [Real.volume_Ioo]
        exact add_le_add (mul_le_mul' hU₁_lt.le le_rfl) (mul_le_mul' le_rfl hU₂_lt.le)
      _ ≤ ENNReal.ofReal ((ε : ℝ) / M_real) := by
        rw [← ENNReal.ofReal_mul hη'_pos.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hxy.le),
          ← ENNReal.ofReal_add (mul_nonneg hη'_pos.le (sub_nonneg.mpr hxy.le))
            (mul_nonneg (sub_nonneg.mpr hxy.le) hη'_pos.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum_eq :
            η' * (y - x) + (y - x) * η' = ((ε : ℝ) / M_real) * ((y - x) / (y - x + 1)) := by
          dsimp [η']; field_simp [hM_pos.ne', (by linarith : y - x + 1 ≠ 0)]; ring
        rw [hsum_eq]
        exact mul_le_of_le_one_right (div_nonneg hε_pos.le hM_pos.le)
          ((div_le_one (by linarith)).mpr (by linarith))
      _ = ENNReal.ofReal ε / ENNReal.ofReal M_real := by rw [ENNReal.ofReal_div_of_pos hM_pos]
  have hKer_meas : Measurable fun p : ℝ × ℝ ↦ φ₀ |p.1 - p.2| :=
    hφ₀_meas.comp (continuous_fst.sub continuous_snd).abs.measurable
  have hG_le_K_add : ∫⁻ p in G₁ ×ˢ G₂, φ₀ |p.1 - p.2| ∂(volume.prod volume) ≤
      ∫⁻ p in K_A ×ˢ K_B, φ₀ |p.1 - p.2| ∂(volume.prod volume) + ε := by
    have hsplit : (G₁ ×ˢ G₂ : Set (ℝ × ℝ)) = (K_A ×ˢ K_B) ∪ ((G₁ ×ˢ G₂) \ (K_A ×ˢ K_B)) :=
      (union_sdiff_cancel (prod_mono hK_A_G₁ hK_B_G₂)).symm
    have hm_diff : ∫⁻ p in (G₁ ×ˢ G₂) \ (K_A ×ˢ K_B), φ₀ |p.1 - p.2| ∂(volume.prod volume) ≤ ε := by
      calc ∫⁻ p in (G₁ ×ˢ G₂) \ (K_A ×ˢ K_B), φ₀ |p.1 - p.2| ∂(volume.prod volume)
          ≤ ∫⁻ _ in (G₁ ×ˢ G₂) \ (K_A ×ˢ K_B), ENNReal.ofReal M_real ∂(volume.prod volume) :=
            setLIntegral_mono'
              ((hG₁_meas.prod hG₂_meas).diff (hK_A_comp.measurableSet.prod hK_B_comp.measurableSet))
              fun p hp ↦ (hφ₀_anti (hG₁₂_sep p.1 hp.1.1 p.2 hp.1.2)).trans hM_lt
        _ = ENNReal.ofReal M_real * volume.prod volume ((G₁ ×ˢ G₂) \ (K_A ×ˢ K_B)) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ENNReal.ofReal M_real * (ENNReal.ofReal ε / ENNReal.ofReal M_real) :=
            mul_le_mul' le_rfl hm_diff_prod
        _ = ENNReal.ofReal ε :=
            ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top
        _ = ε := ENNReal.ofReal_coe_nnreal
    calc ∫⁻ p in G₁ ×ˢ G₂, φ₀ |p.1 - p.2| ∂(volume.prod volume)
        = ∫⁻ p in (K_A ×ˢ K_B) ∪ ((G₁ ×ˢ G₂) \ (K_A ×ˢ K_B)),
            φ₀ |p.1 - p.2| ∂(volume.prod volume) := by rw [← hsplit]
      _ ≤ (∫⁻ p in K_A ×ˢ K_B, φ₀ |p.1 - p.2| ∂(volume.prod volume)) +
            ∫⁻ p in (G₁ ×ˢ G₂) \ (K_A ×ˢ K_B), φ₀ |p.1 - p.2| ∂(volume.prod volume) :=
          lintegral_union_le _ _ _
      _ ≤ ∫⁻ p in K_A ×ˢ K_B, φ₀ |p.1 - p.2| ∂(volume.prod volume) + ε :=
          add_le_add le_rfl hm_diff
  have hG_cell_lb : ∑ k ∈ P₁, ∑ m ∈ P₂, ENNReal.ofReal (h ^ 2) * φ₀ ((|(k - m : ℝ)| + 1) * h) ≤
      ∑ k ∈ P₁, ∑ m ∈ P₂, ∫⁻ p in J k ×ˢ J m, φ₀ |p.1 - p.2| ∂(volume.prod volume) := by
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
    have hcell_le : ∀ p ∈ J k ×ˢ J m, φ₀ ((|(k - m : ℝ)| + 1) * h) ≤ φ₀ |p.1 - p.2| := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      refine hφ₀_anti (abs_le.mpr ⟨?_, ?_⟩)
      · have hmk : (m - k : ℝ) ≤ |(k - m : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
        nlinarith [hs.1, ht.2]
      · have hkm : (k - m : ℝ) ≤ |(k - m : ℝ)| := le_abs_self _
        nlinarith [hs.2, ht.1]
    calc ENNReal.ofReal (h ^ 2) * φ₀ ((|(k - m : ℝ)| + 1) * h)
        = φ₀ ((|(k - m : ℝ)| + 1) * h) * (volume (J k) * volume (J m)) := by
          rw [hJ_vol, hJ_vol, ← ENNReal.ofReal_mul hh_pos.le, sq, mul_comm]
      _ = ∫⁻ _ in J k ×ˢ J m, φ₀ ((|(k - m : ℝ)| + 1) * h) ∂(volume.prod volume) := by
          rw [setLIntegral_const, Measure.prod_prod]
      _ ≤ ∫⁻ p in J k ×ˢ J m, φ₀ |p.1 - p.2| ∂(volume.prod volume) :=
          setLIntegral_mono hKer_meas fun p hp ↦ hcell_le p hp
  have hP₁_sub : (P₁ : Set ℤ) ⊆ Icc (0 : ℤ) ((N : ℤ) - 1) := fun k hk ↦ by
    have hk_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1; exact ⟨hk_mem.1, by omega⟩
  have hP₂_sub : (P₂ : Set ℤ) ⊆ Icc (0 : ℤ) ((N : ℤ) - 1) := fun m hm ↦ by
    have hm_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1; exact ⟨hm_mem.1, by omega⟩
  have hP₁_card_lb : a' < ((P₁.card : ℝ) - 1) * h := by
    have hKA_le : volume K_A ≤ ENNReal.ofReal ((P₁.card : ℝ) * h) := by
      calc volume K_A ≤ volume G₁ := measure_mono hK_A_G₁
        _ ≤ ∑ k ∈ P₁, volume (J k) := measure_biUnion_finset_le _ _
        _ = ENNReal.ofReal ((P₁.card : ℝ) * h) := by
          simp_rw [hJ_vol, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKA_le
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)] at h1
    nlinarith [hh_a', hh_pos]
  have hP₂_card_lb : b' < ((P₂.card : ℝ) - 1) * h := by
    have hKB_le : volume K_B ≤ ENNReal.ofReal ((P₂.card : ℝ) * h) := by
      calc volume K_B ≤ volume G₂ := measure_mono hK_B_G₂
        _ ≤ ∑ m ∈ P₂, volume (J m) := measure_biUnion_finset_le _ _
        _ = ENNReal.ofReal ((P₂.card : ℝ) * h) := by
          simp_rw [hJ_vol, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKB_le
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)] at h1
    nlinarith [hh_b', hh_pos]
  refine ⟨N, P₁, P₂, hN_pos, hP_disj, hP₁_sub, hP₂_sub, hP₁_card_lb, hP₂_card_lb, ?_⟩
  exact hG_cell_lb.trans ((lintegral_biUnion_finset_prod P₁ P₂ J hJ_meas hJ_disj _).symm ▸
    hG_le_K_add)

private lemma lintegral_Ioo_endpoints_le_rearranged_grid
    {x y a' b' : ℝ} (hxy : x < y) (ha'₀ : 0 < a') (hb'₀ : 0 < b') (ha'b' : a' + b' < y - x)
    {N p₁ p₂ : ℕ} (hN_pos : 0 < N) (hp_sum : p₁ + p₂ ≤ N)
    (ha'_lb : a' < ((p₁ : ℝ) - 1) * ((y - x) / N))
    (hb'_lb : b' < ((p₂ : ℝ) - 1) * ((y - x) / N))
    {φ₀ : ℝ → ℝ≥0∞} (hφ₀_anti : Antitone φ₀) :
    let h := (y - x) / (N : ℝ)
    ∫⁻ p in Ioo x (x + a') ×ˢ Ioo (y - b') y, φ₀ |p.1 - p.2| ∂(volume.prod volume) ≤
      ∑ k ∈ Finset.Ico (0 : ℤ) (p₁ : ℤ),
        ∑ m ∈ Finset.Ioc ((N : ℤ) - 1 - (p₂ : ℤ)) ((N : ℤ) - 1),
          ENNReal.ofReal (h ^ 2) * φ₀ ((|(k - m : ℝ)| + 1) * h) := by
  intro h
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hN_pos)
  let J : ℤ → Set ℝ := fun k ↦ Ico (x + (k : ℝ) * h) (x + ((k : ℝ) + 1) * h)
  obtain ⟨hJ_meas, hJ_disj, hJ_vol, hJ_cover⟩ := grid_interval_props hxy hN_pos
  change ∀ k, MeasurableSet (J k) at hJ_meas
  change Pairwise fun k m ↦ Disjoint (J k) (J m) at hJ_disj
  change ∀ k, volume (J k) = ENNReal.ofReal h at hJ_vol
  change Ioo x y ⊆ ⋃ k ∈ Finset.Ico (0 : ℤ) (N : ℤ), J k at hJ_cover
  let S₁ := Finset.Ico (0 : ℤ) ((p₁ : ℤ) - 1)
  let S₂ := Finset.Ico ((N : ℤ) - (p₂ : ℤ) + 1) (N : ℤ)
  have hIoo_S₁ : Ioo x (x + a') ⊆ ⋃ j ∈ S₁, J j := fun s hs ↦ by
    obtain ⟨j, hj, hsj⟩ := mem_iUnion₂.mp (hJ_cover ⟨hs.1, hs.2.trans (by linarith)⟩)
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, ?_⟩, hsj⟩
    by_contra hnot
    push Not at hnot
    have hge : ((p₁ : ℝ) - 1) * h ≤ (j : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hnot) hh_pos.le
    linarith [hsj.1, hs.2]
  have hIoo_S₂ : Ioo (y - b') y ⊆ ⋃ l ∈ S₂, J l := fun t ht ↦ by
    obtain ⟨l, hl, htl⟩ := mem_iUnion₂.mp (hJ_cover ⟨by linarith [ht.1], ht.2⟩)
    refine mem_iUnion₂.mpr ⟨l, Finset.mem_Ico.mpr ⟨?_, (Finset.mem_Ico.mp hl).2⟩, htl⟩
    by_contra hnot
    push Not at hnot
    have hle : ((l : ℝ) + 1) * h ≤ ((N : ℝ) - (p₂ : ℝ) + 1) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : l + 1 ≤ (N : ℤ) - (p₂ : ℤ) + 1))
        hh_pos.le
    have hNx : x + (N : ℝ) * h = y := by dsimp [h]; field_simp; ring
    have h1 : x + ((N : ℝ) - (p₂ : ℝ) + 1) * h = (x + (N : ℝ) * h) - ((p₂ : ℝ) - 1) * h := by
      ring
    linarith [ht.1, htl.2, hle, hNx, h1, hb'_lb]
  have hsub₁ : Finset.Ico (1 : ℤ) (p₁ : ℤ) ⊆ Finset.Ico (0 : ℤ) (p₁ : ℤ) :=
    Finset.Ico_subset_Ico_left (zero_le_one' ℤ)
  have hsub₂ : Finset.Ico ((N : ℤ) - (p₂ : ℤ)) ((N : ℤ) - 1) ⊆
      Finset.Ioc ((N : ℤ) - 1 - (p₂ : ℤ)) ((N : ℤ) - 1) := by
    intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_Ioc]; omega
  calc ∫⁻ p in Ioo x (x + a') ×ˢ Ioo (y - b') y, φ₀ |p.1 - p.2| ∂(volume.prod volume)
      ≤ ∫⁻ p in (⋃ j ∈ S₁, J j) ×ˢ (⋃ l ∈ S₂, J l), φ₀ |p.1 - p.2| ∂(volume.prod volume) :=
        lintegral_mono_set (prod_mono hIoo_S₁ hIoo_S₂)
    _ = ∑ j ∈ S₁, ∑ l ∈ S₂, ∫⁻ p in J j ×ˢ J l, φ₀ |p.1 - p.2| ∂(volume.prod volume) :=
        lintegral_biUnion_finset_prod S₁ S₂ J hJ_meas hJ_disj _
    _ ≤ ∑ j ∈ S₁, ∑ l ∈ S₂,
          ENNReal.ofReal (h ^ 2) * φ₀ ((|((j + 1 : ℤ) - (l - 1 : ℤ) : ℝ)| + 1) * h) := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun l hl ↦ ?_
        have hj_mem := Finset.mem_Ico.mp hj
        have hl_mem := Finset.mem_Ico.mp hl
        have hjl_lt : j + 1 < l := by omega
        have hcell_ge : ∀ p ∈ J j ×ˢ J l, φ₀ |p.1 - p.2| ≤
            φ₀ ((|((j + 1 : ℤ) - (l - 1 : ℤ) : ℝ)| + 1) * h) := by
          rintro ⟨s, t⟩ ⟨hs, ht⟩
          refine hφ₀_anti ?_
          have hst_neg : s - t < 0 := by
            have : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hjl_lt.le
            nlinarith [hs.2, ht.1]
          rw [abs_of_neg hst_neg]
          have hkm_neg : ((j + 1 : ℤ) : ℝ) - ((l - 1 : ℤ) : ℝ) ≤ 0 :=
            mod_cast sub_nonpos.mpr (by omega : j + 1 ≤ l - 1)
          rw [abs_of_nonpos hkm_neg]
          have : (-(((j + 1 : ℤ) : ℝ) - ((l - 1 : ℤ) : ℝ)) + 1) * h =
              (x + (l : ℝ) * h) - (x + ((j : ℝ) + 1) * h) := by push_cast; ring
          linarith [hs.2, ht.1]
        calc ∫⁻ p in J j ×ˢ J l, φ₀ |p.1 - p.2| ∂(volume.prod volume)
            ≤ ∫⁻ _ in J j ×ˢ J l, φ₀ ((|((j + 1 : ℤ) - (l - 1 : ℤ) : ℝ)| + 1) * h)
                ∂(volume.prod volume) :=
              setLIntegral_mono' ((hJ_meas j).prod (hJ_meas l)) fun p hp ↦ hcell_ge p hp
          _ = ENNReal.ofReal (h ^ 2) * φ₀ ((|((j + 1 : ℤ) - (l - 1 : ℤ) : ℝ)| + 1) * h) := by
              rw [setLIntegral_const, Measure.prod_prod, hJ_vol, hJ_vol,
                ← ENNReal.ofReal_mul hh_pos.le, sq, mul_comm]
    _ = ∑ k ∈ Finset.Ico (1 : ℤ) (p₁ : ℤ),
          ∑ m ∈ Finset.Ico ((N : ℤ) - (p₂ : ℤ)) ((N : ℤ) - 1),
            ENNReal.ofReal (h ^ 2) * φ₀ ((|(k - m : ℝ)| + 1) * h) := by
        refine Finset.sum_bij (i := fun j _ ↦ j + 1)
          (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Ico] at hk; omega,
            by rw [Finset.mem_Ico] at hk; omega⟩, by omega⟩) (fun j _ ↦ ?_)
        refine Finset.sum_bij (i := fun l _ ↦ l - 1)
          (fun l hl ↦ by rw [Finset.mem_Ico] at hl ⊢; omega) (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Ico] at hm; omega,
            by rw [Finset.mem_Ico] at hm; omega⟩, by omega⟩) (fun l _ ↦ rfl)
    _ ≤ ∑ k ∈ Finset.Ico (0 : ℤ) (p₁ : ℤ),
          ∑ m ∈ Finset.Ioc ((N : ℤ) - 1 - (p₂ : ℤ)) ((N : ℤ) - 1),
            ENNReal.ofReal (h ^ 2) * φ₀ ((|(k - m : ℝ)| + 1) * h) := by
        refine (Finset.sum_le_sum_of_subset hsub₁).trans ?_
        exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset hsub₂

private lemma lintegral_antitoneOn_Ioo_rearrangement_sub
    {x y : ℝ} (hxy : x < y)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAx : A ⊆ Ioo x y) (hBy : B ⊆ Ioo x y) (hdisj : Disjoint A B)
    {φ₀ : ℝ → ℝ≥0∞} (hφ₀_anti : Antitone φ₀) (hφ₀_meas : Measurable φ₀)
    (hφ₀_fin : ∀ r ∈ Ioi (0 : ℝ), φ₀ r ≠ ⊤)
    {a' b' : ℝ} (ha'₀ : 0 < a') (ha' : a' < (volume A).toReal)
    (hb'₀ : 0 < b') (hb' : b' < (volume B).toReal) :
    ∫⁻ p in Ioo x (x + a') ×ˢ Ioo (y - b') y, φ₀ |p.1 - p.2| ∂(volume.prod volume) ≤
      ∫⁻ p in A ×ˢ B, φ₀ |p.1 - p.2| ∂(volume.prod volume) := by
  have hIoo_ne : volume (Ioo x y) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hmA_ne : volume A ≠ ⊤ := ne_top_of_le_ne_top hIoo_ne (measure_mono hAx)
  have hmB_ne : volume B ≠ ⊤ := ne_top_of_le_ne_top hIoo_ne (measure_mono hBy)
  have ha'b' : a' + b' < y - x := by
    have hvol : volume A + volume B ≤ volume (Ioo x y) := by
      rw [← measure_union hdisj hB]; exact measure_mono (union_subset hAx hBy)
    rw [← ENNReal.ofReal_toReal hmA_ne, ← ENNReal.ofReal_toReal hmB_ne, Real.volume_Ioo,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at hvol
    have hsum := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hxy.le)).mp hvol
    linarith
  obtain ⟨K_A, hK_A_sub, hK_A_comp, hK_A_ne, _, hK_A_real_gt⟩ :=
    exists_compact_core_gt hA hAx ha'₀ ha'
  obtain ⟨K_B, hK_B_sub, hK_B_comp, hK_B_ne, _, hK_B_real_gt⟩ :=
    exists_compact_core_gt hB hBy hb'₀ hb'
  refine (le_trans ?_ (lintegral_mono_set (prod_mono hK_A_sub hK_B_sub)))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨N, P₁, P₂, hN_pos, hP_disj, hP₁_sub, hP₂_sub, hP₁_lb, hP₂_lb, hgrid⟩ :=
    exists_grid_approx_rearrangement hxy hK_A_comp hK_B_comp hK_A_ne hK_B_ne
      (hK_A_sub.trans hAx) (hK_B_sub.trans hBy) (hdisj.mono hK_A_sub hK_B_sub)
      hφ₀_anti hφ₀_meas hφ₀_fin hK_A_real_gt hK_B_real_gt hε
  set h : ℝ := (y - x) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hxy) (Nat.cast_pos.mpr hN_pos)
  have hP_sum_le : P₁.card + P₂.card ≤ N := by
    have h1 := Finset.card_union_of_disjoint hP_disj
    have h2 : P₁ ∪ P₂ ⊆ Finset.Ico (0 : ℤ) (N : ℤ) := fun k hk ↦ by
      rcases Finset.mem_union.mp hk with h | h
      · obtain ⟨a, b⟩ := hP₁_sub h; exact Finset.mem_Ico.mpr ⟨a, by omega⟩
      · obtain ⟨a, b⟩ := hP₂_sub h; exact Finset.mem_Ico.mpr ⟨a, by omega⟩
    have h3 := Finset.card_le_card h2
    rw [Int.card_Ico, sub_zero] at h3; omega
  have hψ_anti : AntitoneOn (fun r : ℝ ↦ ENNReal.ofReal (h ^ 2) * φ₀ ((r + 1) * h)) (Ioi 0) :=
    fun _ _ _ _ hr ↦ mul_le_mul' le_rfl (hφ₀_anti (by nlinarith))
  have hrearr := sum_sum_antitoneOn_Ico_Ioc_le_Icc hψ_anti hP_disj hP₁_sub hP₂_sub
  simp only [zero_add] at hrearr
  exact (lintegral_Ioo_endpoints_le_rearranged_grid hxy ha'₀ hb'₀ ha'b' hN_pos
    hP_sum_le hP₁_lb hP₂_lb hφ₀_anti).trans (hrearr.trans hgrid)

/-- **Continuous opposite-endpoint rearrangement on `(x, y)`**: for any antitone kernel
`φ : ℝ → ℝ≥0∞` on `(0, ∞)` (finite on `(0, ∞)`) and any disjoint measurable subsets
`A, B ⊆ (x, y)`, the double Lebesgue integral `∫⁻ s in A, ∫⁻ t in B, φ |s - t|` is minimized
by concentrating `A` and `B` against the opposite endpoints `x` and `y` respectively. -/
theorem lintegral_antitoneOn_Ioo_rearrangement {x y : ℝ} (hxy : x < y)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAx : A ⊆ Ioo x y) (hBy : B ⊆ Ioo x y) (hdisj : Disjoint A B)
    {φ : ℝ → ℝ≥0∞} (hφ : AntitoneOn φ (Ioi 0)) (hφ_fin : ∀ r ∈ Ioi (0 : ℝ), φ r ≠ ⊤) :
    ∫⁻ s in Ioo x (x + (volume A).toReal),
        ∫⁻ t in Ioo (y - (volume B).toReal) y, φ |s - t| ≤
      ∫⁻ s in A, ∫⁻ t in B, φ |s - t| := by
  let φ₀ : ℝ → ℝ≥0∞ := fun r ↦ if 0 < r then φ r else ⊤
  have hφ₀_anti : Antitone φ₀ := fun r₁ r₂ hr ↦ by
    dsimp only [φ₀]
    by_cases h1 : 0 < r₁ <;> by_cases h2 : 0 < r₂
    · simp only [h1, h2, ↓reduceIte]; exact hφ h1 h2 hr
    · simp only [h1, h2, ↓reduceIte]; exact absurd (lt_of_lt_of_le h1 hr) h2
    · simp only [h1, h2, ↓reduceIte]; exact le_top
    · simp only [h1, h2, ↓reduceIte]; exact le_rfl
  have hφ₀_meas : Measurable φ₀ := hφ₀_anti.measurable
  have hφ₀_fin : ∀ r ∈ Ioi (0 : ℝ), φ₀ r ≠ ⊤ := fun r hr ↦ by
    simpa [φ₀, mem_Ioi.mp hr] using hφ_fin r hr
  have hKer_meas : Measurable fun p : ℝ × ℝ ↦ φ₀ |p.1 - p.2| :=
    hφ₀_meas.comp (continuous_fst.sub continuous_snd).abs.measurable
  set α := (volume A).toReal
  set β := (volume B).toReal
  have hmA_ne : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hAx)
  have hmB_ne : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hBy)
  have hsum_le : α + β ≤ y - x := by
    have hvol : volume A + volume B ≤ volume (Ioo x y) := by
      rw [← measure_union hdisj hB]
      exact measure_mono (union_subset hAx hBy)
    have : volume (Ioo x y) = ENNReal.ofReal (y - x) := Real.volume_Ioo
    rw [← ENNReal.ofReal_toReal hmA_ne, ← ENNReal.ofReal_toReal hmB_ne, this,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at hvol
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hxy.le)).mp hvol
  have h_eq_AB : (∫⁻ s in A, ∫⁻ t in B, φ |s - t|) =
      ∫⁻ p in A ×ˢ B, φ₀ |p.1 - p.2| ∂(volume.prod volume) := by
    rw [setLIntegral_prod _ hKer_meas.aemeasurable]
    refine setLIntegral_congr_fun hA fun s hs ↦ ?_
    refine setLIntegral_congr_fun hB fun t ht ↦ ?_
    have hne : s ≠ t := fun h ↦ Set.disjoint_left.mp hdisj hs (h ▸ ht)
    simp [φ₀, abs_pos.mpr (sub_ne_zero.mpr hne)]
  have h_eq_LR : (∫⁻ s in Ioo x (x + α), ∫⁻ t in Ioo (y - β) y, φ |s - t|) =
      ∫⁻ p in Ioo x (x + α) ×ˢ Ioo (y - β) y, φ₀ |p.1 - p.2| ∂(volume.prod volume) := by
    rw [setLIntegral_prod _ hKer_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hne : s ≠ t := by linarith [hs.2, ht.1]
    simp [φ₀, abs_pos.mpr (sub_ne_zero.mpr hne)]
  rw [h_eq_AB, h_eq_LR]
  by_cases hα : α = 0
  · simp [hα]
  by_cases hβ : β = 0
  · simp [hβ]
  have hα_pos : 0 < α := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hα)
  have hβ_pos : 0 < β := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hβ)
  let aseq : ℕ → ℝ := fun n ↦ α * (1 - 1 / ((n : ℝ) + 2))
  let bseq : ℕ → ℝ := fun n ↦ β * (1 - 1 / ((n : ℝ) + 2))
  have ha_mono : Monotone aseq := fun m n hmn ↦ by dsimp [aseq]; gcongr
  have hb_mono : Monotone bseq := fun m n hmn ↦ by dsimp [bseq]; gcongr
  have hscale_mem : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Ioo 0 1 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have ha_mem : ∀ n, aseq n ∈ Ioo 0 α := fun n ↦
    ⟨mul_pos hα_pos (hscale_mem n).1, mul_lt_of_lt_one_right hα_pos (hscale_mem n).2⟩
  have hb_mem : ∀ n, bseq n ∈ Ioo 0 β := fun n ↦
    ⟨mul_pos hβ_pos (hscale_mem n).1, mul_lt_of_lt_one_right hβ_pos (hscale_mem n).2⟩
  have hunion : Ioo x (x + α) ×ˢ Ioo (y - β) y =
      ⋃ n : ℕ, Ioo x (x + aseq n) ×ˢ Ioo (y - bseq n) y := by
    ext ⟨s, t⟩
    simp only [mem_prod, mem_Ioo, mem_iUnion]
    constructor
    · rintro ⟨⟨hxs, hsα⟩, ⟨hβt, hty⟩⟩
      have hds : 0 < x + α - s := sub_pos.mpr hsα
      have hdt : 0 < t - (y - β) := sub_pos.mpr hβt
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (α / (x + α - s))
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (β / (t - (y - β)))
      refine ⟨max n₁ n₂, ⟨hxs, ?_⟩, ⟨?_, hty⟩⟩
      · have h1 : α / ((↑(max n₁ n₂) : ℝ) + 2) < x + α - s := by
          have : (n₁ : ℝ) < (↑(max n₁ n₂) : ℝ) + 2 := by
            have : (n₁ : ℝ) ≤ (↑(max n₁ n₂) : ℝ) := by exact_mod_cast le_max_left n₁ n₂
            linarith
          rw [div_lt_iff₀ (by positivity)]
          have h1' := (div_lt_iff₀ hds).mp hn₁
          nlinarith
        have h_eq : α * (1 - 1 / ((↑(max n₁ n₂) : ℝ) + 2)) =
            α - α / ((↑(max n₁ n₂) : ℝ) + 2) := by ring
        dsimp [aseq]; linarith
      · have h2 : β / ((↑(max n₁ n₂) : ℝ) + 2) < t - (y - β) := by
          have : (n₂ : ℝ) < (↑(max n₁ n₂) : ℝ) + 2 := by
            have : (n₂ : ℝ) ≤ (↑(max n₁ n₂) : ℝ) := by exact_mod_cast le_max_right n₁ n₂
            linarith
          rw [div_lt_iff₀ (by positivity)]
          have h2' := (div_lt_iff₀ hdt).mp hn₂
          nlinarith
        have h_eq : β * (1 - 1 / ((↑(max n₁ n₂) : ℝ) + 2)) =
            β - β / ((↑(max n₁ n₂) : ℝ) + 2) := by ring
        dsimp [bseq]; linarith
    · rintro ⟨n, ⟨hxs, hsn⟩, ⟨htn, hty⟩⟩
      exact ⟨⟨hxs, hsn.trans (by linarith [(ha_mem n).2])⟩,
        ⟨by linarith [(hb_mem n).2], hty⟩⟩
  rw [hunion]
  have hmono_sets : Monotone fun n ↦ Ioo x (x + aseq n) ×ˢ Ioo (y - bseq n) y :=
    fun m n hmn ↦ prod_mono (Ioo_subset_Ioo_right (by linarith [ha_mono hmn]))
      (Ioo_subset_Ioo_left (by linarith [hb_mono hmn]))
  rw [setLIntegral_iUnion_of_directed _ hmono_sets.directed_le]
  exact iSup_le fun n ↦
    lintegral_antitoneOn_Ioo_rearrangement_sub hxy hA hB hAx hBy hdisj hφ₀_anti hφ₀_meas
      hφ₀_fin (ha_mem n).1 (ha_mem n).2 (hb_mem n).1 (hb_mem n).2

/-- Specialization of `lintegral_antitoneOn_Ioo_rearrangement` to the $H^{1/2}$ Slobodeckij
kernel `(s - t)⁻²`. -/
theorem lintegral_inv_sq_rearrangement_Ioo {x y : ℝ} (hxy : x < y)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAx : A ⊆ Ioo x y) (hBy : B ⊆ Ioo x y) (hdisj : Disjoint A B) :
    ∫⁻ s in Ioo x (x + (volume A).toReal),
        ∫⁻ t in Ioo (y - (volume B).toReal) y, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ ≤
      ∫⁻ s in A, ∫⁻ t in B, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ := by
  have h_eq : ∀ s t : ℝ, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ = (ENNReal.ofReal (|s - t| ^ 2))⁻¹ :=
    fun s t ↦ by rw [sq_abs]
  simp_rw [h_eq]
  refine lintegral_antitoneOn_Ioo_rearrangement hxy hA hB hAx hBy hdisj
    (φ := fun r : ℝ ↦ (ENNReal.ofReal (r ^ 2))⁻¹) ?_ ?_
  · intro r₁ hr₁ r₂ _ hr
    rw [ENNReal.inv_le_inv]
    exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [mem_Ioi.mp hr₁]) hr)
  · intro r hr
    exact ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mem_Ioi.mp hr))))

end ContinuousRearrangement

/-! ### Exact separated and endpoint double integrals for inverse-square kernels -/

section ExactIntegrals

/-- Exact closed-form evaluation of `∫⁻ s in Ioo u₀ u₁, ∫⁻ t in Ioo v₀ v₁, (s - t)⁻²` for
strictly separated intervals (`u₀ ≤ u₁ < v₀ ≤ v₁`). -/
theorem lintegral_Ioo_separated_inv_sq {u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ ≤ u₁) (huv : u₁ < v₀) (hv : v₀ ≤ v₁) :
    ∫⁻ s in Ioo u₀ u₁, ∫⁻ t in Ioo v₀ v₁, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ =
      ENNReal.ofReal (Real.log (((v₀ - u₀) * (v₁ - u₁)) / ((v₁ - u₀) * (v₀ - u₁)))) := by
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · have hratio : ((v₀ - u₀) * (v₁ - u₀)) / ((v₁ - u₀) * (v₀ - u₀)) = 1 := by
      field_simp [sub_ne_zero.mpr huv.ne', sub_ne_zero.mpr (huv.trans_le hv).ne']
    simp [hratio]
  rcases eq_or_lt_of_le hv with rfl | hv_lt
  · have hratio : ((v₀ - u₀) * (v₀ - u₁)) / ((v₀ - u₀) * (v₀ - u₁)) = 1 := by
      field_simp [sub_ne_zero.mpr huv.ne', sub_ne_zero.mpr (hu_lt.trans huv).ne']
    simp [hratio]
  have hinner : ∀ s ∈ Ioo u₀ u₁,
      ∫⁻ t in Ioo v₀ v₁, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ =
        ENNReal.ofReal ((v₀ - s)⁻¹ - (v₁ - s)⁻¹) := fun s hs ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ ((s - t) ^ 2)⁻¹) (Icc v₀ v₁) := by
      refine ContinuousOn.inv₀
        ((continuous_const.sub continuous_id).pow 2).continuousOn fun t ht ↦ ?_
      exact pow_ne_zero 2 (sub_ne_zero.mpr (by linarith [ht.1, hs.2]))
    have hint : IntervalIntegrable (fun t : ℝ ↦ ((s - t) ^ 2)⁻¹) volume v₀ v₁ :=
      hcont.intervalIntegrable_of_Icc hv_lt.le
    have hderiv : ∀ t ∈ Icc v₀ v₁,
        HasDerivAt (fun t : ℝ ↦ -(t - s)⁻¹) (((s - t) ^ 2)⁻¹) t := fun t ht ↦ by
      have hts : t - s ≠ 0 := by linarith [ht.1, hs.2]
      have h2 := ((hasDerivAt_id' t).sub_const s |>.inv hts).neg
      convert h2 using 1
      rw [show (s - t) ^ 2 = (t - s) ^ 2 by ring]; field_simp [hts]
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (by simpa [Set.uIcc_of_le hv_lt.le] using ht)) hint
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc v₀ v₁)] fun t : ℝ ↦ ((s - t) ^ 2)⁻¹ :=
      Eventually.of_forall fun _ ↦ inv_nonneg.mpr (sq_nonneg _)
    have heq_ofReal : ∫⁻ t in Ioc v₀ v₁, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ =
        ∫⁻ t in Ioc v₀ v₁, ENNReal.ofReal (((s - t) ^ 2)⁻¹) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        (ENNReal.ofReal_inv_of_pos (sq_pos_of_ne_zero (by linarith [ht.1, hs.2]))).symm
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, heq_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint.1 hnonneg,
      ← intervalIntegral.integral_of_le hv_lt.le, hval]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have houter_cont : ContinuousOn (fun s : ℝ ↦ (v₀ - s)⁻¹ - (v₁ - s)⁻¹) (Icc u₀ u₁) :=
    (ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
        fun _ hs ↦ by dsimp; linarith [hs.2]).sub
      (ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
        fun _ hs ↦ by dsimp; linarith [hs.2])
  have houter_int : IntervalIntegrable (fun s : ℝ ↦ (v₀ - s)⁻¹ - (v₁ - s)⁻¹) volume u₀ u₁ :=
    houter_cont.intervalIntegrable_of_Icc hu_lt.le
  have houter_deriv : ∀ s ∈ Icc u₀ u₁,
      HasDerivAt (fun s : ℝ ↦ Real.log (v₁ - s) - Real.log (v₀ - s))
        ((v₀ - s)⁻¹ - (v₁ - s)⁻¹) s := fun s hs ↦ by
    have hv₀s : v₀ - s ≠ 0 := by linarith [hs.2]
    have hv₁s : v₁ - s ≠ 0 := by linarith [hs.2]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (v₁ - s)) (-1 / (v₁ - s)) s := by
      convert ((hasDerivAt_const s v₁).sub (hasDerivAt_id' s)).log hv₁s using 1
      dsimp; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (v₀ - s)) (-1 / (v₀ - s)) s := by
      convert ((hasDerivAt_const s v₀).sub (hasDerivAt_id' s)).log hv₀s using 1
      dsimp; ring
    convert h1.sub h2 using 1; ring
  have houter_val := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ houter_deriv s (by simpa [Set.uIcc_of_le hu_lt.le] using hs)) houter_int
  have houter_nonneg : 0 ≤ᵐ[volume.restrict (Ioc u₀ u₁)]
      fun s : ℝ ↦ (v₀ - s)⁻¹ - (v₁ - s)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact sub_nonneg.mpr (inv_anti₀ (by linarith [hs.2]) (by linarith [hv_lt]))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal houter_int.1 houter_nonneg,
    ← intervalIntegral.integral_of_le hu_lt.le, houter_val]
  congr 1
  have hv₀u₀ : 0 < v₀ - u₀ := by linarith
  have hv₁u₁ : 0 < v₁ - u₁ := by linarith
  have hv₁u₀ : 0 < v₁ - u₀ := by linarith
  have hv₀u₁ : 0 < v₀ - u₁ := by linarith
  calc (Real.log (v₁ - u₁) - Real.log (v₀ - u₁)) - (Real.log (v₁ - u₀) - Real.log (v₀ - u₀))
      = Real.log ((v₁ - u₁) / (v₀ - u₁)) - Real.log ((v₁ - u₀) / (v₀ - u₀)) := by
        rw [← Real.log_div hv₁u₁.ne' hv₀u₁.ne', ← Real.log_div hv₁u₀.ne' hv₀u₀.ne']
    _ = Real.log (((v₁ - u₁) / (v₀ - u₁)) / ((v₁ - u₀) / (v₀ - u₀))) := by
        rw [← Real.log_div (div_pos hv₁u₁ hv₀u₁).ne' (div_pos hv₁u₀ hv₀u₀).ne']
    _ = Real.log (((v₀ - u₀) * (v₁ - u₁)) / ((v₁ - u₀) * (v₀ - u₁))) := by
        congr 1; field_simp

/-- Exact closed-form evaluation of `∫⁻ s in Ioo u₀ u₁, ∫⁻ t in Ioo v₀ v₁, (s + t)⁻²` when
`0 < u₀ + v₀`. -/
theorem lintegral_Ioo_separated_add_inv_sq {u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ ≤ u₁) (huv : 0 < u₀ + v₀) (hv : v₀ ≤ v₁) :
    ∫⁻ s in Ioo u₀ u₁, ∫⁻ t in Ioo v₀ v₁, (ENNReal.ofReal ((s + t) ^ 2))⁻¹ =
      ENNReal.ofReal (Real.log (((u₀ + v₁) * (u₁ + v₀)) / ((u₀ + v₀) * (u₁ + v₁)))) := by
  have hneg : ∀ s, ∫⁻ t in Ioo v₀ v₁, (ENNReal.ofReal ((s + t) ^ 2))⁻¹ =
      ∫⁻ r in Ioo (-v₁) (-v₀), (ENNReal.ofReal ((s - r) ^ 2))⁻¹ := fun s ↦ by
    have hpre : (fun r : ℝ ↦ 0 - r) ⁻¹' Ioo v₀ v₁ = Ioo (-v₁) (-v₀) := by
      ext r; simp only [mem_preimage, mem_Ioo, zero_sub]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp : MeasurePreserving (fun r : ℝ ↦ 0 - r)
        (volume.restrict (Ioo (-v₁) (-v₀))) (volume.restrict (Ioo v₀ v₁)) := by
      simpa only [hpre] using
        (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0).restrict_preimage
          (measurableSet_Ioo (a := v₀) (b := v₁))
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.subLeft (0 : ℝ)).measurableEmbedding
      (fun t ↦ (ENNReal.ofReal ((s + t) ^ 2))⁻¹)]
    exact lintegral_congr fun r ↦ by simp [sub_eq_add_neg]
  simp_rw [hneg]
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · have hratio : ((u₀ + v₁) * (u₀ + v₀)) / ((u₀ + v₀) * (u₀ + v₁)) = 1 := by
      field_simp [huv.ne', (show 0 < u₀ + v₁ by linarith).ne']
    simp [hratio]
  have hpre_s : (fun s : ℝ ↦ 0 - s) ⁻¹' Ioo u₀ u₁ = Ioo (-u₁) (-u₀) := by
    ext s; simp only [mem_preimage, mem_Ioo, zero_sub]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp_s : MeasurePreserving (fun s : ℝ ↦ 0 - s)
      (volume.restrict (Ioo (-u₁) (-u₀))) (volume.restrict (Ioo u₀ u₁)) := by
    simpa only [hpre_s] using
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0).restrict_preimage
        (measurableSet_Ioo (a := u₀) (b := u₁))
  rw [← hmp_s.lintegral_comp_emb (MeasurableEquiv.subLeft (0 : ℝ)).measurableEmbedding
    (fun s ↦ ∫⁻ r in Ioo (-v₁) (-v₀), (ENNReal.ofReal ((s - r) ^ 2))⁻¹)]
  have hswap : ∫⁻ x in Ioo (-u₁) (-u₀),
        ∫⁻ r in Ioo (-v₁) (-v₀), (ENNReal.ofReal (((0 - x) - r) ^ 2))⁻¹ =
      ∫⁻ r in Ioo (-v₁) (-v₀),
        ∫⁻ x in Ioo (-u₁) (-u₀), (ENNReal.ofReal ((r - (0 - x)) ^ 2))⁻¹ := by
    have hm : Measurable fun p : ℝ × ℝ ↦ (ENNReal.ofReal (((0 - p.1) - p.2) ^ 2))⁻¹ :=
      (((measurable_const.sub measurable_fst).sub measurable_snd).pow_const 2).ennreal_ofReal.inv
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun r ↦ lintegral_congr fun x ↦ ?_
    rw [show r - (0 - x) = -((0 - x) - r) by ring, neg_sq]
  have hflip : ∀ r, ∫⁻ x in Ioo (-u₁) (-u₀), (ENNReal.ofReal ((r - (0 - x)) ^ 2))⁻¹ =
      ∫⁻ y in Ioo u₀ u₁, (ENNReal.ofReal ((r - y) ^ 2))⁻¹ := fun r ↦ by
    rw [← hmp_s.lintegral_comp_emb (MeasurableEquiv.subLeft (0 : ℝ)).measurableEmbedding
      (fun y ↦ (ENNReal.ofReal ((r - y) ^ 2))⁻¹)]
  simp_rw [hswap, hflip]
  rw [lintegral_Ioo_separated_inv_sq (neg_le_neg hv) (by linarith) hu_lt.le]
  congr 2; ring_nf

/-- Exact opposite-endpoint double integral for `(s - t)⁻²` on `(x, x + a) × (y - b, y)` when
`0 < a`, `0 < b`, and `a + b < y - x`. -/
theorem lintegral_Ioo_left_right_inv_sq {x y a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < y - x) :
    ∫⁻ s in Ioo x (x + a), ∫⁻ t in Ioo (y - b) y, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ =
      ENNReal.ofReal (Real.log (((y - x - a) * (y - x - b)) / ((y - x) * (y - x - a - b)))) := by
  rw [lintegral_Ioo_separated_inv_sq (by linarith) (by linarith) (by linarith)]
  congr 2; ring_nf

/-- Divergence to `⊤` of the opposite-endpoint double integral for `(s - t)⁻²` when
`0 < a`, `0 < b`, and `a + b = y - x`. -/
theorem lintegral_Ioo_left_right_inv_sq_eq_top {x y a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = y - x) :
    ∫⁻ s in Ioo x (x + a), ∫⁻ t in Ioo (y - b) y, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ = ⊤ := by
  rw [eq_top_iff]
  by_contra hlt
  have hne : ∫⁻ s in Ioo x (x + a), ∫⁻ t in Ioo (y - b) y, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ ≠ ⊤ :=
    ne_top_of_lt (not_le.mp hlt)
  set M := (∫⁻ s in Ioo x (x + a),
    ∫⁻ t in Ioo (y - b) y, (ENNReal.ofReal ((s - t) ^ 2))⁻¹).toReal + 1
  set ε := min (a / 2) (a * b / (a + b) * Real.exp (-M))
  have hε_pos : 0 < ε := lt_min (half_pos ha)
    (mul_pos (div_pos (mul_pos ha hb) (add_pos ha hb)) (Real.exp_pos (-M)))
  have hε_a : ε ≤ a / 2 := min_le_left _ _
  have hε_exp : ε ≤ a * b / (a + b) * Real.exp (-M) := min_le_right _ _
  set a' := a - ε
  have ha' : 0 < a' := by dsimp [a']; linarith
  have ha'b : a' + b < y - x := by dsimp [a']; linarith
  have h_sub := lintegral_Ioo_left_right_inv_sq ha' hb ha'b
  have hmono : ∫⁻ s in Ioo x (x + a'), ∫⁻ t in Ioo (y - b) y, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ ≤
      ∫⁻ s in Ioo x (x + a), ∫⁻ t in Ioo (y - b) y, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ :=
    lintegral_mono_set (Ioo_subset_Ioo_right (by dsimp [a']; linarith))
  have hratio : Real.exp M ≤ ((y - x - a') * (y - x - b)) / ((y - x) * (y - x - a' - b)) := by
    have hnum : a * b ≤ (y - x - a') * (y - x - b) := by
      have h1 : y - x - a' = b + ε := by dsimp [a']; linarith
      have h2 : y - x - b = a := by linarith
      rw [h1, h2]; nlinarith
    have hden : y - x - a' - b = ε := by dsimp [a']; linarith
    have hyx : y - x = a + b := hab.symm
    have h2 : (Real.exp (-M))⁻¹ ≤ (a * b) / ((a + b) * ε) := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos (-M)), div_mul_eq_mul_div,
        one_le_div (mul_pos (add_pos ha hb) hε_pos)]
      calc (a + b) * ε ≤ (a + b) * (a * b / (a + b) * Real.exp (-M)) :=
            mul_le_mul_of_nonneg_left hε_exp (add_pos ha hb).le
        _ = (a * b) * Real.exp (-M) := by field_simp [(add_pos ha hb).ne']
    rw [hyx] at hnum
    calc Real.exp M = (Real.exp (-M))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (a * b) / ((a + b) * ε) := h2
      _ ≤ ((y - x - a') * (y - x - b)) / ((y - x) * (y - x - a' - b)) := by
          rw [hden, hyx]
          exact div_le_div_of_nonneg_right hnum (mul_pos (add_pos ha hb) hε_pos).le
  have hM_le : ENNReal.ofReal M ≤
      ∫⁻ s in Ioo x (x + a), ∫⁻ t in Ioo (y - b) y, (ENNReal.ofReal ((s - t) ^ 2))⁻¹ := by
    refine le_trans ?_ (h_sub ▸ hmono)
    exact ENNReal.ofReal_le_ofReal
      (by rw [← Real.log_exp M]; exact Real.log_le_log (Real.exp_pos M) hratio)
  have hM_real : M ≤
      (∫⁻ s in Ioo x (x + a), ∫⁻ t in Ioo (y - b) y, (ENNReal.ofReal ((s - t) ^ 2))⁻¹).toReal := by
    have := ENNReal.toReal_mono hne hM_le
    rwa [ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := ∫⁻ s in Ioo x (x + a),
      ∫⁻ t in Ioo (y - b) y, (ENNReal.ofReal ((s - t) ^ 2))⁻¹)])] at this
  linarith

end ExactIntegrals

end MeasureTheory

end
