module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Order.Interval.Set.Basic

/-!
# Superlevel-Interval Rearrangement Inequalities for Interval Integrals

This module establishes bathtub-type rearrangement inequalities for Lebesgue interval integrals
on `ℝ`: among all subintervals of `[A, B]` of length at most `b₁ - a₁`, an interval `[a₁, b₁]`
forming a superlevel set `{x ∈ [A, B] | L ≤ f x}` (with `0 ≤ L`) maximizes `∫ x in a..b, f x`,
with strict inequality when integrating a strictly smaller function on a positive-length
subinterval.

## Main declarations

* `MeasureTheory.intervalIntegral_le_of_superlevel_Icc`:
  Superlevel-interval dominance `∫ x in a₂..b₂, f x ≤ ∫ x in a₁..b₁, f x` whenever
  `[a₁, b₁] ⊆ [A, B]` is a superlevel set of `f` at nonnegative level `L ≥ 0` and
  `b₂ - a₂ ≤ b₁ - a₁`.
* `MeasureTheory.intervalIntegral_lt_of_superlevel_Icc_of_lt`:
  Strict dominance `∫ x in a₂..b₂, g x < ∫ x in a₁..b₁, f x` when additionally `a₂ < b₂` and
  `g < f` pointwise on `Set.Icc a₂ b₂`.
* `MeasureTheory.intervalIntegral_le_of_levelSet_unimodal` and
  `MeasureTheory.intervalIntegral_lt_of_levelSet_unimodal`:
  Specializations to unimodal functions on `[A, B]` (monotone on `[A, m]` and antitone on
  `[m, B]`) and possibly boundary-clamped level-set intervals `[a₁, b₁]`.
-/

public section

namespace MeasureTheory

/-- Bathtub / superlevel-interval dominance for Lebesgue interval integrals: if `[a₁, b₁] ⊆ [A, B]`
is a superlevel set of `f` on `[A, B]` at level `L ≥ 0` (meaning `L ≤ f x` on `[a₁, b₁]` and
`f x ≤ L` on `[A, B] \ [a₁, b₁]`), then every subinterval `[a₂, b₂] ⊆ [A, B]` with
`b₂ - a₂ ≤ b₁ - a₁` satisfies `∫ x in a₂..b₂, f x ≤ ∫ x in a₁..b₁, f x`. -/
theorem intervalIntegral_le_of_superlevel_Icc {f : ℝ → ℝ} {A B a₁ b₁ a₂ b₂ L : ℝ}
    (hAa₁ : A ≤ a₁) (ha₁b₁ : a₁ ≤ b₁) (hb₁B : b₁ ≤ B)
    (hAa₂ : A ≤ a₂) (ha₂b₂ : a₂ ≤ b₂) (hb₂B : b₂ ≤ B)
    (hf : IntervalIntegrable f volume A B) (hL : 0 ≤ L)
    (hSuper : ∀ x ∈ Set.Icc a₁ b₁, L ≤ f x)
    (hSub : ∀ x ∈ Set.Icc A B \ Set.Icc a₁ b₁, f x ≤ L)
    (hLen : b₂ - a₂ ≤ b₁ - a₁) :
    (∫ x in a₂..b₂, f x) ≤ ∫ x in a₁..b₁, f x := by
  have hAB : A ≤ B := hAa₁.trans (ha₁b₁.trans hb₁B)
  have hfOn : IntegrableOn f (Set.Icc A B) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mp hf
  let S₁ : Set ℝ := Set.Icc a₁ b₁
  let S₂ : Set ℝ := Set.Icc a₂ b₂
  have hPt :
      ∀ x ∈ Set.Icc A B,
        S₂.indicator (fun t ↦ f t - L) x ≤ S₁.indicator (fun t ↦ f t - L) x := by
    intro x hx
    by_cases hx1 : x ∈ S₁ <;> by_cases hx2 : x ∈ S₂
    · simp [S₁, S₂, hx1, hx2]
    · simp only [S₁, S₂, hx1, hx2, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true]
      exact sub_nonneg.mpr (hSuper x hx1)
    · simp only [S₁, S₂, hx1, hx2, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true]
      exact sub_nonpos.mpr (hSub x ⟨hx, hx1⟩)
    · simp [S₁, S₂, hx1, hx2]
  have hSubInt : IntegrableOn (fun t ↦ f t - L) (Set.Icc A B) volume :=
    hfOn.sub continuousOn_const.integrableOn_Icc
  have hInd1 : IntegrableOn (S₁.indicator (fun t ↦ f t - L)) (Set.Icc A B) volume :=
    hSubInt.indicator measurableSet_Icc
  have hInd2 : IntegrableOn (S₂.indicator (fun t ↦ f t - L)) (Set.Icc A B) volume :=
    hSubInt.indicator measurableSet_Icc
  have hMono :
      (∫ x in Set.Icc A B, S₂.indicator (fun t ↦ f t - L) x) ≤
        ∫ x in Set.Icc A B, S₁.indicator (fun t ↦ f t - L) x :=
    setIntegral_mono_on hInd2 hInd1 measurableSet_Icc hPt
  have hRewrite :
      ∀ (a b : ℝ), A ≤ a → a ≤ b → b ≤ B →
        (∫ x in Set.Icc A B, (Set.Icc a b).indicator (fun t ↦ f t - L) x) =
          (∫ x in a..b, f x) - L * (b - a) := by
    intro a b hAa hab hbB
    have hSub : Set.Icc a b ⊆ Set.Icc A B := Set.Icc_subset_Icc hAa hbB
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hSub]
    have hfSub : IntegrableOn f (Set.Icc a b) volume := hfOn.mono_set hSub
    have hLSub : IntegrableOn (fun _ : ℝ ↦ L) (Set.Icc a b) volume :=
      continuousOn_const.integrableOn_Icc
    have hDiff :
        (∫ x in Set.Icc a b, f x - L) =
          (∫ x in Set.Icc a b, f x) - ∫ _ in Set.Icc a b, L :=
      integral_sub hfSub hLSub
    rw [hDiff, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    ring
  rw [hRewrite a₁ b₁ hAa₁ ha₁b₁ hb₁B, hRewrite a₂ b₂ hAa₂ ha₂b₂ hb₂B] at hMono
  have hLenMul : L * (b₂ - a₂) ≤ L * (b₁ - a₁) := mul_le_mul_of_nonneg_left hLen hL
  linarith

/-- Strict superlevel-interval dominance: under the hypotheses of
`intervalIntegral_le_of_superlevel_Icc`, if `a₂ < b₂` and `g < f` pointwise on `Set.Icc a₂ b₂`
with `g` interval-integrable on `[a₂, b₂]`, then
`∫ x in a₂..b₂, g x < ∫ x in a₁..b₁, f x`. -/
theorem intervalIntegral_lt_of_superlevel_Icc_of_lt {f g : ℝ → ℝ} {A B a₁ b₁ a₂ b₂ L : ℝ}
    (hAa₁ : A ≤ a₁) (ha₁b₁ : a₁ ≤ b₁) (hb₁B : b₁ ≤ B)
    (hAa₂ : A ≤ a₂) (ha₂b₂ : a₂ < b₂) (hb₂B : b₂ ≤ B)
    (hf : IntervalIntegrable f volume A B) (hg : IntervalIntegrable g volume a₂ b₂)
    (hL : 0 ≤ L)
    (hSuper : ∀ x ∈ Set.Icc a₁ b₁, L ≤ f x)
    (hSub : ∀ x ∈ Set.Icc A B \ Set.Icc a₁ b₁, f x ≤ L)
    (hgf : ∀ x ∈ Set.Icc a₂ b₂, g x < f x)
    (hLen : b₂ - a₂ ≤ b₁ - a₁) :
    (∫ x in a₂..b₂, g x) < ∫ x in a₁..b₁, f x := by
  have hAB : A ≤ B := hAa₁.trans (ha₁b₁.trans hb₁B)
  have hfAll : IntegrableOn f (Set.Icc A B) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mp hf
  have hfOn : IntegrableOn f (Set.Icc a₂ b₂) volume :=
    hfAll.mono_set (Set.Icc_subset_Icc hAa₂ hb₂B)
  have hgOn : IntegrableOn g (Set.Icc a₂ b₂) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha₂b₂.le).mp hg
  have hDiffOn : IntegrableOn (fun x ↦ f x - g x) (Set.Icc a₂ b₂) volume := hfOn.sub hgOn
  have hDiffIoc : IntegrableOn (fun x ↦ f x - g x) (Set.Ioc a₂ b₂) volume :=
    hDiffOn.mono_set Set.Ioc_subset_Icc_self
  have hPosAe : 0 ≤ᵐ[volume.restrict (Set.Ioc a₂ b₂)] fun x ↦ f x - g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mpr (hgf x (Set.Ioc_subset_Icc_self hx)).le
  have hSupp :
      Function.support (fun x ↦ f x - g x) ∩ Set.Ioc a₂ b₂ = Set.Ioc a₂ b₂ := by
    ext x
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Set.mem_Ioc, and_iff_right_iff_imp]
    intro hx
    exact sub_ne_zero.mpr (hgf x (Set.Ioc_subset_Icc_self hx)).ne'
  have hVolPos : 0 < volume (Set.Ioc a₂ b₂) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha₂b₂)
  have hIntPos : 0 < ∫ x in Set.Ioc a₂ b₂, f x - g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hPosAe hDiffIoc, hSupp]
    exact hVolPos
  have hSubEq :
      (∫ x in Set.Ioc a₂ b₂, f x - g x) =
        (∫ x in Set.Ioc a₂ b₂, f x) - ∫ x in Set.Ioc a₂ b₂, g x :=
    integral_sub (hfOn.mono_set Set.Ioc_subset_Icc_self) (hgOn.mono_set Set.Ioc_subset_Icc_self)
  rw [← intervalIntegral.integral_of_le ha₂b₂.le] at hIntPos
  simp_rw [← intervalIntegral.integral_of_le ha₂b₂.le] at hSubEq
  have hStrict : (∫ x in a₂..b₂, g x) < ∫ x in a₂..b₂, f x := by linarith
  exact hStrict.trans_le
    (intervalIntegral_le_of_superlevel_Icc hAa₁ ha₁b₁ hb₁B hAa₂ ha₂b₂.le hb₂B hf hL
      hSuper hSub hLen)

private theorem superlevel_Icc_of_levelSet_unimodal {f : ℝ → ℝ} {A m B a₁ b₁ L : ℝ}
    (hAa₁ : A ≤ a₁) (ha₁m : a₁ ≤ m) (hmb₁ : m ≤ b₁) (hb₁B : b₁ ≤ B)
    (hMono : MonotoneOn f (Set.Icc A m)) (hAnti : AntitoneOn f (Set.Icc m B))
    (hLeft : (a₁ = A ∧ L ≤ f A) ∨ f a₁ = L)
    (hRight : (b₁ = B ∧ L ≤ f B) ∨ f b₁ = L) :
    (∀ x ∈ Set.Icc a₁ b₁, L ≤ f x) ∧ (∀ x ∈ Set.Icc A B \ Set.Icc a₁ b₁, f x ≤ L) := by
  have ha₁L : L ≤ f a₁ := by
    rcases hLeft with ⟨rfl, hA⟩ | ha₁
    · exact hA
    · exact ha₁.ge
  have hb₁L : L ≤ f b₁ := by
    rcases hRight with ⟨rfl, hB⟩ | hb₁
    · exact hB
    · exact hb₁.ge
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases le_total x m with hxm | hmx
    · exact ha₁L.trans (hMono ⟨hAa₁, ha₁m⟩ ⟨hAa₁.trans hx.1, hxm⟩ hx.1)
    · exact hb₁L.trans (hAnti ⟨hmx, hx.2.trans hb₁B⟩ ⟨hmb₁, hb₁B⟩ hx.2)
  · rintro x ⟨hx, hxNot⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxNot
    rcases hxNot with hxa₁ | hb₁x
    · have ha₁Ne : a₁ ≠ A := fun hEq ↦ by linarith [hx.1]
      have hfa₁ : f a₁ = L := by
        rcases hLeft with ⟨hEq, _⟩ | hEq
        · exact absurd hEq ha₁Ne
        · exact hEq
      exact (hMono ⟨hx.1, hxa₁.le.trans ha₁m⟩ ⟨hAa₁, ha₁m⟩ hxa₁.le).trans hfa₁.le
    · have hb₁Ne : b₁ ≠ B := fun hEq ↦ by linarith [hx.2]
      have hfb₁ : f b₁ = L := by
        rcases hRight with ⟨hEq, _⟩ | hEq
        · exact absurd hEq hb₁Ne
        · exact hEq
      exact (hAnti ⟨hmb₁, hb₁B⟩ ⟨hmb₁.trans hb₁x.le, hx.2⟩ hb₁x.le).trans hfb₁.le

/-- Unimodal level-set dominance: if `f` is monotone on `[A, m]` and antitone on `[m, B]`, and
`[a₁, b₁]` (`A ≤ a₁ ≤ m ≤ b₁ ≤ B`) is a (possibly boundary-clamped) superlevel interval at
level `L ≥ 0`, then any subinterval `[a₂, b₂] ⊆ [A, B]` with `b₂ - a₂ ≤ b₁ - a₁` satisfies
`∫ x in a₂..b₂, f x ≤ ∫ x in a₁..b₁, f x`. -/
theorem intervalIntegral_le_of_levelSet_unimodal {f : ℝ → ℝ} {A m B a₁ b₁ a₂ b₂ L : ℝ}
    (hAa₁ : A ≤ a₁) (ha₁m : a₁ ≤ m) (hmb₁ : m ≤ b₁) (hb₁B : b₁ ≤ B)
    (hAa₂ : A ≤ a₂) (ha₂b₂ : a₂ ≤ b₂) (hb₂B : b₂ ≤ B)
    (hf : IntervalIntegrable f volume A B) (hL : 0 ≤ L)
    (hMono : MonotoneOn f (Set.Icc A m)) (hAnti : AntitoneOn f (Set.Icc m B))
    (hLeft : (a₁ = A ∧ L ≤ f A) ∨ f a₁ = L)
    (hRight : (b₁ = B ∧ L ≤ f B) ∨ f b₁ = L)
    (hLen : b₂ - a₂ ≤ b₁ - a₁) :
    (∫ x in a₂..b₂, f x) ≤ ∫ x in a₁..b₁, f x := by
  rcases superlevel_Icc_of_levelSet_unimodal hAa₁ ha₁m hmb₁ hb₁B hMono hAnti hLeft hRight with
    ⟨hSuper, hSub⟩
  exact intervalIntegral_le_of_superlevel_Icc hAa₁ (ha₁m.trans hmb₁) hb₁B
    hAa₂ ha₂b₂ hb₂B hf hL hSuper hSub hLen

/-- Strict unimodal level-set dominance: under the hypotheses of
`intervalIntegral_le_of_levelSet_unimodal`, if `a₂ < b₂` and `g < f` pointwise on `Set.Icc a₂ b₂`
with `g` interval-integrable on `[a₂, b₂]`, then
`∫ x in a₂..b₂, g x < ∫ x in a₁..b₁, f x`. -/
theorem intervalIntegral_lt_of_levelSet_unimodal {f g : ℝ → ℝ} {A m B a₁ b₁ a₂ b₂ L : ℝ}
    (hAa₁ : A ≤ a₁) (ha₁m : a₁ ≤ m) (hmb₁ : m ≤ b₁) (hb₁B : b₁ ≤ B)
    (hAa₂ : A ≤ a₂) (ha₂b₂ : a₂ < b₂) (hb₂B : b₂ ≤ B)
    (hf : IntervalIntegrable f volume A B) (hg : IntervalIntegrable g volume a₂ b₂)
    (hL : 0 ≤ L)
    (hMono : MonotoneOn f (Set.Icc A m)) (hAnti : AntitoneOn f (Set.Icc m B))
    (hLeft : (a₁ = A ∧ L ≤ f A) ∨ f a₁ = L)
    (hRight : (b₁ = B ∧ L ≤ f B) ∨ f b₁ = L)
    (hgf : ∀ x ∈ Set.Icc a₂ b₂, g x < f x)
    (hLen : b₂ - a₂ ≤ b₁ - a₁) :
    (∫ x in a₂..b₂, g x) < ∫ x in a₁..b₁, f x := by
  rcases superlevel_Icc_of_levelSet_unimodal hAa₁ ha₁m hmb₁ hb₁B hMono hAnti hLeft hRight with
    ⟨hSuper, hSub⟩
  exact intervalIntegral_lt_of_superlevel_Icc_of_lt hAa₁ (ha₁m.trans hmb₁) hb₁B
    hAa₂ ha₂b₂ hb₂B hf hg hL hSuper hSub hgf hLen

end MeasureTheory
