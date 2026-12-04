module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Measure-Disjoint Translation Tilings, Real Greatest Common Divisor, and Translation Continuity

Formalizes one-dimensional measure-disjoint translation tilings of subsets of $\mathbb{R}$,
periodic tiling bases, common divisors and the real greatest common divisor of subsets of
$\mathbb{R}$, and continuity of Lebesgue measure for translated intersections and unions.

## Main declarations

- `MeasureTheory.IsMeasureTiling`, `MeasureTheory.IsMeasureTilingWithBasis`,
  `MeasureTheory.IsPeriodicMeasureTiling`, `MeasureTheory.injOn_vadd_of_isCompact_of_volume_pos`,
  `MeasureTheory.IsMeasureTiling.existsUnique_basis_of_isCompact_of_volume_pos`,
  `MeasureTheory.isPeriodicMeasureTiling_Ico_int`
- `GeometricMeasureTheory.HasPeriod`, `GeometricMeasureTheory.IsPeriodic`,
  `GeometricMeasureTheory.IsCommonDivisor`, `GeometricMeasureTheory.realGcd`,
  `GeometricMeasureTheory.realGcd_pos`, `GeometricMeasureTheory.realGcd_isCommonDivisor`,
  `GeometricMeasureTheory.le_realGcd`,
  `GeometricMeasureTheory.isCommonDivisor_iff_exists_int_mul_realGcd`,
  `GeometricMeasureTheory.exists_int_linear_comb_eq_realGcd`,
  `GeometricMeasureTheory.realGcd_pair_natCast`
- `MeasureTheory.measureReal_inter_vadd_continuous`,
  `MeasureTheory.measureReal_iInter_vadd_continuous`,
  `MeasureTheory.measureReal_iUnion_vadd_inter_continuous`

## Source correspondence

- J. C. Lagarias and Y. Wang, *Tiling the line with translates of one tile*, Invent. Math. 124
  (1996), 341--365.
-/

public section

open Filter Set
open scoped ENNReal Pointwise Topology symmDiff

/-! ### Periodicity and Common Divisors on `Set ℝ` -/

namespace GeometricMeasureTheory

/-- A subset $B \subseteq \mathbb{R}$ *has period* $t \in \mathbb{R}$ if translating $B$ by $t$
leaves $B$ invariant, i.e., $(x \mapsto x + t) '' B = B$. -/
def HasPeriod (B : Set ℝ) (t : ℝ) : Prop :=
  (fun x : ℝ ↦ x + t) '' B = B

/-- Definitional unfolding of `GeometricMeasureTheory.HasPeriod`. -/
theorem hasPeriod_def (B : Set ℝ) (t : ℝ) :
    HasPeriod B t = ((fun x : ℝ ↦ x + t) '' B = B) := by rfl

/-- Characterization of `GeometricMeasureTheory.HasPeriod` by invariance under right
translation. -/
@[simp, grind =]
theorem hasPeriod_iff {B : Set ℝ} {t : ℝ} :
    HasPeriod B t ↔ (fun x : ℝ ↦ x + t) '' B = B := by exact Iff.rfl

/-- Membership invariance for a set with period $t$. -/
theorem HasPeriod.mem_iff {B : Set ℝ} {t : ℝ} (h : HasPeriod B t) (x : ℝ) :
    x + t ∈ B ↔ x ∈ B := by
  constructor
  · intro hxt
    have hxt' : x + t ∈ (fun y : ℝ ↦ y + t) '' B := by rwa [h]
    rcases hxt' with ⟨y, hy, hyx⟩
    have : y = x := add_right_cancel hyx
    rwa [← this]
  · intro hx
    rw [← h]
    exact ⟨x, hx, rfl⟩

/-- A subset $B \subseteq \mathbb{R}$ has period $t$ if and only if $x + t \in B \iff x \in B$
for all $x \in \mathbb{R}$. -/
theorem hasPeriod_iff_forall_mem {B : Set ℝ} {t : ℝ} :
    HasPeriod B t ↔ ∀ x : ℝ, x + t ∈ B ↔ x ∈ B := by
  refine ⟨fun h x ↦ h.mem_iff x, fun h ↦ ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).mpr hx
  · intro hy
    refine ⟨y - t, (h (y - t)).mp ?_, sub_add_cancel y t⟩
    simpa only [sub_add_cancel] using hy

/-- Every subset of $\mathbb{R}$ has period $0$. -/
theorem hasPeriod_zero (B : Set ℝ) : HasPeriod B 0 := by
  rw [hasPeriod_iff_forall_mem]
  intro x
  rw [add_zero]

/-- If $B \subseteq \mathbb{R}$ has period $t$, then $B$ has period $-t$. -/
theorem HasPeriod.neg {B : Set ℝ} {t : ℝ} (h : HasPeriod B t) : HasPeriod B (-t) := by
  rw [hasPeriod_iff_forall_mem] at h ⊢
  intro x
  have h1 := h (x + -t)
  rw [neg_add_cancel_right] at h1
  exact h1.symm

/-- Negating a period preserves the period property. -/
theorem hasPeriod_neg_iff {B : Set ℝ} {t : ℝ} : HasPeriod B (-t) ↔ HasPeriod B t :=
  ⟨fun h ↦ neg_neg t ▸ h.neg, HasPeriod.neg⟩

/-- The sum of two periods of $B \subseteq \mathbb{R}$ is again a period of $B$. -/
theorem HasPeriod.add {B : Set ℝ} {t₁ t₂ : ℝ} (h₁ : HasPeriod B t₁) (h₂ : HasPeriod B t₂) :
    HasPeriod B (t₁ + t₂) := by
  rw [hasPeriod_iff_forall_mem] at h₁ h₂ ⊢
  intro x
  rw [← add_assoc, h₂ (x + t₁), h₁ x]

/-- The difference of two periods of $B \subseteq \mathbb{R}$ is again a period of $B$. -/
theorem HasPeriod.sub {B : Set ℝ} {t₁ t₂ : ℝ} (h₁ : HasPeriod B t₁) (h₂ : HasPeriod B t₂) :
    HasPeriod B (t₁ - t₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Every natural-number multiple of a period of $B \subseteq \mathbb{R}$ is a period of $B$. -/
theorem HasPeriod.nsmul {B : Set ℝ} {t : ℝ} (h : HasPeriod B t) (n : ℕ) :
    HasPeriod B (n • t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact ih.add h

/-- Every integer multiple of a period of $B \subseteq \mathbb{R}$ is a period of $B$. -/
theorem HasPeriod.zsmul {B : Set ℝ} {t : ℝ} (h : HasPeriod B t) (k : ℤ) :
    HasPeriod B (k • t) := by
  cases k with
  | ofNat n => simpa using h.nsmul n
  | negSucc n =>
    rw [negSucc_zsmul]
    exact (h.nsmul (n + 1)).neg

/-- A subset $B \subseteq \mathbb{R}$ is *periodic* if there exists a nonzero $t \in \mathbb{R}$
such that $(x \mapsto x + t) '' B = B$. -/
def IsPeriodic (B : Set ℝ) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ ((fun x : ℝ ↦ x + t) '' B = B)

/-- Definitional unfolding of `GeometricMeasureTheory.IsPeriodic`. -/
theorem isPeriodic_def (B : Set ℝ) :
    IsPeriodic B = ∃ t : ℝ, t ≠ 0 ∧ ((fun x : ℝ ↦ x + t) '' B = B) := by rfl

/-- Characterization of `GeometricMeasureTheory.IsPeriodic` by existence of a nonzero translation
symmetry. -/
@[simp, grind =]
theorem isPeriodic_iff {B : Set ℝ} :
    IsPeriodic B ↔ ∃ t : ℝ, t ≠ 0 ∧ ((fun x : ℝ ↦ x + t) '' B = B) := by exact Iff.rfl

/-- Characterization of `GeometricMeasureTheory.IsPeriodic` in terms of
`GeometricMeasureTheory.HasPeriod`. -/
theorem isPeriodic_iff_exists_hasPeriod {B : Set ℝ} :
    IsPeriodic B ↔ ∃ t : ℝ, t ≠ 0 ∧ HasPeriod B t := by exact Iff.rfl

/-- A real number $\delta \in \mathbb{R}$ is a *common divisor* of $S \subseteq \mathbb{R}$ if
every $s \in S$ is an integer multiple of $\delta$. -/
def IsCommonDivisor (δ : ℝ) (S : Set ℝ) : Prop :=
  ∀ s ∈ S, ∃ k : ℤ, s = δ * k

/-- Definitional unfolding of `GeometricMeasureTheory.IsCommonDivisor`. -/
theorem isCommonDivisor_def (δ : ℝ) (S : Set ℝ) :
    IsCommonDivisor δ S = ∀ s ∈ S, ∃ k : ℤ, s = δ * k := by rfl

/-- Characterization of `GeometricMeasureTheory.IsCommonDivisor` by integer divisibility in
$\mathbb{R}$. -/
@[simp, grind =]
theorem isCommonDivisor_iff {δ : ℝ} {S : Set ℝ} :
    IsCommonDivisor δ S ↔ ∀ s ∈ S, ∃ k : ℤ, s = δ * k := by exact Iff.rfl

/-- Zero is a common divisor of $S \subseteq \mathbb{R}$ if and only if $S \subseteq \{0\}$. -/
theorem isCommonDivisor_zero (S : Set ℝ) : IsCommonDivisor 0 S ↔ S ⊆ {0} := by
  simp [IsCommonDivisor, subset_def]

/-- Every real number is a common divisor of the empty set. -/
theorem isCommonDivisor_empty (δ : ℝ) : IsCommonDivisor δ (∅ : Set ℝ) := by
  simp [IsCommonDivisor]

/-- Negating a common divisor preserves the common-divisor property. -/
theorem IsCommonDivisor.neg {δ : ℝ} {S : Set ℝ} (h : IsCommonDivisor δ S) :
    IsCommonDivisor (-δ) S := by
  intro s hs
  rcases h s hs with ⟨k, rfl⟩
  refine ⟨-k, ?_⟩
  push_cast
  ring

/-- Negating $\delta$ preserves `GeometricMeasureTheory.IsCommonDivisor δ S`. -/
theorem isCommonDivisor_neg_iff {δ : ℝ} {S : Set ℝ} :
    IsCommonDivisor (-δ) S ↔ IsCommonDivisor δ S :=
  ⟨fun h ↦ neg_neg δ ▸ h.neg, IsCommonDivisor.neg⟩

/-- If $\delta$ is a common divisor of $S_2$ and $S_1 \subseteq S_2$, then $\delta$ is a common
divisor of $S_1$. -/
theorem IsCommonDivisor.mono {δ : ℝ} {S₁ S₂ : Set ℝ} (h : IsCommonDivisor δ S₂)
    (hsub : S₁ ⊆ S₂) : IsCommonDivisor δ S₁ :=
  fun s hs ↦ h s (hsub hs)

/-- Any common divisor of $S \subseteq \mathbb{R}$ divides all pairwise differences of elements
from a subset $S' \subseteq S$. -/
theorem IsCommonDivisor.sub_of_subset {δ : ℝ} {S S' : Set ℝ} (h : IsCommonDivisor δ S)
    (hsub : S' ⊆ S) :
    IsCommonDivisor δ {x : ℝ | ∃ s₁ ∈ S', ∃ s₂ ∈ S', x = s₁ - s₂} := by
  rintro x ⟨s₁, hs₁, s₂, hs₂, rfl⟩
  rcases h s₁ (hsub hs₁) with ⟨k₁, rfl⟩
  rcases h s₂ (hsub hs₂) with ⟨k₂, rfl⟩
  refine ⟨k₁ - k₂, ?_⟩
  push_cast
  ring

/-- The *real greatest common divisor* of $S \subseteq \mathbb{R}$, defined as the supremum of all
positive common divisors of $S$. -/
noncomputable def realGcd (S : Set ℝ) : ℝ :=
  sSup {δ : ℝ | 0 < δ ∧ IsCommonDivisor δ S}

/-- Definitional unfolding of `GeometricMeasureTheory.realGcd`. -/
theorem realGcd_def (S : Set ℝ) :
    realGcd S = sSup {δ : ℝ | 0 < δ ∧ IsCommonDivisor δ S} := by rfl

private lemma realGcd_set_nonempty {S : Set ℝ} (hex : ∃ δ > 0, IsCommonDivisor δ S) :
    {δ : ℝ | 0 < δ ∧ IsCommonDivisor δ S}.Nonempty := by
  rcases hex with ⟨δ, hδ, hS⟩
  exact ⟨δ, hδ, hS⟩

private lemma realGcd_set_bddAbove {S : Set ℝ} (hne : ∃ s ∈ S, s ≠ 0) :
    BddAbove {δ : ℝ | 0 < δ ∧ IsCommonDivisor δ S} := by
  rcases hne with ⟨s₀, hs₀, hs₀_ne⟩
  refine ⟨|s₀|, ?_⟩
  rintro δ ⟨hδ, hS⟩
  rcases hS s₀ hs₀ with ⟨k, rfl⟩
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp at hs₀_ne
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    exact_mod_cast this
  calc
    δ = δ * 1 := (mul_one δ).symm
    _ ≤ δ * |(k : ℝ)| := mul_le_mul_of_nonneg_left hk_abs hδ.le
    _ = |δ * (k : ℝ)| := by rw [abs_mul, abs_of_pos hδ]

/-- Any positive common divisor of a set $S \subseteq \mathbb{R}$ containing a nonzero element is
bounded above by `realGcd S`. -/
theorem le_realGcd {S : Set ℝ} (hne : ∃ s ∈ S, s ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hS : IsCommonDivisor δ S) : δ ≤ realGcd S :=
  le_csSup (realGcd_set_bddAbove hne) ⟨hδ, hS⟩

/-- If $S \subseteq \mathbb{R}$ contains a nonzero element and admits a positive common divisor,
then `realGcd S` is strictly positive. -/
theorem realGcd_pos {S : Set ℝ} (hne : ∃ s ∈ S, s ≠ 0) (hex : ∃ δ > 0, IsCommonDivisor δ S) :
    0 < realGcd S := by
  rcases hex with ⟨δ, hδ, hS⟩
  exact lt_of_lt_of_le hδ (le_realGcd hne hδ hS)

/-- If $S \subseteq \mathbb{R}$ contains a nonzero element and admits a positive common divisor,
then `realGcd S` is itself a common divisor of $S$. -/
theorem realGcd_isCommonDivisor {S : Set ℝ} (hne : ∃ s ∈ S, s ≠ 0)
    (hex : ∃ δ > 0, IsCommonDivisor δ S) : IsCommonDivisor (realGcd S) S := by
  set g := realGcd S
  have hg_pos : 0 < g := realGcd_pos hne hex
  have hne_set : {δ : ℝ | 0 < δ ∧ IsCommonDivisor δ S}.Nonempty := realGcd_set_nonempty hex
  intro s hs
  by_contra hnot
  set k₀ : ℤ := ⌊s / g⌋
  have hk₀_le : (k₀ : ℝ) ≤ s / g := Int.floor_le (s / g)
  have hk₀_lt : s / g < (k₀ : ℝ) + 1 := Int.lt_floor_add_one (s / g)
  have hmul_le : g * k₀ ≤ s := by
    have := (le_div_iff₀ hg_pos).mp hk₀_le
    linarith [mul_comm (k₀ : ℝ) g]
  have hmul_lt : s < g * (k₀ + 1) := by
    have := (div_lt_iff₀ hg_pos).mp hk₀_lt
    linarith [mul_comm ((k₀ : ℝ) + 1) g]
  have hmul_strict : g * k₀ < s := lt_of_le_of_ne hmul_le fun heq ↦ hnot ⟨k₀, heq.symm⟩
  by_cases hk₀_nonneg : (0 : ℤ) ≤ k₀
  · have hk₀_real : (0 : ℝ) ≤ k₀ := by exact_mod_cast hk₀_nonneg
    set r := s - g * k₀
    have hr_pos : 0 < r := sub_pos.mpr hmul_strict
    have hr_lt : r < g := by dsimp [r]; linarith
    set ε := (g - r) / ((k₀ : ℝ) + 1)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hr_lt) (by linarith)
    rcases exists_lt_of_lt_csSup hne_set (sub_lt_self g hε_pos) with ⟨δ, ⟨hδ_pos, hδ_cd⟩, hδ_gt⟩
    have hδ_le : δ ≤ g := le_realGcd hne hδ_pos hδ_cd
    have hrem_pos : 0 < s - δ * k₀ := by
      have : δ * (k₀ : ℝ) ≤ g * (k₀ : ℝ) := mul_le_mul_of_nonneg_right hδ_le hk₀_real
      linarith
    have hrem_lt : s - δ * k₀ < g := by
      have hdiff : g - δ < ε := by linarith
      have hk_le : (k₀ : ℝ) ≤ (k₀ : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have hprod : (g - δ) * (k₀ : ℝ) < ε * ((k₀ : ℝ) + 1) := by
        calc
          (g - δ) * (k₀ : ℝ) ≤ (g - δ) * ((k₀ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hk_le (sub_nonneg.mpr hδ_le)
          _ < ε * ((k₀ : ℝ) + 1) :=
            mul_lt_mul_of_pos_right hdiff (by linarith)
      have hε_mul : ε * ((k₀ : ℝ) + 1) = g - r := div_mul_cancel₀ _ (by linarith)
      dsimp [r] at hprod hε_mul
      linarith
    rcases exists_lt_of_lt_csSup hne_set hrem_lt with ⟨δ', ⟨hδ'_pos, hδ'_cd⟩, hδ'_gt⟩
    have hδ'_le : δ' ≤ g := le_realGcd hne hδ'_pos hδ'_cd
    have hrem'_pos : 0 < s - δ' * k₀ := by
      have : δ' * (k₀ : ℝ) ≤ g * (k₀ : ℝ) := mul_le_mul_of_nonneg_right hδ'_le hk₀_real
      linarith
    have hrem'_lt : s - δ' * k₀ < δ' := by
      have hδ_lt_δ' : δ < δ' := by
        rcases hδ_cd s hs with ⟨m, rfl⟩
        have hm_pos : (0 : ℤ) < m - k₀ := by
          have : (0 : ℝ) < δ * ((m - k₀ : ℤ) : ℝ) := by push_cast; linarith
          exact Int.cast_pos.mp (pos_of_mul_pos_right this hδ_pos.le)
        have hm_ge : (1 : ℝ) ≤ ((m - k₀ : ℤ) : ℝ) := by exact_mod_cast hm_pos
        have hδ_le_rem : δ ≤ δ * (m : ℝ) - δ * (k₀ : ℝ) := by
          calc
            δ = δ * 1 := (mul_one δ).symm
            _ ≤ δ * ((m - k₀ : ℤ) : ℝ) := mul_le_mul_of_nonneg_left hm_ge hδ_pos.le
            _ = δ * (m : ℝ) - δ * (k₀ : ℝ) := by push_cast; ring
        linarith
      have : δ * (k₀ : ℝ) ≤ δ' * (k₀ : ℝ) := mul_le_mul_of_nonneg_right hδ_lt_δ'.le hk₀_real
      linarith
    rcases hδ'_cd s hs with ⟨m', hm'⟩
    have hm'_pos : (0 : ℤ) < m' - k₀ := by
      have : (0 : ℝ) < δ' * ((m' - k₀ : ℤ) : ℝ) := by
        push_cast
        rw [mul_sub, ← hm']
        exact hrem'_pos
      exact Int.cast_pos.mp (pos_of_mul_pos_right this hδ'_pos.le)
    have hm'_ge : (1 : ℝ) ≤ ((m' - k₀ : ℤ) : ℝ) := by exact_mod_cast hm'_pos
    have hδ'_le_rem' : δ' ≤ s - δ' * k₀ := by
      calc
        δ' = δ' * 1 := (mul_one δ').symm
        _ ≤ δ' * ((m' - k₀ : ℤ) : ℝ) := mul_le_mul_of_nonneg_left hm'_ge hδ'_pos.le
        _ = s - δ' * k₀ := by push_cast; rw [mul_sub, ← hm']
    linarith
  · push Not at hk₀_nonneg
    have hk₁_nonpos : (k₀ + 1 : ℝ) ≤ 0 := by
      have : k₀ + 1 ≤ 0 := Int.add_one_le_iff.mpr hk₀_nonneg
      exact_mod_cast this
    set r' := g * (k₀ + 1) - s
    have hr'_pos : 0 < r' := sub_pos.mpr hmul_lt
    have hr'_lt : r' < g := by dsimp [r']; linarith
    set ε := (g - r') / (-(k₀ + 1 : ℝ) + 1)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hr'_lt) (by linarith)
    rcases exists_lt_of_lt_csSup hne_set (sub_lt_self g hε_pos) with ⟨δ, ⟨hδ_pos, hδ_cd⟩, hδ_gt⟩
    have hδ_le : δ ≤ g := le_realGcd hne hδ_pos hδ_cd
    have hrem_pos : 0 < δ * (k₀ + 1) - s := by
      have : g * (k₀ + 1 : ℝ) ≤ δ * (k₀ + 1 : ℝ) :=
        mul_le_mul_of_nonpos_right hδ_le hk₁_nonpos
      linarith
    have hrem_lt : δ * (k₀ + 1) - s < g := by
      have hdiff : g - δ < ε := by linarith
      have hk_le : -(k₀ + 1 : ℝ) ≤ -(k₀ + 1 : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have hprod : (g - δ) * (-(k₀ + 1 : ℝ)) < ε * (-(k₀ + 1 : ℝ) + 1) := by
        calc
          (g - δ) * (-(k₀ + 1 : ℝ)) ≤ (g - δ) * (-(k₀ + 1 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hk_le (sub_nonneg.mpr hδ_le)
          _ < ε * (-(k₀ + 1 : ℝ) + 1) :=
            mul_lt_mul_of_pos_right hdiff (by linarith)
      have hε_mul : ε * (-(k₀ + 1 : ℝ) + 1) = g - r' := div_mul_cancel₀ _ (by linarith)
      dsimp [r'] at hprod hε_mul
      linarith
    rcases exists_lt_of_lt_csSup hne_set hrem_lt with ⟨δ', ⟨hδ'_pos, hδ'_cd⟩, hδ'_gt⟩
    have hδ'_le : δ' ≤ g := le_realGcd hne hδ'_pos hδ'_cd
    have hrem'_pos : 0 < δ' * (k₀ + 1) - s := by
      have : g * (k₀ + 1 : ℝ) ≤ δ' * (k₀ + 1 : ℝ) :=
        mul_le_mul_of_nonpos_right hδ'_le hk₁_nonpos
      linarith
    have hrem'_lt : δ' * (k₀ + 1) - s < δ' := by
      have hδ_lt_δ' : δ < δ' := by
        rcases hδ_cd s hs with ⟨m, rfl⟩
        have hm_pos : (0 : ℤ) < k₀ + 1 - m := by
          have : (0 : ℝ) < δ * ((k₀ + 1 - m : ℤ) : ℝ) := by push_cast; linarith
          exact Int.cast_pos.mp (pos_of_mul_pos_right this hδ_pos.le)
        have hm_ge : (1 : ℝ) ≤ ((k₀ + 1 - m : ℤ) : ℝ) := by exact_mod_cast hm_pos
        have hδ_le_rem : δ ≤ δ * (k₀ + 1) - δ * (m : ℝ) := by
          calc
            δ = δ * 1 := (mul_one δ).symm
            _ ≤ δ * ((k₀ + 1 - m : ℤ) : ℝ) := mul_le_mul_of_nonneg_left hm_ge hδ_pos.le
            _ = δ * (k₀ + 1) - δ * (m : ℝ) := by push_cast; ring
        linarith
      have : δ' * (k₀ + 1 : ℝ) ≤ δ * (k₀ + 1 : ℝ) :=
        mul_le_mul_of_nonpos_right hδ_lt_δ'.le hk₁_nonpos
      linarith
    rcases hδ'_cd s hs with ⟨m', hm'⟩
    have hm'_pos : (0 : ℤ) < k₀ + 1 - m' := by
      have : (0 : ℝ) < δ' * ((k₀ + 1 - m' : ℤ) : ℝ) := by
        push_cast
        rw [mul_sub, ← hm']
        exact hrem'_pos
      exact Int.cast_pos.mp (pos_of_mul_pos_right this hδ'_pos.le)
    have hm'_ge : (1 : ℝ) ≤ ((k₀ + 1 - m' : ℤ) : ℝ) := by exact_mod_cast hm'_pos
    have hδ'_le_rem' : δ' ≤ δ' * (k₀ + 1) - s := by
      calc
        δ' = δ' * 1 := (mul_one δ').symm
        _ ≤ δ' * ((k₀ + 1 - m' : ℤ) : ℝ) := mul_le_mul_of_nonneg_left hm'_ge hδ'_pos.le
        _ = δ' * (k₀ + 1) - s := by push_cast; rw [mul_sub, ← hm']
    linarith

/-- A positive real number $\delta > 0$ is a common divisor of $S \subseteq \mathbb{R}$ if and
only if `realGcd S` is a positive natural-number multiple of $\delta$. -/
theorem isCommonDivisor_iff_exists_int_mul_realGcd {S : Set ℝ} (hne : ∃ s ∈ S, s ≠ 0)
    (hex : ∃ d > 0, IsCommonDivisor d S) {δ : ℝ} (hδ : 0 < δ) :
    IsCommonDivisor δ S ↔ ∃ m : ℕ, 0 < m ∧ realGcd S = δ * m := by
  set g := realGcd S
  have hg_pos : 0 < g := realGcd_pos hne hex
  have hg_cd : IsCommonDivisor g S := realGcd_isCommonDivisor hne hex
  constructor
  · intro hδ_cd
    have ⟨s₀, hs₀, hs₀_ne⟩ := hne
    rcases hg_cd s₀ hs₀ with ⟨a, ha⟩
    rcases hδ_cd s₀ hs₀ with ⟨b, hb⟩
    have ha_ne : a ≠ 0 := by rintro rfl; simp [ha] at hs₀_ne
    have hb_ne : b ≠ 0 := by rintro rfl; simp [hb] at hs₀_ne
    set v : ℕ := a.natAbs
    set u : ℕ := b.natAbs
    have hv_pos : 0 < v := Int.natAbs_pos.mpr ha_ne
    have hu_pos : 0 < u := Int.natAbs_pos.mpr hb_ne
    have hv_real : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
    have habs_eq : g * (v : ℝ) = δ * (u : ℝ) := by
      have h1 : |s₀| = g * (v : ℝ) := by
        have hcast : |(a : ℝ)| = (v : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [ha, abs_mul, abs_of_pos hg_pos, hcast]
      have h2 : |s₀| = δ * (u : ℝ) := by
        have hcast : |(b : ℝ)| = (u : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hb, abs_mul, abs_of_pos hδ, hcast]
      exact h1.symm.trans h2
    set d' : ℝ := δ / (v : ℝ)
    have hd'_pos : 0 < d' := div_pos hδ (Nat.cast_pos.mpr hv_pos)
    have hd'_ne : d' ≠ 0 := hd'_pos.ne'
    have hδ_eq : δ = d' * (v : ℝ) := (div_mul_cancel₀ δ hv_real).symm
    have hg_eq : g = d' * (u : ℝ) := by
      dsimp [d']
      rw [div_mul_eq_mul_div, ← habs_eq, mul_div_cancel_right₀ g hv_real]
    set w : ℕ := Nat.lcm u v
    have hw_pos : 0 < w := Nat.lcm_pos hu_pos hv_pos
    rcases Nat.lcm_dvd_iff.mp (dvd_refl w) with ⟨hu_dvd, hv_dvd⟩
    rcases hu_dvd with ⟨q, hq⟩
    rcases hv_dvd with ⟨m, hm⟩
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · simp [hq] at hw_pos
      · exact hq0
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp [hm] at hw_pos
      · exact hm0
    set L : ℝ := d' * (w : ℝ)
    have hL_pos : 0 < L := mul_pos hd'_pos (Nat.cast_pos.mpr hw_pos)
    have hL_cd : IsCommonDivisor L S := by
      intro s hs
      rcases hg_cd s hs with ⟨k₁, hk₁⟩
      rcases hδ_cd s hs with ⟨k₂, hk₂⟩
      have heq_real : d' * ((u : ℤ) * k₁ : ℤ) = d' * ((v : ℤ) * k₂ : ℤ) := by
        push_cast
        calc
          d' * ((u : ℝ) * (k₁ : ℝ)) = (d' * (u : ℝ)) * (k₁ : ℝ) := by ring
          _ = g * (k₁ : ℝ) := by rw [← hg_eq]
          _ = s := hk₁.symm
          _ = δ * (k₂ : ℝ) := hk₂
          _ = (d' * (v : ℝ)) * (k₂ : ℝ) := by rw [hδ_eq]
          _ = d' * ((v : ℝ) * (k₂ : ℝ)) := by ring
      have heq_int : (u : ℤ) * k₁ = (v : ℤ) * k₂ :=
        Int.cast_injective (mul_left_cancel₀ hd'_ne heq_real)
      have hu_dvd_int : (u : ℤ) ∣ (v : ℤ) * k₂ := ⟨k₁, heq_int.symm⟩
      have hv_dvd_int : (v : ℤ) ∣ (v : ℤ) * k₂ := dvd_mul_right _ _
      have hw_dvd_abs : w ∣ ((v : ℤ) * k₂).natAbs :=
        Nat.lcm_dvd (Int.ofNat_dvd_left.mp hu_dvd_int) (Int.ofNat_dvd_left.mp hv_dvd_int)
      have hw_dvd_int : (w : ℤ) ∣ (v : ℤ) * k₂ := Int.ofNat_dvd_left.mpr hw_dvd_abs
      rcases hw_dvd_int with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hk_real : (v : ℝ) * (k₂ : ℝ) = (w : ℝ) * (k : ℝ) := by exact_mod_cast hk
      calc
        s = δ * (k₂ : ℝ) := hk₂
        _ = d' * ((v : ℝ) * (k₂ : ℝ)) := by rw [hδ_eq]; ring
        _ = d' * ((w : ℝ) * (k : ℝ)) := by rw [hk_real]
        _ = L * (k : ℝ) := by dsimp [L]; ring
    have hL_le_g : L ≤ g := le_realGcd hne hL_pos hL_cd
    have hL_eq_gq : L = g * (q : ℝ) := by
      have hq_real : (w : ℝ) = (u : ℝ) * (q : ℝ) := by exact_mod_cast hq
      dsimp [L]
      rw [hq_real, ← mul_assoc, ← hg_eq]
    have hq_le_one : q ≤ 1 := by
      have : g * (q : ℝ) ≤ g * 1 := by linarith
      have : (q : ℝ) ≤ 1 := le_of_mul_le_mul_left this hg_pos
      exact_mod_cast this
    have hq_eq_one : q = 1 := Nat.le_antisymm hq_le_one hq_pos
    refine ⟨m, hm_pos, ?_⟩
    have hm_real : (w : ℝ) = (v : ℝ) * (m : ℝ) := by exact_mod_cast hm
    calc
      g = g * ((1 : ℕ) : ℝ) := by simp
      _ = g * (q : ℝ) := by rw [hq_eq_one]
      _ = L := hL_eq_gq.symm
      _ = d' * ((v : ℝ) * (m : ℝ)) := by dsimp [L]; rw [hm_real]
      _ = (d' * (v : ℝ)) * (m : ℝ) := by ring
      _ = δ * (m : ℝ) := by rw [← hδ_eq]
  · rintro ⟨m, -, hm⟩
    intro s hs
    rcases hg_cd s hs with ⟨k, rfl⟩
    refine ⟨(m : ℤ) * k, ?_⟩
    rw [hm]
    push_cast
    ring

private lemma exists_finset_int_linear_comb_gcd (F : Finset ℝ) (q : ℝ → ℤ) :
    ∃ (m : ℕ) (c : Fin m → ℤ) (s : Fin m → ℝ),
      (∀ i, s i ∈ F) ∧ ∑ i, c i * q (s i) = ((F.gcd (fun x ↦ (q x).natAbs) : ℕ) : ℤ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | @insert a T ha ih =>
    rcases ih with ⟨m, c, s, hs, hsum⟩
    set u : ℕ := (q a).natAbs
    set v : ℕ := T.gcd (fun x ↦ (q x).natAbs)
    have hbez : (Nat.gcd u v : ℤ) = u * Nat.gcdA u v + v * Nat.gcdB u v :=
      Nat.gcd_eq_gcd_ab u v
    have hu_eq : ∃ ε : ℤ, (u : ℤ) = ε * q a := by
      rcases le_total 0 (q a) with hqa | hqa
      · exact ⟨1, by simp [u, Int.natAbs_of_nonneg hqa]⟩
      · exact ⟨-1, by simp [u, Int.ofNat_natAbs_of_nonpos hqa]⟩
    rcases hu_eq with ⟨ε, hε⟩
    have hgcd_insert :
        (((insert a T).gcd (fun x ↦ (q x).natAbs) : ℕ) : ℤ) = (Nat.gcd u v : ℤ) := by
      rw [Finset.gcd_insert]
      rfl
    refine ⟨m + 1, Fin.cons (α := fun _ ↦ ℤ) (ε * Nat.gcdA u v) (fun i ↦ Nat.gcdB u v * c i),
      Fin.cons (α := fun _ ↦ ℝ) a s, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact Finset.mem_insert_self a T
      · intro j
        exact Finset.mem_insert_of_mem (hs j)
    · rw [hgcd_insert, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc
        ε * Nat.gcdA u v * q a + ∑ i : Fin m, Nat.gcdB u v * c i * q (s i)
            = (ε * q a) * Nat.gcdA u v + Nat.gcdB u v * ∑ i : Fin m, c i * q (s i) := by
              rw [Finset.mul_sum]
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
        _ = (u : ℤ) * Nat.gcdA u v + Nat.gcdB u v * (v : ℤ) := by rw [← hε, hsum]
        _ = (Nat.gcd u v : ℤ) := by linarith

/-- For a finite subset $S \subseteq \mathbb{R}$ containing a nonzero element and admitting a
positive common divisor, `realGcd S` can be written as a finite integer linear combination of
elements of $S$. -/
theorem exists_int_linear_comb_eq_realGcd {S : Set ℝ} (hSfin : S.Finite)
    (hne : ∃ s ∈ S, s ≠ 0) (hex : ∃ d > 0, IsCommonDivisor d S) :
    ∃ (m : ℕ) (c : Fin m → ℤ) (s : Fin m → ℝ),
      (∀ i, s i ∈ S) ∧ ∑ i, (c i : ℝ) * s i = realGcd S := by
  rcases hex with ⟨d, hd_pos, hd_cd⟩
  have hd_ne : d ≠ 0 := hd_pos.ne'
  set F : Finset ℝ := hSfin.toFinset
  let q : ℝ → ℤ := fun x ↦ ⌊x / d⌋
  have hq_spec : ∀ x ∈ S, x = d * (q x : ℝ) := by
    intro x hx
    rcases hd_cd x hx with ⟨k, rfl⟩
    have hdiv : d * (k : ℝ) / d = (k : ℝ) := mul_div_cancel_left₀ (k : ℝ) hd_ne
    simp [q, hdiv]
  set g_nat : ℕ := F.gcd (fun x ↦ (q x).natAbs)
  have hg_nat_pos : 0 < g_nat := by
    rcases hne with ⟨s₀, hs₀, hs₀_ne⟩
    have hs₀F : s₀ ∈ F := hSfin.mem_toFinset.mpr hs₀
    have hq₀_ne : q s₀ ≠ 0 := by
      intro hq0
      have := hq_spec s₀ hs₀
      rw [hq0, Int.cast_zero, mul_zero] at this
      exact hs₀_ne this
    have hdvd : g_nat ∣ (q s₀).natAbs := Finset.gcd_dvd hs₀F
    exact Nat.pos_of_ne_zero fun hg0 ↦ Int.natAbs_ne_zero.mpr hq₀_ne (zero_dvd_iff.mp (hg0 ▸ hdvd))
  set δ : ℝ := d * (g_nat : ℝ)
  have hδ_pos : 0 < δ := mul_pos hd_pos (Nat.cast_pos.mpr hg_nat_pos)
  have hδ_cd : IsCommonDivisor δ S := by
    intro s hs
    have hsF : s ∈ F := hSfin.mem_toFinset.mpr hs
    have hdvd_nat : g_nat ∣ (q s).natAbs := Finset.gcd_dvd hsF
    have hdvd_int : (g_nat : ℤ) ∣ q s := Int.ofNat_dvd_left.mpr hdvd_nat
    rcases hdvd_int with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hr_real : (q s : ℝ) = (g_nat : ℝ) * (r : ℝ) := by exact_mod_cast hr
    calc
      s = d * (q s : ℝ) := hq_spec s hs
      _ = d * ((g_nat : ℝ) * (r : ℝ)) := by rw [hr_real]
      _ = δ * (r : ℝ) := by dsimp [δ]; ring
  have hδ_le : δ ≤ realGcd S := le_realGcd hne hδ_pos hδ_cd
  have hg_le_δ : realGcd S ≤ δ := by
    rcases (isCommonDivisor_iff_exists_int_mul_realGcd hne ⟨d, hd_pos, hd_cd⟩ hd_pos).mp hd_cd with
      ⟨u, hu_pos, hg_eq⟩
    have hu_dvd : u ∣ g_nat := by
      refine Finset.dvd_gcd fun s hsF ↦ ?_
      have hs : s ∈ S := hSfin.mem_toFinset.mp hsF
      rcases realGcd_isCommonDivisor hne ⟨d, hd_pos, hd_cd⟩ s hs with ⟨k, hk⟩
      have hq_eq : q s = (u : ℤ) * k := by
        have h1 : d * (q s : ℝ) = d * (((u : ℤ) * k : ℤ) : ℝ) := by
          push_cast
          calc
            d * (q s : ℝ) = s := (hq_spec s hs).symm
            _ = realGcd S * (k : ℝ) := hk
            _ = (d * (u : ℝ)) * (k : ℝ) := by rw [hg_eq]
            _ = d * ((u : ℝ) * (k : ℝ)) := by ring
        exact Int.cast_injective (mul_left_cancel₀ hd_ne h1)
      rw [hq_eq, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right u k.natAbs
    have hu_le : (u : ℝ) ≤ (g_nat : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hg_nat_pos hu_dvd)
    calc
      realGcd S = d * (u : ℝ) := hg_eq
      _ ≤ d * (g_nat : ℝ) := mul_le_mul_of_nonneg_left hu_le hd_pos.le
  have hg_eq_δ : realGcd S = δ := le_antisymm hg_le_δ hδ_le
  rcases exists_finset_int_linear_comb_gcd F q with ⟨m, c, s, hsF, hsum⟩
  refine ⟨m, c, s, fun i ↦ hSfin.mem_toFinset.mp (hsF i), ?_⟩
  have hsum_real : ∑ i, (c i : ℝ) * (q (s i) : ℝ) = (g_nat : ℝ) := by exact_mod_cast hsum
  calc
    ∑ i, (c i : ℝ) * s i = ∑ i, (c i : ℝ) * (d * (q (s i) : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hq_spec (s i) (hSfin.mem_toFinset.mp (hsF i))]
    _ = d * ∑ i, (c i : ℝ) * (q (s i) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = d * (g_nat : ℝ) := by rw [hsum_real]
    _ = realGcd S := hg_eq_δ.symm

/-- For natural numbers $a, b$ with $a > 0$, the real greatest common divisor of $\{a, b\}$
coincides with $\gcd(a, b)$. -/
theorem realGcd_pair_natCast {a : ℕ} (ha : 0 < a) (b : ℕ) :
    realGcd ({(a : ℝ), (b : ℝ)} : Set ℝ) = (Nat.gcd a b : ℝ) := by
  set S : Set ℝ := {(a : ℝ), (b : ℝ)}
  have hne : ∃ s ∈ S, s ≠ 0 := ⟨(a : ℝ), by simp [S], Nat.cast_ne_zero.mpr ha.ne'⟩
  have h1_cd : IsCommonDivisor 1 S := by
    rintro s (rfl | rfl)
    · exact ⟨(a : ℤ), by simp⟩
    · exact ⟨(b : ℤ), by simp⟩
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hgcd_cd : IsCommonDivisor (Nat.gcd a b : ℝ) S := by
    rintro s (rfl | rfl)
    · rcases Nat.gcd_dvd_left a b with ⟨k, hk⟩
      exact ⟨(k : ℤ), by exact_mod_cast hk⟩
    · rcases Nat.gcd_dvd_right a b with ⟨k, hk⟩
      exact ⟨(k : ℤ), by exact_mod_cast hk⟩
  have hle : (Nat.gcd a b : ℝ) ≤ realGcd S :=
    le_realGcd hne (Nat.cast_pos.mpr hgcd_pos) hgcd_cd
  have hge : realGcd S ≤ (Nat.gcd a b : ℝ) := by
    rcases (isCommonDivisor_iff_exists_int_mul_realGcd hne ⟨1, zero_lt_one, h1_cd⟩ zero_lt_one).mp
      h1_cd with ⟨g, hg_pos, hg_eq⟩
    rw [one_mul] at hg_eq
    have hg_cd : IsCommonDivisor (g : ℝ) S :=
      hg_eq ▸ realGcd_isCommonDivisor hne ⟨1, zero_lt_one, h1_cd⟩
    have hg_dvd_a : g ∣ a := by
      rcases hg_cd (a : ℝ) (by simp [S]) with ⟨k, hk⟩
      have hk_int : (a : ℤ) = (g : ℤ) * k := by exact_mod_cast hk
      exact Int.ofNat_dvd_left.mp ⟨k, hk_int⟩
    have hg_dvd_b : g ∣ b := by
      rcases hg_cd (b : ℝ) (by simp [S]) with ⟨k, hk⟩
      have hk_int : (b : ℤ) = (g : ℤ) * k := by exact_mod_cast hk
      exact Int.ofNat_dvd_left.mp ⟨k, hk_int⟩
    have hg_le_gcd : g ≤ Nat.gcd a b :=
      Nat.le_of_dvd hgcd_pos (Nat.dvd_gcd hg_dvd_a hg_dvd_b)
    rw [hg_eq]
    exact Nat.cast_le.mpr hg_le_gcd
  exact le_antisymm hge hle

end GeometricMeasureTheory

/-! ### Measure-Disjoint Translation Tilings and Continuity of Translated Measure -/

namespace MeasureTheory

/-- A collection $\mathcal{T}$ of subsets of $\mathbb{R}$ is a *measure-disjoint translation
tiling* of $A \subseteq \mathbb{R}$ by a tile $E \subseteq \mathbb{R}$ if $\mathcal{T}$ covers
$A$, every $T \in \mathcal{T}$ is a translate $\beta + E$ of $E$, and distinct tiles in
$\mathcal{T}$ have Lebesgue-null intersection. -/
def IsMeasureTiling (E A : Set ℝ) (𝒯 : Set (Set ℝ)) : Prop :=
  A ⊆ ⋃₀ 𝒯 ∧ (∀ T ∈ 𝒯, ∃ β : ℝ, T = (β +ᵥ E)) ∧
    ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → volume (T₁ ∩ T₂) = 0

/-- Definitional unfolding of `MeasureTheory.IsMeasureTiling`. -/
theorem isMeasureTiling_def (E A : Set ℝ) (𝒯 : Set (Set ℝ)) :
    IsMeasureTiling E A 𝒯 = (A ⊆ ⋃₀ 𝒯 ∧ (∀ T ∈ 𝒯, ∃ β : ℝ, T = (β +ᵥ E)) ∧
      ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → volume (T₁ ∩ T₂) = 0) := by rfl

/-- Characterization of `MeasureTheory.IsMeasureTiling` by covering, translation structure, and
null pairwise overlaps. -/
@[simp, grind =]
theorem isMeasureTiling_iff {E A : Set ℝ} {𝒯 : Set (Set ℝ)} :
    IsMeasureTiling E A 𝒯 ↔ A ⊆ ⋃₀ 𝒯 ∧ (∀ T ∈ 𝒯, ∃ β : ℝ, T = (β +ᵥ E)) ∧
      ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → volume (T₁ ∩ T₂) = 0 := by exact Iff.rfl

/-- Translating both the covered region and every tile by $x \in \mathbb{R}$ preserves
`MeasureTheory.IsMeasureTiling`. -/
theorem IsMeasureTiling.vadd_translate {E A : Set ℝ} {𝒯 : Set (Set ℝ)}
    (h : IsMeasureTiling E A 𝒯) (x : ℝ) :
    IsMeasureTiling E (x +ᵥ A) ((fun T : Set ℝ ↦ x +ᵥ T) '' 𝒯) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro y ⟨a, ha, rfl⟩
    rcases h.1 ha with ⟨T, hT, haT⟩
    exact ⟨x +ᵥ T, ⟨T, hT, rfl⟩, ⟨a, haT, rfl⟩⟩
  · rintro _ ⟨T, hT, rfl⟩
    rcases h.2.1 T hT with ⟨β, rfl⟩
    exact ⟨x + β, (add_vadd x β E).symm⟩
  · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩ hne
    have hT_ne : T₁ ≠ T₂ := fun heq ↦ hne (congrArg (fun S : Set ℝ ↦ x +ᵥ S) heq)
    rw [← vadd_set_inter, measure_vadd]
    exact h.2.2 T₁ hT₁ T₂ hT₂ hT_ne

/-- A subset $B \subseteq \mathbb{R}$ is a *translation tiling basis* of $A \subseteq \mathbb{R}$
by $E \subseteq \mathbb{R}$ if $\{\beta + E : \beta \in B\}$ is a measure-disjoint translation
tiling of $A$ and $\beta \mapsto \beta + E$ is injective on $B$. -/
def IsMeasureTilingWithBasis (E A B : Set ℝ) : Prop :=
  IsMeasureTiling E A ((fun β : ℝ ↦ (β +ᵥ E)) '' B) ∧ Set.InjOn (fun β : ℝ ↦ (β +ᵥ E)) B

/-- Definitional unfolding of `MeasureTheory.IsMeasureTilingWithBasis`. -/
theorem isMeasureTilingWithBasis_def (E A B : Set ℝ) :
    IsMeasureTilingWithBasis E A B =
      (IsMeasureTiling E A ((fun β : ℝ ↦ (β +ᵥ E)) '' B) ∧
        Set.InjOn (fun β : ℝ ↦ (β +ᵥ E)) B) := by rfl

/-- Characterization of `MeasureTheory.IsMeasureTilingWithBasis` by the induced tile family and
injectivity on the basis. -/
@[simp, grind =]
theorem isMeasureTilingWithBasis_iff {E A B : Set ℝ} :
    IsMeasureTilingWithBasis E A B ↔
      IsMeasureTiling E A ((fun β : ℝ ↦ (β +ᵥ E)) '' B) ∧
        Set.InjOn (fun β : ℝ ↦ (β +ᵥ E)) B := by exact Iff.rfl

/-- A measure-disjoint tiling with basis $B$ covers $A$ by $\bigcup_{\beta \in B} (\beta + E)$. -/
theorem IsMeasureTilingWithBasis.subset_iUnion {E A B : Set ℝ}
    (h : IsMeasureTilingWithBasis E A B) : A ⊆ ⋃ β ∈ B, (β +ᵥ E) := by
  have hcov : A ⊆ ⋃₀ ((fun β : ℝ ↦ (β +ᵥ E)) '' B) := h.1.1
  rwa [sUnion_image] at hcov

/-- Distinct basis elements $\beta_1 \neq \beta_2$ in a measure-disjoint tiling basis yield
Lebesgue-null intersections $(\beta_1 + E) \cap (\beta_2 + E)$. -/
theorem IsMeasureTilingWithBasis.volume_inter_eq_zero {E A B : Set ℝ}
    (h : IsMeasureTilingWithBasis E A B) {β₁ β₂ : ℝ} (hβ₁ : β₁ ∈ B) (hβ₂ : β₂ ∈ B)
    (hne : β₁ ≠ β₂) : volume ((β₁ +ᵥ E) ∩ (β₂ +ᵥ E)) = 0 := by
  have htile_ne : (β₁ +ᵥ E) ≠ (β₂ +ᵥ E) := fun heq ↦ hne (h.2 hβ₁ hβ₂ heq)
  exact h.1.2.2 (β₁ +ᵥ E) ⟨β₁, hβ₁, rfl⟩ (β₂ +ᵥ E) ⟨β₂, hβ₂, rfl⟩ htile_ne

/-- Translating $A$ and the tiling basis $B$ by $x \in \mathbb{R}$ preserves
`MeasureTheory.IsMeasureTilingWithBasis`. -/
theorem IsMeasureTilingWithBasis.vadd_translate {E A B : Set ℝ}
    (h : IsMeasureTilingWithBasis E A B) (x : ℝ) :
    IsMeasureTilingWithBasis E (x +ᵥ A) (x +ᵥ B) := by
  have himg : ((fun β : ℝ ↦ (β +ᵥ E)) '' (x +ᵥ B)) =
      (fun T : Set ℝ ↦ x +ᵥ T) '' ((fun β : ℝ ↦ (β +ᵥ E)) '' B) := by
    ext T
    constructor
    · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      exact ⟨β +ᵥ E, ⟨β, hβ, rfl⟩, (add_vadd x β E).symm⟩
    · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      exact ⟨x + β, ⟨β, hβ, rfl⟩, add_vadd x β E⟩
  refine ⟨?_, ?_⟩
  · rw [himg]
    exact h.1.vadd_translate x
  · rintro _ ⟨β₁, hβ₁, rfl⟩ _ ⟨β₂, hβ₂, rfl⟩ heq
    simp only [vadd_eq_add] at heq
    have heq' : x +ᵥ (β₁ +ᵥ E) = x +ᵥ (β₂ +ᵥ E) := by
      simpa only [add_vadd, vadd_eq_add] using heq
    have htile : β₁ +ᵥ E = β₂ +ᵥ E := by
      have := congrArg (fun S : Set ℝ ↦ (-x) +ᵥ S) heq'
      simpa only [neg_vadd_vadd] using this
    rw [h.2 hβ₁ hβ₂ htile]

/-- For a compact set $E \subseteq \mathbb{R}$ of positive Lebesgue measure, the translation map
$\beta \mapsto \beta + E$ is injective on $\mathbb{R}$. -/
theorem injOn_vadd_of_isCompact_of_volume_pos {E : Set ℝ} (hEc : IsCompact E)
    (hEvol : 0 < volume E) : Set.InjOn (fun β : ℝ ↦ (β +ᵥ E)) Set.univ := by
  intro β₁ _ β₂ _ heq
  by_contra hne
  set d : ℝ := β₂ - β₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hd_inv : d +ᵥ E = E := by
    have hd_eq : d = -β₁ + β₂ := sub_eq_neg_add β₂ β₁
    dsimp only at heq
    calc
      d +ᵥ E = (-β₁ + β₂) +ᵥ E := by rw [hd_eq]
      _ = (-β₁) +ᵥ (β₂ +ᵥ E) := by rw [add_vadd]
      _ = (-β₁) +ᵥ (β₁ +ᵥ E) := by rw [heq]
      _ = E := neg_vadd_vadd β₁ E
  have hnat_inv : ∀ n : ℕ, ((n : ℝ) * d) +ᵥ E = E := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsucc : (((n + 1 : ℕ) : ℝ) * d) = d + (n : ℝ) * d := by push_cast; ring
      rw [hsucc, add_vadd, ih, hd_inv]
  have hE_ne : E.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hEvol
  rcases hE_ne with ⟨x₀, hx₀⟩
  rcases hEc.isBounded.subset_closedBall x₀ with ⟨R, hR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0 / |d|)
  have hd_abs_pos : 0 < |d| := abs_pos.mpr hd_ne
  have hmem : x₀ + (n : ℝ) * d ∈ E := by
    rw [← hnat_inv n]
    refine ⟨x₀, hx₀, ?_⟩
    simp [vadd_eq_add, add_comm]
  have hdist : dist (x₀ + (n : ℝ) * d) x₀ ≤ R := Metric.mem_closedBall.mp (hR hmem)
  rw [Real.dist_eq, add_sub_cancel_left, abs_mul, Nat.abs_cast] at hdist
  have hlt : max R 0 < (n : ℝ) * |d| := (div_lt_iff₀ hd_abs_pos).mp hn
  linarith [le_max_left R 0]

/-- A measure-disjoint translation tiling of $A$ by a compact tile $E$ of positive Lebesgue
measure admits a unique translation tiling basis $B$ generating $\mathcal{T}$. -/
theorem IsMeasureTiling.existsUnique_basis_of_isCompact_of_volume_pos {E A : Set ℝ}
    {𝒯 : Set (Set ℝ)} (h : IsMeasureTiling E A 𝒯) (hEc : IsCompact E)
    (hEvol : 0 < volume E) :
    ∃! B : Set ℝ, IsMeasureTilingWithBasis E A B ∧ (fun β : ℝ ↦ (β +ᵥ E)) '' B = 𝒯 := by
  have hinj : Set.InjOn (fun β : ℝ ↦ (β +ᵥ E)) Set.univ :=
    injOn_vadd_of_isCompact_of_volume_pos hEc hEvol
  refine ⟨{β : ℝ | (β +ᵥ E) ∈ 𝒯}, ?_, ?_⟩
  · have himg : (fun β : ℝ ↦ (β +ᵥ E)) '' {β : ℝ | (β +ᵥ E) ∈ 𝒯} = 𝒯 := by
      ext T
      constructor
      · rintro ⟨β, hβ, rfl⟩
        exact hβ
      · intro hT
        rcases h.2.1 T hT with ⟨β, rfl⟩
        exact ⟨β, hT, rfl⟩
    refine ⟨⟨?_, hinj.mono (subset_univ _)⟩, himg⟩
    rwa [himg]
  · rintro B ⟨-, rfl⟩
    ext β
    simp only [Set.mem_ofPred_eq, mem_image]
    constructor
    · intro hβ
      exact ⟨β, hβ, rfl⟩
    · rintro ⟨β', hβ', heq⟩
      have : β' = β := hinj (mem_univ _) (mem_univ _) heq
      rwa [← this]

/-- A collection $\mathcal{T}$ of subsets of $\mathbb{R}$ is a *periodic measure-disjoint
translation tiling* of $A \subseteq \mathbb{R}$ by $E \subseteq \mathbb{R}$ if $\mathcal{T}$ is
generated by a periodic translation tiling basis $B \subseteq \mathbb{R}$. -/
def IsPeriodicMeasureTiling (E A : Set ℝ) (𝒯 : Set (Set ℝ)) : Prop :=
  ∃ B : Set ℝ, (fun β : ℝ ↦ (β +ᵥ E)) '' B = 𝒯 ∧ IsMeasureTilingWithBasis E A B ∧
    GeometricMeasureTheory.IsPeriodic B

/-- Definitional unfolding of `MeasureTheory.IsPeriodicMeasureTiling`. -/
theorem isPeriodicMeasureTiling_def (E A : Set ℝ) (𝒯 : Set (Set ℝ)) :
    IsPeriodicMeasureTiling E A 𝒯 =
      ∃ B : Set ℝ, (fun β : ℝ ↦ (β +ᵥ E)) '' B = 𝒯 ∧
        IsMeasureTilingWithBasis E A B ∧ GeometricMeasureTheory.IsPeriodic B := by rfl

/-- Characterization of `MeasureTheory.IsPeriodicMeasureTiling` by a periodic tiling basis. -/
@[simp, grind =]
theorem isPeriodicMeasureTiling_iff {E A : Set ℝ} {𝒯 : Set (Set ℝ)} :
    IsPeriodicMeasureTiling E A 𝒯 ↔
      ∃ B : Set ℝ, (fun β : ℝ ↦ (β +ᵥ E)) '' B = 𝒯 ∧
        IsMeasureTilingWithBasis E A B ∧ GeometricMeasureTheory.IsPeriodic B := by exact Iff.rfl

/-- Every periodic measure-disjoint translation tiling is in particular a measure-disjoint
translation tiling. -/
theorem IsPeriodicMeasureTiling.isMeasureTiling {E A : Set ℝ} {𝒯 : Set (Set ℝ)}
    (h : IsPeriodicMeasureTiling E A 𝒯) : IsMeasureTiling E A 𝒯 := by
  rcases h with ⟨B, rfl, hB, -⟩
  exact hB.1

/-- The half-open unit interval $[0, 1)$ periodically measure-tiles $\mathbb{R}$ with integer
translation basis $\mathbb{Z}$. -/
theorem isPeriodicMeasureTiling_Ico_int :
    IsPeriodicMeasureTiling (Ico (0 : ℝ) 1) univ
      ((fun β : ℝ ↦ (β +ᵥ Ico (0 : ℝ) 1)) '' range (Int.cast : ℤ → ℝ)) := by
  set E : Set ℝ := Ico (0 : ℝ) 1
  set B : Set ℝ := range (Int.cast : ℤ → ℝ)
  refine ⟨B, rfl, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨1, one_ne_zero, ?_⟩⟩
  · intro x _
    rw [sUnion_image]
    refine mem_iUnion₂.mpr ⟨(⌊x⌋ : ℝ), ⟨⌊x⌋, rfl⟩, ?_⟩
    refine ⟨x - (⌊x⌋ : ℝ), ⟨sub_nonneg.mpr (Int.floor_le x), ?_⟩, ?_⟩
    · have := Int.lt_floor_add_one x
      linarith
    · simp [vadd_eq_add]
  · rintro _ ⟨β, -, rfl⟩
    exact ⟨β, rfl⟩
  · rintro _ ⟨_, ⟨k₁, rfl⟩, rfl⟩ _ ⟨_, ⟨k₂, rfl⟩, rfl⟩ hne
    have hk_ne : k₁ ≠ k₂ := fun heq ↦ hne (by rw [heq])
    have hdisj : Disjoint (((k₁ : ℝ) +ᵥ E)) (((k₂ : ℝ) +ᵥ E)) := by
      rw [Set.disjoint_left]
      rintro x ⟨y₁, ⟨hy₁0, hy₁1⟩, rfl⟩ ⟨y₂, ⟨hy₂0, hy₂1⟩, heq⟩
      simp only [vadd_eq_add] at heq
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have hle : (k₁ + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
      · have hle : (k₂ + 1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith
    rw [hdisj.inter_eq, measure_empty]
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ heq
    dsimp only at heq
    have hk_mem : (k₁ : ℝ) ∈ ((k₂ : ℝ) +ᵥ E) := by
      rw [← heq]
      exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp [vadd_eq_add]⟩
    rcases hk_mem with ⟨y, ⟨hy0, hy1⟩, hyk⟩
    simp only [vadd_eq_add] at hyk
    have hle₁ : k₂ ≤ k₁ := by exact_mod_cast (by linarith : (k₂ : ℝ) ≤ (k₁ : ℝ))
    have hlt₂ : (k₁ : ℝ) < (k₂ + 1 : ℝ) := by linarith
    have hle₂ : k₁ ≤ k₂ := Int.lt_add_one_iff.mp (by exact_mod_cast hlt₂)
    rw [le_antisymm hle₂ hle₁]
  · ext x
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k + 1, by push_cast; ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨((k - 1 : ℤ) : ℝ), ⟨k - 1, rfl⟩, by push_cast; ring⟩

/-! ### Continuity of Lebesgue Measure of Translated Intersections and Unions -/

private lemma abs_indicator_sub_indicator (S T : Set ℝ) (z : ℝ) :
    |S.indicator (1 : ℝ → ℝ) z - T.indicator (1 : ℝ → ℝ) z| =
      (S ∆ T).indicator (1 : ℝ → ℝ) z := by
  by_cases hzS : z ∈ S <;> by_cases hzT : z ∈ T <;>
    simp [Set.mem_symmDiff, hzS, hzT]

private lemma indicator_vadd_apply (A : Set ℝ) (c z : ℝ) :
    A.indicator (1 : ℝ → ℝ) (z - c) = (c +ᵥ A).indicator (1 : ℝ → ℝ) z := by
  by_cases h : z - c ∈ A
  · have hz : z ∈ c +ᵥ A := ⟨z - c, h, by simp [vadd_eq_add]⟩
    simp [h, hz]
  · have hz : z ∉ c +ᵥ A := by
      rintro ⟨a, ha, rfl⟩
      apply h
      simpa [vadd_eq_add] using ha
    simp [h, hz]

private lemma continuous_measureReal_symmDiff_vadd {A : Set ℝ} (hA : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) (b : ℝ) :
    Continuous fun c : ℝ ↦ volume.real ((c +ᵥ A) ∆ (b +ᵥ A)) := by
  let k : ℝ → ℝ := A.indicator 1
  have hk : Integrable k volume := (integrableOn_const hAfin).integrable_indicator hA
  have hcont : Continuous fun c : ℝ ↦ ∫ z : ℝ, ‖k (z - c) - k (z - b)‖ ∂volume :=
    hk.continuous_integral_norm_translate_sub b
  refine hcont.congr fun c ↦ ?_
  have hint :
      (∫ z : ℝ, ‖k (z - c) - k (z - b)‖ ∂volume) =
        ∫ z : ℝ, ((c +ᵥ A) ∆ (b +ᵥ A)).indicator (1 : ℝ → ℝ) z ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [k]
    rw [indicator_vadd_apply A c z, indicator_vadd_apply A b z, abs_indicator_sub_indicator]
  rw [hint, integral_indicator_one ((hA.const_vadd c).symmDiff (hA.const_vadd b))]

private lemma tendsto_measureReal_symmDiff_vadd {A : Set ℝ} (hA : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) (b : ℝ) :
    Tendsto (fun c : ℝ ↦ volume.real ((c +ᵥ A) ∆ (b +ᵥ A))) (𝓝 b) (𝓝 0) := by
  have h0 : volume.real ((b +ᵥ A) ∆ (b +ᵥ A)) = 0 := by simp
  rw [← h0]
  exact (continuous_measureReal_symmDiff_vadd hA hAfin b).continuousAt

private lemma symmDiff_inter_right_subset (S T B : Set ℝ) :
    (S ∩ B) ∆ (T ∩ B) ⊆ S ∆ T := by
  intro z hz
  rw [Set.mem_symmDiff] at hz ⊢
  rcases hz with ⟨⟨hzS, _⟩, hnT⟩ | ⟨⟨hzT, hzB⟩, hnS⟩
  · exact Or.inl ⟨hzS, fun h ↦ hnT ⟨h, ‹z ∈ B›⟩⟩
  · exact Or.inr ⟨hzT, fun h ↦ hnS ⟨h, hzB⟩⟩

private lemma symmDiff_inter_subset (S₀ S T₀ T : Set ℝ) :
    (S₀ ∩ T₀) ∆ (S ∩ T) ⊆ (S₀ ∆ S) ∪ (T₀ ∆ T) := by
  intro z hz
  rw [Set.mem_symmDiff] at hz
  rw [Set.mem_union, Set.mem_symmDiff, Set.mem_symmDiff]
  rcases hz with ⟨⟨hzS₀, hzT₀⟩, hn⟩ | ⟨⟨hzS, hzT⟩, hn⟩
  · by_cases hzS : z ∈ S
    · exact Or.inr (Or.inl ⟨hzT₀, fun hzT ↦ hn ⟨hzS, hzT⟩⟩)
    · exact Or.inl (Or.inl ⟨hzS₀, hzS⟩)
  · by_cases hzS₀ : z ∈ S₀
    · exact Or.inr (Or.inr ⟨hzT, fun hzT₀ ↦ hn ⟨hzS₀, hzT₀⟩⟩)
    · exact Or.inl (Or.inr ⟨hzS, hzS₀⟩)

private lemma symmDiff_vadd_subset (x : ℝ) (S₀ S : Set ℝ) :
    (x +ᵥ S₀) ∆ (x +ᵥ S) ⊆ x +ᵥ (S₀ ∆ S) := by
  intro z hz
  rw [Set.mem_symmDiff] at hz
  rcases hz with ⟨⟨a, ha₀, rfl⟩, hna⟩ | ⟨⟨a, ha, rfl⟩, hna₀⟩
  · refine ⟨a, Or.inl ⟨ha₀, fun h ↦ hna ⟨a, h, rfl⟩⟩, rfl⟩
  · refine ⟨a, Or.inr ⟨ha, fun h ↦ hna₀ ⟨a, h, rfl⟩⟩, rfl⟩

private lemma symmDiff_iInter_subset {ι : Type*} (S T : ι → Set ℝ) :
    (⋂ i, S i) ∆ (⋂ i, T i) ⊆ ⋃ i, (S i ∆ T i) := by
  intro z hz
  rw [Set.mem_symmDiff, mem_iInter, mem_iInter] at hz
  rw [mem_iUnion]
  rcases hz with ⟨hzS, hnT⟩ | ⟨hzT, hnS⟩
  · push Not at hnT
    rcases hnT with ⟨i, hi⟩
    exact ⟨i, Or.inl ⟨hzS i, hi⟩⟩
  · push Not at hnS
    rcases hnS with ⟨i, hi⟩
    exact ⟨i, Or.inr ⟨hzT i, hi⟩⟩

private lemma symmDiff_iUnion_subset {ι : Type*} (S T : ι → Set ℝ) :
    (⋃ i, S i) ∆ (⋃ i, T i) ⊆ ⋃ i, (S i ∆ T i) := by
  intro z hz
  rw [Set.mem_symmDiff, mem_iUnion, mem_iUnion] at hz
  rw [mem_iUnion]
  rcases hz with ⟨⟨i, hi⟩, hnT⟩ | ⟨⟨i, hi⟩, hnS⟩
  · push Not at hnT
    exact ⟨i, Or.inl ⟨hi, hnT i⟩⟩
  · push Not at hnS
    exact ⟨i, Or.inr ⟨hi, hnS i⟩⟩

private lemma volume_symmDiff_vadd_zero {A₀ A : Set ℝ} (h0 : volume (A₀ ∆ A) = 0) (x : ℝ) :
    volume ((x +ᵥ A₀) ∆ (x +ᵥ A)) = 0 :=
  measure_mono_null (symmDiff_vadd_subset x A₀ A) (by rwa [measure_vadd])

private lemma tendsto_finset_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i t hi ih =>
    have h_eq : (fun a ↦ ∑ j ∈ insert i t, f j a) = fun a ↦ f i a + ∑ j ∈ t, f j a := by
      ext a
      exact Finset.sum_insert hi
    rw [h_eq]
    simpa only [add_zero] using
      (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma measure_symmDiff_vadd_ne_top {A : Set ℝ} (hAfin : volume A ≠ ⊤) (c b : ℝ) :
    volume ((c +ᵥ A) ∆ (b +ᵥ A)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_
    (measure_mono (symmDiff_subset_union (s := c +ᵥ A) (t := b +ᵥ A)))
  have h1 : volume (c +ᵥ A) ≠ ⊤ := by rwa [measure_vadd]
  have h2 : volume (b +ᵥ A) ≠ ⊤ := by rwa [measure_vadd]
  exact measure_union_ne_top h1 h2

private lemma measureReal_inter_vadd_continuous_of_measurable {A B : Set ℝ}
    (hA : MeasurableSet A) (hAfin : volume A ≠ ⊤)
    (hB : MeasurableSet B) (hBfin : volume B ≠ ⊤) :
    Continuous fun x : ℝ ↦ volume.real ((x +ᵥ A) ∩ B) := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun c ↦ ?_)
    (tendsto_measureReal_symmDiff_vadd hA hAfin b)
  rw [Real.dist_eq]
  have hmeas_c : NullMeasurableSet ((c +ᵥ A) ∩ B) volume :=
    ((hA.const_vadd c).inter hB).nullMeasurableSet
  have hmeas_b : NullMeasurableSet ((b +ᵥ A) ∩ B) volume :=
    ((hA.const_vadd b).inter hB).nullMeasurableSet
  have hfin_c : volume ((c +ᵥ A) ∩ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hBfin (measure_mono inter_subset_right)
  have hfin_b : volume ((b +ᵥ A) ∩ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hBfin (measure_mono inter_subset_right)
  exact (abs_measureReal_sub_le_measureReal_symmDiff' hmeas_c hmeas_b hfin_c hfin_b).trans
    (measureReal_mono (symmDiff_inter_right_subset _ _ _) (measure_symmDiff_vadd_ne_top hAfin c b))

/-- For Lebesgue measurable subsets $A, B \subseteq \mathbb{R}$ of finite measure, the map
$x \mapsto \mathrm{vol}_{\mathbb{R}}((x + A) \cap B)$ is continuous on $\mathbb{R}$. -/
theorem measureReal_inter_vadd_continuous {A B : Set ℝ}
    (hA : NullMeasurableSet A volume) (hAfin : volume A ≠ ⊤)
    (hB : NullMeasurableSet B volume) (hBfin : volume B ≠ ⊤) :
    Continuous fun x : ℝ ↦ volume.real ((x +ᵥ A) ∩ B) := by
  obtain ⟨A₀, -, hA₀_meas, hA₀_ae⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨B₀, -, hB₀_meas, hB₀_ae⟩ := hB.exists_measurable_subset_ae_eq
  have hA₀_fin : volume A₀ ≠ ⊤ := by rwa [measure_congr hA₀_ae]
  have hB₀_fin : volume B₀ ≠ ⊤ := by rwa [measure_congr hB₀_ae]
  have hA₀_sd : volume (A₀ ∆ A) = 0 := measure_symmDiff_eq_zero_iff.mpr hA₀_ae
  have hB₀_sd : volume (B₀ ∆ B) = 0 := measure_symmDiff_eq_zero_iff.mpr hB₀_ae
  refine (measureReal_inter_vadd_continuous_of_measurable hA₀_meas hA₀_fin hB₀_meas hB₀_fin).congr
    fun x ↦ measureReal_congr (measure_symmDiff_eq_zero_iff.mp ?_)
  exact measure_mono_null (symmDiff_inter_subset (x +ᵥ A₀) (x +ᵥ A) B₀ B)
    (measure_union_null (volume_symmDiff_vadd_zero hA₀_sd x) hB₀_sd)

private lemma measureReal_iInter_vadd_continuous_of_measurable {n : ℕ} {A : Fin n → Set ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (hAfin : ∀ i, volume (A i) ≠ ⊤) :
    Continuous fun x : Fin n → ℝ ↦ volume.real (⋂ i : Fin n, (x i +ᵥ A i)) := by
  cases n with
  | zero =>
    have hconst : (fun x : Fin 0 → ℝ ↦ volume.real (⋂ i : Fin 0, (x i +ᵥ A i))) = fun _ ↦ 0 := by
      ext x
      simp [Measure.real]
    rw [hconst]
    exact continuous_const
  | succ m =>
    rw [continuous_iff_continuousAt]
    intro y
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hsum_tendsto :
        Tendsto (fun x : Fin (m + 1) → ℝ ↦
            ∑ i : Fin (m + 1), volume.real ((x i +ᵥ A i) ∆ (y i +ᵥ A i)))
          (𝓝 y) (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun i _ ↦
        (tendsto_measureReal_symmDiff_vadd (hA i) (hAfin i) (y i)).comp
          ((continuous_apply i).tendsto y)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun x ↦ ?_) hsum_tendsto
    rw [Real.dist_eq]
    have hmeas_x : NullMeasurableSet (⋂ i : Fin (m + 1), (x i +ᵥ A i)) volume :=
      (MeasurableSet.iInter fun i ↦ (hA i).const_vadd (x i)).nullMeasurableSet
    have hmeas_y : NullMeasurableSet (⋂ i : Fin (m + 1), (y i +ᵥ A i)) volume :=
      (MeasurableSet.iInter fun i ↦ (hA i).const_vadd (y i)).nullMeasurableSet
    have hfin_x : volume (⋂ i : Fin (m + 1), (x i +ᵥ A i)) ≠ ⊤ := by
      have h0 : volume (x 0 +ᵥ A 0) ≠ ⊤ := by rw [measure_vadd]; exact hAfin 0
      exact ne_top_of_le_ne_top h0 (measure_mono (iInter_subset _ 0))
    have hfin_y : volume (⋂ i : Fin (m + 1), (y i +ᵥ A i)) ≠ ⊤ := by
      have h0 : volume (y 0 +ᵥ A 0) ≠ ⊤ := by rw [measure_vadd]; exact hAfin 0
      exact ne_top_of_le_ne_top h0 (measure_mono (iInter_subset _ 0))
    have hunion_fin : volume (⋃ i : Fin (m + 1), ((x i +ᵥ A i) ∆ (y i +ᵥ A i))) ≠ ⊤ := by
      have hfin : volume (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))),
          ((x i +ᵥ A i) ∆ (y i +ᵥ A i))) ≠ ⊤ :=
        (measure_biUnion_lt_top (Finset.finite_toSet Finset.univ) fun i _ ↦
          (measure_symmDiff_vadd_ne_top (hAfin i) (x i) (y i)).lt_top).ne
      simpa only [Finset.mem_univ, iUnion_true] using hfin
    calc
      |volume.real (⋂ i : Fin (m + 1), (x i +ᵥ A i)) -
          volume.real (⋂ i : Fin (m + 1), (y i +ᵥ A i))|
          ≤ volume.real ((⋂ i : Fin (m + 1), (x i +ᵥ A i)) ∆
              (⋂ i : Fin (m + 1), (y i +ᵥ A i))) :=
            abs_measureReal_sub_le_measureReal_symmDiff' hmeas_x hmeas_y hfin_x hfin_y
      _ ≤ volume.real (⋃ i : Fin (m + 1), ((x i +ᵥ A i) ∆ (y i +ᵥ A i))) :=
            measureReal_mono (symmDiff_iInter_subset _ _) hunion_fin
      _ ≤ ∑ i : Fin (m + 1), volume.real ((x i +ᵥ A i) ∆ (y i +ᵥ A i)) := by
            have hle := measureReal_biUnion_finset_le (μ := volume) Finset.univ
              (fun i : Fin (m + 1) ↦ (x i +ᵥ A i) ∆ (y i +ᵥ A i))
            have huniv :
                (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), (x i +ᵥ A i) ∆ (y i +ᵥ A i)) =
                  ⋃ i : Fin (m + 1), (x i +ᵥ A i) ∆ (y i +ᵥ A i) := by
              simp
            rwa [huniv] at hle

/-- For Lebesgue measurable subsets $A_1, \dots, A_n \subseteq \mathbb{R}$ of finite measure,
the map $x \mapsto \mathrm{vol}_{\mathbb{R}}\!\left(\bigcap_{i=1}^n (x_i + A_i)\right)$ is
continuous on $\mathbb{R}^n$. -/
theorem measureReal_iInter_vadd_continuous {n : ℕ} {A : Fin n → Set ℝ}
    (hA : ∀ i, NullMeasurableSet (A i) volume) (hAfin : ∀ i, volume (A i) ≠ ⊤) :
    Continuous fun x : Fin n → ℝ ↦ volume.real (⋂ i : Fin n, (x i +ᵥ A i)) := by
  choose A₀ _ hA₀_meas hA₀_ae using fun i ↦ (hA i).exists_measurable_subset_ae_eq
  have hA₀_fin : ∀ i, volume (A₀ i) ≠ ⊤ := fun i ↦ by rw [measure_congr (hA₀_ae i)]; exact hAfin i
  have hA₀_sd : ∀ i, volume (A₀ i ∆ A i) = 0 := fun i ↦ measure_symmDiff_eq_zero_iff.mpr (hA₀_ae i)
  refine (measureReal_iInter_vadd_continuous_of_measurable hA₀_meas hA₀_fin).congr fun x ↦
    measureReal_congr (measure_symmDiff_eq_zero_iff.mp ?_)
  exact measure_mono_null (symmDiff_iInter_subset _ _)
    (measure_iUnion_null fun i ↦ volume_symmDiff_vadd_zero (hA₀_sd i) (x i))

private lemma measureReal_iUnion_vadd_inter_continuous_of_measurable {k : ℕ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hAfin : volume A ≠ ⊤)
    (hB : MeasurableSet B) (hBfin : volume B ≠ ⊤) :
    Continuous fun x : Fin k → ℝ ↦ volume.real ((⋃ j : Fin k, (x j +ᵥ A)) ∩ B) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hsum_tendsto :
      Tendsto (fun x : Fin k → ℝ ↦ ∑ j : Fin k, volume.real ((x j +ᵥ A) ∆ (y j +ᵥ A)))
        (𝓝 y) (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun j _ ↦
      (tendsto_measureReal_symmDiff_vadd hA hAfin (y j)).comp
        ((continuous_apply j).tendsto y)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun x ↦ ?_) hsum_tendsto
  rw [Real.dist_eq]
  have hmeas_x : NullMeasurableSet ((⋃ j : Fin k, (x j +ᵥ A)) ∩ B) volume :=
    ((MeasurableSet.iUnion fun j ↦ hA.const_vadd (x j)).inter hB).nullMeasurableSet
  have hmeas_y : NullMeasurableSet ((⋃ j : Fin k, (y j +ᵥ A)) ∩ B) volume :=
    ((MeasurableSet.iUnion fun j ↦ hA.const_vadd (y j)).inter hB).nullMeasurableSet
  have hfin_x : volume ((⋃ j : Fin k, (x j +ᵥ A)) ∩ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hBfin (measure_mono inter_subset_right)
  have hfin_y : volume ((⋃ j : Fin k, (y j +ᵥ A)) ∩ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hBfin (measure_mono inter_subset_right)
  have hunion_fin : volume (⋃ j : Fin k, ((x j +ᵥ A) ∆ (y j +ᵥ A))) ≠ ⊤ := by
    have hfin : volume (⋃ j ∈ (Finset.univ : Finset (Fin k)),
        ((x j +ᵥ A) ∆ (y j +ᵥ A))) ≠ ⊤ :=
      (measure_biUnion_lt_top (Finset.finite_toSet Finset.univ) fun j _ ↦
        (measure_symmDiff_vadd_ne_top hAfin (x j) (y j)).lt_top).ne
    simpa only [Finset.mem_univ, iUnion_true] using hfin
  have hsub :
      ((⋃ j : Fin k, (x j +ᵥ A)) ∩ B) ∆ ((⋃ j : Fin k, (y j +ᵥ A)) ∩ B) ⊆
        ⋃ j : Fin k, ((x j +ᵥ A) ∆ (y j +ᵥ A)) :=
    (symmDiff_inter_right_subset _ _ _).trans (symmDiff_iUnion_subset _ _)
  calc
    |volume.real ((⋃ j : Fin k, (x j +ᵥ A)) ∩ B) -
        volume.real ((⋃ j : Fin k, (y j +ᵥ A)) ∩ B)|
        ≤ volume.real (((⋃ j : Fin k, (x j +ᵥ A)) ∩ B) ∆ ((⋃ j : Fin k, (y j +ᵥ A)) ∩ B)) :=
          abs_measureReal_sub_le_measureReal_symmDiff' hmeas_x hmeas_y hfin_x hfin_y
    _ ≤ volume.real (⋃ j : Fin k, ((x j +ᵥ A) ∆ (y j +ᵥ A))) :=
          measureReal_mono hsub hunion_fin
    _ ≤ ∑ j : Fin k, volume.real ((x j +ᵥ A) ∆ (y j +ᵥ A)) := by
          have hle := measureReal_biUnion_finset_le (μ := volume) Finset.univ
            (fun j : Fin k ↦ (x j +ᵥ A) ∆ (y j +ᵥ A))
          have huniv :
              (⋃ j ∈ (Finset.univ : Finset (Fin k)), (x j +ᵥ A) ∆ (y j +ᵥ A)) =
                ⋃ j : Fin k, (x j +ᵥ A) ∆ (y j +ᵥ A) := by
            simp
          rwa [huniv] at hle

/-- For Lebesgue measurable subsets $A, B \subseteq \mathbb{R}$ of finite measure and
$k \in \mathbb{N}$, the map
$x \mapsto \mathrm{vol}_{\mathbb{R}}\!\left(\left(\bigcup_{j=1}^k (x_j + A)\right) \cap B\right)$
is continuous on $\mathbb{R}^k$. -/
theorem measureReal_iUnion_vadd_inter_continuous {k : ℕ} {A B : Set ℝ}
    (hA : NullMeasurableSet A volume) (hAfin : volume A ≠ ⊤)
    (hB : NullMeasurableSet B volume) (hBfin : volume B ≠ ⊤) :
    Continuous fun x : Fin k → ℝ ↦ volume.real ((⋃ j : Fin k, (x j +ᵥ A)) ∩ B) := by
  obtain ⟨A₀, -, hA₀_meas, hA₀_ae⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨B₀, -, hB₀_meas, hB₀_ae⟩ := hB.exists_measurable_subset_ae_eq
  have hA₀_fin : volume A₀ ≠ ⊤ := by rwa [measure_congr hA₀_ae]
  have hB₀_fin : volume B₀ ≠ ⊤ := by rwa [measure_congr hB₀_ae]
  have hA₀_sd : volume (A₀ ∆ A) = 0 := measure_symmDiff_eq_zero_iff.mpr hA₀_ae
  have hB₀_sd : volume (B₀ ∆ B) = 0 := measure_symmDiff_eq_zero_iff.mpr hB₀_ae
  refine (measureReal_iUnion_vadd_inter_continuous_of_measurable hA₀_meas hA₀_fin hB₀_meas
    hB₀_fin).congr fun x ↦ measureReal_congr (measure_symmDiff_eq_zero_iff.mp ?_)
  refine measure_mono_null ((symmDiff_inter_subset _ _ _ _).trans ?_)
    (measure_union_null (measure_iUnion_null fun j ↦ volume_symmDiff_vadd_zero hA₀_sd (x j)) hB₀_sd)
  exact union_subset_union_left _ (symmDiff_iUnion_subset _ _)

end MeasureTheory
