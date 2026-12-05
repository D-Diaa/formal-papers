module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Unconditional
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Affine-Scaled Haar Wavelets and Operational Cauchy Integrals

Foundational one-dimensional theory of Chen--Hsiao operational Haar wavelets on an arbitrary
interval $[A, B] \subset \mathbb{R}$, indexed by positive integers $i \ge 1$ in breadth-first
dyadic order ($i = 1$ for the scaling indicator $\mathbf{1}_{[A, B)}$ and $i = 2^j + k + 1$ for
dilation level $j \ge 0$ and translation $0 \le k < 2^j$), together with their repeated Cauchy
integrals $p_{\alpha, i}(x)$ of order $\alpha \in \mathbb{N}$.

## Main declarations

* `PaperLib.HaarWavelet.haarLevel`, `PaperLib.HaarWavelet.haarScale`,
  `PaperLib.HaarWavelet.haarTrans`, `PaperLib.HaarWavelet.haarIndex`,
  `PaperLib.HaarWavelet.haarIndexEquiv`: breadth-first dyadic level $j$, scale $m = 2^j$,
  translation $k$, composite index $2^j + k + 1$, and resolution-$J$ bijection onto
  $[2, 2 \cdot 2^J]$.
* `PaperLib.HaarWavelet.haarNode1`, `PaperLib.HaarWavelet.haarNode2`,
  `PaperLib.HaarWavelet.haarNode3`: left, midpoint, and right dyadic support nodes
  $\beta_1(i), \beta_2(i), \beta_3(i)$ on $[A, B]$ with uniform-grid and midpoint identities.
* `PaperLib.HaarWavelet.haarWavelet`: the affine-scaled Haar wavelet family $h_i$ on $[A, B]$,
  its affine unit-interval reduction `PaperLib.HaarWavelet.haarWavelet_eq_unit`, and bridges to
  `PaperLib.MeasureTheory.haar1D` and `TauCeti.unitInterval.haarFun`.
* `PaperLib.HaarWavelet.intervalIntegral_haarWavelet_mul`,
  `PaperLib.HaarWavelet.setIntegral_Ico_haarWavelet_mul`,
  `PaperLib.HaarWavelet.setIntegral_Icc_haarWavelet_mul`: exact $L^2([A, B])$ orthogonality and
  norm identities.
* `PaperLib.HaarWavelet.haarIntegral`: operational Cauchy integral $p_{\alpha, i}(x)$ with
  piecewise polynomial closed form `PaperLib.HaarWavelet.haarIntegral_eq_piecewise`, continuity,
  differentiation recurrence `PaperLib.HaarWavelet.hasDerivAt_haarIntegral`, and antiderivative
  recurrence `PaperLib.HaarWavelet.intervalIntegral_haarIntegral`.
* `PaperLib.HaarWavelet.haarIntegral2L2Norm`, `PaperLib.HaarWavelet.summable_haarIntegral2L2Norm`,
  `PaperLib.HaarWavelet.tsum_haarIntegral2L2Norm_gt_le`,
  `PaperLib.HaarWavelet.tsum_haarIntegral2L2Norm_pos_le`: post-support identities, uniform bounds
  on $p_{1, i}$ and $p_{2, i}$, and $L^2([0, 1])$ series tail bounds for $p_{2, i}$.
-/

public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Topology unitInterval

namespace PaperLib.HaarWavelet

/-! ### 1. Breadth-First Dyadic Index Decomposition -/

/-- Dyadic dilation level $j$ of the $i$-th Haar wavelet: $0$ for $i \le 1$, and
$\lfloor \log_2(i - 1) \rfloor$ for $i \ge 2$. -/
def haarLevel (i : ℕ) : ℕ := if i ≤ 1 then 0 else Nat.log 2 (i - 1)

theorem haarLevel_def (i : ℕ) : haarLevel i = if i ≤ 1 then 0 else Nat.log 2 (i - 1) := by rfl

/-- For $i \le 1$, `haarLevel i` equals `0`. -/
theorem haarLevel_of_le_one {i : ℕ} (hi : i ≤ 1) : haarLevel i = 0 := ite_eq_left hi

/-- For $i \ge 2$, `haarLevel i` equals `Nat.log 2 (i - 1)`. -/
theorem haarLevel_of_two_le {i : ℕ} (hi : 2 ≤ i) : haarLevel i = Nat.log 2 (i - 1) :=
  ite_eq_right (by omega)

@[simp, grind =] theorem haarLevel_zero : haarLevel 0 = 0 := by rfl

@[simp, grind =] theorem haarLevel_one : haarLevel 1 = 0 := by rfl

@[simp, grind =] theorem haarLevel_two : haarLevel 2 = 0 := by
  rw [haarLevel_of_two_le le_rfl]; simp

/-- Dyadic scale $m = 2^j$ of the $i$-th Haar wavelet, equal to $1$ for $i \le 1$. -/
def haarScale (i : ℕ) : ℕ := 2 ^ haarLevel i

theorem haarScale_def (i : ℕ) : haarScale i = 2 ^ haarLevel i := by rfl

/-- Every Haar scale $2^j$ is strictly positive. -/
theorem haarScale_pos (i : ℕ) : 0 < haarScale i := Nat.two_pow_pos (haarLevel i)

/-- Every Haar scale $2^j$ is at least $1$. -/
theorem one_le_haarScale (i : ℕ) : 1 ≤ haarScale i := haarScale_pos i

/-- For $i \le 1$, `haarScale i` equals `1`. -/
theorem haarScale_of_le_one {i : ℕ} (hi : i ≤ 1) : haarScale i = 1 := by
  rw [haarScale_def, haarLevel_of_le_one hi, pow_zero]

@[simp, grind =] theorem haarScale_zero : haarScale 0 = 1 := by rfl

@[simp, grind =] theorem haarScale_one : haarScale 1 = 1 := by rfl

@[simp, grind =] theorem haarScale_two : haarScale 2 = 1 := by
  rw [haarScale_def, haarLevel_two, pow_zero]

private lemma haarScale_le_pred {i : ℕ} (hi : 2 ≤ i) : haarScale i ≤ i - 1 := by
  rw [haarScale_def, haarLevel_of_two_le hi]; exact Nat.pow_log_le_self 2 (by omega)

private lemma pred_lt_two_mul_haarScale {i : ℕ} (hi : 2 ≤ i) : i - 1 < 2 * haarScale i := by
  rw [haarScale_def, haarLevel_of_two_le hi, ← pow_succ']
  exact Nat.lt_pow_succ_log_self one_lt_two (i - 1)

/-- Dyadic translation index $k$ of the $i$-th Haar wavelet: $0$ for $i \le 1$, and
$i - 1 - 2^j$ for $i \ge 2$. -/
def haarTrans (i : ℕ) : ℕ := if i ≤ 1 then 0 else i - 1 - haarScale i

theorem haarTrans_def (i : ℕ) : haarTrans i = if i ≤ 1 then 0 else i - 1 - haarScale i := by rfl

/-- For $i \le 1$, `haarTrans i` equals `0`. -/
theorem haarTrans_of_le_one {i : ℕ} (hi : i ≤ 1) : haarTrans i = 0 := ite_eq_left hi

/-- For $i \ge 2$, `haarTrans i` equals $i - 1 - \mathrm{haarScale}(i)$. -/
theorem haarTrans_of_two_le {i : ℕ} (hi : 2 ≤ i) : haarTrans i = i - 1 - haarScale i :=
  ite_eq_right (by omega)

@[simp, grind =] theorem haarTrans_zero : haarTrans 0 = 0 := by rfl

@[simp, grind =] theorem haarTrans_one : haarTrans 1 = 0 := by rfl

@[simp, grind =] theorem haarTrans_two : haarTrans 2 = 0 := by
  rw [haarTrans_of_two_le le_rfl, haarScale_two]

/-- The translation index $k$ is strictly bounded by the scale $m = 2^j$ for all
$i \in \mathbb{N}$. -/
theorem haarTrans_lt_haarScale (i : ℕ) : haarTrans i < haarScale i := by
  by_cases hi : i ≤ 1
  · rw [haarTrans_of_le_one hi, haarScale_of_le_one hi]; exact zero_lt_one
  · push Not at hi
    have hlt := pred_lt_two_mul_haarScale hi
    rw [haarTrans_of_two_le hi]; omega

/-- For $i \ge 2$, the scale and translation reconstruct $i = m + k + 1$. -/
theorem haarScale_add_haarTrans_add_one {i : ℕ} (hi : 2 ≤ i) :
    haarScale i + haarTrans i + 1 = i := by
  have hle := haarScale_le_pred hi; rw [haarTrans_of_two_le hi]; omega

/-- Composite Haar wavelet index $i = 2^j + k + 1$ for dilation level $j$ and translation $k$. -/
def haarIndex (j k : ℕ) : ℕ := 2 ^ j + k + 1

theorem haarIndex_def (j k : ℕ) : haarIndex j k = 2 ^ j + k + 1 := by rfl

/-- Every composite Haar index $2^j + k + 1$ is at least $2$. -/
theorem two_le_haarIndex (j k : ℕ) : 2 ≤ haarIndex j k := by
  have hpos := Nat.two_pow_pos j; rw [haarIndex_def]; omega

@[simp, grind =] theorem haarLevel_haarIndex {j k : ℕ} (hk : k < 2 ^ j) :
    haarLevel (haarIndex j k) = j := by
  rw [haarLevel_of_two_le (two_le_haarIndex j k), haarIndex_def, Nat.add_sub_cancel]
  exact Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)

@[simp, grind =] theorem haarScale_haarIndex {j k : ℕ} (hk : k < 2 ^ j) :
    haarScale (haarIndex j k) = 2 ^ j := by rw [haarScale_def, haarLevel_haarIndex hk]

@[simp, grind =] theorem haarTrans_haarIndex {j k : ℕ} (hk : k < 2 ^ j) :
    haarTrans (haarIndex j k) = k := by
  rw [haarTrans_of_two_le (two_le_haarIndex j k), haarScale_haarIndex hk, haarIndex_def]; omega

@[simp, grind =] theorem haarIndex_haarLevel_haarTrans {i : ℕ} (hi : 2 ≤ i) :
    haarIndex (haarLevel i) (haarTrans i) = i := by
  rw [haarIndex_def, ← haarScale_def]; exact haarScale_add_haarTrans_add_one hi

/-- Injectivity of `haarIndex` on valid dyadic level-translation pairs. -/
theorem haarIndex_inj {j₁ k₁ j₂ k₂ : ℕ} (hk₁ : k₁ < 2 ^ j₁) (hk₂ : k₂ < 2 ^ j₂) :
    haarIndex j₁ k₁ = haarIndex j₂ k₂ ↔ j₁ = j₂ ∧ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hj, hk⟩ ↦ hj ▸ hk ▸ rfl⟩
  have hj : j₁ = j₂ := by
    simpa only [haarLevel_haarIndex hk₁, haarLevel_haarIndex hk₂] using congrArg haarLevel h
  subst hj
  exact ⟨rfl, by
    simpa only [haarTrans_haarIndex hk₁, haarTrans_haarIndex hk₂] using congrArg haarTrans h⟩

/-- For $i \ge 2$, `haarLevel i ≤ J` holds if and only if $i \le 2 \cdot 2^J$. -/
theorem haarLevel_le_iff {i J : ℕ} (hi : 2 ≤ i) : haarLevel i ≤ J ↔ i ≤ 2 * 2 ^ J := by
  constructor
  · intro hj
    have hpow := Nat.pow_le_pow_right two_pos hj
    have hlt := pred_lt_two_mul_haarScale hi
    rw [haarScale_def] at hlt; omega
  · intro hiJ
    have hle := haarScale_le_pred hi
    rw [haarScale_def] at hle
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right one_lt_two).mp
      (by rw [pow_succ']; omega))

/-- For every $J, i \in \mathbb{N}$, $J < \mathrm{haarLevel}(i)$ holds if and only if
$2 \cdot 2^J < i$. -/
theorem lt_haarLevel_iff {J i : ℕ} : J < haarLevel i ↔ 2 * 2 ^ J < i := by
  by_cases hi : 2 ≤ i
  · rw [← not_le, haarLevel_le_iff hi, not_le]
  · have hpos := Nat.two_pow_pos J
    rw [haarLevel_of_le_one (by omega : i ≤ 1)]; omega

/-- Bijection between valid dyadic pairs $(j, k)$ up to maximum resolution $J$ ($j \le J$ and
$k < 2^j$) and wavelet indices $i \in [2, 2 \cdot 2^J]$. -/
def haarIndexEquiv (J : ℕ) :
    {p : ℕ × ℕ // p.1 ≤ J ∧ p.2 < 2 ^ p.1} ≃ Set.Icc 2 (2 * 2 ^ J) where
  toFun p := ⟨haarIndex p.1.1 p.1.2, two_le_haarIndex p.1.1 p.1.2, by
    have hpow := Nat.pow_le_pow_right two_pos p.2.1; rw [haarIndex_def]; have := p.2.2; omega⟩
  invFun i := ⟨(haarLevel i.1, haarTrans i.1),
    (haarLevel_le_iff i.2.1).mpr i.2.2, haarTrans_lt_haarScale i.1⟩
  left_inv p := by ext <;> dsimp only [haarIndex] <;>
    [exact haarLevel_haarIndex p.2.2; exact haarTrans_haarIndex p.2.2]
  right_inv i := Subtype.ext (haarIndex_haarLevel_haarTrans i.2.1)

@[simp, grind =] theorem coe_haarIndexEquiv_apply (J : ℕ)
    (p : {p : ℕ × ℕ // p.1 ≤ J ∧ p.2 < 2 ^ p.1}) :
    ((haarIndexEquiv J p : Set.Icc 2 (2 * 2 ^ J)) : ℕ) = haarIndex p.1.1 p.1.2 := by rfl

@[simp, grind =] theorem coe_haarIndexEquiv_symm_apply (J : ℕ) (i : Set.Icc 2 (2 * 2 ^ J)) :
    ((haarIndexEquiv J).symm i : ℕ × ℕ) = (haarLevel i.1, haarTrans i.1) := by rfl

/-! ### 2. Support Nodes on `[A, B]` -/

/-- Left support node $\beta_1(i) = A + \frac{k}{m}(B - A)$ of the $i$-th Haar wavelet on
$[A, B]$. -/
noncomputable def haarNode1 (A B : ℝ) (i : ℕ) : ℝ :=
  A + (haarTrans i : ℝ) / (haarScale i : ℝ) * (B - A)

/-- Midpoint node $\beta_2(i) = A + \frac{2k + 1}{2m}(B - A)$ of the $i$-th Haar wavelet on
$[A, B]$. -/
noncomputable def haarNode2 (A B : ℝ) (i : ℕ) : ℝ :=
  A + (2 * (haarTrans i : ℝ) + 1) / (2 * (haarScale i : ℝ)) * (B - A)

/-- Right support node $\beta_3(i) = A + \frac{k + 1}{m}(B - A)$ of the $i$-th Haar wavelet on
$[A, B]$. -/
noncomputable def haarNode3 (A B : ℝ) (i : ℕ) : ℝ :=
  A + ((haarTrans i : ℝ) + 1) / (haarScale i : ℝ) * (B - A)

theorem haarNode1_def (A B : ℝ) (i : ℕ) :
    haarNode1 A B i = A + (haarTrans i : ℝ) / (haarScale i : ℝ) * (B - A) := by rfl

theorem haarNode2_def (A B : ℝ) (i : ℕ) :
    haarNode2 A B i = A + (2 * (haarTrans i : ℝ) + 1) / (2 * (haarScale i : ℝ)) * (B - A) := by rfl

theorem haarNode3_def (A B : ℝ) (i : ℕ) :
    haarNode3 A B i = A + ((haarTrans i : ℝ) + 1) / (haarScale i : ℝ) * (B - A) := by rfl

private lemma haarScale_cast_pos (i : ℕ) : (0 : ℝ) < (haarScale i : ℝ) := by
  exact_mod_cast haarScale_pos i

private lemma haarScale_cast_ne_zero (i : ℕ) : (haarScale i : ℝ) ≠ 0 :=
  (haarScale_cast_pos i).ne'

/-- Grid-step representation $\beta_1(i) = A + 2k \zeta \Delta x$ with $M = 2^J$,
$\zeta = M / m$, and $\Delta x = (B - A) / (2M)$. -/
theorem haarNode1_eq_grid (A B : ℝ) (J i : ℕ) :
    haarNode1 A B i =
      A + 2 * (haarTrans i : ℝ) * (((2 ^ J : ℕ) : ℝ) / (haarScale i : ℝ)) *
        ((B - A) / (2 * ((2 ^ J : ℕ) : ℝ))) := by
  have hm := haarScale_cast_ne_zero i; have hM : ((2 ^ J : ℕ) : ℝ) ≠ 0 := by positivity
  rw [haarNode1_def]; field_simp

/-- Grid-step representation $\beta_2(i) = A + (2k + 1) \zeta \Delta x$ with $M = 2^J$,
$\zeta = M / m$, and $\Delta x = (B - A) / (2M)$. -/
theorem haarNode2_eq_grid (A B : ℝ) (J i : ℕ) :
    haarNode2 A B i =
      A + (2 * (haarTrans i : ℝ) + 1) * (((2 ^ J : ℕ) : ℝ) / (haarScale i : ℝ)) *
        ((B - A) / (2 * ((2 ^ J : ℕ) : ℝ))) := by
  have hm := haarScale_cast_ne_zero i; have hM : ((2 ^ J : ℕ) : ℝ) ≠ 0 := by positivity
  rw [haarNode2_def]; field_simp

/-- Grid-step representation $\beta_3(i) = A + 2(k + 1) \zeta \Delta x$ with $M = 2^J$,
$\zeta = M / m$, and $\Delta x = (B - A) / (2M)$. -/
theorem haarNode3_eq_grid (A B : ℝ) (J i : ℕ) :
    haarNode3 A B i =
      A + 2 * ((haarTrans i : ℝ) + 1) * (((2 ^ J : ℕ) : ℝ) / (haarScale i : ℝ)) *
        ((B - A) / (2 * ((2 ^ J : ℕ) : ℝ))) := by
  have hm := haarScale_cast_ne_zero i; have hM : ((2 ^ J : ℕ) : ℝ) ≠ 0 := by positivity
  rw [haarNode3_def]; field_simp

private lemma nat_div_haarScale_cast {J i : ℕ} (hj : haarLevel i ≤ J) :
    (((2 ^ J / haarScale i : ℕ) : ℝ)) = ((2 ^ J : ℕ) : ℝ) / (haarScale i : ℝ) := by
  rw [haarScale_def]; exact Nat.cast_div (Nat.pow_dvd_pow 2 hj) (by positivity)

/-- Integer-stride grid representation $\beta_1(i) = A + 2k (2^J / m) \Delta x$ when
$\mathrm{haarLevel}(i) \le J$. -/
theorem haarNode1_eq_nat_grid (A B : ℝ) {J i : ℕ} (hj : haarLevel i ≤ J) :
    haarNode1 A B i =
      A + 2 * (haarTrans i : ℝ) * ((2 ^ J / haarScale i : ℕ) : ℝ) *
        ((B - A) / (2 * ((2 ^ J : ℕ) : ℝ))) := by
  rw [nat_div_haarScale_cast hj, ← haarNode1_eq_grid]

/-- Integer-stride grid representation $\beta_2(i) = A + (2k + 1)(2^J / m) \Delta x$ when
$\mathrm{haarLevel}(i) \le J$. -/
theorem haarNode2_eq_nat_grid (A B : ℝ) {J i : ℕ} (hj : haarLevel i ≤ J) :
    haarNode2 A B i =
      A + (2 * (haarTrans i : ℝ) + 1) * ((2 ^ J / haarScale i : ℕ) : ℝ) *
        ((B - A) / (2 * ((2 ^ J : ℕ) : ℝ))) := by
  rw [nat_div_haarScale_cast hj, ← haarNode2_eq_grid]

/-- Integer-stride grid representation $\beta_3(i) = A + 2(k + 1)(2^J / m) \Delta x$ when
$\mathrm{haarLevel}(i) \le J$. -/
theorem haarNode3_eq_nat_grid (A B : ℝ) {J i : ℕ} (hj : haarLevel i ≤ J) :
    haarNode3 A B i =
      A + 2 * ((haarTrans i : ℝ) + 1) * ((2 ^ J / haarScale i : ℕ) : ℝ) *
        ((B - A) / (2 * ((2 ^ J : ℕ) : ℝ))) := by
  rw [nat_div_haarScale_cast hj, ← haarNode3_eq_grid]

/-- Left half-support length $\beta_2(i) - \beta_1(i) = (B - A) / (2m)$. -/
theorem haarNode2_sub_haarNode1 (A B : ℝ) (i : ℕ) :
    haarNode2 A B i - haarNode1 A B i = (B - A) / (2 * (haarScale i : ℝ)) := by
  have hm := haarScale_cast_ne_zero i; rw [haarNode2_def, haarNode1_def]; field_simp; ring

/-- Right half-support length $\beta_3(i) - \beta_2(i) = (B - A) / (2m)$. -/
theorem haarNode3_sub_haarNode2 (A B : ℝ) (i : ℕ) :
    haarNode3 A B i - haarNode2 A B i = (B - A) / (2 * (haarScale i : ℝ)) := by
  have hm := haarScale_cast_ne_zero i; rw [haarNode3_def, haarNode2_def]; field_simp; ring

/-- Full support length $\beta_3(i) - \beta_1(i) = (B - A) / m$. -/
theorem haarNode3_sub_haarNode1 (A B : ℝ) (i : ℕ) :
    haarNode3 A B i - haarNode1 A B i = (B - A) / (haarScale i : ℝ) := by
  have hm := haarScale_cast_ne_zero i; rw [haarNode3_def, haarNode1_def]; field_simp; ring

/-- The node $\beta_2(i)$ is the midpoint of $\beta_1(i)$ and $\beta_3(i)$. -/
theorem haarNode2_eq_midpoint (A B : ℝ) (i : ℕ) :
    haarNode2 A B i = (haarNode1 A B i + haarNode3 A B i) / 2 := by
  have h1 := haarNode2_sub_haarNode1 A B i; have h2 := haarNode3_sub_haarNode2 A B i; linarith

/-- For $A \le B$, the left node satisfies $A \le \beta_1(i)$. -/
theorem le_haarNode1 {A B : ℝ} (hAB : A ≤ B) (i : ℕ) : A ≤ haarNode1 A B i := by
  rw [haarNode1_def]
  have h0 : 0 ≤ (haarTrans i : ℝ) / (haarScale i : ℝ) * (B - A) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (haarScale_cast_pos i).le) (sub_nonneg.mpr hAB)
  linarith

/-- For $A \le B$, $\beta_1(i) \le \beta_2(i)$. -/
theorem haarNode1_le_haarNode2 {A B : ℝ} (hAB : A ≤ B) (i : ℕ) :
    haarNode1 A B i ≤ haarNode2 A B i := by
  have h := haarNode2_sub_haarNode1 A B i
  have h0 : 0 ≤ (B - A) / (2 * (haarScale i : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hAB) (mul_nonneg zero_le_two (haarScale_cast_pos i).le)
  linarith

/-- For $A < B$, $\beta_1(i) < \beta_2(i)$. -/
theorem haarNode1_lt_haarNode2 {A B : ℝ} (hAB : A < B) (i : ℕ) :
    haarNode1 A B i < haarNode2 A B i := by
  have h := haarNode2_sub_haarNode1 A B i
  have h0 : 0 < (B - A) / (2 * (haarScale i : ℝ)) :=
    div_pos (sub_pos.mpr hAB) (mul_pos two_pos (haarScale_cast_pos i))
  linarith

/-- For $A \le B$, $\beta_2(i) \le \beta_3(i)$. -/
theorem haarNode2_le_haarNode3 {A B : ℝ} (hAB : A ≤ B) (i : ℕ) :
    haarNode2 A B i ≤ haarNode3 A B i := by
  have h := haarNode3_sub_haarNode2 A B i
  have h0 : 0 ≤ (B - A) / (2 * (haarScale i : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hAB) (mul_nonneg zero_le_two (haarScale_cast_pos i).le)
  linarith

/-- For $A < B$, $\beta_2(i) < \beta_3(i)$. -/
theorem haarNode2_lt_haarNode3 {A B : ℝ} (hAB : A < B) (i : ℕ) :
    haarNode2 A B i < haarNode3 A B i := by
  have h := haarNode3_sub_haarNode2 A B i
  have h0 : 0 < (B - A) / (2 * (haarScale i : ℝ)) :=
    div_pos (sub_pos.mpr hAB) (mul_pos two_pos (haarScale_cast_pos i))
  linarith

/-- For $A \le B$, the right node satisfies $\beta_3(i) \le B$. -/
theorem haarNode3_le {A B : ℝ} (hAB : A ≤ B) (i : ℕ) : haarNode3 A B i ≤ B := by
  rw [haarNode3_def]
  have hk : (haarTrans i : ℝ) + 1 ≤ (haarScale i : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (haarTrans_lt_haarScale i)
  have hmul : ((haarTrans i : ℝ) + 1) / (haarScale i : ℝ) * (B - A) ≤ 1 * (B - A) :=
    mul_le_mul_of_nonneg_right ((div_le_one (haarScale_cast_pos i)).mpr hk) (sub_nonneg.mpr hAB)
  linarith

private lemma haarNode1_affine (A B : ℝ) (i : ℕ) :
    haarNode1 A B i = A + haarNode1 0 1 i * (B - A) := by rw [haarNode1_def, haarNode1_def]; ring

private lemma haarNode2_affine (A B : ℝ) (i : ℕ) :
    haarNode2 A B i = A + haarNode2 0 1 i * (B - A) := by rw [haarNode2_def, haarNode2_def]; ring

private lemma haarNode3_affine (A B : ℝ) (i : ℕ) :
    haarNode3 A B i = A + haarNode3 0 1 i * (B - A) := by rw [haarNode3_def, haarNode3_def]; ring

/-! ### 3. Affine-Scaled Haar Wavelets and Upstream Bridges -/

/-- The $i$-th affine-scaled Haar wavelet $h_i$ on $[A, B]$: $0$ for $i = 0$, the constant
indicator $\mathbf{1}_{[A, B)}$ for $i = 1$, and
$\mathbf{1}_{[\beta_1(i), \beta_2(i))} - \mathbf{1}_{[\beta_2(i), \beta_3(i))}$ for $i \ge 2$. -/
noncomputable def haarWavelet (A B : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => (Set.Ico A B).indicator 1 x
  | i + 2, x =>
      (Set.Ico (haarNode1 A B (i + 2)) (haarNode2 A B (i + 2))).indicator 1 x -
        (Set.Ico (haarNode2 A B (i + 2)) (haarNode3 A B (i + 2))).indicator 1 x

@[simp, grind =] theorem haarWavelet_zero (A B : ℝ) (x : ℝ) : haarWavelet A B 0 x = 0 := by rfl

@[simp, grind =] theorem haarWavelet_one (A B : ℝ) (x : ℝ) :
    haarWavelet A B 1 x = (Set.Ico A B).indicator 1 x := by rfl

/-- Explicit difference-of-indicators representation of `haarWavelet A B i` for $i \ge 2$. -/
theorem haarWavelet_of_two_le (A B : ℝ) {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    haarWavelet A B i x =
      (Set.Ico (haarNode1 A B i) (haarNode2 A B i)).indicator 1 x -
        (Set.Ico (haarNode2 A B i) (haarNode3 A B i)).indicator 1 x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [Nat.add_comm 2 k]; rfl

/-- Every Haar wavelet vanishes outside $[A, B)$. -/
theorem haarWavelet_eq_zero_of_notMem_Ico (A B : ℝ) (i : ℕ) {x : ℝ}
    (hx : x ∉ Set.Ico A B) : haarWavelet A B i x = 0 := by
  rcases i with _ | _ | i
  · rfl
  · exact Set.indicator_of_notMem hx 1
  · rw [haarWavelet_of_two_le A B (by omega : 2 ≤ i + 2) x]
    by_cases hAB : A ≤ B
    · have h1 : x ∉ Set.Ico (haarNode1 A B (i + 2)) (haarNode2 A B (i + 2)) := fun hm ↦
        hx ⟨(le_haarNode1 hAB _).trans hm.1,
          hm.2.trans_le ((haarNode2_le_haarNode3 hAB _).trans (haarNode3_le hAB _))⟩
      have h2 : x ∉ Set.Ico (haarNode2 A B (i + 2)) (haarNode3 A B (i + 2)) := fun hm ↦
        hx ⟨((le_haarNode1 hAB _).trans (haarNode1_le_haarNode2 hAB _)).trans hm.1,
          hm.2.trans_le (haarNode3_le hAB _)⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_self]
    · push Not at hAB
      have hneg : (B - A) / (2 * (haarScale (i + 2) : ℝ)) < 0 :=
        div_neg_of_neg_of_pos (sub_neg.mpr hAB) (mul_pos two_pos (haarScale_cast_pos _))
      have h12 := haarNode2_sub_haarNode1 A B (i + 2)
      have h23 := haarNode3_sub_haarNode2 A B (i + 2)
      have h1 : x ∉ Set.Ico (haarNode1 A B (i + 2)) (haarNode2 A B (i + 2)) :=
        fun ⟨hl, hr⟩ ↦ by linarith
      have h2 : x ∉ Set.Ico (haarNode2 A B (i + 2)) (haarNode3 A B (i + 2)) :=
        fun ⟨hl, hr⟩ ↦ by linarith
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_self]

private lemma indicator_one_congr {α β : Type*} {s : Set α} {t : Set β} {x : α} {y : β}
    (h : x ∈ s ↔ y ∈ t) : s.indicator (1 : α → ℝ) x = t.indicator (1 : β → ℝ) y := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.mp hx), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h.mpr hx)]

private lemma mem_Ico_affine_iff {A B a b x : ℝ} (hAB : A < B) :
    x ∈ Set.Ico (A + a * (B - A)) (A + b * (B - A)) ↔
      (x - A) / (B - A) ∈ Set.Ico a b := by
  have hpos : 0 < B - A := sub_pos.mpr hAB
  simp only [Set.mem_Ico, le_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Affine scaling reduction of `haarWavelet A B i` to the unit interval $[0, 1)$. -/
theorem haarWavelet_eq_unit {A B : ℝ} (hAB : A < B) (i : ℕ) (x : ℝ) :
    haarWavelet A B i x = haarWavelet 0 1 i ((x - A) / (B - A)) := by
  rcases i with _ | _ | i
  · rfl
  · rw [haarWavelet_one, haarWavelet_one]
    refine indicator_one_congr ?_
    have h := mem_Ico_affine_iff (a := 0) (b := 1) hAB (x := x)
    rwa [show A + 0 * (B - A) = A by ring, show A + 1 * (B - A) = B by ring] at h
  · rw [haarWavelet_of_two_le A B (by omega : 2 ≤ i + 2) x,
      haarWavelet_of_two_le 0 1 (by omega : 2 ≤ i + 2) ((x - A) / (B - A))]
    congr 1
    · refine indicator_one_congr ?_
      rw [haarNode1_affine A B, haarNode2_affine A B]; exact mem_Ico_affine_iff hAB
    · refine indicator_one_congr ?_
      rw [haarNode2_affine A B, haarNode3_affine A B]; exact mem_Ico_affine_iff hAB

/-- On $[0, 1)$, the first Haar wavelet $h_1$ coincides with `PaperLib.MeasureTheory.haar1D 0 0`. -/
theorem haarWavelet_zero_one_one : haarWavelet 0 1 1 = PaperLib.MeasureTheory.haar1D 0 0 := by
  funext x; rw [haarWavelet_one, PaperLib.MeasureTheory.haar1D_zero]

/-- On $[0, 1)$, the Haar wavelet of valid dyadic index `haarIndex j k` coincides with
`PaperLib.MeasureTheory.haar1D (j + 1) k`. -/
theorem haarWavelet_zero_one_haarIndex {j k : ℕ} (hk : k < 2 ^ j) :
    haarWavelet 0 1 (haarIndex j k) = PaperLib.MeasureTheory.haar1D (j + 1) k := by
  funext x
  rw [haarWavelet_of_two_le 0 1 (two_le_haarIndex j k) x, PaperLib.MeasureTheory.haar1D_succ]
  have hzpow : (2 : ℝ) ^ (-((j : ℤ) + 1)) = (2 * ((2 ^ j : ℕ) : ℝ))⁻¹ := by
    rw [zpow_neg, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_succ']; push_cast; rfl
  have h1 : Set.Ico (haarNode1 0 1 (haarIndex j k)) (haarNode2 0 1 (haarIndex j k)) =
      PaperLib.MeasureTheory.dyadicInterval1D ((j : ℤ) + 1) (2 * (k : ℤ)) := by
    rw [PaperLib.MeasureTheory.dyadicInterval1D_def, haarNode1_def, haarNode2_def,
      haarTrans_haarIndex hk, haarScale_haarIndex hk, hzpow]
    congr 1 <;> push_cast <;> ring
  have h2 : Set.Ico (haarNode2 0 1 (haarIndex j k)) (haarNode3 0 1 (haarIndex j k)) =
      PaperLib.MeasureTheory.dyadicInterval1D ((j : ℤ) + 1) (2 * (k : ℤ) + 1) := by
    rw [PaperLib.MeasureTheory.dyadicInterval1D_def, haarNode2_def, haarNode3_def,
      haarTrans_haarIndex hk, haarScale_haarIndex hk, hzpow]
    congr 1 <;> push_cast <;> ring
  rw [h1, h2]

/-- On $[0, 1)$, for every $i \ge 2$, `haarWavelet 0 1 i` coincides with
`PaperLib.MeasureTheory.haar1D (haarLevel i + 1) (haarTrans i)`. -/
theorem haarWavelet_zero_one_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    haarWavelet 0 1 i = PaperLib.MeasureTheory.haar1D (haarLevel i + 1) (haarTrans i) := by
  conv_lhs => rw [← haarIndex_haarLevel_haarTrans hi]
  exact haarWavelet_zero_one_haarIndex (haarTrans_lt_haarScale i)

private lemma mem_dyadicCell_iff_Ico {l q : ℕ} (hq : q < 2 ^ l) {x : I} (hx : (x : ℝ) < 1) :
    x ∈ TauCeti.unitInterval.dyadicCell (2 ^ l + q) ↔
      (x : ℝ) ∈ Set.Ico ((q : ℝ) / ((2 ^ l : ℕ) : ℝ)) (((q : ℝ) + 1) / ((2 ^ l : ℕ) : ℝ)) := by
  have hpos : 0 < 2 ^ l + q := by have := Nat.two_pow_pos l; omega
  have hlog : Nat.log 2 (2 ^ l + q) = l :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)
  rw [TauCeti.unitInterval.dyadicCell_eq_preimage_cellIdx hpos, hlog, Nat.add_sub_cancel_left,
    Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
  rcases (Nat.succ_le_of_lt hq).lt_or_eq with hlt | heq
  · exact TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt hlt x
  · rw [show q = 2 ^ l - 1 by omega,
      TauCeti.unitInterval.cellIdx_eq_sub_one_iff (Nat.two_pow_pos l) x]
    have htop : (((2 ^ l - 1 : ℕ) : ℝ) + 1) / ((2 ^ l : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (Nat.two_pow_pos l), Nat.cast_one, sub_add_cancel, div_self (by positivity)]
    rw [htop]; exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩

/-- Pointwise agreement on $[0, 1)$ between `haarWavelet 0 1 i` and
`TauCeti.unitInterval.haarFun (i - 1)` for $i \ge 1$. -/
theorem haarWavelet_zero_one_coe_eq_haarFun {i : ℕ} (hi : 1 ≤ i) {x : I} (hx : (x : ℝ) < 1) :
    haarWavelet 0 1 i (x : ℝ) = TauCeti.unitInterval.haarFun (i - 1) x := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have hx01 : (x : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨x.2.1, hx⟩
    rw [haarWavelet_one, Set.indicator_of_mem hx01, Pi.one_apply, Nat.sub_self,
      TauCeti.unitInterval.haarFun_zero, Pi.one_apply]
  · have hi2' : 2 ≤ i := hi2
    have hdecomp : i - 1 = 2 ^ haarLevel i + haarTrans i := by
      have h := haarScale_add_haarTrans_add_one hi2'; rw [haarScale_def] at h; omega
    have hk : haarTrans i < 2 ^ haarLevel i := haarTrans_lt_haarScale i
    have hp : ((2 : ℝ) ^ haarLevel i) ≠ 0 := by positivity
    rw [haarWavelet_of_two_le 0 1 hi2' (x : ℝ),
      TauCeti.unitInterval.haarFun_of_ne_zero (by omega : i - 1 ≠ 0), Pi.sub_apply]
    congr 1
    · refine (indicator_one_congr ?_).symm
      rw [show 2 * (i - 1) = 2 ^ (haarLevel i + 1) + 2 * haarTrans i by
          rw [hdecomp, pow_succ']; ring,
        mem_dyadicCell_iff_Ico (by rw [pow_succ']; omega) hx,
        show haarNode1 0 1 i = ((2 * haarTrans i : ℕ) : ℝ) / ((2 ^ (haarLevel i + 1) : ℕ) : ℝ) by
          rw [haarNode1_def, haarScale_def, pow_succ']; push_cast; field_simp; ring,
        show haarNode2 0 1 i =
            (((2 * haarTrans i : ℕ) : ℝ) + 1) / ((2 ^ (haarLevel i + 1) : ℕ) : ℝ) by
          rw [haarNode2_def, haarScale_def, pow_succ']; push_cast; ring]
    · refine (indicator_one_congr ?_).symm
      rw [show 2 * (i - 1) + 1 = 2 ^ (haarLevel i + 1) + (2 * haarTrans i + 1) by
          rw [hdecomp, pow_succ']; ring,
        mem_dyadicCell_iff_Ico (by rw [pow_succ']; omega) hx,
        show haarNode2 0 1 i =
            ((2 * haarTrans i + 1 : ℕ) : ℝ) / ((2 ^ (haarLevel i + 1) : ℕ) : ℝ) by
          rw [haarNode2_def, haarScale_def, pow_succ']; push_cast; ring,
        show haarNode3 0 1 i =
            (((2 * haarTrans i + 1 : ℕ) : ℝ) + 1) / ((2 ^ (haarLevel i + 1) : ℕ) : ℝ) by
          rw [haarNode3_def, haarScale_def, pow_succ']; push_cast; field_simp; ring]

/-- Bridge on $x \in [0, 1)$ from `haarWavelet 0 1 i x` to
`TauCeti.unitInterval.haarFun (i - 1)` for $i \ge 1$. -/
theorem haarWavelet_zero_one_eq_haarFun {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    haarWavelet 0 1 i x = TauCeti.unitInterval.haarFun (i - 1) ⟨x, Set.Ico_subset_Icc_self hx⟩ :=
  haarWavelet_zero_one_coe_eq_haarFun hi (x := ⟨x, Set.Ico_subset_Icc_self hx⟩) hx.2

/-! ### 4. Measurability, Integrability, Zero Mean, and $L^2$ Orthogonality -/

/-- Every Haar wavelet takes values in $\{-1, 0, 1\}$. -/
theorem haarWavelet_mem_values (A B : ℝ) (i : ℕ) (x : ℝ) :
    haarWavelet A B i x = -1 ∨ haarWavelet A B i x = 0 ∨ haarWavelet A B i x = 1 := by
  rcases i with _ | _ | i
  · exact Or.inr (Or.inl rfl)
  · rw [haarWavelet_one]; by_cases hx : x ∈ Set.Ico A B <;> simp [hx]
  · rw [haarWavelet_of_two_le A B (by omega : 2 ≤ i + 2) x]
    by_cases h1 : x ∈ Set.Ico (haarNode1 A B (i + 2)) (haarNode2 A B (i + 2))
    · have h2 : x ∉ Set.Ico (haarNode2 A B (i + 2)) (haarNode3 A B (i + 2)) :=
        fun hm ↦ not_lt_of_ge hm.1 h1.2
      simp [h1, h2]
    · by_cases h2 : x ∈ Set.Ico (haarNode2 A B (i + 2)) (haarNode3 A B (i + 2)) <;> simp [h1, h2]

/-- Pointwise bound $|h_i(x)| \le 1$ for every $A, B, x \in \mathbb{R}$ and $i \in \mathbb{N}$. -/
theorem abs_haarWavelet_le_one (A B : ℝ) (i : ℕ) (x : ℝ) : |haarWavelet A B i x| ≤ 1 := by
  rcases haarWavelet_mem_values A B i x with h | h | h <;> rw [h] <;> norm_num

@[fun_prop] theorem measurable_haarWavelet (A B : ℝ) (i : ℕ) : Measurable (haarWavelet A B i) := by
  rcases i with _ | _ | i
  · exact measurable_const
  · exact measurable_const.indicator measurableSet_Ico
  · exact (measurable_const.indicator measurableSet_Ico).sub
      (measurable_const.indicator measurableSet_Ico)

/-- Every Haar wavelet on $[A, B]$ is integrable over $\mathbb{R}$ with respect to Lebesgue
measure. -/
theorem integrable_haarWavelet (A B : ℝ) (i : ℕ) : Integrable (haarWavelet A B i) := by
  have h_on : IntegrableOn (haarWavelet A B i) (Set.Ico A B) volume :=
    IntegrableOn.of_bound (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
      (measurable_haarWavelet A B i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_haarWavelet_le_one A B i x)
  have h_ind : (Set.Ico A B).indicator (haarWavelet A B i) = haarWavelet A B i := by
    funext x; by_cases hx : x ∈ Set.Ico A B
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, haarWavelet_eq_zero_of_notMem_Ico A B i hx]
  rw [← h_ind]; exact h_on.integrable_indicator measurableSet_Ico

/-- Product of any two Haar wavelets on $[A, B]$ is integrable over $\mathbb{R}$. -/
theorem integrable_haarWavelet_mul (A B : ℝ) (i i' : ℕ) :
    Integrable (fun x ↦ haarWavelet A B i x * haarWavelet A B i' x) :=
  (integrable_haarWavelet A B i).norm.mono'
    ((measurable_haarWavelet A B i).mul (measurable_haarWavelet A B i')).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_haarWavelet_le_one A B i' x)
        (abs_nonneg _)).trans_eq (mul_one _))

/-- Every non-constant Haar wavelet ($i \ge 2$) has zero mean over $\mathbb{R}$. -/
theorem integral_haarWavelet_eq_zero (A B : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    ∫ x, haarWavelet A B i x = 0 := by
  have hint (a b : ℝ) : Integrable ((Set.Ico a b).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ))
      (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ico
  simp_rw [haarWavelet_of_two_le A B hi]
  rw [integral_sub (hint _ _) (hint _ _), integral_indicator_one measurableSet_Ico,
    integral_indicator_one measurableSet_Ico, measureReal_def, measureReal_def, Real.volume_Ico,
    Real.volume_Ico, haarNode2_sub_haarNode1, haarNode3_sub_haarNode2, sub_self]

/-- Every non-constant Haar wavelet ($i \ge 2$) has zero set integral over $[A, B)$. -/
theorem setIntegral_Ico_haarWavelet_eq_zero (A B : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    ∫ x in Set.Ico A B, haarWavelet A B i x = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ haarWavelet_eq_zero_of_notMem_Ico A B i hx]
  exact integral_haarWavelet_eq_zero A B hi

/-- Every non-constant Haar wavelet ($i \ge 2$) has zero set integral over $[A, B]$. -/
theorem setIntegral_Icc_haarWavelet_eq_zero (A B : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    ∫ x in Set.Icc A B, haarWavelet A B i x = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
  exact setIntegral_Ico_haarWavelet_eq_zero A B hi

/-- Every non-constant Haar wavelet ($i \ge 2$) has zero interval integral over $A..B$. -/
theorem intervalIntegral_haarWavelet_eq_zero (A B : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    ∫ x in A..B, haarWavelet A B i x = 0 := by
  by_cases hAB : A ≤ B
  · rw [intervalIntegral.integral_of_le hAB, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
    exact setIntegral_Ico_haarWavelet_eq_zero A B hi
  · push Not at hAB
    rw [intervalIntegral.integral_of_ge hAB.le,
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦
        haarWavelet_eq_zero_of_notMem_Ico A B i fun ⟨h1, h2⟩ ↦ by linarith, neg_zero]

private lemma haarWavelet_zero_one_eq_haar1D_pair {i : ℕ} (hi : 1 ≤ i) :
    haarWavelet 0 1 i =
      PaperLib.MeasureTheory.haar1D (if i = 1 then 0 else haarLevel i + 1)
        (if i = 1 then 0 else haarTrans i) := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp only [↓reduceIte]; exact haarWavelet_zero_one_one
  · simp only [show i ≠ 1 by omega, ↓reduceIte]; exact haarWavelet_zero_one_of_two_le hi2

private lemma haar1D_pair_posBound (i : ℕ) :
    (if i = 1 then 0 else haarTrans i) <
      PaperLib.MeasureTheory.haarPosBound (if i = 1 then 0 else haarLevel i + 1) := by
  by_cases h1 : i = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte, PaperLib.MeasureTheory.haarPosBound_succ]
    exact haarTrans_lt_haarScale i

private lemma setIntegral_Ico_zero_one_haarWavelet_mul {i i' : ℕ} (hi : 1 ≤ i) (hi' : 1 ≤ i') :
    ∫ x in Set.Ico (0 : ℝ) 1, haarWavelet 0 1 i x * haarWavelet 0 1 i' x =
      if i = i' then (haarScale i : ℝ)⁻¹ else 0 := by
  rw [haarWavelet_zero_one_eq_haar1D_pair hi, haarWavelet_zero_one_eq_haar1D_pair hi']
  by_cases hii : i = i'
  · subst hii
    rw [ite_eq_left rfl,
      PaperLib.MeasureTheory.setIntegral_Ico_haar1D_mul_haar1D_self (haar1D_pair_posBound i)]
    rcases eq_or_lt_of_le hi with rfl | hi2
    · simp
    · simp only [show i ≠ 1 by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, haarScale_def]
      rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hii]
    refine PaperLib.MeasureTheory.setIntegral_Ico_haar1D_mul_haar1D_of_ne
      (haar1D_pair_posBound i) (haar1D_pair_posBound i') ?_
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hs, hp⟩
    by_cases h1 : i = 1 <;> by_cases h1' : i' = 1
    · exact hii (h1.trans h1'.symm)
    · simp only [h1, h1', ↓reduceIte] at hs; omega
    · simp only [h1, h1', ↓reduceIte] at hs; omega
    · simp only [h1, h1', ↓reduceIte, Nat.add_right_cancel_iff] at hs hp
      exact hii (by rw [← haarIndex_haarLevel_haarTrans (by omega : 2 ≤ i),
        ← haarIndex_haarLevel_haarTrans (by omega : 2 ≤ i'), hs, hp])

/-- Exact $L^2([A, B])$ orthogonality and squared-norm formula for `haarWavelet A B`:
$\int_A^B h_i(x) h_{i'}(x)\,dx = (B - A) / m_i$ if $i = i'$ and $0$ otherwise, for $i, i' \ge 1$
and $A \le B$. -/
theorem intervalIntegral_haarWavelet_mul {A B : ℝ} (hAB : A ≤ B) {i i' : ℕ}
    (hi : 1 ≤ i) (hi' : 1 ≤ i') :
    ∫ x in A..B, haarWavelet A B i x * haarWavelet A B i' x =
      if i = i' then (B - A) / (haarScale i : ℝ) else 0 := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · simp
  · have hpos : 0 < B - A := sub_pos.mpr hlt
    have hc : (B - A)⁻¹ ≠ 0 := inv_ne_zero hpos.ne'
    let g : ℝ → ℝ := fun u ↦ haarWavelet 0 1 i u * haarWavelet 0 1 i' u
    have hcongr (x : ℝ) :
        haarWavelet A B i x * haarWavelet A B i' x = g ((B - A)⁻¹ * x + -A * (B - A)⁻¹) := by
      dsimp only [g]; rw [haarWavelet_eq_unit hlt i x, haarWavelet_eq_unit hlt i' x]
      rw [show (x - A) / (B - A) = (B - A)⁻¹ * x + -A * (B - A)⁻¹ by ring]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_comp_mul_add g hc, inv_inv, smul_eq_mul,
      show (B - A)⁻¹ * A + -A * (B - A)⁻¹ = 0 by ring,
      show (B - A)⁻¹ * B + -A * (B - A)⁻¹ = 1 by have hne := hpos.ne'; field_simp; ring,
      intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Ico_eq_integral_Ioc,
      setIntegral_Ico_zero_one_haarWavelet_mul hi hi']
    by_cases hii : i = i'
    · rw [ite_eq_left hii, ite_eq_left hii, div_eq_mul_inv]
    · rw [ite_eq_right hii, ite_eq_right hii, mul_zero]

/-- Dyadic-power form $2^{-j}(B - A)$ of $L^2([A, B])$ Haar orthogonality for $i, i' \ge 1$. -/
theorem intervalIntegral_haarWavelet_mul_zpow {A B : ℝ} (hAB : A ≤ B) {i i' : ℕ}
    (hi : 1 ≤ i) (hi' : 1 ≤ i') :
    ∫ x in A..B, haarWavelet A B i x * haarWavelet A B i' x =
      if i = i' then (2 : ℝ) ^ (-(haarLevel i : ℤ)) * (B - A) else 0 := by
  rw [intervalIntegral_haarWavelet_mul hAB hi hi']
  by_cases hii : i = i'
  · rw [ite_eq_left hii, ite_eq_left hii, zpow_neg, zpow_natCast, ← Nat.cast_ofNat,
      ← Nat.cast_pow, ← haarScale_def, inv_mul_eq_div]
  · rw [ite_eq_right hii, ite_eq_right hii]

/-- Set-integral $L^2$ orthogonality of `haarWavelet A B` over $[A, B)$. -/
theorem setIntegral_Ico_haarWavelet_mul {A B : ℝ} (hAB : A ≤ B) {i i' : ℕ}
    (hi : 1 ≤ i) (hi' : 1 ≤ i') :
    ∫ x in Set.Ico A B, haarWavelet A B i x * haarWavelet A B i' x =
      if i = i' then (B - A) / (haarScale i : ℝ) else 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB]
  exact intervalIntegral_haarWavelet_mul hAB hi hi'

/-- Set-integral $L^2$ orthogonality of `haarWavelet A B` over $[A, B]$. -/
theorem setIntegral_Icc_haarWavelet_mul {A B : ℝ} (hAB : A ≤ B) {i i' : ℕ}
    (hi : 1 ≤ i) (hi' : 1 ≤ i') :
    ∫ x in Set.Icc A B, haarWavelet A B i x * haarWavelet A B i' x =
      if i = i' then (B - A) / (haarScale i : ℝ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB]
  exact intervalIntegral_haarWavelet_mul hAB hi hi'

/-! ### 5. Operational Cauchy Integrals and Piecewise Polynomial Closed Form -/

/-- The operational Cauchy integral $p_{\alpha, i}(x)$ of order $\alpha \in \mathbb{N}$ of the
$i$-th Haar wavelet on $[A, B]$: $h_i(x)$ for $\alpha = 0$, and
$\frac{1}{(\alpha - 1)!} \int_A^x (x - t)^{\alpha - 1} h_i(t)\,dt$ for $\alpha \ge 1$. -/
noncomputable def haarIntegral (A B : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => haarWavelet A B i x
  | α + 1, i, x => ((α.factorial : ℝ))⁻¹ * ∫ t in A..x, (x - t) ^ α * haarWavelet A B i t

@[simp, grind =] theorem haarIntegral_zero (A B : ℝ) (i : ℕ) (x : ℝ) :
    haarIntegral A B 0 i x = haarWavelet A B i x := by rfl

theorem haarIntegral_succ (A B : ℝ) (α i : ℕ) (x : ℝ) :
    haarIntegral A B (α + 1) i x =
      ((α.factorial : ℝ))⁻¹ * ∫ t in A..x, (x - t) ^ α * haarWavelet A B i t := by rfl

/-- First operational integral $p_{1, i}(x) = \int_A^x h_i(t)\,dt$. -/
theorem haarIntegral_one_eq_intervalIntegral (A B : ℝ) (i : ℕ) (x : ℝ) :
    haarIntegral A B 1 i x = ∫ t in A..x, haarWavelet A B i t := by simp [haarIntegral_succ]

@[simp] theorem haarIntegral_zero_index (A B : ℝ) (α : ℕ) (x : ℝ) :
    haarIntegral A B α 0 x = 0 := by cases α <;> simp [haarIntegral_succ]

/-- At the left endpoint $x = A$, every positive-order Haar integral vanishes. -/
theorem haarIntegral_at_left (A B : ℝ) {α : ℕ} (hα : 1 ≤ α) (i : ℕ) :
    haarIntegral A B α i A = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0); simp [haarIntegral_succ]

/-- Affine scaling law $p_{\alpha, i}^{[A, B]}(x) = (B - A)^\alpha p_{\alpha, i}^{[0, 1]}((x - A) /
(B - A))$ for $A < B$. -/
theorem haarIntegral_eq_unit {A B : ℝ} (hAB : A < B) (α i : ℕ) (x : ℝ) :
    haarIntegral A B α i x = (B - A) ^ α * haarIntegral 0 1 α i ((x - A) / (B - A)) := by
  cases α with
  | zero => simp [haarWavelet_eq_unit hAB i x]
  | succ k =>
    have hpos : 0 < B - A := sub_pos.mpr hAB
    have hc : (B - A)⁻¹ ≠ 0 := inv_ne_zero hpos.ne'
    let g : ℝ → ℝ := fun u ↦ ((x - A) / (B - A) - u) ^ k * haarWavelet 0 1 i u
    have hcongr (t : ℝ) :
        (x - t) ^ k * haarWavelet A B i t =
          (B - A) ^ k * g ((B - A)⁻¹ * t + -A * (B - A)⁻¹) := by
      dsimp only [g]
      rw [haarWavelet_eq_unit hAB i t,
        show (B - A)⁻¹ * t + -A * (B - A)⁻¹ = (t - A) / (B - A) by ring,
        ← mul_assoc, ← mul_pow,
        show (B - A) * ((x - A) / (B - A) - (t - A) / (B - A)) = x - t by
          have hne := hpos.ne'; field_simp; ring]
    rw [haarIntegral_succ, haarIntegral_succ]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add g hc,
      inv_inv, smul_eq_mul, show (B - A)⁻¹ * A + -A * (B - A)⁻¹ = 0 by ring,
      show (B - A)⁻¹ * x + -A * (B - A)⁻¹ = (x - A) / (B - A) by ring]
    dsimp only [g]; rw [pow_succ]; ring

private noncomputable def rampPow (α : ℕ) (c x : ℝ) : ℝ :=
  if x < c then 0 else (x - c) ^ α / (α.factorial : ℝ)

private lemma rampPow_eq_max_pow (c x : ℝ) {α : ℕ} (hα : 1 ≤ α) :
    rampPow α c x = (max (x - c) 0) ^ α / (α.factorial : ℝ) := by
  dsimp only [rampPow]
  by_cases hxc : x < c
  · rw [ite_eq_left hxc, max_eq_right (by linarith : x - c ≤ 0), zero_pow (by omega : α ≠ 0),
      zero_div]
  · rw [ite_eq_right hxc, max_eq_left (by linarith : 0 ≤ x - c)]

private lemma continuous_rampPow (c : ℝ) {α : ℕ} (hα : 1 ≤ α) : Continuous (rampPow α c) := by
  rw [show rampPow α c = fun x ↦ (max (x - c) 0) ^ α / (α.factorial : ℝ) from
    funext fun x ↦ rampPow_eq_max_pow c x hα]
  exact (((continuous_id.sub continuous_const).max continuous_const).pow α).div_const _

private lemma hasDerivAt_sub_pow_div_fact (c x : ℝ) (α : ℕ) :
    HasDerivAt (fun y ↦ (y - c) ^ (α + 1) / ((α + 1).factorial : ℝ))
      ((x - c) ^ α / (α.factorial : ℝ)) x := by
  have h1 : HasDerivAt (fun y ↦ y - c) 1 x := (hasDerivAt_id x).sub_const c
  convert (h1.pow (α + 1)).div_const ((α + 1).factorial : ℝ) using 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_one, Nat.add_sub_cancel]
  have hpos : ((α : ℝ) + 1) ≠ 0 := by positivity
  have hf : (α.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero α)
  push_cast; field_simp

private lemma hasDerivAt_rampPow (c x : ℝ) {α : ℕ} (hα : 1 ≤ α) :
    HasDerivAt (rampPow (α + 1) c) (rampPow α c x) x := by
  have hα0 : α ≠ 0 := by omega
  have hα1 : α + 1 ≠ 0 := by omega
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · rw [rampPow, ite_eq_left hlt]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy using ite_eq_left hy
  · rw [show rampPow α x x = 0 by
      rw [rampPow, ite_eq_right (lt_irrefl x), sub_self, zero_pow hα0, zero_div]]
    have hleft : HasDerivWithinAt (rampPow (α + 1) x) 0 (Set.Iic x) x := by
      refine (hasDerivWithinAt_const x (Set.Iic x) (0 : ℝ)).congr (fun y hy ↦ ?_) ?_
      · rcases eq_or_lt_of_le hy with rfl | hlt
        · rw [rampPow, ite_eq_right (lt_irrefl y), sub_self, zero_pow hα1, zero_div]
        · exact ite_eq_left hlt
      · rw [rampPow, ite_eq_right (lt_irrefl x), sub_self, zero_pow hα1, zero_div]
    have hright : HasDerivWithinAt (rampPow (α + 1) x) 0 (Set.Ici x) x := by
      have hd := (hasDerivAt_sub_pow_div_fact x x α).hasDerivWithinAt (s := Set.Ici x)
      rw [sub_self, zero_pow hα0, zero_div] at hd
      exact hd.congr (fun y hy ↦ ite_eq_right (not_lt_of_ge hy)) (ite_eq_right (lt_irrefl x))
    have hunion := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rw [rampPow, ite_eq_right (not_lt_of_ge hgt.le)]
    refine (hasDerivAt_sub_pow_div_fact c x α).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy using ite_eq_right (not_lt_of_ge hy.le)

private lemma hasDerivAt_rampPow_one {c x : ℝ} (hne : x ≠ c) :
    HasDerivAt (rampPow 1 c) (if x < c then 0 else 1) x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left hlt]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy using ite_eq_left hy
  · rw [ite_eq_right (not_lt_of_ge hgt.le)]
    have hd : HasDerivAt (rampPow 1 c) ((x - c) ^ 0 / (Nat.factorial 0 : ℝ)) x := by
      refine (hasDerivAt_sub_pow_div_fact c x 0).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with y hy using ite_eq_right (not_lt_of_ge hy.le)
    simpa using hd

private lemma hasDerivAt_rampPow_one_sub {a b x : ℝ} (hab : a ≤ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    HasDerivAt (fun y ↦ rampPow 1 a y - rampPow 1 b y) ((Set.Ico a b).indicator 1 x) x := by
  convert (hasDerivAt_rampPow_one hxa).sub (hasDerivAt_rampPow_one hxb) using 1
  rcases lt_or_gt_of_ne hxa with hlta | hgta
  · have hn : x ∉ Set.Ico a b := fun hm ↦ not_lt_of_ge hm.1 hlta
    rw [Set.indicator_of_notMem hn, ite_eq_left hlta, ite_eq_left (hlta.trans_le hab), sub_self]
  · rcases lt_or_gt_of_ne hxb with hltb | hgtb
    · have hm : x ∈ Set.Ico a b := ⟨hgta.le, hltb⟩
      rw [Set.indicator_of_mem hm, Pi.one_apply, ite_eq_right (not_lt_of_ge hgta.le),
        ite_eq_left hltb, sub_zero]
    · have hn : x ∉ Set.Ico a b := fun hm ↦ not_lt_of_ge hgtb.le hm.2
      rw [Set.indicator_of_notMem hn, ite_eq_right (not_lt_of_ge hgta.le),
        ite_eq_right (not_lt_of_ge hgtb.le), sub_self]

private lemma integrableOn_Ioc_pow_mul_indicator (a b x : ℝ) (α : ℕ) (p q : ℝ) :
    IntegrableOn (fun t ↦ (x - t) ^ α * (Set.Ico a b).indicator 1 t) (Set.Ioc p q) volume := by
  rw [show (fun t ↦ (x - t) ^ α * (Set.Ico a b).indicator 1 t) =
      (Set.Ico a b).indicator (fun t ↦ (x - t) ^ α) by
    funext t; by_cases ht : t ∈ Set.Ico a b <;> simp [ht]]
  exact (((continuous_const.sub continuous_id).pow α).integrableOn_Ioc).indicator measurableSet_Ico

private lemma intervalIntegrable_pow_mul_indicator (a b x : ℝ) (α : ℕ) (p q : ℝ) :
    IntervalIntegrable (fun t ↦ (x - t) ^ α * (Set.Ico a b).indicator 1 t) volume p q :=
  ⟨integrableOn_Ioc_pow_mul_indicator a b x α p q,
    integrableOn_Ioc_pow_mul_indicator a b x α q p⟩

private lemma intervalIntegral_pow_sub (x p q : ℝ) (α : ℕ) :
    ∫ t in p..q, (x - t) ^ α =
      ((x - p) ^ (α + 1) - (x - q) ^ (α + 1)) / ((α + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun t ↦ -((x - t) ^ (α + 1)) / ((α + 1 : ℕ) : ℝ)
  have hderiv : ∀ t ∈ Set.uIcc p q, HasDerivAt F ((x - t) ^ α) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ x - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub x
    convert ((h1.pow (α + 1)).neg).div_const ((α + 1 : ℕ) : ℝ) using 1
    rw [Nat.add_sub_cancel]
    have hpos : ((α + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).pow α).intervalIntegrable p q)]
  dsimp only [F]; ring

private lemma intervalIntegral_pow_mul_indicator_eq_zero_left {a b x p q : ℝ} (α : ℕ)
    (hpq : p ≤ q) (hqa : q ≤ a) :
    ∫ t in p..q, (x - t) ^ α * (Set.Ico a b).indicator 1 t = 0 := by
  rw [intervalIntegral.integral_of_le hpq, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
    have hn : t ∉ Set.Ico a b := fun hm ↦ not_lt_of_ge (hqa.trans hm.1) ht.2
    rw [Set.indicator_of_notMem hn, mul_zero]

private lemma intervalIntegral_pow_mul_indicator_eq_zero_right {a b x p q : ℝ} (α : ℕ)
    (hbp : b ≤ p) (hpq : p ≤ q) :
    ∫ t in p..q, (x - t) ^ α * (Set.Ico a b).indicator 1 t = 0 := by
  rw [intervalIntegral.integral_of_le hpq, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
    have hn : t ∉ Set.Ico a b := fun hm ↦ not_lt_of_ge (hbp.trans ht.1.le) hm.2
    rw [Set.indicator_of_notMem hn, mul_zero]

private lemma intervalIntegral_pow_mul_indicator_eq_mid {a b x p q : ℝ} (α : ℕ)
    (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b) :
    ∫ t in p..q, (x - t) ^ α * (Set.Ico a b).indicator 1 t =
      ((x - p) ^ (α + 1) - (x - q) ^ (α + 1)) / ((α + 1 : ℕ) : ℝ) := by
  rw [intervalIntegral.integral_of_le hpq, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun t ↦ (x - t) ^ α) fun t ht ↦ by
      have hm : t ∈ Set.Ico a b := ⟨hap.trans ht.1.le, ht.2.trans_le hqb⟩
      rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one],
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq,
    intervalIntegral_pow_sub]

private lemma cauchyIntegral_indicator_Ico {A a b : ℝ} (hAa : A ≤ a) (hab : a ≤ b)
    (α : ℕ) (x : ℝ) :
    ((α.factorial : ℝ))⁻¹ * ∫ t in A..x, (x - t) ^ α * (Set.Ico a b).indicator 1 t =
      rampPow (α + 1) a x - rampPow (α + 1) b x := by
  have hint := intervalIntegrable_pow_mul_indicator a b x α
  have hfact : ((α.factorial : ℝ))⁻¹ * (((α + 1 : ℕ) : ℝ))⁻¹ =
      (((α + 1).factorial : ℝ))⁻¹ := by rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
  by_cases hxa : x < a
  · rw [rampPow, rampPow, ite_eq_left hxa, ite_eq_left (hxa.trans_le hab), sub_zero]
    have hint0 : ∫ t in A..x, (x - t) ^ α * (Set.Ico a b).indicator 1 t = 0 := by
      by_cases hAx : A ≤ x
      · exact intervalIntegral_pow_mul_indicator_eq_zero_left α hAx hxa.le
      · push Not at hAx
        rw [intervalIntegral.integral_symm,
          intervalIntegral_pow_mul_indicator_eq_zero_left α hAx.le hAa, neg_zero]
    rw [hint0, mul_zero]
  · have hax : a ≤ x := le_of_not_gt hxa
    by_cases hxb : x < b
    · rw [rampPow, rampPow, ite_eq_right hxa, ite_eq_left hxb, sub_zero,
        ← intervalIntegral.integral_add_adjacent_intervals (hint A a) (hint a x),
        intervalIntegral_pow_mul_indicator_eq_zero_left α hAa le_rfl, zero_add,
        intervalIntegral_pow_mul_indicator_eq_mid α le_rfl hax hxb.le, sub_self,
        zero_pow (by omega : α + 1 ≠ 0), sub_zero, div_eq_mul_inv,
        show ((α.factorial : ℝ))⁻¹ * ((x - a) ^ (α + 1) * (((α + 1 : ℕ) : ℝ))⁻¹) =
          ((α.factorial : ℝ))⁻¹ * (((α + 1 : ℕ) : ℝ))⁻¹ * (x - a) ^ (α + 1) by ring,
        hfact, inv_mul_eq_div]
    · rw [rampPow, rampPow, ite_eq_right hxa, ite_eq_right hxb,
        ← intervalIntegral.integral_add_adjacent_intervals (hint A b) (hint b x),
        ← intervalIntegral.integral_add_adjacent_intervals (hint A a) (hint a b),
        intervalIntegral_pow_mul_indicator_eq_zero_left α hAa le_rfl, zero_add,
        intervalIntegral_pow_mul_indicator_eq_mid α le_rfl hab le_rfl,
        intervalIntegral_pow_mul_indicator_eq_zero_right α le_rfl (le_of_not_gt hxb), add_zero,
        div_eq_mul_inv,
        show ((α.factorial : ℝ))⁻¹ *
            (((x - a) ^ (α + 1) - (x - b) ^ (α + 1)) * (((α + 1 : ℕ) : ℝ))⁻¹) =
          ((α.factorial : ℝ))⁻¹ * (((α + 1 : ℕ) : ℝ))⁻¹ *
            ((x - a) ^ (α + 1) - (x - b) ^ (α + 1)) by ring,
        hfact]; ring

private lemma haarIntegral_one_eq_rampPow {A B : ℝ} (hAB : A ≤ B) {α : ℕ} (hα : 1 ≤ α) (x : ℝ) :
    haarIntegral A B α 1 x = rampPow α A x - rampPow α B x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
  exact cauchyIntegral_indicator_Ico le_rfl hAB k x

private lemma haarIntegral_two_le_eq_rampPow {A B : ℝ} (hAB : A ≤ B) {α i : ℕ}
    (hα : 1 ≤ α) (hi : 2 ≤ i) (x : ℝ) :
    haarIntegral A B α i x =
      rampPow α (haarNode1 A B i) x - 2 * rampPow α (haarNode2 A B i) x +
        rampPow α (haarNode3 A B i) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
  rw [haarIntegral_succ]
  simp_rw [show ∀ t : ℝ, (x - t) ^ k * haarWavelet A B i t =
      (x - t) ^ k * (Set.Ico (haarNode1 A B i) (haarNode2 A B i)).indicator 1 t -
        (x - t) ^ k * (Set.Ico (haarNode2 A B i) (haarNode3 A B i)).indicator 1 t from
    fun t ↦ by rw [haarWavelet_of_two_le A B hi t, mul_sub]]
  rw [intervalIntegral.integral_sub
      (intervalIntegrable_pow_mul_indicator _ _ x k A x)
      (intervalIntegrable_pow_mul_indicator _ _ x k A x),
    mul_sub,
    cauchyIntegral_indicator_Ico (le_haarNode1 hAB i) (haarNode1_le_haarNode2 hAB i) k x,
    cauchyIntegral_indicator_Ico
      ((le_haarNode1 hAB i).trans (haarNode1_le_haarNode2 hAB i))
      (haarNode2_le_haarNode3 hAB i) k x]; ring

/-- Closed form $p_{\alpha, 1}(x) = (x - A)^\alpha / \alpha!$ for $i = 1$, $\alpha \ge 1$, and
$x \in [A, B]$. -/
theorem haarIntegral_one_index_of_mem_Icc {A B : ℝ} {α : ℕ} (hα : 1 ≤ α) {x : ℝ}
    (hx : x ∈ Set.Icc A B) :
    haarIntegral A B α 1 x = (x - A) ^ α / (α.factorial : ℝ) := by
  rw [haarIntegral_one_eq_rampPow (hx.1.trans hx.2) hα x, rampPow, rampPow,
    ite_eq_right (not_lt_of_ge hx.1)]
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [ite_eq_right (lt_irrefl x), sub_self, zero_pow (by omega : α ≠ 0), zero_div, sub_zero]
  · rw [ite_eq_left hlt, sub_zero]

/-- Piecewise polynomial closed form of $p_{\alpha, i}(x)$ across all four regions of
$\mathbb{R}$ for $A \le B$, $\alpha \ge 1$, and $i \ge 2$. -/
theorem haarIntegral_eq_piecewise {A B : ℝ} (hAB : A ≤ B) {α i : ℕ} (hα : 1 ≤ α) (hi : 2 ≤ i)
    (x : ℝ) :
    haarIntegral A B α i x =
      if x < haarNode1 A B i then 0
      else if x < haarNode2 A B i then
        (x - haarNode1 A B i) ^ α / (α.factorial : ℝ)
      else if x < haarNode3 A B i then
        ((x - haarNode1 A B i) ^ α - 2 * (x - haarNode2 A B i) ^ α) / (α.factorial : ℝ)
      else
        ((x - haarNode1 A B i) ^ α - 2 * (x - haarNode2 A B i) ^ α +
          (x - haarNode3 A B i) ^ α) / (α.factorial : ℝ) := by
  have h12 := haarNode1_le_haarNode2 hAB i
  have h23 := haarNode2_le_haarNode3 hAB i
  rw [haarIntegral_two_le_eq_rampPow hAB hα hi x]; dsimp only [rampPow]
  by_cases hx1 : x < haarNode1 A B i
  · rw [ite_eq_left hx1, ite_eq_left (hx1.trans_le h12),
      ite_eq_left ((hx1.trans_le h12).trans_le h23), ite_eq_left hx1]; ring
  · rw [ite_eq_right hx1, ite_eq_right hx1]
    by_cases hx2 : x < haarNode2 A B i
    · rw [ite_eq_left hx2, ite_eq_left (hx2.trans_le h23), ite_eq_left hx2]; ring
    · rw [ite_eq_right hx2, ite_eq_right hx2]
      by_cases hx3 : x < haarNode3 A B i
      · rw [ite_eq_left hx3, ite_eq_left hx3]; ring
      · rw [ite_eq_right hx3, ite_eq_right hx3]; ring

/-- For $A \le B$ and $\alpha \ge 1$, every operational Haar integral $p_{\alpha, i}$ is continuous
on $\mathbb{R}$. -/
theorem continuous_haarIntegral {A B : ℝ} (hAB : A ≤ B) {α : ℕ} (hα : 1 ≤ α) (i : ℕ) :
    Continuous (haarIntegral A B α i) := by
  rcases i with _ | _ | i
  · rw [show haarIntegral A B α 0 = fun _ ↦ (0 : ℝ) from funext (haarIntegral_zero_index A B α)]
    exact continuous_const
  · rw [show haarIntegral A B α 1 = fun x ↦ rampPow α A x - rampPow α B x from
      funext (haarIntegral_one_eq_rampPow hAB hα)]
    exact (continuous_rampPow A hα).sub (continuous_rampPow B hα)
  · rw [show haarIntegral A B α (i + 2) = fun x ↦
        rampPow α (haarNode1 A B (i + 2)) x - 2 * rampPow α (haarNode2 A B (i + 2)) x +
          rampPow α (haarNode3 A B (i + 2)) x from
      funext (haarIntegral_two_le_eq_rampPow hAB hα (by omega : 2 ≤ i + 2))]
    exact ((continuous_rampPow _ hα).sub (continuous_const.mul (continuous_rampPow _ hα))).add
      (continuous_rampPow _ hα)

/-- Continuity of $p_{\alpha, 1}$ on $[A, B]$ for $\alpha \ge 1$. -/
theorem continuousOn_haarIntegral_one {A B : ℝ} {α : ℕ} (hα : 1 ≤ α) :
    ContinuousOn (haarIntegral A B α 1) (Set.Icc A B) := by
  by_cases hAB : A ≤ B
  · exact (continuous_haarIntegral hAB hα 1).continuousOn
  · push Not at hAB; rw [Set.Icc_eq_empty_of_lt hAB]; exact continuousOn_empty _

/-- Differentiation recurrence $\frac{d}{dx} p_{\alpha + 1, i}(x) = p_{\alpha, i}(x)$ on all of
$\mathbb{R}$ for $A \le B$, $\alpha \ge 1$, and every index $i \in \mathbb{N}$. -/
theorem hasDerivAt_haarIntegral {A B : ℝ} (hAB : A ≤ B) {α : ℕ} (hα : 1 ≤ α) (i : ℕ) (x : ℝ) :
    HasDerivAt (haarIntegral A B (α + 1) i) (haarIntegral A B α i x) x := by
  have hα1 : 1 ≤ α + 1 := by omega
  rcases i with _ | _ | i
  · rw [show haarIntegral A B (α + 1) 0 = fun _ ↦ (0 : ℝ) from
      funext (haarIntegral_zero_index A B (α + 1)), haarIntegral_zero_index]
    exact hasDerivAt_const x 0
  · rw [show haarIntegral A B (α + 1) 1 = fun y ↦ rampPow (α + 1) A y - rampPow (α + 1) B y from
      funext (haarIntegral_one_eq_rampPow hAB hα1), haarIntegral_one_eq_rampPow hAB hα x]
    exact (hasDerivAt_rampPow A x hα).sub (hasDerivAt_rampPow B x hα)
  · have hi2 : 2 ≤ i + 2 := by omega
    rw [show haarIntegral A B (α + 1) (i + 2) = fun y ↦
        rampPow (α + 1) (haarNode1 A B (i + 2)) y -
          2 * rampPow (α + 1) (haarNode2 A B (i + 2)) y +
          rampPow (α + 1) (haarNode3 A B (i + 2)) y from
      funext (haarIntegral_two_le_eq_rampPow hAB hα1 hi2),
      haarIntegral_two_le_eq_rampPow hAB hα hi2 x]
    exact ((hasDerivAt_rampPow _ x hα).sub
      ((hasDerivAt_rampPow _ x hα).const_mul 2)).add (hasDerivAt_rampPow _ x hα)

/-- Within-interval derivative of $p_{1, 1}(x) = x - A$ on $[A, B]$ equals $1$ at every
$x \in [A, B]$. -/
theorem hasDerivWithinAt_Icc_haarIntegral_one {A B x : ℝ} (hx : x ∈ Set.Icc A B) :
    HasDerivWithinAt (haarIntegral A B 1 1) 1 (Set.Icc A B) x := by
  have hd : HasDerivWithinAt (fun y ↦ y - A) 1 (Set.Icc A B) x := by
    simpa using ((hasDerivAt_id x).sub_const A).hasDerivWithinAt
  exact hd.congr (fun y hy ↦ by rw [haarIntegral_one_index_of_mem_Icc le_rfl hy]; simp)
    (by rw [haarIntegral_one_index_of_mem_Icc le_rfl hx]; simp)

/-- Off its jump set, $p_{1, 1}$ has derivative $h_1(x)$ for $A \le B$ and $x \notin \{A, B\}$. -/
theorem hasDerivAt_haarIntegral_one_one_of_ne {A B x : ℝ} (hAB : A ≤ B)
    (hxA : x ≠ A) (hxB : x ≠ B) :
    HasDerivAt (haarIntegral A B 1 1) (haarWavelet A B 1 x) x := by
  rw [show haarIntegral A B 1 1 = fun y ↦ rampPow 1 A y - rampPow 1 B y from
    funext (haarIntegral_one_eq_rampPow hAB le_rfl), haarWavelet_one]
  exact hasDerivAt_rampPow_one_sub hAB hxA hxB

/-- On the open interval $(A, B)$, $p_{1, 1}$ has derivative $h_1(x) = 1$. -/
theorem hasDerivAt_haarIntegral_one_one_of_mem_Ioo {A B x : ℝ} (hx : x ∈ Set.Ioo A B) :
    HasDerivAt (haarIntegral A B 1 1) (haarWavelet A B 1 x) x :=
  hasDerivAt_haarIntegral_one_one_of_ne (hx.1.le.trans hx.2.le) hx.1.ne' hx.2.ne

/-- Off the three support nodes $\{\beta_1(i), \beta_2(i), \beta_3(i)\}$, $p_{1, i}$ has derivative
$h_i(x)$ for $A \le B$ and $i \ge 2$. -/
theorem hasDerivAt_haarIntegral_one_of_notMem {A B x : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i)
    (hx : x ∉ ({haarNode1 A B i, haarNode2 A B i, haarNode3 A B i} : Set ℝ)) :
    HasDerivAt (haarIntegral A B 1 i) (haarWavelet A B i x) x := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  rcases hx with ⟨hne1, hne2, hne3⟩
  rw [show haarIntegral A B 1 i = fun y ↦
      (rampPow 1 (haarNode1 A B i) y - rampPow 1 (haarNode2 A B i) y) -
        (rampPow 1 (haarNode2 A B i) y - rampPow 1 (haarNode3 A B i) y) from
    funext fun y ↦ by rw [haarIntegral_two_le_eq_rampPow hAB le_rfl hi y]; ring,
    haarWavelet_of_two_le A B hi x]
  exact (hasDerivAt_rampPow_one_sub (haarNode1_le_haarNode2 hAB i) hne1 hne2).sub
    (hasDerivAt_rampPow_one_sub (haarNode2_le_haarNode3 hAB i) hne2 hne3)

/-- Antiderivative recurrence $\int_A^x p_{\alpha, i}(t)\,dt = p_{\alpha + 1, i}(x)$ for all
$A \le B$, $\alpha, i \in \mathbb{N}$, and $x \in \mathbb{R}$. -/
theorem intervalIntegral_haarIntegral {A B : ℝ} (hAB : A ≤ B) (α i : ℕ) (x : ℝ) :
    ∫ t in A..x, haarIntegral A B α i t = haarIntegral A B (α + 1) i x := by
  cases α with
  | zero => rw [haarIntegral_one_eq_intervalIntegral]; rfl
  | succ k =>
    have hα : 1 ≤ k + 1 := by omega
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_haarIntegral hAB hα i t)
        ((continuous_haarIntegral hAB hα i).intervalIntegrable A x),
      haarIntegral_at_left A B (by omega : 1 ≤ k + 2) i, sub_zero]

/-! ### 6. Post-Support Endpoint Identities and Uniform Bounds -/

/-- For $A \le B$, $i \ge 2$, and $x \ge \beta_3(i)$, the first Haar integral $p_{1, i}(x)$
vanishes identically. -/
theorem haarIntegral_one_of_haarNode3_le {A B : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i)
    {x : ℝ} (hx : haarNode3 A B i ≤ x) :
    haarIntegral A B 1 i x = 0 := by
  have h12 := haarNode2_sub_haarNode1 A B i
  have h23 := haarNode3_sub_haarNode2 A B i
  have hx2 := not_lt_of_ge ((haarNode2_le_haarNode3 hAB i).trans hx)
  have hx1 := not_lt_of_ge
    ((haarNode1_le_haarNode2 hAB i).trans ((haarNode2_le_haarNode3 hAB i).trans hx))
  rw [haarIntegral_eq_piecewise hAB le_rfl hi x, ite_eq_right hx1, ite_eq_right hx2,
    ite_eq_right (not_lt_of_ge hx)]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]; linarith

/-- At the right endpoint $x = B$, $p_{1, i}(B) = 0$ for $A \le B$ and $i \ge 2$. -/
theorem haarIntegral_one_at_right {A B : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i) :
    haarIntegral A B 1 i B = 0 :=
  haarIntegral_one_of_haarNode3_le hAB hi (haarNode3_le hAB i)

/-- At the right endpoint $x = B$, $p_{1, 1}(B) = B - A$ for $A \le B$. -/
theorem haarIntegral_one_one_at_right {A B : ℝ} (hAB : A ≤ B) :
    haarIntegral A B 1 1 B = B - A := by
  rw [haarIntegral_one_index_of_mem_Icc le_rfl ⟨hAB, le_rfl⟩]; simp

/-- For $A \le B$, $i \ge 2$, and $x \ge \beta_3(i)$, the second Haar integral satisfies
$p_{2, i}(x) = (B - A)^2 / (4 m^2)$. -/
theorem haarIntegral_two_of_haarNode3_le {A B : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i)
    {x : ℝ} (hx : haarNode3 A B i ≤ x) :
    haarIntegral A B 2 i x = (B - A) ^ 2 / (4 * (haarScale i : ℝ) ^ 2) := by
  have h12 := haarNode2_sub_haarNode1 A B i
  have h23 := haarNode3_sub_haarNode2 A B i
  have hx2 := not_lt_of_ge ((haarNode2_le_haarNode3 hAB i).trans hx)
  have hx1 := not_lt_of_ge
    ((haarNode1_le_haarNode2 hAB i).trans ((haarNode2_le_haarNode3 hAB i).trans hx))
  rw [haarIntegral_eq_piecewise hAB (by omega : 1 ≤ 2) hi x, ite_eq_right hx1, ite_eq_right hx2,
    ite_eq_right (not_lt_of_ge hx),
    show haarNode2 A B i = haarNode1 A B i + (B - A) / (2 * (haarScale i : ℝ)) by linarith,
    show haarNode3 A B i = haarNode1 A B i + 2 * ((B - A) / (2 * (haarScale i : ℝ))) by linarith,
    show (2 : ℕ).factorial = 2 from rfl]
  have hm := haarScale_cast_ne_zero i; push_cast; field_simp; ring

/-- At the right endpoint $x = B$, $p_{2, i}(B) = (B - A)^2 / (4 m^2)$ for $A \le B$ and
$i \ge 2$. -/
theorem haarIntegral_two_at_right {A B : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i) :
    haarIntegral A B 2 i B = (B - A) ^ 2 / (4 * (haarScale i : ℝ) ^ 2) :=
  haarIntegral_two_of_haarNode3_le hAB hi (haarNode3_le hAB i)

/-- At the right endpoint $x = B$, $p_{2, 1}(B) = (B - A)^2 / 2$ for $A \le B$. -/
theorem haarIntegral_two_one_at_right {A B : ℝ} (hAB : A ≤ B) :
    haarIntegral A B 2 1 B = (B - A) ^ 2 / 2 := by
  rw [haarIntegral_one_index_of_mem_Icc (by omega : 1 ≤ 2) ⟨hAB, le_rfl⟩,
    show (2 : ℕ).factorial = 2 from rfl]; push_cast; rfl

private lemma haarIntegral_one_bounds_aux {A B : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    0 ≤ haarIntegral A B 1 i x ∧
      haarIntegral A B 1 i x ≤ (B - A) / (2 * (haarScale i : ℝ)) := by
  have h12 := haarNode2_sub_haarNode1 A B i
  have h23 := haarNode3_sub_haarNode2 A B i
  have hh : 0 ≤ (B - A) / (2 * (haarScale i : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hAB) (mul_nonneg zero_le_two (haarScale_cast_pos i).le)
  rw [haarIntegral_eq_piecewise hAB le_rfl hi x]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  split_ifs with hx1 hx2 hx3 <;> exact ⟨by linarith, by linarith⟩

/-- Nonnegativity $0 \le p_{1, i}(x)$ for all $A \le B$, $i \ge 2$, and $x \in \mathbb{R}$. -/
theorem haarIntegral_one_nonneg {A B : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    0 ≤ haarIntegral A B 1 i x := (haarIntegral_one_bounds_aux hAB hi x).1

/-- Uniform upper bound $p_{1, i}(x) \le (B - A) / (2m)$ for all $A \le B$, $i \ge 2$, and
$x \in \mathbb{R}$. -/
theorem haarIntegral_one_le {A B : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    haarIntegral A B 1 i x ≤ (B - A) / (2 * (haarScale i : ℝ)) :=
  (haarIntegral_one_bounds_aux hAB hi x).2

private lemma haarIntegral_two_bounds_aux {A B : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    0 ≤ haarIntegral A B 2 i x ∧
      haarIntegral A B 2 i x ≤ (B - A) ^ 2 / (4 * (haarScale i : ℝ) ^ 2) := by
  let h : ℝ := (B - A) / (2 * (haarScale i : ℝ))
  have hh : 0 ≤ h :=
    div_nonneg (sub_nonneg.mpr hAB) (mul_nonneg zero_le_two (haarScale_cast_pos i).le)
  have hsq : (B - A) ^ 2 / (4 * (haarScale i : ℝ) ^ 2) = h ^ 2 := by
    dsimp only [h]; have hm := haarScale_cast_ne_zero i; field_simp; ring
  have h12 : haarNode2 A B i - haarNode1 A B i = h := haarNode2_sub_haarNode1 A B i
  have h23 : haarNode3 A B i - haarNode2 A B i = h := haarNode3_sub_haarNode2 A B i
  rw [hsq, haarIntegral_eq_piecewise hAB (by omega : 1 ≤ 2) hi x,
    show (2 : ℕ).factorial = 2 from rfl]; push_cast
  split_ifs with hx1 hx2 hx3
  · exact ⟨le_rfl, sq_nonneg h⟩
  · exact ⟨by positivity, by nlinarith⟩
  · rw [show ((x - haarNode1 A B i) ^ 2 - 2 * (x - haarNode2 A B i) ^ 2) / 2 =
        h ^ 2 - (haarNode3 A B i - x) ^ 2 / 2 by
      rw [show haarNode2 A B i = haarNode1 A B i + h by linarith,
        show haarNode3 A B i = haarNode1 A B i + 2 * h by linarith]; ring]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (haarNode3 A B i - x)]⟩
  · rw [show ((x - haarNode1 A B i) ^ 2 - 2 * (x - haarNode2 A B i) ^ 2 +
        (x - haarNode3 A B i) ^ 2) / 2 = h ^ 2 by
      rw [show haarNode2 A B i = haarNode1 A B i + h by linarith,
        show haarNode3 A B i = haarNode1 A B i + 2 * h by linarith]; ring]
    exact ⟨sq_nonneg h, le_rfl⟩

/-- Nonnegativity $0 \le p_{2, i}(x)$ for all $A \le B$, $i \ge 2$, and $x \in \mathbb{R}$. -/
theorem haarIntegral_two_nonneg {A B : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    0 ≤ haarIntegral A B 2 i x := (haarIntegral_two_bounds_aux hAB hi x).1

/-- Uniform upper bound $p_{2, i}(x) \le (B - A)^2 / (4 m^2)$ for all $A \le B$, $i \ge 2$, and
$x \in \mathbb{R}$. -/
theorem haarIntegral_two_le {A B : ℝ} (hAB : A ≤ B) {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    haarIntegral A B 2 i x ≤ (B - A) ^ 2 / (4 * (haarScale i : ℝ) ^ 2) :=
  (haarIntegral_two_bounds_aux hAB hi x).2

/-! ### 7. Unit-Interval $L^2([0, 1])$ Norm and Series Bounds for $p_{2, i}$ -/

/-- Unit-interval $L^2([0, 1])$ norm $\|p_{2, i}\|_{L^2([0, 1])} =
\sqrt{\int_{[0, 1]} p_{2, i}(x)^2\,dx}$ of the second operational Haar integral. -/
noncomputable def haarIntegral2L2Norm (i : ℕ) : ℝ :=
  Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, (haarIntegral 0 1 2 i x) ^ 2)

theorem haarIntegral2L2Norm_def (i : ℕ) :
    haarIntegral2L2Norm i =
      Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, (haarIntegral 0 1 2 i x) ^ 2) := by rfl

/-- Nonnegativity of `haarIntegral2L2Norm i`. -/
theorem haarIntegral2L2Norm_nonneg (i : ℕ) : 0 ≤ haarIntegral2L2Norm i := Real.sqrt_nonneg _

@[simp] theorem haarIntegral2L2Norm_zero : haarIntegral2L2Norm 0 = 0 := by
  simp [haarIntegral2L2Norm_def]

/-- Exact $L^2([0, 1])$ norm $\|p_{2, 1}\|_{L^2([0, 1])} = 1 / (2 \sqrt{5})$. -/
theorem haarIntegral2L2Norm_one : haarIntegral2L2Norm 1 = 1 / (2 * Real.sqrt 5) := by
  rw [haarIntegral2L2Norm_def,
    setIntegral_congr_fun measurableSet_Icc (g := fun x : ℝ ↦ x ^ 4 / 4) fun x hx ↦ by
      rw [haarIntegral_one_index_of_mem_Icc (by omega : 1 ≤ 2) hx,
        show (2 : ℕ).factorial = 2 from rfl]; push_cast; ring,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ t ^ 5 / 20) (x ^ 4 / 4) x := by
    intro x _
    convert ((hasDerivAt_pow 5 x).div_const (20 : ℝ)) using 1; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_id.pow 4).div_const 4).intervalIntegrable 0 1),
    show ((1 : ℝ) ^ 5 / 20 - (0 : ℝ) ^ 5 / 20) = 1 / (4 * 5) by norm_num,
    Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]

/-- Upper bound $\|p_{2, 1}\|_{L^2([0, 1])} \le 1 / 4$. -/
theorem haarIntegral2L2Norm_one_le : haarIntegral2L2Norm 1 ≤ 1 / 4 := by
  rw [haarIntegral2L2Norm_one]
  have h25 : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Square-integrability of $p_{2, i}$ on $[0, 1]$ for every $i \in \mathbb{N}$. -/
theorem integrableOn_Icc_haarIntegral_sq (i : ℕ) :
    IntegrableOn (fun x ↦ (haarIntegral 0 1 2 i x) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
  ((continuous_haarIntegral zero_le_one (by omega : 1 ≤ 2) i).pow 2).integrableOn_Icc

/-- For $i \ge 2$, $\|p_{2, i}\|_{L^2([0, 1])} \le 1 / (4 m^2)$. -/
theorem haarIntegral2L2Norm_le {i : ℕ} (hi : 2 ≤ i) :
    haarIntegral2L2Norm i ≤ 1 / (4 * (haarScale i : ℝ) ^ 2) := by
  let C : ℝ := 1 / (4 * (haarScale i : ℝ) ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hint := integrableOn_Icc_haarIntegral_sq i
  have hmono : ∫ x in Set.Icc (0 : ℝ) 1, (haarIntegral 0 1 2 i x) ^ 2 ≤
      ∫ _x in Set.Icc (0 : ℝ) 1, C ^ 2 := by
    refine setIntegral_mono_on hint continuous_const.integrableOn_Icc measurableSet_Icc fun x _ ↦ ?_
    have h0 := haarIntegral_two_nonneg zero_le_one hi x
    have h1 := haarIntegral_two_le zero_le_one hi x
    rw [sub_zero, one_pow] at h1
    exact sq_le_sq' (by linarith) h1
  have hrhs : ∫ _x in Set.Icc (0 : ℝ) 1, C ^ 2 = C ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  rw [haarIntegral2L2Norm_def]
  exact (Real.sqrt_le_sqrt (hmono.trans_eq hrhs)).trans_eq (Real.sqrt_sq hC)

private lemma sum_Icc_dyadic_block_le (j : ℕ) :
    ∑ i ∈ Finset.Icc (2 ^ j + 1) (2 * 2 ^ j), haarIntegral2L2Norm i ≤
      1 / (4 * ((2 ^ j : ℕ) : ℝ)) := by
  have hpoint : ∀ i ∈ Finset.Icc (2 ^ j + 1) (2 * 2 ^ j),
      haarIntegral2L2Norm i ≤ 1 / (4 * ((2 ^ j : ℕ) : ℝ) ^ 2) := by
    intro i hi; rw [Finset.mem_Icc] at hi
    have hi2 : 2 ≤ i := by have := Nat.two_pow_pos j; omega
    have hidx : haarIndex j (i - 1 - 2 ^ j) = i := by rw [haarIndex_def]; omega
    have hsc : haarScale i = 2 ^ j := by rw [← hidx, haarScale_haarIndex (by omega)]
    simpa only [hsc] using haarIntegral2L2Norm_le hi2
  calc ∑ i ∈ Finset.Icc (2 ^ j + 1) (2 * 2 ^ j), haarIntegral2L2Norm i
      ≤ ∑ _i ∈ Finset.Icc (2 ^ j + 1) (2 * 2 ^ j), (1 / (4 * ((2 ^ j : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum hpoint
    _ = ((Finset.Icc (2 ^ j + 1) (2 * 2 ^ j)).card : ℝ) *
          (1 / (4 * ((2 ^ j : ℕ) : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 / (4 * ((2 ^ j : ℕ) : ℝ)) := by
        rw [Nat.card_Icc, show 2 * 2 ^ j + 1 - (2 ^ j + 1) = 2 ^ j by omega]
        have hp : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp

private lemma sum_Icc_tail_blocks_le (J m : ℕ) :
    ∑ i ∈ Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + m)), haarIntegral2L2Norm i ≤
      1 / (4 * ((2 ^ J : ℕ) : ℝ)) - 1 / (4 * ((2 ^ (J + m) : ℕ) : ℝ)) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, sub_self]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ m ih =>
    have hsplit : Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + (m + 1))) =
        Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + m)) ∪
          Finset.Icc (2 ^ (J + m + 1) + 1) (2 * 2 ^ (J + m + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]
      have hpow : 2 ^ (J + m + 1) = 2 * 2 ^ (J + m) := pow_succ' 2 (J + m)
      have hle := Nat.pow_le_pow_right two_pos (Nat.le_add_right J m)
      rw [show J + (m + 1) = J + m + 1 by omega, hpow]; omega
    have hdisj : Disjoint (Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + m)))
        (Finset.Icc (2 ^ (J + m + 1) + 1) (2 * 2 ^ (J + m + 1))) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2
      rw [pow_succ'] at hi2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblk := sum_Icc_dyadic_block_le (J + m + 1)
    have hstep : 1 / (4 * ((2 ^ J : ℕ) : ℝ)) - 1 / (4 * ((2 ^ (J + m) : ℕ) : ℝ)) +
        1 / (4 * ((2 ^ (J + m + 1) : ℕ) : ℝ)) =
        1 / (4 * ((2 ^ J : ℕ) : ℝ)) - 1 / (4 * ((2 ^ (J + (m + 1)) : ℕ) : ℝ)) := by
      rw [show J + (m + 1) = J + m + 1 by omega, pow_succ']
      push_cast; field_simp; ring
    linarith

private lemma finset_sum_haarIntegral2L2Norm_gt_le (J : ℕ)
    (u : Finset {i : ℕ // 2 * 2 ^ J < i}) :
    ∑ i ∈ u, haarIntegral2L2Norm i.1 ≤ 1 / (4 * ((2 ^ J : ℕ) : ℝ)) := by
  let M : ℕ := u.sup Subtype.val
  have hmap : ∑ i ∈ u, haarIntegral2L2Norm i.1 =
      ∑ k ∈ u.map (Function.Embedding.subtype _), haarIntegral2L2Norm k :=
    (Finset.sum_map u (Function.Embedding.subtype _) haarIntegral2L2Norm).symm
  rw [hmap]
  have hsub : u.map (Function.Embedding.subtype _) ⊆
      Finset.Icc (2 * 2 ^ J + 1) (2 * 2 ^ (J + M)) := by
    intro k hk; rw [Finset.mem_map] at hk; rcases hk with ⟨i, hiu, rfl⟩
    simp only [Function.Embedding.subtype_apply, Finset.mem_Icc]
    have h1 : i.1 < 2 ^ M := lt_of_le_of_lt (Finset.le_sup (f := Subtype.val) hiu)
      Nat.lt_two_pow_self
    have h2 : i.1 < 2 ^ (J + M) := lt_of_lt_of_le h1
      (Nat.pow_le_pow_right two_pos (Nat.le_add_left M J))
    exact ⟨by have := i.2; omega, by omega⟩
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ haarIntegral2L2Norm_nonneg i
  have hle2 := sum_Icc_tail_blocks_le J M
  have hpos : 0 ≤ 1 / (4 * ((2 ^ (J + M) : ℕ) : ℝ)) := by positivity
  linarith

private lemma finset_sum_haarIntegral2L2Norm_le (u : Finset ℕ) :
    ∑ i ∈ u, haarIntegral2L2Norm i ≤ 3 / 4 := by
  let M : ℕ := u.sup id
  have hsub : u ⊆ Finset.Icc 0 (2 * 2 ^ M) := fun i hi ↦ Finset.mem_Icc.mpr
    ⟨Nat.zero_le i, by
      have h1 : i < 2 ^ M := lt_of_le_of_lt (Finset.le_sup (f := id) hi) Nat.lt_two_pow_self
      omega⟩
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ haarIntegral2L2Norm_nonneg i
  have hsplit : Finset.Icc 0 (2 * 2 ^ M) =
      ({0, 1, 2} : Finset ℕ) ∪ Finset.Icc 3 (2 * 2 ^ M) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have hpos := Nat.two_pow_pos M; omega
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 (2 * 2 ^ M)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1; rw [Finset.mem_Icc] at hi2; omega
  rw [hsplit, Finset.sum_union hdisj] at hle1
  have hhead : ∑ i ∈ ({0, 1, 2} : Finset ℕ), haarIntegral2L2Norm i ≤ 1 / 2 := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton, haarIntegral2L2Norm_zero, zero_add]
    have h1 := haarIntegral2L2Norm_one_le
    have h2 : haarIntegral2L2Norm 2 ≤ 1 / 4 := by
      simpa [haarScale_two] using haarIntegral2L2Norm_le (le_rfl : 2 ≤ 2)
    linarith
  have htail := sum_Icc_tail_blocks_le 0 M
  simp only [pow_zero, mul_one, zero_add, Nat.cast_one] at htail
  have hpos : 0 ≤ 1 / (4 * ((2 ^ M : ℕ) : ℝ)) := by positivity
  linarith

/-- The sequence `haarIntegral2L2Norm` of $L^2([0, 1])$ norms of $p_{2, i}$ is summable over
$\mathbb{N}$. -/
theorem summable_haarIntegral2L2Norm : Summable haarIntegral2L2Norm :=
  summable_of_sum_le haarIntegral2L2Norm_nonneg finset_sum_haarIntegral2L2Norm_le

/-- Summability of the tail `haarIntegral2L2Norm` series over $\{i \in \mathbb{N} \mid
2 \cdot 2^J < i\}$. -/
theorem summable_haarIntegral2L2Norm_gt (J : ℕ) :
    Summable (fun i : {i : ℕ // 2 * 2 ^ J < i} ↦ haarIntegral2L2Norm i.1) :=
  summable_of_sum_le (fun i ↦ haarIntegral2L2Norm_nonneg i.1)
    (finset_sum_haarIntegral2L2Norm_gt_le J)

/-- Dyadic tail bound $\sum_{i > 2 \cdot 2^J} \|p_{2, i}\|_{L^2([0, 1])} \le 1 / (4 \cdot 2^J)$. -/
theorem tsum_haarIntegral2L2Norm_gt_le (J : ℕ) :
    (∑' i : {i : ℕ // 2 * 2 ^ J < i}, haarIntegral2L2Norm i.1) ≤
      1 / (4 * (2 ^ J : ℝ)) :=
  (summable_haarIntegral2L2Norm_gt J).tsum_le_of_sum_le
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using finset_sum_haarIntegral2L2Norm_gt_le J)

/-- Summability of `haarIntegral2L2Norm` over positive wavelet indices $\{i \mid 1 \le i\}$. -/
theorem summable_haarIntegral2L2Norm_pos :
    Summable (fun i : {i : ℕ // 1 ≤ i} ↦ haarIntegral2L2Norm i.1) :=
  summable_haarIntegral2L2Norm.subtype _

/-- Total series bound $\sum_{i \ge 1} \|p_{2, i}\|_{L^2([0, 1])} \le 1$. -/
theorem tsum_haarIntegral2L2Norm_pos_le :
    (∑' i : {i : ℕ // 1 ≤ i}, haarIntegral2L2Norm i.1) ≤ 1 := by
  refine summable_haarIntegral2L2Norm_pos.tsum_le_of_sum_le fun u ↦ ?_
  have hmap : ∑ i ∈ u, haarIntegral2L2Norm i.1 =
      ∑ k ∈ u.map (Function.Embedding.subtype _), haarIntegral2L2Norm k :=
    (Finset.sum_map u (Function.Embedding.subtype _) haarIntegral2L2Norm).symm
  rw [hmap]
  exact (finset_sum_haarIntegral2L2Norm_le _).trans (by norm_num)

end PaperLib.HaarWavelet
