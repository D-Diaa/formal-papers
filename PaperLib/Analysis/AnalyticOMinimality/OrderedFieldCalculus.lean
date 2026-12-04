/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ConvexValuation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ordered-Field Calculus and `L_anStar` Formula Combinators

Develops elementary $\varepsilon$-$\delta$ calculus (`HasDerivAtM`, `IsContAtM`, `HasRightLimAtM`)
in arbitrary ordered fields, builds reusable term and bounded-formula combinators for
`realExpansion anStarFamily`, and proves `Real.hasDerivAtM_rpowM` by first-order transfer from `ℝ`.

## Main declarations

* `Real.HasDerivAtM`, `Real.IsContAtM`, `Real.HasRightLimAtM`
* `Real.hasDerivAtM_localInv`, `Real.hasRightLimAtM_unique`
* `Real.hasDerivAtM_real_iff`, `Real.isContAtM_real_iff`, `Real.hasRightLimAtM_real_iff`
* `Real.rpowTerm`, `Real.realize_rpowTerm`, `Real.hasDerivAtM_rpowM`
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Topology

universe w

namespace Real

/-! ### 1. Pure Ordered-Field Calculus -/

/-- First-order $\varepsilon$-$\delta$ derivative of `f : M → M` at `x` with value `d` in an
ordered field `M`. -/
def HasDerivAtM {M : Type w} [LinearOrder M] [Field M]
    (f : M → M) (d x : M) : Prop :=
  ∀ ε : M, 0 < ε → ∃ δ : M, 0 < δ ∧
    ∀ t : M, |t - x| < δ → |f t - f x - d * (t - x)| ≤ ε * |t - x|

/-- First-order $\varepsilon$-$\delta$ continuity of `f : M → M` at `x` in an ordered field `M`. -/
def IsContAtM {M : Type w} [LinearOrder M] [Field M]
    (f : M → M) (x : M) : Prop :=
  ∀ ε : M, 0 < ε → ∃ δ : M, 0 < δ ∧ ∀ t : M, |t - x| < δ → |f t - f x| < ε

/-- First-order $\varepsilon$-$\delta$ right limit `l` of `f : M → M` at `c` in an ordered field
`M`. -/
def HasRightLimAtM {M : Type w} [LinearOrder M] [Field M]
    (f : M → M) (c l : M) : Prop :=
  ∀ ε : M, 0 < ε → ∃ δ : M, 0 < δ ∧ ∀ t : M, c < t → t < c + δ → |f t - l| < ε

section OrderedFieldCalculus

variable {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]

omit [IsStrictOrderedRing M] in
lemma hasDerivAtM_def (f : M → M) (d x : M) :
    HasDerivAtM f d x = (∀ ε : M, 0 < ε → ∃ δ : M, 0 < δ ∧
      ∀ t : M, |t - x| < δ → |f t - f x - d * (t - x)| ≤ ε * |t - x|) := rfl

omit [IsStrictOrderedRing M] in
lemma isContAtM_def (f : M → M) (x : M) :
    IsContAtM f x =
      (∀ ε : M, 0 < ε → ∃ δ : M, 0 < δ ∧ ∀ t : M, |t - x| < δ → |f t - f x| < ε) := rfl

omit [IsStrictOrderedRing M] in
lemma hasRightLimAtM_def (f : M → M) (c l : M) :
    HasRightLimAtM f c l =
      (∀ ε : M, 0 < ε → ∃ δ : M, 0 < δ ∧ ∀ t : M, c < t → t < c + δ → |f t - l| < ε) := rfl

@[simp] lemma hasDerivAtM_const (c x : M) : HasDerivAtM (fun _ ↦ c) 0 x := fun ε hε ↦
  ⟨1, zero_lt_one, fun t _ ↦ by simpa using mul_nonneg hε.le (abs_nonneg (t - x))⟩

@[simp] lemma hasDerivAtM_id (x : M) : HasDerivAtM (fun t ↦ t) 1 x := fun ε hε ↦
  ⟨1, zero_lt_one, fun t _ ↦ by simpa using mul_nonneg hε.le (abs_nonneg (t - x))⟩

lemma hasDerivAtM_unique {f : M → M} {d₁ d₂ x : M}
    (h₁ : HasDerivAtM f d₁ x) (h₂ : HasDerivAtM f d₂ x) : d₁ = d₂ := by
  by_contra hne
  have hpos : 0 < |d₁ - d₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hε : 0 < |d₁ - d₂| / 4 := div_pos hpos (by positivity)
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ _ hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ _ hε
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set t := x + δ / 2
  have htx : t - x = δ / 2 := by simp [t]
  have htabs : |t - x| = δ / 2 := by rw [htx, abs_of_pos (half_pos hδ)]
  have ht1 : |t - x| < δ₁ := by rw [htabs]; exact (half_lt_self hδ).trans_le (min_le_left _ _)
  have ht2 : |t - x| < δ₂ := by rw [htabs]; exact (half_lt_self hδ).trans_le (min_le_right _ _)
  have h1 := H₁ t ht1
  have h2 := H₂ t ht2
  have htri : |(d₂ - d₁) * (t - x)| ≤ (|d₁ - d₂| / 2) * |t - x| := by
    have heq : (d₂ - d₁) * (t - x) =
        (f t - f x - d₁ * (t - x)) - (f t - f x - d₂ * (t - x)) := by ring
    rw [heq]
    calc |(f t - f x - d₁ * (t - x)) - (f t - f x - d₂ * (t - x))|
        ≤ |f t - f x - d₁ * (t - x)| + |f t - f x - d₂ * (t - x)| := abs_sub _ _
      _ ≤ (|d₁ - d₂| / 4) * |t - x| + (|d₁ - d₂| / 4) * |t - x| := add_le_add h1 h2
      _ = (|d₁ - d₂| / 2) * |t - x| := by ring
  rw [abs_mul, abs_sub_comm] at htri
  have htxpos : 0 < |t - x| := by rw [htabs]; exact half_pos hδ
  have hle : |d₁ - d₂| ≤ |d₁ - d₂| / 2 := le_of_mul_le_mul_right htri htxpos
  linarith

lemma hasDerivAtM_congr_eventually {f g : M → M} {d x : M}
    (hfg : ∃ δ : M, 0 < δ ∧ ∀ t : M, |t - x| < δ → f t = g t)
    (hf : HasDerivAtM f d x) : HasDerivAtM g d x := by
  obtain ⟨δ₀, hδ₀, heq⟩ := hfg
  have hfx : f x = g x := heq x (by simpa using hδ₀)
  intro ε hε
  obtain ⟨δ₁, hδ₁, H⟩ := hf ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun t ht ↦ ?_⟩
  rw [← heq t (ht.trans_le (min_le_left _ _)), ← hfx]
  exact H t (ht.trans_le (min_le_right _ _))

lemma isContAtM_of_hasDerivAtM {f : M → M} {d x : M} (hf : HasDerivAtM f d x) :
    IsContAtM f x := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, H⟩ := hf 1 zero_lt_one
  have hM : 0 < |d| + 1 := by positivity
  refine ⟨min δ₁ (ε / (|d| + 1)), lt_min hδ₁ (div_pos hε hM), fun t ht ↦ ?_⟩
  have h1 := H t (ht.trans_le (min_le_left _ _))
  have h2 : |t - x| < ε / (|d| + 1) := ht.trans_le (min_le_right _ _)
  have heq : f t - f x = (f t - f x - d * (t - x)) + d * (t - x) := by ring
  calc |f t - f x|
      = |(f t - f x - d * (t - x)) + d * (t - x)| := congrArg abs heq
    _ ≤ |f t - f x - d * (t - x)| + |d * (t - x)| := abs_add_le _ _
    _ ≤ 1 * |t - x| + |d| * |t - x| := by rw [abs_mul]; exact add_le_add h1 le_rfl
    _ = (|d| + 1) * |t - x| := by ring
    _ < (|d| + 1) * (ε / (|d| + 1)) := mul_lt_mul_of_pos_left h2 hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

lemma hasDerivAtM_add {f g : M → M} {df dg x : M}
    (hf : HasDerivAtM f df x) (hg : HasDerivAtM g dg x) :
    HasDerivAtM (fun t ↦ f t + g t) (df + dg) x := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, H₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  have heq : f t + g t - (f x + g x) - (df + dg) * (t - x) =
      (f t - f x - df * (t - x)) + (g t - g x - dg * (t - x)) := by ring
  rw [heq]
  calc |(f t - f x - df * (t - x)) + (g t - g x - dg * (t - x))|
      ≤ |f t - f x - df * (t - x)| + |g t - g x - dg * (t - x)| := abs_add_le _ _
    _ ≤ (ε / 2) * |t - x| + (ε / 2) * |t - x| :=
        add_le_add (H₁ t (ht.trans_le (min_le_left _ _))) (H₂ t (ht.trans_le (min_le_right _ _)))
    _ = ε * |t - x| := by ring

omit [IsStrictOrderedRing M] in
lemma hasDerivAtM_neg {f : M → M} {df x : M} (hf : HasDerivAtM f df x) :
    HasDerivAtM (fun t ↦ -f t) (-df) x := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have heq : -f t - -f x - -df * (t - x) = -(f t - f x - df * (t - x)) := by ring
  rw [heq, abs_neg]
  exact H t ht

lemma hasDerivAtM_sub {f g : M → M} {df dg x : M}
    (hf : HasDerivAtM f df x) (hg : HasDerivAtM g dg x) :
    HasDerivAtM (fun t ↦ f t - g t) (df - dg) x := by
  simpa only [sub_eq_add_neg] using hasDerivAtM_add hf (hasDerivAtM_neg hg)

lemma hasDerivAtM_const_mul (c : M) {f : M → M} {df x : M} (hf : HasDerivAtM f df x) :
    HasDerivAtM (fun t ↦ c * f t) (c * df) x := by
  by_cases hc : c = 0
  · subst hc; simp
  · intro ε hε
    have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, H⟩ := hf (ε / |c|) (div_pos hε hcpos)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have heq : c * f t - c * f x - c * df * (t - x) = c * (f t - f x - df * (t - x)) := by ring
    rw [heq, abs_mul]
    calc |c| * |f t - f x - df * (t - x)|
        ≤ |c| * ((ε / |c|) * |t - x|) := mul_le_mul_of_nonneg_left (H t ht) (abs_nonneg c)
      _ = ε * |t - x| := by rw [← mul_assoc, mul_div_cancel₀ ε hcpos.ne']

lemma hasDerivAtM_mul {f g : M → M} {df dg x : M}
    (hf : HasDerivAtM f df x) (hg : HasDerivAtM g dg x) :
    HasDerivAtM (fun t ↦ f t * g t) (df * g x + f x * dg) x := by
  intro ε hε
  have hA : 0 < |g x| + 1 := by positivity
  have hB : 0 < |f x| + 1 := by positivity
  have hC : 0 < |df| + 1 := by positivity
  obtain ⟨δ₁, hδ₁, H₁⟩ := hf (ε / (3 * (|g x| + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, H₂⟩ := hg (ε / (3 * (|f x| + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₃, hδ₃, H₃⟩ := isContAtM_of_hasDerivAtM hg (ε / (3 * (|df| + 1)))
    (div_pos hε (by positivity))
  obtain ⟨δ₄, hδ₄, H₄⟩ := hf 1 zero_lt_one
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄), fun t ht ↦ ?_⟩
  have ht1 : |t - x| < δ₁ := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : |t - x| < δ₂ := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : |t - x| < δ₃ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : |t - x| < δ₄ := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have heq : f t * g t - f x * g x - (df * g x + f x * dg) * (t - x) =
      (f t - f x - df * (t - x)) * g x + f x * (g t - g x - dg * (t - x)) +
      (f t - f x) * (g t - g x) := by ring
  have hft : |f t - f x| ≤ (|df| + 1) * |t - x| := by
    have h4 := H₄ t ht4
    have hsplit : f t - f x = (f t - f x - df * (t - x)) + df * (t - x) := by ring
    calc |f t - f x|
        = |(f t - f x - df * (t - x)) + df * (t - x)| := congrArg abs hsplit
      _ ≤ |f t - f x - df * (t - x)| + |df * (t - x)| := abs_add_le _ _
      _ ≤ 1 * |t - x| + |df| * |t - x| := by rw [abs_mul]; exact add_le_add h4 le_rfl
      _ = (|df| + 1) * |t - x| := by ring
  have hterm1 : |(f t - f x - df * (t - x)) * g x| ≤ (ε / 3) * |t - x| := by
    rw [abs_mul]
    calc |f t - f x - df * (t - x)| * |g x|
        ≤ (ε / (3 * (|g x| + 1)) * |t - x|) * (|g x| + 1) :=
          mul_le_mul (H₁ t ht1) (by linarith) (abs_nonneg _) (by positivity)
      _ = (ε / 3) * |t - x| := by field_simp [hA.ne']
  have hterm2 : |f x * (g t - g x - dg * (t - x))| ≤ (ε / 3) * |t - x| := by
    rw [abs_mul]
    calc |f x| * |g t - g x - dg * (t - x)|
        ≤ (|f x| + 1) * (ε / (3 * (|f x| + 1)) * |t - x|) :=
          mul_le_mul (by linarith) (H₂ t ht2) (abs_nonneg _) hB.le
      _ = (ε / 3) * |t - x| := by field_simp [hB.ne']
  have hterm3 : |(f t - f x) * (g t - g x)| ≤ (ε / 3) * |t - x| := by
    rw [abs_mul]
    calc |f t - f x| * |g t - g x|
        ≤ ((|df| + 1) * |t - x|) * (ε / (3 * (|df| + 1))) :=
          mul_le_mul hft (H₃ t ht3).le (abs_nonneg _) (by positivity)
      _ = (ε / 3) * |t - x| := by field_simp [hC.ne']
  rw [heq]
  calc |(f t - f x - df * (t - x)) * g x + f x * (g t - g x - dg * (t - x)) +
        (f t - f x) * (g t - g x)|
      ≤ |(f t - f x - df * (t - x)) * g x + f x * (g t - g x - dg * (t - x))| +
        |(f t - f x) * (g t - g x)| := abs_add_le _ _
    _ ≤ |(f t - f x - df * (t - x)) * g x| + |f x * (g t - g x - dg * (t - x))| +
        |(f t - f x) * (g t - g x)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (ε / 3) * |t - x| + (ε / 3) * |t - x| + (ε / 3) * |t - x| :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ε * |t - x| := by ring

lemma hasDerivAtM_inv {f : M → M} {df x : M} (hf : HasDerivAtM f df x) (hfx : f x ≠ 0) :
    HasDerivAtM (fun t ↦ (f t)⁻¹) (-df / (f x) ^ 2) x := by
  intro ε hε
  have ha : 0 < |f x| := abs_pos.mpr hfx
  obtain ⟨δ₁, hδ₁, H₁⟩ := isContAtM_of_hasDerivAtM hf (|f x| / 2) (half_pos ha)
  obtain ⟨δ₂, hδ₂, H₂⟩ := hf (ε * |f x| ^ 2 / 4) (by positivity)
  have hD : 0 < |df| + 1 := by positivity
  obtain ⟨δ₃, hδ₃, H₃⟩ := isContAtM_of_hasDerivAtM hf
    (ε * |f x| ^ 3 / (4 * (|df| + 1))) (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t ht ↦ ?_⟩
  have ht1 : |t - x| < δ₁ := ht.trans_le (min_le_left _ _)
  have ht2 : |t - x| < δ₂ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : |t - x| < δ₃ := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hft_lb : |f x| / 2 ≤ |f t| := by
    have hdiff := (H₁ t ht1).le
    have hsub := abs_sub_abs_le_abs_sub (f x) (f t)
    rw [abs_sub_comm] at hsub
    linarith
  have hft_ne : f t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hft_lb; linarith
  have hft_pos : 0 < |f t| := abs_pos.mpr hft_ne
  have heq : (f t)⁻¹ - (f x)⁻¹ - (-df / (f x) ^ 2) * (t - x) =
      (-(f t - f x - df * (t - x)) * f x + df * (t - x) * (f t - f x)) /
        (f t * (f x) ^ 2) := by
    field_simp [hft_ne, hfx]
    ring
  have hden_lb : |f x| ^ 3 / 2 ≤ |f t * (f x) ^ 2| := by
    rw [abs_mul, abs_pow]
    nlinarith
  have hden_pos : 0 < |f t * (f x) ^ 2| := by rw [abs_mul, abs_pow]; positivity
  have hnum1 : |-(f t - f x - df * (t - x)) * f x| ≤ (ε * |f x| ^ 3 / 4) * |t - x| := by
    rw [abs_mul, abs_neg]
    calc |f t - f x - df * (t - x)| * |f x|
        ≤ (ε * |f x| ^ 2 / 4 * |t - x|) * |f x| :=
          mul_le_mul_of_nonneg_right (H₂ t ht2) ha.le
      _ = (ε * |f x| ^ 3 / 4) * |t - x| := by ring
  have hnum2 : |df * (t - x) * (f t - f x)| ≤ (ε * |f x| ^ 3 / 4) * |t - x| := by
    rw [abs_mul, abs_mul]
    calc |df| * |t - x| * |f t - f x|
        ≤ (|df| + 1) * |t - x| * (ε * |f x| ^ 3 / (4 * (|df| + 1))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
            (H₃ t ht3).le (abs_nonneg _) (by positivity)
      _ = (ε * |f x| ^ 3 / 4) * |t - x| := by field_simp [hD.ne']
  rw [heq, abs_div, div_le_iff₀ hden_pos]
  calc |-(f t - f x - df * (t - x)) * f x + df * (t - x) * (f t - f x)|
      ≤ |-(f t - f x - df * (t - x)) * f x| + |df * (t - x) * (f t - f x)| := abs_add_le _ _
    _ ≤ (ε * |f x| ^ 3 / 4) * |t - x| + (ε * |f x| ^ 3 / 4) * |t - x| := add_le_add hnum1 hnum2
    _ = ε * |t - x| * (|f x| ^ 3 / 2) := by ring
    _ ≤ ε * |t - x| * |f t * (f x) ^ 2| := mul_le_mul_of_nonneg_left hden_lb (by positivity)

lemma hasDerivAtM_div {f g : M → M} {df dg x : M}
    (hf : HasDerivAtM f df x) (hg : HasDerivAtM g dg x) (hgx : g x ≠ 0) :
    HasDerivAtM (fun t ↦ f t / g t) ((df * g x - f x * dg) / (g x) ^ 2) x := by
  have h := hasDerivAtM_mul hf (hasDerivAtM_inv hg hgx)
  have hd : df * (g x)⁻¹ + f x * (-dg / (g x) ^ 2) = (df * g x - f x * dg) / (g x) ^ 2 := by
    field_simp [hgx]
    ring
  rw [← hd]
  simpa only [div_eq_mul_inv] using h

lemma hasDerivAtM_comp {g f : M → M} {dg df x : M}
    (hg : HasDerivAtM g dg (f x)) (hf : HasDerivAtM f df x) :
    HasDerivAtM (fun t ↦ g (f t)) (dg * df) x := by
  intro ε hε
  have hA : 0 < |df| + 1 := by positivity
  have hB : 0 < |dg| + 1 := by positivity
  obtain ⟨η, hη, Hg⟩ := hg (ε / (2 * (|df| + 1))) (div_pos hε (by positivity))
  obtain ⟨δ₁, hδ₁, Hfc⟩ := isContAtM_of_hasDerivAtM hf η hη
  obtain ⟨δ₂, hδ₂, Hf1⟩ := hf 1 zero_lt_one
  obtain ⟨δ₃, hδ₃, Hf2⟩ := hf (ε / (2 * (|dg| + 1))) (div_pos hε (by positivity))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t ht ↦ ?_⟩
  have ht1 : |t - x| < δ₁ := ht.trans_le (min_le_left _ _)
  have ht2 : |t - x| < δ₂ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : |t - x| < δ₃ := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hft_le : |f t - f x| ≤ (|df| + 1) * |t - x| := by
    have hsplit : f t - f x = (f t - f x - df * (t - x)) + df * (t - x) := by ring
    calc |f t - f x|
        = |(f t - f x - df * (t - x)) + df * (t - x)| := congrArg abs hsplit
      _ ≤ |f t - f x - df * (t - x)| + |df * (t - x)| := abs_add_le _ _
      _ ≤ 1 * |t - x| + |df| * |t - x| := by rw [abs_mul]; exact add_le_add (Hf1 t ht2) le_rfl
      _ = (|df| + 1) * |t - x| := by ring
  have h1 : |g (f t) - g (f x) - dg * (f t - f x)| ≤ (ε / 2) * |t - x| := by
    calc |g (f t) - g (f x) - dg * (f t - f x)|
        ≤ (ε / (2 * (|df| + 1))) * |f t - f x| := Hg (f t) (Hfc t ht1)
      _ ≤ (ε / (2 * (|df| + 1))) * ((|df| + 1) * |t - x|) :=
          mul_le_mul_of_nonneg_left hft_le (by positivity)
      _ = (ε / 2) * |t - x| := by field_simp [hA.ne']
  have h2 : |dg * (f t - f x - df * (t - x))| ≤ (ε / 2) * |t - x| := by
    rw [abs_mul]
    calc |dg| * |f t - f x - df * (t - x)|
        ≤ (|dg| + 1) * (ε / (2 * (|dg| + 1)) * |t - x|) :=
          mul_le_mul (by linarith) (Hf2 t ht3) (abs_nonneg _) hB.le
      _ = (ε / 2) * |t - x| := by field_simp [hB.ne']
  have heq : g (f t) - g (f x) - dg * df * (t - x) =
      (g (f t) - g (f x) - dg * (f t - f x)) + dg * (f t - f x - df * (t - x)) := by ring
  rw [heq]
  calc |g (f t) - g (f x) - dg * (f t - f x) + dg * (f t - f x - df * (t - x))|
      ≤ |g (f t) - g (f x) - dg * (f t - f x)| + |dg * (f t - f x - df * (t - x))| :=
        abs_add_le _ _
    _ ≤ (ε / 2) * |t - x| + (ε / 2) * |t - x| := add_le_add h1 h2
    _ = ε * |t - x| := by ring

lemma hasDerivAtM_localInv {f g : M → M} {d x : M}
    (hf : HasDerivAtM f d x) (hd : d ≠ 0)
    (hgx : g (f x) = x) (hgcont : IsContAtM g (f x))
    (hright : ∃ η : M, 0 < η ∧ ∀ s : M, |s - f x| < η → f (g s) = s) :
    HasDerivAtM g d⁻¹ (f x) := by
  obtain ⟨η, hη, hfg⟩ := hright
  have hdpos : 0 < |d| := abs_pos.mpr hd
  intro ε hε
  set ε₁ := min (|d| / 2) (ε * |d| ^ 2 / 2)
  have hε₁ : 0 < ε₁ := lt_min (half_pos hdpos) (by positivity)
  obtain ⟨δ₁, hδ₁, Hf⟩ := hf ε₁ hε₁
  obtain ⟨δ₂, hδ₂, Hg⟩ := hgcont δ₁ hδ₁
  refine ⟨min η δ₂, lt_min hη hδ₂, fun s hs ↦ ?_⟩
  have hsη : |s - f x| < η := hs.trans_le (min_le_left _ _)
  have hsδ : |s - f x| < δ₂ := hs.trans_le (min_le_right _ _)
  have hgx_near : |g s - x| < δ₁ := by rw [← hgx]; exact Hg s hsδ
  have hfgs : f (g s) = s := hfg s hsη
  have happrox : |s - f x - d * (g s - x)| ≤ ε₁ * |g s - x| := by
    have h := Hf (g s) hgx_near
    rwa [hfgs] at h
  have hlb : (|d| / 2) * |g s - x| ≤ |s - f x| := by
    have h1 : |s - f x - d * (g s - x)| ≤ (|d| / 2) * |g s - x| :=
      happrox.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
    have htri : |d| * |g s - x| - |s - f x| ≤ |s - f x - d * (g s - x)| := by
      have hsub := abs_sub_abs_le_abs_sub (d * (g s - x)) (s - f x)
      rw [abs_mul, abs_sub_comm (d * (g s - x))] at hsub
      exact hsub
    linarith
  have hbound : |g s - x| ≤ (2 / |d|) * |s - f x| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdpos]
    linarith
  have heq : g s - g (f x) - d⁻¹ * (s - f x) = -d⁻¹ * (s - f x - d * (g s - x)) := by
    rw [hgx]; field_simp [hd]; ring
  rw [heq, abs_mul, abs_neg, abs_inv]
  calc |d|⁻¹ * |s - f x - d * (g s - x)|
      ≤ |d|⁻¹ * (ε₁ * |g s - x|) := mul_le_mul_of_nonneg_left happrox (by positivity)
    _ ≤ |d|⁻¹ * ((ε * |d| ^ 2 / 2) * ((2 / |d|) * |s - f x|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (min_le_right _ _) hbound (abs_nonneg _) (by positivity)
    _ = ε * |s - f x| := by field_simp [hdpos.ne']

lemma hasRightLimAtM_unique {f : M → M} {c l₁ l₂ : M}
    (h₁ : HasRightLimAtM f c l₁) (h₂ : HasRightLimAtM f c l₂) : l₁ = l₂ := by
  by_contra hne
  have hε : 0 < |l₁ - l₂| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ _ hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ _ hε
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let t := c + δ / 2
  have hct : c < t := by dsimp only [t]; linarith
  have ht1 : t < c + δ₁ := by dsimp only [t, δ]; linarith [min_le_left δ₁ δ₂]
  have ht2 : t < c + δ₂ := by dsimp only [t, δ]; linarith [min_le_right δ₁ δ₂]
  have htri : |l₁ - l₂| ≤ |f t - l₁| + |f t - l₂| := by
    have heq : l₁ - l₂ = -(f t - l₁) + (f t - l₂) := by ring
    rw [heq]
    simpa only [abs_neg] using abs_add_le (-(f t - l₁)) (f t - l₂)
  linarith [H₁ t hct ht1, H₂ t hct ht2]

lemma abs_le_mul_abs_sub_iff {z ε t x : M} (hε : 0 ≤ ε) :
    |z| ≤ ε * |t - x| ↔ |z| ≤ ε * (t - x) ∨ |z| ≤ ε * (x - t) := by
  constructor
  · intro h
    rcases le_total x t with hxt | htx
    · left; rwa [abs_of_nonneg (sub_nonneg.mpr hxt)] at h
    · right; rwa [abs_of_nonpos (sub_nonpos.mpr htx), neg_sub] at h
  · rintro (h | h)
    · exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε)
    · have hle : x - t ≤ |t - x| := by rw [← neg_sub]; exact neg_le_abs _
      exact h.trans (mul_le_mul_of_nonneg_left hle hε)

end OrderedFieldCalculus

lemma hasDerivAtM_real_iff {f : ℝ → ℝ} {d x : ℝ} :
    HasDerivAtM f d x ↔ HasDerivAt f d x := by
  rw [hasDerivAtM_def, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · intro h c hc
    obtain ⟨δ, hδ, H⟩ := h c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht
    simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (t - x) d] using H t ht
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (h hε)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have h1 := H (y := t) (by rwa [Real.dist_eq])
    simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (t - x) d] using h1

lemma isContAtM_real_iff {f : ℝ → ℝ} {x : ℝ} :
    IsContAtM f x ↔ ContinuousAt f x := by
  rw [isContAtM_def, Metric.continuousAt_iff]
  simp only [Real.dist_eq]

lemma hasRightLimAtM_real_iff {f : ℝ → ℝ} {c l : ℝ} :
    HasRightLimAtM f c l ↔ Tendsto f (𝓝[>] c) (𝓝 l) := by
  rw [hasRightLimAtM_def, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rw [Set.mem_Ioi] at ht
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht)] at hdist
    rw [Real.dist_eq]
    exact H t ht (by linarith)
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := h ε hε
    refine ⟨δ, hδ, fun t hct ht ↦ ?_⟩
    have hdist : dist t c < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hct)]
      linarith
    simpa only [Real.dist_eq] using H hct hdist

/-! ### 2. `L_anStar` Formula Combinators and `rpowM` Derivative -/

lemma anStarFamily_inv_mem : dmmInvFun ∈ anStarFamily 1 :=
  anInvFamily_subset_anStarFamily 1 (by simp [anInvFamily_def, invFunctionFamily_def])

lemma anStarFamily_root_mem (d : ℕ) : rootUnaryFun d ∈ anStarFamily 1 := by
  simp [anStarFamily_def, rootFunctionFamily_def]

lemma models_universalConsequences_of_realExpansionTheory {F : Real.FunctionFamily}
    {M : Type w} [(realExpansion F).Structure M] [hM : M ⊨ realExpansionTheory F] :
    M ⊨ (realExpansionTheory F).universalConsequences :=
  ⟨fun σ hσ ↦ by
    rw [Theory.mem_universalConsequences] at hσ
    have hmem : σ ∈ realExpansionTheory F :=
      hσ.2 (@Theory.ModelType.of _ (realExpansionTheory F) ℝ _ ⟨fun _ h ↦ h⟩ _)
        default Fin.elim0
    exact hM.realize_of_mem σ hmem⟩

/-- Bound variable `i : Fin n` as an `L_anStar`-term. -/
def anStarVar {α : Type*} {n : ℕ} (i : Fin n) : (realExpansion anStarFamily).Term (α ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Free variable `a : α` as an `L_anStar`-term. -/
def anStarFree {α : Type*} {n : ℕ} (a : α) : (realExpansion anStarFamily).Term (α ⊕ Fin n) :=
  Term.var (Sum.inl a)

/-- Real constant `r : ℝ` as an `L_anStar`-term. -/
def anStarConst {α : Type*} (r : ℝ) : (realExpansion anStarFamily).Term α :=
  Term.func (RealExpansionFunc.constSym r : (realExpansion anStarFamily).Functions 0) Fin.elim0

/-- Addition term in `L_anStar`. -/
def anStarAdd {α : Type*} (s t : (realExpansion anStarFamily).Term α) :
    (realExpansion anStarFamily).Term α :=
  Term.func (RealExpansionFunc.addSym : (realExpansion anStarFamily).Functions 2) ![s, t]

/-- Multiplication term in `L_anStar`. -/
def anStarMul {α : Type*} (s t : (realExpansion anStarFamily).Term α) :
    (realExpansion anStarFamily).Term α :=
  Term.func (RealExpansionFunc.mulSym : (realExpansion anStarFamily).Functions 2) ![s, t]

/-- Negation term in `L_anStar`. -/
def anStarNeg {α : Type*} (s : (realExpansion anStarFamily).Term α) :
    (realExpansion anStarFamily).Term α :=
  anStarMul (anStarConst (-1)) s

/-- Subtraction term in `L_anStar`. -/
def anStarSub {α : Type*} (s t : (realExpansion anStarFamily).Term α) :
    (realExpansion anStarFamily).Term α :=
  anStarAdd s (anStarNeg t)

/-- Inversion term in `L_anStar`. -/
noncomputable def anStarInv {α : Type*} (s : (realExpansion anStarFamily).Term α) :
    (realExpansion anStarFamily).Term α :=
  Term.func (RealExpansionFunc.familySym dmmInvFun anStarFamily_inv_mem :
    (realExpansion anStarFamily).Functions 1) ![s]

/-- Division term in `L_anStar`. -/
noncomputable def anStarDiv {α : Type*} (s t : (realExpansion anStarFamily).Term α) :
    (realExpansion anStarFamily).Term α :=
  anStarMul s (anStarInv t)

/-- Natural power term in `L_anStar`. -/
def anStarPow {α : Type*} :
    ℕ → (realExpansion anStarFamily).Term α → (realExpansion anStarFamily).Term α
  | 0, _ => anStarConst 1
  | n + 1, s => anStarMul (anStarPow n s) s

/-- Explicit `L_anStar`-term computing `rpowM anStarFamily anStarFamily_root_mem · q`. -/
noncomputable def rpowTerm {α : Type*} (q : ℚ) (s : (realExpansion anStarFamily).Term α) :
    (realExpansion anStarFamily).Term α :=
  let r : (realExpansion anStarFamily).Term α :=
    Term.func (RealExpansionFunc.familySym (rootUnaryFun (q.den - 1))
      (anStarFamily_root_mem (q.den - 1)) : (realExpansion anStarFamily).Functions 1) ![s]
  match q.num with
  | Int.ofNat n => anStarPow n r
  | Int.negSucc n => anStarInv (anStarPow (n + 1) r)

/-- Bounded formula `s ≤ t` in `L_anStar`. -/
noncomputable def anStarLe {α : Type*} {n : ℕ}
    (s t : (realExpansion anStarFamily).Term (α ⊕ Fin n)) :
    (realExpansion anStarFamily).BoundedFormula α n :=
  BoundedFormula.rel (RealExpansionRel.leSym : (realExpansion anStarFamily).Relations 2) ![s, t]

/-- Bounded formula `s < t` in `L_anStar`. -/
noncomputable def anStarLt {α : Type*} {n : ℕ}
    (s t : (realExpansion anStarFamily).Term (α ⊕ Fin n)) :
    (realExpansion anStarFamily).BoundedFormula α n :=
  anStarLe s t ⊓ ∼(s =' t)

/-- Bounded formula `|s| ≤ t` in `L_anStar`. -/
noncomputable def anStarAbsLe {α : Type*} {n : ℕ}
    (s t : (realExpansion anStarFamily).Term (α ⊕ Fin n)) :
    (realExpansion anStarFamily).BoundedFormula α n :=
  anStarLe s t ⊓ anStarLe (anStarNeg s) t

/-- Bounded formula `|s| < t` in `L_anStar`. -/
noncomputable def anStarAbsLt {α : Type*} {n : ℕ}
    (s t : (realExpansion anStarFamily).Term (α ⊕ Fin n)) :
    (realExpansion anStarFamily).BoundedFormula α n :=
  anStarLt s t ⊓ anStarLt (anStarNeg s) t

/-- Universal closure of a `BoundedFormula (Fin m) k` into an `L_anStar.Sentence`. -/
noncomputable def anStarCloseAll {m k : ℕ}
    (ψ : (realExpansion anStarFamily).BoundedFormula (Fin m) k) :
    (realExpansion anStarFamily).Sentence :=
  (BoundedFormula.relabel (Sum.inr : Fin m → Empty ⊕ Fin m) ψ).alls

section RealizeCombinators

variable {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
  [RealExpansionField anStarFamily M]

omit [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarFamily).OrderedStructure M] [RealExpansionField anStarFamily M] in
@[simp] lemma realize_anStarVar {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim v xs) (anStarVar i) = xs i := rfl

omit [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarFamily).OrderedStructure M] [RealExpansionField anStarFamily M] in
@[simp] lemma realize_anStarFree {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M) (a : α) :
    Term.realize (Sum.elim v xs) (anStarFree a) = v a := rfl

omit [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarFamily).OrderedStructure M] [RealExpansionField anStarFamily M] in
@[simp] lemma realize_anStarConst {α : Type*} (v : α → M) (r : ℝ) :
    Term.realize v (anStarConst r) = dmmEmbed anStarFamily M r := by
  rw [anStarConst, realEmbed_def]
  change Structure.funMap (L := realExpansion anStarFamily) (RealExpansionFunc.constSym r)
      (fun i : Fin 0 ↦ Term.realize v (Fin.elim0 i)) = _
  congr 1; ext i; exact i.elim0

@[simp] lemma realize_anStarAdd {α : Type*} (v : α → M)
    (s t : (realExpansion anStarFamily).Term α) :
    Term.realize v (anStarAdd s t) = Term.realize v s + Term.realize v t := by
  rw [anStarAdd]
  change Structure.funMap (L := realExpansion anStarFamily) RealExpansionFunc.addSym
      (fun i : Fin 2 ↦ Term.realize v (![s, t] i)) = _
  have h : (fun i : Fin 2 ↦ Term.realize v (![s, t] i)) =
      ![Term.realize v s, Term.realize v t] := by
    ext i; fin_cases i <;> rfl
  rw [h, funMap_addSym]

@[simp] lemma realize_anStarMul {α : Type*} (v : α → M)
    (s t : (realExpansion anStarFamily).Term α) :
    Term.realize v (anStarMul s t) = Term.realize v s * Term.realize v t := by
  rw [anStarMul]
  change Structure.funMap (L := realExpansion anStarFamily) RealExpansionFunc.mulSym
      (fun i : Fin 2 ↦ Term.realize v (![s, t] i)) = _
  have h : (fun i : Fin 2 ↦ Term.realize v (![s, t] i)) =
      ![Term.realize v s, Term.realize v t] := by
    ext i; fin_cases i <;> rfl
  rw [h, funMap_mulSym]

@[simp] lemma realize_anStarNeg {α : Type*} (v : α → M)
    (s : (realExpansion anStarFamily).Term α) :
    Term.realize v (anStarNeg s) = -Term.realize v s := by
  simp only [anStarNeg, realize_anStarMul, realize_anStarConst]
  rw [RealExpansionField.neg_one_eq, neg_one_mul]

@[simp] lemma realize_anStarSub {α : Type*} (v : α → M)
    (s t : (realExpansion anStarFamily).Term α) :
    Term.realize v (anStarSub s t) = Term.realize v s - Term.realize v t := by
  simp only [anStarSub, realize_anStarAdd, realize_anStarNeg, sub_eq_add_neg]

@[simp] lemma realize_anStarInv [M ⊨ (realExpansionTheory anStarFamily).universalConsequences]
    {α : Type*} (v : α → M) (s : (realExpansion anStarFamily).Term α) :
    Term.realize v (anStarInv s) = (Term.realize v s)⁻¹ := by
  rw [anStarInv]
  change Structure.funMap (L := realExpansion anStarFamily)
      (RealExpansionFunc.familySym dmmInvFun anStarFamily_inv_mem)
      (fun i : Fin 1 ↦ Term.realize v (![s] i)) = _
  have h : (fun i : Fin 1 ↦ Term.realize v (![s] i)) = ![Term.realize v s] := by
    ext i; fin_cases i; rfl
  rw [h, funMap_invUnaryFun_eq anStarFamily_inv_mem]

@[simp] lemma realize_anStarDiv [M ⊨ (realExpansionTheory anStarFamily).universalConsequences]
    {α : Type*} (v : α → M) (s t : (realExpansion anStarFamily).Term α) :
    Term.realize v (anStarDiv s t) = Term.realize v s / Term.realize v t := by
  simp only [anStarDiv, realize_anStarMul, realize_anStarInv, div_eq_mul_inv]

@[simp] lemma realize_anStarPow {α : Type*} (v : α → M) (n : ℕ)
    (s : (realExpansion anStarFamily).Term α) :
    Term.realize v (anStarPow n s) = (Term.realize v s) ^ n := by
  induction n with
  | zero => simp [anStarPow]
  | succ n ih => simp [anStarPow, ih, pow_succ]

@[simp] lemma realize_rpowTerm [M ⊨ (realExpansionTheory anStarFamily).universalConsequences]
    {α : Type*} (v : α → M) (q : ℚ) (s : (realExpansion anStarFamily).Term α) :
    Term.realize v (rpowTerm q s) =
      rpowM anStarFamily anStarFamily_root_mem (Term.realize v s) q := by
  rw [rpowTerm, rpowM_def]
  have hroot : Term.realize v (Term.func
      (RealExpansionFunc.familySym (rootUnaryFun (q.den - 1))
        (anStarFamily_root_mem (q.den - 1)) : (realExpansion anStarFamily).Functions 1) ![s]) =
      rootM anStarFamily anStarFamily_root_mem (q.den - 1) (Term.realize v s) := by
    rw [rootM_def]
    change Structure.funMap (L := realExpansion anStarFamily)
        (RealExpansionFunc.familySym (rootUnaryFun (q.den - 1)) (anStarFamily_root_mem (q.den - 1)))
        (fun i : Fin 1 ↦ Term.realize v (![s] i)) = _
    congr 1; ext i; fin_cases i; rfl
  cases hq : q.num with
  | ofNat n =>
    simp only [realize_anStarPow, hroot, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc n =>
    simp only [realize_anStarInv, realize_anStarPow, hroot, zpow_negSucc]

omit [Field M] [IsStrictOrderedRing M] [RealExpansionField anStarFamily M] in
@[simp] lemma realize_anStarLe {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M)
    (s t : (realExpansion anStarFamily).Term (α ⊕ Fin n)) :
    (anStarLe s t).Realize v xs ↔
      Term.realize (Sum.elim v xs) s ≤ Term.realize (Sum.elim v xs) t := by
  rw [anStarLe]
  change Structure.RelMap (L := realExpansion anStarFamily) RealExpansionRel.leSym
      (fun i : Fin 2 ↦ Term.realize (Sum.elim v xs) (![s, t] i)) ↔ _
  have h : (fun i : Fin 2 ↦ Term.realize (Sum.elim v xs) (![s, t] i)) =
      ![Term.realize (Sum.elim v xs) s, Term.realize (Sum.elim v xs) t] := by
    ext i; fin_cases i <;> rfl
  rw [h, relMap_leSym_iff]

omit [Field M] [IsStrictOrderedRing M] [RealExpansionField anStarFamily M] in
@[simp] lemma realize_anStarLt {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M)
    (s t : (realExpansion anStarFamily).Term (α ⊕ Fin n)) :
    (anStarLt s t).Realize v xs ↔
      Term.realize (Sum.elim v xs) s < Term.realize (Sum.elim v xs) t := by
  simp only [anStarLt, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_anStarLe, lt_iff_le_and_ne]

@[simp] lemma realize_anStarAbsLe {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M)
    (s t : (realExpansion anStarFamily).Term (α ⊕ Fin n)) :
    (anStarAbsLe s t).Realize v xs ↔
      |Term.realize (Sum.elim v xs) s| ≤ Term.realize (Sum.elim v xs) t := by
  simp only [anStarAbsLe, BoundedFormula.realize_inf, realize_anStarLe, realize_anStarNeg, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩

@[simp] lemma realize_anStarAbsLt {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M)
    (s t : (realExpansion anStarFamily).Term (α ⊕ Fin n)) :
    (anStarAbsLt s t).Realize v xs ↔
      |Term.realize (Sum.elim v xs) s| < Term.realize (Sum.elim v xs) t := by
  simp only [anStarAbsLt, BoundedFormula.realize_inf, realize_anStarLt, realize_anStarNeg, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩

omit [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarFamily).OrderedStructure M] [RealExpansionField anStarFamily M] in
lemma realize_anStarCloseAll {m k : ℕ}
    (ψ : (realExpansion anStarFamily).BoundedFormula (Fin m) k) :
    Sentence.Realize (M := M) (anStarCloseAll ψ) ↔
      ∀ (a : Fin m → M) (xs : Fin k → M), ψ.Realize a xs := by
  rw [anStarCloseAll, Sentence.Realize, BoundedFormula.realize_alls]
  constructor
  · intro h a xs
    have hv := h (Fin.append a xs)
    rw [BoundedFormula.realize_relabel] at hv
    refine (iff_of_eq (congrArg₂ ψ.Realize ?_ ?_)).mp hv
    · ext i; simp only [Function.comp_apply, Sum.elim_inr, Fin.append_left]
    · ext j; exact Fin.append_right a xs j
  · intro h v
    rw [BoundedFormula.realize_relabel]
    exact h (fun i ↦ v (Fin.castAdd k i)) (fun j ↦ v (Fin.natAdd m j))

end RealizeCombinators

private noncomputable def rpowDerivBody (q : ℚ) :
    (realExpansion anStarFamily).BoundedFormula (Fin 0) 1 :=
  let xT : (realExpansion anStarFamily).Term (Fin 0 ⊕ Fin 4) := anStarVar 0
  let epsT : (realExpansion anStarFamily).Term (Fin 0 ⊕ Fin 4) := anStarVar 1
  let delT : (realExpansion anStarFamily).Term (Fin 0 ⊕ Fin 4) := anStarVar 2
  let tT : (realExpansion anStarFamily).Term (Fin 0 ⊕ Fin 4) := anStarVar 3
  let diffT : (realExpansion anStarFamily).Term (Fin 0 ⊕ Fin 4) :=
    anStarSub (anStarSub (rpowTerm q tT) (rpowTerm q xT))
      (anStarMul (anStarMul (anStarConst (q : ℝ)) (rpowTerm (q - 1) xT)) (anStarSub tT xT))
  let inner : (realExpansion anStarFamily).BoundedFormula (Fin 0) 4 :=
    anStarAbsLt (anStarSub tT xT) delT ⟹
      (anStarAbsLe diffT (anStarMul epsT (anStarSub tT xT)) ⊔
        anStarAbsLe diffT (anStarMul epsT (anStarSub xT tT)))
  anStarLt (anStarConst 0) (anStarVar 0) ⟹
    ((anStarLt (anStarConst 0) (anStarVar 1) ⟹
      (anStarLt (anStarConst 0) (anStarVar 2) ⊓ inner.all).ex).all)

private lemma realize_rpowDerivBody {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    [M ⊨ (realExpansionTheory anStarFamily).universalConsequences] (q : ℚ) :
    Sentence.Realize (M := M) (anStarCloseAll (rpowDerivBody q)) ↔
      ∀ y : M, 0 < y → HasDerivAtM (fun t ↦ rpowM anStarFamily anStarFamily_root_mem t q)
        (dmmEmbed anStarFamily M (q : ℝ) *
          rpowM anStarFamily anStarFamily_root_mem y (q - 1)) y := by
  rw [realize_anStarCloseAll]
  constructor
  · intro h y hy ε hε
    have h1 := h Fin.elim0 ![y]
    simp only [rpowDerivBody, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      realize_anStarLt, realize_anStarAbsLt, realize_anStarAbsLe, realize_anStarConst,
      realize_anStarVar, realize_anStarSub, realize_anStarMul, realize_rpowTerm,
      realEmbed_zero] at h1
    obtain ⟨δ, hδ, hδt⟩ := h1 hy ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    exact (abs_le_mul_abs_sub_iff hε.le).mpr (hδt t ht)
  · intro h a ys
    simp only [rpowDerivBody, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      realize_anStarLt, realize_anStarAbsLt, realize_anStarAbsLe, realize_anStarConst,
      realize_anStarVar, realize_anStarSub, realize_anStarMul, realize_rpowTerm,
      realEmbed_zero]
    intro hy ε hε
    obtain ⟨δ, hδ, hδt⟩ := h (ys 0) hy ε hε
    exact ⟨δ, hδ, fun t ht ↦ (abs_le_mul_abs_sub_iff hε.le).mp (hδt t ht)⟩

/-- Derivative of `rpowM anStarFamily anStarFamily_root_mem · q` at any positive element of any
ordered-field model of `realExpansionTheory anStarFamily`. -/
theorem hasDerivAtM_rpowM {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    {x : M} (hx : 0 < x) (q : ℚ) :
    HasDerivAtM (fun t ↦ rpowM anStarFamily anStarFamily_root_mem t q)
      (dmmEmbed anStarFamily M (q : ℝ) *
        rpowM anStarFamily anStarFamily_root_mem x (q - 1)) x := by
  have hσℝ : Sentence.Realize (M := ℝ) (anStarCloseAll (rpowDerivBody q)) := by
    rw [realize_rpowDerivBody]
    intro y hy
    rw [hasDerivAtM_real_iff]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ (q : ℝ)) ((q : ℝ) * y ^ ((q : ℝ) - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    have hcongr : (fun t : ℝ ↦ rpowM anStarFamily anStarFamily_root_mem t q) =ᶠ[𝓝 y]
        (fun t : ℝ ↦ t ^ (q : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      exact rpowM_real_eq anStarFamily_root_mem ht q
    have hval : dmmEmbed anStarFamily ℝ (q : ℝ) *
        rpowM anStarFamily anStarFamily_root_mem y (q - 1) = (q : ℝ) * y ^ ((q : ℝ) - 1) := by
      rw [realEmbed_def, rpowM_real_eq anStarFamily_root_mem hy (q - 1)]
      simp only [Rat.cast_sub, Rat.cast_one]
      rfl
    rw [hval]
    exact hd.congr_of_eventuallyEq hcongr
  have huc : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_universalConsequences_of_realExpansionTheory
  exact (@realize_rpowDerivBody M _ _ _ _ _ _ huc q).mp (realize_of_sentence_real hσℝ) x hx

end Real
