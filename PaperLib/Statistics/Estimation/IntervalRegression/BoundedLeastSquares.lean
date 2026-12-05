module

public import PaperLib.Statistics.Estimation.IntervalRegression.BandLoss
public import Mathlib.Analysis.Convex.Function

import Mathlib.Tactic.Positivity

/-!
# Bounded Least-Squares Interval Regression and Two-Stage $\ell_1$ Recourse

Affine interval predictors, the bounded least-squares estimation (BLSE) objective, its convex
quadratic epigraph reformulation, convex closure of feasible predictors and objectives, boundary
regimes ($\beta = 1$ and $\beta = 0$), and finite-support two-stage $\ell_1$-epigraph recourse in
`PaperLib.Statistics`.

## Main declarations

- `PaperLib.Statistics.affinePredictor`, `PaperLib.Statistics.affinePredictor_band_convex_comb`,
  `PaperLib.Statistics.affinePredictor_nonneg_convex_comb`,
  `PaperLib.Statistics.affinePredictor_nonpos_convex_comb`: affine predictors and feasible convex
  closure of band and slope-sign constraints.
- `PaperLib.Statistics.bandWidthSum`, `PaperLib.Statistics.bandSqExceedance`,
  `PaperLib.Statistics.blseObjective`, `PaperLib.Statistics.blseEpigraphObjective`,
  `PaperLib.Statistics.blseObjective_le_blseEpigraphObjective`,
  `PaperLib.Statistics.blseEpigraphObjective_eq_blseObjective`,
  `PaperLib.Statistics.isLeast_blseEpigraphObjective`,
  `PaperLib.Statistics.blseObjective_convex_comb`,
  `PaperLib.Statistics.convexOn_blseObjective`: BLSE objectives, convexity, and epigraph
  attainment.
- `PaperLib.Statistics.blseObjective_one_sup'_inf'_eq_zero`,
  `PaperLib.Statistics.blseObjective_zero_self`,
  `PaperLib.Statistics.exists_finTwo_blseObjective_zero_pos_rmse`: $\beta = 1$ wide-band
  feasibility and $\beta = 0$ band-collapse degeneracy.
- `PaperLib.Statistics.sum_mul_abs_le_epigraph`,
  `PaperLib.Statistics.isLeast_twoStageRecourse_epigraph`: finite-support two-stage $\ell_1$
  recourse.
-/

public section

namespace PaperLib.Statistics

/-! ### Affine Predictors and Feasible Convex Closure -/

section AffinePredictor
variable {ι : Type*} [Fintype ι]

/-- Affine interval-regression predictor $x \mapsto \sum_{i \in \iota} a_i x_i + b_0$. -/
def affinePredictor (a : ι → ℝ) (b₀ : ℝ) (x : ι → ℝ) : ℝ := (∑ i, a i * x i) + b₀

lemma affinePredictor_def (a : ι → ℝ) (b₀ : ℝ) :
    affinePredictor a b₀ = fun x ↦ (∑ i, a i * x i) + b₀ := by rfl

@[simp, grind =] lemma affinePredictor_apply (a : ι → ℝ) (b₀ : ℝ) (x : ι → ℝ) :
    affinePredictor a b₀ x = (∑ i, a i * x i) + b₀ := by rfl

lemma affinePredictor_zero (x : ι → ℝ) : affinePredictor (0 : ι → ℝ) 0 x = 0 := by simp

lemma affinePredictor_const (b₀ : ℝ) (x : ι → ℝ) : affinePredictor (0 : ι → ℝ) b₀ x = b₀ := by simp

/-- Linearity of `affinePredictor` with respect to its parameter pair $(a, b_0)$. -/
theorem affinePredictor_linear_comb (c₁ c₂ : ℝ) (a₁ a₂ : ι → ℝ) (b₁ b₂ : ℝ) (x : ι → ℝ) :
    affinePredictor (fun i ↦ c₁ * a₁ i + c₂ * a₂ i) (c₁ * b₁ + c₂ * b₂) x =
      c₁ * affinePredictor a₁ b₁ x + c₂ * affinePredictor a₂ b₂ x := by
  simp only [affinePredictor_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  ring

/-- Affine combination of predictor parameters yields the affine combination of evaluations. -/
theorem affinePredictor_convex_comb (t : ℝ) (a₁ a₂ : ι → ℝ) (b₁ b₂ : ℝ) (x : ι → ℝ) :
    affinePredictor (fun i ↦ (1 - t) * a₁ i + t * a₂ i) ((1 - t) * b₁ + t * b₂) x =
      (1 - t) * affinePredictor a₁ b₁ x + t * affinePredictor a₂ b₂ x :=
  affinePredictor_linear_comb (1 - t) t a₁ a₂ b₁ b₂ x

/-- Affine combination of feature vectors yields the affine combination of predictions. -/
theorem affinePredictor_convex_comb_input (t : ℝ) (a : ι → ℝ) (b₀ : ℝ) (x₁ x₂ : ι → ℝ) :
    affinePredictor a b₀ (fun i ↦ (1 - t) * x₁ i + t * x₂ i) =
      (1 - t) * affinePredictor a b₀ x₁ + t * affinePredictor a b₀ x₂ := by
  simp only [affinePredictor_apply, mul_add, Finset.sum_add_distrib]
  have hsum : ∀ (c : ℝ) (x : ι → ℝ), (∑ i, a i * (c * x i)) = c * ∑ i, a i * x i := fun c x ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum (1 - t) x₁, hsum t x₂]; ring

/-- Convex combinations ($t \in [0, 1]$) preserve band feasibility $l \le u$ on $X$. -/
theorem affinePredictor_band_convex_comb {X : Set (ι → ℝ)} {aU₁ aU₂ aL₁ aL₂ : ι → ℝ}
    {bU₁ bU₂ bL₁ bL₂ t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₁ : ∀ x ∈ X, affinePredictor aL₁ bL₁ x ≤ affinePredictor aU₁ bU₁ x)
    (h₂ : ∀ x ∈ X, affinePredictor aL₂ bL₂ x ≤ affinePredictor aU₂ bU₂ x) :
    ∀ x ∈ X,
      affinePredictor (fun i ↦ (1 - t) * aL₁ i + t * aL₂ i) ((1 - t) * bL₁ + t * bL₂) x ≤
        affinePredictor (fun i ↦ (1 - t) * aU₁ i + t * aU₂ i) ((1 - t) * bU₁ + t * bU₂) x := by
  intro x hx; rw [affinePredictor_convex_comb, affinePredictor_convex_comb]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ x hx) (sub_nonneg.mpr ht₁))
    (mul_le_mul_of_nonneg_left (h₂ x hx) ht₀)

/-- Convex combinations ($t \in [0, 1]$) preserve band feasibility $l \le u$ and slope
nonnegativity $a \ge 0$. -/
theorem affinePredictor_nonneg_convex_comb {X : Set (ι → ℝ)} {aU₁ aU₂ aL₁ aL₂ : ι → ℝ}
    {bU₁ bU₂ bL₁ bL₂ t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (haU₁ : ∀ i, 0 ≤ aU₁ i) (haU₂ : ∀ i, 0 ≤ aU₂ i)
    (haL₁ : ∀ i, 0 ≤ aL₁ i) (haL₂ : ∀ i, 0 ≤ aL₂ i)
    (h₁ : ∀ x ∈ X, affinePredictor aL₁ bL₁ x ≤ affinePredictor aU₁ bU₁ x)
    (h₂ : ∀ x ∈ X, affinePredictor aL₂ bL₂ x ≤ affinePredictor aU₂ bU₂ x) :
    (∀ i, 0 ≤ (1 - t) * aU₁ i + t * aU₂ i) ∧ (∀ i, 0 ≤ (1 - t) * aL₁ i + t * aL₂ i) ∧
    (∀ x ∈ X,
      affinePredictor (fun i ↦ (1 - t) * aL₁ i + t * aL₂ i) ((1 - t) * bL₁ + t * bL₂) x ≤
        affinePredictor (fun i ↦ (1 - t) * aU₁ i + t * aU₂ i) ((1 - t) * bU₁ + t * bU₂) x) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  exact ⟨fun i ↦ by positivity [haU₁ i, haU₂ i], fun i ↦ by positivity [haL₁ i, haL₂ i],
    affinePredictor_band_convex_comb ht₀ ht₁ h₁ h₂⟩

/-- Convex combinations ($t \in [0, 1]$) preserve band feasibility $l \le u$ and slope
nonpositivity $a \le 0$. -/
theorem affinePredictor_nonpos_convex_comb {X : Set (ι → ℝ)} {aU₁ aU₂ aL₁ aL₂ : ι → ℝ}
    {bU₁ bU₂ bL₁ bL₂ t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (haU₁ : ∀ i, aU₁ i ≤ 0) (haU₂ : ∀ i, aU₂ i ≤ 0)
    (haL₁ : ∀ i, aL₁ i ≤ 0) (haL₂ : ∀ i, aL₂ i ≤ 0)
    (h₁ : ∀ x ∈ X, affinePredictor aL₁ bL₁ x ≤ affinePredictor aU₁ bU₁ x)
    (h₂ : ∀ x ∈ X, affinePredictor aL₂ bL₂ x ≤ affinePredictor aU₂ bU₂ x) :
    (∀ i, (1 - t) * aU₁ i + t * aU₂ i ≤ 0) ∧ (∀ i, (1 - t) * aL₁ i + t * aL₂ i ≤ 0) ∧
    (∀ x ∈ X,
      affinePredictor (fun i ↦ (1 - t) * aL₁ i + t * aL₂ i) ((1 - t) * bL₁ + t * bL₂) x ≤
        affinePredictor (fun i ↦ (1 - t) * aU₁ i + t * aU₂ i) ((1 - t) * bU₁ + t * bU₂) x) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  exact ⟨fun i ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos h1t (haU₁ i))
    (mul_nonpos_of_nonneg_of_nonpos ht₀ (haU₂ i)),
    fun i ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos h1t (haL₁ i))
      (mul_nonpos_of_nonneg_of_nonpos ht₀ (haL₂ i)),
    affinePredictor_band_convex_comb ht₀ ht₁ h₁ h₂⟩
end AffinePredictor

/-! ### BLSE Objective, Epigraph Formulation, and Convexity -/

section BLSEObjectives
variable {κ : Type*}

/-- Sum of interval band widths $\sum_{k \in s} (u_k - l_k)$ over a finite sample $s$. -/
def bandWidthSum (s : Finset κ) (u l : κ → ℝ) : ℝ := ∑ k ∈ s, (u k - l k)

lemma bandWidthSum_def (s : Finset κ) (u : κ → ℝ) :
    bandWidthSum s u = fun l ↦ ∑ k ∈ s, (u k - l k) := by rfl

@[simp, grind =] lemma bandWidthSum_apply (s : Finset κ) (u l : κ → ℝ) :
    bandWidthSum s u l = ∑ k ∈ s, (u k - l k) := by rfl

lemma bandWidthSum_empty (u l : κ → ℝ) : bandWidthSum ∅ u l = 0 := by simp

lemma bandWidthSum_self (s : Finset κ) (u : κ → ℝ) : bandWidthSum s u u = 0 := by simp

/-- Band width sum is nonnegative whenever $l_k \le u_k$ on $s$. -/
theorem bandWidthSum_nonneg {s : Finset κ} {u l : κ → ℝ} (hlu : ∀ k ∈ s, l k ≤ u k) :
    0 ≤ bandWidthSum s u l := Finset.sum_nonneg fun k hk ↦ sub_nonneg.mpr (hlu k hk)

/-- Band width sum is monotone nondecreasing under band widening ($u \le u'$, $l' \le l$ on $s$). -/
theorem bandWidthSum_le_of_le {s : Finset κ} {u u' l l' : κ → ℝ}
    (hu : ∀ k ∈ s, u k ≤ u' k) (hl : ∀ k ∈ s, l' k ≤ l k) :
    bandWidthSum s u l ≤ bandWidthSum s u' l' :=
  Finset.sum_le_sum fun k hk ↦ sub_le_sub (hu k hk) (hl k hk)

/-- Band width sum preserves arbitrary affine combinations in $(u, l)$. -/
theorem bandWidthSum_affine_comb (s : Finset κ) (t : ℝ) (u₁ u₂ l₁ l₂ : κ → ℝ) :
    bandWidthSum s (fun k ↦ (1 - t) * u₁ k + t * u₂ k) (fun k ↦ (1 - t) * l₁ k + t * l₂ k) =
      (1 - t) * bandWidthSum s u₁ l₁ + t * bandWidthSum s u₂ l₂ := by
  simp only [bandWidthSum_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Sum of squared band exceedances $\sum_{k \in s} e_{\mathrm{band}}(y_k; u_k, l_k)^2$. -/
def bandSqExceedance (s : Finset κ) (y u l : κ → ℝ) : ℝ :=
  ∑ k ∈ s, (bandExceedance (y k) (u k) (l k)) ^ 2

lemma bandSqExceedance_def (s : Finset κ) (y u : κ → ℝ) :
    bandSqExceedance s y u = fun l ↦ ∑ k ∈ s, (bandExceedance (y k) (u k) (l k)) ^ 2 := by rfl

@[simp, grind =] lemma bandSqExceedance_apply (s : Finset κ) (y u l : κ → ℝ) :
    bandSqExceedance s y u l = ∑ k ∈ s, (bandExceedance (y k) (u k) (l k)) ^ 2 := by rfl

lemma bandSqExceedance_empty (y u l : κ → ℝ) : bandSqExceedance ∅ y u l = 0 := by simp

lemma bandSqExceedance_nonneg (s : Finset κ) (y u l : κ → ℝ) : 0 ≤ bandSqExceedance s y u l :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma bandSqExceedance_self (s : Finset κ) (y : κ → ℝ) : bandSqExceedance s y y y = 0 := by simp

/-- Squared band exceedance vanishes on $s$ iff $l_k \le y_k \le u_k$ for all $k \in s$. -/
theorem bandSqExceedance_eq_zero_iff {s : Finset κ} {y u l : κ → ℝ} :
    bandSqExceedance s y u l = 0 ↔ ∀ k ∈ s, l k ≤ y k ∧ y k ≤ u k := by
  rw [bandSqExceedance_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact forall₂_congr fun k _ ↦ by rw [sq_eq_zero_iff, bandExceedance_eq_zero_iff]

/-- Squared band exceedance is monotone nonincreasing under band widening. -/
theorem bandSqExceedance_le_of_le {s : Finset κ} {y u u' l l' : κ → ℝ}
    (hu : ∀ k ∈ s, u k ≤ u' k) (hl : ∀ k ∈ s, l' k ≤ l k) :
    bandSqExceedance s y u' l' ≤ bandSqExceedance s y u l :=
  Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (bandExceedance_nonneg _ _ _)
    (bandExceedance_le_of_le (hu k hk) (hl k hk)) 2

/-- Squared band exceedance is jointly convex in $(u, l)$. -/
theorem bandSqExceedance_convex_comb (s : Finset κ) (y u₁ u₂ l₁ l₂ : κ → ℝ) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    bandSqExceedance s y (fun k ↦ (1 - t) * u₁ k + t * u₂ k)
      (fun k ↦ (1 - t) * l₁ k + t * l₂ k) ≤
        (1 - t) * bandSqExceedance s y u₁ l₁ + t * bandSqExceedance s y u₂ l₂ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  simp only [bandSqExceedance_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq1 := pow_le_pow_left₀ (bandExceedance_nonneg _ _ _)
    (bandExceedance_convex_comb (y := y k) (u₁ := u₁ k) (u₂ := u₂ k)
      (l₁ := l₁ k) (l₂ := l₂ k) ht₀ ht₁) 2
  have hsq2 : ((1 - t) * bandExceedance (y k) (u₁ k) (l₁ k) +
        t * bandExceedance (y k) (u₂ k) (l₂ k)) ^ 2 ≤
      (1 - t) * (bandExceedance (y k) (u₁ k) (l₁ k)) ^ 2 +
        t * (bandExceedance (y k) (u₂ k) (l₂ k)) ^ 2 := by
    nlinarith [sq_nonneg (bandExceedance (y k) (u₁ k) (l₁ k) - bandExceedance (y k) (u₂ k) (l₂ k)),
      mul_nonneg h1t ht₀]
  exact hsq1.trans hsq2

/-- Bounded least-squares interval regression objective
$\mathcal{L}_{\beta, s}(y; u, l) = \beta\,Q_s(y; u, l) + (1 - \beta)\,W_s(u, l)$. -/
def blseObjective (β : ℝ) (s : Finset κ) (y u l : κ → ℝ) : ℝ :=
  β * bandSqExceedance s y u l + (1 - β) * bandWidthSum s u l

lemma blseObjective_def (β : ℝ) (s : Finset κ) (y u : κ → ℝ) :
    blseObjective β s y u = fun l ↦
      β * bandSqExceedance s y u l + (1 - β) * bandWidthSum s u l := by rfl

@[simp, grind =] lemma blseObjective_apply (β : ℝ) (s : Finset κ) (y u l : κ → ℝ) :
    blseObjective β s y u l = β * bandSqExceedance s y u l + (1 - β) * bandWidthSum s u l := by rfl

lemma blseObjective_empty (β : ℝ) (y u l : κ → ℝ) : blseObjective β ∅ y u l = 0 := by simp

/-- For $\beta \in [0, 1]$ and $l_k \le u_k$ on $s$, `blseObjective` is nonnegative. -/
theorem blseObjective_nonneg {β : ℝ} {s : Finset κ} {y u l : κ → ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hlu : ∀ k ∈ s, l k ≤ u k) : 0 ≤ blseObjective β s y u l :=
  add_nonneg (mul_nonneg hβ₀ (bandSqExceedance_nonneg s y u l))
    (mul_nonneg (sub_nonneg.mpr hβ₁) (bandWidthSum_nonneg hlu))

/-- For $\beta \ge 0$ (in particular $\beta \in [0, 1]$), `blseObjective` is jointly convex
in $(u, l)$. -/
theorem blseObjective_convex_comb {β : ℝ} (hβ : 0 ≤ β) (s : Finset κ) (y u₁ u₂ l₁ l₂ : κ → ℝ)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    blseObjective β s y (fun k ↦ (1 - t) * u₁ k + t * u₂ k)
      (fun k ↦ (1 - t) * l₁ k + t * l₂ k) ≤
        (1 - t) * blseObjective β s y u₁ l₁ + t * blseObjective β s y u₂ l₂ := by
  simp only [blseObjective_apply]; rw [bandWidthSum_affine_comb]
  have hsq := mul_le_mul_of_nonneg_left (bandSqExceedance_convex_comb s y u₁ u₂ l₁ l₂ ht₀ ht₁) hβ
  linarith

/-- `bandWidthSum` is convex on $(\kappa \to \mathbb{R}) \times (\kappa \to \mathbb{R})$. -/
theorem convexOn_bandWidthSum (s : Finset κ) :
    ConvexOn ℝ Set.univ (fun p : (κ → ℝ) × (κ → ℝ) ↦ bandWidthSum s p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b _ hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  exact (bandWidthSum_affine_comb s b p.1 q.1 p.2 q.2).le

/-- `bandSqExceedance` is convex on $(\kappa \to \mathbb{R}) \times (\kappa \to \mathbb{R})$. -/
theorem convexOn_bandSqExceedance (s : Finset κ) (y : κ → ℝ) :
    ConvexOn ℝ Set.univ (fun p : (κ → ℝ) × (κ → ℝ) ↦ bandSqExceedance s y p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  exact bandSqExceedance_convex_comb s y p.1 q.1 p.2 q.2 hb (by linarith)

/-- For $\beta \ge 0$, `blseObjective` is convex on
$(\kappa \to \mathbb{R}) \times (\kappa \to \mathbb{R})$. -/
theorem convexOn_blseObjective {β : ℝ} (hβ : 0 ≤ β) (s : Finset κ) (y : κ → ℝ) :
    ConvexOn ℝ Set.univ (fun p : (κ → ℝ) × (κ → ℝ) ↦ blseObjective β s y p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  exact blseObjective_convex_comb hβ s y p.1 q.1 p.2 q.2 hb (by linarith)

/-- Epigraph reformulation of the BLSE objective using slack variables `jU jL : κ → ℝ`. -/
def blseEpigraphObjective (β : ℝ) (s : Finset κ) (u l jU jL : κ → ℝ) : ℝ :=
  β * (∑ k ∈ s, (jU k + jL k) ^ 2) + (1 - β) * (∑ k ∈ s, (u k - l k))

lemma blseEpigraphObjective_def (β : ℝ) (s : Finset κ) (u l jU : κ → ℝ) :
    blseEpigraphObjective β s u l jU = fun jL ↦
      β * (∑ k ∈ s, (jU k + jL k) ^ 2) + (1 - β) * (∑ k ∈ s, (u k - l k)) := by rfl

@[simp, grind =] lemma blseEpigraphObjective_apply (β : ℝ) (s : Finset κ) (u l jU jL : κ → ℝ) :
    blseEpigraphObjective β s u l jU jL =
      β * (∑ k ∈ s, (jU k + jL k) ^ 2) + (1 - β) * (∑ k ∈ s, (u k - l k)) := by rfl

lemma blseEpigraphObjective_empty (β : ℝ) (u l jU jL : κ → ℝ) :
    blseEpigraphObjective β ∅ u l jU jL = 0 := by simp

/-- Canonical band exceedances satisfy all BLSE epigraph slack inequalities pointwise. -/
theorem bandExceedance_epigraph_feasible (y u l : κ → ℝ) (k : κ) :
    0 ≤ bandUpperExceedance (y k) (u k) ∧ 0 ≤ bandLowerExceedance (y k) (l k) ∧
      y k - u k ≤ bandUpperExceedance (y k) (u k) ∧
        l k - y k ≤ bandLowerExceedance (y k) (l k) :=
  ⟨bandUpperExceedance_nonneg _ _, bandLowerExceedance_nonneg _ _,
    sub_le_bandUpperExceedance _ _, sub_le_bandLowerExceedance _ _⟩

/-- For $\beta \ge 0$, every epigraph-feasible slack pair $(j_U, j_L)$ bounds `blseObjective`
from above. -/
theorem blseObjective_le_blseEpigraphObjective {β : ℝ} {s : Finset κ} {y u l jU jL : κ → ℝ}
    (hβ : 0 ≤ β)
    (hfeas : ∀ k ∈ s, 0 ≤ jU k ∧ 0 ≤ jL k ∧ y k - u k ≤ jU k ∧ l k - y k ≤ jL k) :
    blseObjective β s y u l ≤ blseEpigraphObjective β s u l jU jL := by
  rw [blseObjective_apply, bandSqExceedance_apply, bandWidthSum_apply, blseEpigraphObjective_apply]
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hβ) le_rfl
  rcases hfeas k hk with ⟨hjU₀, hjL₀, hjU, hjL⟩
  exact pow_le_pow_left₀ (bandExceedance_nonneg _ _ _)
    (epigraph_bandExceedance_le hjU₀ hjL₀ hjU hjL) 2

/-- Exact attainment of the BLSE objective by canonical upper and lower band exceedances. -/
theorem blseEpigraphObjective_eq_blseObjective (β : ℝ) (s : Finset κ) (y u l : κ → ℝ) :
    blseEpigraphObjective β s u l (fun k ↦ bandUpperExceedance (y k) (u k))
      (fun k ↦ bandLowerExceedance (y k) (l k)) = blseObjective β s y u l := by
  simp only [blseEpigraphObjective_apply, blseObjective_apply, bandSqExceedance_apply,
    bandWidthSum_apply, bandExceedance_apply]

/-- `blseObjective` is the exact minimum (`IsLeast`) of `blseEpigraphObjective` over feasible
slack pairs $(j_U, j_L)$ when $\beta \ge 0$. -/
theorem isLeast_blseEpigraphObjective {β : ℝ} (hβ : 0 ≤ β) (s : Finset κ) (y u l : κ → ℝ) :
    IsLeast
      {c : ℝ | ∃ jU jL : κ → ℝ,
        (∀ k ∈ s, 0 ≤ jU k ∧ 0 ≤ jL k ∧ y k - u k ≤ jU k ∧ l k - y k ≤ jL k) ∧
          blseEpigraphObjective β s u l jU jL = c}
      (blseObjective β s y u l) :=
  ⟨⟨_, _, fun k _ ↦ bandExceedance_epigraph_feasible y u l k,
    blseEpigraphObjective_eq_blseObjective β s y u l⟩,
    fun _ ⟨_, _, hfeas, h⟩ ↦ h ▸ blseObjective_le_blseEpigraphObjective hβ hfeas⟩

/-- For $\beta > 0$ and epigraph-feasible slacks $(j_U, j_L)$, equality in the BLSE epigraph
bound holds iff $(j_U, j_L)$ agrees with the canonical band exceedances on $s$. -/
theorem blseObjective_eq_blseEpigraphObjective_iff {β : ℝ} {s : Finset κ} {y u l jU jL : κ → ℝ}
    (hβ : 0 < β)
    (hfeas : ∀ k ∈ s, 0 ≤ jU k ∧ 0 ≤ jL k ∧ y k - u k ≤ jU k ∧ l k - y k ≤ jL k) :
    blseObjective β s y u l = blseEpigraphObjective β s u l jU jL ↔
      ∀ k ∈ s, jU k = bandUpperExceedance (y k) (u k) ∧ jL k = bandLowerExceedance (y k) (l k) := by
  refine ⟨fun heq k hk ↦ ?_, fun hval ↦ ?_⟩
  · have hle : ∀ j ∈ s, (bandExceedance (y j) (u j) (l j)) ^ 2 ≤ (jU j + jL j) ^ 2 :=
      fun j hj ↦ by
        rcases hfeas j hj with ⟨hjU₀, hjL₀, hjU, hjL⟩
        exact pow_le_pow_left₀ (bandExceedance_nonneg _ _ _)
          (epigraph_bandExceedance_le hjU₀ hjL₀ hjU hjL) 2
    have hsum_eq : ∑ j ∈ s, (bandExceedance (y j) (u j) (l j)) ^ 2 =
        ∑ j ∈ s, (jU j + jL j) ^ 2 := by
      rw [blseObjective_apply, bandSqExceedance_apply, bandWidthSum_apply,
        blseEpigraphObjective_apply] at heq
      exact mul_left_cancel₀ hβ.ne' (by linarith)
    have hk_sq : (bandExceedance (y k) (u k) (l k)) ^ 2 = (jU k + jL k) ^ 2 := by
      have hdiff : ∑ j ∈ s, ((jU j + jL j) ^ 2 - (bandExceedance (y j) (u j) (l j)) ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      rw [Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ sub_nonneg.mpr (hle j hj)] at hdiff
      exact (sub_eq_zero.mp (hdiff k hk)).symm
    rcases hfeas k hk with ⟨hjU₀, hjL₀, hjU, hjL⟩
    have hsum_lin : bandExceedance (y k) (u k) (l k) = jU k + jL k := by
      nlinarith [bandExceedance_nonneg (y k) (u k) (l k),
        epigraph_bandExceedance_le hjU₀ hjL₀ hjU hjL]
    have hU : bandUpperExceedance (y k) (u k) ≤ jU k := by
      rw [bandUpperExceedance_apply]; exact max_le hjU hjU₀
    have hL : bandLowerExceedance (y k) (l k) ≤ jL k := by
      rw [bandLowerExceedance_apply]; exact max_le hjL hjL₀
    rw [bandExceedance_apply] at hsum_lin
    exact ⟨by linarith, by linarith⟩
  · rw [← blseEpigraphObjective_eq_blseObjective β s y u l]
    simp only [blseEpigraphObjective_apply]
    congr 2; exact Finset.sum_congr rfl fun k hk ↦ by rw [(hval k hk).1, (hval k hk).2]
end BLSEObjectives

/-! ### Boundary Regimes ($\beta = 1$ and $\beta = 0$) -/

section BoundaryRegimes
variable {κ : Type*}

/-- Wide-band $\beta = 1$ zero-objective feasibility: on any nonempty finite sample $s$, constant
bounds `s.sup' hs y` and `s.inf' hs y` yield zero band exceedance, zero strict out-of-band rate,
and zero `blseObjective 1`. -/
theorem blseObjective_one_sup'_inf'_eq_zero {s : Finset κ} (hs : s.Nonempty) (y : κ → ℝ) :
    (∀ k ∈ s, s.inf' hs y ≤ s.sup' hs y ∧
      bandExceedance (y k) (s.sup' hs y) (s.inf' hs y) = 0) ∧
    strictOutOfBandRate s y (fun _ ↦ s.sup' hs y) (fun _ ↦ s.inf' hs y) = 0 ∧
    blseObjective 1 s y (fun _ ↦ s.sup' hs y) (fun _ ↦ s.inf' hs y) = 0 := by
  have hmem : ∀ k ∈ s, s.inf' hs y ≤ y k ∧ y k ≤ s.sup' hs y := fun k hk ↦
    ⟨Finset.inf'_le y hk, Finset.le_sup' y hk⟩
  refine ⟨fun k hk ↦ ⟨(hmem k hk).1.trans (hmem k hk).2,
    bandExceedance_of_le_of_le (hmem k hk).1 (hmem k hk).2⟩,
    strictOutOfBandRate_eq_zero_of_le hmem, ?_⟩
  have hsq : bandSqExceedance s y (fun _ ↦ s.sup' hs y) (fun _ ↦ s.inf' hs y) = 0 :=
    bandSqExceedance_eq_zero_iff.mpr hmem
  rw [blseObjective_apply, hsq, sub_self, mul_zero, zero_mul, add_zero]

/-- Constant-slope affine predictors realize the wide-band $\beta = 1$ zero-objective solution on
any nonempty finite sample $s$. -/
theorem blseObjective_one_affinePredictor_sup'_inf'_eq_zero {ι : Type*} [Fintype ι]
    {s : Finset κ} (hs : s.Nonempty) (x : κ → ι → ℝ) (y : κ → ℝ) :
    strictOutOfBandRate s y (fun k ↦ affinePredictor (0 : ι → ℝ) (s.sup' hs y) (x k))
      (fun k ↦ affinePredictor (0 : ι → ℝ) (s.inf' hs y) (x k)) = 0 ∧
    blseObjective 1 s y (fun k ↦ affinePredictor (0 : ι → ℝ) (s.sup' hs y) (x k))
      (fun k ↦ affinePredictor (0 : ι → ℝ) (s.inf' hs y) (x k)) = 0 := by
  simpa only [affinePredictor_const] using
    ⟨(blseObjective_one_sup'_inf'_eq_zero hs y).2.1,
      (blseObjective_one_sup'_inf'_eq_zero hs y).2.2⟩

/-- At $\beta = 0$, the BLSE objective collapses to `bandWidthSum s u l`. -/
theorem blseObjective_zero (s : Finset κ) (y u l : κ → ℝ) :
    blseObjective 0 s y u l = bandWidthSum s u l := by simp

/-- At $\beta = 0$, any valid band ($l_k \le u_k$ on $s$) has nonnegative BLSE objective. -/
theorem blseObjective_zero_nonneg {s : Finset κ} {y u l : κ → ℝ} (hlu : ∀ k ∈ s, l k ≤ u k) :
    0 ≤ blseObjective 0 s y u l := blseObjective_zero s y u l ▸ bandWidthSum_nonneg hlu

/-- At $\beta = 0$, any collapsed band $u = l$ achieves `blseObjective 0 s y u u = 0`. -/
theorem blseObjective_zero_self (s : Finset κ) (y u : κ → ℝ) :
    blseObjective 0 s y u u = 0 := by simp

/-- Explicit $\beta = 0$ degeneracy witness on `Fin 2`: a collapsed band $u = l$ achieves
`blseObjective 0 s y u u = 0` while exceedance RMSE and point-residual RMSE remain positive. -/
theorem exists_finTwo_blseObjective_zero_pos_rmse :
    ∃ (s : Finset (Fin 2)) (y u : Fin 2 → ℝ), s.Nonempty ∧
      blseObjective 0 s y u u = 0 ∧
      0 < sampleRMSE s (fun k ↦ bandExceedance (y k) (u k) (u k)) ∧
      0 < sampleRMSE s (fun k ↦ y k - u k) :=
  ⟨Finset.univ, fun _ ↦ 1, fun _ ↦ 0, Finset.univ_nonempty,
    blseObjective_zero_self Finset.univ _ _,
    sampleRMSE_pos_of_ne_zero (Finset.mem_univ (0 : Fin 2)) (by simp),
    sampleRMSE_pos_of_ne_zero (Finset.mem_univ (0 : Fin 2)) (by norm_num)⟩
end BoundaryRegimes

/-! ### Finite-Support Two-Stage $\ell_1$-Epigraph Recourse -/

section TwoStageRecourse
variable {Ω : Type*}

/-- Finite-support two-stage $\ell_1$-epigraph recourse lower bound: for $\pi_\omega \ge 0$,
$v \ge 0$, and $r_\omega \le z_\omega$, $-r_\omega \le z_\omega$ on $s$, the weighted $\ell_1$ cost
is at most the epigraph cost. -/
theorem sum_mul_abs_le_epigraph {s : Finset Ω} {π r z : Ω → ℝ} {v : ℝ}
    (hπ : ∀ ω ∈ s, 0 ≤ π ω) (hv : 0 ≤ v) (hz : ∀ ω ∈ s, r ω ≤ z ω ∧ -r ω ≤ z ω) :
    ∑ ω ∈ s, π ω * (v * |r ω|) ≤ ∑ ω ∈ s, π ω * (v * z ω) := by
  refine Finset.sum_le_sum fun ω hω ↦ ?_
  have hle : |r ω| ≤ z ω := abs_le.mpr ⟨neg_le.mp (hz ω hω).2, (hz ω hω).1⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hv) (hπ ω hω)

/-- Exact attainment (`IsLeast`) of the finite-support two-stage $\ell_1$-epigraph recourse minimum
at $z_\omega = |r_\omega|$. -/
theorem isLeast_twoStageRecourse_epigraph (s : Finset Ω) {π : Ω → ℝ} {v : ℝ} (r : Ω → ℝ)
    (hπ : ∀ ω ∈ s, 0 ≤ π ω) (hv : 0 ≤ v) :
    IsLeast
      {c : ℝ | ∃ z : Ω → ℝ, (∀ ω ∈ s, r ω ≤ z ω ∧ -r ω ≤ z ω) ∧
        ∑ ω ∈ s, π ω * (v * z ω) = c}
      (∑ ω ∈ s, π ω * (v * |r ω|)) :=
  ⟨⟨fun ω ↦ |r ω|, fun _ _ ↦ ⟨le_abs_self _, neg_le_abs _⟩, rfl⟩,
    fun _ ⟨_, hz, h⟩ ↦ h ▸ sum_mul_abs_le_epigraph hπ hv hz⟩

/-- Under strictly positive $\pi_\omega > 0$ ($\omega \in s$) and $v > 0$, equality in the
two-stage $\ell_1$-epigraph recourse bound holds iff $z_\omega = |r_\omega|$ for all
$\omega \in s$. -/
theorem sum_mul_abs_eq_epigraph_iff {s : Finset Ω} {π r z : Ω → ℝ} {v : ℝ}
    (hπ : ∀ ω ∈ s, 0 < π ω) (hv : 0 < v) (hz : ∀ ω ∈ s, r ω ≤ z ω ∧ -r ω ≤ z ω) :
    ∑ ω ∈ s, π ω * (v * |r ω|) = ∑ ω ∈ s, π ω * (v * z ω) ↔ ∀ ω ∈ s, z ω = |r ω| := by
  refine ⟨fun heq ω hω ↦ ?_, fun hval ↦ Finset.sum_congr rfl fun ω hω ↦ by rw [hval ω hω]⟩
  have hterm : ∀ ω' ∈ s, π ω' * (v * |r ω'|) ≤ π ω' * (v * z ω') := fun ω' hω' ↦
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨neg_le.mp (hz ω' hω').2, (hz ω' hω').1⟩) hv.le)
      (hπ ω' hω').le
  have hdiff : ∑ ω' ∈ s, (π ω' * (v * z ω') - π ω' * (v * |r ω'|)) = 0 := by
    rw [Finset.sum_sub_distrib, ← heq, sub_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun ω' hω' ↦ sub_nonneg.mpr (hterm ω' hω')] at hdiff
  exact mul_left_cancel₀ hv.ne' (mul_left_cancel₀ (hπ ω hω).ne' (sub_eq_zero.mp (hdiff ω hω)))
end TwoStageRecourse

end PaperLib.Statistics
