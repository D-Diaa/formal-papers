module

public import PaperLib.Analysis.Calculus.FuzzyNumber.Metric
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Hukuhara Difference and Hukuhara Differentiability of Fuzzy-Number-Valued Functions

This module develops the Hukuhara difference on `PaperLib.FuzzyNumber` and one-sided Hukuhara
differentiability (`I`- and `II`-differentiability) for fuzzy-number-valued functions
`ℝ → PaperLib.FuzzyNumber`, proved under standard Lean axioms, together with the level-endpoint
differentiation characterization:

1. **Hukuhara difference** (`PaperLib.FuzzyNumber.HasHukuharaDiff`,
   `PaperLib.FuzzyNumber.hukuharaDiff`): defines `HasHukuharaDiff X Y Z` by `X = Y + Z`,
   establishes uniqueness, exact $\alpha$-level endpoint formulas
   `Z.lower α = X.lower α - Y.lower α` and `Z.upper α = X.upper α - Y.upper α`, metric identity
   `dist Z 0 = dist X Y`, specializations to crisp and triangular fuzzy numbers, and
   positive/negative existence witnesses.
2. **Hukuhara differentiability** (`PaperLib.FuzzyNumber.HasHukuharaDerivIDirAt`,
   `PaperLib.FuzzyNumber.HasHukuharaDerivIIDirAt`,
   `PaperLib.FuzzyNumber.HasHukuharaDerivIILeftAt`, `PaperLib.FuzzyNumber.HasHukuharaDerivAt`):
   defines right-sided type-`I`, right-sided type-`II` (Bede–Gal, with signed denominator
   `x - y < 0`), and left-sided type-`II` (Bede–Stefanini) Hukuhara derivatives in the supremum
   Hausdorff metric on `PaperLib.FuzzyNumber`, proves uniqueness, and characterizes the
   $\alpha$-level endpoint derivatives (`(d.lower α, d.upper α)` for right-sided type `I`, and
   `(d.upper α, d.lower α)` for both right-sided and left-sided type `II`).

## Main definitions

- `PaperLib.FuzzyNumber.HasHukuharaDiff`, `PaperLib.FuzzyNumber.hukuharaDiff`: Hukuhara difference
  relation and totalized operator `X ⊖ Y`.
- `PaperLib.FuzzyNumber.HasHukuharaDerivIDirAt`, `PaperLib.FuzzyNumber.HasHukuharaDerivIIDirAt`,
  `PaperLib.FuzzyNumber.HasHukuharaDerivIILeftAt`, `PaperLib.FuzzyNumber.HasHukuharaDerivAt`:
  right-sided type-`I`, right-sided Bede–Gal type-`II`, left-sided Bede–Stefanini type-`II`, and
  combined right-sided Hukuhara differentiability predicates.

## Main results

- `PaperLib.FuzzyNumber.HasHukuharaDiff.unique`, `PaperLib.FuzzyNumber.HasHukuharaDiff.lower_eq`,
  `PaperLib.FuzzyNumber.HasHukuharaDiff.upper_eq`,
  `PaperLib.FuzzyNumber.HasHukuharaDiff.levelSet_eq`,
  `PaperLib.FuzzyNumber.HasHukuharaDiff.dist_eq`, `PaperLib.FuzzyNumber.hasHukuharaDiff_crisp`,
  `PaperLib.FuzzyNumber.hasHukuharaDiff_triangular`.
- `PaperLib.FuzzyNumber.HasHukuharaDerivIDirAt.unique`,
  `PaperLib.FuzzyNumber.HasHukuharaDerivIIDirAt.unique`,
  `PaperLib.FuzzyNumber.HasHukuharaDerivIILeftAt.unique`: uniqueness of one-sided Hukuhara
  derivatives.
- `PaperLib.FuzzyNumber.HasHukuharaDerivIDirAt.hasDerivWithinAt_lower`,
  `PaperLib.FuzzyNumber.HasHukuharaDerivIDirAt.hasDerivWithinAt_upper`,
  `PaperLib.FuzzyNumber.HasHukuharaDerivIIDirAt.hasDerivWithinAt_lower`,
  `PaperLib.FuzzyNumber.HasHukuharaDerivIIDirAt.hasDerivWithinAt_upper`,
  `PaperLib.FuzzyNumber.HasHukuharaDerivIILeftAt.hasDerivWithinAt_lower`,
  `PaperLib.FuzzyNumber.HasHukuharaDerivIILeftAt.hasDerivWithinAt_upper`: level-endpoint
  derivative characterizations.

## References

- M. L. Puri and D. A. Ralescu, *Differentials of fuzzy functions*, J. Math. Anal. Appl. 91 (1983),
  552–558, doi:10.1016/0022-247X(83)90169-5.
- P. Diamond and P. Kloeden, *Metric Spaces of Fuzzy Sets: Theory and Applications*, World
  Scientific, 1994, doi:10.1142/2326.
- B. Bede and S. G. Gal, *Generalizations of the differentiability of fuzzy-number-valued functions
  with applications to fuzzy differential equations*, Fuzzy Sets and Systems 151 (2005), 581–599,
  doi:10.1016/j.fss.2004.08.001.
- L. Stefanini and B. Bede, *Generalized Hukuhara differentiability of interval-valued functions
  and interval differential equations*, Nonlinear Anal. 71 (2009), 1311–1328,
  doi:10.1016/j.na.2008.12.005.
-/

public section

open Filter
open scoped Topology

namespace PaperLib

namespace FuzzyNumber

section HukuharaDifference

/-- `HasHukuharaDiff X Y Z` states that `Z` is the Hukuhara difference `X ⊖ Y`, i.e.,
`X = Y + Z` in `FuzzyNumber`. -/
@[expose] def HasHukuharaDiff (X Y Z : FuzzyNumber) : Prop :=
  X = Y + Z

/-- Definitional unfolding of `FuzzyNumber.HasHukuharaDiff`. -/
lemma hasHukuharaDiff_def (X Y Z : FuzzyNumber) :
    HasHukuharaDiff X Y Z = (X = Y + Z) := rfl

/-- Characterization of `FuzzyNumber.HasHukuharaDiff`. -/
@[simp, grind =]
lemma hasHukuharaDiff_iff {X Y Z : FuzzyNumber} :
    HasHukuharaDiff X Y Z ↔ X = Y + Z := Iff.rfl

/-- Uniqueness of the Hukuhara difference whenever it exists. -/
theorem HasHukuharaDiff.unique {X Y Z₁ Z₂ : FuzzyNumber}
    (h₁ : HasHukuharaDiff X Y Z₁) (h₂ : HasHukuharaDiff X Y Z₂) : Z₁ = Z₂ := by
  refine ext_bounds fun α hα ↦ ?_
  have hlow1 := congrArg (fun W : FuzzyNumber ↦ W.lower α) h₁
  have hlow2 := congrArg (fun W : FuzzyNumber ↦ W.lower α) h₂
  have hup1 := congrArg (fun W : FuzzyNumber ↦ W.upper α) h₁
  have hup2 := congrArg (fun W : FuzzyNumber ↦ W.upper α) h₂
  simp only [lower_add, upper_add, hα] at hlow1 hlow2 hup1 hup2
  exact ⟨by linarith, by linarith⟩

/-- Lower $\alpha$-cut endpoint formula for a Hukuhara difference `X = Y + Z`. -/
theorem HasHukuharaDiff.lower_eq {X Y Z : FuzzyNumber} (h : HasHukuharaDiff X Y Z)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : Z.lower α = X.lower α - Y.lower α := by
  have hlow := congrArg (fun W : FuzzyNumber ↦ W.lower α) h
  simp only [lower_add, hα] at hlow
  linarith

/-- Upper $\alpha$-cut endpoint formula for a Hukuhara difference `X = Y + Z`. -/
theorem HasHukuharaDiff.upper_eq {X Y Z : FuzzyNumber} (h : HasHukuharaDiff X Y Z)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : Z.upper α = X.upper α - Y.upper α := by
  have hup := congrArg (fun W : FuzzyNumber ↦ W.upper α) h
  simp only [upper_add, hα] at hup
  linarith

/-- Level-set interval representation for a Hukuhara difference `X = Y + Z`. -/
theorem HasHukuharaDiff.levelSet_eq {X Y Z : FuzzyNumber} (h : HasHukuharaDiff X Y Z)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Z.levelSet α = Set.Icc (X.lower α - Y.lower α) (X.upper α - Y.upper α) := by
  rw [Z.levelSet_eq_Icc hα.2, h.lower_eq hα, h.upper_eq hα]

/-- `Z` is the Hukuhara difference `(Y + Z) ⊖ Y`. -/
theorem hasHukuharaDiff_add_left (Y Z : FuzzyNumber) : HasHukuharaDiff (Y + Z) Y Z := rfl

/-- `Y` is the Hukuhara difference `(Y + Z) ⊖ Z`. -/
theorem hasHukuharaDiff_add_right (Y Z : FuzzyNumber) : HasHukuharaDiff (Y + Z) Z Y :=
  add_comm Y Z

/-- Every fuzzy number has Hukuhara difference `0` with itself. -/
theorem hasHukuharaDiff_self (X : FuzzyNumber) : HasHukuharaDiff X X 0 :=
  (add_zero X).symm

/-- Subtracting `0` in the Hukuhara sense returns `X`. -/
theorem hasHukuharaDiff_zero (X : FuzzyNumber) : HasHukuharaDiff X 0 X :=
  (zero_add X).symm

/-- For crisp fuzzy numbers, `crisp (r - s)` is the Hukuhara difference `crisp r ⊖ crisp s`. -/
theorem hasHukuharaDiff_crisp (r s : ℝ) :
    HasHukuharaDiff (crisp r) (crisp s) (crisp (r - s)) := by
  rw [hasHukuharaDiff_iff, ← crisp_add, add_sub_cancel]

/-- Existence of Hukuhara difference for two triangular fuzzy numbers when the spreads increase:
`a₂ - a₁ ≤ b₂ - b₁ ≤ c₂ - c₁`. -/
theorem hasHukuharaDiff_triangular (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : b₁ ≤ c₁)
    (h₃ : a₂ ≤ b₂) (h₄ : b₂ ≤ c₂) (ha : a₂ - a₁ ≤ b₂ - b₁) (hc : b₂ - b₁ ≤ c₂ - c₁) :
    HasHukuharaDiff (triangular a₂ b₂ c₂ h₃ h₄) (triangular a₁ b₁ c₁ h₁ h₂)
      (triangular (a₂ - a₁) (b₂ - b₁) (c₂ - c₁) ha hc) := by
  rw [hasHukuharaDiff_iff, triangular_add]
  congr 1 <;> ring

/-- Real scalar multiplication preserves Hukuhara differences across all `c : ℝ`. -/
theorem HasHukuharaDiff.smul {X Y Z : FuzzyNumber} (h : HasHukuharaDiff X Y Z) (c : ℝ) :
    HasHukuharaDiff (c • X) (c • Y) (c • Z) := by
  rw [hasHukuharaDiff_iff, h, smul_add]

/-- The supremum Hausdorff distance from `Z = X ⊖ Y` to `0` equals `dist X Y`. -/
theorem HasHukuharaDiff.dist_eq {X Y Z : FuzzyNumber} (h : HasHukuharaDiff X Y Z) :
    dist Z 0 = dist X Y := by
  rw [dist_def, dist_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  refine ⟨fun ⟨α, hα, heq⟩ ↦ ⟨α, hα, ?_⟩, fun ⟨α, hα, heq⟩ ↦ ⟨α, hα, ?_⟩⟩
  · rw [← heq, levelDist_def, levelDist_def, lower_zero hα, upper_zero hα, sub_zero, sub_zero,
      h.lower_eq hα, h.upper_eq hα]
  · rw [← heq, levelDist_def, levelDist_def, lower_zero hα, upper_zero hα, sub_zero, sub_zero,
      h.lower_eq hα, h.upper_eq hα]

/-- Positive non-vacuity witness for `FuzzyNumber.HasHukuharaDiff`. -/
theorem exists_hasHukuharaDiff : ∃ X Y Z : FuzzyNumber, HasHukuharaDiff X Y Z :=
  ⟨triangular 0 2 4 (by norm_num) (by norm_num),
   triangular 0 1 2 (by norm_num) (by norm_num),
   triangular (0 - 0) (2 - 1) (4 - 2) (by norm_num) (by norm_num),
   hasHukuharaDiff_triangular 0 1 2 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num) (by norm_num)⟩

/-- Negative witness: `crisp 0 ⊖ triangular 0 1 2` does not exist in `FuzzyNumber`. -/
theorem not_hasHukuharaDiff_crisp_triangular :
    ¬ ∃ Z : FuzzyNumber,
      HasHukuharaDiff (crisp 0) (triangular 0 1 2 (by norm_num) (by norm_num)) Z := by
  rintro ⟨Z, hZ⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hlu := Z.lower_le_upper zero_le_one
  rw [hZ.lower_eq h0, hZ.upper_eq h0] at hlu
  norm_num [lower_crisp, upper_crisp, lower_triangular, upper_triangular, h0] at hlu

/-- The Hukuhara difference `X ⊖ Y` in `FuzzyNumber`, returning the unique `Z` with `X = Y + Z`
when it exists and `0` otherwise. -/
noncomputable def hukuharaDiff (X Y : FuzzyNumber) : FuzzyNumber := by
  classical
  exact if h : ∃ Z, HasHukuharaDiff X Y Z then Classical.choose h else 0

/-- Definitional unfolding of `FuzzyNumber.hukuharaDiff`. -/
lemma hukuharaDiff_def (X Y : FuzzyNumber) :
    hukuharaDiff X Y =
      @dite FuzzyNumber (∃ Z, HasHukuharaDiff X Y Z) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by
  classical
  rfl

/-- Whenever `HasHukuharaDiff X Y Z` holds, `hukuharaDiff X Y = Z`. -/
theorem HasHukuharaDiff.hukuharaDiff_eq {X Y Z : FuzzyNumber} (h : HasHukuharaDiff X Y Z) :
    hukuharaDiff X Y = Z := by
  classical
  have hex : ∃ W, HasHukuharaDiff X Y W := ⟨Z, h⟩
  rw [hukuharaDiff_def]
  change (if h' : ∃ W, HasHukuharaDiff X Y W then Classical.choose h' else 0) = Z
  split_ifs
  exact (Classical.choose_spec hex).unique h

/-- Whenever `HasHukuharaDiff X Y Z` holds, `Y + hukuharaDiff X Y = X`. -/
theorem HasHukuharaDiff.add_hukuharaDiff {X Y Z : FuzzyNumber} (h : HasHukuharaDiff X Y Z) :
    Y + hukuharaDiff X Y = X := by
  rw [h.hukuharaDiff_eq, ← h]

/-- Lower $\alpha$-cut endpoint of `hukuharaDiff X Y` when the Hukuhara difference exists. -/
theorem HasHukuharaDiff.lower_hukuharaDiff {X Y Z : FuzzyNumber} (h : HasHukuharaDiff X Y Z)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (hukuharaDiff X Y).lower α = X.lower α - Y.lower α := by
  rw [h.hukuharaDiff_eq, h.lower_eq hα]

/-- Upper $\alpha$-cut endpoint of `hukuharaDiff X Y` when the Hukuhara difference exists. -/
theorem HasHukuharaDiff.upper_hukuharaDiff {X Y Z : FuzzyNumber} (h : HasHukuharaDiff X Y Z)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (hukuharaDiff X Y).upper α = X.upper α - Y.upper α := by
  rw [h.hukuharaDiff_eq, h.upper_eq hα]

@[simp]
lemma hukuharaDiff_add_left (Y Z : FuzzyNumber) : hukuharaDiff (Y + Z) Y = Z :=
  (hasHukuharaDiff_add_left Y Z).hukuharaDiff_eq

@[simp]
lemma hukuharaDiff_add_right (Y Z : FuzzyNumber) : hukuharaDiff (Y + Z) Z = Y :=
  (hasHukuharaDiff_add_right Y Z).hukuharaDiff_eq

@[simp]
lemma hukuharaDiff_self (X : FuzzyNumber) : hukuharaDiff X X = 0 :=
  (hasHukuharaDiff_self X).hukuharaDiff_eq

@[simp]
lemma hukuharaDiff_zero (X : FuzzyNumber) : hukuharaDiff X 0 = X :=
  (hasHukuharaDiff_zero X).hukuharaDiff_eq

@[simp]
lemma hukuharaDiff_crisp (r s : ℝ) : hukuharaDiff (crisp r) (crisp s) = crisp (r - s) :=
  (hasHukuharaDiff_crisp r s).hukuharaDiff_eq

end HukuharaDifference

section HukuharaDerivative

/-- `HasHukuharaDerivIDirAt f d x` states that `f : ℝ → FuzzyNumber` is right-sided
type-`I` Hukuhara differentiable at `x` with derivative `d`: for `y > x` sufficiently close to `x`,
`f y ⊖ f x` exists and `(y - x)⁻¹ • (f y ⊖ f x) → d` as `y → x⁺`. -/
@[expose] def HasHukuharaDerivIDirAt (f : ℝ → FuzzyNumber) (d : FuzzyNumber) (x : ℝ) : Prop :=
  (∀ᶠ y in 𝓝[>] x, ∃ Z, HasHukuharaDiff (f y) (f x) Z) ∧
    Tendsto (fun y ↦ (y - x)⁻¹ • hukuharaDiff (f y) (f x)) (𝓝[>] x) (𝓝 d)

/-- Definitional unfolding of `FuzzyNumber.HasHukuharaDerivIDirAt`. -/
lemma hasHukuharaDerivIDirAt_def (f : ℝ → FuzzyNumber) (d : FuzzyNumber) (x : ℝ) :
    HasHukuharaDerivIDirAt f d x =
      ((∀ᶠ y in 𝓝[>] x, ∃ Z, HasHukuharaDiff (f y) (f x) Z) ∧
        Tendsto (fun y ↦ (y - x)⁻¹ • hukuharaDiff (f y) (f x)) (𝓝[>] x) (𝓝 d)) := rfl

/-- `HasHukuharaDerivIIDirAt f d x` states that `f : ℝ → FuzzyNumber` is right-sided
type-`II` (Bede–Gal) Hukuhara differentiable at `x` with derivative `d`: for `y > x` sufficiently
close to `x`, `f x ⊖ f y` exists and `(x - y)⁻¹ • (f x ⊖ f y) → d` as `y → x⁺`. -/
@[expose] def HasHukuharaDerivIIDirAt (f : ℝ → FuzzyNumber) (d : FuzzyNumber) (x : ℝ) : Prop :=
  (∀ᶠ y in 𝓝[>] x, ∃ Z, HasHukuharaDiff (f x) (f y) Z) ∧
    Tendsto (fun y ↦ (x - y)⁻¹ • hukuharaDiff (f x) (f y)) (𝓝[>] x) (𝓝 d)

/-- Definitional unfolding of `FuzzyNumber.HasHukuharaDerivIIDirAt`. -/
lemma hasHukuharaDerivIIDirAt_def (f : ℝ → FuzzyNumber) (d : FuzzyNumber) (x : ℝ) :
    HasHukuharaDerivIIDirAt f d x =
      ((∀ᶠ y in 𝓝[>] x, ∃ Z, HasHukuharaDiff (f x) (f y) Z) ∧
        Tendsto (fun y ↦ (x - y)⁻¹ • hukuharaDiff (f x) (f y)) (𝓝[>] x) (𝓝 d)) := rfl

/-- `HasHukuharaDerivIILeftAt f d x` states that `f : ℝ → FuzzyNumber` is left-sided
type-`II` (Bede–Stefanini) Hukuhara differentiable at `x` with derivative `d`: for `y < x`
sufficiently close to `x`, `f y ⊖ f x` exists and `(y - x)⁻¹ • (f y ⊖ f x) → d` as
`y → x⁻`. -/
@[expose] def HasHukuharaDerivIILeftAt (f : ℝ → FuzzyNumber) (d : FuzzyNumber) (x : ℝ) : Prop :=
  (∀ᶠ y in 𝓝[<] x, ∃ Z, HasHukuharaDiff (f y) (f x) Z) ∧
    Tendsto (fun y ↦ (y - x)⁻¹ • hukuharaDiff (f y) (f x)) (𝓝[<] x) (𝓝 d)

/-- Definitional unfolding of `FuzzyNumber.HasHukuharaDerivIILeftAt`. -/
lemma hasHukuharaDerivIILeftAt_def (f : ℝ → FuzzyNumber) (d : FuzzyNumber) (x : ℝ) :
    HasHukuharaDerivIILeftAt f d x =
      ((∀ᶠ y in 𝓝[<] x, ∃ Z, HasHukuharaDiff (f y) (f x) Z) ∧
        Tendsto (fun y ↦ (y - x)⁻¹ • hukuharaDiff (f y) (f x)) (𝓝[<] x) (𝓝 d)) := rfl

/-- `HasHukuharaDerivAt f d x` states that `f : ℝ → FuzzyNumber` is right-sided Hukuhara
differentiable (either type `I` or type `II`) at `x` with derivative `d`. -/
@[expose] def HasHukuharaDerivAt (f : ℝ → FuzzyNumber) (d : FuzzyNumber) (x : ℝ) : Prop :=
  HasHukuharaDerivIDirAt f d x ∨ HasHukuharaDerivIIDirAt f d x

/-- Definitional unfolding of `FuzzyNumber.HasHukuharaDerivAt`. -/
lemma hasHukuharaDerivAt_def (f : ℝ → FuzzyNumber) (d : FuzzyNumber) (x : ℝ) :
    HasHukuharaDerivAt f d x =
      (HasHukuharaDerivIDirAt f d x ∨ HasHukuharaDerivIIDirAt f d x) := rfl

/-- Uniqueness of the right-sided type-`I` Hukuhara derivative. -/
theorem HasHukuharaDerivIDirAt.unique {f : ℝ → FuzzyNumber} {d₁ d₂ : FuzzyNumber} {x : ℝ}
    (h₁ : HasHukuharaDerivIDirAt f d₁ x) (h₂ : HasHukuharaDerivIDirAt f d₂ x) : d₁ = d₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- Uniqueness of the right-sided type-`II` Hukuhara derivative. -/
theorem HasHukuharaDerivIIDirAt.unique {f : ℝ → FuzzyNumber} {d₁ d₂ : FuzzyNumber} {x : ℝ}
    (h₁ : HasHukuharaDerivIIDirAt f d₁ x) (h₂ : HasHukuharaDerivIIDirAt f d₂ x) : d₁ = d₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- Uniqueness of the left-sided type-`II` Hukuhara derivative. -/
theorem HasHukuharaDerivIILeftAt.unique {f : ℝ → FuzzyNumber} {d₁ d₂ : FuzzyNumber} {x : ℝ}
    (h₁ : HasHukuharaDerivIILeftAt f d₁ x) (h₂ : HasHukuharaDerivIILeftAt f d₂ x) : d₁ = d₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

private lemma tendsto_lower_of_tendsto {L : Filter ℝ} {g : ℝ → FuzzyNumber} {d : FuzzyNumber}
    (hg : Tendsto g L (𝓝 d)) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun y ↦ (g y).lower α) L (𝓝 (d.lower α)) := by
  rw [_root_.Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  filter_upwards [hg ε hε] with y hy
  rw [Real.dist_eq]
  exact (abs_lower_sub_le_dist (g y) d hα).trans_lt hy

private lemma tendsto_upper_of_tendsto {L : Filter ℝ} {g : ℝ → FuzzyNumber} {d : FuzzyNumber}
    (hg : Tendsto g L (𝓝 d)) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun y ↦ (g y).upper α) L (𝓝 (d.upper α)) := by
  rw [_root_.Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  filter_upwards [hg ε hε] with y hy
  rw [Real.dist_eq]
  exact (abs_upper_sub_le_dist (g y) d hα).trans_lt hy

/-- If `f : ℝ → FuzzyNumber` is right-sided type-`I` Hukuhara differentiable at `x` with
derivative `d`, then for every `α ∈ Set.Icc 0 1`, the lower endpoint function `y ↦ (f y).lower α`
has right-sided derivative `d.lower α` at `x`. -/
theorem HasHukuharaDerivIDirAt.hasDerivWithinAt_lower {f : ℝ → FuzzyNumber} {d : FuzzyNumber}
    {x : ℝ} (hf : HasHukuharaDerivIDirAt f d x) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ (f y).lower α) (d.lower α) (Set.Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self Set.self_notMem_Ioi]
  have hlim := tendsto_lower_of_tendsto hf.2 hα
  refine hlim.congr' ?_
  filter_upwards [hf.1, self_mem_nhdsWithin] with y ⟨Z, hZ⟩ hy
  have hpos : 0 ≤ (y - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hy))
  rw [lower_smul_of_nonneg hpos _ hα, hZ.lower_hukuharaDiff hα, slope_def_field, div_eq_inv_mul]

/-- If `f : ℝ → FuzzyNumber` is right-sided type-`I` Hukuhara differentiable at `x` with
derivative `d`, then for every `α ∈ Set.Icc 0 1`, the upper endpoint function `y ↦ (f y).upper α`
has right-sided derivative `d.upper α` at `x`. -/
theorem HasHukuharaDerivIDirAt.hasDerivWithinAt_upper {f : ℝ → FuzzyNumber} {d : FuzzyNumber}
    {x : ℝ} (hf : HasHukuharaDerivIDirAt f d x) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ (f y).upper α) (d.upper α) (Set.Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self Set.self_notMem_Ioi]
  have hlim := tendsto_upper_of_tendsto hf.2 hα
  refine hlim.congr' ?_
  filter_upwards [hf.1, self_mem_nhdsWithin] with y ⟨Z, hZ⟩ hy
  have hpos : 0 ≤ (y - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hy))
  rw [upper_smul_of_nonneg hpos _ hα, hZ.upper_hukuharaDiff hα, slope_def_field, div_eq_inv_mul]

/-- If `f : ℝ → FuzzyNumber` is right-sided type-`II` (Bede–Gal) Hukuhara differentiable at `x` with
derivative `d`, then for every `α ∈ Set.Icc 0 1`, the lower endpoint function `y ↦ (f y).lower α`
has right-sided derivative `d.upper α` at `x`. -/
theorem HasHukuharaDerivIIDirAt.hasDerivWithinAt_lower {f : ℝ → FuzzyNumber} {d : FuzzyNumber}
    {x : ℝ} (hf : HasHukuharaDerivIIDirAt f d x) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ (f y).lower α) (d.upper α) (Set.Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self Set.self_notMem_Ioi]
  have hlim := tendsto_upper_of_tendsto hf.2 hα
  refine hlim.congr' ?_
  filter_upwards [hf.1, self_mem_nhdsWithin] with y ⟨Z, hZ⟩ hy
  have hneg : (x - y)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr (le_of_lt hy))
  rw [upper_smul_of_nonpos hneg _ hα, hZ.lower_hukuharaDiff hα, slope_def_field,
    div_eq_inv_mul, show x - y = -(y - x) by ring, inv_neg]
  ring

/-- If `f : ℝ → FuzzyNumber` is right-sided type-`II` (Bede–Gal) Hukuhara differentiable at `x` with
derivative `d`, then for every `α ∈ Set.Icc 0 1`, the upper endpoint function `y ↦ (f y).upper α`
has right-sided derivative `d.lower α` at `x`. -/
theorem HasHukuharaDerivIIDirAt.hasDerivWithinAt_upper {f : ℝ → FuzzyNumber} {d : FuzzyNumber}
    {x : ℝ} (hf : HasHukuharaDerivIIDirAt f d x) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ (f y).upper α) (d.lower α) (Set.Ioi x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self Set.self_notMem_Ioi]
  have hlim := tendsto_lower_of_tendsto hf.2 hα
  refine hlim.congr' ?_
  filter_upwards [hf.1, self_mem_nhdsWithin] with y ⟨Z, hZ⟩ hy
  have hneg : (x - y)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr (le_of_lt hy))
  rw [lower_smul_of_nonpos hneg _ hα, hZ.upper_hukuharaDiff hα, slope_def_field,
    div_eq_inv_mul, show x - y = -(y - x) by ring, inv_neg]
  ring

/-- If `f : ℝ → FuzzyNumber` is left-sided type-`II` (Bede–Stefanini) Hukuhara differentiable at
`x` with derivative `d`, then for every `α ∈ Set.Icc 0 1`, the lower endpoint function
`y ↦ (f y).lower α` has left-sided derivative `d.upper α` at `x`. -/
theorem HasHukuharaDerivIILeftAt.hasDerivWithinAt_lower {f : ℝ → FuzzyNumber} {d : FuzzyNumber}
    {x : ℝ} (hf : HasHukuharaDerivIILeftAt f d x) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ (f y).lower α) (d.upper α) (Set.Iio x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self Set.self_notMem_Iio]
  have hlim := tendsto_upper_of_tendsto hf.2 hα
  refine hlim.congr' ?_
  filter_upwards [hf.1, self_mem_nhdsWithin] with y ⟨Z, hZ⟩ hy
  have hneg : (y - x)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr (le_of_lt hy))
  rw [upper_smul_of_nonpos hneg _ hα, hZ.lower_hukuharaDiff hα, slope_def_field, div_eq_inv_mul]

/-- If `f : ℝ → FuzzyNumber` is left-sided type-`II` (Bede–Stefanini) Hukuhara differentiable at
`x` with derivative `d`, then for every `α ∈ Set.Icc 0 1`, the upper endpoint function
`y ↦ (f y).upper α` has left-sided derivative `d.lower α` at `x`. -/
theorem HasHukuharaDerivIILeftAt.hasDerivWithinAt_upper {f : ℝ → FuzzyNumber} {d : FuzzyNumber}
    {x : ℝ} (hf : HasHukuharaDerivIILeftAt f d x) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ (f y).upper α) (d.lower α) (Set.Iio x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self Set.self_notMem_Iio]
  have hlim := tendsto_lower_of_tendsto hf.2 hα
  refine hlim.congr' ?_
  filter_upwards [hf.1, self_mem_nhdsWithin] with y ⟨Z, hZ⟩ hy
  have hneg : (y - x)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr (le_of_lt hy))
  rw [lower_smul_of_nonpos hneg _ hα, hZ.upper_hukuharaDiff hα, slope_def_field, div_eq_inv_mul]

/-- Positive non-vacuity witness for `HasHukuharaDerivIDirAt`: the crisp linear map `y ↦ crisp y`
has right-sided type-`I` Hukuhara derivative `1` at every point `x : ℝ`. -/
theorem exists_hasHukuharaDerivIDirAt (x : ℝ) :
    ∃ (f : ℝ → FuzzyNumber) (d : FuzzyNumber), HasHukuharaDerivIDirAt f d x := by
  refine ⟨crisp, 1, Eventually.of_forall fun y ↦ ⟨crisp (y - x), hasHukuharaDiff_crisp y x⟩, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hy)
  rw [hukuharaDiff_crisp, ← crisp_smul, inv_mul_cancel₀ hne, crisp_one]

/-- Positive non-vacuity witness for `HasHukuharaDerivIIDirAt`: for `x < 1`, the shrinking
triangular family `y ↦ triangular (y - 1) 0 (1 - y)` has right-sided type-`II` Hukuhara derivative
`triangular (-1) 0 1` at `x`. -/
theorem exists_hasHukuharaDerivIIDirAt {x : ℝ} (hx : x < 1) :
    ∃ (f : ℝ → FuzzyNumber) (d : FuzzyNumber), HasHukuharaDerivIIDirAt f d x := by
  let f : ℝ → FuzzyNumber := fun y ↦
    if hy : y ≤ 1 then triangular (y - 1) 0 (1 - y) (by linarith) (by linarith) else 0
  let d : FuzzyNumber := triangular (-1) 0 1 (by norm_num) (by norm_num)
  have hf_val : ∀ {y : ℝ} (hy : y ≤ 1),
      f y = triangular (y - 1) 0 (1 - y) (by linarith) (by linarith) := by
    intro y hy
    dsimp only [f]
    split_ifs
    rfl
  have hdiff_of_lt : ∀ {y : ℝ} (hxy : x < y), y ≤ 1 →
      HasHukuharaDiff (f x) (f y)
        (triangular ((x - 1) - (y - 1)) (0 - 0) ((1 - x) - (1 - y))
          (by linarith) (by linarith)) := by
    intro y hxy hy1
    rw [hf_val hx.le, hf_val hy1]
    exact hasHukuharaDiff_triangular (y - 1) 0 (1 - y) (x - 1) 0 (1 - x)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨f, d, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    exact ⟨_, hdiff_of_lt hy.1 hy.2.le⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    rw [(hdiff_of_lt hy.1 hy.2.le).hukuharaDiff_eq]
    refine ext_bounds fun α hα ↦ ?_
    have hneg : (x - y)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hy.1.le)
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hy.1.ne
    rw [lower_smul_of_nonpos hneg _ hα, upper_smul_of_nonpos hneg _ hα]
    simp only [d, lower_triangular, upper_triangular, hα]
    constructor <;> · field_simp [hne]; ring

/-- Negative witness: a constant function `y ↦ c` cannot have a nonzero right-sided type-`I`
Hukuhara derivative. -/
theorem not_hasHukuharaDerivIDirAt_const_of_ne {c d : FuzzyNumber} (hd : d ≠ 0) (x : ℝ) :
    ¬ HasHukuharaDerivIDirAt (fun _ ↦ c) d x := by
  rintro ⟨_, hlim⟩
  have hzero : Tendsto (fun y ↦ (y - x)⁻¹ • hukuharaDiff c c) (𝓝[>] x) (𝓝 0) := by
    simp only [hukuharaDiff_self, smul_zero]
    exact tendsto_const_nhds
  exact hd (tendsto_nhds_unique hlim hzero)

end HukuharaDerivative

end FuzzyNumber

end PaperLib
