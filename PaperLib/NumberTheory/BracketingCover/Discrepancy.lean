module

public import PaperLib.NumberTheory.BracketingCover.Basic

import Mathlib.Probability.Moments.SubGaussian

/-!
# Normalized Discrepancy and Inverse Star Discrepancy Bounds

Normalized local, set-system, star, and extreme discrepancy bridged directly to
`NumberTheory.Discrepancy`, together with minimal star discrepancy, `ENat`-valued inverse star
discrepancy $n^*_\infty(\varepsilon, d) \in \mathbb{N}_\infty$, deterministic bracketing sandwich
bounds, the conditional HNWW implication, strict Bernoulli MGF and Hoeffding tail bounds, and the
unconditional bracketing-entropy upper bound on $n^*_\infty(\varepsilon, d)$ without any $+1$ loss.

## Main declarations

* `normLocalDiscrepancy`, `normLocalDiscrepancy_eq_sub`, `abs_normLocalDiscrepancy_eq`,
  `abs_normLocalDiscrepancy_le_one`: normalized local discrepancy
  $\lambda^d(B) - A(P, B) / n = -\Delta(P, B) / n$ reusing `Discrepancy.localDiscrepancy`
  (matching `BracketingCover2D.tex`; differs by a global sign from `BracketingCover.tex`, so
  absolute values and one-sided bracket inequalities coincide).
* `discrepancy`, `starDiscrepancy`, `extremeDiscrepancy`,
  `starDiscrepancy_eq_linfStarDiscrepancy_div`,
  `extremeDiscrepancy_eq_linfExtremeDiscrepancy_div`,
  `starDiscrepancy_le_extremeDiscrepancy`, `extremeDiscrepancy_le_two_pow_mul_star`.
* `minStarDiscrepancy`, `invStarDiscrepancy`, `invStarDiscrepancy_eq_top_of_neg`,
  `invStarDiscrepancy_ne_top_iff`, `exists_minStarDiscrepancy_le_of_ne_top`,
  `invStarDiscrepancy_eq_one_of_one_le`: `ℕ∞`-valued inverse star discrepancy (no `0` junk for
  $\varepsilon < 0$).
* `normLocalDiscrepancy_le_add_of_subset`, `neg_normLocalDiscrepancy_le_add_of_subset`,
  `abs_normLocalDiscrepancy_le_max_add`, `abs_normLocalDiscrepancy_le_max_abs_add`,
  `discrepancy_le_of_isSetBracketingCover`, `starDiscrepancy_le_add_of_isBracketingCover`,
  `starDiscrepancy_le_of_isBracketingCover`: deterministic sandwich bounds.
* `invStarDiscrepancy_le_ceil_of_minStarDiscrepancy_le`,
  `invStarDiscrepancy_toNat_le_ceil_of_minStarDiscrepancy_le`: conditional HNWW implication.
* `unitCubeMeasure`, `sampleCubeMeasure`, `exists_mem_closedUnitCube_notMem_of_measure_lt_one`,
  `bernoulli_mgf_lt_exp_sq_div_eight`, `integral_exp_mul_indicator_sub_lt`,
  `measureReal_normLocalDiscrepancy_gt_lt`, `measureReal_neg_normLocalDiscrepancy_gt_lt`,
  `measure_normLocalDiscrepancy_gt_lt`, `measure_neg_normLocalDiscrepancy_gt_lt`.
* `exists_starDiscrepancy_le_of_isBracketingCover`,
  `invStarDiscrepancy_le_ceil_bracketingEntropy`,
  `invStarDiscrepancy_le_ceil_setBracketingEntropy`, `invStarDiscrepancy_ne_top_of_pos`,
  `invStarDiscrepancy_toNat_le_ceil_bracketingEntropy`,
  `invStarDiscrepancy_toNat_le_ceil_setBracketingEntropy`.
* `starDiscrepancy_singleton_half`, `minStarDiscrepancy_one_one`, `invStarDiscrepancy_half_one`,
  `one_lt_invStarDiscrepancy_third_one`, `invStarDiscrepancy_neg_one_eq_top`: witnesses.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace NumberTheory.BracketingCover

/-! ### 1. Normalized Discrepancy and Bridge to `NumberTheory.Discrepancy` -/

section NormalizedDiscrepancy
variable {d n : ℕ}

/-- Monotonicity of `Discrepancy.pointCount` with respect to set inclusion. -/
theorem pointCount_mono (P : Fin n → Fin d → ℝ) {A B : Set (Fin d → ℝ)} (hAB : A ⊆ B) :
    Discrepancy.pointCount P A ≤ Discrepancy.pointCount P B := by
  classical
  rw [Discrepancy.pointCount_eq_card_filter, Discrepancy.pointCount_eq_card_filter]
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hAB hk

/-- Normalized local discrepancy
$\lambda^d(B) - \frac{1}{n} A(P, B) = -\frac{1}{n}\Delta(P, B)$, reusing
`Discrepancy.localDiscrepancy`. Evaluates to `0` when `n = 0`. -/
noncomputable def normLocalDiscrepancy (P : Fin n → Fin d → ℝ) (B : Set (Fin d → ℝ)) : ℝ :=
  -(Discrepancy.localDiscrepancy P B / (n : ℝ))

theorem normLocalDiscrepancy_def (P : Fin n → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    normLocalDiscrepancy P B = -(Discrepancy.localDiscrepancy P B / (n : ℝ)) := rfl

@[simp] theorem normLocalDiscrepancy_empty (P : Fin n → Fin d → ℝ) :
    normLocalDiscrepancy P (∅ : Set (Fin d → ℝ)) = 0 := by simp [normLocalDiscrepancy_def]

@[simp] theorem normLocalDiscrepancy_zero_points (P : Fin 0 → Fin d → ℝ)
    (B : Set (Fin d → ℝ)) : normLocalDiscrepancy P B = 0 := by simp [normLocalDiscrepancy_def]

theorem normLocalDiscrepancy_eq_sub (P : Fin n → Fin d → ℝ) (B : Set (Fin d → ℝ)) (hn : n ≠ 0) :
    normLocalDiscrepancy P B = volume.real B - (Discrepancy.pointCount P B : ℝ) / (n : ℝ) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [normLocalDiscrepancy_def, Discrepancy.localDiscrepancy_def]; field_simp [hnr]; ring

theorem neg_normLocalDiscrepancy_eq_sub (P : Fin n → Fin d → ℝ) (B : Set (Fin d → ℝ))
    (hn : n ≠ 0) :
    -normLocalDiscrepancy P B = (Discrepancy.pointCount P B : ℝ) / (n : ℝ) - volume.real B := by
  rw [normLocalDiscrepancy_eq_sub P B hn]; ring

theorem abs_normLocalDiscrepancy_eq (P : Fin n → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    |normLocalDiscrepancy P B| = |Discrepancy.localDiscrepancy P B| / (n : ℝ) := by
  rw [normLocalDiscrepancy_def, abs_neg, abs_div, Nat.abs_cast]

theorem abs_normLocalDiscrepancy_le_one (P : Fin n → Fin d → ℝ) {B : Set (Fin d → ℝ)}
    (hvol : volume.real B ≤ 1) : |normLocalDiscrepancy P B| ≤ 1 := by
  rw [abs_normLocalDiscrepancy_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Discrepancy.abs_localDiscrepancy_le P hvol)

/-- General set-system normalized discrepancy
$\sup_{B \in \mathcal{F}} |\lambda^d(B) - A(P, B) / n|$. -/
noncomputable def discrepancy (P : Fin n → Fin d → ℝ) (𝓕 : Set (Set (Fin d → ℝ))) : ℝ :=
  sSup ((fun B ↦ |normLocalDiscrepancy P B|) '' 𝓕)

theorem discrepancy_def (P : Fin n → Fin d → ℝ) (𝓕 : Set (Set (Fin d → ℝ))) :
    discrepancy P 𝓕 = sSup ((fun B ↦ |normLocalDiscrepancy P B|) '' 𝓕) := rfl

theorem bddAbove_image_abs_normLocalDiscrepancy (P : Fin n → Fin d → ℝ)
    {𝓕 : Set (Set (Fin d → ℝ))} {M : ℝ} (hM : ∀ B ∈ 𝓕, volume.real B ≤ M) :
    BddAbove ((fun B ↦ |normLocalDiscrepancy P B|) '' 𝓕) := by
  refine ⟨1 + max M 0, ?_⟩; rintro _ ⟨B, hB, rfl⟩; dsimp only; rw [abs_normLocalDiscrepancy_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero]; positivity
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hn), Discrepancy.localDiscrepancy_def, abs_le]
    have h1 : (Discrepancy.pointCount P B : ℝ) ≤ n :=
      Nat.cast_le.mpr (Discrepancy.pointCount_le P B)
    have h2 : volume.real B ≤ max M 0 := (hM B hB).trans (le_max_left _ _)
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Discrepancy.pointCount P B),
      measureReal_nonneg (μ := (volume : Measure (Fin d → ℝ))) (s := B)]

theorem discrepancy_nonneg (P : Fin n → Fin d → ℝ) (𝓕 : Set (Set (Fin d → ℝ))) :
    0 ≤ discrepancy P 𝓕 := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

theorem abs_normLocalDiscrepancy_le_discrepancy (P : Fin n → Fin d → ℝ)
    {𝓕 : Set (Set (Fin d → ℝ))} {B : Set (Fin d → ℝ)} (hB : B ∈ 𝓕)
    (hbdd : BddAbove ((fun B ↦ |normLocalDiscrepancy P B|) '' 𝓕)) :
    |normLocalDiscrepancy P B| ≤ discrepancy P 𝓕 := le_csSup hbdd ⟨B, hB, rfl⟩

theorem discrepancy_le_of_forall (P : Fin n → Fin d → ℝ) {𝓕 : Set (Set (Fin d → ℝ))} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ B ∈ 𝓕, |normLocalDiscrepancy P B| ≤ r) : discrepancy P 𝓕 ≤ r :=
  Real.sSup_le (fun _ ⟨B, hB, h'⟩ ↦ h' ▸ h B hB) hr

theorem discrepancy_le_iff (P : Fin n → Fin d → ℝ) {𝓕 : Set (Set (Fin d → ℝ))} {r : ℝ}
    (h𝓕 : 𝓕.Nonempty) (hbdd : BddAbove ((fun B ↦ |normLocalDiscrepancy P B|) '' 𝓕)) :
    discrepancy P 𝓕 ≤ r ↔ ∀ B ∈ 𝓕, |normLocalDiscrepancy P B| ≤ r := by
  refine ⟨fun h B hB ↦ (abs_normLocalDiscrepancy_le_discrepancy P hB hbdd).trans h, fun h ↦ ?_⟩
  rcases h𝓕 with ⟨B₀, hB₀⟩
  exact csSup_le ⟨|normLocalDiscrepancy P B₀|, B₀, hB₀, rfl⟩ fun _ ⟨B, hB, h'⟩ ↦ h' ▸ h B hB

theorem discrepancy_le_one (P : Fin n → Fin d → ℝ) {𝓕 : Set (Set (Fin d → ℝ))}
    (hvol : ∀ B ∈ 𝓕, volume.real B ≤ 1) : discrepancy P 𝓕 ≤ 1 :=
  discrepancy_le_of_forall P zero_le_one fun B hB ↦ abs_normLocalDiscrepancy_le_one P (hvol B hB)

theorem discrepancy_mono (P : Fin n → Fin d → ℝ) {𝓕₁ 𝓕₂ : Set (Set (Fin d → ℝ))}
    (hsub : 𝓕₁ ⊆ 𝓕₂) (hbdd : BddAbove ((fun B ↦ |normLocalDiscrepancy P B|) '' 𝓕₂)) :
    discrepancy P 𝓕₁ ≤ discrepancy P 𝓕₂ :=
  discrepancy_le_of_forall P (discrepancy_nonneg P 𝓕₂) fun _ hB ↦
    abs_normLocalDiscrepancy_le_discrepancy P (hsub hB) hbdd

/-- Normalized $L_\infty$ star discrepancy
$d^*_\infty(P) = \sup_{C \in \mathcal{C}_d} |\lambda^d(C) - A(P, C) / n|$. -/
noncomputable def starDiscrepancy (P : Fin n → Fin d → ℝ) : ℝ := discrepancy P (anchoredBoxes d)

theorem starDiscrepancy_def (P : Fin n → Fin d → ℝ) :
    starDiscrepancy P = discrepancy P (anchoredBoxes d) := rfl

/-- Normalized $L_\infty$ extreme discrepancy
$d^{\mathrm{e}}_\infty(P) = \sup_{R \in \mathcal{R}_d} |\lambda^d(R) - A(P, R) / n|$. -/
noncomputable def extremeDiscrepancy (P : Fin n → Fin d → ℝ) : ℝ :=
  discrepancy P (unanchoredBoxes d)

theorem extremeDiscrepancy_def (P : Fin n → Fin d → ℝ) :
    extremeDiscrepancy P = discrepancy P (unanchoredBoxes d) := rfl

theorem bddAbove_image_anchoredBoxes (P : Fin n → Fin d → ℝ) :
    BddAbove ((fun B ↦ |normLocalDiscrepancy P B|) '' anchoredBoxes d) :=
  bddAbove_image_abs_normLocalDiscrepancy P (M := 1) fun _ hB ↦
    volume_real_le_one_of_subset_closedUnitCube (subset_closedUnitCube_of_mem_anchoredBoxes hB)

theorem bddAbove_image_unanchoredBoxes (P : Fin n → Fin d → ℝ) :
    BddAbove ((fun B ↦ |normLocalDiscrepancy P B|) '' unanchoredBoxes d) :=
  bddAbove_image_abs_normLocalDiscrepancy P (M := 1) fun _ hB ↦
    volume_real_le_one_of_subset_closedUnitCube (subset_closedUnitCube_of_mem_unanchoredBoxes hB)

theorem starDiscrepancy_nonneg (P : Fin n → Fin d → ℝ) : 0 ≤ starDiscrepancy P :=
  discrepancy_nonneg P (anchoredBoxes d)

theorem extremeDiscrepancy_nonneg (P : Fin n → Fin d → ℝ) : 0 ≤ extremeDiscrepancy P :=
  discrepancy_nonneg P (unanchoredBoxes d)

theorem starDiscrepancy_le_one (P : Fin n → Fin d → ℝ) : starDiscrepancy P ≤ 1 :=
  discrepancy_le_one P fun _ hB ↦
    volume_real_le_one_of_subset_closedUnitCube (subset_closedUnitCube_of_mem_anchoredBoxes hB)

theorem extremeDiscrepancy_le_one (P : Fin n → Fin d → ℝ) : extremeDiscrepancy P ≤ 1 :=
  discrepancy_le_one P fun _ hB ↦
    volume_real_le_one_of_subset_closedUnitCube (subset_closedUnitCube_of_mem_unanchoredBoxes hB)

/-- Exact bridge between `starDiscrepancy` and `Discrepancy.linfStarDiscrepancy` for all `n`. -/
theorem starDiscrepancy_eq_linfStarDiscrepancy_div (P : Fin n → Fin d → ℝ) :
    starDiscrepancy P = Discrepancy.linfStarDiscrepancy P / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero]
    exact le_antisymm (discrepancy_le_of_forall P le_rfl fun _ _ ↦ by simp)
      (starDiscrepancy_nonneg P)
  · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine le_antisymm ?_ ?_
    · refine discrepancy_le_of_forall P
        (div_nonneg (Discrepancy.linfStarDiscrepancy_nonneg P) hnr.le) fun B hB ↦ ?_
      rcases mem_anchoredBoxes_iff.mp hB with ⟨t, ht, rfl⟩
      rw [abs_normLocalDiscrepancy_eq, anchoredBox_def]
      exact div_le_div_of_nonneg_right (Discrepancy.abs_localDiscrepancy_le_linfStarDiscrepancy P
        (by rwa [← closedUnitCube_def])) hnr.le
    · rw [div_le_iff₀ hnr, Discrepancy.linfStarDiscrepancy_def]
      refine csSup_le ⟨|Discrepancy.localDiscrepancy P (Discrepancy.axisBox 0 0)|,
        0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ fun _ ⟨t, ht, h'⟩ ↦ ?_
      subst h'
      have hle := abs_normLocalDiscrepancy_le_discrepancy P
        (mem_anchoredBoxes_iff.mpr ⟨t, ht, rfl⟩) (bddAbove_image_anchoredBoxes P)
      rwa [abs_normLocalDiscrepancy_eq, anchoredBox_def, div_le_iff₀ hnr] at hle

/-- Exact bridge between `extremeDiscrepancy` and `Discrepancy.linfExtremeDiscrepancy`. -/
theorem extremeDiscrepancy_eq_linfExtremeDiscrepancy_div (P : Fin n → Fin d → ℝ) :
    extremeDiscrepancy P = Discrepancy.linfExtremeDiscrepancy P / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero]
    exact le_antisymm (discrepancy_le_of_forall P le_rfl fun _ _ ↦ by simp)
      (extremeDiscrepancy_nonneg P)
  · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine le_antisymm ?_ ?_
    · refine discrepancy_le_of_forall P
        (div_nonneg (Discrepancy.linfExtremeDiscrepancy_nonneg P) hnr.le) fun B hB ↦ ?_
      rcases mem_unanchoredBoxes_iff.mp hB with ⟨x, hx, y, hy, rfl⟩
      by_cases hxy : ∀ i, x i ≤ y i
      · rw [abs_normLocalDiscrepancy_eq]
        exact div_le_div_of_nonneg_right
          (Discrepancy.abs_localDiscrepancy_le_linfExtremeDiscrepancy P hx hy hxy) hnr.le
      · push Not at hxy; rcases hxy with ⟨i, hi⟩
        rw [axisBox_eq_empty_iff.mpr ⟨i, hi.le⟩, normLocalDiscrepancy_empty, abs_zero]
        exact div_nonneg (Discrepancy.linfExtremeDiscrepancy_nonneg P) hnr.le
    · rw [div_le_iff₀ hnr, Discrepancy.linfExtremeDiscrepancy_def]
      refine csSup_le ⟨|Discrepancy.localDiscrepancy P (Discrepancy.axisBox 0 0)|,
        0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩,
        fun _ ↦ le_rfl, rfl⟩ fun _ ⟨x, hx, y, hy, _, h'⟩ ↦ ?_
      subst h'
      have hle := abs_normLocalDiscrepancy_le_discrepancy P
        (mem_unanchoredBoxes_iff.mpr ⟨x, hx, y, hy, rfl⟩) (bddAbove_image_unanchoredBoxes P)
      rwa [abs_normLocalDiscrepancy_eq, div_le_iff₀ hnr] at hle

theorem starDiscrepancy_le_extremeDiscrepancy (P : Fin n → Fin d → ℝ) :
    starDiscrepancy P ≤ extremeDiscrepancy P :=
  discrepancy_mono P (anchoredBoxes_subset_unanchoredBoxes d) (bddAbove_image_unanchoredBoxes P)

/-- Equivalence of normalized extreme and star discrepancy:
$d^{\mathrm{e}}_\infty(P) \le 2^d d^*_\infty(P)$. -/
theorem extremeDiscrepancy_le_two_pow_mul_star (P : Fin n → Fin d → ℝ) :
    extremeDiscrepancy P ≤ (2 : ℝ) ^ d * starDiscrepancy P := by
  rw [extremeDiscrepancy_eq_linfExtremeDiscrepancy_div,
    starDiscrepancy_eq_linfStarDiscrepancy_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Discrepancy.linfExtremeDiscrepancy_le_two_pow_mul_star P)
    (Nat.cast_nonneg n)

/-- Minimal star discrepancy $d^*_\infty(n, d) = \inf_{P \in ([0, 1]^d)^n} d^*_\infty(P)$. -/
noncomputable def minStarDiscrepancy (n d : ℕ) : ℝ :=
  sInf ((fun P : Fin n → Fin d → ℝ ↦ starDiscrepancy P) ''
    {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ closedUnitCube d})

theorem minStarDiscrepancy_def (n d : ℕ) :
    minStarDiscrepancy n d = sInf ((fun P : Fin n → Fin d → ℝ ↦ starDiscrepancy P) ''
      {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ closedUnitCube d}) := rfl

theorem bddBelow_image_starDiscrepancy (n d : ℕ) :
    BddBelow ((fun P : Fin n → Fin d → ℝ ↦ starDiscrepancy P) ''
      {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ closedUnitCube d}) :=
  ⟨0, fun _ ⟨P, _, h⟩ ↦ h ▸ starDiscrepancy_nonneg P⟩

theorem minStarDiscrepancy_le_of_mem_closedUnitCube {P : Fin n → Fin d → ℝ}
    (hP : ∀ k, P k ∈ closedUnitCube d) : minStarDiscrepancy n d ≤ starDiscrepancy P :=
  csInf_le (bddBelow_image_starDiscrepancy n d) ⟨P, hP, rfl⟩

theorem minStarDiscrepancy_nonneg (n d : ℕ) : 0 ≤ minStarDiscrepancy n d :=
  le_csInf ⟨starDiscrepancy (fun _ : Fin n ↦ (0 : Fin d → ℝ)), fun _ ↦ 0,
    fun _ ↦ zero_mem_closedUnitCube d, rfl⟩ fun _ ⟨P, _, h⟩ ↦ h ▸ starDiscrepancy_nonneg P

theorem minStarDiscrepancy_le_one (n d : ℕ) : minStarDiscrepancy n d ≤ 1 :=
  (minStarDiscrepancy_le_of_mem_closedUnitCube (P := fun _ : Fin n ↦ (0 : Fin d → ℝ))
    fun _ ↦ zero_mem_closedUnitCube d).trans (starDiscrepancy_le_one _)

theorem le_minStarDiscrepancy_iff {r : ℝ} :
    r ≤ minStarDiscrepancy n d ↔
      ∀ P : Fin n → Fin d → ℝ, (∀ k, P k ∈ closedUnitCube d) → r ≤ starDiscrepancy P :=
  ⟨fun h _ hP ↦ h.trans (minStarDiscrepancy_le_of_mem_closedUnitCube hP), fun h ↦
    le_csInf ⟨starDiscrepancy (fun _ : Fin n ↦ (0 : Fin d → ℝ)), fun _ ↦ 0,
      fun _ ↦ zero_mem_closedUnitCube d, rfl⟩ fun _ ⟨P, hP, h'⟩ ↦ h' ▸ h P hP⟩

/-- `ENat`-valued inverse star discrepancy
$n^*_\infty(\varepsilon, d) = \inf \{n \in \mathbb{Z}_{\ge 1} : d^*_\infty(n, d) \le \varepsilon\}
\in \mathbb{N}_\infty$, equal to $\top$ when no positive $n$ achieves discrepancy $\le \varepsilon$
(in particular for $\varepsilon < 0$). -/
noncomputable def invStarDiscrepancy (ε : ℝ) (d : ℕ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ m = (n : ℕ∞) ∧ minStarDiscrepancy n d ≤ ε}

theorem invStarDiscrepancy_def (ε : ℝ) (d : ℕ) :
    invStarDiscrepancy ε d =
      sInf {m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ m = (n : ℕ∞) ∧ minStarDiscrepancy n d ≤ ε} := rfl

theorem one_le_invStarDiscrepancy (ε : ℝ) (d : ℕ) : 1 ≤ invStarDiscrepancy ε d :=
  le_sInf fun _ ⟨_, hn, hm, _⟩ ↦ hm ▸ Nat.one_le_cast.mpr hn

theorem invStarDiscrepancy_le {ε : ℝ} (hn : 1 ≤ n) (h : minStarDiscrepancy n d ≤ ε) :
    invStarDiscrepancy ε d ≤ (n : ℕ∞) := sInf_le ⟨n, hn, rfl, h⟩

theorem invStarDiscrepancy_toNat_le {ε : ℝ} (hn : 1 ≤ n) (h : minStarDiscrepancy n d ≤ ε) :
    (invStarDiscrepancy ε d).toNat ≤ n := ENat.toNat_le_of_le_natCast (invStarDiscrepancy_le hn h)

theorem invStarDiscrepancy_anti {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (d : ℕ) :
    invStarDiscrepancy ε₂ d ≤ invStarDiscrepancy ε₁ d :=
  le_sInf fun _ ⟨_, hn, hm, h⟩ ↦ hm ▸ invStarDiscrepancy_le hn (h.trans hε)

theorem invStarDiscrepancy_ne_top_iff {ε : ℝ} :
    invStarDiscrepancy ε d ≠ ⊤ ↔ ∃ n : ℕ, 1 ≤ n ∧ minStarDiscrepancy n d ≤ ε := by
  refine ⟨fun hne ↦ ?_, fun ⟨n, hn, h⟩ ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (invStarDiscrepancy_le hn h)⟩
  by_contra! hall
  have hemp : {m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ m = (n : ℕ∞) ∧ minStarDiscrepancy n d ≤ ε} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨n, hn, _, h⟩ ↦ (hall n hn).not_ge h
  exact hne (by rw [invStarDiscrepancy_def, hemp, sInf_empty])

theorem invStarDiscrepancy_eq_top_of_neg {ε : ℝ} (hε : ε < 0) (d : ℕ) :
    invStarDiscrepancy ε d = ⊤ := by
  by_contra hne; obtain ⟨n, _, h⟩ := invStarDiscrepancy_ne_top_iff.mp hne
  exact hε.not_ge ((minStarDiscrepancy_nonneg n d).trans h)

theorem exists_minStarDiscrepancy_le_of_ne_top {ε : ℝ} (hne : invStarDiscrepancy ε d ≠ ⊤) :
    1 ≤ (invStarDiscrepancy ε d).toNat ∧
      minStarDiscrepancy (invStarDiscrepancy ε d).toNat d ≤ ε := by
  obtain ⟨n₀, hn₀, h₀⟩ := invStarDiscrepancy_ne_top_iff.mp hne
  rcases csInf_mem (s := {m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ m = (n : ℕ∞) ∧ minStarDiscrepancy n d ≤ ε})
    ⟨(n₀ : ℕ∞), n₀, hn₀, rfl, h₀⟩ with ⟨n, hn, hm, hle⟩
  have hcast : (invStarDiscrepancy ε d).toNat = n := by
    rw [invStarDiscrepancy_def, hm, ENat.toNat_natCast]
  rw [hcast]; exact ⟨hn, hle⟩

theorem invStarDiscrepancy_eq_one_of_one_le {ε : ℝ} (hε : 1 ≤ ε) (d : ℕ) :
    invStarDiscrepancy ε d = 1 :=
  le_antisymm (invStarDiscrepancy_le le_rfl ((minStarDiscrepancy_le_one 1 d).trans hε))
    (one_le_invStarDiscrepancy ε d)
end NormalizedDiscrepancy

/-! ### 2. Deterministic Bracketing Sandwich Bounds -/

section SandwichBounds
variable {d n : ℕ}

/-- Upper one-sided sandwich bound: if `A ⊆ C ⊆ B` and `volume B ≠ ⊤`, then
`normLocalDiscrepancy P C ≤ normLocalDiscrepancy P A + setBracketWeight A B`. -/
theorem normLocalDiscrepancy_le_add_of_subset (P : Fin n → Fin d → ℝ) {A B C : Set (Fin d → ℝ)}
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hB : volume B ≠ ⊤) :
    normLocalDiscrepancy P C ≤ normLocalDiscrepancy P A + setBracketWeight A B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [normLocalDiscrepancy_zero_points, zero_add]
    exact setBracketWeight_nonneg (hAC.trans hCB) hB
  · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [normLocalDiscrepancy_eq_sub P C hn.ne', normLocalDiscrepancy_eq_sub P A hn.ne',
      setBracketWeight_def]
    linarith [measureReal_mono hCB hB,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (pointCount_mono P hAC)) hnr.le]

/-- Lower one-sided sandwich bound: if `A ⊆ C ⊆ B` and `volume B ≠ ⊤`, then
`-normLocalDiscrepancy P C ≤ -normLocalDiscrepancy P B + setBracketWeight A B`. -/
theorem neg_normLocalDiscrepancy_le_add_of_subset (P : Fin n → Fin d → ℝ)
    {A B C : Set (Fin d → ℝ)} (hAC : A ⊆ C) (hCB : C ⊆ B) (hB : volume B ≠ ⊤) :
    -normLocalDiscrepancy P C ≤ -normLocalDiscrepancy P B + setBracketWeight A B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [normLocalDiscrepancy_zero_points, neg_zero, zero_add]
    exact setBracketWeight_nonneg (hAC.trans hCB) hB
  · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [neg_normLocalDiscrepancy_eq_sub P C hn.ne', neg_normLocalDiscrepancy_eq_sub P B hn.ne',
      setBracketWeight_def]
    linarith [measureReal_mono hAC (ne_top_of_le_ne_top hB (measure_mono hCB)),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (pointCount_mono P hCB)) hnr.le]

/-- Sharp one-sided sandwich bound on `|normLocalDiscrepancy P C|`. -/
theorem abs_normLocalDiscrepancy_le_max_add (P : Fin n → Fin d → ℝ) {A B C : Set (Fin d → ℝ)}
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hB : volume B ≠ ⊤) :
    |normLocalDiscrepancy P C| ≤
      max (normLocalDiscrepancy P A) (-normLocalDiscrepancy P B) + setBracketWeight A B := by
  rw [abs_le]
  exact ⟨by linarith [neg_normLocalDiscrepancy_le_add_of_subset P hAC hCB hB,
      le_max_right (normLocalDiscrepancy P A) (-normLocalDiscrepancy P B)],
    by linarith [normLocalDiscrepancy_le_add_of_subset P hAC hCB hB,
      le_max_left (normLocalDiscrepancy P A) (-normLocalDiscrepancy P B)]⟩

/-- Symmetric two-sided sandwich bound on `|normLocalDiscrepancy P C|`. -/
theorem abs_normLocalDiscrepancy_le_max_abs_add (P : Fin n → Fin d → ℝ) {A B C : Set (Fin d → ℝ)}
    (hAC : A ⊆ C) (hCB : C ⊆ B) (hB : volume B ≠ ⊤) :
    |normLocalDiscrepancy P C| ≤
      max |normLocalDiscrepancy P A| |normLocalDiscrepancy P B| + setBracketWeight A B :=
  (abs_normLocalDiscrepancy_le_max_add P hAC hCB hB).trans
    (add_le_add_left (max_le_max (le_abs_self _) (neg_le_abs _)) _)

/-- One-sided bracketing sandwich bound for a general set system: every point set has
normalized discrepancy bounded by the maximum of the endpoint discrepancies over a
$\delta$-bracketing cover plus $\delta$. -/
theorem discrepancy_le_of_isSetBracketingCover (P : Fin n → Fin d → ℝ)
    {𝓕 : Set (Set (Fin d → ℝ))} {δ η : ℝ} {ℬ : Finset (Set (Fin d → ℝ) × Set (Fin d → ℝ))}
    (hℬ : IsSetBracketingCover 𝓕 δ ℬ) (hfin : ∀ B ∈ 𝓕, volume B ≠ ⊤) (hηδ : 0 ≤ η + δ)
    (h_lo : ∀ p ∈ ℬ, normLocalDiscrepancy P p.1 ≤ η)
    (h_hi : ∀ p ∈ ℬ, -normLocalDiscrepancy P p.2 ≤ η) : discrepancy P 𝓕 ≤ η + δ := by
  refine discrepancy_le_of_forall P hηδ fun C hC ↦ ?_
  rcases hℬ.2 C hC with ⟨p, hp, hCp⟩; have hp' := hℬ.1 p hp
  linarith [abs_normLocalDiscrepancy_le_max_add P hCp.2.1 hCp.2.2 (hfin p.2 hp'.right_mem),
    max_le (h_lo p hp) (h_hi p hp), hp'.weight_le]

/-- One-sided bracketing sandwich bound for `starDiscrepancy` using a corner-space cover. -/
theorem starDiscrepancy_le_add_of_isBracketingCover (P : Fin n → Fin d → ℝ) {δ η : ℝ}
    {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))} (hℬ : IsBracketingCover d δ ℬ)
    (h_lo : ∀ p ∈ ℬ, normLocalDiscrepancy P (anchoredBox p.1) ≤ η)
    (h_hi : ∀ p ∈ ℬ, -normLocalDiscrepancy P (anchoredBox p.2) ≤ η) :
    starDiscrepancy P ≤ η + δ := by
  have hpoint : ∀ C ∈ anchoredBoxes d, |normLocalDiscrepancy P C| ≤ η + δ := by
    intro C hC; rcases mem_anchoredBoxes_iff.mp hC with ⟨z, hz, rfl⟩
    rcases Set.mem_iUnion₂.mp (hℬ.2 hz) with ⟨p, hp, hzp⟩
    have hB : volume (anchoredBox p.2) ≠ ⊤ := volume_ne_top_of_subset_closedUnitCube
      (anchoredBox_subset_closedUnitCube (hℬ.1 p hp).right_mem_closedUnitCube)
    linarith [abs_normLocalDiscrepancy_le_max_add P (anchoredBox_mono hzp.1)
      (anchoredBox_mono hzp.2) hB, max_le (h_lo p hp) (h_hi p hp),
      (hℬ.1 p hp).isSetDeltaBracket_anchoredBoxes.weight_le]
  rcases anchoredBoxes_nonempty d with ⟨C₀, hC₀⟩
  exact discrepancy_le_of_forall P ((abs_nonneg _).trans (hpoint C₀ hC₀)) hpoint

/-- Two-sided bracketing sandwich bound for `starDiscrepancy`. -/
theorem starDiscrepancy_le_add_of_abs_le (P : Fin n → Fin d → ℝ) {δ η : ℝ}
    {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))} (hℬ : IsBracketingCover d δ ℬ)
    (h_end : ∀ p ∈ ℬ, |normLocalDiscrepancy P (anchoredBox p.1)| ≤ η ∧
      |normLocalDiscrepancy P (anchoredBox p.2)| ≤ η) : starDiscrepancy P ≤ η + δ :=
  starDiscrepancy_le_add_of_isBracketingCover P hℬ
    (fun p hp ↦ (le_abs_self _).trans (h_end p hp).1)
    (fun p hp ↦ (neg_le_abs _).trans (h_end p hp).2)

/-- Half-tolerance bracketing sandwich bound: an `(ε / 2)`-bracketing cover with one-sided
endpoint discrepancies `≤ ε / 2` implies `starDiscrepancy P ≤ ε`. -/
theorem starDiscrepancy_le_of_isBracketingCover (P : Fin n → Fin d → ℝ) {ε : ℝ}
    {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))} (hℬ : IsBracketingCover d (ε / 2) ℬ)
    (h_lo : ∀ p ∈ ℬ, normLocalDiscrepancy P (anchoredBox p.1) ≤ ε / 2)
    (h_hi : ∀ p ∈ ℬ, -normLocalDiscrepancy P (anchoredBox p.2) ≤ ε / 2) :
    starDiscrepancy P ≤ ε := by
  linarith [starDiscrepancy_le_add_of_isBracketingCover P hℬ h_lo h_hi]
end SandwichBounds

/-! ### 3. Conditional HNWW Implication (Eq. (1)) -/

section ConditionalHNWW
/-- Conditional inverse-discrepancy implication: if $d^*_\infty(n, d) \le C \sqrt{d / n}$ for all
$n \ge 1$, then $n^*_\infty(\varepsilon, d) \le \lceil C^2 d \varepsilon^{-2} \rceil$. -/
theorem invStarDiscrepancy_le_ceil_of_minStarDiscrepancy_le {d : ℕ} {C ε : ℝ}
    (hd : 1 ≤ d) (hC : 0 < C) (hε : 0 < ε)
    (h_disc : ∀ n : ℕ, 1 ≤ n → minStarDiscrepancy n d ≤ C * Real.sqrt ((d : ℝ) / (n : ℝ))) :
    invStarDiscrepancy ε d ≤ (⌈C ^ 2 * (d : ℝ) * ε⁻¹ ^ 2⌉₊ : ℕ∞) := by
  set n₀ : ℕ := ⌈C ^ 2 * (d : ℝ) * ε⁻¹ ^ 2⌉₊
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn₀_pos : 1 ≤ n₀ := Nat.ceil_pos.mpr (by positivity)
  have hdiv : (d : ℝ) / (n₀ : ℝ) ≤ (ε / C) ^ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn₀_pos),
      show (ε / C) ^ 2 * (n₀ : ℝ) = (n₀ : ℝ) * ε ^ 2 / C ^ 2 by ring, le_div_iff₀ (by positivity)]
    have hmul : C ^ 2 * (d : ℝ) ≤ (n₀ : ℝ) * ε ^ 2 :=
      calc C ^ 2 * (d : ℝ) = (C ^ 2 * (d : ℝ) * ε⁻¹ ^ 2) * ε ^ 2 := by field_simp [hε.ne']
        _ ≤ (n₀ : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    linarith
  refine invStarDiscrepancy_le hn₀_pos ((h_disc n₀ hn₀_pos).trans ?_)
  have hsqrt := (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
  exact (mul_le_mul_of_nonneg_left hsqrt hC.le).trans_eq (mul_div_cancel₀ ε hC.ne')

theorem invStarDiscrepancy_ne_top_of_minStarDiscrepancy_le {d : ℕ} {C ε : ℝ}
    (hd : 1 ≤ d) (hC : 0 < C) (hε : 0 < ε)
    (h_disc : ∀ n : ℕ, 1 ≤ n → minStarDiscrepancy n d ≤ C * Real.sqrt ((d : ℝ) / (n : ℝ))) :
    invStarDiscrepancy ε d ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (invStarDiscrepancy_le_ceil_of_minStarDiscrepancy_le hd hC hε h_disc)

theorem invStarDiscrepancy_toNat_le_ceil_of_minStarDiscrepancy_le {d : ℕ} {C ε : ℝ}
    (hd : 1 ≤ d) (hC : 0 < C) (hε : 0 < ε)
    (h_disc : ∀ n : ℕ, 1 ≤ n → minStarDiscrepancy n d ≤ C * Real.sqrt ((d : ℝ) / (n : ℝ))) :
    (invStarDiscrepancy ε d).toNat ≤ ⌈C ^ 2 * (d : ℝ) * ε⁻¹ ^ 2⌉₊ :=
  ENat.toNat_le_of_le_natCast
    (invStarDiscrepancy_le_ceil_of_minStarDiscrepancy_le hd hC hε h_disc)
end ConditionalHNWW

/-! ### 4. Product Uniform Measure, Strict Hoeffding Bounds, and Equation (2) -/

section ProbabilityAndHoeffding
/-- Uniform Lebesgue probability measure on the closed unit cube $[0, 1]^d$. -/
noncomputable def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.restrict (closedUnitCube d)

theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = volume.restrict (closedUnitCube d) := rfl

instance instIsProbabilityMeasureUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) :=
  ⟨by rw [unitCubeMeasure_def, Measure.restrict_apply_univ, volume_closedUnitCube]⟩

/-- Product uniform probability measure $(\lambda^d)^{\otimes n}$ on $([0, 1]^d)^n$. -/
noncomputable def sampleCubeMeasure (n d : ℕ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun _ : Fin n ↦ unitCubeMeasure d

theorem sampleCubeMeasure_def (n d : ℕ) :
    sampleCubeMeasure n d = Measure.pi fun _ : Fin n ↦ unitCubeMeasure d := rfl

instance instIsProbabilityMeasureSampleCubeMeasure (n d : ℕ) :
    IsProbabilityMeasure (sampleCubeMeasure n d) := by
  rw [sampleCubeMeasure_def]; infer_instance

theorem unitCubeMeasure_apply_of_subset {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : MeasurableSet B) (hsub : B ⊆ closedUnitCube d) : unitCubeMeasure d B = volume B := by
  rw [unitCubeMeasure_def, Measure.restrict_apply hB, Set.inter_eq_left.mpr hsub]

theorem unitCubeMeasure_real_apply_of_subset {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : MeasurableSet B) (hsub : B ⊆ closedUnitCube d) :
    (unitCubeMeasure d).real B = volume.real B := by
  rw [measureReal_def, measureReal_def, unitCubeMeasure_apply_of_subset hB hsub]

theorem integral_indicator_one_unitCubeMeasure {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : MeasurableSet B) (hsub : B ⊆ closedUnitCube d) :
    ∫ x, B.indicator (1 : (Fin d → ℝ) → ℝ) x ∂unitCubeMeasure d = volume.real B := by
  rw [integral_indicator_one hB, unitCubeMeasure_real_apply_of_subset hB hsub]

theorem sampleCubeMeasure_closedUnitCube (n d : ℕ) :
    sampleCubeMeasure n d {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ closedUnitCube d} = 1 := by
  rw [show {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ closedUnitCube d} =
        Set.pi Set.univ fun _ : Fin n ↦ closedUnitCube d by ext P; simp,
    sampleCubeMeasure_def, Measure.pi_pi]
  exact Finset.prod_eq_one fun _ _ ↦ by
    rw [unitCubeMeasure_apply_of_subset (measurableSet_closedUnitCube d) subset_rfl,
      volume_closedUnitCube]

/-- If `sampleCubeMeasure n d E < 1`, there exists `P ∈ ([0, 1]^d)^n` outside `E`. -/
theorem exists_mem_closedUnitCube_notMem_of_measure_lt_one {n d : ℕ}
    {E : Set (Fin n → Fin d → ℝ)} (hE : sampleCubeMeasure n d E < 1) :
    ∃ P : Fin n → Fin d → ℝ, (∀ k, P k ∈ closedUnitCube d) ∧ P ∉ E := by
  by_contra! hall
  exact hE.not_ge ((sampleCubeMeasure_closedUnitCube n d) ▸ measure_mono hall)

private lemma bernoulli_mgf_lt_of_pos {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs : 0 < s) :
    (1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p)) < Real.exp (s ^ 2 / 8) := by
  have hden_pos : ∀ u : ℝ, 0 < 1 - p + p * Real.exp u := fun u ↦ by
    have : 0 < 1 - p := sub_pos.mpr hp1; positivity
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 8 + u * p - Real.log (1 - p + p * Real.exp u)
  let q : ℝ → ℝ := fun u ↦ p * Real.exp u / (1 - p + p * Real.exp u)
  let g' : ℝ → ℝ := fun u ↦ u / 4 + p - q u
  have hden_d : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - p + p * Real.exp t) (p * Real.exp u) u :=
    fun u ↦ by simpa using ((Real.hasDerivAt_exp u).const_mul p).const_add (1 - p)
  have hg_d : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 8) (u / 4) u := by
      convert (hasDerivAt_pow 2 u).div_const 8 using 1; ring
    exact (h1.add (by simpa using (hasDerivAt_id u).mul_const p)).sub
      ((hden_d u).log (hden_pos u).ne')
  have hq_d : ∀ u : ℝ, HasDerivAt q (q u * (1 - q u)) u := fun u ↦ by
    convert ((Real.hasDerivAt_exp u).const_mul p).div (hden_d u) (hden_pos u).ne' using 1
    have hdne := (hden_pos u).ne'; dsimp only [q]; field_simp [hdne]
  have hg'_d : ∀ u : ℝ, HasDerivAt g' ((q u - 1 / 2) ^ 2) u := fun u ↦ by
    convert (((hasDerivAt_id' u).div_const 4).add_const p).sub (hq_d u) using 1; ring
  have hg'_mono : Monotone g' := monotone_of_deriv_nonneg
    (fun u ↦ (hg'_d u).differentiableAt) (fun u ↦ by rw [(hg'_d u).deriv]; positivity)
  have hg'0 : g' 0 = 0 := by
    simp only [g', q, Real.exp_zero, mul_one, zero_div, zero_add]
    rw [show 1 - p + p = 1 by ring, div_one, sub_self]
  have hg'_pos : ∀ u : ℝ, 0 < u → 0 < g' u := by
    intro u hu; by_contra hle; push Not at hle
    have hzero : ∀ t ∈ Set.Icc (0 : ℝ) u, g' t = 0 := fun t ⟨ht0, htu⟩ ↦
      le_antisymm ((hg'_mono htu).trans hle) (hg'0 ▸ hg'_mono ht0)
    have hq_eq : ∀ t ∈ Set.Ioo (0 : ℝ) u, p * Real.exp t = 1 - p := fun t ht ↦ by
      have hloc : g' =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioo 0 u, Ioo_mem_nhds ht.1 ht.2, fun x hx ↦ hzero x ⟨hx.1.le, hx.2.le⟩⟩
      have hsq : (q t - 1 / 2) ^ 2 = 0 :=
        (hg'_d t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc)
      have hqt : q t = 1 / 2 := by nlinarith
      dsimp only [q] at hqt; rw [div_eq_iff (hden_pos t).ne'] at hqt; linarith
    have heq := Real.exp_injective (mul_left_cancel₀ hp0.ne'
      ((hq_eq (u / 3) ⟨by linarith, by linarith⟩).trans
        (hq_eq (2 * u / 3) ⟨by linarith, by linarith⟩).symm))
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hs
    (fun u _ ↦ (hg_d u).continuousAt.continuousWithinAt) (fun u _ ↦ hg_d u)
  have hgs : 0 < g s := by
    rw [show g 0 = 0 by simp [g, show 1 - p + p = 1 by ring], sub_zero, sub_zero] at hslope
    have : g s = g' c * s := by rw [hslope]; field_simp [hs.ne']
    exact this ▸ mul_pos (hg'_pos c hc.1) hs
  rw [show (1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p)) =
      Real.exp (-s * p) * (1 - p + p * Real.exp s) by
    rw [show Real.exp (s * (1 - p)) = Real.exp (-s * p) * Real.exp s by
      rw [← Real.exp_add]; congr 1; ring]; ring]
  calc Real.exp (-s * p) * (1 - p + p * Real.exp s)
      = Real.exp (-s * p) * Real.exp (Real.log (1 - p + p * Real.exp s)) := by
        rw [Real.exp_log (hden_pos s)]
    _ < Real.exp (-s * p) * Real.exp (s ^ 2 / 8 + s * p) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by dsimp only [g] at hgs; linarith))
          (Real.exp_pos _)
    _ = Real.exp (s ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring

/-- Strict Bernoulli MGF inequality: for all $p \in [0, 1]$ and $s \ne 0$,
$(1 - p) e^{-sp} + p e^{s(1 - p)} < e^{s^2 / 8}$. -/
theorem bernoulli_mgf_lt_exp_sq_div_eight {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : s ≠ 0) :
    (1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p)) < Real.exp (s ^ 2 / 8) := by
  have hs2 : 0 < s ^ 2 / 8 := by positivity
  rcases hp0.eq_or_lt with rfl | hp0'; · simpa using Real.one_lt_exp_iff.mpr hs2
  rcases hp1.eq_or_lt with rfl | hp1'; · simpa using Real.one_lt_exp_iff.mpr hs2
  rcases hs.lt_or_gt with hlt | hgt
  · convert bernoulli_mgf_lt_of_pos (p := 1 - p) (s := -s) (sub_pos.mpr hp1')
      (sub_lt_self 1 hp0') (neg_pos.mpr hlt) using 1
    · rw [show -(-s) * (1 - p) = s * (1 - p) by ring,
        show (-s) * (1 - (1 - p)) = -s * p by ring]; ring
    · ring_nf
  · exact bernoulli_mgf_lt_of_pos hp0' hp1' hgt

/-- Strict sub-Gaussian MGF bound for a centered indicator $\mathbf{1}_B - \lambda^d(B)$ on
`unitCubeMeasure d`. -/
theorem integral_exp_mul_indicator_sub_lt {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : MeasurableSet B) (hsub : B ⊆ closedUnitCube d) {s : ℝ} (hs : s ≠ 0) :
    ∫ x, Real.exp (s * (B.indicator (1 : (Fin d → ℝ) → ℝ) x - volume.real B))
      ∂unitCubeMeasure d < Real.exp (s ^ 2 / 8) := by
  set p : ℝ := volume.real B
  have hfun : (fun x : Fin d → ℝ ↦ Real.exp (s * (B.indicator (1 : (Fin d → ℝ) → ℝ) x - p))) =
      fun x ↦ B.indicator (fun _ ↦ Real.exp (s * (1 - p))) x +
        Bᶜ.indicator (fun _ ↦ Real.exp (-s * p)) x := by
    ext x; by_cases hx : x ∈ B <;> simp [hx, mul_neg]
  rw [hfun, integral_add ((integrable_indicator_iff hB).mpr integrableOn_const)
    ((integrable_indicator_iff hB.compl).mpr integrableOn_const),
    integral_indicator_const _ hB, integral_indicator_const _ hB.compl, smul_eq_mul, smul_eq_mul,
    probReal_compl_eq_one_sub hB, unitCubeMeasure_real_apply_of_subset hB hsub, add_comm]
  exact bernoulli_mgf_lt_exp_sq_div_eight measureReal_nonneg
    (volume_real_le_one_of_subset_closedUnitCube hsub) hs

private lemma hasSubgaussianMGF_localDiscrepancy {n d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : MeasurableSet B) (hsub : B ⊆ closedUnitCube d) :
    HasSubgaussianMGF (fun P : Fin n → Fin d → ℝ ↦ Discrepancy.localDiscrepancy P B)
      (n * (1 / 4 : ℝ≥0)) (sampleCubeMeasure n d) := by
  let f : (Fin d → ℝ) → ℝ := fun x ↦ B.indicator (1 : (Fin d → ℝ) → ℝ) x - volume.real B
  have hf_meas : Measurable f := (measurable_const.indicator hB).sub measurable_const
  let X : Fin n → (Fin n → Fin d → ℝ) → ℝ := fun k P ↦ f (P k)
  have hindep : iIndepFun X (sampleCubeMeasure n d) := by
    rw [sampleCubeMeasure_def]; exact iIndepFun_pi fun _ ↦ hf_meas.aemeasurable
  have hc : ((‖(1 - volume.real B) - (-volume.real B)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext; push_cast; rw [show (1 - volume.real B) - -volume.real B = (1 : ℝ) by ring]; norm_num
  have hsubG : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (X k) (1 / 4 : ℝ≥0) (sampleCubeMeasure n d) := fun k _ ↦ by
    rw [← hc]
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hf_meas.comp (measurable_pi_apply k)).aemeasurable
      (ae_of_all _ fun P ↦ by dsimp only [X, f]; by_cases h : P k ∈ B <;> simp [h]) ?_
    have hint : ∫ P, X k P ∂sampleCubeMeasure n d = ∫ x, f x ∂unitCubeMeasure d := by
      rw [← (measurePreserving_eval (fun _ : Fin n ↦ unitCubeMeasure d) k).map_eq,
        integral_map (measurable_pi_apply k).aemeasurable hf_meas.aestronglyMeasurable]; rfl
    rw [hint]; dsimp only [f]
    have hInt : Integrable (B.indicator (1 : (Fin d → ℝ) → ℝ)) (unitCubeMeasure d) :=
      (integrable_indicator_iff hB).mpr integrableOn_const
    rw [integral_sub hInt (integrable_const _), integral_indicator_one_unitCubeMeasure hB hsub,
      integral_const, probReal_univ, one_smul, sub_self]
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep hsubG
  have heq : (fun P : Fin n → Fin d → ℝ ↦ ∑ k : Fin n, X k P) =
      fun P ↦ Discrepancy.localDiscrepancy P B := by
    ext P; rw [Discrepancy.localDiscrepancy_def, Discrepancy.cast_pointCount_eq_sum_indicator]
    simp [X, f, Finset.sum_sub_distrib]
  rwa [heq, show (∑ _ : Fin n, (1 / 4 : ℝ≥0)) = n * (1 / 4 : ℝ≥0) by
    simp [Finset.sum_const, nsmul_eq_mul]] at hsum

private lemma measureReal_gt_lt_of_subgaussian_finite_range {n d : ℕ} (hn : 1 ≤ n)
    {Y : (Fin n → Fin d → ℝ) → ℝ}
    (hsub : HasSubgaussianMGF Y (n * (1 / 4 : ℝ≥0)) (sampleCubeMeasure n d))
    {vals : Finset ℝ} (hrange : ∀ P, Y P ∈ vals) {t : ℝ} (ht : 0 < t) :
    (sampleCubeMeasure n d).real {P | (n : ℝ) * t < Y P} < Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  classical
  let T : Finset ℝ := vals.filter fun v ↦ (n : ℝ) * t < v
  by_cases hT : T.Nonempty
  · set r : ℝ := T.min' hT
    have hgt : (n : ℝ) * t < r := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    have hsub_ev : {P | (n : ℝ) * t < Y P} ⊆ {P | r ≤ Y P} := fun P hP ↦
      Finset.min'_le T (Y P) (Finset.mem_filter.mpr ⟨hrange P, hP⟩)
    have hsq : ((n : ℝ) * t) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [mul_pos hnr ht]) hgt
    have hexp_lt : -r ^ 2 / (2 * ((n * (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) < -2 * (n : ℝ) * t ^ 2 := by
      have hden : 2 * ((n * (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = (n : ℝ) / 2 := by push_cast; ring
      rw [hden, show -r ^ 2 / ((n : ℝ) / 2) = -2 * r ^ 2 / (n : ℝ) by field_simp [hnr.ne'],
        show -2 * (n : ℝ) * t ^ 2 = -2 * ((n : ℝ) * t) ^ 2 / (n : ℝ) by field_simp [hnr.ne']]
      exact div_lt_div_of_pos_right (by linarith) hnr
    exact ((measureReal_mono hsub_ev).trans
      (hsub.measure_ge_le ((mul_pos hnr ht).trans hgt).le)).trans_lt (Real.exp_lt_exp.mpr hexp_lt)
  · have hemp : {P | (n : ℝ) * t < Y P} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦
      hT ⟨Y P, Finset.mem_filter.mpr ⟨hrange P, hP⟩⟩
    rw [hemp, measureReal_empty]; exact Real.exp_pos _

/-- Strict one-sided upper Hoeffding tail bound:
$\mathbb{P}(\lambda^d(B) - A(P, B) / n > t) < e^{-2 n t^2}$ for $n \ge 1$ and $t > 0$. -/
theorem measureReal_normLocalDiscrepancy_gt_lt {n d : ℕ} (hn : 1 ≤ n) {B : Set (Fin d → ℝ)}
    (hB : MeasurableSet B) (hsub : B ⊆ closedUnitCube d) {t : ℝ} (ht : 0 < t) :
    (sampleCubeMeasure n d).real {P | t < normLocalDiscrepancy P B} <
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show {P : Fin n → Fin d → ℝ | t < normLocalDiscrepancy P B} =
      {P | (n : ℝ) * t < (-fun P ↦ Discrepancy.localDiscrepancy P B) P} by
    ext P; change t < normLocalDiscrepancy P B ↔ (n : ℝ) * t < -Discrepancy.localDiscrepancy P B
    rw [normLocalDiscrepancy_def, ← neg_div, lt_div_iff₀ hnr, mul_comm]]
  classical
  refine measureReal_gt_lt_of_subgaussian_finite_range hn
    (hasSubgaussianMGF_localDiscrepancy hB hsub).neg
    (vals := (Finset.range (n + 1)).image fun m : ℕ ↦ (n : ℝ) * volume.real B - (m : ℝ))
    (fun P ↦ Finset.mem_image.mpr ⟨Discrepancy.pointCount P B,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Discrepancy.pointCount_le P B)),
      by dsimp only [Pi.neg_apply]; rw [Discrepancy.localDiscrepancy_def]; ring⟩) ht

/-- Strict one-sided lower Hoeffding tail bound:
$\mathbb{P}(A(P, B) / n - \lambda^d(B) > t) < e^{-2 n t^2}$ for $n \ge 1$ and $t > 0$. -/
theorem measureReal_neg_normLocalDiscrepancy_gt_lt {n d : ℕ} (hn : 1 ≤ n) {B : Set (Fin d → ℝ)}
    (hB : MeasurableSet B) (hsub : B ⊆ closedUnitCube d) {t : ℝ} (ht : 0 < t) :
    (sampleCubeMeasure n d).real {P | t < -normLocalDiscrepancy P B} <
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show {P : Fin n → Fin d → ℝ | t < -normLocalDiscrepancy P B} =
      {P | (n : ℝ) * t < Discrepancy.localDiscrepancy P B} by
    ext P; change t < -normLocalDiscrepancy P B ↔ (n : ℝ) * t < Discrepancy.localDiscrepancy P B
    rw [normLocalDiscrepancy_def, neg_neg, lt_div_iff₀ hnr, mul_comm]]
  classical
  refine measureReal_gt_lt_of_subgaussian_finite_range hn
    (hasSubgaussianMGF_localDiscrepancy hB hsub)
    (vals := (Finset.range (n + 1)).image fun m : ℕ ↦ (m : ℝ) - (n : ℝ) * volume.real B)
    (fun P ↦ Finset.mem_image.mpr ⟨Discrepancy.pointCount P B,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Discrepancy.pointCount_le P B)),
      (Discrepancy.localDiscrepancy_def P B).symm⟩) ht

/-- `ENNReal` version of `measureReal_normLocalDiscrepancy_gt_lt`. -/
theorem measure_normLocalDiscrepancy_gt_lt {n d : ℕ} (hn : 1 ≤ n) {B : Set (Fin d → ℝ)}
    (hB : MeasurableSet B) (hsub : B ⊆ closedUnitCube d) {t : ℝ} (ht : 0 < t) :
    sampleCubeMeasure n d {P | t < normLocalDiscrepancy P B} <
      ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * t ^ 2)) := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
    (measureReal_normLocalDiscrepancy_gt_lt hn hB hsub ht)

/-- `ENNReal` version of `measureReal_neg_normLocalDiscrepancy_gt_lt`. -/
theorem measure_neg_normLocalDiscrepancy_gt_lt {n d : ℕ} (hn : 1 ≤ n) {B : Set (Fin d → ℝ)}
    (hB : MeasurableSet B) (hsub : B ⊆ closedUnitCube d) {t : ℝ} (ht : 0 < t) :
    sampleCubeMeasure n d {P | t < -normLocalDiscrepancy P B} <
      ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * t ^ 2)) := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
    (measureReal_neg_normLocalDiscrepancy_gt_lt hn hB hsub ht)

/-- Existence of an $n$-point configuration in $[0, 1]^d$ with star discrepancy $\le \varepsilon$
from any $(\varepsilon / 2)$-bracketing cover $\mathcal{B}$ with
$2 |\mathcal{B}| e^{-n \varepsilon^2 / 2} \le 1$. -/
theorem exists_starDiscrepancy_le_of_isBracketingCover {d n : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (hε : 0 < ε) {ℬ : Finset ((Fin d → ℝ) × (Fin d → ℝ))} (hℬ : IsBracketingCover d (ε / 2) ℬ)
    (hcard : 2 * (ℬ.card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 2) ≤ 1) :
    ∃ P : Fin n → Fin d → ℝ, (∀ k, P k ∈ closedUnitCube d) ∧ starDiscrepancy P ≤ ε := by
  have hℬ_ne : ℬ.Nonempty := hℬ.nonempty_of_nonempty ⟨0, zero_mem_closedUnitCube d⟩
  let Elo : (Fin d → ℝ) × (Fin d → ℝ) → Set (Fin n → Fin d → ℝ) :=
    fun p ↦ {P | ε / 2 < normLocalDiscrepancy P (anchoredBox p.1)}
  let Ehi : (Fin d → ℝ) × (Fin d → ℝ) → Set (Fin n → Fin d → ℝ) :=
    fun p ↦ {P | ε / 2 < -normLocalDiscrepancy P (anchoredBox p.2)}
  let E : Set (Fin n → Fin d → ℝ) := ⋃ p ∈ ℬ, (Elo p ∪ Ehi p)
  have hexp_eq : -2 * (n : ℝ) * (ε / 2) ^ 2 = -(n : ℝ) * ε ^ 2 / 2 := by ring
  have hlt_real : (sampleCubeMeasure n d).real E < 1 := by
    have hfin : ∀ p ∈ ℬ, sampleCubeMeasure n d (Elo p) + sampleCubeMeasure n d (Ehi p) ≠ ⊤ :=
      fun p _ ↦ ENNReal.add_ne_top.mpr ⟨measure_ne_top (sampleCubeMeasure n d) (Elo p),
        measure_ne_top (sampleCubeMeasure n d) (Ehi p)⟩
    have hsubadd : (sampleCubeMeasure n d).real E ≤
        ∑ p ∈ ℬ, ((sampleCubeMeasure n d).real (Elo p) + (sampleCubeMeasure n d).real (Ehi p)) := by
      have h1 : sampleCubeMeasure n d E ≤
          ∑ p ∈ ℬ, (sampleCubeMeasure n d (Elo p) + sampleCubeMeasure n d (Ehi p)) :=
        (measure_biUnion_finset_le (μ := sampleCubeMeasure n d) ℬ fun p ↦ Elo p ∪ Ehi p).trans
          (Finset.sum_le_sum fun p _ ↦ measure_union_le (Elo p) (Ehi p))
      have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) h1
      rw [ENNReal.toReal_sum hfin] at h2
      exact h2.trans_eq (Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_add
        (measure_ne_top (sampleCubeMeasure n d) (Elo p))
        (measure_ne_top (sampleCubeMeasure n d) (Ehi p)))
    have hterm : ∀ p ∈ ℬ,
        (sampleCubeMeasure n d).real (Elo p) + (sampleCubeMeasure n d).real (Ehi p) <
          2 * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := fun p hp ↦ by
      have hlo := measureReal_normLocalDiscrepancy_gt_lt hn (measurableSet_anchoredBox p.1)
        (anchoredBox_subset_closedUnitCube (hℬ.1 p hp).left_mem_closedUnitCube) (half_pos hε)
      have hhi := measureReal_neg_normLocalDiscrepancy_gt_lt hn (measurableSet_anchoredBox p.2)
        (anchoredBox_subset_closedUnitCube (hℬ.1 p hp).right_mem_closedUnitCube) (half_pos hε)
      rw [hexp_eq] at hlo hhi; linarith
    have hsum_val : (∑ _ ∈ ℬ, (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 2))) =
        2 * (ℬ.card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith [Finset.sum_lt_sum_of_nonempty hℬ_ne hterm]
  have hlt : sampleCubeMeasure n d E < 1 := by
    rw [← ofReal_measureReal (measure_ne_top (sampleCubeMeasure n d) E), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt_real
  obtain ⟨P, hP_mem, hP_not⟩ := exists_mem_closedUnitCube_notMem_of_measure_lt_one hlt
  refine ⟨P, hP_mem, starDiscrepancy_le_of_isBracketingCover P hℬ ?_ ?_⟩
  · intro p hp; by_contra hgt; exact hP_not (Set.mem_iUnion₂.mpr ⟨p, hp, Or.inl (not_le.mp hgt)⟩)
  · intro p hp; by_contra hgt; exact hP_not (Set.mem_iUnion₂.mpr ⟨p, hp, Or.inr (not_le.mp hgt)⟩)

/-- Unconditional bracketing-entropy upper bound on the inverse star discrepancy for all
$d \in \mathbb{N}$ and $\varepsilon > 0$, with zero $+1$ loss in the ceiling:
$n^*_\infty(\varepsilon, d) \le \lceil (2 / \varepsilon^2)(\ln N_{[\,]}([0, 1]^d, \varepsilon / 2)
+ \ln 2) \rceil$. -/
theorem invStarDiscrepancy_le_ceil_bracketingEntropy (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    invStarDiscrepancy ε d ≤
      (⌈(2 / ε ^ 2) * (bracketingEntropy d (ε / 2) + Real.log 2)⌉₊ : ℕ∞) := by
  obtain ⟨ℬ, hℬ, hcard_eq⟩ :=
    exists_isBracketingCover_card_eq (bracketingNumber_ne_top_of_pos d (half_pos hε))
  have hN_eq : (bracketingNumber d (ε / 2)).toNat = ℬ.card := by
    rw [← hcard_eq, ENat.toNat_natCast]
  have hN_pos : 1 ≤ ℬ.card := (hℬ.nonempty_of_nonempty ⟨0, zero_mem_closedUnitCube d⟩).card_pos
  have hlogN : 0 ≤ Real.log (ℬ.card : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN_pos)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show bracketingEntropy d (ε / 2) = Real.log (ℬ.card : ℝ) by rw [bracketingEntropy_def, hN_eq]]
  set rhs : ℝ := (2 / ε ^ 2) * (Real.log (ℬ.card : ℝ) + Real.log 2)
  set n : ℕ := ⌈rhs⌉₊
  have hn : 1 ≤ n := Nat.ceil_pos.mpr (mul_pos (div_pos two_pos (sq_pos_of_pos hε)) (by linarith))
  have hlog_le : Real.log (2 * (ℬ.card : ℝ)) ≤ (n : ℝ) * ε ^ 2 / 2 := by
    rw [Real.log_mul two_ne_zero (by positivity), add_comm]
    calc Real.log (ℬ.card : ℝ) + Real.log 2
        = rhs * (ε ^ 2 / 2) := by dsimp only [rhs]; field_simp [hε.ne']
      _ ≤ (n : ℝ) * (ε ^ 2 / 2) := mul_le_mul_of_nonneg_right (Nat.le_ceil rhs) (by positivity)
      _ = (n : ℝ) * ε ^ 2 / 2 := by ring
  have hexp : 2 * (ℬ.card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 2) ≤ 1 := by
    have h1 : 2 * (ℬ.card : ℝ) ≤ Real.exp ((n : ℝ) * ε ^ 2 / 2) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (ℬ.card : ℝ))]
      exact Real.exp_le_exp.mpr hlog_le
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; simp [neg_div])
  obtain ⟨P, hP_mem, hP_disc⟩ := exists_starDiscrepancy_le_of_isBracketingCover hn hε hℬ hexp
  exact invStarDiscrepancy_le hn
    ((minStarDiscrepancy_le_of_mem_closedUnitCube hP_mem).trans hP_disc)

/-- Set-system bracketing-entropy variant of `invStarDiscrepancy_le_ceil_bracketingEntropy`. -/
theorem invStarDiscrepancy_le_ceil_setBracketingEntropy (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    invStarDiscrepancy ε d ≤
      (⌈(2 / ε ^ 2) * (setBracketingEntropy (anchoredBoxes d) (ε / 2) + Real.log 2)⌉₊ : ℕ∞) := by
  rw [← bracketingEntropy_eq_setBracketingEntropy_anchoredBoxes]
  exact invStarDiscrepancy_le_ceil_bracketingEntropy d hε

/-- For every dimension $d \in \mathbb{N}$ and tolerance $\varepsilon > 0$,
`invStarDiscrepancy ε d` is finite. -/
theorem invStarDiscrepancy_ne_top_of_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    invStarDiscrepancy ε d ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (invStarDiscrepancy_le_ceil_bracketingEntropy d hε)

/-- Natural-number `.toNat` variant of `invStarDiscrepancy_le_ceil_bracketingEntropy`. -/
theorem invStarDiscrepancy_toNat_le_ceil_bracketingEntropy (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (invStarDiscrepancy ε d).toNat ≤
      ⌈(2 / ε ^ 2) * (bracketingEntropy d (ε / 2) + Real.log 2)⌉₊ :=
  ENat.toNat_le_of_le_natCast (invStarDiscrepancy_le_ceil_bracketingEntropy d hε)

/-- Natural-number `.toNat` variant for `setBracketingEntropy (anchoredBoxes d)`. -/
theorem invStarDiscrepancy_toNat_le_ceil_setBracketingEntropy (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (invStarDiscrepancy ε d).toNat ≤
      ⌈(2 / ε ^ 2) * (setBracketingEntropy (anchoredBoxes d) (ε / 2) + Real.log 2)⌉₊ :=
  ENat.toNat_le_of_le_natCast (invStarDiscrepancy_le_ceil_setBracketingEntropy d hε)
end ProbabilityAndHoeffding

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

private lemma anchoredBox_singleton_volume (x : Fin 1 → ℝ) (hx : 0 ≤ x) :
    volume.real (anchoredBox x) = x 0 := by
  rw [volume_real_anchoredBox hx, cornerVolume_def, Fin.prod_univ_one]

private lemma pointCount_fin1_eq_one (P : Fin 1 → Fin 1 → ℝ) (B : Set (Fin 1 → ℝ))
    (h : P 0 ∈ B) : Discrepancy.pointCount P B = 1 := by
  classical
  rw [Discrepancy.pointCount_eq_card_filter,
    show (Finset.univ.filter fun k : Fin 1 ↦ P k ∈ B) = Finset.univ by
      ext k; fin_cases k
      exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩,
    Finset.card_univ, Fintype.card_fin]

private lemma pointCount_fin1_eq_zero (P : Fin 1 → Fin 1 → ℝ) (B : Set (Fin 1 → ℝ))
    (h : P 0 ∉ B) : Discrepancy.pointCount P B = 0 := by
  classical
  rw [Discrepancy.pointCount_eq_card_filter,
    show (Finset.univ.filter fun k : Fin 1 ↦ P k ∈ B) = ∅ by
      ext k; fin_cases k
      exact ⟨fun hk ↦ (h (Finset.mem_filter.mp hk).2).elim,
        fun hk ↦ (Finset.notMem_empty _ hk).elim⟩,
    Finset.card_empty]

private lemma abs_normLocalDiscrepancy_anchoredBox_le_star {d n : ℕ} (P : Fin n → Fin d → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ closedUnitCube d) :
    |normLocalDiscrepancy P (anchoredBox x)| ≤ starDiscrepancy P := by
  rw [starDiscrepancy_def]
  exact abs_normLocalDiscrepancy_le_discrepancy P
    (mem_anchoredBoxes_iff.mpr ⟨x, hx, rfl⟩) (bddAbove_image_anchoredBoxes P)

/-- Positive witness: the 1-point midpoint `{1 / 2}` in `[0, 1]` has star discrepancy `1 / 2`. -/
theorem starDiscrepancy_singleton_half :
    starDiscrepancy (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 / 2 : ℝ)) = 1 / 2 := by
  let P : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  refine le_antisymm ?_ ?_
  · refine discrepancy_le_of_forall P (by norm_num) fun B hB ↦ ?_
    rcases mem_anchoredBoxes_iff.mp hB with ⟨x, hx, rfl⟩
    have hx0 := mem_closedUnitCube_iff.mp hx 0
    rw [normLocalDiscrepancy_eq_sub P (anchoredBox x) one_ne_zero,
      anchoredBox_singleton_volume x (mem_closedUnitCube_iff_le.mp hx).1]
    have hmem : P 0 ∈ anchoredBox x ↔ (1 / 2 : ℝ) < x 0 := by
      rw [mem_anchoredBox_iff, Fin.forall_fin_one]; norm_num [P]
    by_cases h : (1 / 2 : ℝ) < x 0
    · rw [pointCount_fin1_eq_one P _ (hmem.mpr h), Nat.cast_one, div_one, abs_le]
      constructor <;> linarith
    · rw [pointCount_fin1_eq_zero P _ (mt hmem.mp h), Nat.cast_zero, zero_div, sub_zero, abs_le]
      constructor <;> linarith
  · let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
    have hx : x ∈ closedUnitCube 1 := mem_closedUnitCube_iff.mpr fun _ ↦ by norm_num [x]
    have hnot : P 0 ∉ anchoredBox x := by
      rw [mem_anchoredBox_iff, Fin.forall_fin_one]; norm_num [P, x]
    have hle := abs_normLocalDiscrepancy_anchoredBox_le_star P hx
    rw [normLocalDiscrepancy_eq_sub P (anchoredBox x) one_ne_zero,
      anchoredBox_singleton_volume x (mem_closedUnitCube_iff_le.mp hx).1,
      pointCount_fin1_eq_zero P _ hnot] at hle
    simpa [P, x] using hle

/-- Exact minimal star discrepancy for `n = 1, d = 1`: `minStarDiscrepancy 1 1 = 1 / 2`. -/
theorem minStarDiscrepancy_one_one : minStarDiscrepancy 1 1 = 1 / 2 := by
  refine le_antisymm ?_ (le_minStarDiscrepancy_iff.mpr fun P hP ↦ ?_)
  · exact (minStarDiscrepancy_le_of_mem_closedUnitCube (P := fun _ _ ↦ (1 / 2 : ℝ)) fun _ ↦
      mem_closedUnitCube_iff.mpr fun _ ↦ by norm_num).trans_eq starDiscrepancy_singleton_half
  · set a : ℝ := P 0 0; have ha := mem_closedUnitCube_iff.mp (hP 0) 0
    have hge_a : a ≤ starDiscrepancy P := by
      let x : Fin 1 → ℝ := fun _ ↦ a
      have hx : x ∈ closedUnitCube 1 := mem_closedUnitCube_iff.mpr fun _ ↦ ha
      have hnot : P 0 ∉ anchoredBox x := by
        rw [mem_anchoredBox_iff, Fin.forall_fin_one]; exact fun h ↦ h.2.false
      have hle := abs_normLocalDiscrepancy_anchoredBox_le_star P hx
      rw [normLocalDiscrepancy_eq_sub P (anchoredBox x) one_ne_zero,
        anchoredBox_singleton_volume x (mem_closedUnitCube_iff_le.mp hx).1,
        pointCount_fin1_eq_zero P _ hnot, Nat.cast_zero, zero_div, sub_zero] at hle
      exact (le_abs_self a).trans (by simpa [x] using hle)
    by_cases ha_half : 1 / 2 ≤ a
    · exact ha_half.trans hge_a
    · push Not at ha_half; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set t : ℝ := min 1 (a + δ); have ha_lt_t : a < t := lt_min (by linarith) (by linarith)
      let x : Fin 1 → ℝ := fun _ ↦ t
      have hx : x ∈ closedUnitCube 1 :=
        mem_closedUnitCube_iff.mpr fun _ ↦ ⟨by linarith [ha.1], min_le_left _ _⟩
      have hmemP : P 0 ∈ anchoredBox x := by
        rw [mem_anchoredBox_iff, Fin.forall_fin_one]; exact ⟨ha.1, ha_lt_t⟩
      have hle := abs_normLocalDiscrepancy_anchoredBox_le_star P hx
      rw [normLocalDiscrepancy_eq_sub P (anchoredBox x) one_ne_zero,
        anchoredBox_singleton_volume x (mem_closedUnitCube_iff_le.mp hx).1,
        pointCount_fin1_eq_one P _ hmemP, Nat.cast_one, div_one] at hle
      linarith [(neg_le_abs (t - 1)).trans (by simpa [x] using hle), min_le_right 1 (a + δ)]

/-- Positive witness: `invStarDiscrepancy (1 / 2) 1 = 1`. -/
theorem invStarDiscrepancy_half_one : invStarDiscrepancy (1 / 2) 1 = 1 :=
  le_antisymm (invStarDiscrepancy_le le_rfl minStarDiscrepancy_one_one.le)
    (one_le_invStarDiscrepancy _ _)

/-- Negative witness: `invStarDiscrepancy (1 / 3) 1 > 1` (nontriviality). -/
theorem one_lt_invStarDiscrepancy_third_one : 1 < invStarDiscrepancy (1 / 3) 1 := by
  obtain ⟨_, hle⟩ := exists_minStarDiscrepancy_le_of_ne_top
    (invStarDiscrepancy_ne_top_of_pos 1 (ε := 1 / 3) (by norm_num))
  by_contra hnot
  have heq : invStarDiscrepancy (1 / 3) 1 = 1 :=
    le_antisymm (le_of_not_gt hnot) (one_le_invStarDiscrepancy _ _)
  rw [heq, ENat.toNat_one, minStarDiscrepancy_one_one] at hle; norm_num at hle

/-- Negative-tolerance guard witness: `invStarDiscrepancy (-1) 1 = ⊤` (no `0` junk). -/
theorem invStarDiscrepancy_neg_one_eq_top : invStarDiscrepancy (-1) 1 = ⊤ :=
  invStarDiscrepancy_eq_top_of_neg (by norm_num) 1
end Witnesses

end NumberTheory.BracketingCover
