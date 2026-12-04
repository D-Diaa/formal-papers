module

public import PaperLib.Probability.LogSobolev.BakryEmery
public import PaperLib.Probability.LogSobolev.Herbst
public import PaperLib.Probability.LogSobolev.HolleyStroock
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BakryEmeryLSI
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Univariate Log-Sobolev Inequalities for Strongly Convex Plus Lipschitz Tilts

This module proves one-dimensional logarithmic Sobolev inequalities for strongly convex plus
globally Lipschitz potentials via convex-envelope regularization and Holley--Stroock
perturbation, together with second-derivative tail splitting, quadratic tilts, and witnesses
under standard Lean axioms:

1. **Convex envelope (`convexEnvelope1D`)**: for `c₁`-strongly convex `W` (`0 < c₁`) and
   `L`-Lipschitz `V₂`, `U := W + V₂` has chord defect `≤ L ^ 2 / (2 * c₁)` and a global affine
   minorant attaining `U x₀ - L ^ 2 / (2 * c₁)` at each `x₀`; splitting `W = V₁ - (c₀ / 4) x²`
   writes `-(V₁ + V₂) = -V₀ + b` with `(c₀ / 2)`-strongly convex `V₀` and `b ∈ [-(L² / c₀), 0]`.
2. **Univariate `C¹` and `LogSobolevInequality` bounds**: transporting `bakry_emery_lsi_contDiff`
   across `ℝ ≃L[ℝ] (Fin 1 → ℝ)` (`ContinuousLinearEquiv.funUnique`) and applying
   `entropy_tilted_le_div` yields `C¹` constant `(4 / c₀) * exp (L² / c₀)` and
   `LogSobolevInequality ((2 / c₀) * exp (L² / c₀))`.
3. **Second-derivative tail splitting & quadratic tilts**: for `C²` `ℓ` with `|ℓ''| ≤ C` and
   `-ℓ'' ≥ c₀ > 0` for `|x| ≥ r₀`, splitting `ℓ'' = min ℓ'' (-c₀) + max (ℓ'' + c₀) 0` yields
   `LogSobolevInequality ((2 / c₀) * exp (8 * r₀² * (c₀ + C)² / (π * c₀)))` for all tilts
   `ℓ x - (a / 2) * x² + b * x` (`a ≥ 0`).
4. **Witnesses**: `symmetricGaussianMixtureDensity` is non-log-concave yet satisfies the uniform
   quadratic-tilt LSI, whereas the Cauchy Gibbs measure fails `LogSobolevInequality C` for all `C`.

## Main declarations

* `convexEnvelope1D` (`_def`, `_apply`, `_le_self`, `affine_le_convexEnvelope1D`,
  `convexOn_convexEnvelope1D`), `chord_le_of_strongConvexOn_add_lipschitz`,
  `exists_affine_minorant_of_strongConvexOn_add_lipschitz`,
  `exists_strongConvexOn_add_bounded_of_strongConvexOn_add_lipschitz`.
* `entropy_sq_le_of_strongConvexOn_contDiff1`,
  `entropy_sq_le_of_{tilted_,}strongConvexOn_add_lipschitz_contDiff1`,
  `logSobolevInequality_of_strongConvexOn_add_lipschitz`.
* `exists_strongConvexOn_add_lipschitz_{of_deriv2_tail,quadratic_tilt}`,
  `entropy_sq_le_of_*_logDensity_*_contDiff1`, `logSobolevInequality_of_logDensity_*`.
* `symmetricGaussianMixtureDensity`, `logSobolevInequality_symmetricGaussianMixture`,
  `not_logSobolevInequality_cauchyTilt`, `exists_nonLogConcave_tailLSI_and_not_cauchyLSI`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-! ### Part 1: One-dimensional convex envelope and strong-convex + Lipschitz splitting -/

section ConvexEnvelope1D

/-- The one-dimensional chord-infimum convex envelope of `U : ℝ → ℝ`, defined at `x` as the
infimum of `(1 - t) * U x₁ + t * U x₂` over all chords `x = (1 - t) * x₁ + t * x₂` with
`t ∈ Set.Icc 0 1`. -/
noncomputable def convexEnvelope1D (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf { y : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
    x = (1 - t) * x₁ + t * x₂ ∧ y = (1 - t) * U x₁ + t * U x₂ }

/-- Unapplied definitional equation for `MeasureTheory.Measure.convexEnvelope1D`. -/
theorem convexEnvelope1D_def (U : ℝ → ℝ) :
    convexEnvelope1D U = fun x ↦ sInf { y : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      x = (1 - t) * x₁ + t * x₂ ∧ y = (1 - t) * U x₁ + t * U x₂ } := by
  ext x; rw [convexEnvelope1D]

/-- Applied definitional equation for `MeasureTheory.Measure.convexEnvelope1D`. -/
@[simp, grind =]
theorem convexEnvelope1D_apply (U : ℝ → ℝ) (x : ℝ) :
    convexEnvelope1D U x = sInf { y : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      x = (1 - t) * x₁ + t * x₂ ∧ y = (1 - t) * U x₁ + t * U x₂ } := by
  rw [convexEnvelope1D]

private lemma mem_chordSet_self (U : ℝ → ℝ) (x : ℝ) :
    U x ∈ { y : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      x = (1 - t) * x₁ + t * x₂ ∧ y = (1 - t) * U x₁ + t * U x₂ } :=
  ⟨x, x, 0, ⟨le_rfl, zero_le_one⟩, by ring, by ring⟩

/-- Pointwise upper bound `convexEnvelope1D U x ≤ U x` when the chord set at `x` is bounded below.
-/
theorem convexEnvelope1D_le_self {U : ℝ → ℝ} {x : ℝ}
    (hbdd : BddBelow { y : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      x = (1 - t) * x₁ + t * x₂ ∧ y = (1 - t) * U x₁ + t * U x₂ }) :
    convexEnvelope1D U x ≤ U x :=
  csInf_le hbdd (mem_chordSet_self U x)

private lemma affine_le_chordSet {U : ℝ → ℝ} {a b : ℝ} (hmin : ∀ u : ℝ, a * u + b ≤ U u) (x : ℝ) :
    ∀ y ∈ { y : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      x = (1 - t) * x₁ + t * x₂ ∧ y = (1 - t) * U x₁ + t * U x₂ }, a * x + b ≤ y := by
  rintro y ⟨x₁, x₂, t, ht, rfl, rfl⟩
  nlinarith [hmin x₁, hmin x₂, ht.1, ht.2]

private lemma bddBelow_chordSet_of_affine {U : ℝ → ℝ} {a b : ℝ}
    (hmin : ∀ u : ℝ, a * u + b ≤ U u) (x : ℝ) :
    BddBelow { y : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      x = (1 - t) * x₁ + t * x₂ ∧ y = (1 - t) * U x₁ + t * U x₂ } :=
  ⟨a * x + b, affine_le_chordSet hmin x⟩

/-- Every global affine minorant `u ↦ a * u + b` of `U` lies everywhere below
`convexEnvelope1D U`. -/
theorem affine_le_convexEnvelope1D {U : ℝ → ℝ} {a b : ℝ}
    (hmin : ∀ u : ℝ, a * u + b ≤ U u) (x : ℝ) : a * x + b ≤ convexEnvelope1D U x := by
  rw [convexEnvelope1D_apply]
  exact le_csInf ⟨U x, mem_chordSet_self U x⟩ (affine_le_chordSet hmin x)

private lemma exists_two_point_le_of_fin4 {p v w : Fin 4 → ℝ} {z Y : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hp : ∑ i, w i * p i = z)
    (hv : ∑ i, w i * v i = Y) :
    ∃ i j : Fin 4, ∃ t ∈ Icc (0 : ℝ) 1,
      (1 - t) * p i + t * p j = z ∧ (1 - t) * v i + t * v j ≤ Y := by
  let A : Finset (Fin 4) := Finset.univ.filter fun i ↦ 0 < w i ∧ p i < z
  let B : Finset (Fin 4) := Finset.univ.filter fun i ↦ 0 < w i ∧ z < p i
  by_cases hC : ∃ k : Fin 4, 0 < w k ∧ p k = z ∧ v k ≤ Y
  · obtain ⟨k, _, hpk, hvk⟩ := hC
    exact ⟨k, k, 0, ⟨le_rfl, zero_le_one⟩, by simpa using hpk, by simpa using hvk⟩
  · push Not at hC
    have hsum_pz : ∑ i : Fin 4, w i * (z - p i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hp, sub_self]
    have hsum_vY : ∑ i : Fin 4, w i * (v i - Y) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hv, ← Finset.sum_mul, hw1, one_mul, sub_self]
    have hside_false {s : Fin 4 → ℝ} (hsnn : ∀ i, 0 < w i → 0 ≤ s i)
        (hsum0 : ∑ i, w i * s i = 0) (hs0 : ∀ i, 0 < w i → s i = 0 → p i = z) : False := by
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hw i).eq_or_lt.elim
        (fun h0 ↦ by rw [← h0, zero_mul]) fun hwp ↦ mul_nonneg (hw i) (hsnn i hwp)).mp hsum0
      have hpeq (i : Fin 4) (hwp : 0 < w i) : p i = z :=
        hs0 i hwp ((mul_eq_zero.mp (hall0 i (Finset.mem_univ i))).resolve_left hwp.ne')
      have hall_vY := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hw i).eq_or_lt.elim
        (fun h0 ↦ by rw [← h0, zero_mul])
        fun hwp ↦ mul_nonneg (hw i) (sub_nonneg.mpr (hC i hwp (hpeq i hwp)).le)).mp hsum_vY
      have hw0 : ∑ i : Fin 4, w i = 0 := Finset.sum_eq_zero fun i _ ↦ (hw i).eq_or_lt.elim
        Eq.symm fun hwp ↦ absurd ((mul_eq_zero.mp
          (hall_vY i (Finset.mem_univ i))).resolve_left hwp.ne')
          (sub_pos.mpr (hC i hwp (hpeq i hwp))).ne'
      linarith
    have hA_ne : A.Nonempty := by
      by_contra hne; refine hside_false (s := fun i ↦ p i - z) (fun i hwp ↦ sub_nonneg.mpr
        (not_lt.mp fun hlt ↦ hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwp, hlt⟩⟩))
        (by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hp,
          sub_self]) fun _ _ h ↦ sub_eq_zero.mp h
    have hB_ne : B.Nonempty := by
      by_contra hne; exact hside_false (s := fun i ↦ z - p i) (fun i hwp ↦ sub_nonneg.mpr
        (not_lt.mp fun hlt ↦ hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwp, hlt⟩⟩))
        hsum_pz fun _ _ h ↦ (sub_eq_zero.mp h).symm
    have hsplit {f : Fin 4 → ℝ} (hf0 : ∀ i, w i = 0 → f i = 0)
        (hfz : ∀ i, 0 < w i → p i = z → 0 ≤ f i) : ∑ i ∈ A, f i + ∑ j ∈ B, f j ≤ ∑ i, f i := by
      simp only [A, B, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ (hw i).eq_or_lt.elim (fun h0 ↦ ?_) fun hwp ↦ ?_
      · simp [← h0, hf0 i h0.symm]
      · rcases lt_trichotomy (p i) z with h | rfl | h
        · simp [hwp, h, h.not_gt]
        · simp only [lt_self_iff_false, and_false, ↓reduceIte, add_zero]; exact hfz i hwp rfl
        · simp [hwp, h, h.not_gt]
    let DA : ℝ := ∑ i ∈ A, w i * (z - p i); let DB : ℝ := ∑ j ∈ B, w j * (p j - z)
    have hD_pos : 0 < DA := Finset.sum_pos (fun i hi ↦ mul_pos (Finset.mem_filter.mp hi).2.1
      (sub_pos.mpr (Finset.mem_filter.mp hi).2.2)) hA_ne
    have hD_eq : DA = DB := by
      have hB_neg : ∑ j ∈ B, w j * (z - p j) = -DB := by
        dsimp only [DB]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsumA : ∑ i ∈ A, w i * (z - p i) + ∑ j ∈ B, w j * (z - p j) = ∑ i, w i * (z - p i) := by
        simp only [A, B, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ (hw i).eq_or_lt.elim (fun h0 ↦ by simp [← h0])
          fun hwp ↦ ?_
        rcases lt_trichotomy (p i) z with h | h | h
        · simp [hwp, h, h.not_gt]
        · simp [h]
        · simp [hwp, h, h.not_gt]
      linarith
    have hmin_sum {S : Finset (Fin 4)} {d : Fin 4 → ℝ} (hS : S.Nonempty)
        (hd : ∀ i ∈ S, 0 < d i) :
        ∃ i₀ ∈ S, (∑ i ∈ S, w i * d i) * ((v i₀ - Y) / d i₀) ≤ ∑ i ∈ S, w i * (v i - Y) := by
      obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i ↦ (v i - Y) / d i) hS
      refine ⟨i₀, hi₀, ?_⟩; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦ by
        calc w i * d i * ((v i₀ - Y) / d i₀) ≤ w i * d i * ((v i - Y) / d i) :=
              mul_le_mul_of_nonneg_left (hmin i hi) (mul_nonneg (hw i) (hd i hi).le)
          _ = w i * (v i - Y) := by field_simp [(hd i hi).ne']
    obtain ⟨i₀, hi₀, hA_sum⟩ := hmin_sum hA_ne fun i hi ↦ sub_pos.mpr (Finset.mem_filter.mp hi).2.2
    obtain ⟨j₀, hj₀, hB_sum⟩ := hmin_sum hB_ne fun j hj ↦ sub_pos.mpr (Finset.mem_filter.mp hj).2.2
    have hpi₀ : p i₀ < z := (Finset.mem_filter.mp hi₀).2.2
    have hpj₀ : z < p j₀ := (Finset.mem_filter.mp hj₀).2.2
    let m₀ : ℝ := (v i₀ - Y) / (z - p i₀); let M₀ : ℝ := (v j₀ - Y) / (p j₀ - z)
    have hAB_nonpos : ∑ i ∈ A, w i * (v i - Y) + ∑ j ∈ B, w j * (v j - Y) ≤ 0 :=
      (hsplit (fun _ h0 ↦ by rw [h0, zero_mul])
        fun i hwp h ↦ mul_nonneg (hw i) (sub_nonneg.mpr (hC i hwp h).le)).trans_eq hsum_vY
    have hm_add_M : m₀ + M₀ ≤ 0 := nonpos_of_mul_nonpos_right
      (by calc DA * (m₀ + M₀) = DA * m₀ + DB * M₀ := by rw [← hD_eq]; ring
            _ ≤ ∑ i ∈ A, w i * (v i - Y) + ∑ j ∈ B, w j * (v j - Y) := add_le_add hA_sum hB_sum
            _ ≤ 0 := hAB_nonpos) hD_pos
    let t : ℝ := (z - p i₀) / (p j₀ - p i₀)
    have hden : 0 < p j₀ - p i₀ := sub_pos.mpr (hpi₀.trans hpj₀)
    refine ⟨i₀, j₀, t, ⟨div_nonneg (sub_nonneg.mpr hpi₀.le) hden.le,
      (div_le_one hden).mpr (by linarith)⟩, by dsimp only [t]; field_simp [hden.ne']; ring, ?_⟩
    have hdiff : (1 - t) * v i₀ + t * v j₀ - Y =
        ((z - p i₀) * (p j₀ - z) / (p j₀ - p i₀)) * (m₀ + M₀) := by
      dsimp only [t, m₀, M₀]; field_simp [hden.ne', (sub_pos.mpr hpi₀).ne',
        (sub_pos.mpr hpj₀).ne']; ring
    linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg (sub_nonneg.mpr hpi₀.le)
      (sub_nonneg.mpr hpj₀.le)) hden.le) hm_add_M]

/-- Whenever every chord set of `U : ℝ → ℝ` is bounded below, `convexEnvelope1D U` is convex on
`Set.univ`. -/
theorem convexOn_convexEnvelope1D {U : ℝ → ℝ}
    (hbdd : ∀ x : ℝ, BddBelow { y : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      x = (1 - t) * x₁ + t * x₂ ∧ y = (1 - t) * U x₁ + t * U x₂ }) :
    ConvexOn ℝ univ (convexEnvelope1D U) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]; let z : ℝ := α * x + β * y
  have hcomb (y₁ y₂ : ℝ)
      (hy₁ : y₁ ∈ { u : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
        x = (1 - t) * x₁ + t * x₂ ∧ u = (1 - t) * U x₁ + t * U x₂ })
      (hy₂ : y₂ ∈ { u : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
        y = (1 - t) * x₁ + t * x₂ ∧ u = (1 - t) * U x₁ + t * U x₂ }) :
      convexEnvelope1D U z ≤ α * y₁ + β * y₂ := by
    obtain ⟨a₁, a₂, t₁, ht₁, hax, hay⟩ := hy₁; obtain ⟨b₁, b₂, t₂, ht₂, hby, hby2⟩ := hy₂
    let p : Fin 4 → ℝ := ![a₁, a₂, b₁, b₂]
    let w : Fin 4 → ℝ := ![α * (1 - t₁), α * t₁, β * (1 - t₂), β * t₂]
    have hw (i : Fin 4) : 0 ≤ w i := by
      fin_cases i <;>
        [exact mul_nonneg hα (sub_nonneg.mpr ht₁.2); exact mul_nonneg hα ht₁.1;
         exact mul_nonneg hβ (sub_nonneg.mpr ht₂.2); exact mul_nonneg hβ ht₂.1]
    have hw1 : ∑ i, w i = 1 := by simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linarith
    have hp : ∑ i, w i * p i = z := by simp only [Fin.sum_univ_four, w, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, z]; rw [hax, hby]; ring
    have hv : ∑ i, w i * (U ∘ p) i = α * y₁ + β * y₂ := by
      simp only [Fin.sum_univ_four, w, p, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; rw [hay, hby2]; ring
    obtain ⟨i, j, t, ht, hpt, hvt⟩ := exists_two_point_le_of_fin4 hw hw1 hp hv
    exact (csInf_le (hbdd z) ⟨p i, p j, t, ht, hpt.symm, rfl⟩).trans hvt
  have h1 : ∀ y₂ ∈ { u : ℝ | ∃ x₁ x₂ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      y = (1 - t) * x₁ + t * x₂ ∧ u = (1 - t) * U x₁ + t * U x₂ },
      convexEnvelope1D U z - β * y₂ ≤ α * convexEnvelope1D U x := fun y₂ hy₂ ↦ by
    rcases hα.eq_or_lt with rfl | hα_pos
    · simp only [zero_mul]; linarith [hcomb (U x) y₂ (mem_chordSet_self U x) hy₂]
    · refine (div_le_iff₀' hα_pos).mp (le_csInf ⟨U x, mem_chordSet_self U x⟩ fun y₁ hy₁ ↦ ?_)
      rw [div_le_iff₀' hα_pos]; linarith [hcomb y₁ y₂ hy₁ hy₂]
  rcases hβ.eq_or_lt with hβ0 | hβ_pos
  · have h1y := h1 (U y) (mem_chordSet_self U y); have hα1 : α = 1 := by linarith
    simpa only [z, ← hβ0, hα1, zero_mul, sub_zero, add_zero, one_mul] using h1y
  · have h2 : convexEnvelope1D U z - α * convexEnvelope1D U x ≤ β * convexEnvelope1D U y :=
      (div_le_iff₀' hβ_pos).mp (le_csInf ⟨U y, mem_chordSet_self U y⟩ fun y₂ hy₂ ↦
        (div_le_iff₀' hβ_pos).mpr (by linarith [h1 y₂ hy₂]))
    linarith

/-- Subtracting `a * x ^ 2` shifts the strong-convexity modulus of `V : ℝ → ℝ` by `-2 * a`. -/
theorem strongConvexOn_sub_mul_sq {s : Set ℝ} {V : ℝ → ℝ} {c a : ℝ} (hV : StrongConvexOn s c V) :
    StrongConvexOn s (c - 2 * a) (fun x ↦ V x - a * x ^ 2) := by
  rw [strongConvexOn_iff_convex] at hV ⊢
  exact hV.congr fun x _ ↦ by simp only [Real.norm_eq_abs, sq_abs]; ring

/-- Adding `a * x ^ 2` shifts the strong-convexity modulus of `V : ℝ → ℝ` by `+2 * a`. -/
theorem strongConvexOn_add_mul_sq {s : Set ℝ} {V : ℝ → ℝ} {c a : ℝ} (hV : StrongConvexOn s c V) :
    StrongConvexOn s (c + 2 * a) (fun x ↦ V x + a * x ^ 2) := by
  simpa only [sub_neg_eq_add, neg_mul, mul_neg] using strongConvexOn_sub_mul_sq (a := -a) hV

/-- Adding an affine function `x ↦ a * x + b` preserves strong convexity on `ℝ`. -/
theorem strongConvexOn_add_linear {s : Set ℝ} {V : ℝ → ℝ} {c a b : ℝ} (hV : StrongConvexOn s c V) :
    StrongConvexOn s c (fun x ↦ V x + (a * x + b)) := by
  refine ⟨hV.1, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  have hseg := hV.2 hx hy hα hβ hαβ
  simp only [smul_eq_mul] at hseg ⊢
  have hb : b = (α + β) * b := by rw [hαβ, one_mul]
  linarith

private lemma continuous_of_strongConvexOn_real {V : ℝ → ℝ} {c : ℝ}
    (hV : StrongConvexOn univ c V) : Continuous V := by
  have hVc : ConvexOn ℝ univ fun x : ℝ ↦ V x - (c / 2) * x ^ 2 :=
    (strongConvexOn_iff_convex.mp hV).congr fun x _ ↦ by simp only [Real.norm_eq_abs, sq_abs]
  exact ((continuousOn_univ.mp (hVc.continuousOn isOpen_univ)).add
    (by fun_prop : Continuous fun x : ℝ ↦ (c / 2) * x ^ 2)).congr fun x ↦ by
      dsimp only [Pi.add_apply]; ring

private lemma quad_sub_linear_ge {c a d : ℝ} (hc : 0 < c) :
    -(a ^ 2 / (2 * c)) ≤ (c / 2) * d ^ 2 - a * d := by
  have h0 := div_nonneg (sq_nonneg (c * d - a)) (by positivity : 0 ≤ 2 * c)
  have heq : (c * d - a) ^ 2 / (2 * c) = (c / 2) * d ^ 2 - a * d + a ^ 2 / (2 * c) := by
    field_simp [hc.ne']; ring
  linarith

/-- Uniform chord-excess bound for a `c₁`-strongly convex potential plus an `L`-Lipschitz
perturbation on `ℝ`. -/
theorem chord_le_of_strongConvexOn_add_lipschitz {W V₂ : ℝ → ℝ} {c₁ : ℝ} {L : ℝ≥0}
    (hc₁ : 0 < c₁) (hW : StrongConvexOn univ c₁ W) (hV₂ : LipschitzWith L V₂)
    {x₁ x₂ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    W ((1 - t) * x₁ + t * x₂) + V₂ ((1 - t) * x₁ + t * x₂) ≤
      (1 - t) * (W x₁ + V₂ x₁) + t * (W x₂ + V₂ x₂) + (L : ℝ) ^ 2 / (2 * c₁) := by
  let x : ℝ := (1 - t) * x₁ + t * x₂; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hW_seg := hW.2 (mem_univ x₁) (mem_univ x₂) h1t ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hW_seg
  have hV₂_1 : V₂ x - V₂ x₁ ≤ (L : ℝ) * (t * |x₁ - x₂|) := (le_abs_self _).trans <| by
    simpa only [Real.dist_eq, show x - x₁ = t * (x₂ - x₁) by dsimp only [x]; ring, abs_mul,
      abs_of_nonneg ht.1, abs_sub_comm x₂ x₁] using hV₂.dist_le_mul x x₁
  have hV₂_2 : V₂ x - V₂ x₂ ≤ (L : ℝ) * ((1 - t) * |x₁ - x₂|) := (le_abs_self _).trans <| by
    simpa only [Real.dist_eq, show x - x₂ = (1 - t) * (x₁ - x₂) by dsimp only [x]; ring, abs_mul,
      abs_of_nonneg h1t] using hV₂.dist_le_mul x x₂
  have hV₂_seg : V₂ x ≤ (1 - t) * V₂ x₁ + t * V₂ x₂ + 2 * (L : ℝ) * t * (1 - t) * |x₁ - x₂| := by
    have hadd : V₂ x - ((1 - t) * V₂ x₁ + t * V₂ x₂) =
        (1 - t) * (V₂ x - V₂ x₁) + t * (V₂ x - V₂ x₂) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hV₂_1 h1t, mul_le_mul_of_nonneg_left hV₂_2 ht.1]
  have hcs : 2 * (L : ℝ) * |x₁ - x₂| - (c₁ / 2) * (x₁ - x₂) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / c₁ := by
    have hq := quad_sub_linear_ge hc₁ (a := 2 * (L : ℝ)) (d := |x₁ - x₂|); rw [sq_abs] at hq
    linarith [show (2 * (L : ℝ)) ^ 2 / (2 * c₁) = 2 * (L : ℝ) ^ 2 / c₁ by ring]
  have hprod : t * (1 - t) * (2 * (L : ℝ) * |x₁ - x₂| - (c₁ / 2) * (x₁ - x₂) ^ 2) ≤
      (L : ℝ) ^ 2 / (2 * c₁) :=
    ((mul_le_mul_of_nonneg_left hcs (mul_nonneg ht.1 h1t)).trans
      (mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (t - 1 / 2)] : t * (1 - t) ≤ 1 / 4)
        (by positivity : 0 ≤ 2 * (L : ℝ) ^ 2 / c₁))).trans_eq (by ring)
  linarith

private lemma convexOn_subgradient_1d {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (x₀ : ℝ) :
    ∃ s : ℝ, ∀ u : ℝ, g x₀ + s * (u - x₀) ≤ g u := by
  let S : Set ℝ := { m : ℝ | ∃ a : ℝ, a < x₀ ∧ m = (g x₀ - g a) / (x₀ - a) }
  have hS_ne : S.Nonempty := ⟨(g x₀ - g (x₀ - 1)) / (x₀ - (x₀ - 1)), x₀ - 1, by linarith, rfl⟩
  have hS_bdd : BddAbove S := ⟨(g (x₀ + 1) - g x₀) / (x₀ + 1 - x₀), fun _ ⟨a, ha, h⟩ ↦
    h ▸ hg.slope_mono_adjacent (mem_univ a) (mem_univ (x₀ + 1)) ha (lt_add_one x₀)⟩
  refine ⟨sSup S, fun u ↦ ?_⟩
  rcases lt_trichotomy u x₀ with hu | rfl | hu
  · linarith [(div_le_iff₀ (sub_pos.mpr hu)).mp (le_csSup hS_bdd ⟨u, hu, rfl⟩)]
  · simp
  · have hle : sSup S ≤ (g u - g x₀) / (u - x₀) := csSup_le hS_ne fun _ ⟨a, ha, h⟩ ↦
      h ▸ hg.slope_mono_adjacent (mem_univ a) (mem_univ u) ha hu
    linarith [(le_div_iff₀ (sub_pos.mpr hu)).mp hle]

/-- Global affine minorant attaining `W x₀ + V₂ x₀ - L ^ 2 / (2 * c₁)` at `x₀` for a
`c₁`-strongly convex function `W` plus an `L`-Lipschitz function `V₂`. -/
theorem exists_affine_minorant_of_strongConvexOn_add_lipschitz {W V₂ : ℝ → ℝ} {c₁ : ℝ} {L : ℝ≥0}
    (hc₁ : 0 < c₁) (hW : StrongConvexOn univ c₁ W) (hV₂ : LipschitzWith L V₂) (x₀ : ℝ) :
    ∃ a b : ℝ, (∀ u : ℝ, a * u + b ≤ W u + V₂ u) ∧
      a * x₀ + b = W x₀ + V₂ x₀ - (L : ℝ) ^ 2 / (2 * c₁) := by
  have hg_conv : ConvexOn ℝ univ (fun x ↦ W x - (c₁ / 2) * x ^ 2) :=
    (strongConvexOn_iff_convex.mp hW).congr fun x _ ↦ by simp only [Real.norm_eq_abs, sq_abs]
  obtain ⟨s, hs⟩ := convexOn_subgradient_1d hg_conv x₀
  let a : ℝ := s + c₁ * x₀; let b : ℝ := W x₀ + V₂ x₀ - (L : ℝ) ^ 2 / (2 * c₁) - a * x₀
  refine ⟨a, b, fun u ↦ ?_, by simp only [b]; ring⟩
  have hW_lb : W x₀ + a * (u - x₀) + (c₁ / 2) * (u - x₀) ^ 2 ≤ W u := by
    have h1 := hs u
    linarith [show a * (u - x₀) + (c₁ / 2) * (u - x₀) ^ 2 =
      s * (u - x₀) + (c₁ / 2) * u ^ 2 - (c₁ / 2) * x₀ ^ 2 by dsimp only [a]; ring]
  have hV₂_lb : V₂ x₀ - (L : ℝ) * |u - x₀| ≤ V₂ u := by
    have hlip := hV₂.dist_le_mul x₀ u
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x₀ u] at hlip; linarith [(abs_le.mp hlip).2]
  have hsq : -((L : ℝ) ^ 2 / (2 * c₁)) ≤ (c₁ / 2) * (u - x₀) ^ 2 - (L : ℝ) * |u - x₀| := by
    have hq := quad_sub_linear_ge hc₁ (a := (L : ℝ)) (d := |u - x₀|); rwa [sq_abs] at hq
  linarith [show a * u + b = W x₀ + V₂ x₀ - (L : ℝ) ^ 2 / (2 * c₁) + a * (u - x₀) by
    dsimp only [b]; ring]

/-- The convex envelope gap `(W + V₂) x - convexEnvelope1D (W + V₂) x` lies in
`Set.Icc 0 (L ^ 2 / (2 * c₁))` whenever `W` is `c₁`-strongly convex and `V₂` is `L`-Lipschitz. -/
theorem sub_convexEnvelope1D_mem_Icc_of_strongConvexOn_add_lipschitz {W V₂ : ℝ → ℝ} {c₁ : ℝ}
    {L : ℝ≥0} (hc₁ : 0 < c₁) (hW : StrongConvexOn univ c₁ W) (hV₂ : LipschitzWith L V₂)
    (x : ℝ) :
    (W x + V₂ x) - convexEnvelope1D (fun u ↦ W u + V₂ u) x ∈ Icc 0 ((L : ℝ) ^ 2 / (2 * c₁)) := by
  obtain ⟨a, b, hmin, hat⟩ :=
    exists_affine_minorant_of_strongConvexOn_add_lipschitz hc₁ hW hV₂ x
  have hle := convexEnvelope1D_le_self (bddBelow_chordSet_of_affine hmin x)
  have hge : W x + V₂ x - (L : ℝ) ^ 2 / (2 * c₁) ≤ convexEnvelope1D (fun u ↦ W u + V₂ u) x :=
    hat ▸ affine_le_convexEnvelope1D hmin x
  exact ⟨sub_nonneg.mpr hle, by linarith⟩

/-- **Convex-envelope perturbation decomposition**: for any `c₀`-strongly convex `V₁ : ℝ → ℝ`
(`0 < c₀`) and `L`-Lipschitz `V₂ : ℝ → ℝ`, `-(V₁ + V₂)` splits as `-V₀ + b` where `V₀` is
`(c₀ / 2)`-strongly convex on `Set.univ` and `b` is continuous with values in `[-(L ^ 2 / c₀), 0]`.
-/
theorem exists_strongConvexOn_add_bounded_of_strongConvexOn_add_lipschitz {V₁ V₂ : ℝ → ℝ}
    {c₀ : ℝ} {L : ℝ≥0} (hc₀ : 0 < c₀) (hV₁ : StrongConvexOn univ c₀ V₁)
    (hV₂ : LipschitzWith L V₂) :
    ∃ (V₀ b : ℝ → ℝ), StrongConvexOn univ (c₀ / 2) V₀ ∧ Continuous b ∧
      (∀ x : ℝ, b x ∈ Icc (-(L : ℝ) ^ 2 / c₀) 0) ∧
      (∀ x : ℝ, -(V₁ x + V₂ x) = -V₀ x + b x) := by
  let W : ℝ → ℝ := fun x ↦ V₁ x - (c₀ / 4) * x ^ 2; let U : ℝ → ℝ := fun x ↦ W x + V₂ x
  have hW : StrongConvexOn univ (c₀ / 2) W := by
    simpa only [show c₀ - 2 * (c₀ / 4) = c₀ / 2 by ring] using
      strongConvexOn_sub_mul_sq (a := c₀ / 4) hV₁
  obtain ⟨_, _, hmin, _⟩ :=
    exists_affine_minorant_of_strongConvexOn_add_lipschitz (half_pos hc₀) hW hV₂ 0
  have hconv_env : ConvexOn ℝ univ (convexEnvelope1D U) :=
    convexOn_convexEnvelope1D (bddBelow_chordSet_of_affine hmin)
  let V₀ : ℝ → ℝ := fun x ↦ convexEnvelope1D U x + (c₀ / 4) * x ^ 2
  let b : ℝ → ℝ := fun x ↦ convexEnvelope1D U x - U x
  refine ⟨V₀, b, by simpa only [show 0 + 2 * (c₀ / 4) = c₀ / 2 by ring] using
    strongConvexOn_add_mul_sq (a := c₀ / 4) (strongConvexOn_zero.mpr hconv_env),
    (continuousOn_univ.mp (hconv_env.continuousOn isOpen_univ)).sub
      ((continuous_of_strongConvexOn_real hW).add hV₂.continuous), fun x ↦ ?_,
    fun x ↦ by dsimp only [V₀, b, U, W]; ring⟩
  have hmem := sub_convexEnvelope1D_mem_Icc_of_strongConvexOn_add_lipschitz (half_pos hc₀) hW hV₂ x
  rw [show 2 * (c₀ / 2) = c₀ by ring] at hmem
  exact ⟨by dsimp only [b, U] at hmem ⊢; linarith [hmem.2, neg_div c₀ ((L : ℝ) ^ 2)],
    by dsimp only [b]; linarith [hmem.1]⟩

end ConvexEnvelope1D

/-! ### Part 2: Univariate log-Sobolev inequalities for strongly convex plus Lipschitz tilts -/

section UnivariateLSI

/-- Integrability of `exp (-(V₁ + V₂))` on `ℝ` when `V₁` is `c₀`-strongly convex (`0 < c₀`) and
`V₂` is `L`-Lipschitz. -/
theorem integrable_exp_neg_of_strongConvexOn_add_lipschitz {V₁ V₂ : ℝ → ℝ} {c₀ : ℝ} {L : ℝ≥0}
    (hc₀ : 0 < c₀) (hV₁ : StrongConvexOn univ c₀ V₁) (hV₂ : LipschitzWith L V₂) :
    Integrable (fun x : ℝ ↦ Real.exp (-(V₁ x + V₂ x))) volume := by
  obtain ⟨V₀, b, hV₀_sc, _, hb_mem, heq⟩ :=
    exists_strongConvexOn_add_bounded_of_strongConvexOn_add_lipschitz hc₀ hV₁ hV₂
  refine (integrable_exp_neg_of_strongConvexOn hV₀_sc (half_pos hc₀)).mono'
    (Real.continuous_exp.comp
      ((continuous_of_strongConvexOn_real hV₁).add hV₂.continuous).neg).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), heq x]
  exact Real.exp_le_exp.mpr (by linarith [(hb_mem x).2])

/-- The Gibbs measure `volume.tilted (fun x ↦ -(V₁ x + V₂ x))` is a probability measure whenever
`V₁` is `c₀`-strongly convex (`0 < c₀`) and `V₂` is `L`-Lipschitz. -/
theorem isProbabilityMeasure_tilted_neg_of_strongConvexOn_add_lipschitz {V₁ V₂ : ℝ → ℝ} {c₀ : ℝ}
    {L : ℝ≥0} (hc₀ : 0 < c₀) (hV₁ : StrongConvexOn univ c₀ V₁) (hV₂ : LipschitzWith L V₂) :
    IsProbabilityMeasure ((volume : Measure ℝ).tilted (fun x ↦ -(V₁ x + V₂ x))) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_of_strongConvexOn_add_lipschitz hc₀ hV₁ hV₂)

private lemma tilted_eq_withDensity_of_isProbabilityMeasure {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_int : Integrable (fun x : ℝ ↦ Real.exp (φ x)) volume)
    {μ : Measure ℝ} (hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (φ x))))
    [IsProbabilityMeasure μ] : (volume : Measure ℝ).tilted φ = μ := by
  have hZ1 : ∫ x : ℝ, Real.exp (φ x) ∂volume = 1 := by
    have hofReal : ENNReal.ofReal (∫ x : ℝ, Real.exp (φ x) ∂volume) = ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      have h1 : μ univ = 1 := measure_univ
      rwa [hμ_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      zero_le_one).mp hofReal
  have _ : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (φ x))) :=
    (Real.continuous_exp.comp hφ_cont).measurable.ennreal_ofReal
  rw [Measure.tilted, hZ1]; simp_rw [div_one]; exact hμ_eq.symm

/-- **Univariate `C¹` Bakry--Émery logarithmic Sobolev inequality**: if `V : ℝ → ℝ` is `c`-strongly
convex (`0 < c`) and `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (exp (-V x)))` is a
probability measure, then every `C¹` function `f : ℝ → ℝ` with integrable `f ^ 2`, `f ^ 2 * log
(f ^ 2)`, and `‖fderiv ℝ f ·‖ ^ 2` satisfies
`μ.entropy (fun x ↦ f x ^ 2) ≤ (2 / c) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ`. -/
theorem entropy_sq_le_of_strongConvexOn_contDiff1 {V : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hV : StrongConvexOn univ c V)
    {μ : Measure ℝ} (hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))))
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hdf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) μ) :
    μ.entropy (fun x ↦ f x ^ 2) ≤ (2 / c) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  let e_cle : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  let e_me : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he_mp : MeasurePreserving e_me (volume : Measure ℝ) (volume : Measure (Fin 1 → ℝ)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have he_apply (x : ℝ) : e_me x = e_cle x := rfl
  have he0 (u : Fin 1 → ℝ) : e_cle.symm u = u 0 := rfl
  let V_fin : (Fin 1 → ℝ) → ℝ := fun u ↦ V (e_cle.symm u)
  let ν : Measure (Fin 1 → ℝ) := Measure.map e_me μ
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply e_me.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hV_cont : Continuous V := continuous_of_strongConvexOn_real hV
  have hV_fin_sc : ProbabilityTheory.IsStronglyConvexOn univ V_fin c := by
    rw [ProbabilityTheory.isStronglyConvexOn_def]; intro x _ y _ θ hθ
    have hseg := hV.2 (mem_univ (e_cle.symm x)) (mem_univ (e_cle.symm y)) (sub_nonneg.mpr hθ.2)
      hθ.1 (sub_add_cancel 1 θ)
    simp only [V_fin, he0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      at hseg ⊢; rw [Fin.sum_univ_one]; linarith
  have hν_eq : ν = (volume.restrict univ).withDensity
      (fun u ↦ ENNReal.ofReal (Real.exp (-V_fin u))) := by
    rw [Measure.restrict_univ]; ext s hs
    rw [Measure.map_apply e_me.measurable hs, hμ_eq, withDensity_apply _ (e_me.measurable hs),
      withDensity_apply _ hs, ← he_mp.map_eq, ← lintegral_indicator (e_me.measurable hs),
      ← lintegral_indicator hs, lintegral_map _ e_me.measurable]
    · refine lintegral_congr fun x ↦ ?_
      by_cases hx : e_me x ∈ s
      · rw [Set.indicator_of_mem (show x ∈ e_me ⁻¹' s from hx), Set.indicator_of_mem hx]
        simp only [V_fin, he_apply, e_cle.symm_apply_apply]
      · rw [Set.indicator_of_notMem (show x ∉ e_me ⁻¹' s from hx), Set.indicator_of_notMem hx]
    · exact ((Real.continuous_exp.comp
        (hV_cont.comp e_cle.symm.continuous).neg).measurable.ennreal_ofReal).indicator hs
  let g : (Fin 1 → ℝ) → ℝ := fun u ↦ f (e_cle.symm u)
  have hg_c1 : ContDiff ℝ 1 g := hf.comp e_cle.symm.contDiff
  have hsqg_eq (u : Fin 1 → ℝ) :
      ProbabilityTheory.sqGradNorm g u = ‖fderiv ℝ f (e_cle.symm u)‖ ^ 2 := by
    have hfd : fderiv ℝ g u =
        (fderiv ℝ f (e_cle.symm u)).comp (e_cle.symm : (Fin 1 → ℝ) →L[ℝ] ℝ) :=
      ((hf.differentiable one_ne_zero _).hasFDerivAt.comp u
        e_cle.symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [ProbabilityTheory.sqGradNorm_def, Fin.sum_univ_one, hfd, ContinuousLinearMap.comp_apply,
      show (e_cle.symm : (Fin 1 → ℝ) →L[ℝ] ℝ) (Pi.single 0 (1 : ℝ)) = (1 : ℝ) from rfl]
    have hnorm : ‖fderiv ℝ f (e_cle.symm u)‖ = |fderiv ℝ f (e_cle.symm u) 1| := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ by
        rw [show fderiv ℝ f (e_cle.symm u) v = v * fderiv ℝ f (e_cle.symm u) 1 by
          simp [smul_eq_mul], Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs])
      (by simpa only [Real.norm_eq_abs, norm_one, mul_one] using
        (fderiv ℝ f (e_cle.symm u)).le_opNorm (1 : ℝ))
    rw [hnorm, sq_abs]
  have hmap_int {φ : ℝ → ℝ} (hφ : Continuous φ) : ∫ u, φ (e_cle.symm u) ∂ν = ∫ x, φ x ∂μ :=
    (integral_map e_me.measurable.aemeasurable
      (hφ.comp e_cle.symm.continuous).aestronglyMeasurable).trans
      (integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]; rw [he_apply, e_cle.symm_apply_apply]))
  have hg_grad_cont : Continuous (ProbabilityTheory.sqGradNorm g) := by
    rw [funext fun u ↦ ProbabilityTheory.sqGradNorm_def g u]
    have _ : Continuous (fderiv ℝ g) := hg_c1.continuous_fderiv one_ne_zero; fun_prop
  have hbe := ProbabilityTheory.bakry_emery_lsi_contDiff isOpen_univ convex_univ
    (hV_cont.comp e_cle.symm.continuous).measurable hc hV_fin_sc hν_eq hg_c1
    ((integrable_map_measure (hg_c1.continuous.pow 2).aestronglyMeasurable
      e_me.measurable.aemeasurable).mpr hf2)
    ((integrable_map_measure (Real.continuous_mul_log.comp
      (hg_c1.continuous.pow 2)).aestronglyMeasurable e_me.measurable.aemeasurable).mpr hf2log)
    ((integrable_map_measure hg_grad_cont.aestronglyMeasurable e_me.measurable.aemeasurable).mpr
      (hdf.congr (.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]; rw [hsqg_eq (e_me x), he_apply, e_cle.symm_apply_apply])))
  have hent_eq : ν.entropy (fun u ↦ g u ^ 2) = μ.entropy (fun x ↦ f x ^ 2) := by
    rw [Measure.entropy_def, Measure.entropy_def]; exact congrArg₂ (fun a b ↦ a - b * Real.log b)
      (hmap_int (Real.continuous_mul_log.comp (hf.continuous.pow 2)))
      (hmap_int (hf.continuous.pow 2))
  have hgrad_eq : ∫ u, ProbabilityTheory.sqGradNorm g u ∂ν = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    rw [integral_congr_ae (.of_forall hsqg_eq)]
    exact hmap_int ((hf.continuous_fderiv one_ne_zero).norm.pow 2)
  rwa [← Measure.entropy_def, hent_eq, hgrad_eq] at hbe

private lemma entropy_tilted_le_of_lsi_contDiff1 {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {b : ℝ → ℝ} {c a₀ b₀ : ℝ} (hc : 0 < c) (hb_cont : Continuous b)
    (hb_mem : ∀ x : ℝ, b x ∈ Icc a₀ b₀)
    (hbe : ∀ {g : ℝ → ℝ}, ContDiff ℝ 1 g → Integrable (fun x ↦ g x ^ 2) μ₀ →
      Integrable (fun x ↦ g x ^ 2 * Real.log (g x ^ 2)) μ₀ →
      Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2) μ₀ →
      μ₀.entropy (fun x ↦ g x ^ 2) ≤ (2 / c) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ₀)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf2 : Integrable (fun x ↦ f x ^ 2) (μ₀.tilted b))
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) (μ₀.tilted b))
    (hdf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) (μ₀.tilted b)) :
    (μ₀.tilted b).entropy (fun x ↦ f x ^ 2) ≤
      ((2 / c) * Real.exp (b₀ - a₀)) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(μ₀.tilted b) := by
  have hexp_b : Integrable (fun x : ℝ ↦ Real.exp (b x)) μ₀ :=
    Integrable.of_bound (Real.continuous_exp.comp hb_cont).aestronglyMeasurable (Real.exp b₀)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hb_mem x).2)
  have hZb_pos : 0 < ∫ x : ℝ, Real.exp (b x) ∂μ₀ := integral_exp_pos hexp_b
  have h_tilt_int {g : ℝ → ℝ} (hgm : Continuous g) (hg : Integrable g (μ₀.tilted b)) :
      Integrable g μ₀ := by
    rw [integrable_tilted_iff hexp_b] at hg
    refine (hg.norm.const_mul (Real.exp (-a₀))).mono' hgm.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs]
    calc |g x| = Real.exp (-b x) * (Real.exp (b x) * |g x|) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-a₀) * (Real.exp (b x) * |g x|) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hb_mem x).1)) (by positivity)
  have hf2_0 := h_tilt_int (hf.continuous.pow 2) hf2
  have hf2log_0 := h_tilt_int (Real.continuous_mul_log.comp (hf.continuous.pow 2)) hf2log
  have hdf_0 := h_tilt_int ((hf.continuous_fderiv one_ne_zero).norm.pow 2) hdf
  have hent := entropy_tilted_le_div hb_cont.aestronglyMeasurable
    (.of_forall fun x ↦ (hb_mem x).2) (.of_forall fun _ ↦ sq_nonneg _) hf2_0 hf2log_0
  have hlsi := hbe hf hf2_0 hf2log_0 hdf_0
  have hdir : ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ₀ ≤
      ((∫ y, Real.exp (b y) ∂μ₀) * Real.exp (-a₀)) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(μ₀.tilted b) := by
    have hint_t : Integrable (fun x ↦ (Real.exp (b x) / ∫ y, Real.exp (b y) ∂μ₀) *
        ‖fderiv ℝ f x‖ ^ 2) μ₀ := ((integrable_tilted_iff hexp_b _).mp hdf |>.div_const _).congr
      (.of_forall fun x ↦ by simp only [smul_eq_mul]; ring)
    have hlow : (Real.exp a₀ / ∫ y, Real.exp (b y) ∂μ₀) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ₀ ≤
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(μ₀.tilted b) := by
      rw [← integral_const_mul, integral_tilted]; simp only [smul_eq_mul]
      exact integral_mono (hdf_0.const_mul _) hint_t fun x ↦ mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hb_mem x).1) hZb_pos.le) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hlow (mul_nonneg hZb_pos.le (Real.exp_pos (-a₀)).le)
    rwa [show (∫ y, Real.exp (b y) ∂μ₀) * Real.exp (-a₀) * ((Real.exp a₀ /
        ∫ y, Real.exp (b y) ∂μ₀) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ₀) =
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ₀ by
        rw [Real.exp_neg]; field_simp [hZb_pos.ne', (Real.exp_pos a₀).ne']] at hmul
  have hcoef : (Real.exp b₀ / ∫ x, Real.exp (b x) ∂μ₀) *
      ((2 / c) * ((∫ x, Real.exp (b x) ∂μ₀) * Real.exp (-a₀))) = (2 / c) * Real.exp (b₀ - a₀) := by
    rw [Real.exp_sub, Real.exp_neg]; field_simp [hZb_pos.ne', (Real.exp_pos a₀).ne']
  refine hent.trans ((mul_le_mul_of_nonneg_left (hlsi.trans (mul_le_mul_of_nonneg_left hdir
    (by positivity))) (div_nonneg (Real.exp_pos b₀).le hZb_pos.le)).trans_eq ?_)
  rw [← hcoef]; ring

private lemma entropy_sq_le_of_tilted_strongConvexOn_add_bounded_contDiff1 {V₀ b : ℝ → ℝ}
    {c a₀ b₀ : ℝ} (hc : 0 < c) (hV₀ : StrongConvexOn univ c V₀) (hb_cont : Continuous b)
    (hb_mem : ∀ x : ℝ, b x ∈ Icc a₀ b₀) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x ↦ f x ^ 2) ((volume : Measure ℝ).tilted (fun x ↦ -V₀ x + b x)))
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2))
      ((volume : Measure ℝ).tilted (fun x ↦ -V₀ x + b x)))
    (hdf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2)
      ((volume : Measure ℝ).tilted (fun x ↦ -V₀ x + b x))) :
    ((volume : Measure ℝ).tilted (fun x ↦ -V₀ x + b x)).entropy (fun x ↦ f x ^ 2) ≤
      ((2 / c) * Real.exp (b₀ - a₀)) *
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((volume : Measure ℝ).tilted (fun x ↦ -V₀ x + b x)) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).tilted (fun x ↦ -V₀ x)
  have hexp0 : Integrable (fun x : ℝ ↦ Real.exp (-V₀ x)) volume :=
    integrable_exp_neg_of_strongConvexOn hV₀ hc
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_tilted hexp0
  let Z₀ : ℝ := ∫ x : ℝ, Real.exp (-V₀ x) ∂volume
  have hZ₀_pos : 0 < Z₀ := integral_exp_pos hexp0
  have hV_norm_sc : StrongConvexOn univ c (fun x ↦ V₀ x + Real.log Z₀) := by
    simpa only [zero_mul, zero_add] using strongConvexOn_add_linear (a := 0) (b := Real.log Z₀) hV₀
  have hμ₀_eq : μ₀ = volume.withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-(V₀ x + Real.log Z₀)))) := by
    dsimp only [μ₀, Measure.tilted]; congr with x
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Z₀), Real.exp_log hZ₀_pos, ← div_eq_mul_inv]
  have hμ_tilted : (volume : Measure ℝ).tilted (fun x ↦ -V₀ x + b x) = μ₀.tilted b :=
    (tilted_tilted hexp0 b).symm
  rw [hμ_tilted] at hf2 hf2log hdf ⊢
  exact entropy_tilted_le_of_lsi_contDiff1 hc hb_cont hb_mem
    (fun hg hg2 hg2l hdg ↦
      entropy_sq_le_of_strongConvexOn_contDiff1 hc hV_norm_sc hμ₀_eq hg hg2 hg2l hdg)
    hf hf2 hf2log hdf

/-- **Univariate `C¹` LSI for strongly convex plus Lipschitz tilts (tilted form)**. -/
theorem entropy_sq_le_of_tilted_strongConvexOn_add_lipschitz_contDiff1 {V₁ V₂ : ℝ → ℝ}
    {c₀ : ℝ} {L : ℝ≥0} (hc₀ : 0 < c₀) (hV₁ : StrongConvexOn univ c₀ V₁)
    (hV₂ : LipschitzWith L V₂) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x ↦ f x ^ 2) ((volume : Measure ℝ).tilted (fun x ↦ -(V₁ x + V₂ x))))
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2))
      ((volume : Measure ℝ).tilted (fun x ↦ -(V₁ x + V₂ x))))
    (hdf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2)
      ((volume : Measure ℝ).tilted (fun x ↦ -(V₁ x + V₂ x)))) :
    ((volume : Measure ℝ).tilted (fun x ↦ -(V₁ x + V₂ x))).entropy (fun x ↦ f x ^ 2) ≤
      ((4 / c₀) * Real.exp ((L : ℝ) ^ 2 / c₀)) *
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((volume : Measure ℝ).tilted (fun x ↦ -(V₁ x + V₂ x))) := by
  obtain ⟨V₀, b, hV₀_sc, hb_cont, hb_mem, heq⟩ :=
    exists_strongConvexOn_add_bounded_of_strongConvexOn_add_lipschitz hc₀ hV₁ hV₂
  rw [show (fun x : ℝ ↦ -(V₁ x + V₂ x)) = fun x ↦ -V₀ x + b x from funext heq]
    at hf2 hf2log hdf ⊢
  simpa only [show 2 / (c₀ / 2) = 4 / c₀ by ring, show 0 - (-(L : ℝ) ^ 2 / c₀) = (L : ℝ) ^ 2 / c₀
    by ring] using entropy_sq_le_of_tilted_strongConvexOn_add_bounded_contDiff1 (half_pos hc₀)
      hV₀_sc hb_cont hb_mem hf hf2 hf2log hdf

/-- **Univariate `C¹` LSI for strongly convex plus Lipschitz tilts (normalized density form)**. -/
theorem entropy_sq_le_of_strongConvexOn_add_lipschitz_contDiff1 {V₁ V₂ : ℝ → ℝ}
    {c₀ : ℝ} {L : ℝ≥0} (hc₀ : 0 < c₀) (hV₁ : StrongConvexOn univ c₀ V₁)
    (hV₂ : LipschitzWith L V₂) {μ : Measure ℝ}
    (hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-(V₁ x + V₂ x)))))
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hdf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) μ) :
    μ.entropy (fun x ↦ f x ^ 2) ≤
      ((4 / c₀) * Real.exp ((L : ℝ) ^ 2 / c₀)) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  rw [← tilted_eq_withDensity_of_isProbabilityMeasure
    ((continuous_of_strongConvexOn_real hV₁).add hV₂.continuous).neg
    (integrable_exp_neg_of_strongConvexOn_add_lipschitz hc₀ hV₁ hV₂) hμ_eq] at hf2 hf2log hdf ⊢
  exact entropy_sq_le_of_tilted_strongConvexOn_add_lipschitz_contDiff1 hc₀ hV₁ hV₂ hf hf2 hf2log hdf

/-- **Univariate logarithmic Sobolev inequality for strongly convex plus Lipschitz potentials**. -/
theorem logSobolevInequality_of_strongConvexOn_add_lipschitz {V₁ V₂ : ℝ → ℝ} {c₀ : ℝ}
    {L : ℝ≥0} (hc₀ : 0 < c₀) (hV₁ : StrongConvexOn univ c₀ V₁) (hV₂ : LipschitzWith L V₂) :
    ((volume : Measure ℝ).tilted (fun x ↦ -(V₁ x + V₂ x))).LogSobolevInequality
      ((2 / c₀) * Real.exp ((L : ℝ) ^ 2 / c₀)) := by
  rw [LogSobolevInequality_def]; intro f hf hdf hf2 hf2log
  have h1 := entropy_sq_le_of_tilted_strongConvexOn_add_lipschitz_contDiff1 hc₀ hV₁ hV₂
    (hf.of_le (by exact_mod_cast le_top)) hf2 hf2log hdf.integrable_sq
  rwa [← show 2 * ((2 / c₀) * Real.exp ((L : ℝ) ^ 2 / c₀)) =
    (4 / c₀) * Real.exp ((L : ℝ) ^ 2 / c₀) by ring] at h1

end UnivariateLSI

/-! ### Part 3: Second-derivative tail splitting and quadratic tilt corollaries -/

section SecondDerivativeTailSplitting

private lemma deriv_deriv_eq_iteratedDeriv_two (ℓ : ℝ → ℝ) :
    deriv (deriv ℓ) = iteratedDeriv 2 ℓ := by
  ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- **Second-derivative tail splitting**: if `ℓ : ℝ → ℝ` is `C²` with `|ℓ'' x| ≤ C` everywhere
and `-ℓ'' x ≥ c₀ > 0` for `|x| ≥ r₀` (`r₀ ≥ 0`, `C ≥ 0`), then `-ℓ` splits as `V₁ + V₂` where
`V₁` is `c₀`-strongly convex on `Set.univ` and `V₂` is `(r₀ * (c₀ + C))`-Lipschitz. -/
theorem exists_strongConvexOn_add_lipschitz_of_deriv2_tail {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {c₀ r₀ C : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x) :
    ∃ (V₁ V₂ : ℝ → ℝ),
      StrongConvexOn univ c₀ V₁ ∧
      LipschitzWith ⟨r₀ * (c₀ + C), mul_nonneg hr₀ (add_nonneg hc₀.le hC)⟩ V₂ ∧
      ∀ x : ℝ, V₁ x + V₂ x = -ℓ x := by
  let hneg : ℝ → ℝ := fun u ↦ min (iteratedDeriv 2 ℓ u) (-c₀)
  let hpos : ℝ → ℝ := fun u ↦ max (iteratedDeriv 2 ℓ u + c₀) 0
  have hℓ'_c1 : ContDiff ℝ 1 (deriv ℓ) := hℓ.deriv' (n := 1)
  have hℓ2_cont : Continuous (iteratedDeriv 2 ℓ) := by
    rw [← deriv_deriv_eq_iteratedDeriv_two]; exact (contDiff_one_iff_deriv.mp hℓ'_c1).2
  have hhneg_cont : Continuous hneg := hℓ2_cont.min continuous_const
  have hhpos_cont : Continuous hpos := (hℓ2_cont.add continuous_const).max continuous_const
  have hsum_h (u : ℝ) : hneg u + hpos u = iteratedDeriv 2 ℓ u := by
    dsimp only [hneg, hpos]
    rcases le_total (iteratedDeriv 2 ℓ u) (-c₀) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  let ℓ₁' : ℝ → ℝ := fun x ↦ deriv ℓ 0 + ∫ u in (0 : ℝ)..x, hneg u
  let ℓ₁ : ℝ → ℝ := fun x ↦ ℓ 0 + ∫ t in (0 : ℝ)..x, ℓ₁' t
  let ℓ₂' : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, hpos u
  let ℓ₂ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, ℓ₂' t
  have h_int_hd {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
      HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g u) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hℓ₁'_hd (x : ℝ) : HasDerivAt ℓ₁' (hneg x) x := (h_int_hd hhneg_cont x).const_add (deriv ℓ 0)
  have hℓ₂'_hd (x : ℝ) : HasDerivAt ℓ₂' (hpos x) x := h_int_hd hhpos_cont x
  have hℓ₁_hd (x : ℝ) : HasDerivAt ℓ₁ (ℓ₁' x) x :=
    (h_int_hd (continuous_iff_continuousAt.mpr fun t ↦ (hℓ₁'_hd t).continuousAt) x).const_add (ℓ 0)
  have hℓ₂_hd (x : ℝ) : HasDerivAt ℓ₂ (ℓ₂' x) x :=
    h_int_hd (continuous_iff_continuousAt.mpr fun t ↦ (hℓ₂'_hd t).continuousAt) x
  let V₁ : ℝ → ℝ := fun x ↦ -ℓ₁ x; let V₂ : ℝ → ℝ := fun x ↦ -ℓ₂ x
  have hderiv_V₁ : deriv V₁ = fun t ↦ -ℓ₁' t := funext fun t ↦ (hℓ₁_hd t).fun_neg.deriv
  have hV₁_c2 : ContDiff ℝ 2 V₁ := (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun x ↦ (hℓ₁_hd x).fun_neg.differentiableAt, fun h ↦ by simp at h, by
      rw [hderiv_V₁]; refine contDiff_one_iff_deriv.mpr
        ⟨fun x ↦ (hℓ₁'_hd x).fun_neg.differentiableAt, ?_⟩
      rw [show deriv (fun t ↦ -ℓ₁' t) = fun t ↦ -hneg t from
        funext fun t ↦ (hℓ₁'_hd t).fun_neg.deriv]; exact hhneg_cont.neg⟩
  have hV₁_sc : StrongConvexOn univ c₀ V₁ := strongConvexOn_univ_of_deriv2_ge hV₁_c2 fun x ↦ by
    rw [hderiv_V₁, (hℓ₁'_hd x).fun_neg.deriv]; dsimp only [hneg]
    linarith [min_le_right (iteratedDeriv 2 ℓ x) (-c₀)]
  have hpos_nn (u : ℝ) : 0 ≤ hpos u := le_max_right _ _
  have hpos_zero (u : ℝ) (hu : r₀ ≤ |u|) : hpos u = 0 := max_eq_right (by linarith [htail u hu])
  have hint_le (a b : ℝ) (hab : a ≤ b) : ∫ u in a..b, hpos u ≤ (b - a) * (c₀ + C) :=
    (intervalIntegral.integral_mono_on hab (hhpos_cont.intervalIntegrable a b)
      intervalIntegrable_const fun u _ ↦ max_le (by linarith [(abs_le.mp (hbound u)).2])
      (add_nonneg hc₀.le hC)).trans_eq (by simp; ring)
  have hzero_seg {a b : ℝ} (hab : a ≤ b) (hge : ∀ u ∈ Icc a b, r₀ ≤ |u|) :
      ∫ u in a..b, hpos u = 0 := by rw [intervalIntegral.integral_of_le hab]; exact
    setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hpos_zero u (hge u ⟨hu.1.le, hu.2⟩)
  have hℓ₂'_abs (x : ℝ) : |ℓ₂' x| ≤ r₀ * (c₀ + C) := by
    dsimp only [ℓ₂']
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hx fun u _ ↦ hpos_nn u)]
      rcases le_or_gt x r₀ with hxr | hxr
      · exact (hint_le 0 x hx).trans (by nlinarith [add_nonneg hc₀.le hC])
      · rw [← intervalIntegral.integral_add_adjacent_intervals
            (hhpos_cont.intervalIntegrable 0 r₀) (hhpos_cont.intervalIntegrable r₀ x),
          hzero_seg hxr.le fun u hu ↦ by rw [abs_of_nonneg (hr₀.trans hu.1)]; exact hu.1, add_zero]
        simpa only [sub_zero] using hint_le 0 r₀ hr₀
    · rw [intervalIntegral.integral_symm x 0, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hx fun u _ ↦ hpos_nn u)]
      rcases le_or_gt (-r₀) x with hxr | hxr
      · exact (hint_le x 0 hx).trans (by nlinarith [add_nonneg hc₀.le hC])
      · rw [← intervalIntegral.integral_add_adjacent_intervals
            (hhpos_cont.intervalIntegrable x (-r₀)) (hhpos_cont.intervalIntegrable (-r₀) 0),
          hzero_seg hxr.le fun u hu ↦ by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2],
          zero_add]
        simpa only [zero_sub, neg_neg] using hint_le (-r₀) 0 (neg_nonpos.mpr hr₀)
  let L : ℝ≥0 := ⟨r₀ * (c₀ + C), mul_nonneg hr₀ (add_nonneg hc₀.le hC)⟩
  have hV₂_lip : LipschitzWith L V₂ := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hℓ₂_hd x).fun_neg.differentiableAt)
      fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hℓ₂_hd x).fun_neg.deriv, abs_neg]
    exact hℓ₂'_abs x
  have hzero_const (d : ℝ → ℝ) (h0 : d 0 = 0) (hd : ∀ t : ℝ, HasDerivAt d 0 t) (x : ℝ) :
      d x = 0 := by
    linarith [is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) x 0]
  have hsum_deriv (x : ℝ) : ℓ₁' x + ℓ₂' x = deriv ℓ x := sub_eq_zero.mp <|
    hzero_const (fun t ↦ ℓ₁' t + ℓ₂' t - deriv ℓ t)
      (by dsimp only [ℓ₁', ℓ₂']; simp only [intervalIntegral.integral_same, add_zero, sub_self])
      (fun t ↦ by
        have hℓd : HasDerivAt (deriv ℓ) (iteratedDeriv 2 ℓ t) t := by
          rw [← deriv_deriv_eq_iteratedDeriv_two]
          exact (hℓ'_c1.differentiable one_ne_zero t).hasDerivAt
        simpa only [hsum_h t, sub_self] using ((hℓ₁'_hd t).fun_add (hℓ₂'_hd t)).fun_sub hℓd) x
  have hsum_val (x : ℝ) : ℓ₁ x + ℓ₂ x = ℓ x := sub_eq_zero.mp <|
    hzero_const (fun t ↦ ℓ₁ t + ℓ₂ t - ℓ t)
      (by dsimp only [ℓ₁, ℓ₂]; simp only [intervalIntegral.integral_same, add_zero, sub_self])
      (fun t ↦ by simpa only [hsum_deriv t, sub_self] using ((hℓ₁_hd t).fun_add
        (hℓ₂_hd t)).fun_sub ((hℓ.differentiable (by norm_num)) t).hasDerivAt) x
  exact ⟨V₁, V₂, hV₁_sc, hV₂_lip, fun x ↦ by dsimp only [V₁, V₂]; linarith [hsum_val x]⟩

/-- **Quadratic-tilt stability of second-derivative tail splitting**: for any `a b : ℝ`,
`-ℓ x + (a / 2) * x ^ 2 - b * x` splits as `V₁' + V₂` where `V₁'` is `(c₀ + a)`-strongly convex
on `Set.univ` and `V₂` is `(r₀ * (c₀ + C))`-Lipschitz. -/
theorem exists_strongConvexOn_add_lipschitz_quadratic_tilt {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {c₀ r₀ C : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (a b : ℝ)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x) :
    ∃ (V₁ V₂ : ℝ → ℝ),
      StrongConvexOn univ (c₀ + a) V₁ ∧
      LipschitzWith ⟨r₀ * (c₀ + C), mul_nonneg hr₀ (add_nonneg hc₀.le hC)⟩ V₂ ∧
      ∀ x : ℝ, V₁ x + V₂ x = -ℓ x + (a / 2) * x ^ 2 - b * x := by
  obtain ⟨V₁, V₂, hV₁_sc, hV₂_lip, heq⟩ :=
    exists_strongConvexOn_add_lipschitz_of_deriv2_tail hℓ hc₀ hr₀ hC hbound htail
  exact ⟨fun x ↦ V₁ x + (a / 2) * x ^ 2 + (-b * x + 0), V₂, strongConvexOn_add_linear (a := -b)
    (b := 0) (by simpa only [show c₀ + 2 * (a / 2) = c₀ + a by ring] using
      strongConvexOn_add_mul_sq (a := a / 2) hV₁_sc), hV₂_lip, fun x ↦ by linarith [heq x]⟩

/-- Integrability of `x ↦ exp (ℓ x - (a / 2) * x ^ 2 + b * x)` (`a ≥ 0`) under the
second-derivative tail condition. -/
theorem integrable_exp_quadraticTilt_of_deriv2_tail {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {c₀ r₀ C a : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a) (b : ℝ)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x) :
    Integrable (fun x : ℝ ↦ Real.exp (ℓ x - (a / 2) * x ^ 2 + b * x)) volume := by
  obtain ⟨V₁, V₂, hV₁_sc, hV₂_lip, heq⟩ :=
    exists_strongConvexOn_add_lipschitz_quadratic_tilt hℓ hc₀ hr₀ hC a b hbound htail
  exact (integrable_exp_neg_of_strongConvexOn_add_lipschitz (by linarith) hV₁_sc hV₂_lip).congr
    (.of_forall fun x ↦ congrArg Real.exp (by linarith [heq x]))

/-- Integrability of `exp ∘ ℓ` on `ℝ` under the second-derivative tail condition. -/
theorem integrable_exp_of_deriv2_tail {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) {c₀ r₀ C : ℝ}
    (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x) :
    Integrable (fun x : ℝ ↦ Real.exp (ℓ x)) volume := by
  simpa using integrable_exp_quadraticTilt_of_deriv2_tail hℓ hc₀ hr₀ hC le_rfl 0 hbound htail

/-- The Gibbs measure `volume.tilted ℓ` is a probability measure under the second-derivative tail
condition. -/
theorem isProbabilityMeasure_tilted_of_deriv2_tail {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {c₀ r₀ C : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x) :
    IsProbabilityMeasure ((volume : Measure ℝ).tilted ℓ) :=
  isProbabilityMeasure_tilted (integrable_exp_of_deriv2_tail hℓ hc₀ hr₀ hC hbound htail)

/-- The quadratically tilted Gibbs measure
`volume.tilted (fun x ↦ ℓ x - (a / 2) * x ^ 2 + b * x)` (`a ≥ 0`) is a probability measure
under the second-derivative tail condition. -/
theorem isProbabilityMeasure_tilted_quadraticTilt_of_deriv2_tail {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {c₀ r₀ C a : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a) (b : ℝ)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x) :
    IsProbabilityMeasure
      ((volume : Measure ℝ).tilted (fun x ↦ ℓ x - (a / 2) * x ^ 2 + b * x)) :=
  isProbabilityMeasure_tilted
    (integrable_exp_quadraticTilt_of_deriv2_tail hℓ hc₀ hr₀ hC ha b hbound htail)

private lemma exp_div_le_exp_eight_div_pi {c₀ r₀ C : ℝ} (hc₀ : 0 < c₀) :
    Real.exp ((r₀ * (c₀ + C)) ^ 2 / c₀) ≤
      Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) := by
  refine Real.exp_le_exp.mpr ?_
  have h8 : 1 ≤ 8 / Real.pi := (one_le_div Real.pi_pos).mpr (Real.pi_lt_four.le.trans (by norm_num))
  simpa only [one_mul, mul_pow, show 8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀) =
    (8 / Real.pi) * (r₀ ^ 2 * (c₀ + C) ^ 2 / c₀) by ring] using
      mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ r₀ ^ 2 * (c₀ + C) ^ 2 / c₀)

/-- **Univariate `C¹` LSI for quadratic tilts (tilted form)**. -/
theorem entropy_sq_le_of_tilted_logDensity_quadraticTilt_contDiff1 {ℓ : ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 ℓ) {c₀ r₀ C a : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (b : ℝ) (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x ↦ f x ^ 2)
      ((volume : Measure ℝ).tilted (fun x ↦ ℓ x - (a / 2) * x ^ 2 + b * x)))
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2))
      ((volume : Measure ℝ).tilted (fun x ↦ ℓ x - (a / 2) * x ^ 2 + b * x)))
    (hdf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2)
      ((volume : Measure ℝ).tilted (fun x ↦ ℓ x - (a / 2) * x ^ 2 + b * x))) :
    ((volume : Measure ℝ).tilted (fun x ↦ ℓ x - (a / 2) * x ^ 2 + b * x)).entropy
        (fun x ↦ f x ^ 2) ≤
      ((4 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀))) *
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂
          ((volume : Measure ℝ).tilted (fun x ↦ ℓ x - (a / 2) * x ^ 2 + b * x)) := by
  obtain ⟨V₁, V₂, hV₁_sc, hV₂_lip, heq⟩ :=
    exists_strongConvexOn_add_lipschitz_quadratic_tilt hℓ hc₀ hr₀ hC a b hbound htail
  rw [show (fun x : ℝ ↦ ℓ x - (a / 2) * x ^ 2 + b * x) = fun x ↦ -(V₁ x + V₂ x) from
    funext fun x ↦ by linarith [heq x]] at hf2 hf2log hdf ⊢
  exact (entropy_sq_le_of_tilted_strongConvexOn_add_lipschitz_contDiff1 hc₀
    (hV₁_sc.mono (le_add_of_nonneg_right ha)) hV₂_lip hf hf2 hf2log hdf).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_div_le_exp_eight_div_pi hc₀) (by positivity)) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **Univariate `C¹` LSI under second-derivative tail control (tilted form)**. -/
theorem entropy_sq_le_of_tilted_logDensity_tail_contDiff1 {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {c₀ r₀ C : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x ↦ f x ^ 2) ((volume : Measure ℝ).tilted ℓ))
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) ((volume : Measure ℝ).tilted ℓ))
    (hdf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) ((volume : Measure ℝ).tilted ℓ)) :
    ((volume : Measure ℝ).tilted ℓ).entropy (fun x ↦ f x ^ 2) ≤
      ((4 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀))) *
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂((volume : Measure ℝ).tilted ℓ) := by
  have hfun : (fun x : ℝ ↦ ℓ x - (0 / 2) * x ^ 2 + 0 * x) = ℓ := by ext x; ring
  simpa only [hfun] using entropy_sq_le_of_tilted_logDensity_quadraticTilt_contDiff1
    hℓ hc₀ hr₀ hC le_rfl 0 hbound htail hf (by simpa only [hfun] using hf2)
    (by simpa only [hfun] using hf2log) (by simpa only [hfun] using hdf)

/-- **Univariate `C¹` LSI under second-derivative tail control (normalized density form)**. -/
theorem entropy_sq_le_of_logDensity_tail_contDiff1 {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {c₀ r₀ C : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x)
    {μ : Measure ℝ} (hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (ℓ x))))
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hdf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) μ) :
    μ.entropy (fun x ↦ f x ^ 2) ≤
      ((4 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀))) *
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  rw [← tilted_eq_withDensity_of_isProbabilityMeasure hℓ.continuous
    (integrable_exp_of_deriv2_tail hℓ hc₀ hr₀ hC hbound htail) hμ_eq] at hf2 hf2log hdf ⊢
  exact entropy_sq_le_of_tilted_logDensity_tail_contDiff1
    hℓ hc₀ hr₀ hC hbound htail hf hf2 hf2log hdf

/-- **Univariate `C¹` LSI for normalized density quadratic tilts**. -/
theorem entropy_sq_le_of_logDensity_quadraticTilt_contDiff1 {g : ℝ → ℝ}
    (hg_pos : ∀ θ : ℝ, 0 < g θ) (hℓ : ContDiff ℝ 2 (fun θ ↦ Real.log (g θ)))
    {c₀ r₀ C a : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a) (b : ℝ)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 (fun θ ↦ Real.log (g θ)) x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (fun θ ↦ Real.log (g θ)) x)
    {μ : Measure ℝ}
    (hμ_eq : μ = volume.withDensity (fun θ ↦ ENNReal.ofReal
      ((∫ x : ℝ, g x * Real.exp (-(a / 2) * x ^ 2 + b * x) ∂volume)⁻¹ *
        g θ * Real.exp (-(a / 2) * θ ^ 2 + b * θ))))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hdf : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) μ) :
    μ.entropy (fun x ↦ f x ^ 2) ≤
      ((4 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀))) *
        ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have htilt_eq : (volume : Measure ℝ).tilted
      (fun θ ↦ Real.log (g θ) - (a / 2) * θ ^ 2 + b * θ) = μ := by
    rw [Measure.tilted, hμ_eq]; congr with θ
    have hexp_eq (x : ℝ) : Real.exp (Real.log (g x) - (a / 2) * x ^ 2 + b * x) =
        g x * Real.exp (-(a / 2) * x ^ 2 + b * x) := by
      rw [show Real.log (g x) - (a / 2) * x ^ 2 + b * x = Real.log (g x) +
        (-(a / 2) * x ^ 2 + b * x) by ring, Real.exp_add, Real.exp_log (hg_pos x)]
    simp_rw [hexp_eq, div_eq_inv_mul, mul_assoc]
  rw [← htilt_eq] at hf2 hf2log hdf ⊢
  exact entropy_sq_le_of_tilted_logDensity_quadraticTilt_contDiff1
    hℓ hc₀ hr₀ hC ha b hbound htail hf hf2 hf2log hdf

/-- **Univariate `LogSobolevInequality` for quadratic tilts under second-derivative tail control**.
-/
theorem logSobolevInequality_of_logDensity_quadraticTilt {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {c₀ r₀ C a : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a) (b : ℝ)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x) :
    ((volume : Measure ℝ).tilted (fun x ↦ ℓ x - (a / 2) * x ^ 2 + b * x)).LogSobolevInequality
      ((2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀))) := by
  rw [LogSobolevInequality_def]; intro f hf hdf hf2 hf2log
  have h1 := entropy_sq_le_of_tilted_logDensity_quadraticTilt_contDiff1 hℓ hc₀ hr₀ hC ha b hbound
    htail (hf.of_le (by exact_mod_cast le_top)) hf2 hf2log hdf.integrable_sq
  rwa [← show 2 * ((2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀))) =
    (4 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) by ring] at h1

/-- **Univariate `LogSobolevInequality` under second-derivative tail control**. -/
theorem logSobolevInequality_of_logDensity_tail {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {c₀ r₀ C : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x) :
    ((volume : Measure ℝ).tilted ℓ).LogSobolevInequality
      ((2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀))) := by
  have hfun : (fun x : ℝ ↦ ℓ x - (0 / 2) * x ^ 2 + 0 * x) = ℓ := by ext x; ring
  simpa only [hfun] using
    logSobolevInequality_of_logDensity_quadraticTilt hℓ hc₀ hr₀ hC le_rfl 0 hbound htail

end SecondDerivativeTailSplitting

/-! ### Part 4: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Symmetric bimodal Gaussian mixture probability density
`x ↦ (2 * √(2 * π))⁻¹ * (exp (-(x - 2)² / 2) + exp (-(x + 2)² / 2))`. -/
noncomputable def symmetricGaussianMixtureDensity (x : ℝ) : ℝ :=
  (2 * √(2 * Real.pi))⁻¹ * (Real.exp (-(x - 2) ^ 2 / 2) + Real.exp (-(x + 2) ^ 2 / 2))

/-- Unapplied definitional equation for `MeasureTheory.Measure.symmetricGaussianMixtureDensity`. -/
theorem symmetricGaussianMixtureDensity_def :
    symmetricGaussianMixtureDensity = fun x ↦
      (2 * √(2 * Real.pi))⁻¹ * (Real.exp (-(x - 2) ^ 2 / 2) + Real.exp (-(x + 2) ^ 2 / 2)) := by
  ext x; rw [symmetricGaussianMixtureDensity]

/-- Applied definitional equation for `MeasureTheory.Measure.symmetricGaussianMixtureDensity`. -/
@[simp, grind =]
theorem symmetricGaussianMixtureDensity_apply (x : ℝ) :
    symmetricGaussianMixtureDensity x =
      (2 * √(2 * Real.pi))⁻¹ * (Real.exp (-(x - 2) ^ 2 / 2) + Real.exp (-(x + 2) ^ 2 / 2)) := by
  rw [symmetricGaussianMixtureDensity]

private lemma symmetricGaussianMixtureDensity_pos (x : ℝ) :
    0 < symmetricGaussianMixtureDensity x := by
  rw [symmetricGaussianMixtureDensity_apply]
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

private lemma symmetricGaussianMixtureDensity_eq_half_gaussianPDFReal (x : ℝ) :
    symmetricGaussianMixtureDensity x =
      (1 / 2 : ℝ) * (gaussianPDFReal (-2) 1 x + gaussianPDFReal 2 1 x) := by
  rw [symmetricGaussianMixtureDensity_apply, gaussianPDFReal, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_neg_eq_add]
  rw [show -(x + 2) ^ 2 / 2 = -((x + 2) ^ 2 / 2) by ring,
    show -(x - 2) ^ 2 / 2 = -((x - 2) ^ 2 / 2) by ring]; ring

private lemma log_symmetricGaussianMixtureDensity_eq (x : ℝ) :
    Real.log (symmetricGaussianMixtureDensity x) =
      (-x ^ 2 / 2 + Real.log (Real.cosh (2 * x))) + Real.log (Real.exp (-2) / √(2 * Real.pi)) := by
  have heq : symmetricGaussianMixtureDensity x =
      (Real.exp (-2) / √(2 * Real.pi)) * Real.exp (-x ^ 2 / 2 + Real.log (Real.cosh (2 * x))) := by
    rw [symmetricGaussianMixtureDensity_apply, Real.exp_add, Real.exp_log
        (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh (2 * x))), Real.cosh_eq,
      show Real.exp (-(x - 2) ^ 2 / 2) = Real.exp (-x ^ 2 / 2) * Real.exp (-2) * Real.exp (2 * x)
        by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring,
      show Real.exp (-(x + 2) ^ 2 / 2) = Real.exp (-x ^ 2 / 2) * Real.exp (-2) *
        Real.exp (-(2 * x)) by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]; ring
  rw [heq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring

private lemma contDiff_log_symmetricGaussianMixtureDensity :
    ContDiff ℝ 2 (fun x ↦ Real.log (symmetricGaussianMixtureDensity x)) := by
  rw [funext log_symmetricGaussianMixtureDensity_eq]
  have hlog : ContDiff ℝ 2 (fun x : ℝ ↦ Real.log (Real.cosh (2 * x))) :=
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).log fun x ↦
      (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh (2 * x))).ne'
  exact (((contDiff_id.pow 2).neg.div_const 2).add hlog).add contDiff_const

private lemma iteratedDeriv_two_log_symmetricGaussianMixtureDensity (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ Real.log (symmetricGaussianMixtureDensity t)) x =
      -1 + 4 / Real.cosh (2 * x) ^ 2 := by
  rw [← deriv_deriv_eq_iteratedDeriv_two]
  have hcosh_d (t : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.cosh (2 * u)) (2 * Real.sinh (2 * t)) t :=
    ((Real.hasDerivAt_cosh (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv
      (by simp [mul_comm])
  have hlog_d (t : ℝ) : HasDerivAt (fun u ↦ Real.log (symmetricGaussianMixtureDensity u))
      (-t + 2 * (Real.sinh (2 * t) / Real.cosh (2 * t))) t := by
    rw [funext log_symmetricGaussianMixtureDensity_eq]
    have hsq : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-t) t :=
      (((hasDerivAt_id t).fun_pow 2).fun_neg.div_const 2).congr_deriv (by simp only [id_eq]; ring)
    exact ((hsq.fun_add ((hcosh_d t).log (lt_of_lt_of_le zero_lt_one
      (Real.one_le_cosh _)).ne')).add_const _).congr_deriv (by ring)
  rw [show deriv (fun u ↦ Real.log (symmetricGaussianMixtureDensity u)) =
      fun t ↦ -t + 2 * (Real.sinh (2 * t) / Real.cosh (2 * t)) from funext fun t ↦ (hlog_d t).deriv]
  have hcosh_ne : Real.cosh (2 * x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)).ne'
  have hsinh_d : HasDerivAt (fun u : ℝ ↦ Real.sinh (2 * u)) (2 * Real.cosh (2 * x)) x :=
    ((Real.hasDerivAt_sinh (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv
      (by simp [mul_comm])
  have htot :=
    (hasDerivAt_id x).fun_neg.fun_add ((hsinh_d.fun_div (hcosh_d x) hcosh_ne).const_mul 2)
  rw [show (fun t : ℝ ↦ -t + 2 * (Real.sinh (2 * t) / Real.cosh (2 * t))) =
      fun i ↦ -id i + 2 * (Real.sinh (2 * i) / Real.cosh (2 * i)) from rfl, htot.deriv]
  have hid : Real.cosh (2 * x) ^ 2 - Real.sinh (2 * x) ^ 2 = 1 := by
    simpa [sq] using Real.cosh_sq_sub_sinh_sq (2 * x)
  field_simp [hcosh_ne]; linear_combination 4 * hid

private lemma exp_two_gt : (25 / 4 : ℝ) < Real.exp 2 := by
  have he1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith

/-- **Positive non-log-concave mixture LSI witness**: the symmetric Gaussian mixture
`symmetricGaussianMixtureDensity` satisfies `LogSobolevInequality` (with constant
`4 * exp (196 / π)`) both as a probability measure and under every nonnegative quadratic tilt. -/
theorem logSobolevInequality_symmetricGaussianMixture (a : ℝ) (ha : 0 ≤ a) (b : ℝ) :
    ((volume : Measure ℝ).tilted (fun x ↦ Real.log (symmetricGaussianMixtureDensity x) -
      (a / 2) * x ^ 2 + b * x)).LogSobolevInequality (4 * Real.exp (196 / Real.pi)) := by
  have hbound (x : ℝ) :
      |iteratedDeriv 2 (fun t ↦ Real.log (symmetricGaussianMixtureDensity t)) x| ≤ 3 := by
    rw [iteratedDeriv_two_log_symmetricGaussianMixtureDensity x, abs_le]
    have hle4 : 4 / Real.cosh (2 * x) ^ 2 ≤ 4 :=
      div_le_self (by norm_num) (one_le_pow₀ (Real.one_le_cosh (2 * x)))
    exact ⟨by linarith [show (0 : ℝ) ≤ 4 / Real.cosh (2 * x) ^ 2 by positivity], by linarith⟩
  have htail (x : ℝ) (hx : (1 : ℝ) ≤ |x|) :
      (1 / 2 : ℝ) ≤ -iteratedDeriv 2 (fun t ↦ Real.log (symmetricGaussianMixtureDensity t)) x := by
    rw [iteratedDeriv_two_log_symmetricGaussianMixtureDensity x]
    have hcosh_x : (3 : ℝ) < Real.cosh (2 * x) :=
      (by rw [Real.cosh_eq]; linarith [exp_two_gt, Real.exp_pos (-2 : ℝ)] :
        (3 : ℝ) < Real.cosh 2).trans_le (Real.cosh_le_cosh.mpr (by
          rw [abs_of_pos zero_lt_two, abs_mul, abs_of_pos zero_lt_two]; linarith))
    have hsq : (8 : ℝ) < Real.cosh (2 * x) ^ 2 := by nlinarith
    linarith [(div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith : (4 : ℝ) * 2 <
      1 * Real.cosh (2 * x) ^ 2)]
  have hlsi := logSobolevInequality_of_logDensity_quadraticTilt
    contDiff_log_symmetricGaussianMixtureDensity (c₀ := 1 / 2) (r₀ := 1) (C := 3)
    (by norm_num) zero_le_one (by norm_num) ha b hbound htail
  rwa [show (2 : ℝ) / (1 / 2) = 4 by norm_num, show 8 * (1 : ℝ) ^ 2 * ((1 : ℝ) / 2 + 3) ^ 2 /
    (Real.pi * (1 / 2)) = 196 / Real.pi by ring] at hlsi

private lemma integrable_exp_neg_log_one_add_sq :
    Integrable (fun x : ℝ ↦ Real.exp (-Real.log (1 + x ^ 2))) volume :=
  integrable_inv_one_add_sq.congr (.of_forall fun x ↦ by
    dsimp only; rw [Real.exp_neg, Real.exp_log (by positivity)])

/-- **Negative heavy-tail witness**: the Cauchy Gibbs measure
`volume.tilted (fun x ↦ -Real.log (1 + x ^ 2))` fails `LogSobolevInequality C` for every
constant `C : ℝ`. -/
theorem not_logSobolevInequality_cauchyTilt (C : ℝ) :
    ¬ ((volume : Measure ℝ).tilted (fun x : ℝ ↦ -Real.log (1 + x ^ 2))).LogSobolevInequality
      C := by
  intro hLSI
  let μ : Measure ℝ := (volume : Measure ℝ).tilted (fun x : ℝ ↦ -Real.log (1 + x ^ 2))
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted integrable_exp_neg_log_one_add_sq
  let C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (2 * x)) μ :=
    (hLSI.mono (le_max_left C 0) :
      μ.LogSobolevInequality C').integrable_exp_mul_of_lipschitzWith (K := 1) LipschitzWith.id 2
  have hvol_int := (integrable_tilted_iff integrable_exp_neg_log_one_add_sq
    (fun x ↦ Real.exp (2 * x))).mp hexp_int
  have hge_half : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ici 0) volume := by
    refine hvol_int.integrableOn.mono' measurable_const.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ici fun x (hx : 0 ≤ x) ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num), smul_eq_mul, Real.exp_neg,
      Real.exp_log (by positivity)]
    have hq := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * x)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)]; nlinarith
  exact (by simpa [HasFiniteIntegral] using hge_half.2 : volume (Ici (0 : ℝ)) < ⊤).ne
    Real.volume_Ici

/-- **Domain-authentic non-log-concave vs. heavy-tail separation witness**. -/
theorem exists_nonLogConcave_tailLSI_and_not_cauchyLSI :
    (¬ ConvexOn ℝ univ (fun x : ℝ ↦ -Real.log (symmetricGaussianMixtureDensity x)) ∧
      IsProbabilityMeasure
        (volume.withDensity (fun x ↦ ENNReal.ofReal (symmetricGaussianMixtureDensity x))) ∧
      ∀ a ≥ 0, ∀ b : ℝ,
        ((volume : Measure ℝ).tilted (fun x ↦
          Real.log (symmetricGaussianMixtureDensity x) - (a / 2) * x ^ 2 +
            b * x)).LogSobolevInequality (4 * Real.exp (196 / Real.pi))) ∧
    (IsProbabilityMeasure ((volume : Measure ℝ).tilted (fun x : ℝ ↦ -Real.log (1 + x ^ 2))) ∧
      ∀ C : ℝ, ¬ ((volume : Measure ℝ).tilted (fun x : ℝ ↦
        -Real.log (1 + x ^ 2))).LogSobolevInequality C) := by
  have hnot_conv :
      ¬ ConvexOn ℝ univ (fun x : ℝ ↦ -Real.log (symmetricGaussianMixtureDensity x)) := by
    intro hconv
    have hmid := hconv.2 (mem_univ (-2 : ℝ)) (mem_univ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, show (1 / 2 : ℝ) * (-2) + (1 / 2 : ℝ) * 2 = 0 by norm_num] at hmid
    have hsym : symmetricGaussianMixtureDensity (-2) = symmetricGaussianMixtureDensity 2 := by
      simp only [symmetricGaussianMixtureDensity_apply]; ring_nf
    have hlt : symmetricGaussianMixtureDensity 0 < symmetricGaussianMixtureDensity 2 := by
      simp only [symmetricGaussianMixtureDensity_apply]
      refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (by positivity))
      have he_neg2 : 2 * Real.exp (-2) < 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]; linarith [exp_two_gt]
      rw [show Real.exp (-(0 - 2 : ℝ) ^ 2 / 2) + Real.exp (-(0 + 2 : ℝ) ^ 2 / 2) =
            2 * Real.exp (-2) by norm_num; ring,
        show Real.exp (-(2 - 2 : ℝ) ^ 2 / 2) + Real.exp (-(2 + 2 : ℝ) ^ 2 / 2) =
            1 + Real.exp (-8) by norm_num]
      linarith [Real.exp_pos (-8 : ℝ)]
    rw [hsym] at hmid; linarith [Real.log_lt_log (symmetricGaussianMixtureDensity_pos 0) hlt]
  have hint_mix : Integrable symmetricGaussianMixtureDensity volume :=
    (((integrable_gaussianPDFReal (-2) 1).add (integrable_gaussianPDFReal 2 1)).const_mul
      (1 / 2)).congr (.of_forall fun x ↦
        (symmetricGaussianMixtureDensity_eq_half_gaussianPDFReal x).symm)
  have hint1 : ∫ x : ℝ, symmetricGaussianMixtureDensity x ∂volume = 1 := by
    rw [funext symmetricGaussianMixtureDensity_eq_half_gaussianPDFReal, integral_const_mul,
      integral_add (integrable_gaussianPDFReal (-2) 1) (integrable_gaussianPDFReal 2 1),
      integral_gaussianPDFReal_eq_one (-2) one_ne_zero,
      integral_gaussianPDFReal_eq_one 2 one_ne_zero]; norm_num
  have hprob_mix : IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (symmetricGaussianMixtureDensity x))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_mix
        (.of_forall fun x ↦ (symmetricGaussianMixtureDensity_pos x).le), hint1, ENNReal.ofReal_one]⟩
  exact ⟨⟨hnot_conv, hprob_mix, logSobolevInequality_symmetricGaussianMixture⟩,
    ⟨isProbabilityMeasure_tilted integrable_exp_neg_log_one_add_sq,
      not_logSobolevInequality_cauchyTilt⟩⟩

end Witnesses

end MeasureTheory.Measure
