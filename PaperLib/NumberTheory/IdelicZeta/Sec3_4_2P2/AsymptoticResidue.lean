module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.Complex.VerticalStrip.Growth
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Contour.HigherOrderPole
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Vertical-Strip Schwartz Calculus and the Asymptotic Residue Theorem

This module develops vertical-strip rapid decay, vertical-strip Schwartz-class calculus, and the
Asymptotic Residue Theorem on vertical strips for inverse Mellin integrals.

## Main declarations

- `NumberField.IdelicZeta.IsVerticalStripRapidDecay`,
  `NumberField.IdelicZeta.IsVerticalStripSchwartz`:
  rapid decay at large imaginary height on a closed vertical strip, and uniform Schwartz-class
  estimates for all complex derivatives on compact vertical sub-strips of a strip `Re s ∈ I`.
- `NumberField.IdelicZeta.isVerticalStripRapidDecay_def`,
  `NumberField.IdelicZeta.isVerticalStripSchwartz_def`,
  `NumberField.IdelicZeta.IsVerticalStripSchwartz.isVerticalStripRapidDecay`,
  `NumberField.IdelicZeta.IsVerticalStripSchwartz.add`,
  `NumberField.IdelicZeta.IsVerticalStripSchwartz.const_mul`,
  `NumberField.IdelicZeta.IsVerticalStripSchwartz.mono`,
  `NumberField.IdelicZeta.IsVerticalStripSchwartz.mul_of_deriv_bounded`,
  `NumberField.IdelicZeta.exists_norm_iteratedDeriv_poly_of_poly_strip`,
  `NumberField.IdelicZeta.IsVerticalStripSchwartz.mul_of_hasVerticalStripGrowth`:
  closure properties of the vertical-strip Schwartz class, including Cauchy derivative growth
  estimates for holomorphic functions of polynomial vertical-strip growth.
- `NumberField.IdelicZeta.IsVerticalStripRapidDecay.mul_hasVerticalStripGrowth`,
  `NumberField.IdelicZeta.IsVerticalStripRapidDecay.div_polynomial`,
  `NumberField.IdelicZeta.IsVerticalStripRapidDecay.verticalIntegrable_of_continuousOn`,
  `NumberField.IdelicZeta.IsVerticalStripRapidDecay.tendsto_horizontal_integral`:
  rapid-decay algebra, polynomial division, vertical integrability, and vanishing of horizontal
  segment integrals as `|Im s| → ∞`.
- `NumberField.IdelicZeta.vertical_contour_shift_residues`,
  `NumberField.IdelicZeta.mellinInv_shift_residues`,
  `NumberField.IdelicZeta.mellinInv_shift_simple_poles_zero_one`,
  `NumberField.IdelicZeta.mellinInv_shift_of_poly_factorization`:
  shifting vertical contours and inverse Mellin integrals across finitely many poles, specializing
  to simple poles at `0` and `1` with `O(t ^ N)` remainder bounds as `t → 0+`.
- `NumberField.IdelicZeta.gaussianTwoPoleZeta`,
  `NumberField.IdelicZeta.residue_gaussianTwoPoleZeta_zero`,
  `NumberField.IdelicZeta.residue_gaussianTwoPoleZeta_one`,
  `NumberField.IdelicZeta.mellinInv_shift_gaussianTwoPoleZeta`,
  `NumberField.IdelicZeta.norm_mellinInv_gaussianTwoPoleZeta_sub_le`:
  concrete non-vacuity witness `s ↦ exp (s ^ 2) * (1 / (s - 1) - 1 / s)` realizing every
  hypothesis of `mellinInv_shift_simple_poles_zero_one` with explicit residues `exp 1` and `-1`.

## Source correspondence

Corresponds to the vertical-strip Schwartz calculus and the Asymptotic Residue Theorem on vertical
strips, including the contour shift identities and `O(t^N)` remainder estimates for inverse Mellin
integrals in Section 3.4.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace NumberField.IdelicZeta

/-! ### Vertical-Strip Rapid Decay and Schwartz Class -/

/-- A function `f : ℂ → ℂ` has **vertical-strip rapid decay** on `[a, b]` if for every `k : ℕ`
there exist `C > 0` and `T₀ ≥ 0` such that `‖f s‖ * (1 + |s.im|) ^ k ≤ C` whenever
`a ≤ s.re ≤ b` and `T₀ ≤ |s.im|`. -/
def IsVerticalStripRapidDecay (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C > 0, ∃ T₀ ≥ 0, ∀ s : ℂ, s.re ∈ Set.Icc a b → T₀ ≤ |s.im| →
    ‖f s‖ * (1 + |s.im|) ^ k ≤ C

/-- A function `f : ℂ → ℂ` belongs to the **vertical-strip Schwartz class** on `I : Set ℝ` if `f`
is holomorphic on the vertical strip `{s : ℂ | s.re ∈ I}` and, on every compact sub-strip
`[a, b] ⊆ I`, every iterated derivative `iteratedDeriv m f` decays faster than any power of
`1 + |s.im|` uniformly across `s.re ∈ [a, b]`. -/
def IsVerticalStripSchwartz (f : ℂ → ℂ) (I : Set ℝ) : Prop :=
  DifferentiableOn ℂ f {s : ℂ | s.re ∈ I} ∧
    ∀ a b : ℝ, Set.Icc a b ⊆ I → ∀ m k : ℕ, ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖iteratedDeriv m f s‖ * (1 + |s.im|) ^ k ≤ C

/-- Unfolding characterization of `IsVerticalStripRapidDecay`. -/
theorem isVerticalStripRapidDecay_def {f : ℂ → ℂ} {a b : ℝ} :
    IsVerticalStripRapidDecay f a b ↔
      ∀ k : ℕ, ∃ C > 0, ∃ T₀ ≥ 0, ∀ s : ℂ, s.re ∈ Set.Icc a b → T₀ ≤ |s.im| →
        ‖f s‖ * (1 + |s.im|) ^ k ≤ C :=
  Iff.rfl

/-- Unfolding characterization of `IsVerticalStripSchwartz`. -/
theorem isVerticalStripSchwartz_def {f : ℂ → ℂ} {I : Set ℝ} :
    IsVerticalStripSchwartz f I ↔
      DifferentiableOn ℂ f {s : ℂ | s.re ∈ I} ∧
        ∀ a b : ℝ, Set.Icc a b ⊆ I → ∀ m k : ℕ, ∃ C > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b →
          ‖iteratedDeriv m f s‖ * (1 + |s.im|) ^ k ≤ C :=
  Iff.rfl

@[simp]
theorem isVerticalStripRapidDecay_zero (a b : ℝ) :
    IsVerticalStripRapidDecay (0 : ℂ → ℂ) a b :=
  fun _ ↦ ⟨1, zero_lt_one, 0, le_rfl, fun _ _ _ ↦ by simp⟩

@[simp]
theorem isVerticalStripSchwartz_zero (I : Set ℝ) :
    IsVerticalStripSchwartz (0 : ℂ → ℂ) I :=
  ⟨differentiableOn_const 0, fun _ _ _ m _ ↦ ⟨1, zero_lt_one, fun s _ ↦ by
    have h0 : iteratedDeriv m (0 : ℂ → ℂ) s = 0 := by simp
    simp [h0]⟩⟩

private lemma isOpen_strip {I : Set ℝ} (hI : IsOpen I) : IsOpen {s : ℂ | s.re ∈ I} :=
  hI.preimage Complex.continuous_re

private lemma contDiffAt_of_differentiableOn_strip {f : ℂ → ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hf : DifferentiableOn ℂ f {s : ℂ | s.re ∈ I}) {s : ℂ} (hs : s.re ∈ I) (m : ℕ) :
    ContDiffAt ℂ m f s :=
  (hf.contDiffOn (isOpen_strip hI)).contDiffAt ((isOpen_strip hI).mem_nhds hs)

private lemma exists_radius_subset_open_of_Icc {I : Set ℝ} (hI : IsOpen I) {a b : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ I) :
    ∃ r : ℝ, 0 < r ∧ Set.Icc (a - r) (b + r) ⊆ I := by
  by_cases hIc : Iᶜ.Nonempty
  · obtain ⟨r, hr_pos, hr_sub⟩ := isCompact_Icc.exists_thickening_subset_open hI hsub
    refine ⟨r / 2, half_pos hr_pos, fun x hx ↦ hr_sub ?_⟩
    rw [Metric.mem_thickening_iff]
    by_cases hxa : x < a
    · exact ⟨a, left_mem_Icc.mpr hab,
        by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [hx.1]⟩
    · by_cases hxb : b < x
      · exact ⟨b, right_mem_Icc.mpr hab,
          by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hx.2]⟩
      · exact ⟨x, ⟨not_lt.mp hxa, not_lt.mp hxb⟩, by simpa using hr_pos⟩
  · refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
    by_contra hxI
    exact hIc ⟨x, hxI⟩

private lemma one_add_abs_le_two_mul_of_dist_le_one {s z : ℂ} (hdist : ‖z - s‖ ≤ 1) :
    1 + |z.im| ≤ 2 * (1 + |s.im|) := by
  have him : |z.im - s.im| ≤ 1 := by
    have h1 : |z.im - s.im| = |(z - s).im| := by simp
    rw [h1]
    exact (Complex.abs_im_le_norm (z - s)).trans hdist
  have htri : |z.im| ≤ |s.im| + 1 := by
    have h := abs_add_le (z.im - s.im) s.im
    rw [sub_add_cancel] at h
    linarith
  linarith [abs_nonneg s.im]

/-- Every vertical-strip Schwartz function on `I` has vertical-strip rapid decay on each compact
sub-strip `[a, b] ⊆ I`. -/
theorem IsVerticalStripSchwartz.isVerticalStripRapidDecay {f : ℂ → ℂ} {I : Set ℝ}
    (hf : IsVerticalStripSchwartz f I) {a b : ℝ} (hsub : Set.Icc a b ⊆ I) :
    IsVerticalStripRapidDecay f a b := by
  intro k
  obtain ⟨C, hC, hbound⟩ := hf.2 a b hsub 0 k
  refine ⟨C, hC, 0, le_rfl, fun s hs _ ↦ ?_⟩
  simpa only [iteratedDeriv_zero] using hbound s hs

/-- Restriction of a vertical-strip Schwartz function to a smaller horizontal domain `J ⊆ I`. -/
theorem IsVerticalStripSchwartz.mono {f : ℂ → ℂ} {I J : Set ℝ}
    (hf : IsVerticalStripSchwartz f I) (hJI : J ⊆ I) :
    IsVerticalStripSchwartz f J :=
  ⟨hf.1.mono fun _ hs ↦ hJI hs, fun a b hsub ↦ hf.2 a b (hsub.trans hJI)⟩

/-- The sum of two vertical-strip Schwartz functions on an open interval `I` is again
vertical-strip Schwartz on `I`. -/
theorem IsVerticalStripSchwartz.add {f g : ℂ → ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hf : IsVerticalStripSchwartz f I) (hg : IsVerticalStripSchwartz g I) :
    IsVerticalStripSchwartz (fun s ↦ f s + g s) I := by
  refine ⟨hf.1.add hg.1, fun a b hsub m k ↦ ?_⟩
  obtain ⟨C₁, hC₁, hfbound⟩ := hf.2 a b hsub m k
  obtain ⟨C₂, hC₂, hgbound⟩ := hg.2 a b hsub m k
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun s hs ↦ ?_⟩
  have hfn : ContDiffAt ℂ m f s := contDiffAt_of_differentiableOn_strip hI hf.1 (hsub hs) m
  have hgn : ContDiffAt ℂ m g s := contDiffAt_of_differentiableOn_strip hI hg.1 (hsub hs) m
  have hder : iteratedDeriv m (fun z ↦ f z + g z) s =
      iteratedDeriv m f s + iteratedDeriv m g s := by
    simpa only [Pi.add_def] using iteratedDeriv_add hfn hgn
  rw [hder]
  have hpow : 0 ≤ (1 + |s.im|) ^ k := by positivity
  calc
    ‖iteratedDeriv m f s + iteratedDeriv m g s‖ * (1 + |s.im|) ^ k
      ≤ (‖iteratedDeriv m f s‖ + ‖iteratedDeriv m g s‖) * (1 + |s.im|) ^ k :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) hpow
    _ = ‖iteratedDeriv m f s‖ * (1 + |s.im|) ^ k + ‖iteratedDeriv m g s‖ * (1 + |s.im|) ^ k :=
        add_mul _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hfbound s hs) (hgbound s hs)

/-- Scalar multiplication preserves the vertical-strip Schwartz class. -/
theorem IsVerticalStripSchwartz.const_mul {f : ℂ → ℂ} {I : Set ℝ}
    (hf : IsVerticalStripSchwartz f I) (c : ℂ) :
    IsVerticalStripSchwartz (fun s ↦ c * f s) I := by
  refine ⟨(differentiableOn_const c).mul hf.1, fun a b hsub m k ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2 a b hsub m k
  refine ⟨(‖c‖ + 1) * C, mul_pos (by positivity) hC, fun s hs ↦ ?_⟩
  have hder : iteratedDeriv m (fun z ↦ c * f z) s = c * iteratedDeriv m f s :=
    iteratedDeriv_const_mul_field c f
  rw [hder, norm_mul, mul_assoc]
  calc
    ‖c‖ * (‖iteratedDeriv m f s‖ * (1 + |s.im|) ^ k)
      ≤ (‖c‖ + 1) * (‖iteratedDeriv m f s‖ * (1 + |s.im|) ^ k) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (‖c‖ + 1) * C := mul_le_mul_of_nonneg_left (hbound s hs) (by positivity)

/-- Multiplying a vertical-strip Schwartz function on an open set `I` by a holomorphic function on
`{s | s.re ∈ I}` whose derivatives of every order are uniformly bounded on compact sub-strips
`[a, b] ⊆ I` yields a vertical-strip Schwartz function on `I`. -/
theorem IsVerticalStripSchwartz.mul_of_deriv_bounded {f g : ℂ → ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hf : IsVerticalStripSchwartz f I) (hg : DifferentiableOn ℂ g {s : ℂ | s.re ∈ I})
    (hgbdd : ∀ a b : ℝ, Set.Icc a b ⊆ I → ∀ m : ℕ, ∃ M > 0, ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖iteratedDeriv m g s‖ ≤ M) :
    IsVerticalStripSchwartz (fun s ↦ f s * g s) I := by
  refine ⟨hf.1.mul hg, fun a b hsub m k ↦ ?_⟩
  choose Cf hCf_pos hCf using fun i : ℕ ↦ hf.2 a b hsub i k
  choose Mg hMg_pos hMg using fun j : ℕ ↦ hgbdd a b hsub j
  set C : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Cf i * Mg (m - i)
  have hC_pos : 0 < C := by
    have hsum_nonneg :
        0 ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Cf i * Mg (m - i) :=
      Finset.sum_nonneg fun i _ ↦ by
        have h1 := hCf_pos i
        have h2 := hMg_pos (m - i)
        positivity
    linarith
  refine ⟨C, hC_pos, fun s hs ↦ ?_⟩
  have hfn : ContDiffAt ℂ m f s := contDiffAt_of_differentiableOn_strip hI hf.1 (hsub hs) m
  have hgn : ContDiffAt ℂ m g s := contDiffAt_of_differentiableOn_strip hI hg (hsub hs) m
  have hder : iteratedDeriv m (fun z ↦ f z * g z) s =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i f s * iteratedDeriv (m - i) g s := by
    simpa only [Pi.mul_def] using iteratedDeriv_mul hfn hgn
  rw [hder]
  have hpow : 0 ≤ (1 + |s.im|) ^ k := by positivity
  calc
    ‖∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i f s * iteratedDeriv (m - i) g s‖ * (1 + |s.im|) ^ k
      ≤ (∑ i ∈ Finset.range (m + 1),
          ‖(m.choose i : ℂ) * iteratedDeriv i f s * iteratedDeriv (m - i) g s‖) *
            (1 + |s.im|) ^ k :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) hpow
    _ = ∑ i ∈ Finset.range (m + 1),
          ‖(m.choose i : ℂ) * iteratedDeriv i f s * iteratedDeriv (m - i) g s‖ *
            (1 + |s.im|) ^ k :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Cf i * Mg (m - i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have h1 : ‖iteratedDeriv i f s‖ * (1 + |s.im|) ^ k ≤ Cf i := hCf i s hs
        have h2 : ‖iteratedDeriv (m - i) g s‖ ≤ Mg (m - i) := hMg (m - i) s hs
        calc
          (m.choose i : ℝ) * ‖iteratedDeriv i f s‖ * ‖iteratedDeriv (m - i) g s‖ *
              (1 + |s.im|) ^ k
            = (m.choose i : ℝ) * (‖iteratedDeriv i f s‖ * (1 + |s.im|) ^ k) *
                ‖iteratedDeriv (m - i) g s‖ := by ring
          _ ≤ (m.choose i : ℝ) * Cf i * Mg (m - i) := by
              have h3 : 0 ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
              have h4 : 0 ≤ ‖iteratedDeriv i f s‖ * (1 + |s.im|) ^ k := by positivity
              have h5 : 0 ≤ Cf i := (hCf_pos i).le
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (norm_nonneg _) (by positivity)
    _ ≤ C := by simp [C]

/-- **Cauchy derivative growth bound on vertical strips.** If `I` is open, `g` is holomorphic on
`{s : ℂ | s.re ∈ I}`, and `g` has polynomial vertical-strip growth `TauCeti.HasVerticalStripGrowth`,
then on every compact sub-strip `[a, b] ⊆ I` and for every order `m : ℕ`, `iteratedDeriv m g`
satisfies a global polynomial bound `‖iteratedDeriv m g s‖ ≤ C * (1 + |s.im|) ^ d` across all
`s.re ∈ [a, b]`. -/
theorem exists_norm_iteratedDeriv_poly_of_poly_strip {g : ℂ → ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hg : DifferentiableOn ℂ g {s : ℂ | s.re ∈ I}) (hgrow : TauCeti.HasVerticalStripGrowth g)
    {a b : ℝ} (hsub : Set.Icc a b ⊆ I) (m : ℕ) :
    ∃ C > 0, ∃ d : ℕ, ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖iteratedDeriv m g s‖ ≤ C * (1 + |s.im|) ^ d := by
  by_cases hab : a ≤ b
  · obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := exists_radius_subset_open_of_Icc hI hab hsub
    set r : ℝ := min (r₀ / 2) 1
    have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) zero_lt_one
    have hr_le_one : r ≤ 1 := min_le_right _ _
    have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
    have hsub_ext : Set.Icc (a - r) (b + r) ⊆ I := fun x hx ↦
      hr₀_sub ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨C₀, hC₀_pos, A, hA_nonneg, T₀, hT₀_nonneg, hbound₀⟩ :=
      hgrow.exists_bound (a := a - r) (b := b + r) (by linarith)
    set d : ℕ := Nat.ceil A
    have hAd : A ≤ (d : ℝ) := Nat.le_ceil A
    -- Compactness bound on the low-height rectangle `[a - r, b + r] × [-T₀ - 1, T₀ + 1]`.
    set K : Set ℂ := Set.Icc (a - r) (b + r) ×ℂ Set.Icc (-(T₀ + 1)) (T₀ + 1)
    have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hK_sub : K ⊆ {s : ℂ | s.re ∈ I} := fun z hz ↦ hsub_ext hz.1
    have hK_cont : ContinuousOn (fun z ↦ ‖g z‖) K :=
      (hg.continuousOn.mono hK_sub).norm
    obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ z ∈ K, ‖g z‖ ≤ M₀ := by
      rcases hK_compact.bddAbove_image hK_cont with ⟨M₀, hM₀⟩
      exact ⟨M₀, fun z hz ↦ hM₀ ⟨z, hz, rfl⟩⟩
    set M : ℝ := max (max M₀ 0) C₀ + 1
    have hM_pos : 0 < M := by positivity
    have hM_ge_M₀ : M₀ ≤ M := by
      have h1 : M₀ ≤ max M₀ 0 := le_max_left _ _
      have h2 : max M₀ 0 ≤ max (max M₀ 0) C₀ := le_max_left _ _
      linarith
    have hM_ge_C₀ : C₀ ≤ M := by
      have h1 : C₀ ≤ max (max M₀ 0) C₀ := le_max_right _ _
      linarith
    have hg_strip : ∀ z : ℂ, z.re ∈ Set.Icc (a - r) (b + r) →
        ‖g z‖ ≤ M * (1 + |z.im|) ^ d := by
      intro z hz
      have hbase : 1 ≤ 1 + |z.im| := le_add_of_nonneg_right (abs_nonneg _)
      by_cases hT : T₀ ≤ |z.im|
      · calc
          ‖g z‖ ≤ C₀ * (1 + |z.im|) ^ A := hbound₀ z hz hT
          _ ≤ M * (1 + |z.im|) ^ A := mul_le_mul_of_nonneg_right hM_ge_C₀ (by positivity)
          _ ≤ M * (1 + |z.im|) ^ (d : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hAd) hM_pos.le
          _ = M * (1 + |z.im|) ^ d := by rw [Real.rpow_natCast]
      · have hzK : z ∈ K := by
          refine ⟨hz, ?_⟩
          have habs : |z.im| ≤ T₀ + 1 := by linarith
          exact abs_le.mp habs
        have hpow_ge : 1 ≤ (1 + |z.im|) ^ d := one_le_pow₀ hbase
        calc
          ‖g z‖ ≤ M₀ := hM₀ z hzK
          _ ≤ M := hM_ge_M₀
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * (1 + |z.im|) ^ d := mul_le_mul_of_nonneg_left hpow_ge hM_pos.le
    -- Apply Cauchy's estimate on the circle `C(s, r)`.
    set C : ℝ := (m.factorial : ℝ) * (M * (2 : ℝ) ^ d) / r ^ m
    have hC_pos : 0 < C := by
      have hfact : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      positivity
    refine ⟨C, hC_pos, d, fun s hs ↦ ?_⟩
    have hcb_sub : Metric.closedBall s r ⊆ {z : ℂ | z.re ∈ I} := by
      intro z hz
      have hdist : ‖z - s‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - s.re| ≤ r := by
        have h1 : |z.re - s.re| = |(z - s).re| := by simp
        rw [h1]
        exact (Complex.abs_re_le_norm (z - s)).trans hdist
      have hre_mem : z.re ∈ Set.Icc (a - r) (b + r) := by
        rcases abs_le.mp hre with ⟨hl, hu⟩
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact hsub_ext hre_mem
    have hdiff : DiffContOnCl ℂ g (Metric.ball s r) := by
      have hcb_diff : DifferentiableOn ℂ g (Metric.closedBall s r) := hg.mono hcb_sub
      refine ⟨hcb_diff.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball s hr_pos.ne']
      exact hcb_diff.continuousOn
    have hsphere : ∀ z ∈ Metric.sphere s r,
        ‖g z‖ ≤ M * (2 : ℝ) ^ d * (1 + |s.im|) ^ d := by
      intro z hz
      have hdist_eq : ‖z - s‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hdist_le : ‖z - s‖ ≤ 1 := hdist_eq.le.trans hr_le_one
      have hre : |z.re - s.re| ≤ r := by
        have h1 : |z.re - s.re| = |(z - s).re| := by simp
        rw [h1, ← hdist_eq]
        exact Complex.abs_re_le_norm (z - s)
      have hre_mem : z.re ∈ Set.Icc (a - r) (b + r) := by
        rcases abs_le.mp hre with ⟨hl, hu⟩
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have him_le : 1 + |z.im| ≤ 2 * (1 + |s.im|) :=
        one_add_abs_le_two_mul_of_dist_le_one hdist_le
      calc
        ‖g z‖ ≤ M * (1 + |z.im|) ^ d := hg_strip z hre_mem
        _ ≤ M * (2 * (1 + |s.im|)) ^ d := by
          gcongr
        _ = M * (2 : ℝ) ^ d * (1 + |s.im|) ^ d := by rw [mul_pow]; ring
    have hcauchy :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr_pos hdiff hsphere
    calc
      ‖iteratedDeriv m g s‖
        ≤ (m.factorial : ℝ) * (M * (2 : ℝ) ^ d * (1 + |s.im|) ^ d) / r ^ m := hcauchy
      _ = C * (1 + |s.im|) ^ d := by simp [C]; ring
  · refine ⟨1, zero_lt_one, 0, fun s hs ↦ ?_⟩
    exact absurd (hs.1.trans hs.2) hab

/-- Multiplying a vertical-strip Schwartz function on an open set `I` by a holomorphic function on
`{s | s.re ∈ I}` having polynomial vertical-strip growth `TauCeti.HasVerticalStripGrowth` stays
vertical-strip Schwartz on `I`. -/
theorem IsVerticalStripSchwartz.mul_of_hasVerticalStripGrowth {f g : ℂ → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hf : IsVerticalStripSchwartz f I)
    (hg : DifferentiableOn ℂ g {s : ℂ | s.re ∈ I})
    (hgrow : TauCeti.HasVerticalStripGrowth g) :
    IsVerticalStripSchwartz (fun s ↦ f s * g s) I := by
  refine ⟨hf.1.mul hg, fun a b hsub m k ↦ ?_⟩
  choose Mg hMg_pos dg hMg using fun j : ℕ ↦
    exists_norm_iteratedDeriv_poly_of_poly_strip hI hg hgrow hsub j
  choose Cf hCf_pos hCf using fun i : ℕ ↦ hf.2 a b hsub i (k + dg (m - i))
  set C : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Cf i * Mg (m - i)
  have hC_pos : 0 < C := by
    have hsum_nonneg :
        0 ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Cf i * Mg (m - i) :=
      Finset.sum_nonneg fun i _ ↦ by
        have h1 := hCf_pos i
        have h2 := hMg_pos (m - i)
        positivity
    linarith
  refine ⟨C, hC_pos, fun s hs ↦ ?_⟩
  have hfn : ContDiffAt ℂ m f s := contDiffAt_of_differentiableOn_strip hI hf.1 (hsub hs) m
  have hgn : ContDiffAt ℂ m g s := contDiffAt_of_differentiableOn_strip hI hg (hsub hs) m
  have hder : iteratedDeriv m (fun z ↦ f z * g z) s =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i f s * iteratedDeriv (m - i) g s := by
    simpa only [Pi.mul_def] using iteratedDeriv_mul hfn hgn
  rw [hder]
  have hpow : 0 ≤ (1 + |s.im|) ^ k := by positivity
  calc
    ‖∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i f s * iteratedDeriv (m - i) g s‖ * (1 + |s.im|) ^ k
      ≤ (∑ i ∈ Finset.range (m + 1),
          ‖(m.choose i : ℂ) * iteratedDeriv i f s * iteratedDeriv (m - i) g s‖) *
            (1 + |s.im|) ^ k :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) hpow
    _ = ∑ i ∈ Finset.range (m + 1),
          ‖(m.choose i : ℂ) * iteratedDeriv i f s * iteratedDeriv (m - i) g s‖ *
            (1 + |s.im|) ^ k :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Cf i * Mg (m - i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have h1 : ‖iteratedDeriv i f s‖ * (1 + |s.im|) ^ (k + dg (m - i)) ≤ Cf i := hCf i s hs
        have h2 : ‖iteratedDeriv (m - i) g s‖ ≤ Mg (m - i) * (1 + |s.im|) ^ (dg (m - i)) :=
          hMg (m - i) s hs
        have hnonneg_f : 0 ≤ ‖iteratedDeriv i f s‖ := norm_nonneg _
        have hnonneg_m : 0 ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
        have hnonneg_M : 0 ≤ Mg (m - i) := (hMg_pos (m - i)).le
        calc
          (m.choose i : ℝ) * ‖iteratedDeriv i f s‖ * ‖iteratedDeriv (m - i) g s‖ *
              (1 + |s.im|) ^ k
            ≤ (m.choose i : ℝ) * ‖iteratedDeriv i f s‖ *
                (Mg (m - i) * (1 + |s.im|) ^ (dg (m - i))) * (1 + |s.im|) ^ k := by
              gcongr
          _ = (m.choose i : ℝ) * (‖iteratedDeriv i f s‖ * (1 + |s.im|) ^ (k + dg (m - i))) *
                Mg (m - i) := by
              rw [pow_add]; ring
          _ ≤ (m.choose i : ℝ) * Cf i * Mg (m - i) := by
              gcongr
    _ ≤ C := by simp [C]

/-- Multiplying a rapidly decaying function on `[a, b]` by a function of polynomial vertical-strip
growth preserves rapid decay on `[a, b]`. -/
theorem IsVerticalStripRapidDecay.mul_hasVerticalStripGrowth {f g : ℂ → ℂ} {a b : ℝ}
    (hf : IsVerticalStripRapidDecay f a b) (hg : TauCeti.HasVerticalStripGrowth g) :
    IsVerticalStripRapidDecay (fun s ↦ f s * g s) a b := by
  intro k
  by_cases hab : a ≤ b
  · obtain ⟨C₁, hC₁, A, hA, T₁, hT₁, hgbound⟩ := hg.exists_bound hab
    set d : ℕ := Nat.ceil A
    have hAd : A ≤ (d : ℝ) := Nat.le_ceil A
    obtain ⟨C₂, hC₂, T₂, hT₂, hfbound⟩ := hf (k + d)
    refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, max T₁ T₂, le_max_of_le_left hT₁, fun s hs ht ↦ ?_⟩
    have hbase : 1 ≤ 1 + |s.im| := le_add_of_nonneg_right (abs_nonneg _)
    have hg_s : ‖g s‖ ≤ C₁ * (1 + |s.im|) ^ d := by
      calc
        ‖g s‖ ≤ C₁ * (1 + |s.im|) ^ A := hgbound s hs ((le_max_left _ _).trans ht)
        _ ≤ C₁ * (1 + |s.im|) ^ (d : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hAd) hC₁.le
        _ = C₁ * (1 + |s.im|) ^ d := by rw [Real.rpow_natCast]
    have hf_s : ‖f s‖ * (1 + |s.im|) ^ (k + d) ≤ C₂ :=
      hfbound s hs ((le_max_right _ _).trans ht)
    rw [norm_mul]
    calc
      ‖f s‖ * ‖g s‖ * (1 + |s.im|) ^ k
        ≤ ‖f s‖ * (C₁ * (1 + |s.im|) ^ d) * (1 + |s.im|) ^ k := by gcongr
      _ = (‖f s‖ * (1 + |s.im|) ^ (k + d)) * C₁ := by rw [pow_add]; ring
      _ ≤ C₂ * C₁ := mul_le_mul_of_nonneg_right hf_s hC₁.le
  · refine ⟨1, zero_lt_one, 0, le_rfl, fun s hs _ ↦ ?_⟩
    exact absurd (hs.1.trans hs.2) hab

/-- Lower bound for a nonzero complex polynomial at large modulus. -/
private lemma exists_norm_eval_ge_of_ne_zero {q : Polynomial ℂ} (hq : q ≠ 0) :
    ∃ c > 0, ∃ R ≥ 0, ∀ z : ℂ, R ≤ ‖z‖ → c ≤ ‖q.eval z‖ := by
  by_cases hdeg : 0 < q.degree
  · have htend : Filter.Tendsto (fun z : ℂ ↦ ‖q.eval z‖) (Bornology.cobounded ℂ) atTop :=
      q.tendsto_norm_atTop hdeg tendsto_norm_cobounded_atTop
    have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 ≤ ‖q.eval z‖ :=
      htend.eventually (Filter.eventually_ge_atTop 1)
    obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hev
    exact ⟨1, zero_lt_one, max R 0, le_max_right _ _,
      fun z hz ↦ hR ((le_max_left _ _).trans hz)⟩
  · have hle : q.degree ≤ 0 := not_lt.mp hdeg
    obtain ⟨c₀, rfl⟩ : ∃ c₀ : ℂ, q = Polynomial.C c₀ := by
      exact ⟨q.coeff 0, Polynomial.eq_C_of_degree_le_zero hle⟩
    have hc₀ : c₀ ≠ 0 := by simpa using hq
    exact ⟨‖c₀‖, norm_pos_iff.mpr hc₀, 0, le_rfl, fun _ _ ↦ by simp⟩

/-- Dividing a rapidly decaying function on `[a, b]` by any nonzero complex polynomial preserves
vertical-strip rapid decay on `[a, b]`. -/
theorem IsVerticalStripRapidDecay.div_polynomial {Φ : ℂ → ℂ} {a b : ℝ}
    (hΦ : IsVerticalStripRapidDecay Φ a b) {q : Polynomial ℂ} (hq : q ≠ 0) :
    IsVerticalStripRapidDecay (fun s ↦ Φ s / q.eval s) a b := by
  obtain ⟨c, hc_pos, R, hR_nonneg, hq_ge⟩ := exists_norm_eval_ge_of_ne_zero hq
  intro k
  obtain ⟨C, hC_pos, T₀, hT₀_nonneg, hΦ_bound⟩ := hΦ k
  refine ⟨C / c, div_pos hC_pos hc_pos, max T₀ R, le_max_of_le_left hT₀_nonneg, fun s hs ht ↦ ?_⟩
  have hnorm_ge : R ≤ ‖s‖ :=
    ((le_max_right T₀ R).trans ht).trans (Complex.abs_im_le_norm s)
  have hq_s : c ≤ ‖q.eval s‖ := hq_ge s hnorm_ge
  have hΦ_s : ‖Φ s‖ * (1 + |s.im|) ^ k ≤ C := hΦ_bound s hs ((le_max_left T₀ R).trans ht)
  rw [norm_div, div_mul_eq_mul_div]
  exact div_le_div₀ hC_pos.le hΦ_s hc_pos hq_s

/-- A function that is continuous on the vertical line `Re s = σ` and has vertical-strip rapid
decay on `[σ, σ]` is vertically integrable at `σ`. -/
theorem IsVerticalStripRapidDecay.verticalIntegrable_of_continuousOn {f : ℂ → ℂ} {σ : ℝ}
    (hcont : ContinuousOn f {s : ℂ | s.re = σ})
    (hdecay : IsVerticalStripRapidDecay f σ σ) :
    Complex.VerticalIntegrable f σ := by
  obtain ⟨C₀, hC₀_pos, T₀, hT₀_nonneg, hbound₀⟩ := hdecay 2
  have hline_cont : Continuous fun y : ℝ ↦ f ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    refine hcont.comp_continuous (by fun_prop) fun y ↦ ?_
    simp
  have hcomp : IsCompact (Set.Icc (-T₀) T₀) := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ y ∈ Set.Icc (-T₀) T₀,
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₀ := by
    rcases hcomp.bddAbove_image hline_cont.norm.continuousOn with ⟨M₀, hM₀⟩
    exact ⟨M₀, fun y hy ↦ hM₀ ⟨y, hy, rfl⟩⟩
  set K : ℝ := max (2 * C₀) (max M₀ 0 * (1 + T₀ ^ 2)) + 1
  have hK_pos : 0 < K := by positivity
  refine ((integrable_inv_one_add_sq.const_mul K)).mono' hline_cont.aestronglyMeasurable ?_
  filter_upwards with y
  have hpos_den : 0 < 1 + y ^ 2 := by positivity
  by_cases hy : T₀ ≤ |y|
  · have hdec := hbound₀ ((σ : ℂ) + (y : ℂ) * Complex.I)
      (by simp) (by simpa using hy)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero] at hdec
    have hsq : 1 + y ^ 2 ≤ 2 * (1 + |y|) ^ 2 := by
      have h1 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      rw [h1]
      nlinarith [abs_nonneg y]
    have hinv : ((1 + |y|) ^ 2)⁻¹ ≤ 2 * (1 + y ^ 2)⁻¹ := by
      have hden : 0 < (1 + |y|) ^ 2 := by positivity
      rw [inv_le_iff_one_le_mul₀ hden, mul_assoc, mul_comm (1 + y ^ 2)⁻¹, ← mul_assoc,
        le_mul_inv_iff₀ hpos_den]
      linarith
    have hC₀_le : 2 * C₀ ≤ K := by
      have h1 : 2 * C₀ ≤ max (2 * C₀) (max M₀ 0 * (1 + T₀ ^ 2)) := le_max_left _ _
      linarith
    calc
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C₀ * ((1 + |y|) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact hdec
      _ ≤ C₀ * (2 * (1 + y ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hC₀_pos.le
      _ = (2 * C₀) * (1 + y ^ 2)⁻¹ := by ring
      _ ≤ K * (1 + y ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hC₀_le (by positivity)
  · have hy_mem : y ∈ Set.Icc (-T₀) T₀ := abs_le.mp (le_of_not_ge hy)
    have hy_sq : 1 + y ^ 2 ≤ 1 + T₀ ^ 2 := by
      have h1 : y ^ 2 ≤ T₀ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hT₀_nonneg]; exact le_of_not_ge hy)
      linarith
    have hM₀_le : M₀ ≤ max M₀ 0 := le_max_left _ _
    have hK_ge : max M₀ 0 * (1 + T₀ ^ 2) ≤ K := by
      have h1 : max M₀ 0 * (1 + T₀ ^ 2) ≤ max (2 * C₀) (max M₀ 0 * (1 + T₀ ^ 2)) :=
        le_max_right _ _
      linarith
    calc
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ M₀ := hM₀ y hy_mem
      _ ≤ max M₀ 0 := hM₀_le
      _ = max M₀ 0 * (1 + y ^ 2) * (1 + y ^ 2)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hpos_den.ne', mul_one]
      _ ≤ max M₀ 0 * (1 + T₀ ^ 2) * (1 + y ^ 2)⁻¹ := by
          gcongr
      _ ≤ K * (1 + y ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hK_ge (by positivity)

/-- Horizontal segment integrals across a strip `[a, b]` vanish as the height `R → +∞` (both for
`+R * I` and `-R * I`) whenever `f` has vertical-strip rapid decay on `[a, b]`. -/
theorem IsVerticalStripRapidDecay.tendsto_horizontal_integral {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hdecay : IsVerticalStripRapidDecay f a b) :
    Tendsto (fun R : ℝ ↦ ∫ σ in a..b, f ((σ : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ ↦ ∫ σ in a..b, f ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, T₀, hT₀_nonneg, hbound⟩ := hdecay 1
  have haux : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ σ in a..b, f ((σ : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ C / (1 + R) * |b - a|) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max T₀ 0)] with R hR
      have hRT₀ : T₀ ≤ R := (le_max_left _ _).trans hR
      have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
      have hbound_seg : ∀ σ ∈ Set.uIoc a b,
          ‖f ((σ : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤ C / (1 + R) := by
        intro σ hσ
        rw [Set.uIoc_of_le hab] at hσ
        have hre : ((σ : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I).re ∈ Set.Icc a b := by
          simpa using ⟨hσ.1.le, hσ.2⟩
        have him_eq : |((σ : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I).im| = R := by
          simp [abs_mul, hsgn, abs_of_nonneg hR0]
        have hdec := hbound ((σ : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) hre
          (by rw [him_eq]; exact hRT₀)
        rw [him_eq, pow_one] at hdec
        exact (le_div_iff₀ (by linarith)).mpr hdec
      exact intervalIntegral.norm_integral_le_of_norm_le_const hbound_seg
    · have htend_den : Tendsto (fun R : ℝ ↦ 1 + R) atTop atTop :=
        Filter.tendsto_atTop_add_const_left atTop 1 tendsto_id
      have htend_div : Tendsto (fun R : ℝ ↦ C / (1 + R)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop htend_den
      simpa using htend_div.mul_const |b - a|
  constructor
  · simpa using haux 1 (by norm_num)
  · simpa using haux (-1) (by norm_num)

/-! ### General Asymptotic Residue Theorem on Vertical Strips -/

/-- **General vertical contour shift via the residue theorem.** Let `a < b`, let `S : Finset ℂ`
lie strictly inside the open strip `a < Re p < b`, and let `U` be an open neighborhood of the
closed strip `a ≤ Re s ≤ b`. If `F : ℂ → ℂ` is holomorphic on `U \ S`, meromorphic at each
`p ∈ S`, vertically integrable on `Re s = b` and `Re s = a`, and has vanishing horizontal
integrals as `R → +∞`, then shifting the vertical line integral from `Re s = b` to `Re s = a`
picks up the sum of the residues of `F` over `S`. -/
theorem vertical_contour_shift_residues {a b : ℝ} (hab : a < b) {S : Finset ℂ}
    (hS : ∀ p ∈ S, a < p.re ∧ p.re < b) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : {s : ℂ | a ≤ s.re ∧ s.re ≤ b} ⊆ U) {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F (U \ (S : Set ℂ)))
    (hmero : ∀ p ∈ S, MeromorphicAt F p)
    (hint_b : Complex.VerticalIntegrable F b)
    (hint_a : Complex.VerticalIntegrable F a)
    (hhor_top : Tendsto (fun R : ℝ ↦ ∫ σ in a..b, F ((σ : ℂ) + (R : ℂ) * Complex.I))
      atTop (𝓝 0))
    (hhor_bot : Tendsto (fun R : ℝ ↦ ∫ σ in a..b, F ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0)) :
    ((2 * (Real.pi : ℂ))⁻¹) * ∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * Complex.I) =
      (∑ p ∈ S, TauCeti.Contour.residue F p) +
        ((2 * (Real.pi : ℂ))⁻¹) * ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I) := by
  classical
  -- Choose a height threshold `M` strictly above `|p.im|` for every `p ∈ S`.
  set M : ℝ := ((S.sup fun p ↦ ‖p‖₊ : NNReal) : ℝ) + 1
  have hM_bound : ∀ p ∈ S, |p.im| < M := by
    intro p hp
    have h1 : |p.im| ≤ ‖p‖ := Complex.abs_im_le_norm p
    have h2 : ‖p‖ ≤ ((S.sup fun q ↦ ‖q‖₊ : NNReal) : ℝ) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun q ↦ ‖q‖₊) hp)
    linarith
  -- For every `R > M`, the rectangle `[a, b] × [-R, R]` contains all of `S` in its interior.
  have hrect_eq : ∀ᶠ R : ℝ in atTop,
      (∫ σ in a..b, F ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in a..b, F ((σ : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, F ((a : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ S, TauCeti.Contour.residue F p := by
    filter_upwards [Filter.eventually_gt_atTop (max M 0)] with R hR
    have hRM : M < R := (le_max_left _ _).trans_lt hR
    have hRpos : 0 < R := (le_max_right _ _).trans_lt hR
    set z : ℂ := (a : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    set w : ℂ := (b : ℂ) + (R : ℂ) * Complex.I
    have hz_re : z.re = a := by simp [z]
    have hz_im : z.im = -R := by simp [z]
    have hw_re : w.re = b := by simp [w]
    have hw_im : w.im = R := by simp [w]
    have hRect_sub : Complex.Rectangle z w ⊆ U := by
      intro s hs
      have hre : s.re ∈ Set.uIcc z.re w.re := hs.1
      rw [hz_re, hw_re, Set.uIcc_of_le hab.le] at hre
      exact hstrip ⟨hre.1, hre.2⟩
    have hS_in_open : ∀ p ∈ S, p ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im := by
      intro p hp
      have hre := hS p hp
      have him : |p.im| < R := (hM_bound p hp).trans hRM
      rw [hz_re, hw_re, hz_im, hw_im]
      exact ⟨⟨hre.1, hre.2⟩, abs_lt.mp him⟩
    have hfr_avoid : ∀ s ∈ frontier (Complex.Rectangle z w), s ∉ (S : Set ℂ) := by
      intro s hs hsS
      have hint : s ∈ interior (Complex.Rectangle z w) := by
        rw [Complex.interior_rectangle (by rw [hz_re, hw_re]; exact hab.le)
          (by rw [hz_im, hw_im]; linarith)]
        exact hS_in_open s (Finset.mem_coe.mp hsS)
      exact disjoint_left.1 disjoint_interior_frontier hint hs
    have hcont_fr : ContinuousOn F (frontier (Complex.Rectangle z w)) := by
      refine hdiff.continuousOn.mono fun s hs ↦ ?_
      exact ⟨hRect_sub ((Complex.isClosed_rectangle z w).frontier_subset hs), hfr_avoid s hs⟩
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hdiff
      (fun p hp _ ↦ hmero p hp) (Complex.isPiecewiseC1On_rectBoundary z w)
      (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
      (fun t _ ↦ hfr_avoid _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
    have hwind : ∀ p ∈ S,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 p *
          TauCeti.Contour.residue F p = TauCeti.Contour.residue F p := by
      intro p hp
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hS_in_open p hp), one_mul]
    rw [Finset.sum_congr rfl hwind, Complex.integral_rectBoundary hcont_fr] at hres
    simpa only [hz_re, hz_im, hw_re, hw_im, smul_eq_mul] using hres
  -- Pass to the limit as `R → +∞`.
  have hneg : Tendsto (fun R : ℝ ↦ -R) atTop atBot :=
    tendsto_neg_atTop_atBot
  have hvert_b : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, F ((b : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_b hneg tendsto_id
  have hvert_a : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, F ((a : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint_a hneg tendsto_id
  have hlhs : Tendsto
      (fun R : ℝ ↦
        (∫ σ in a..b, F ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ σ in a..b, F ((σ : ℂ) + (R : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-R)..R, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-R)..R, F ((a : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 (0 - 0 + Complex.I * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I)))) :=
    (((hhor_bot.sub hhor_top).add (hvert_b.const_mul Complex.I)).sub
      (hvert_a.const_mul Complex.I))
  have hrhs : Tendsto
      (fun R : ℝ ↦
        (∫ σ in a..b, F ((σ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ σ in a..b, F ((σ : ℂ) + (R : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-R)..R, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-R)..R, F ((a : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ S, TauCeti.Contour.residue F p)) :=
    tendsto_const_nhds.congr' (hrect_eq.mono fun _ h ↦ h.symm)
  have hlim : Complex.I * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ S, TauCeti.Contour.residue F p := by
    have heq := tendsto_nhds_unique hlhs hrhs
    simpa only [sub_zero, zero_add] using heq
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero hpi Complex.I_ne_zero
  have hdiv : Complex.I * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ S, TauCeti.Contour.residue F p +
        Complex.I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I)) :=
    eq_add_of_sub_eq hlim
  have hcancel : ∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * (∑ p ∈ S, TauCeti.Contour.residue F p) +
        ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      Complex.I * ∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * Complex.I)
        = 2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ S, TauCeti.Contour.residue F p +
            Complex.I * ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I) := hdiv
      _ = Complex.I * (2 * (Real.pi : ℂ) * (∑ p ∈ S, TauCeti.Contour.residue F p) +
            ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * Complex.I)) := by ring
  rw [hcancel, mul_add, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

private lemma mellinInv_eq_inv_two_pi_mul (σ : ℝ) (Z : ℂ → ℂ) (t : ℝ) :
    mellinInv σ Z t =
      ((2 * (Real.pi : ℂ))⁻¹) *
        ∫ y : ℝ, (t : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) *
          Z ((σ : ℂ) + (y : ℂ) * Complex.I) := by
  rw [mellinInv, Complex.real_smul]
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]

private lemma cpow_neg_differentiable {t : ℝ} (ht : 0 < t) :
    Differentiable ℂ (fun s : ℂ ↦ (t : ℂ) ^ (-s)) :=
  differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))

private lemma cpow_neg_analyticAt {t : ℝ} (ht : 0 < t) (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ (t : ℂ) ^ (-w)) s :=
  ((cpow_neg_differentiable ht).differentiableOn.analyticOnNhd isOpen_univ) s (Set.mem_univ s)

private lemma cpow_neg_hasVerticalStripGrowth {t : ℝ} (ht : 0 < t) :
    TauCeti.HasVerticalStripGrowth (fun s : ℂ ↦ (t : ℂ) ^ (-s)) := by
  have heq : (fun s : ℂ ↦ (t : ℂ) ^ (-s)) = fun s : ℂ ↦ Complex.exp ((-Real.log t : ℝ) * s) := by
    funext s
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      ← Complex.ofReal_log ht.le]
    congr 1
    simp [mul_comm]
  rw [heq]
  exact TauCeti.hasVerticalStripGrowth_cexp_ofReal_mul

/-- **Inverse Mellin contour shift across finitely many poles.** If `Z` is holomorphic on `U \ S`
with `S` strictly inside the strip `a < Re p < b`, meromorphic at every `p ∈ S`, and has
vertical-strip rapid decay on `[a, b]`, then for every `t > 0`,
`mellinInv b Z t = (∑ p ∈ S, residue (s ↦ t ^ (-s) * Z s) p) + mellinInv a Z t`. -/
theorem mellinInv_shift_residues {a b : ℝ} (hab : a < b) {S : Finset ℂ}
    (hS : ∀ p ∈ S, a < p.re ∧ p.re < b) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : {s : ℂ | a ≤ s.re ∧ s.re ≤ b} ⊆ U) {Z : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ Z (U \ (S : Set ℂ)))
    (hmero : ∀ p ∈ S, MeromorphicAt Z p)
    (hdecay : IsVerticalStripRapidDecay Z a b) {t : ℝ} (ht : 0 < t) :
    mellinInv b Z t =
      (∑ p ∈ S, TauCeti.Contour.residue (fun s ↦ (t : ℂ) ^ (-s) * Z s) p) +
        mellinInv a Z t := by
  set F : ℂ → ℂ := fun s ↦ (t : ℂ) ^ (-s) * Z s
  have hF_diff : DifferentiableOn ℂ F (U \ (S : Set ℂ)) :=
    ((cpow_neg_differentiable ht).differentiableOn.mono (Set.subset_univ _)).mul hdiff
  have hF_mero : ∀ p ∈ S, MeromorphicAt F p := fun p hp ↦
    (cpow_neg_analyticAt ht p).meromorphicAt.mul (hmero p hp)
  have hF_decay : IsVerticalStripRapidDecay F a b := by
    have hmul := hdecay.mul_hasVerticalStripGrowth (cpow_neg_hasVerticalStripGrowth ht)
    intro k
    obtain ⟨C, hC, T₀, hT₀, hb⟩ := hmul k
    exact ⟨C, hC, T₀, hT₀, fun s hs hts ↦ by simpa [F, mul_comm] using hb s hs hts⟩
  have hF_decay_b : IsVerticalStripRapidDecay F b b := by
    intro k
    obtain ⟨C, hC, T₀, hT₀, hb⟩ := hF_decay k
    exact ⟨C, hC, T₀, hT₀, fun s hs hts ↦ hb s ⟨by linarith [hs.1], hs.2⟩ hts⟩
  have hF_decay_a : IsVerticalStripRapidDecay F a a := by
    intro k
    obtain ⟨C, hC, T₀, hT₀, hb⟩ := hF_decay k
    exact ⟨C, hC, T₀, hT₀, fun s hs hts ↦ hb s ⟨hs.1, by linarith [hs.2]⟩ hts⟩
  have hcont_b : ContinuousOn F {s : ℂ | s.re = b} := by
    refine hF_diff.continuousOn.mono fun s hs ↦ ?_
    refine ⟨hstrip ⟨by linarith [hs.symm], hs.le⟩, fun hsS ↦ ?_⟩
    have hlt := (hS s (Finset.mem_coe.mp hsS)).2
    linarith [hs.symm]
  have hcont_a : ContinuousOn F {s : ℂ | s.re = a} := by
    refine hF_diff.continuousOn.mono fun s hs ↦ ?_
    refine ⟨hstrip ⟨hs.ge, by linarith [hs.symm]⟩, fun hsS ↦ ?_⟩
    have hgt := (hS s (Finset.mem_coe.mp hsS)).1
    linarith [hs.symm]
  have hint_b : Complex.VerticalIntegrable F b :=
    hF_decay_b.verticalIntegrable_of_continuousOn hcont_b
  have hint_a : Complex.VerticalIntegrable F a :=
    hF_decay_a.verticalIntegrable_of_continuousOn hcont_a
  obtain ⟨hhor_top, hhor_bot⟩ := hF_decay.tendsto_horizontal_integral hab.le
  rw [mellinInv_eq_inv_two_pi_mul b Z t, mellinInv_eq_inv_two_pi_mul a Z t]
  exact vertical_contour_shift_residues hab hS hU hstrip hF_diff hF_mero hint_b hint_a
    hhor_top hhor_bot

/-- Norm bound on the shifted inverse Mellin integral along `Re s = a`:
`‖mellinInv a Z t‖ ≤ t ^ (-a) / (2 * π) * ∫ x, ‖Z (a + x * I)‖`. -/
private lemma norm_mellinInv_le {a : ℝ} {Z : ℂ → ℂ} {t : ℝ} (ht : 0 < t) :
    ‖mellinInv a Z t‖ ≤
      t ^ (-a) / (2 * Real.pi) * ∫ x : ℝ, ‖Z ((a : ℂ) + (x : ℂ) * Complex.I)‖ := by
  rw [mellinInv_eq_inv_two_pi_mul a Z t, norm_mul, norm_inv]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hnorm_2pi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg hpi.le]
  rw [hnorm_2pi]
  have hnorm_int :
      ‖∫ y : ℝ, (t : ℂ) ^ (-((a : ℂ) + (y : ℂ) * Complex.I)) *
          Z ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        ∫ y : ℝ, t ^ (-a) * ‖Z ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  calc
    (2 * Real.pi)⁻¹ *
        ‖∫ y : ℝ, (t : ℂ) ^ (-((a : ℂ) + (y : ℂ) * Complex.I)) *
          Z ((a : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ y : ℝ, t ^ (-a) * ‖Z ((a : ℂ) + (y : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hpi.le)
    _ = (2 * Real.pi)⁻¹ * (t ^ (-a) * ∫ y : ℝ, ‖Z ((a : ℂ) + (y : ℂ) * Complex.I)‖) := by
        rw [MeasureTheory.integral_const_mul]
    _ = t ^ (-a) / (2 * Real.pi) * ∫ y : ℝ, ‖Z ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
        ring

/-- **Asymptotic Residue Theorem for simple poles at `0` and `1`** (equations (3.4.2.8)–(3.4.2.9)).
When `a < 0`, `1 < b`, `Z` is holomorphic on `U \ {0, 1}` with at most simple poles at `0`
(residue `r₀`) and `1` (residue `r₁`), and `Z` has vertical-strip rapid decay on `[a, b]`, then
for every `t > 0`:
1. `mellinInv b Z t = (t : ℂ)⁻¹ * r₁ + r₀ + mellinInv a Z t`;
2. `‖mellinInv b Z t - (t : ℂ)⁻¹ * r₁ - r₀‖ ≤ t ^ (-a) / (2 * π) * ∫ x, ‖Z (a + x * I)‖`. -/
theorem mellinInv_shift_simple_poles_zero_one {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {U : Set ℂ} (hU : IsOpen U) (hstrip : {s : ℂ | a ≤ s.re ∧ s.re ≤ b} ⊆ U)
    {Z : ℂ → ℂ} {r₀ r₁ : ℂ}
    (hdiff : DifferentiableOn ℂ Z (U \ ({0, 1} : Set ℂ)))
    (hmero₀ : MeromorphicAt Z 0) (hord₀ : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt Z 0)
    (hres₀ : TauCeti.Contour.residue Z 0 = r₀)
    (hmero₁ : MeromorphicAt Z 1) (hord₁ : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt Z 1)
    (hres₁ : TauCeti.Contour.residue Z 1 = r₁)
    (hdecay : IsVerticalStripRapidDecay Z a b) {t : ℝ} (ht : 0 < t) :
    mellinInv b Z t = (t : ℂ)⁻¹ * r₁ + r₀ + mellinInv a Z t ∧
    ‖mellinInv b Z t - (t : ℂ)⁻¹ * r₁ - r₀‖ ≤
      t ^ (-a) / (2 * Real.pi) * ∫ x : ℝ, ‖Z ((a : ℂ) + (x : ℂ) * Complex.I)‖ := by
  set S : Finset ℂ := {0, 1}
  have hS_coe : (S : Set ℂ) = {0, 1} := by simp [S]
  have hab : a < b := ha.trans (zero_lt_one.trans hb)
  have hS_strip : ∀ p ∈ S, a < p.re ∧ p.re < b := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simpa using ha, by simp; linarith⟩
    · exact ⟨by simp; linarith, by simpa using hb⟩
  have hmero_S : ∀ p ∈ S, MeromorphicAt Z p := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hmero₀
    · exact hmero₁
  have hshift := mellinInv_shift_residues hab hS_strip hU hstrip
    (by rwa [hS_coe]) hmero_S hdecay ht
  have hsum_res :
      (∑ p ∈ S, TauCeti.Contour.residue (fun s ↦ (t : ℂ) ^ (-s) * Z s) p) =
        (t : ℂ)⁻¹ * r₁ + r₀ := by
    have h01 : (0 : ℂ) ≠ 1 := zero_ne_one
    rw [show S = {0, 1} from rfl, Finset.sum_pair h01]
    have hr0 :
        TauCeti.Contour.residue (fun s ↦ (t : ℂ) ^ (-s) * Z s) 0 = r₀ := by
      rw [TauCeti.Contour.residue_analyticAt_mul_of_neg_one_le_order
        (cpow_neg_analyticAt ht 0) hmero₀ hord₀, hres₀]
      simp
    have hr1 :
        TauCeti.Contour.residue (fun s ↦ (t : ℂ) ^ (-s) * Z s) 1 = (t : ℂ)⁻¹ * r₁ := by
      rw [TauCeti.Contour.residue_analyticAt_mul_of_neg_one_le_order
        (cpow_neg_analyticAt ht 1) hmero₁ hord₁, hres₁, Complex.cpow_neg_one]
    rw [hr0, hr1, add_comm]
  have hid : mellinInv b Z t = (t : ℂ)⁻¹ * r₁ + r₀ + mellinInv a Z t := by
    rwa [hsum_res] at hshift
  refine ⟨hid, ?_⟩
  have hsub_eq : mellinInv b Z t - (t : ℂ)⁻¹ * r₁ - r₀ = mellinInv a Z t := by
    rw [hid]; ring
  rw [hsub_eq]
  exact norm_mellinInv_le ht

/-- **Asymptotic Residue Theorem for polynomial-factored Schwartz quotients** (Section 3.4.2).
Suppose `Φ` belongs to the vertical-strip Schwartz class on `Set.Ioi (-N - ε)` (`ε > 0`), `p` is a
nonzero complex polynomial, and `Z` agrees with `s ↦ Φ s / (p.eval s * s * (s - 1))` on
`{s | -N - ε < s.re} \ {0, 1}` (or away from a finite set `S` in that half-plane) while being
holomorphic on `{s | -N - ε < s.re} \ {0, 1}` with at most simple poles at `0` (residue `r₀`) and
`1` (residue `r₁`). Then for every `σ > 1` and `t > 0`:
1. `mellinInv σ Z t = (t : ℂ)⁻¹ * r₁ + r₀ + mellinInv (-(N : ℝ)) Z t`;
2. `‖mellinInv σ Z t - (t : ℂ)⁻¹ * r₁ - r₀‖ ≤ t ^ N / (2 * π) * ∫ x, ‖Z (-N + x * I)‖`. -/
theorem mellinInv_shift_of_poly_factorization {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {Φ Z : ℂ → ℂ} {p : Polynomial ℂ} (hp : p ≠ 0) {S : Finset ℂ}
    (hΦ : IsVerticalStripSchwartz Φ (Set.Ioi (-(N : ℝ) - ε)))
    (hZ_eq : ∀ s : ℂ, -(N : ℝ) - ε < s.re → s ∉ S →
      Z s = Φ s / (p.eval s * s * (s - 1)))
    (hZ_diff : DifferentiableOn ℂ Z ({s : ℂ | -(N : ℝ) - ε < s.re} \ ({0, 1} : Set ℂ)))
    {r₀ r₁ : ℂ}
    (hmero₀ : MeromorphicAt Z 0) (hord₀ : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt Z 0)
    (hres₀ : TauCeti.Contour.residue Z 0 = r₀)
    (hmero₁ : MeromorphicAt Z 1) (hord₁ : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt Z 1)
    (hres₁ : TauCeti.Contour.residue Z 1 = r₁)
    {σ : ℝ} (hσ : 1 < σ) {t : ℝ} (ht : 0 < t) :
    mellinInv σ Z t = (t : ℂ)⁻¹ * r₁ + r₀ + mellinInv (-(N : ℝ)) Z t ∧
    ‖mellinInv σ Z t - (t : ℂ)⁻¹ * r₁ - r₀‖ ≤
      t ^ N / (2 * Real.pi) * ∫ x : ℝ, ‖Z ((-(N : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖ := by
  set a : ℝ := -(N : ℝ)
  have ha_neg : a < 0 := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith
  set U : Set ℂ := {s : ℂ | a - ε < s.re}
  have hU_open : IsOpen U := isOpen_strip isOpen_Ioi
  have hstrip : {s : ℂ | a ≤ s.re ∧ s.re ≤ σ} ⊆ U := fun s hs ↦ by
    change a - ε < s.re
    linarith [hs.1]
  have hsub : Set.Icc a σ ⊆ Set.Ioi (a - ε) := fun x hx ↦ by
    change a - ε < x
    linarith [hx.1]
  -- Assemble the nonzero denominator polynomial `q(s) = p(s) * s * (s - 1)`.
  set q : Polynomial ℂ := p * Polynomial.X * (Polynomial.X - Polynomial.C 1)
  have hq_ne : q ≠ 0 := by
    have hX : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
    have hX1 : (Polynomial.X - Polynomial.C (1 : ℂ) : Polynomial ℂ) ≠ 0 := by
      intro h0
      have hval := congrArg (Polynomial.eval (0 : ℂ)) h0
      simp at hval
    exact mul_ne_zero (mul_ne_zero hp hX) hX1
  have hΦ_decay : IsVerticalStripRapidDecay Φ a σ := hΦ.isVerticalStripRapidDecay hsub
  have hdiv_decay : IsVerticalStripRapidDecay (fun s ↦ Φ s / q.eval s) a σ :=
    hΦ_decay.div_polynomial hq_ne
  -- Above `TS := max_{s ∈ S} ‖s‖ + 1`, `s ∉ S` so `Z s = Φ s / q.eval s`.
  classical
  set TS : ℝ := ((S.sup fun w ↦ ‖w‖₊ : NNReal) : ℝ) + 1
  have hZ_decay : IsVerticalStripRapidDecay Z a σ := by
    intro k
    obtain ⟨C, hC, T₀, hT₀, hb⟩ := hdiv_decay k
    refine ⟨C, hC, max T₀ TS, le_max_of_le_left hT₀, fun s hs htS ↦ ?_⟩
    have hs_notS : s ∉ S := by
      intro hsS
      have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      have h2 : ‖s‖ ≤ ((S.sup fun w ↦ ‖w‖₊ : NNReal) : ℝ) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun w ↦ ‖w‖₊) hsS)
      have h3 : TS ≤ |s.im| := (le_max_right T₀ TS).trans htS
      linarith
    have hs_re : a - ε < s.re := by linarith [hs.1]
    have hZs : Z s = Φ s / q.eval s := by
      rw [hZ_eq s hs_re hs_notS]
      simp [q]
    rw [hZs]
    exact hb s hs ((le_max_left T₀ TS).trans htS)
  have hres := mellinInv_shift_simple_poles_zero_one ha_neg hσ hU_open hstrip hZ_diff
    hmero₀ hord₀ hres₀ hmero₁ hord₁ hres₁ hZ_decay ht
  refine ⟨hres.1, ?_⟩
  have hpow : t ^ (-a) = t ^ N := by
    simp [a, Real.rpow_natCast]
  simpa only [hpow, a, Complex.ofReal_neg] using hres.2

/-! ### Concrete Non-Vacuity Witness -/

/-- The Gaussian-damped two-pole test function
`Z(s) = exp (s ^ 2) * (1 / (s - 1) - 1 / s)`, which has Gaussian rapid decay on every vertical
strip and simple poles at `s = 0` (residue `-1`) and `s = 1` (residue `exp 1`). -/
def gaussianTwoPoleZeta (s : ℂ) : ℂ :=
  Complex.exp (s ^ 2) * (1 / (s - 1) - 1 / s)

/-- Defining formula for `gaussianTwoPoleZeta`. -/
theorem gaussianTwoPoleZeta_def (s : ℂ) :
    gaussianTwoPoleZeta s = Complex.exp (s ^ 2) * (1 / (s - 1) - 1 / s) := by
  rfl

private lemma norm_cexp_sq (s : ℂ) :
    ‖Complex.exp (s ^ 2)‖ = Real.exp (s.re ^ 2 - s.im ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq, Complex.mul_re]

private lemma gaussian_exp_sq_rapidDecay (a b : ℝ) :
    IsVerticalStripRapidDecay (fun s : ℂ ↦ Complex.exp (s ^ 2)) a b := by
  intro k
  set M : ℝ := max |a| |b|
  set K : ℝ := Real.exp (M ^ 2) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, 1, zero_le_one, fun s hs ht ↦ ?_⟩
  have hre : |s.re| ≤ M := abs_le_max_abs_abs hs.1 hs.2
  have hre_sq : s.re ^ 2 ≤ M ^ 2 := by
    have h1 : s.re ^ 2 = |s.re| ^ 2 := (sq_abs s.re).symm
    rw [h1]
    nlinarith [abs_nonneg s.re]
  have him_sq : |s.im| ≤ s.im ^ 2 := by
    have h1 : s.im ^ 2 = |s.im| ^ 2 := (sq_abs s.im).symm
    rw [h1]
    nlinarith
  have hfact : |s.im| ^ k / (k.factorial : ℝ) ≤ Real.exp |s.im| :=
    Real.pow_div_factorial_le_exp |s.im| (abs_nonneg s.im) k
  have hpow_le : (1 + |s.im|) ^ k ≤ (2 : ℝ) ^ k * |s.im| ^ k := by
    have h1 : 1 + |s.im| ≤ 2 * |s.im| := by linarith
    calc
      (1 + |s.im|) ^ k ≤ (2 * |s.im|) ^ k := by gcongr
      _ = (2 : ℝ) ^ k * |s.im| ^ k := mul_pow 2 |s.im| k
  have hpow_exp : (1 + |s.im|) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (s.im ^ 2) := by
    have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 : |s.im| ^ k ≤ (k.factorial : ℝ) * Real.exp |s.im| := by
      rwa [div_le_iff₀ hfact_pos, mul_comm] at hfact
    have h2 : Real.exp |s.im| ≤ Real.exp (s.im ^ 2) := Real.exp_le_exp.mpr him_sq
    calc
      (1 + |s.im|) ^ k ≤ (2 : ℝ) ^ k * |s.im| ^ k := hpow_le
      _ ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ) * Real.exp |s.im|) := by gcongr
      _ ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ) * Real.exp (s.im ^ 2)) := by gcongr
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (s.im ^ 2) := by ring
  rw [norm_cexp_sq]
  have hexp_split : Real.exp (s.re ^ 2 - s.im ^ 2) =
      Real.exp (s.re ^ 2) * (Real.exp (s.im ^ 2))⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  rw [hexp_split]
  have hexp_im_pos : 0 < Real.exp (s.im ^ 2) := Real.exp_pos _
  calc
    Real.exp (s.re ^ 2) * (Real.exp (s.im ^ 2))⁻¹ * (1 + |s.im|) ^ k
      ≤ Real.exp (M ^ 2) * (Real.exp (s.im ^ 2))⁻¹ *
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (s.im ^ 2)) := by
        have h1 : Real.exp (s.re ^ 2) ≤ Real.exp (M ^ 2) := Real.exp_le_exp.mpr hre_sq
        gcongr
    _ = Real.exp (M ^ 2) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
          ((Real.exp (s.im ^ 2))⁻¹ * Real.exp (s.im ^ 2)) := by ring
    _ = Real.exp (M ^ 2) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
        rw [inv_mul_cancel₀ hexp_im_pos.ne', mul_one]
    _ ≤ K := by simp [K]

private lemma gaussianTwoPoleZeta_eq_div {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    gaussianTwoPoleZeta s = Complex.exp (s ^ 2) / (s * (s - 1)) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  simp only [gaussianTwoPoleZeta]
  field_simp [hs0, hs1']
  ring

private lemma gaussianTwoPoleZeta_rapidDecay (a b : ℝ) :
    IsVerticalStripRapidDecay gaussianTwoPoleZeta a b := by
  set q : Polynomial ℂ := Polynomial.X * (Polynomial.X - Polynomial.C 1)
  have hq_ne : q ≠ 0 := by
    have hX1 : (Polynomial.X - Polynomial.C (1 : ℂ) : Polynomial ℂ) ≠ 0 := by
      intro h0
      have hval := congrArg (Polynomial.eval (0 : ℂ)) h0
      simp at hval
    exact mul_ne_zero Polynomial.X_ne_zero hX1
  have hdiv := (gaussian_exp_sq_rapidDecay a b).div_polynomial hq_ne
  intro k
  obtain ⟨C, hC, T₀, hT₀, hb⟩ := hdiv k
  refine ⟨C, hC, max T₀ 1, le_max_of_le_left hT₀, fun s hs ht ↦ ?_⟩
  have him : 1 ≤ |s.im| := (le_max_right T₀ 1).trans ht
  have hs0 : s ≠ 0 := by
    intro h0; subst h0; simp at him; linarith
  have hs1 : s ≠ 1 := by
    intro h1; subst h1; simp at him; linarith
  rw [gaussianTwoPoleZeta_eq_div hs0 hs1]
  have hq_eval : q.eval s = s * (s - 1) := by simp [q]
  rw [← hq_eval]
  exact hb s hs ((le_max_left T₀ 1).trans ht)

private lemma gaussianTwoPoleZeta_differentiableOn :
    DifferentiableOn ℂ gaussianTwoPoleZeta (Set.univ \ ({0, 1} : Set ℂ)) := by
  intro s hs
  have hs0 : s ≠ 0 := fun h ↦ hs.2 (by simp [h])
  have hs1 : s ≠ 1 := fun h ↦ hs.2 (by simp [h])
  have hexp : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2)) s :=
    (Complex.differentiableAt_exp).comp s (differentiableAt_id.pow 2)
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (1 : ℂ) / (z - 1)) s :=
    (differentiableAt_const 1).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs1)
  have h0 : DifferentiableAt ℂ (fun z : ℂ ↦ (1 : ℂ) / z) s :=
    (differentiableAt_const 1).div differentiableAt_id hs0
  exact (hexp.mul (h1.sub h0)).differentiableWithinAt

private lemma gaussianTwoPoleZeta_pole_zero :
    MeromorphicAt gaussianTwoPoleZeta 0 ∧
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt gaussianTwoPoleZeta 0 ∧
    TauCeti.Contour.residue gaussianTwoPoleZeta 0 = -1 := by
  have hlim : Tendsto (fun z : ℂ ↦ (z - 0) * gaussianTwoPoleZeta z) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ Complex.exp (z ^ 2) * (z / (z - 1) - 1)) 0 := by
      refine (Complex.continuous_exp.comp (continuous_pow 2)).continuousAt.mul ?_
      exact (continuousAt_id.div (continuousAt_id.sub continuousAt_const) (by norm_num)).sub
        continuousAt_const
    have htend : Tendsto (fun z : ℂ ↦ Complex.exp (z ^ 2) * (z / (z - 1) - 1))
        (𝓝[≠] 0) (𝓝 (-1)) := by
      have hval : Complex.exp ((0 : ℂ) ^ 2) * ((0 : ℂ) / (0 - 1) - 1) = -1 := by simp
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    have hmem1 : {z : ℂ | z ≠ 1} ∈ 𝓝 (0 : ℂ) := isOpen_ne.mem_nhds zero_ne_one
    filter_upwards [nhdsWithin_le_nhds hmem1, self_mem_nhdsWithin] with z hz1 hz0
    have hz0' : z ≠ 0 := hz0
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    simp only [gaussianTwoPoleZeta, sub_zero]
    field_simp [hz0', hz1']
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ gaussianTwoPoleZeta z := by
    have hopen : IsOpen (Set.univ \ ({0, 1} : Set ℂ)) :=
      isOpen_univ.sdiff ((isClosed_singleton (x := (0 : ℂ))).union isClosed_singleton)
    have hmem : {z : ℂ | z ≠ 1} ∈ 𝓝 (0 : ℂ) := isOpen_ne.mem_nhds zero_ne_one
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hz1 hz0
    have hz0' : z ≠ 0 := hz0
    exact gaussianTwoPoleZeta_differentiableOn.differentiableAt
      (hopen.mem_nhds ⟨Set.mem_univ z, by simp [hz0', hz1]⟩)
  have hmero : MeromorphicAt gaussianTwoPoleZeta 0 :=
    TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd hlim
  have hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt gaussianTwoPoleZeta 0 :=
    TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul hlim
  have hres : TauCeti.Contour.residue gaussianTwoPoleZeta 0 = -1 :=
    TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim
  exact ⟨hmero, hord, hres⟩

private lemma gaussianTwoPoleZeta_pole_one :
    MeromorphicAt gaussianTwoPoleZeta 1 ∧
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt gaussianTwoPoleZeta 1 ∧
    TauCeti.Contour.residue gaussianTwoPoleZeta 1 = (Real.exp 1 : ℂ) := by
  have hlim : Tendsto (fun z : ℂ ↦ (z - 1) * gaussianTwoPoleZeta z) (𝓝[≠] 1)
      (𝓝 (Real.exp 1 : ℂ)) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ Complex.exp (z ^ 2) * (1 - (z - 1) / z)) 1 := by
      refine (Complex.continuous_exp.comp (continuous_pow 2)).continuousAt.mul ?_
      exact continuousAt_const.sub
        ((continuousAt_id.sub continuousAt_const).div continuousAt_id one_ne_zero)
    have htend : Tendsto (fun z : ℂ ↦ Complex.exp (z ^ 2) * (1 - (z - 1) / z))
        (𝓝[≠] 1) (𝓝 (Real.exp 1 : ℂ)) := by
      have hval : Complex.exp ((1 : ℂ) ^ 2) * (1 - ((1 : ℂ) - 1) / 1) = (Real.exp 1 : ℂ) := by
        simp [Complex.ofReal_exp]
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    have hmem0 : {z : ℂ | z ≠ 0} ∈ 𝓝 (1 : ℂ) := isOpen_ne.mem_nhds one_ne_zero
    filter_upwards [nhdsWithin_le_nhds hmem0, self_mem_nhdsWithin] with z hz0 hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    simp only [gaussianTwoPoleZeta]
    field_simp [hz0, hz1']
  have hd : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ gaussianTwoPoleZeta z := by
    have hopen : IsOpen (Set.univ \ ({0, 1} : Set ℂ)) :=
      isOpen_univ.sdiff ((isClosed_singleton (x := (0 : ℂ))).union isClosed_singleton)
    have hmem : {z : ℂ | z ≠ 0} ∈ 𝓝 (1 : ℂ) := isOpen_ne.mem_nhds one_ne_zero
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hz0 hz1
    have hz1' : z ≠ 1 := hz1
    exact gaussianTwoPoleZeta_differentiableOn.differentiableAt
      (hopen.mem_nhds ⟨Set.mem_univ z, by simp [hz0, hz1']⟩)
  have hmero : MeromorphicAt gaussianTwoPoleZeta 1 :=
    TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd hlim
  have hord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt gaussianTwoPoleZeta 1 :=
    TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul hlim
  have hres : TauCeti.Contour.residue gaussianTwoPoleZeta 1 = (Real.exp 1 : ℂ) :=
    TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim
  exact ⟨hmero, hord, hres⟩

/-- The residue of `gaussianTwoPoleZeta` at `0` is `-1`. -/
@[simp]
theorem residue_gaussianTwoPoleZeta_zero :
    TauCeti.Contour.residue gaussianTwoPoleZeta 0 = -1 :=
  gaussianTwoPoleZeta_pole_zero.2.2

/-- The residue of `gaussianTwoPoleZeta` at `1` is `exp 1`. -/
@[simp]
theorem residue_gaussianTwoPoleZeta_one :
    TauCeti.Contour.residue gaussianTwoPoleZeta 1 = (Real.exp 1 : ℂ) :=
  gaussianTwoPoleZeta_pole_one.2.2

/-- **Exact contour shift for the Gaussian two-pole witness.** For every `N > 0`, `σ > 1`, and
`t > 0`, shifting the inverse Mellin integral of `gaussianTwoPoleZeta` from `Re s = σ` to
`Re s = -N` yields
`mellinInv σ gaussianTwoPoleZeta t = (t : ℂ)⁻¹ * (Real.exp 1 : ℂ) + (-1) + mellinInv (-N) ...`. -/
theorem mellinInv_shift_gaussianTwoPoleZeta {N : ℕ} (hN : 0 < N) {σ t : ℝ} (hσ : 1 < σ)
    (ht : 0 < t) :
    mellinInv σ gaussianTwoPoleZeta t =
      (t : ℂ)⁻¹ * (Real.exp 1 : ℂ) + (-1) + mellinInv (-(N : ℝ)) gaussianTwoPoleZeta t := by
  have ha : -(N : ℝ) < 0 := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith
  obtain ⟨hm0, ho0, hr0⟩ := gaussianTwoPoleZeta_pole_zero
  obtain ⟨hm1, ho1, hr1⟩ := gaussianTwoPoleZeta_pole_one
  exact (mellinInv_shift_simple_poles_zero_one ha hσ isOpen_univ (Set.subset_univ _)
    gaussianTwoPoleZeta_differentiableOn hm0 ho0 hr0 hm1 ho1 hr1
    (gaussianTwoPoleZeta_rapidDecay (-(N : ℝ)) σ) ht).1

/-- **`O(t ^ N)` remainder estimate for the Gaussian two-pole witness.** For every `N > 0`,
`σ > 1`, and `t > 0`,
`‖mellinInv σ gaussianTwoPoleZeta t - (t : ℂ)⁻¹ * (Real.exp 1 : ℂ) - (-1)‖ ≤`
`t ^ N / (2 * π) * ∫ x, ‖gaussianTwoPoleZeta (-N + x * I)‖`. -/
theorem norm_mellinInv_gaussianTwoPoleZeta_sub_le {N : ℕ} (hN : 0 < N) {σ t : ℝ} (hσ : 1 < σ)
    (ht : 0 < t) :
    ‖mellinInv σ gaussianTwoPoleZeta t - (t : ℂ)⁻¹ * (Real.exp 1 : ℂ) - (-1)‖ ≤
      t ^ N / (2 * Real.pi) *
        ∫ x : ℝ, ‖gaussianTwoPoleZeta ((-(N : ℝ) : ℂ) + (x : ℂ) * Complex.I)‖ := by
  have ha : -(N : ℝ) < 0 := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith
  obtain ⟨hm0, ho0, hr0⟩ := gaussianTwoPoleZeta_pole_zero
  obtain ⟨hm1, ho1, hr1⟩ := gaussianTwoPoleZeta_pole_one
  have hbound := (mellinInv_shift_simple_poles_zero_one ha hσ isOpen_univ (Set.subset_univ _)
    gaussianTwoPoleZeta_differentiableOn hm0 ho0 hr0 hm1 ho1 hr1
    (gaussianTwoPoleZeta_rapidDecay (-(N : ℝ)) σ) ht).2
  have hpow : t ^ (-(-(N : ℝ))) = t ^ N := by simp [Real.rpow_natCast]
  simpa only [hpow, Complex.ofReal_neg] using hbound

end NumberField.IdelicZeta
