module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Rev
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.Fourier.DolphChebyshev.ExtremalGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Discrete Dolph--Chebyshev Window and Minimax Optimality

This module constructs the discrete Dolph--Chebyshev finite-impulse-response (FIR) window via
Duhamel's cosine DFT synthesis formula and proves its exact frequency-domain properties and Dolph's
minimax optimality theorem:

1. **Duhamel DFT synthesis and closed-form DTFT**: `PaperLib.DolphChebyshev.window`, normalized
   DTFT `PaperLib.DolphChebyshev.dtftResponse`, closed-form Chebyshev frequency response
   `PaperLib.DolphChebyshev.chebyshevResponse`, palindromic symmetry
   `PaperLib.DolphChebyshev.window_rev`, exact DTFT identity
   `PaperLib.DolphChebyshev.dtftResponse_window_eq`, and unit DC normalization
   `PaperLib.DolphChebyshev.dtftResponse_window_zero` and `PaperLib.DolphChebyshev.sum_window_eq`.
2. **Equiripple sidelobe attenuation and mainlobe-width inversion**: relative sidelobe level
   `PaperLib.DolphChebyshev.sidelobeLevel`, decibel sidelobe level
   `PaperLib.DolphChebyshev.sidelobeLevelDB`, equiripple mainlobe width
   `PaperLib.DolphChebyshev.mainlobeWidth`, closed-form inversion formulas
   `PaperLib.DolphChebyshev.designParamOfMainlobe` and
   `PaperLib.DolphChebyshev.designParamOfAttenuationDB`, energy-unit normalization
   `PaperLib.DolphChebyshev.energyNormWindow`, sidelobe band characterization
   `PaperLib.DolphChebyshev.mem_sidelobe_band_iff`, and equiripple peak attainment
   `PaperLib.DolphChebyshev.norm_dtftResponse_window_eq_sidelobe_at_extremum`.
3. **Dolph's minimax optimality and uniqueness**: real Chebyshev polynomial factorization
   `PaperLib.DolphChebyshev.symmetric_dtftResponse_eq_poly` for palindromic windows, minimax
   sidelobe optimality `PaperLib.DolphChebyshev.dolphChebyshev_minimax_sidelobe`, uniqueness of
   the extremal window `PaperLib.DolphChebyshev.dolphChebyshev_minimax_unique`, narrowest-mainlobe
   optimality `PaperLib.DolphChebyshev.dolphChebyshev_narrowest_mainlobe`, and symmetry sharpness
   `PaperLib.DolphChebyshev.dolphChebyshev_symmetry_sharpness`.

## Main definitions

* `PaperLib.DolphChebyshev.window`, `PaperLib.DolphChebyshev.dtftResponse`,
  `PaperLib.DolphChebyshev.chebyshevResponse`, `PaperLib.DolphChebyshev.sidelobeLevel`,
  `PaperLib.DolphChebyshev.sidelobeLevelDB`, `PaperLib.DolphChebyshev.mainlobeWidth`,
  `PaperLib.DolphChebyshev.designParamOfMainlobe`,
  `PaperLib.DolphChebyshev.designParamOfAttenuationDB`,
  `PaperLib.DolphChebyshev.energyNormWindow`.

## Main results

* Time-frequency and equiripple properties: `PaperLib.DolphChebyshev.window_rev`,
  `PaperLib.DolphChebyshev.dtftResponse_window_eq`,
  `PaperLib.DolphChebyshev.dtftResponse_window_zero`, `PaperLib.DolphChebyshev.sum_window_eq`,
  `PaperLib.DolphChebyshev.sidelobeLevel_eq_inv_cosh`, `PaperLib.DolphChebyshev.sidelobeLevel_pos`,
  `PaperLib.DolphChebyshev.sidelobeLevel_lt_one`,
  `PaperLib.DolphChebyshev.norm_dtftResponse_window_eq`,
  `PaperLib.DolphChebyshev.norm_dtftResponse_window_le_sidelobe`,
  `PaperLib.DolphChebyshev.mem_sidelobe_band_iff`,
  `PaperLib.DolphChebyshev.norm_dtftResponse_window_eq_sidelobe_at_extremum`,
  `PaperLib.DolphChebyshev.one_lt_designParamOfMainlobe`,
  `PaperLib.DolphChebyshev.mainlobeWidth_designParamOfMainlobe`,
  `PaperLib.DolphChebyshev.sidelobeLevelDB_designParamOfMainlobe`,
  `PaperLib.DolphChebyshev.sidelobeLevelDB_designParamOfAttenuationDB`.
* Minimax optimality, uniqueness, and sharpness:
  `PaperLib.DolphChebyshev.symmetric_dtftResponse_eq_poly`,
  `PaperLib.DolphChebyshev.dolphChebyshev_minimax_sidelobe`,
  `PaperLib.DolphChebyshev.dolphChebyshev_minimax_unique`,
  `PaperLib.DolphChebyshev.dolphChebyshev_narrowest_mainlobe`,
  `PaperLib.DolphChebyshev.dolphChebyshev_symmetry_sharpness`.

## References

* P. Lynch, *The Dolph–Chebyshev Window: A Simple Optimal Filter*, Monthly Weather Review
  125 (1997), no. 4, 655–660, `doi:10.1175/1520-0493(1997)125<0655:tdcwas>2.0.co;2`.
* K. Duda, *DFT Interpolation Algorithm for Kaiser–Bessel and Dolph–Chebyshev Windows*,
  IEEE Trans. Instrum. Meas. 60 (2011), no. 3, 784–790, `doi:10.1109/tim.2010.2046594`.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Extended Edition,
  SIAM, 2019, `doi:10.1137/1.9781611975949`.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, 1939,
  `doi:10.1090/coll/023`.
-/

public section

open scoped _root_.Polynomial

namespace PaperLib.DolphChebyshev

/-! ### Section 1: Discrete Dolph--Chebyshev Window, Normalized DTFT, and Design Parameters -/

/-- Length-`N` discrete Dolph--Chebyshev window with design parameter `x₀`, defined by Duhamel's
cosine DFT synthesis formula (returning `0` when `N = 0`). -/
noncomputable def window (N : ℕ) (x₀ : ℝ) (n : Fin N) : ℝ :=
  if N = 0 then 0
  else
    (1 / (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀) *
      ∑ k : Fin N,
        (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
          (x₀ * Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) *
          Real.cos (Real.pi * (2 * (n : ℝ) - (N : ℝ) + 1) * (k : ℝ) / (N : ℝ))

theorem window_def (N : ℕ) (x₀ : ℝ) :
    window N x₀ = fun n : Fin N ↦
      if N = 0 then 0
      else
        (1 / (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀) *
          ∑ k : Fin N,
            (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
              (x₀ * Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) *
              Real.cos (Real.pi * (2 * (n : ℝ) - (N : ℝ) + 1) * (k : ℝ) / (N : ℝ)) := by
  rfl

theorem window_apply (N : ℕ) (x₀ : ℝ) (n : Fin N) :
    window N x₀ n =
      if N = 0 then 0
      else
        (1 / (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀) *
          ∑ k : Fin N,
            (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
              (x₀ * Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) *
              Real.cos (Real.pi * (2 * (n : ℝ) - (N : ℝ) + 1) * (k : ℝ) / (N : ℝ)) := by
  rfl

/-- Normalized discrete-time Fourier transform (DTFT) of a length-`N` real sequence `c` at
normalized bin frequency `x : ℝ`. -/
noncomputable def dtftResponse (N : ℕ) (c : Fin N → ℝ) (x : ℝ) : ℂ :=
  (1 / (N : ℂ)) *
    ∑ n : Fin N, (c n : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (N : ℂ))

theorem dtftResponse_def (N : ℕ) (c : Fin N → ℝ) :
    dtftResponse N c = fun x : ℝ ↦
      (1 / (N : ℂ)) *
        ∑ n : Fin N,
          (c n : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (N : ℂ)) := by
  rfl

theorem dtftResponse_apply (N : ℕ) (c : Fin N → ℝ) (x : ℝ) :
    dtftResponse N c x =
      (1 / (N : ℂ)) *
        ∑ n : Fin N,
          (c n : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (N : ℂ)) := by
  rfl

/-- Closed-form Chebyshev frequency response associated with window length `N`, design parameter
`x₀`, and normalized bin frequency `x : ℝ`. -/
noncomputable def chebyshevResponse (N : ℕ) (x₀ x : ℝ) : ℂ :=
  (1 / (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ)) *
    Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) *
    (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval (x₀ * Real.cos (Real.pi * x / N)) : ℝ) : ℂ)

theorem chebyshevResponse_def (N : ℕ) (x₀ : ℝ) :
    chebyshevResponse N x₀ = fun x : ℝ ↦
      (1 / (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) *
        (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
          (x₀ * Real.cos (Real.pi * x / N)) : ℝ) : ℂ) := by
  rfl

theorem chebyshevResponse_apply (N : ℕ) (x₀ x : ℝ) :
    chebyshevResponse N x₀ x =
      (1 / (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) *
        (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
          (x₀ * Real.cos (Real.pi * x / N)) : ℝ) : ℂ) := by
  rfl

/-- Relative peak sidelobe amplitude `1 / T_{N - 1}(x₀)` of the length-`N` Dolph--Chebyshev window
with design parameter `x₀`. -/
noncomputable def sidelobeLevel (N : ℕ) (x₀ : ℝ) : ℝ :=
  1 / (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀

theorem sidelobeLevel_def (N : ℕ) :
    sidelobeLevel N = fun x₀ : ℝ ↦ 1 / (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ := by
  rfl

theorem sidelobeLevel_apply (N : ℕ) (x₀ : ℝ) :
    sidelobeLevel N x₀ = 1 / (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ := by
  rfl

/-- Relative sidelobe level in decibels, `20 * log₁₀ (sidelobeLevel N x₀)` (so positive
sidelobe attenuation `attDB > 0` corresponds to `-attDB` dB). -/
noncomputable def sidelobeLevelDB (N : ℕ) (x₀ : ℝ) : ℝ :=
  20 * Real.logb 10 (sidelobeLevel N x₀)

theorem sidelobeLevelDB_def (N : ℕ) :
    sidelobeLevelDB N = fun x₀ : ℝ ↦ 20 * Real.logb 10 (sidelobeLevel N x₀) := by
  rfl

theorem sidelobeLevelDB_apply (N : ℕ) (x₀ : ℝ) :
    sidelobeLevelDB N x₀ = 20 * Real.logb 10 (sidelobeLevel N x₀) := by
  rfl

/-- Equiripple mainlobe width `(2 * N / π) * arccos (1 / x₀)` in normalized DFT bin units. -/
noncomputable def mainlobeWidth (N : ℕ) (x₀ : ℝ) : ℝ :=
  (2 * (N : ℝ) / Real.pi) * Real.arccos (1 / x₀)

theorem mainlobeWidth_def (N : ℕ) :
    mainlobeWidth N = fun x₀ : ℝ ↦ (2 * (N : ℝ) / Real.pi) * Real.arccos (1 / x₀) := by
  rfl

theorem mainlobeWidth_apply (N : ℕ) (x₀ : ℝ) :
    mainlobeWidth N x₀ = (2 * (N : ℝ) / Real.pi) * Real.arccos (1 / x₀) := by
  rfl

/-- Dolph--Chebyshev design parameter `x₀ = 1 / cos (π * wMain / (2 * N))` achieving equiripple
mainlobe width `wMain`. -/
noncomputable def designParamOfMainlobe (N : ℕ) (wMain : ℝ) : ℝ :=
  1 / Real.cos (Real.pi * wMain / (2 * (N : ℝ)))

theorem designParamOfMainlobe_def (N : ℕ) :
    designParamOfMainlobe N = fun wMain : ℝ ↦ 1 / Real.cos (Real.pi * wMain / (2 * (N : ℝ))) := by
  rfl

theorem designParamOfMainlobe_apply (N : ℕ) (wMain : ℝ) :
    designParamOfMainlobe N wMain = 1 / Real.cos (Real.pi * wMain / (2 * (N : ℝ))) := by
  rfl

/-- Dolph--Chebyshev design parameter `x₀ = cosh (arcosh (10 ^ (attDB / 20)) / (N - 1))`
achieving sidelobe attenuation `attDB` dB (`sidelobeLevelDB N x₀ = -attDB`). -/
noncomputable def designParamOfAttenuationDB (N : ℕ) (attDB : ℝ) : ℝ :=
  Real.cosh (Real.arcosh ((10 : ℝ) ^ (attDB / 20)) / ((N - 1 : ℕ) : ℝ))

theorem designParamOfAttenuationDB_def (N : ℕ) :
    designParamOfAttenuationDB N =
      fun attDB : ℝ ↦ Real.cosh (Real.arcosh ((10 : ℝ) ^ (attDB / 20)) / ((N - 1 : ℕ) : ℝ)) := by
  rfl

theorem designParamOfAttenuationDB_apply (N : ℕ) (attDB : ℝ) :
    designParamOfAttenuationDB N attDB =
      Real.cosh (Real.arcosh ((10 : ℝ) ^ (attDB / 20)) / ((N - 1 : ℕ) : ℝ)) := by
  rfl

/-- Unit-mean-square-energy normalized Dolph--Chebyshev window
`sqrt (N / ∑ m, window N x₀ m ^ 2) * window N x₀ n`. -/
noncomputable def energyNormWindow (N : ℕ) (x₀ : ℝ) (n : Fin N) : ℝ :=
  Real.sqrt ((N : ℝ) / ∑ m : Fin N, window N x₀ m ^ 2) * window N x₀ n

theorem energyNormWindow_def (N : ℕ) (x₀ : ℝ) :
    energyNormWindow N x₀ = fun n : Fin N ↦
      Real.sqrt ((N : ℝ) / ∑ m : Fin N, window N x₀ m ^ 2) * window N x₀ n := by
  rfl

theorem energyNormWindow_apply (N : ℕ) (x₀ : ℝ) (n : Fin N) :
    energyNormWindow N x₀ n =
      Real.sqrt ((N : ℝ) / ∑ m : Fin N, window N x₀ m ^ 2) * window N x₀ n := by
  rfl

/-! ### Section 2: Palindromic Symmetry, Laurent Expansion, and Exact DTFT Identity -/

private lemma coe_rev {N : ℕ} (n : Fin N) : ((n.rev : ℕ) : ℝ) = (N : ℝ) - 1 - (n : ℝ) := by
  have hn : (n : ℕ) < N := n.isLt
  rw [Fin.val_rev, Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma one_le_eval_T_of_one_le (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ (Polynomial.Chebyshev.T ℝ m).eval x := by
  rw [PaperLib.Polynomial.Chebyshev.eval_T_of_one_le m hx]
  exact Real.one_le_cosh _

/-- Palindromic symmetry of the discrete Dolph--Chebyshev window:
`window N x₀ n.rev = window N x₀ n` for every `n : Fin N`. -/
@[simp]
theorem window_rev (N : ℕ) (x₀ : ℝ) (n : Fin N) : window N x₀ n.rev = window N x₀ n := by
  simp only [window_apply]
  split_ifs with hN
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [← Real.cos_neg]
    congr 1
    rw [coe_rev n]
    ring

private lemma exists_laurent_chebyshev_T (m : ℕ) (x₀ : ℝ) :
    ∃ a : Fin (m + 1) → ℝ, ∀ z : ℂ, z ≠ 0 →
      z ^ m * (Polynomial.Chebyshev.T ℂ m).eval ((x₀ : ℂ) * (z + z⁻¹) / 2) =
        ∑ n : Fin (m + 1), (a n : ℂ) * (z ^ 2) ^ (n : ℕ) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun _ ↦ 1, fun z _ ↦ ?_⟩
    simp
  | one =>
    refine ⟨fun _ ↦ x₀ / 2, fun z hz ↦ ?_⟩
    have hT1 : Polynomial.Chebyshev.T ℂ ((1 : ℕ) : ℤ) = Polynomial.X := by simp
    rw [Fin.sum_univ_two, hT1, Polynomial.eval_X, pow_one]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]
    push_cast
    calc
      z * ((x₀ : ℂ) * (z + z⁻¹) / 2)
        = (x₀ : ℂ) / 2 * (z * z + z * z⁻¹) := by ring
      _ = (x₀ : ℂ) / 2 * (z ^ 2 + 1) := by rw [mul_inv_cancel₀ hz, sq]
      _ = (x₀ : ℂ) / 2 + (x₀ : ℂ) / 2 * z ^ 2 := by ring
  | more k ih1 ih2 =>
    obtain ⟨a₁, ha₁⟩ := ih1
    obtain ⟨a₂, ha₂⟩ := ih2
    refine ⟨fun n ↦
      (if h : (n : ℕ) < k + 2 then x₀ * a₂ ⟨n, h⟩ else 0) +
      (if h : 1 ≤ (n : ℕ) then x₀ * a₂ ⟨(n : ℕ) - 1, by omega⟩ else 0) -
      (if h : 1 ≤ (n : ℕ) ∧ (n : ℕ) < k + 2 then a₁ ⟨(n : ℕ) - 1, by omega⟩ else 0), ?_⟩
    intro z hz
    set w : ℂ := (x₀ : ℂ) * (z + z⁻¹) / 2
    have hrec : Polynomial.Chebyshev.T ℂ ((k : ℤ) + 2) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℂ ((k : ℤ) + 1) -
          Polynomial.Chebyshev.T ℂ (k : ℤ) :=
      Polynomial.Chebyshev.T_add_two ℂ (k : ℤ)
    have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    have hcast2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
    have h2zw : 2 * z * w = (x₀ : ℂ) * (z ^ 2 + 1) := by
      calc
        2 * z * w = (x₀ : ℂ) * (z * z + z * z⁻¹) := by simp only [w]; ring
        _ = (x₀ : ℂ) * (z ^ 2 + 1) := by rw [mul_inv_cancel₀ hz, sq]
    have hlhs : z ^ (k + 2) * (Polynomial.Chebyshev.T ℂ (k + 2 : ℕ)).eval w =
        (∑ j : Fin (k + 2), ((x₀ * a₂ j : ℝ) : ℂ) * (z ^ 2) ^ ((j : ℕ) + 1)) +
        (∑ j : Fin (k + 2), ((x₀ * a₂ j : ℝ) : ℂ) * (z ^ 2) ^ (j : ℕ)) -
        (∑ i : Fin (k + 1), (a₁ i : ℂ) * (z ^ 2) ^ ((i : ℕ) + 1)) := by
      calc
        z ^ (k + 2) * (Polynomial.Chebyshev.T ℂ (k + 2 : ℕ)).eval w
          = (2 * z * w) * (z ^ (k + 1) * (Polynomial.Chebyshev.T ℂ (k + 1 : ℕ)).eval w) -
              z ^ 2 * (z ^ k * (Polynomial.Chebyshev.T ℂ k).eval w) := by
            rw [hcast2, hcast1, hrec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
              Polynomial.eval_ofNat, Polynomial.eval_X]
            ring
        _ = (x₀ : ℂ) * (z ^ 2 + 1) *
              (∑ j : Fin (k + 2), (a₂ j : ℂ) * (z ^ 2) ^ (j : ℕ)) -
              z ^ 2 * (∑ i : Fin (k + 1), (a₁ i : ℂ) * (z ^ 2) ^ (i : ℕ)) := by
            rw [h2zw, ha₂ z hz, ha₁ z hz]
        _ = (∑ j : Fin (k + 2), ((x₀ * a₂ j : ℝ) : ℂ) * (z ^ 2) ^ ((j : ℕ) + 1)) +
            (∑ j : Fin (k + 2), ((x₀ * a₂ j : ℝ) : ℂ) * (z ^ 2) ^ (j : ℕ)) -
            (∑ i : Fin (k + 1), (a₁ i : ℂ) * (z ^ 2) ^ ((i : ℕ) + 1)) := by
            simp only [Finset.mul_sum, add_mul, mul_add, pow_succ, Complex.ofReal_mul,
              Finset.sum_add_distrib]
            congr 1
            · congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
            · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs1 : (∑ n : Fin (k + 3),
        ((if h : (n : ℕ) < k + 2 then x₀ * a₂ ⟨n, h⟩ else 0 : ℝ) : ℂ) *
          (z ^ 2) ^ (n : ℕ)) =
        ∑ j : Fin (k + 2), ((x₀ * a₂ j : ℝ) : ℂ) * (z ^ 2) ^ (j : ℕ) := by
      rw [Fin.sum_univ_castSucc]
      simp
    have hs2 : (∑ n : Fin (k + 3),
        ((if h : 1 ≤ (n : ℕ) then x₀ * a₂ ⟨(n : ℕ) - 1, by omega⟩ else 0 : ℝ) : ℂ) *
          (z ^ 2) ^ (n : ℕ)) =
        ∑ j : Fin (k + 2), ((x₀ * a₂ j : ℝ) : ℂ) * (z ^ 2) ^ ((j : ℕ) + 1) := by
      rw [Fin.sum_univ_succ]
      simp
    have hs3 : (∑ n : Fin (k + 3),
        ((if h : 1 ≤ (n : ℕ) ∧ (n : ℕ) < k + 2 then
          a₁ ⟨(n : ℕ) - 1, by omega⟩ else 0 : ℝ) : ℂ) * (z ^ 2) ^ (n : ℕ)) =
        ∑ i : Fin (k + 1), (a₁ i : ℂ) * (z ^ 2) ^ ((i : ℕ) + 1) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceDIte,
        Complex.ofReal_zero, zero_mul, zero_add]
      rw [Fin.sum_univ_castSucc]
      have hle : ∀ i : Fin (k + 1), (i : ℕ) ≤ k := fun i ↦ Nat.le_of_lt_succ i.isLt
      simp [hle]
    rw [hlhs, ← hs1, ← hs2, ← hs3]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [add_comm (∑ x : Fin (k + 3), _)]

private lemma sum_exp_root_of_unity {N : ℕ} (hN : 1 ≤ N) (m n : Fin N) :
    ∑ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) * (k : ℂ) / (N : ℂ)) =
      if m = n then (N : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) / (N : ℂ))
  have hsum : (∑ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) * (k : ℂ) / (N : ℂ))) =
      ∑ k ∈ Finset.range N, ζ ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum]
  split_ifs with hmn
  · subst hmn
    have hζ : ζ = 1 := by simp [ζ]
    simp [hζ]
  · have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp : (N : ℕ) * (2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) / (N : ℂ)) =
          (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
        push_cast
        ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨q, hq⟩ := hζ1
      have h1 : (2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) / (N : ℂ)) =
          ((2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      have h2 : (q : ℂ) * (2 * Real.pi * Complex.I) =
          (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h1, h2] at hq
      have hre_eq : 2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (N : ℝ) =
          (q : ℝ) * (2 * Real.pi) := by
        simpa using congr_arg Complex.im hq
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hdiv : (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (N : ℝ) = (q : ℝ) := by
        calc
          (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (N : ℝ)
            = (2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (N : ℝ)) / (2 * Real.pi) := by
              field_simp [h2pi]
          _ = ((q : ℝ) * (2 * Real.pi)) / (2 * Real.pi) := by rw [hre_eq]
          _ = (q : ℝ) := by field_simp [h2pi]
      have hint_mul : (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) = (q : ℝ) * (N : ℝ) :=
        (div_eq_iff hN_pos.ne').mp hdiv
      have hint : (n : ℤ) - (m : ℤ) = q * (N : ℤ) := by exact_mod_cast hint_mul
      have hn_lt : (n : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr n.isLt
      have hm_lt : (m : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr m.isLt
      rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
      · have hle : q * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
        omega
      · simp only [zero_mul] at hint
        exact hmn (Fin.ext (by omega))
      · have hge : (N : ℤ) ≤ q * (N : ℤ) := by nlinarith
        omega
    rw [geom_sum_eq hζ_ne N, hζN, sub_self, zero_div]

private lemma sum_dtftResponse_mul_exp {N : ℕ} (hN : 1 ≤ N) (c : Fin N → ℝ) (m : Fin N) :
    (∑ k : Fin N,
      dtftResponse N c (k : ℝ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ))) =
      (c m : ℂ) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hswap : (∑ k : Fin N,
      dtftResponse N c (k : ℝ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ))) =
      (1 / (N : ℂ)) * ∑ n : Fin N, (c n : ℂ) *
        ∑ k : Fin N,
          Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) * (k : ℂ) / (N : ℂ)) := by
    have h1 : (∑ k : Fin N,
        dtftResponse N c (k : ℝ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ))) =
        ∑ k : Fin N, ∑ n : Fin N,
          (1 / (N : ℂ)) * ((c n : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dtftResponse_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Complex.ofReal_natCast]
      ring
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) * (k : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [← hexp]
    ring
  rw [hswap]
  have hortho : (∑ n : Fin N, (c n : ℂ) *
      ∑ k : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) * (k : ℂ) / (N : ℂ))) =
      (c m : ℂ) * (N : ℂ) := by
    have hterm : (∑ n : Fin N, (c n : ℂ) *
        ∑ k : Fin N,
          Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) * (k : ℂ) / (N : ℂ))) =
        ∑ n : Fin N, (c n : ℂ) * (if n = m then (N : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [sum_exp_root_of_unity hN n m]
    rw [hterm]
    simp
  rw [hortho]
  field_simp [hN_ne]

private lemma eq_of_dtftResponse_eq {N : ℕ} (hN : 1 ≤ N) {c₁ c₂ : Fin N → ℝ}
    (heq : ∀ x : ℝ, dtftResponse N c₁ x = dtftResponse N c₂ x) :
    c₁ = c₂ := by
  ext m
  have hsum : (∑ k : Fin N,
      dtftResponse N c₁ (k : ℝ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ))) =
      ∑ k : Fin N,
        dtftResponse N c₂ (k : ℝ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [heq (k : ℝ)]
  rw [sum_dtftResponse_mul_exp hN c₁ m, sum_dtftResponse_mul_exp hN c₂ m] at hsum
  exact Complex.ofReal_injective hsum

/-- Exact closed-form DTFT identity for the discrete Dolph--Chebyshev window: for `1 ≤ N` and
`1 ≤ x₀`, `dtftResponse N (window N x₀) x = chebyshevResponse N x₀ x` for every `x : ℝ`. -/
theorem dtftResponse_window_eq {N : ℕ} (hN : 1 ≤ N) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (x : ℝ) :
    dtftResponse N (window N x₀) x = chebyshevResponse N x₀ x := by
  have hN_ne_nat : N ≠ 0 := by omega
  have hN_ne_complex : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne_nat
  have hT₀_ge : 1 ≤ (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ :=
    one_le_eval_T_of_one_le (N - 1) hx₀
  have hT₀_ne : (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ ≠ 0 := by linarith
  have hT₀_complex_ne : (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hT₀_ne
  obtain ⟨a₀, ha₀⟩ := exists_laurent_chebyshev_T (N - 1) x₀
  let c₀ : Fin N → ℝ := fun n ↦
    ((N : ℝ) / (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀) * a₀ (n.cast (by omega))
  have hcheb_eq : ∀ y : ℝ, chebyshevResponse N x₀ y = dtftResponse N c₀ y := by
    intro y
    set z : ℂ := Complex.exp (-Real.pi * Complex.I * (y : ℂ) / (N : ℂ))
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz_pow : z ^ (N - 1) =
        Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (y : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hz_sq_pow : ∀ n : ℕ, (z ^ 2) ^ n =
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ) / (N : ℂ)) := by
      intro n
      rw [← pow_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hcos_eq : (x₀ : ℂ) * (z + z⁻¹) / 2 = ((x₀ * Real.cos (Real.pi * y / N) : ℝ) : ℂ) := by
      set θ : ℝ := Real.pi * y / N
      have hz1 : z = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
        simp only [z, θ]
        congr 1
        push_cast
        ring
      have hz2 : z⁻¹ = Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [hz1, ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [hz2, hz1, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have hTeval : (Polynomial.Chebyshev.T ℂ (N - 1 : ℕ)).eval ((x₀ : ℂ) * (z + z⁻¹) / 2) =
        (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
          (x₀ * Real.cos (Real.pi * y / N)) : ℝ) : ℂ) := by
      rw [hcos_eq, ← Polynomial.Chebyshev.complex_ofReal_eval_T]
    have haz := ha₀ z hz_ne
    rw [hz_pow, hTeval] at haz
    have hsum_cast : (∑ n : Fin ((N - 1) + 1), (a₀ n : ℂ) * (z ^ 2) ^ (n : ℕ)) =
        (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ) * dtftResponse N c₀ y := by
      have hcast : N = (N - 1) + 1 := by omega
      rw [← (Fin.castOrderIso hcast).sum_comp, dtftResponse_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change (a₀ (n.cast hcast) : ℂ) * (z ^ 2) ^ ((n.cast hcast : Fin ((N - 1) + 1)) : ℕ) = _
      rw [Fin.val_cast, hz_sq_pow n]
      simp only [c₀, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hN_ne_complex, hT₀_complex_ne]
    rw [chebyshevResponse_apply, mul_assoc, haz, hsum_cast]
    field_simp [hT₀_complex_ne]
  have hc₀_win : c₀ = window N x₀ := by
    ext n
    have hsum_k : (c₀ n : ℂ) = ∑ k : Fin N,
        chebyshevResponse N x₀ (k : ℝ) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)) := by
      rw [← sum_dtftResponse_mul_exp hN c₀ n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcheb_eq (k : ℝ)]
    have hNm1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
      rw [Nat.cast_sub hN]
      simp
    have hterm : (∑ k : Fin N,
        chebyshevResponse N x₀ (k : ℝ) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ))) =
        (1 / (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ)) * ∑ k : Fin N,
          (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
            (x₀ * Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) : ℝ) : ℂ) *
            Complex.exp
              (((Real.pi * (2 * (n : ℝ) - (N : ℝ) + 1) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) *
                Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [chebyshevResponse_apply]
      have hexp : Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (k : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)) =
          Complex.exp
            (((Real.pi * (2 * (n : ℝ) - (N : ℝ) + 1) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) *
              Complex.I) := by
        rw [← Complex.exp_add, hNm1]
        congr 1
        push_cast
        ring
      calc
        (1 / (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ)) *
            Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (k : ℂ) / (N : ℂ)) *
            (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
              (x₀ * Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ))
          = (1 / (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ)) *
              ((((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
                (x₀ * Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) : ℝ) : ℂ) *
                (Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (k : ℂ) / (N : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)))) := by
            ring
        _ = (1 / (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ)) *
              ((((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
                (x₀ * Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) : ℝ) : ℂ) *
                Complex.exp
                  (((Real.pi * (2 * (n : ℝ) - (N : ℝ) + 1) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) *
                    Complex.I)) := by
            rw [hexp]
    rw [hterm] at hsum_k
    have hre := congr_arg Complex.re hsum_k
    simp only [Complex.ofReal_re, Complex.mul_re, one_div, Complex.inv_re, Complex.ofReal_im,
      neg_zero, zero_div, sub_zero, Complex.re_sum, Complex.exp_ofReal_mul_I_re, zero_mul,
      Complex.inv_im] at hre
    rw [hre, window_apply, ite_eq_right (fun h ↦ absurd h hN_ne_nat), one_div,
      Complex.normSq_ofReal, div_self_mul_self']
  rw [← hc₀_win, hcheb_eq x]

/-- Unit DC gain of the discrete Dolph--Chebyshev window: `dtftResponse N (window N x₀) 0 = 1`. -/
@[simp]
theorem dtftResponse_window_zero {N : ℕ} (hN : 1 ≤ N) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    dtftResponse N (window N x₀) 0 = 1 := by
  rw [dtftResponse_window_eq hN hx₀ 0, chebyshevResponse_apply]
  have hT₀_ge : 1 ≤ (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ :=
    one_le_eval_T_of_one_le (N - 1) hx₀
  have hT₀_ne : (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, Real.cos_zero]
  field_simp [hT₀_ne]

/-- Sum of the discrete Dolph--Chebyshev window samples: `∑ n : Fin N, window N x₀ n = N`. -/
theorem sum_window_eq {N : ℕ} (hN : 1 ≤ N) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    ∑ n : Fin N, window N x₀ n = N := by
  have hzero := dtftResponse_window_zero hN hx₀
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hre : (1 / (N : ℝ)) * ∑ n : Fin N, window N x₀ n = 1 := by
    have h1 : dtftResponse N (window N x₀) 0 =
        (((1 / (N : ℝ)) * ∑ n : Fin N, window N x₀ n : ℝ) : ℂ) := by
      simp only [dtftResponse_apply, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
        mul_one]
      push_cast
      rfl
    rw [h1] at hzero
    exact Complex.ofReal_injective (by simpa using hzero)
  calc
    ∑ n : Fin N, window N x₀ n = (N : ℝ) * ((1 / (N : ℝ)) * ∑ n : Fin N, window N x₀ n) := by
      field_simp [hN_ne]
    _ = (N : ℝ) * 1 := by rw [hre]
    _ = N := mul_one _

/-- Palindromic symmetry of the energy-normalized Dolph--Chebyshev window. -/
@[simp]
theorem energyNormWindow_rev (N : ℕ) (x₀ : ℝ) (n : Fin N) :
    energyNormWindow N x₀ n.rev = energyNormWindow N x₀ n := by
  simp only [energyNormWindow_apply, window_rev]

/-- Mean-square energy normalization of `energyNormWindow`: for `1 ≤ N` and `1 ≤ x₀`,
`∑ n : Fin N, energyNormWindow N x₀ n ^ 2 = N`. -/
theorem sum_energyNormWindow_sq {N : ℕ} (hN : 1 ≤ N) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    ∑ n : Fin N, energyNormWindow N x₀ n ^ 2 = N := by
  have hsum : ∑ n : Fin N, window N x₀ n = N := sum_window_eq hN hx₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq_ne : ∑ n : Fin N, window N x₀ n ^ 2 ≠ 0 := by
    intro h0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ sq_nonneg _)] at h0
    have hw0 : ∑ n : Fin N, window N x₀ n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ sq_eq_zero_iff.mp (h0 n hn)
    linarith
  have hsq_pos : 0 < ∑ n : Fin N, window N x₀ n ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun n _ ↦ sq_nonneg _) hsq_ne.symm
  simp only [energyNormWindow_apply, mul_pow, ← Finset.mul_sum]
  rw [Real.sq_sqrt (div_nonneg hN_pos.le hsq_pos.le)]
  exact div_mul_cancel₀ (N : ℝ) hsq_ne

/-! ### Section 3: Sidelobe Level, Mainlobe Width, and Equiripple Extrema -/

/-- Hyperbolic-cosine representation of the relative sidelobe level for `1 ≤ x₀`:
`sidelobeLevel N x₀ = 1 / Real.cosh ((N - 1) * Real.arcosh x₀)`. -/
theorem sidelobeLevel_eq_inv_cosh (N : ℕ) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    sidelobeLevel N x₀ = 1 / Real.cosh (((N - 1 : ℕ) : ℝ) * Real.arcosh x₀) := by
  rw [sidelobeLevel_apply, PaperLib.Polynomial.Chebyshev.eval_T_of_one_le (N - 1) hx₀]

/-- Positivity of the relative sidelobe level `sidelobeLevel N x₀` for `1 ≤ x₀`. -/
theorem sidelobeLevel_pos (N : ℕ) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) : 0 < sidelobeLevel N x₀ := by
  rw [sidelobeLevel_eq_inv_cosh N hx₀]
  exact one_div_pos.mpr (Real.cosh_pos _)

/-- Strict sub-unity sidelobe bound `sidelobeLevel N x₀ < 1` for `2 ≤ N` and `1 < x₀`. -/
theorem sidelobeLevel_lt_one {N : ℕ} (hN : 2 ≤ N) {x₀ : ℝ} (hx₀ : 1 < x₀) :
    sidelobeLevel N x₀ < 1 := by
  rw [sidelobeLevel_eq_inv_cosh N hx₀.le]
  have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have harc : 0 < Real.arcosh x₀ := Real.arcosh_pos hx₀
  have hprod_ne : (((N - 1 : ℕ) : ℝ) * Real.arcosh x₀) ≠ 0 := (mul_pos hNm1 harc).ne'
  have hcosh : 1 < Real.cosh (((N - 1 : ℕ) : ℝ) * Real.arcosh x₀) :=
    Real.one_lt_cosh.mpr hprod_ne
  exact div_lt_one (lt_trans zero_lt_one hcosh) |>.mpr hcosh

/-- Modulus of the Dolph--Chebyshev DTFT response:
`‖dtftResponse N (window N x₀) x‖ = |T_{N - 1}(x₀ * cos (π * x / N))| * sidelobeLevel N x₀`. -/
theorem norm_dtftResponse_window_eq {N : ℕ} (hN : 1 ≤ N) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) (x : ℝ) :
    ‖dtftResponse N (window N x₀) x‖ =
      |(Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval (x₀ * Real.cos (Real.pi * x / N))| *
        sidelobeLevel N x₀ := by
  rw [dtftResponse_window_eq hN hx₀ x, chebyshevResponse_apply, sidelobeLevel_apply]
  have hT₀_ge : 1 ≤ (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ :=
    one_le_eval_T_of_one_le (N - 1) hx₀
  have hexp : Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) =
      Complex.exp (((-Real.pi * ((N - 1 : ℕ) : ℝ) * x / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [norm_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [one_div, norm_inv]
  rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  ring

/-- Uniform equiripple sidelobe bound: whenever `|x₀ * cos (π * x / N)| ≤ 1`,
`‖dtftResponse N (window N x₀) x‖ ≤ sidelobeLevel N x₀`. -/
theorem norm_dtftResponse_window_le_sidelobe {N : ℕ} (hN : 1 ≤ N) {x₀ : ℝ} (hx₀ : 1 ≤ x₀)
    {x : ℝ} (hx : |x₀ * Real.cos (Real.pi * x / N)| ≤ 1) :
    ‖dtftResponse N (window N x₀) x‖ ≤ sidelobeLevel N x₀ := by
  rw [norm_dtftResponse_window_eq hN hx₀ x]
  have hcheb :
      |(Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval (x₀ * Real.cos (Real.pi * x / N))| ≤ 1 := by
    simpa using Polynomial.Chebyshev.abs_eval_T_real_le_one (N - 1 : ℕ) hx
  calc
    |(Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval (x₀ * Real.cos (Real.pi * x / N))| *
        sidelobeLevel N x₀
      ≤ 1 * sidelobeLevel N x₀ :=
        mul_le_mul_of_nonneg_right hcheb (sidelobeLevel_pos N hx₀).le
    _ = sidelobeLevel N x₀ := one_mul _

/-- Positivity of the equiripple mainlobe width for `1 ≤ N` and `1 < x₀`. -/
theorem mainlobeWidth_pos {N : ℕ} (hN : 1 ≤ N) {x₀ : ℝ} (hx₀ : 1 < x₀) :
    0 < mainlobeWidth N x₀ := by
  rw [mainlobeWidth_apply]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hinv_lt : 1 / x₀ < 1 := div_lt_one (lt_trans zero_lt_one hx₀) |>.mpr hx₀
  exact mul_pos (div_pos (mul_pos two_pos hN_pos) Real.pi_pos) (Real.arccos_pos.mpr hinv_lt)

/-- Strict upper bound `mainlobeWidth N x₀ < N` for `1 ≤ N` and `1 < x₀`. -/
theorem mainlobeWidth_lt {N : ℕ} (hN : 1 ≤ N) {x₀ : ℝ} (hx₀ : 1 < x₀) :
    mainlobeWidth N x₀ < N := by
  rw [mainlobeWidth_apply]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hinv_pos : 0 < 1 / x₀ := one_div_pos.mpr (lt_trans zero_lt_one hx₀)
  have harc_lt : Real.arccos (1 / x₀) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hinv_pos
  calc
    (2 * (N : ℝ) / Real.pi) * Real.arccos (1 / x₀)
      < (2 * (N : ℝ) / Real.pi) * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left harc_lt (div_pos (mul_pos two_pos hN_pos) Real.pi_pos)
    _ = N := by field_simp [Real.pi_ne_zero]

/-- Characterization of the sidelobe frequency band on `[0, N]`: for `1 ≤ N`, `1 < x₀`, and
`0 ≤ x ≤ N`, `|x₀ * cos (π * x / N)| ≤ 1` if and only if
`mainlobeWidth N x₀ / 2 ≤ x ∧ x ≤ N - mainlobeWidth N x₀ / 2`. -/
theorem mem_sidelobe_band_iff {N : ℕ} (hN : 1 ≤ N) {x₀ : ℝ} (hx₀ : 1 < x₀) {x : ℝ}
    (hx0 : 0 ≤ x) (hxN : x ≤ N) :
    |x₀ * Real.cos (Real.pi * x / N)| ≤ 1 ↔
      mainlobeWidth N x₀ / 2 ≤ x ∧ x ≤ N - mainlobeWidth N x₀ / 2 := by
  have hx₀_pos : 0 < x₀ := lt_trans zero_lt_one hx₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := Real.pi * x / N
  have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg Real.pi_pos.le hx0) hN_pos.le
  have hθpi : θ ≤ Real.pi :=
    (div_le_iff₀ hN_pos).mpr (mul_le_mul_of_nonneg_left hxN Real.pi_pos.le)
  have hinv_pos : 0 < 1 / x₀ := one_div_pos.mpr hx₀_pos
  have hinv_le : 1 / x₀ ≤ 1 := (div_le_one hx₀_pos).mpr hx₀.le
  have harc_cos : Real.arccos (Real.cos θ) = θ := Real.arccos_cos hθ0 hθpi
  have hmw_half : mainlobeWidth N x₀ / 2 = ((N : ℝ) / Real.pi) * Real.arccos (1 / x₀) := by
    rw [mainlobeWidth_apply]
    ring
  have htheta_x : ((N : ℝ) / Real.pi) * θ = x := by
    simp only [θ]
    field_simp [hN_pos.ne', Real.pi_ne_zero]
  have hlower : Real.cos θ ≤ 1 / x₀ ↔ mainlobeWidth N x₀ / 2 ≤ x := by
    rw [hmw_half]
    constructor
    · intro hle
      have harc : Real.arccos (1 / x₀) ≤ θ := by
        simpa [harc_cos] using Real.arccos_le_arccos hle
      calc
        ((N : ℝ) / Real.pi) * Real.arccos (1 / x₀)
          ≤ ((N : ℝ) / Real.pi) * θ :=
            mul_le_mul_of_nonneg_left harc (div_nonneg hN_pos.le Real.pi_pos.le)
        _ = x := htheta_x
    · intro hle
      have harc : Real.arccos (1 / x₀) ≤ θ := by
        have h1 : ((N : ℝ) / Real.pi) * Real.arccos (1 / x₀) ≤ ((N : ℝ) / Real.pi) * θ := by
          simpa [htheta_x] using hle
        exact le_of_mul_le_mul_left h1 (div_pos hN_pos Real.pi_pos)
      rw [← Real.cos_arccos (by linarith : (-1 : ℝ) ≤ 1 / x₀) hinv_le]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hθpi harc
  have hupper : -(1 / x₀) ≤ Real.cos θ ↔ x ≤ N - mainlobeWidth N x₀ / 2 := by
    rw [hmw_half]
    have hpi_eq : ((N : ℝ) / Real.pi) * Real.pi = N := by field_simp [Real.pi_ne_zero]
    constructor
    · intro hle
      have harc : θ ≤ Real.pi - Real.arccos (1 / x₀) := by
        rw [← Real.arccos_neg (1 / x₀), ← harc_cos]
        exact Real.arccos_le_arccos hle
      calc
        x = ((N : ℝ) / Real.pi) * θ := htheta_x.symm
        _ ≤ ((N : ℝ) / Real.pi) * (Real.pi - Real.arccos (1 / x₀)) :=
          mul_le_mul_of_nonneg_left harc (div_nonneg hN_pos.le Real.pi_pos.le)
        _ = N - ((N : ℝ) / Real.pi) * Real.arccos (1 / x₀) := by rw [mul_sub, hpi_eq]
    · intro hle
      have harc : θ ≤ Real.arccos (-(1 / x₀)) := by
        rw [Real.arccos_neg]
        have h1 :
            ((N : ℝ) / Real.pi) * θ ≤ ((N : ℝ) / Real.pi) * (Real.pi - Real.arccos (1 / x₀)) := by
          calc
            ((N : ℝ) / Real.pi) * θ = x := htheta_x
            _ ≤ N - ((N : ℝ) / Real.pi) * Real.arccos (1 / x₀) := hle
            _ = ((N : ℝ) / Real.pi) * (Real.pi - Real.arccos (1 / x₀)) := by rw [mul_sub, hpi_eq]
        exact le_of_mul_le_mul_left h1 (div_pos hN_pos Real.pi_pos)
      rw [← Real.cos_arccos (by linarith : (-1 : ℝ) ≤ -(1 / x₀)) (by linarith : -(1 / x₀) ≤ 1)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (Real.arccos_le_pi _) harc
  calc
    |x₀ * Real.cos θ| ≤ 1
      ↔ x₀ * |Real.cos θ| ≤ 1 := by rw [abs_mul, abs_of_pos hx₀_pos]
    _ ↔ |Real.cos θ| ≤ 1 / x₀ := by rw [le_div_iff₀' hx₀_pos]
    _ ↔ -(1 / x₀) ≤ Real.cos θ ∧ Real.cos θ ≤ 1 / x₀ := abs_le
    _ ↔ Real.cos θ ≤ 1 / x₀ ∧ -(1 / x₀) ≤ Real.cos θ := and_comm
    _ ↔ mainlobeWidth N x₀ / 2 ≤ x ∧ x ≤ N - mainlobeWidth N x₀ / 2 := and_congr hlower hupper

/-- Equiripple sidelobe peak attainment across `[0, N]`: for `2 ≤ N`, `1 < x₀`, and any
`k : Fin N`, the Chebyshev extremum frequency
`x = (N / π) * arccos (cos (k * π / (N - 1)) / x₀)` lies in
`[mainlobeWidth N x₀ / 2, N - mainlobeWidth N x₀ / 2]` and satisfies
`‖dtftResponse N (window N x₀) x‖ = sidelobeLevel N x₀`. -/
theorem norm_dtftResponse_window_eq_sidelobe_at_extremum {N : ℕ} (hN : 2 ≤ N) {x₀ : ℝ}
    (hx₀ : 1 < x₀) (k : Fin N) :
    let x :=
      ((N : ℝ) / Real.pi) *
        Real.arccos (Real.cos ((k : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ)) / x₀)
    mainlobeWidth N x₀ / 2 ≤ x ∧ x ≤ N - mainlobeWidth N x₀ / 2 ∧
      ‖dtftResponse N (window N x₀) x‖ = sidelobeLevel N x₀ := by
  intro x
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hx₀_pos : 0 < x₀ := lt_trans zero_lt_one hx₀
  set u : ℝ := Real.cos ((k : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ)) / x₀
  have hu_abs : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos hx₀_pos]
    exact div_le_one_of_le₀ ((Real.abs_cos_le_one _).trans hx₀.le) hx₀_pos.le
  have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hu_abs
  have hx0 : 0 ≤ x := mul_nonneg (div_nonneg hN_pos.le Real.pi_pos.le) (Real.arccos_nonneg u)
  have hxN : x ≤ N := by
    calc
      x ≤ ((N : ℝ) / Real.pi) * Real.pi :=
        mul_le_mul_of_nonneg_left (Real.arccos_le_pi u) (div_nonneg hN_pos.le Real.pi_pos.le)
      _ = N := by field_simp [Real.pi_ne_zero]
  have harg :
      x₀ * Real.cos (Real.pi * x / N) = Real.cos ((k : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ)) := by
    have hpi : Real.pi * x / N = Real.arccos u := by
      simp only [x, u]
      field_simp [hN_pos.ne', Real.pi_ne_zero]
    rw [hpi, Real.cos_arccos hu_mem.1 hu_mem.2]
    simp only [u]
    exact mul_div_cancel₀ _ hx₀_pos.ne'
  have hband : mainlobeWidth N x₀ / 2 ≤ x ∧ x ≤ N - mainlobeWidth N x₀ / 2 := by
    rw [← mem_sidelobe_band_iff hN1 hx₀ hx0 hxN, harg]
    exact Real.abs_cos_le_one _
  refine ⟨hband.1, hband.2, ?_⟩
  rw [norm_dtftResponse_window_eq hN1 hx₀.le x, harg]
  have hNm1_ne : N - 1 ≠ 0 := by omega
  have hcheb : (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
      (Real.cos ((k : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ))) = (-1 : ℝ) ^ (k : ℕ) := by
    rw [Polynomial.Chebyshev.eval_T_real_cos_int_mul_pi_div hNm1_ne]
    simp
  rw [hcheb, abs_neg_one_pow, one_mul]

/-- Half-band equiripple sidelobe peak attainment on `[mainlobeWidth N x₀ / 2, N / 2]`: when
`2 * (k : ℕ) ≤ N - 1`, the `k`-th Chebyshev extremum frequency satisfies `x ≤ N / 2`. -/
theorem norm_dtftResponse_window_eq_sidelobe_at_extremum_of_two_mul_le {N : ℕ} (hN : 2 ≤ N)
    {x₀ : ℝ} (hx₀ : 1 < x₀) (k : Fin N) (hk : 2 * (k : ℕ) ≤ N - 1) :
    let x :=
      ((N : ℝ) / Real.pi) *
        Real.arccos (Real.cos ((k : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ)) / x₀)
    mainlobeWidth N x₀ / 2 ≤ x ∧ x ≤ N / 2 ∧
      ‖dtftResponse N (window N x₀) x‖ = sidelobeLevel N x₀ := by
  intro x
  have hmain := norm_dtftResponse_window_eq_sidelobe_at_extremum hN hx₀ k
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg_nonneg : 0 ≤ (k : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) hNm1_pos.le
  have harg_le : (k : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hNm1_pos two_pos]
    have hk_real : 2 * (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hk
    calc
      (k : ℝ) * Real.pi * 2 = Real.pi * (2 * (k : ℝ)) := by ring
      _ ≤ Real.pi * ((N - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hk_real Real.pi_pos.le
  have hcos_nonneg : 0 ≤ Real.cos ((k : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ)) / x₀ :=
    div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_le⟩)
      (lt_trans zero_lt_one hx₀).le
  have harc_le : Real.arccos (Real.cos ((k : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ)) / x₀) ≤
      Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr hcos_nonneg
  have hx_half : x ≤ N / 2 := by
    calc
      x ≤ ((N : ℝ) / Real.pi) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left harc_le (div_nonneg hN_pos.le Real.pi_pos.le)
      _ = N / 2 := by field_simp [Real.pi_ne_zero]
  exact ⟨hmain.1, hx_half, hmain.2.2⟩

/-- For `2 ≤ N` and `0 < wMain < N`, the mainlobe design parameter satisfies
`1 < designParamOfMainlobe N wMain`. -/
theorem one_lt_designParamOfMainlobe {N : ℕ} (hN : 2 ≤ N) {wMain : ℝ} (hw0 : 0 < wMain)
    (hwN : wMain < N) :
    1 < designParamOfMainlobe N wMain := by
  rw [designParamOfMainlobe_apply]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := Real.pi * wMain / (2 * (N : ℝ))
  have hθ_pos : 0 < θ := div_pos (mul_pos Real.pi_pos hw0) (mul_pos two_pos hN_pos)
  have hθ_lt : θ < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (mul_pos two_pos hN_pos) two_pos]
    calc
      Real.pi * wMain * 2 < Real.pi * (N : ℝ) * 2 := by gcongr
      _ = Real.pi * (2 * (N : ℝ)) := by ring
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hcos_lt : Real.cos θ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hθ_pos
  exact one_lt_one_div hcos_pos hcos_lt

/-- Exact inverse identity `mainlobeWidth N (designParamOfMainlobe N wMain) = wMain` for `2 ≤ N`
and `0 ≤ wMain ≤ N`. -/
@[simp]
theorem mainlobeWidth_designParamOfMainlobe {N : ℕ} (hN : 2 ≤ N) {wMain : ℝ} (hw0 : 0 ≤ wMain)
    (hwN : wMain ≤ N) :
    mainlobeWidth N (designParamOfMainlobe N wMain) = wMain := by
  rw [mainlobeWidth_apply, designParamOfMainlobe_apply]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := Real.pi * wMain / (2 * (N : ℝ))
  have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg Real.pi_pos.le hw0) (mul_nonneg two_pos.le hN_pos.le)
  have hθ_le : θ ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (mul_pos two_pos hN_pos) two_pos]
    calc
      Real.pi * wMain * 2 ≤ Real.pi * (N : ℝ) * 2 := by gcongr
      _ = Real.pi * (2 * (N : ℝ)) := by ring
  rw [one_div_one_div, Real.arccos_cos hθ0 (by linarith [Real.pi_pos])]
  simp only [θ]
  field_simp [hN_pos.ne', Real.pi_ne_zero]

/-- Sidelobe level in decibels as a function of prescribed mainlobe width `wMain`. -/
theorem sidelobeLevelDB_designParamOfMainlobe {N : ℕ} (hN : 2 ≤ N) {wMain : ℝ} (hw0 : 0 < wMain)
    (hwN : wMain < N) :
    sidelobeLevelDB N (designParamOfMainlobe N wMain) =
      -20 * Real.logb 10
        (Real.cosh (((N - 1 : ℕ) : ℝ) *
          Real.arcosh (1 / Real.cos (Real.pi * wMain / (2 * (N : ℝ)))))) := by
  have hx₀ := one_lt_designParamOfMainlobe hN hw0 hwN
  rw [sidelobeLevelDB_apply, sidelobeLevel_eq_inv_cosh N hx₀.le, designParamOfMainlobe_apply,
    one_div, Real.logb_inv]
  ring

/-- Exact decibel attenuation calibration: for `2 ≤ N` and `0 < attDB`,
`1 < designParamOfAttenuationDB N attDB` and
`sidelobeLevelDB N (designParamOfAttenuationDB N attDB) = -attDB`. -/
theorem sidelobeLevelDB_designParamOfAttenuationDB {N : ℕ} (hN : 2 ≤ N) {attDB : ℝ}
    (hatt : 0 < attDB) :
    1 < designParamOfAttenuationDB N attDB ∧
      sidelobeLevelDB N (designParamOfAttenuationDB N attDB) = -attDB := by
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set y : ℝ := (10 : ℝ) ^ (attDB / 20)
  have hy_gt : 1 < y := Real.one_lt_rpow (by norm_num) (by positivity)
  have harc_pos : 0 < Real.arcosh y := Real.arcosh_pos hy_gt
  set z : ℝ := Real.arcosh y / ((N - 1 : ℕ) : ℝ)
  have hz_pos : 0 < z := div_pos harc_pos hNm1_pos
  have hx₀_gt : 1 < designParamOfAttenuationDB N attDB := by
    rw [designParamOfAttenuationDB_apply]
    exact Real.one_lt_cosh.mpr hz_pos.ne'
  refine ⟨hx₀_gt, ?_⟩
  rw [sidelobeLevelDB_apply, sidelobeLevel_eq_inv_cosh N hx₀_gt.le,
    designParamOfAttenuationDB_apply]
  have harc_cosh : Real.arcosh (Real.cosh z) = z := Real.arcosh_cosh hz_pos.le
  have hmul : ((N - 1 : ℕ) : ℝ) * z = Real.arcosh y := by
    simp only [z]
    exact mul_div_cancel₀ _ hNm1_pos.ne'
  rw [harc_cosh, hmul, Real.cosh_arcosh hy_gt.le]
  have hinv : 1 / y = (10 : ℝ) ^ (-(attDB / 20)) := by
    simp only [y, one_div]
    rw [← Real.rpow_neg (by norm_num)]
  rw [hinv, Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-! ### Section 4: Chebyshev Polynomial Factorization and Dolph Minimax Optimality -/

/-- Chebyshev polynomial representation of a real palindromic window: if `1 ≤ N`, `c : Fin N → ℝ`
satisfies `c n.rev = c n`, and `x₀ ≠ 0`, there exists `P : ℝ[X]` of degree at most `N - 1` such
that `exp (π * I * (N - 1) * x / N) * dtftResponse N c x = P.eval (x₀ * cos (π * x / N))`. -/
theorem symmetric_dtftResponse_eq_poly {N : ℕ} (hN : 1 ≤ N) (c : Fin N → ℝ)
    (hsym : ∀ n : Fin N, c n.rev = c n) (x₀ : ℝ) (hx₀ : x₀ ≠ 0) :
    ∃ P : ℝ[X], P.natDegree ≤ N - 1 ∧
      ∀ x : ℝ,
        Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * x / N) * dtftResponse N c x =
          ((P.eval (x₀ * Real.cos (Real.pi * x / N)) : ℝ) : ℂ) := by
  let d : Fin N → ℕ := fun n ↦ Int.natAbs (2 * (n : ℤ) - (N : ℤ) + 1)
  let L : ℝ[X] := Polynomial.C (1 / x₀) * Polynomial.X
  let P : ℝ[X] :=
    (1 / (N : ℝ)) • ∑ n : Fin N, Polynomial.C (c n) * (Polynomial.Chebyshev.T ℝ (d n)).comp L
  refine ⟨P, ?_, ?_⟩
  · refine (Polynomial.natDegree_smul_le _ _).trans
      (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun n _ ↦ ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
    have hL : L.natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have hT : (Polynomial.Chebyshev.T ℝ (d n)).natDegree ≤ d n :=
      (Polynomial.Chebyshev.natDegree_T ℝ (d n)).le
    have hd : d n ≤ N - 1 := by
      have hn_lt : (n : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr n.isLt
      dsimp only [d]
      omega
    exact (Nat.mul_le_mul hT hL).trans (by simpa only [mul_one] using hd)
  · intro x
    set θ : ℝ := Real.pi * x / N
    have hL_eval : L.eval (x₀ * Real.cos θ) = Real.cos θ := by
      simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hx₀]
    have hP_eval : P.eval (x₀ * Real.cos θ) =
        (1 / (N : ℝ)) * ∑ n : Fin N, c n * Real.cos ((2 * (n : ℝ) - (N : ℝ) + 1) * θ) := by
      have hsum_eval :
          (∑ n : Fin N, Polynomial.C (c n) * (Polynomial.Chebyshev.T ℝ (d n)).comp L).eval
            (x₀ * Real.cos θ) =
          ∑ n : Fin N,
            (Polynomial.C (c n) * (Polynomial.Chebyshev.T ℝ (d n)).comp L).eval
              (x₀ * Real.cos θ) :=
        map_sum (Polynomial.evalRingHom (x₀ * Real.cos θ)) _ Finset.univ
      simp only [P, Polynomial.eval_smul, smul_eq_mul]
      rw [hsum_eval]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hL_eval,
        Polynomial.Chebyshev.T_real_cos]
      congr 1
      have hd_cast : ((d n : ℕ) : ℝ) = |2 * (n : ℝ) - (N : ℝ) + 1| := by
        dsimp only [d]
        rw [← Int.cast_natCast (Int.natAbs _), Int.natCast_natAbs]
        push_cast
        rfl
      rw [Int.cast_natCast, hd_cast]
      rcases abs_choice (2 * (n : ℝ) - (N : ℝ) + 1) with h | h
      · rw [h]
      · rw [h, ← Real.cos_neg]
        congr 1
        ring
    have hNm1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
      rw [Nat.cast_sub hN]
      simp
    have hdtft_re : Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * x / N) *
        dtftResponse N c x =
        ((1 / (N : ℝ)) * ∑ n : Fin N, c n * Real.cos ((2 * (n : ℝ) - (N : ℝ) + 1) * θ) : ℂ) := by
      let f : Fin N → ℂ := fun n ↦
        (c n : ℂ) * Complex.exp (-(((2 * (n : ℝ) - (N : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I)
      have hlhs_f : Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * x / N) *
          dtftResponse N c x = (1 / (N : ℂ)) * ∑ n : Fin N, f n := by
        rw [dtftResponse_apply]
        have hmul_comm :
            Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * x / N) *
              ((1 / (N : ℂ)) * ∑ n : Fin N,
                (c n : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (N : ℂ))) =
              (1 / (N : ℂ)) * (Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * x / N) *
                ∑ n : Fin N, (c n : ℂ) *
                  Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (N : ℂ))) := by
          ring
        rw [hmul_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hexp : Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * x / N) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (N : ℂ)) =
            Complex.exp (-(((2 * (n : ℝ) - (N : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, hNm1]
          congr 1
          simp only [θ]
          push_cast
          ring
        dsimp only [f]
        rw [← hexp]
        ring
      have hf_rev : ∀ n : Fin N, f n.rev =
          (c n : ℂ) * Complex.exp ((((2 * (n : ℝ) - (N : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
        intro n
        simp only [f, hsym n, coe_rev n]
        congr 2
        push_cast
        ring
      have hsum_sym : 2 * ∑ n : Fin N, f n =
          2 * ∑ n : Fin N, ((c n * Real.cos ((2 * (n : ℝ) - (N : ℝ) + 1) * θ) : ℝ) : ℂ) := by
        have hcomp : ∑ n : Fin N, f n.rev = ∑ n : Fin N, f n :=
          Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N)) f
        calc
          2 * ∑ n : Fin N, f n
            = (∑ n : Fin N, f n.rev) + (∑ n : Fin N, f n) := by rw [hcomp, two_mul]
          _ = ∑ n : Fin N, (f n.rev + f n) := by rw [Finset.sum_add_distrib]
          _ = ∑ n : Fin N,
                2 * ((c n * Real.cos ((2 * (n : ℝ) - (N : ℝ) + 1) * θ) : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [hf_rev n]
              simp only [f]
              set α : ℝ := (2 * (n : ℝ) - (N : ℝ) + 1) * θ
              have hneg : -((α : ℝ) : ℂ) * Complex.I = (((-α : ℝ) : ℂ) * Complex.I) := by
                push_cast
                ring
              rw [hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg,
                Real.sin_neg]
              push_cast
              ring
          _ = 2 * ∑ n : Fin N, ((c n * Real.cos ((2 * (n : ℝ) - (N : ℝ) + 1) * θ) : ℝ) : ℂ) := by
              rw [Finset.mul_sum]
      have hsum_f : ∑ n : Fin N, f n =
          ∑ n : Fin N, ((c n * Real.cos ((2 * (n : ℝ) - (N : ℝ) + 1) * θ) : ℝ) : ℂ) :=
        mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hsum_sym
      rw [hlhs_f, hsum_f]
      simp only [Complex.ofReal_sum, Complex.ofReal_natCast]
    rw [hdtft_re, hP_eval]
    push_cast
    rfl

private lemma exists_poly_of_symmetric_sidelobe {N : ℕ} (hN : 2 ≤ N) {wMain : ℝ}
    (hw0 : 0 < wMain) (hwN : wMain < N) (c : Fin N → ℝ) (hsym : ∀ n : Fin N, c n.rev = c n)
    (hdc : (1 / (N : ℝ)) * ∑ n : Fin N, c n = 1) {S : ℝ}
    (hS : ∀ x ∈ Set.Icc (wMain / 2) (N - wMain / 2), ‖dtftResponse N c x‖ ≤ S) :
    let x₀ := designParamOfMainlobe N wMain
    ∃ P : ℝ[X], P.natDegree ≤ N - 1 ∧ P.eval x₀ = 1 ∧ 0 < S ∧
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ S) ∧
      (∀ x : ℝ,
        Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * x / N) * dtftResponse N c x =
          ((P.eval (x₀ * Real.cos (Real.pi * x / N)) : ℝ) : ℂ)) := by
  intro x₀
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hx₀_gt : 1 < x₀ := one_lt_designParamOfMainlobe hN hw0 hwN
  have hx₀_pos : 0 < x₀ := lt_trans zero_lt_one hx₀_gt
  have hmw : mainlobeWidth N x₀ = wMain :=
    mainlobeWidth_designParamOfMainlobe hN hw0.le hwN.le
  obtain ⟨P, hdeg, hP⟩ := symmetric_dtftResponse_eq_poly hN1 c hsym x₀ hx₀_pos.ne'
  have hPx₀ : P.eval x₀ = 1 := by
    have h0 := hP 0
    have hlhs : Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (0 : ℝ) / N) *
        dtftResponse N c 0 = (1 : ℂ) := by
      simp only [dtftResponse_apply, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
        mul_one, one_mul]
      have h1 : (((1 / (N : ℝ)) * ∑ n : Fin N, c n : ℝ) : ℂ) = 1 := by exact_mod_cast hdc
      push_cast at h1
      exact h1
    rw [hlhs] at h0
    simp only [mul_zero, zero_div, Real.cos_zero, mul_one] at h0
    exact Complex.ofReal_injective h0.symm
  have hPbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ S := by
    intro u hu
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu
    have hux_abs : |u / x₀| ≤ 1 := by
      rw [abs_div, abs_of_pos hx₀_pos]
      exact div_le_one_of_le₀ (hu_abs.trans hx₀_gt.le) hx₀_pos.le
    have hux_mem : u / x₀ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hux_abs
    set x : ℝ := ((N : ℝ) / Real.pi) * Real.arccos (u / x₀)
    have hx0 : 0 ≤ x := mul_nonneg (div_nonneg hN_pos.le Real.pi_pos.le) (Real.arccos_nonneg _)
    have hxN : x ≤ N := by
      calc
        x ≤ ((N : ℝ) / Real.pi) * Real.pi :=
          mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) (div_nonneg hN_pos.le Real.pi_pos.le)
        _ = N := by field_simp [Real.pi_ne_zero]
    have harg : x₀ * Real.cos (Real.pi * x / N) = u := by
      have hpi : Real.pi * x / N = Real.arccos (u / x₀) := by
        simp only [x]
        field_simp [hN_pos.ne', Real.pi_ne_zero]
      rw [hpi, Real.cos_arccos hux_mem.1 hux_mem.2]
      exact mul_div_cancel₀ _ hx₀_pos.ne'
    have hx_band : x ∈ Set.Icc (wMain / 2) (N - wMain / 2) := by
      rw [← hmw, Set.mem_Icc, ← mem_sidelobe_band_iff hN1 hx₀_gt hx0 hxN, harg]
      exact hu_abs
    have hnorm : |P.eval u| = ‖dtftResponse N c x‖ := by
      have hPx := hP x
      rw [harg] at hPx
      have hexp :
          Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) =
          Complex.exp (((Real.pi * ((N - 1 : ℕ) : ℝ) * x / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
        congr 1
        push_cast
        ring
      have hnorm_c := congr_arg norm hPx
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs] at hnorm_c
      exact hnorm_c.symm
    rw [hnorm]
    exact hS x hx_band
  have hS_pos : 0 < S := by
    have hS_nn : 0 ≤ S := le_trans (abs_nonneg _) (hPbnd 0 (by norm_num))
    refine lt_of_le_of_ne hS_nn fun hS0 ↦ ?_
    have hzero_on : ∀ u ∈ Set.Icc (-1 : ℝ) 1, P.IsRoot u := by
      intro u hu
      have hle := hPbnd u hu
      rw [← hS0] at hle
      exact abs_nonpos_iff.mp hle
    have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono hzero_on)
    rw [hP0, Polynomial.eval_zero] at hPx₀
    exact zero_ne_one hPx₀
  exact ⟨P, hdeg, hPx₀, hS_pos, hPbnd, hP⟩

/-- **Dolph's Minimax Sidelobe Optimality Theorem**: among all real palindromic length-`N` windows
(`N ≥ 2`) normalized to unit DC gain `(1 / N) * ∑ n, c n = 1`, the Dolph--Chebyshev window with
`x₀ = designParamOfMainlobe N wMain` achieves the minimum possible peak sidelobe norm on
`[wMain / 2, N - wMain / 2]`. -/
theorem dolphChebyshev_minimax_sidelobe {N : ℕ} (hN : 2 ≤ N) {wMain : ℝ} (hw0 : 0 < wMain)
    (hwN : wMain < N) (c : Fin N → ℝ) (hsym : ∀ n : Fin N, c n.rev = c n)
    (hdc : (1 / (N : ℝ)) * ∑ n : Fin N, c n = 1) {S : ℝ}
    (hS : ∀ x ∈ Set.Icc (wMain / 2) (N - wMain / 2), ‖dtftResponse N c x‖ ≤ S) :
    sidelobeLevel N (designParamOfMainlobe N wMain) ≤ S := by
  set x₀ : ℝ := designParamOfMainlobe N wMain
  have hx₀_gt : 1 < x₀ := one_lt_designParamOfMainlobe hN hw0 hwN
  obtain ⟨P, hdeg, hPx₀, hS_pos, hPbnd, _⟩ :=
    exists_poly_of_symmetric_sidelobe hN hw0 hwN c hsym hdc hS
  set Q : ℝ[X] := Polynomial.C (1 / S) * P
  have hQdeg : Q.natDegree ≤ N - 1 := (Polynomial.natDegree_C_mul_le _ _).trans hdeg
  have hQbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ 1 := by
    intro u hu
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (one_div_pos.mpr hS_pos)]
    calc
      (1 / S) * |P.eval u| ≤ (1 / S) * S :=
        mul_le_mul_of_nonneg_left (hPbnd u hu) (one_div_pos.mpr hS_pos).le
      _ = 1 := one_div_mul_cancel hS_pos.ne'
  have hgrowth := PaperLib.Polynomial.Chebyshev.abs_eval_le_eval_T_of_one_lt hQdeg hQbnd hx₀_gt
  have hQx₀ : |Q.eval x₀| = 1 / S := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, hPx₀, mul_one, abs_of_pos (one_div_pos.mpr hS_pos)]
  rw [hQx₀] at hgrowth
  have hT₀_pos : 0 < (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_of_one_le (N - 1) hx₀_gt.le)
  rw [sidelobeLevel_apply]
  exact (one_div_le hT₀_pos hS_pos).mpr hgrowth

/-- **Uniqueness of the Dolph--Chebyshev Minimax Window**: any real palindromic length-`N` window
(`N ≥ 2`) with unit DC gain whose DTFT norm on `[wMain / 2, N - wMain / 2]` is bounded by
`sidelobeLevel N (designParamOfMainlobe N wMain)` coincides identically with
`window N (designParamOfMainlobe N wMain)`. -/
theorem dolphChebyshev_minimax_unique {N : ℕ} (hN : 2 ≤ N) {wMain : ℝ} (hw0 : 0 < wMain)
    (hwN : wMain < N) (c : Fin N → ℝ) (hsym : ∀ n : Fin N, c n.rev = c n)
    (hdc : (1 / (N : ℝ)) * ∑ n : Fin N, c n = 1)
    (hS : ∀ x ∈ Set.Icc (wMain / 2) (N - wMain / 2),
      ‖dtftResponse N c x‖ ≤ sidelobeLevel N (designParamOfMainlobe N wMain)) :
    c = window N (designParamOfMainlobe N wMain) := by
  have hN1 : 1 ≤ N := by omega
  set x₀ : ℝ := designParamOfMainlobe N wMain
  set S : ℝ := sidelobeLevel N x₀
  have hx₀_gt : 1 < x₀ := one_lt_designParamOfMainlobe hN hw0 hwN
  obtain ⟨P, hdeg, hPx₀, hS_pos, hPbnd, hP⟩ :=
    exists_poly_of_symmetric_sidelobe hN hw0 hwN c hsym hdc hS
  set Q : ℝ[X] := Polynomial.C (1 / S) * P
  have hQdeg : Q.natDegree ≤ N - 1 := (Polynomial.natDegree_C_mul_le _ _).trans hdeg
  have hQbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ 1 := by
    intro u hu
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (one_div_pos.mpr hS_pos)]
    calc
      (1 / S) * |P.eval u| ≤ (1 / S) * S :=
        mul_le_mul_of_nonneg_left (hPbnd u hu) (one_div_pos.mpr hS_pos).le
      _ = 1 := one_div_mul_cancel hS_pos.ne'
  have hQx₀ : Q.eval x₀ = (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, hPx₀, mul_one]
    simp [S, sidelobeLevel_apply]
  have hQT : Q = Polynomial.Chebyshev.T ℝ (N - 1 : ℕ) :=
    PaperLib.Polynomial.Chebyshev.eq_T_of_eval_eq_of_one_lt (by omega) hQdeg hQbnd hx₀_gt hQx₀
  have hdtft_eq : ∀ x : ℝ, dtftResponse N c x = dtftResponse N (window N x₀) x := by
    intro x
    have h1 := hP x
    have hP_val : P.eval (x₀ * Real.cos (Real.pi * x / N)) =
        S * (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval (x₀ * Real.cos (Real.pi * x / N)) := by
      have hQ_val := congr_arg (Polynomial.eval (x₀ * Real.cos (Real.pi * x / N))) hQT
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C] at hQ_val
      calc
        P.eval (x₀ * Real.cos (Real.pi * x / N))
          = S * ((1 / S) * P.eval (x₀ * Real.cos (Real.pi * x / N))) := by
            field_simp [hS_pos.ne']
        _ = S * (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval (x₀ * Real.cos (Real.pi * x / N)) := by
            rw [hQ_val]
    rw [hP_val] at h1
    have h2 : Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * x / N) *
        dtftResponse N (window N x₀) x =
        ((S * (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
          (x₀ * Real.cos (Real.pi * x / N)) : ℝ) : ℂ) := by
      rw [dtftResponse_window_eq hN1 hx₀_gt.le x, chebyshevResponse_apply]
      simp only [S, sidelobeLevel_apply]
      have hexp_zero :
          Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ) +
            (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) = 0 := by
        ring
      have hexp : Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) = 1 := by
        rw [← Complex.exp_add, hexp_zero, Complex.exp_zero]
      rw [Complex.ofReal_mul]
      calc
        Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) *
            ((1 / (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ)) *
              Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) *
              (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
                (x₀ * Real.cos (Real.pi * x / N)) : ℝ) : ℂ))
          = (Complex.exp (Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ)) *
              Complex.exp (-Real.pi * Complex.I * ((N - 1 : ℕ) : ℂ) * (x : ℂ) / (N : ℂ))) *
              ((1 / (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ)) *
              (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
                (x₀ * Real.cos (Real.pi * x / N)) : ℝ) : ℂ)) := by
            ring
        _ = (1 / (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ : ℝ) : ℂ)) *
              (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
                (x₀ * Real.cos (Real.pi * x / N)) : ℝ) : ℂ) := by
            rw [hexp, one_mul]
        _ = (S : ℂ) *
              (((Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval
                (x₀ * Real.cos (Real.pi * x / N)) : ℝ) : ℂ) := by
            simp [S, sidelobeLevel_apply]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)
  exact eq_of_dtftResponse_eq hN1 hdtft_eq

/-- **Dolph's Narrowest-Mainlobe Optimality Theorem**: for `2 ≤ N` and `1 < x₀`, any real
palindromic length-`N` window `c` with unit DC gain achieving sidelobe norm at most
`sidelobeLevel N x₀` on `[w' / 2, N - w' / 2]` (`0 < w' < N`) has mainlobe width
`mainlobeWidth N x₀ ≤ w'`. -/
theorem dolphChebyshev_narrowest_mainlobe {N : ℕ} (hN : 2 ≤ N) {x₀ : ℝ} (hx₀ : 1 < x₀)
    (c : Fin N → ℝ) (hsym : ∀ n : Fin N, c n.rev = c n)
    (hdc : (1 / (N : ℝ)) * ∑ n : Fin N, c n = 1) {w' : ℝ} (hw'0 : 0 < w') (hw'N : w' < N)
    (hS : ∀ x ∈ Set.Icc (w' / 2) (N - w' / 2), ‖dtftResponse N c x‖ ≤ sidelobeLevel N x₀) :
    mainlobeWidth N x₀ ≤ w' := by
  set x₀' : ℝ := designParamOfMainlobe N w'
  have hx₀'_gt : 1 < x₀' := one_lt_designParamOfMainlobe hN hw'0 hw'N
  have hsl_le : sidelobeLevel N x₀' ≤ sidelobeLevel N x₀ :=
    dolphChebyshev_minimax_sidelobe hN hw'0 hw'N c hsym hdc hS
  have hT₀_pos : 0 < (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_of_one_le (N - 1) hx₀.le)
  have hT₀'_pos : 0 < (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀' :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_of_one_le (N - 1) hx₀'_gt.le)
  have hT_le : (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀ ≤
      (Polynomial.Chebyshev.T ℝ (N - 1 : ℕ)).eval x₀' := by
    rw [sidelobeLevel_apply, sidelobeLevel_apply] at hsl_le
    exact (one_div_le_one_div hT₀'_pos hT₀_pos).mp hsl_le
  have hx_le : x₀ ≤ x₀' :=
    ((PaperLib.Polynomial.Chebyshev.strictMonoOn_eval_T_Ici (by omega : 1 ≤ N - 1)).le_iff_le
      hx₀.le hx₀'_gt.le).mp hT_le
  have hinv_le : 1 / x₀' ≤ 1 / x₀ :=
    one_div_le_one_div_of_le (lt_trans zero_lt_one hx₀) hx_le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have harc_le : Real.arccos (1 / x₀) ≤ Real.arccos (1 / x₀') :=
    Real.arccos_le_arccos hinv_le
  calc
    mainlobeWidth N x₀
      = (2 * (N : ℝ) / Real.pi) * Real.arccos (1 / x₀) := mainlobeWidth_apply N x₀
    _ ≤ (2 * (N : ℝ) / Real.pi) * Real.arccos (1 / x₀') :=
        mul_le_mul_of_nonneg_left harc_le
          (div_nonneg (mul_pos two_pos hN_pos).le Real.pi_pos.le)
    _ = mainlobeWidth N x₀' := (mainlobeWidth_apply N x₀').symm
    _ = w' := mainlobeWidth_designParamOfMainlobe hN hw'0.le hw'N.le

/-! ### Section 5: Concrete Witnesses and Symmetry Sharpness -/

/-- Concrete 40 dB Dolph--Chebyshev window witness of length `N = 20`: verifies `1 < x₀`, exact
sidelobe level `1 / 100` (`-40` dB), unit DC gain, nontrivial mainlobe width in `(0, 20)`, and
uniform `1 / 100` sidelobe bound across `[mainlobeWidth 20 x₀ / 2, 20 - mainlobeWidth 20 x₀ / 2]`.
-/
private theorem dolphChebyshev_40dB_witness :
    let x₀ := designParamOfAttenuationDB 20 40
    1 < x₀ ∧
      sidelobeLevel 20 x₀ = 1 / 100 ∧
      sidelobeLevelDB 20 x₀ = -40 ∧
      0 < mainlobeWidth 20 x₀ ∧
      mainlobeWidth 20 x₀ < 20 ∧
      dtftResponse 20 (window 20 x₀) 0 = 1 ∧
      (∀ x ∈ Set.Icc (mainlobeWidth 20 x₀ / 2) (20 - mainlobeWidth 20 x₀ / 2),
        ‖dtftResponse 20 (window 20 x₀) x‖ ≤ 1 / 100) := by
  intro x₀
  obtain ⟨hx₀, hdb⟩ :=
    sidelobeLevelDB_designParamOfAttenuationDB (N := 20) (attDB := 40) (by decide) (by norm_num)
  have hsl : sidelobeLevel 20 x₀ = 1 / 100 := by
    have h40 : (40 : ℝ) / 20 = ((2 : ℕ) : ℝ) := by norm_num
    have hpow : (10 : ℝ) ^ ((40 : ℝ) / 20) = 100 := by
      rw [h40, Real.rpow_natCast]
      norm_num
    rw [sidelobeLevel_eq_inv_cosh 20 hx₀.le]
    simp only [designParamOfAttenuationDB_apply, hpow]
    have harc_nn : 0 ≤ Real.arcosh 100 / ((20 - 1 : ℕ) : ℝ) :=
      div_nonneg (Real.arcosh_nonneg (by norm_num)) (by norm_num)
    rw [Real.arcosh_cosh harc_nn]
    have h19 : ((20 - 1 : ℕ) : ℝ) = 19 := by norm_num
    have hmul : ((20 - 1 : ℕ) : ℝ) * (Real.arcosh 100 / ((20 - 1 : ℕ) : ℝ)) = Real.arcosh 100 := by
      rw [h19]
      ring
    rw [hmul, Real.cosh_arcosh (by norm_num)]
  refine ⟨hx₀, hsl, hdb, mainlobeWidth_pos (by decide) hx₀, mainlobeWidth_lt (by decide) hx₀,
    dtftResponse_window_zero (by decide) hx₀.le, fun x hx ↦ ?_⟩
  rw [← hsl]
  refine norm_dtftResponse_window_le_sidelobe (by decide) hx₀.le ?_
  have hmw_pos : 0 < mainlobeWidth 20 x₀ := mainlobeWidth_pos (by decide) hx₀
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hx20 : x ≤ ((20 : ℕ) : ℝ) := by
    have h2 : x ≤ 20 - mainlobeWidth 20 x₀ / 2 := hx.2
    norm_num
    linarith
  exact (mem_sidelobe_band_iff (by decide) hx₀ hx0 hx20).mpr hx

/-- Palindromic symmetry sharpness witness at `N = 2`: the asymmetric unit-DC-gain window
`c = ![2, 0]` satisfies `(1 / 2) * ∑ n, c n = 1` and `‖dtftResponse 2 ![2, 0] 1‖ = 1`, whereas
every symmetric Dolph--Chebyshev window `window 2 x₀` (`1 ≤ x₀`) satisfies
`‖dtftResponse 2 (window 2 x₀) 1‖ = 0`. -/
theorem dolphChebyshev_symmetry_sharpness :
    let c : Fin 2 → ℝ := ![2, 0]
    (1 / (2 : ℝ)) * ∑ n : Fin 2, c n = 1 ∧
      c (0 : Fin 2).rev ≠ c 0 ∧
      ‖dtftResponse 2 c 1‖ = 1 ∧
      ∀ x₀ : ℝ, 1 ≤ x₀ → ‖dtftResponse 2 (window 2 x₀) 1‖ = 0 := by
  intro c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [c, Fin.sum_univ_two]
  · simp [c]
  · have hdtft : dtftResponse 2 c 1 = 1 := by
      simp only [dtftResponse_apply, Fin.sum_univ_two, c]
      norm_num
    rw [hdtft, norm_one]
  · intro x₀ hx₀
    rw [norm_dtftResponse_window_eq (by decide) hx₀ 1]
    have hcos : Real.cos (Real.pi * (1 : ℝ) / (2 : ℕ)) = 0 := by
      simp
    rw [hcos, mul_zero]
    simp

end PaperLib.DolphChebyshev
