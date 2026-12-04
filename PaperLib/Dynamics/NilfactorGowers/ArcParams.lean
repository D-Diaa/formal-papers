module

public import PaperLib.Dynamics.NilfactorGowers.AnisoBump
public import PaperLib.Dynamics.NilfactorGowers.PolyArcBridge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Major/Minor Arc Decomposition, Shell Parameters, and Pointwise $L^\infty$ Bounds

This module defines the dyadic Ionescu–Wainger shell schedule (`activeShell`, `shellStart`),
anisotropic major-arc radii (`anisoRadius`), and the Fourier-side decomposition of `arithMult`
into the minor-arc remainder `minorArcRem` and the shell pieces `shellMajorA`, `shellMajorB`,
`shellMajorC`, and `shellGaussMult`.

It proves:
1. The exact algebraic decomposition `arithMult_eq_minorArcRem_add_sum_shellMajorA`.
2. Exponential dominance and separation lemmas showing that for $k \ge K_0$, all active shells
   satisfy $4 \cdot \mathrm{anisoRadius} \le (1/8) \exp(-C \cdot 2^{\rho s})$ and the two-case
   separation between `iwSet d (2 ^ activeShell M k) ρ` and low-denominator rationals.
3. Three pointwise $L^\infty$ bounds (which immediately yield $\ell^2(\mathbb{Z}^d)$ multiplier
   bounds via Parseval):
   - `exists_norm_minorArcRem_le`: minor-arc decay $C k^{-B_0}$;
   - `exists_norm_shellMajorA_sub_shellMajorB_le`: two-case Siegel–Walfisz + minor-arc major-arc
     approximation $C k^{-B_0}$;
   - `exists_norm_shellMajorB_sub_shellMajorC_le`: van der Corput anisotropic-to-isotropic
     replacement decay $C 2^{-\sigma s} k^{-M / d}$.
-/

@[expose] public section

open MeasureTheory Set Filter Real Finset
open MeasureTheory.IonescuWainger MeasureTheory.GaussSampling MeasureTheory.MajorArcApprox
  MeasureTheory.PolyArcBridge MeasureTheory.AnisoBump
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.ArcParams

/-! ### 1. Shell Schedule, Anisotropic Radii, and Multiplier Pieces -/

/-- Highest active Ionescu–Wainger shell index at dyadic scale $k$ and log-exponent $M$. -/
noncomputable def activeShell (M k : ℕ) : ℕ :=
  Nat.clog 2 (Nat.ceil (((k + 1 : ℝ) * Real.log 2) ^ M))

@[simp]
theorem activeShell_zero_exp (k : ℕ) : activeShell 0 k = 0 := by
  simp [activeShell]

theorem activeShell_mono (M : ℕ) : Monotone (activeShell M) := by
  intro k₁ k₂ hle
  refine Nat.clog_mono_right 2 (Nat.ceil_mono ?_)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 ≤ (k₁ + 1 : ℝ) * Real.log 2 := by positivity
  have h2 : (k₁ + 1 : ℝ) * Real.log 2 ≤ (k₂ + 1 : ℝ) * Real.log 2 := by
    have hk : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hle
    nlinarith
  exact pow_le_pow_left₀ h1 h2 M

theorem exists_le_activeShell {M : ℕ} (hM : 1 ≤ M) (s : ℕ) :
    ∃ k : ℕ, s ≤ activeShell M k := by
  refine ⟨2 ^ (s + 1), ?_⟩
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbase : ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ (s + 1) : ℕ) + 1 : ℝ) * Real.log 2 := by
    have hpow : ((2 ^ (s + 1) : ℕ) : ℝ) = 2 * ((2 ^ s : ℕ) : ℝ) := by
      push_cast; rw [pow_succ]; ring
    have hpos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
    nlinarith
  have hge1 : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow s 2 (by decide)
  have hpowM : ((2 ^ s : ℕ) : ℝ) ≤ (((2 ^ (s + 1) : ℕ) + 1 : ℝ) * Real.log 2) ^ M := by
    calc ((2 ^ s : ℕ) : ℝ)
        ≤ ((2 ^ s : ℕ) : ℝ) ^ M := le_self_pow₀ hge1 (by omega)
      _ ≤ (((2 ^ (s + 1) : ℕ) + 1 : ℝ) * Real.log 2) ^ M :=
          pow_le_pow_left₀ (by positivity) hbase M
  have hceil : 2 ^ s ≤ Nat.ceil ((((2 ^ (s + 1) : ℕ) + 1 : ℝ) * Real.log 2) ^ M) := by
    exact_mod_cast hpowM.trans (Nat.le_ceil _)
  calc s = Nat.clog 2 (2 ^ s) := (Nat.clog_pow 2 s (by decide)).symm
    _ ≤ activeShell M (2 ^ (s + 1)) := Nat.clog_mono_right 2 hceil

/-- First dyadic scale $k$ at which shell $s$ becomes active (for $M \ge 1$). -/
noncomputable def shellStart (M s : ℕ) : ℕ :=
  if h : 1 ≤ M then Nat.find (exists_le_activeShell h s) else 0

@[simp]
theorem shellStart_zero (M : ℕ) : shellStart M 0 = 0 := by
  unfold shellStart
  split_ifs with h
  · exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (Nat.zero_le _))
  · rfl

theorem shellStart_le_iff_le_activeShell {M s k : ℕ} (hM : 1 ≤ M) :
    shellStart M s ≤ k ↔ s ≤ activeShell M k := by
  simp only [shellStart, hM, ↓reduceDIte]
  constructor
  · intro hle
    exact (Nat.find_spec (exists_le_activeShell hM s)).trans (activeShell_mono M hle)
  · intro hle
    exact Nat.find_min' (exists_le_activeShell hM s) hle

/-- Anisotropic major-arc radius vector $\eta_{k, N}(j) = 2 ((k+1) \log 2)^M / N^{j+1}$. -/
noncomputable def anisoRadius (d M k N : ℕ) (j : Fin d) : ℝ :=
  2 * (((k + 1 : ℝ) * Real.log 2) ^ M) / ((N : ℝ) ^ (j.1 + 1))

@[simp]
theorem anisoRadius_apply (d M k N : ℕ) (j : Fin d) :
    anisoRadius d M k N j = 2 * (((k + 1 : ℝ) * Real.log 2) ^ M) / ((N : ℝ) ^ (j.1 + 1)) := rfl

theorem anisoRadius_pos {d M k N : ℕ} (hN : 1 ≤ N) (j : Fin d) :
    0 < anisoRadius d M k N j := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [anisoRadius]
  positivity

/-- Minor-arc remainder multiplier at scale $(k, N)$. -/
noncomputable def minorArcRem (d : ℕ) (isPrime : Bool) (M : ℕ) (ρ : ℝ) (k N : ℕ)
    (ξ : Fin d → ℝ) : ℂ :=
  arithMult d isPrime N ξ *
    (1 - ∑ θ ∈ iwSet d (2 ^ activeShell M k) ρ,
      periodize 1 (anisoSmoothBump d (anisoRadius d M k N)) (fun i ↦ ξ i - (θ i : ℝ)))

@[simp]
theorem minorArcRem_apply (d : ℕ) (isPrime : Bool) (M : ℕ) (ρ : ℝ) (k N : ℕ) (ξ : Fin d → ℝ) :
    minorArcRem d isPrime M ρ k N ξ = arithMult d isPrime N ξ *
      (1 - ∑ θ ∈ iwSet d (2 ^ activeShell M k) ρ,
        periodize 1 (anisoSmoothBump d (anisoRadius d M k N)) (fun i ↦ ξ i - (θ i : ℝ))) := rfl

/-- Exact shell-$s$ major-arc piece of `arithMult` with anisotropic cutoff. -/
noncomputable def shellMajorA (d : ℕ) (isPrime : Bool) (M : ℕ) (ρ : ℝ) (s k N : ℕ)
    (ξ : Fin d → ℝ) : ℂ :=
  arithMult d isPrime N ξ *
    ∑ θ ∈ iwShell d ρ s,
      periodize 1 (anisoSmoothBump d (anisoRadius d M k N)) (fun i ↦ ξ i - (θ i : ℝ))

@[simp]
theorem shellMajorA_apply (d : ℕ) (isPrime : Bool) (M : ℕ) (ρ : ℝ) (s k N : ℕ) (ξ : Fin d → ℝ) :
    shellMajorA d isPrime M ρ s k N ξ = arithMult d isPrime N ξ *
      ∑ θ ∈ iwShell d ρ s,
        periodize 1 (anisoSmoothBump d (anisoRadius d M k N)) (fun i ↦ ξ i - (θ i : ℝ)) := rfl

/-- Shell-$s$ major-arc model with Gauss sum, `contPolyMult`, and anisotropic cutoff. -/
noncomputable def shellMajorB (d : ℕ) (isPrime : Bool) (M : ℕ) (ρ : ℝ) (s k N : ℕ)
    (ξ : Fin d → ℝ) : ℂ :=
  ∑ θ ∈ iwShell d ρ s, arithGaussAt d isPrime θ *
    periodize 1 (fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d (anisoRadius d M k N) β)
      (fun i ↦ ξ i - (θ i : ℝ))

@[simp]
theorem shellMajorB_apply (d : ℕ) (isPrime : Bool) (M : ℕ) (ρ : ℝ) (s k N : ℕ) (ξ : Fin d → ℝ) :
    shellMajorB d isPrime M ρ s k N ξ =
      ∑ θ ∈ iwShell d ρ s, arithGaussAt d isPrime θ *
        periodize 1 (fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d (anisoRadius d M k N) β)
          (fun i ↦ ξ i - (θ i : ℝ)) := rfl

/-- Shell-$s$ Gauss multiplier localized by `smoothBump d r`. -/
noncomputable def shellGaussMult (d : ℕ) (isPrime : Bool) (ρ : ℝ) (s : ℕ) (r : ℝ)
    (ξ : Fin d → ℝ) : ℂ :=
  ∑ θ ∈ iwShell d ρ s, arithGaussAt d isPrime θ *
    periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))

@[simp]
theorem shellGaussMult_apply (d : ℕ) (isPrime : Bool) (ρ : ℝ) (s : ℕ) (r : ℝ) (ξ : Fin d → ℝ) :
    shellGaussMult d isPrime ρ s r ξ =
      ∑ θ ∈ iwShell d ρ s, arithGaussAt d isPrime θ *
        periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) := rfl

/-- Shell-$s$ major-arc model with Gauss sum, `contPolyMult`, and isotropic `smoothBump d r`. -/
noncomputable def shellMajorC (d : ℕ) (isPrime : Bool) (ρ : ℝ) (s : ℕ) (r : ℝ) (N : ℕ)
    (ξ : Fin d → ℝ) : ℂ :=
  ∑ θ ∈ iwShell d ρ s, arithGaussAt d isPrime θ *
    periodize 1 (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d r β)
      (fun i ↦ ξ i - (θ i : ℝ))

@[simp]
theorem shellMajorC_apply (d : ℕ) (isPrime : Bool) (ρ : ℝ) (s : ℕ) (r : ℝ) (N : ℕ)
    (ξ : Fin d → ℝ) :
    shellMajorC d isPrime ρ s r N ξ =
      ∑ θ ∈ iwShell d ρ s, arithGaussAt d isPrime θ *
        periodize 1 (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d r β)
          (fun i ↦ ξ i - (θ i : ℝ)) := rfl

/-- Exact algebraic decomposition of `arithMult` into minor-arc remainder and active shells. -/
theorem arithMult_eq_minorArcRem_add_sum_shellMajorA (d : ℕ) (isPrime : Bool) (M : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (k N : ℕ) (ξ : Fin d → ℝ) :
    arithMult d isPrime N ξ =
      minorArcRem d isPrime M ρ k N ξ +
        ∑ s ∈ Finset.range (activeShell M k + 1), shellMajorA d isPrime M ρ s k N ξ := by
  have hsum_shells :
      ∑ s ∈ Finset.range (activeShell M k + 1),
        ∑ θ ∈ iwShell d ρ s,
          periodize 1 (anisoSmoothBump d (anisoRadius d M k N)) (fun i ↦ ξ i - (θ i : ℝ)) =
      ∑ θ ∈ iwSet d (2 ^ activeShell M k) ρ,
        periodize 1 (anisoSmoothBump d (anisoRadius d M k N)) (fun i ↦ ξ i - (θ i : ℝ)) := by
    rw [iwSet_pow_two_eq_biUnion_iwShell d hρ (activeShell M k), Finset.sum_biUnion]
    intro s₁ _ s₂ _ hne
    exact iwShell_disjoint d hρ hne
  simp only [minorArcRem, shellMajorA]
  rw [← Finset.mul_sum, hsum_shells]
  ring

/-! ### 2. Exponential Dominance and Separation Lemmas -/

private lemma exists_X_exp_dom {A B α : ℝ} (hA : 0 < A) (_hB : 0 ≤ B)
    (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      A * X ^ m * Real.exp (B * X ^ α) ≤ Real.exp X := by
  let c : ℝ := 1 / (6 * ((m : ℝ) + 1))
  have hc : 0 < c := by positivity
  let X₁ : ℝ := 3 * max (Real.log A) 1
  let X₂ : ℝ := 6 * max (-(m : ℝ) * Real.log c) 1
  let X₃ : ℝ := (max (3 * B) 1) ^ (1 / (1 - α))
  let X₀ : ℝ := max (max X₁ X₂) (max X₃ 1)
  have hX₀1 : 1 ≤ X₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨X₀, hX₀1, fun X hX ↦ ?_⟩
  have hX1 : 1 ≤ X := hX₀1.trans hX
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  have hterm1 : Real.log A ≤ X / 3 := by
    have hle : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
    have hmax : Real.log A ≤ max (Real.log A) 1 := le_max_left _ _
    dsimp only [X₁] at hle
    linarith
  have hterm2 : (m : ℝ) * Real.log X ≤ X / 3 := by
    have hlog_cX : Real.log (c * X) ≤ c * X - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos hc hXpos)
    rw [Real.log_mul hc.ne' hXpos.ne'] at hlog_cX
    have hlogX : Real.log X ≤ c * X - Real.log c := by linarith
    have hm_mul : (m : ℝ) * c ≤ 1 / 6 := by
      dsimp only [c]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hle2 : X₂ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
    have hmax2 : -(m : ℝ) * Real.log c ≤ max (-(m : ℝ) * Real.log c) 1 := le_max_left _ _
    have hmcX : (m : ℝ) * (c * X) ≤ X / 6 := by nlinarith
    have hneg : -(m : ℝ) * Real.log c ≤ X / 6 := by dsimp only [X₂] at hle2; linarith
    have hmul : (m : ℝ) * Real.log X ≤ (m : ℝ) * (c * X - Real.log c) :=
      mul_le_mul_of_nonneg_left hlogX (Nat.cast_nonneg m)
    linarith
  have hterm3 : B * X ^ α ≤ X / 3 := by
    have hle3 : X₃ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
    have h1a : 0 < 1 - α := sub_pos.mpr hα1
    have hpow : max (3 * B) 1 ≤ X ^ (1 - α) := by
      have hrp := Real.rpow_le_rpow (by positivity) hle3 h1a.le
      dsimp only [X₃] at hrp
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1a.ne', Real.rpow_one] at hrp
    have h3B : 3 * B ≤ X ^ (1 - α) := (le_max_left _ _).trans hpow
    have hXsplit : X ^ (1 - α) * X ^ α = X := by
      rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one]
    have hXapos : 0 ≤ X ^ α := (Real.rpow_pos_of_pos hXpos α).le
    have hmul := mul_le_mul_of_nonneg_right h3B hXapos
    rw [hXsplit] at hmul
    linarith
  have hlog_lhs : Real.log (A * X ^ m * Real.exp (B * X ^ α)) ≤ X := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul hA.ne' (pow_pos hXpos m).ne', Real.log_pow, Real.log_exp]
    linarith
  calc A * X ^ m * Real.exp (B * X ^ α)
      = Real.exp (Real.log (A * X ^ m * Real.exp (B * X ^ α))) :=
        (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp X := Real.exp_le_exp.mpr hlog_lhs

theorem pow_two_activeShell_ge (M k : ℕ) :
    ((k + 1 : ℝ) * Real.log 2) ^ M ≤ ((2 ^ activeShell M k : ℕ) : ℝ) := by
  have h1 : Nat.ceil (((k + 1 : ℝ) * Real.log 2) ^ M) ≤ 2 ^ activeShell M k :=
    Nat.le_pow_clog (by decide) _
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)

theorem pow_two_rpow_le_of_le_activeShell {M s k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hle : s ≤ activeShell M k) :
    ((2 ^ s : ℕ) : ℝ) ^ ρ ≤ 1 + 2 * ((k + 1 : ℝ) * Real.log 2) ^ ((M : ℝ) * ρ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hXnn : 0 ≤ (k + 1 : ℝ) * Real.log 2 := by positivity
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [pow_zero, Nat.cast_one, Real.one_rpow]
    have hnn : 0 ≤ ((k + 1 : ℝ) * Real.log 2) ^ ((M : ℝ) * ρ) :=
      Real.rpow_nonneg hXnn _
    linarith
  · have hlt : s - 1 < activeShell M k := by omega
    have hpow_lt : 2 ^ (s - 1) < Nat.ceil (((k + 1 : ℝ) * Real.log 2) ^ M) :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp hlt
    have hreal_lt : ((2 ^ (s - 1) : ℕ) : ℝ) < ((k + 1 : ℝ) * Real.log 2) ^ M :=
      Nat.lt_ceil.mp hpow_lt
    have h2s : ((2 ^ s : ℕ) : ℝ) = 2 * ((2 ^ (s - 1) : ℕ) : ℝ) := by
      have hsucc : s = (s - 1) + 1 := by omega
      conv_lhs => rw [hsucc, pow_succ]
      push_cast; ring
    have h2r : (2 : ℝ) ^ ρ ≤ 2 := by
      calc (2 : ℝ) ^ ρ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ1
        _ = 2 := Real.rpow_one 2
    have hrp : ((2 ^ (s - 1) : ℕ) : ℝ) ^ ρ ≤ (((k + 1 : ℝ) * Real.log 2) ^ M) ^ ρ :=
      Real.rpow_le_rpow (by positivity) hreal_lt.le hρ.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXnn] at hrp
    rw [h2s, Real.mul_rpow (by norm_num) (by positivity)]
    have hmul : (2 : ℝ) ^ ρ * ((2 ^ (s - 1) : ℕ) : ℝ) ^ ρ ≤
        2 * ((k + 1 : ℝ) * Real.log 2) ^ ((M : ℝ) * ρ) :=
      mul_le_mul h2r hrp (by positivity) (by norm_num)
    linarith

private lemma two_pow_k_eq_half_exp (k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) = (1 / 2 : ℝ) * Real.exp ((k + 1 : ℝ) * Real.log 2) := by
  have h1 : Real.exp ((k + 1 : ℝ) * Real.log 2) = (2 : ℝ) ^ (k + 1) := by
    rw [show (k + 1 : ℝ) * Real.log 2 = Real.log 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  rw [h1, pow_succ]
  push_cast; ring

/-- For $0 < \rho < 1 / M$ and any exponential rate $C > 0$, all sufficiently large scales $k$
satisfy $4 \cdot \mathrm{anisoRadius}(j) \le (1/8) \exp(-C \cdot 2^{\rho s})$ uniformly over all
active shells $s \le \mathrm{activeShell}(M, k)$ and $N \in [2^k, 2^{k+1}]$. -/
theorem exists_K_init_anisoRadius_le_exp (d : ℕ) {M : ℕ} (hM : 1 ≤ M) {ρ : ℝ} (hρ : 0 < ρ)
    (hMρ : (M : ℝ) * ρ < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ (k s N : ℕ), K₀ ≤ k → s ≤ activeShell M k →
      2 ^ k ≤ N → ∀ j : Fin d,
        4 * anisoRadius d M k N j ≤ (1 / 8 : ℝ) * Real.exp (-C * ((2 ^ s : ℕ) : ℝ) ^ ρ) := by
  have hα0 : 0 < (M : ℝ) * ρ := mul_pos (Nat.cast_pos.mpr hM) hρ
  have hρ1 : ρ ≤ 1 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    nlinarith
  obtain ⟨X₀, _, hdom⟩ := exists_X_exp_dom (A := 128 * Real.exp C) (B := 2 * C)
    (α := (M : ℝ) * ρ) (by positivity) (by positivity) hα0 hMρ M
  let K₀ : ℕ := max 2 (Nat.ceil (X₀ / Real.log 2))
  refine ⟨K₀, le_max_left _ _, fun k s N hk hs hN j ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hXge : X₀ ≤ (k + 1 : ℝ) * Real.log 2 := by
    have h1 : X₀ / Real.log 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
    have h2 : X₀ ≤ (k : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp h1
    nlinarith
  set X : ℝ := (k + 1 : ℝ) * Real.log 2
  have hNge : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) :=
    (by exact_mod_cast Nat.one_le_pow k 2 (by decide) : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)).trans hNge
  have hNj : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) ^ (j.1 + 1) :=
    hNge.trans (le_self_pow₀ hN1 (Nat.succ_ne_zero j.1))
  have h2s := pow_two_rpow_le_of_le_activeShell hρ hρ1 hs
  have hexp_mul : Real.exp (C * ((2 ^ s : ℕ) : ℝ) ^ ρ) ≤
      Real.exp C * Real.exp (2 * C * X ^ ((M : ℝ) * ρ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hdomX := hdom X hXge
  have hprod_le : 64 * X ^ M * Real.exp (C * ((2 ^ s : ℕ) : ℝ) ^ ρ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    rw [two_pow_k_eq_half_exp k]
    calc 64 * X ^ M * Real.exp (C * ((2 ^ s : ℕ) : ℝ) ^ ρ)
        ≤ 64 * X ^ M * (Real.exp C * Real.exp (2 * C * X ^ ((M : ℝ) * ρ))) :=
          mul_le_mul_of_nonneg_left hexp_mul (by positivity)
      _ = (1 / 2 : ℝ) * (128 * Real.exp C * X ^ M * Real.exp (2 * C * X ^ ((M : ℝ) * ρ))) := by
          ring
      _ ≤ (1 / 2 : ℝ) * Real.exp X := mul_le_mul_of_nonneg_left hdomX (by norm_num)
  rw [anisoRadius, show -C * ((2 ^ s : ℕ) : ℝ) ^ ρ = -(C * ((2 ^ s : ℕ) : ℝ) ^ ρ) by ring,
    Real.exp_neg, mul_div_assoc', one_div_mul_eq_div, inv_eq_one_div, div_div, mul_comm _ (8 : ℝ),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hmul_le : 4 * (2 * X ^ M) * (8 * Real.exp (C * ((2 ^ s : ℕ) : ℝ) ^ ρ)) ≤
      (N : ℝ) ^ (j.1 + 1) := by
    calc 4 * (2 * X ^ M) * (8 * Real.exp (C * ((2 ^ s : ℕ) : ℝ) ^ ρ))
        = 64 * X ^ M * Real.exp (C * ((2 ^ s : ℕ) : ℝ) ^ ρ) := by ring
      _ ≤ ((2 ^ k : ℕ) : ℝ) := hprod_le
      _ ≤ (N : ℝ) ^ (j.1 + 1) := hNj
  linarith

/-- Two-case separation: for $0 < \rho < 1 / M$ and all sufficiently large $k$, any
$\theta \in U_{2^{\mathrm{activeShell}(M, k)}}^\rho$ and any distinct rational
$\theta' \in [0, 1)^d$ with $q(\theta') \le (\log N)^M$ are separated modulo $\mathbb{Z}^d$ by at
least $4 \cdot \mathrm{anisoRadius}(i)$. -/
theorem exists_K_init_two_case_sep (d : ℕ) {M : ℕ} (hM : 1 ≤ M) {ρ : ℝ} (hρ : 0 < ρ)
    (hMρ : (M : ℝ) * ρ < 1) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ (k N : ℕ), K₀ ≤ k → 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
      ∀ θ ∈ iwSet d (2 ^ activeShell M k) ρ,
      ∀ θ' : Fin d → ℚ, (∀ i, 0 ≤ θ' i ∧ θ' i < 1) →
        (qDen θ' : ℝ) ≤ (Real.log (N : ℝ)) ^ M → θ ≠ θ' →
        ∀ ℓ : Fin d → ℤ, ∃ i : Fin d,
          4 * anisoRadius d M k N i ≤ |(θ i : ℝ) - (θ' i : ℝ) - (ℓ i : ℝ)| := by
  obtain ⟨C_exp, hC_pos, hqbd⟩ := exists_iwSet_qDen_bound d hρ
  have hα0 : 0 < (M : ℝ) * ρ := mul_pos (Nat.cast_pos.mpr hM) hρ
  have hρ1 : ρ ≤ 1 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    nlinarith
  obtain ⟨X₀, _, hdom⟩ := exists_X_exp_dom (A := 16 * Real.exp (C_exp : ℝ))
    (B := 2 * (C_exp : ℝ)) (α := (M : ℝ) * ρ) (by positivity) (by positivity) hα0 hMρ (2 * M)
  let K₀ : ℕ := max 2 (Nat.ceil (X₀ / Real.log 2))
  refine ⟨K₀, le_max_left _ _, fun k N hk hNlo hNhi θ hθ θ' hθ' hq' hne ℓ ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set X : ℝ := (k + 1 : ℝ) * Real.log 2
  have hXge : X₀ ≤ X := by
    have h1 : X₀ / Real.log 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
    have h2 : X₀ ≤ (k : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp h1
    dsimp only [X]; nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h1 : 1 ≤ N := (Nat.one_le_pow k 2 (by decide)).trans hNlo
    exact Nat.cast_pos.mpr h1
  have hlogN_le : Real.log (N : ℝ) ≤ X := by
    have hle : (N : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hNhi
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log hNpos hle
      _ = X := by rw [Real.log_pow]; dsimp only [X]; push_cast; ring
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
    have h1 : 1 ≤ N := (Nat.one_le_pow k 2 (by decide)).trans hNlo
    exact_mod_cast h1)
  have hq'_le : (qDen θ' : ℝ) ≤ X ^ M :=
    hq'.trans (pow_le_pow_left₀ hlogN_nn hlogN_le M)
  have hq_le : (qDen θ : ℝ) ≤
      Real.exp (C_exp : ℝ) * Real.exp (2 * (C_exp : ℝ) * X ^ ((M : ℝ) * ρ)) := by
    have h1 := hqbd (2 ^ activeShell M k) (Nat.one_le_pow _ _ (by decide)) θ hθ
    have h2 := pow_two_rpow_le_of_le_activeShell hρ hρ1 (le_refl (activeShell M k))
    refine h1.trans ?_
    rw [← Real.exp_add]
    have hCnn : (0 : ℝ) ≤ (C_exp : ℝ) := hC_pos.le
    exact Real.exp_le_exp.mpr (by dsimp only [X]; nlinarith [h2, hCnn])
  obtain ⟨i, hi⟩ := rat_separated_mod_int (mem_iwSet_bounds hθ) hθ' hne ℓ
  refine ⟨i, le_trans ?_ hi⟩
  have hNge : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNlo
  have hN1 : (1 : ℝ) ≤ (N : ℝ) :=
    (by exact_mod_cast Nat.one_le_pow k 2 (by decide) : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)).trans hNge
  have hNi : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) ^ (i.1 + 1) :=
    hNge.trans (le_self_pow₀ hN1 (Nat.succ_ne_zero i.1))
  have hqpos : (0 : ℝ) < (qDen θ : ℝ) := Nat.cast_pos.mpr (qDen_pos θ)
  have hq'pos : (0 : ℝ) < (qDen θ' : ℝ) := Nat.cast_pos.mpr (qDen_pos θ')
  rw [anisoRadius, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hprod : 8 * X ^ M * ((qDen θ : ℝ) * (qDen θ' : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) := by
    rw [two_pow_k_eq_half_exp k]
    calc 8 * X ^ M * ((qDen θ : ℝ) * (qDen θ' : ℝ))
        ≤ 8 * X ^ M *
            ((Real.exp (C_exp : ℝ) * Real.exp (2 * (C_exp : ℝ) * X ^ ((M : ℝ) * ρ))) * X ^ M) := by
          gcongr
      _ = (1 / 2 : ℝ) *
            (16 * Real.exp (C_exp : ℝ) * X ^ (2 * M) *
              Real.exp (2 * (C_exp : ℝ) * X ^ ((M : ℝ) * ρ))) := by
          rw [show X ^ (2 * M) = X ^ M * X ^ M by rw [two_mul, pow_add]]; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp X := mul_le_mul_of_nonneg_left (hdom X hXge) (by norm_num)
  calc 4 * (2 * X ^ M) * ((qDen θ : ℝ) * (qDen θ' : ℝ))
      = 8 * X ^ M * ((qDen θ : ℝ) * (qDen θ' : ℝ)) := by ring
    _ ≤ ((2 ^ k : ℕ) : ℝ) := hprod
    _ ≤ (N : ℝ) ^ (i.1 + 1) := hNi

/-! ### 3. Anisotropic Periodization Helpers -/

private lemma periodize_one_aniso_eq_single {d : ℕ} {r : Fin d → ℝ} (_hr : ∀ i, 0 < r i)
    (hr4 : ∀ i, 4 * r i ≤ 1) {m : (Fin d → ℝ) → ℂ}
    (hsupp : ∀ ξ, (∃ i, 2 * r i ≤ |ξ i|) → m ξ = 0)
    (y : Fin d → ℝ) (ℓ₀ : Fin d → ℤ) (hnear : ∀ i, |y i - (ℓ₀ i : ℝ)| < 2 * r i) :
    periodize 1 m y = m (fun i ↦ y i - (ℓ₀ i : ℝ)) := by
  change ∑' ℓ : Fin d → ℤ, m (fun i ↦ y i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ)) = _
  rw [tsum_eq_single ℓ₀]
  · simp
  · intro ℓ hne
    obtain ⟨i, hi⟩ : ∃ i, ℓ i ≠ ℓ₀ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    refine hsupp _ ⟨i, ?_⟩
    have h1 : (1 : ℝ) ≤ |(ℓ i : ℝ) - (ℓ₀ i : ℝ)| := by
      have : (1 : ℤ) ≤ |ℓ i - ℓ₀ i| := Int.one_le_abs (sub_ne_zero.mpr hi)
      exact_mod_cast this
    have htri : |(ℓ i : ℝ) - (ℓ₀ i : ℝ)| ≤ |y i - (ℓ i : ℝ)| + |y i - (ℓ₀ i : ℝ)| := by
      have heq : (ℓ i : ℝ) - (ℓ₀ i : ℝ) = (y i - (ℓ₀ i : ℝ)) - (y i - (ℓ i : ℝ)) := by ring
      rw [heq]; exact (abs_sub _ _).trans_eq (add_comm _ _)
    simp only [Nat.cast_one, div_one]
    linarith [hr4 i, hnear i]

private lemma periodize_one_aniso_eq_zero {d : ℕ} {r : Fin d → ℝ} {m : (Fin d → ℝ) → ℂ}
    (hsupp : ∀ ξ, (∃ i, 2 * r i ≤ |ξ i|) → m ξ = 0)
    (y : Fin d → ℝ) (hfar : ∀ ℓ : Fin d → ℤ, ∃ i, 2 * r i ≤ |y i - (ℓ i : ℝ)|) :
    periodize 1 m y = 0 := by
  change ∑' ℓ : Fin d → ℤ, m (fun i ↦ y i - (ℓ i : ℝ) / ((1 : ℕ) : ℝ)) = 0
  simp only [Nat.cast_one, div_one]
  have hzero : ∀ ℓ : Fin d → ℤ, m (fun i ↦ y i - (ℓ i : ℝ)) = 0 := fun ℓ ↦ by
    obtain ⟨i, hi⟩ := hfar ℓ
    exact hsupp _ ⟨i, hi⟩
  simp only [hzero, tsum_zero]

private lemma aniso_far_of_near_other {d : ℕ} {r : Fin d → ℝ} {θ₀ θ : Fin d → ℚ}
    {ξ : Fin d → ℝ} {ℓ₀ : Fin d → ℤ} (hnear : ∀ i, |ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)| < 2 * r i)
    (hsep : ∀ ℓ : Fin d → ℤ, ∃ i : Fin d, 4 * r i ≤ |(θ₀ i : ℝ) - (θ i : ℝ) - (ℓ i : ℝ)|)
    (ℓ : Fin d → ℤ) :
    ∃ i : Fin d, 2 * r i ≤ |ξ i - (θ i : ℝ) - (ℓ i : ℝ)| := by
  obtain ⟨i, hi⟩ := hsep (fun j ↦ ℓ j - ℓ₀ j)
  refine ⟨i, ?_⟩
  have htri : |(θ₀ i : ℝ) - (θ i : ℝ) - ((ℓ i - ℓ₀ i : ℤ) : ℝ)| ≤
      |ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)| + |ξ i - (θ i : ℝ) - (ℓ i : ℝ)| := by
    have heq : (θ₀ i : ℝ) - (θ i : ℝ) - ((ℓ i - ℓ₀ i : ℤ) : ℝ) =
        (ξ i - (θ i : ℝ) - (ℓ i : ℝ)) - (ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)) := by
      push_cast; ring
    rw [heq]; exact (abs_sub _ _).trans_eq (add_comm _ _)
  linarith [hnear i]

private lemma iwSet_aniso_sep_of_hrad {d M k N S : ℕ} {ρ : ℝ} {C_exp : ℝ≥0}
    (hqbd : ∀ θ ∈ iwSet d (2 ^ S) ρ,
      (qDen θ : ℝ) ≤ Real.exp ((C_exp : ℝ) * ((2 ^ S : ℕ) : ℝ) ^ ρ))
    (hrad : ∀ i : Fin d, 4 * anisoRadius d M k N i ≤
      (1 / 8 : ℝ) * Real.exp (-(2 * (C_exp : ℝ)) * ((2 ^ S : ℕ) : ℝ) ^ ρ)) :
    (∀ i : Fin d, 4 * anisoRadius d M k N i ≤ 1) ∧
    (∀ θ₁ ∈ iwSet d (2 ^ S) ρ, ∀ θ₂ ∈ iwSet d (2 ^ S) ρ, θ₁ ≠ θ₂ →
      ∀ ℓ : Fin d → ℤ, ∃ i : Fin d,
        4 * anisoRadius d M k N i ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)|) := by
  refine ⟨fun i ↦ ?_, fun θ₁ hθ₁ θ₂ hθ₂ hne ℓ ↦ ?_⟩
  · have hnn : 0 ≤ ((2 ^ S : ℕ) : ℝ) ^ ρ := by positivity
    have h2 : Real.exp (-(2 * (C_exp : ℝ)) * ((2 ^ S : ℕ) : ℝ) ^ ρ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [C_exp.coe_nonneg, hnn])
    linarith [hrad i]
  · obtain ⟨i, hi⟩ := rat_separated_mod_int (mem_iwSet_bounds hθ₁) (mem_iwSet_bounds hθ₂) hne ℓ
    refine ⟨i, le_trans ?_ hi⟩
    have hq₁ := hqbd θ₁ hθ₁
    have hq₂ := hqbd θ₂ hθ₂
    have hprod : (qDen θ₁ : ℝ) * (qDen θ₂ : ℝ) ≤
        Real.exp (2 * (C_exp : ℝ) * ((2 ^ S : ℕ) : ℝ) ^ ρ) := by
      calc (qDen θ₁ : ℝ) * (qDen θ₂ : ℝ)
          ≤ Real.exp ((C_exp : ℝ) * ((2 ^ S : ℕ) : ℝ) ^ ρ) *
              Real.exp ((C_exp : ℝ) * ((2 ^ S : ℕ) : ℝ) ^ ρ) :=
            mul_le_mul hq₁ hq₂ (by positivity) (by positivity)
        _ = Real.exp (2 * (C_exp : ℝ) * ((2 ^ S : ℕ) : ℝ) ^ ρ) := by
            rw [← Real.exp_add]; congr 1; ring
    have hqpos : (0 : ℝ) < (qDen θ₁ : ℝ) * (qDen θ₂ : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (qDen_pos θ₁)) (Nat.cast_pos.mpr (qDen_pos θ₂))
    have hinv : Real.exp (-(2 * (C_exp : ℝ)) * ((2 ^ S : ℕ) : ℝ) ^ ρ) ≤
        1 / ((qDen θ₁ : ℝ) * (qDen θ₂ : ℝ)) := by
      rw [show -(2 * (C_exp : ℝ)) * ((2 ^ S : ℕ) : ℝ) ^ ρ =
          -(2 * (C_exp : ℝ) * ((2 ^ S : ℕ) : ℝ) ^ ρ) by ring,
        Real.exp_neg, one_div]
      exact inv_anti₀ hqpos hprod
    have hpos_e : 0 < Real.exp (-(2 * (C_exp : ℝ)) * ((2 ^ S : ℕ) : ℝ) ^ ρ) := Real.exp_pos _
    linarith [hrad i]

private lemma log_N_ge_half_k {k N : ℕ} (hN : 2 ^ k ≤ N) :
    (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
  have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hle : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
    _ = Real.log ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ Real.log (N : ℝ) := Real.log_le_log h2k hle

private lemma rpow_neg_log_N_le {k N : ℕ} {B : ℝ} (hk : 2 ≤ k) (hN : 2 ^ k ≤ N) (hB : 0 < B) :
    (Real.log (N : ℝ)) ^ (-B) ≤ (Real.log 2) ^ (-B) * (k : ℝ) ^ (-B) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hge := log_N_ge_half_k hN
  calc (Real.log (N : ℝ)) ^ (-B)
      ≤ ((k : ℝ) * Real.log 2) ^ (-B) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hkpos hlog2) hge (neg_nonpos.mpr hB.le)
    _ = (Real.log 2) ^ (-B) * (k : ℝ) ^ (-B) := by
        rw [Real.mul_rpow hkpos.le hlog2.le, mul_comm]

/-! ### 4. The Three Pointwise $L^\infty$ Error Bounds -/

/-- Pointwise $L^\infty$ bound for the minor-arc remainder `minorArcRem`: for any $B_0 > 0$,
there exists $M_0 \ge 2$ such that for any $M \ge M_0$ and $0 < \rho < 1 / M$,
$\|\mathrm{minorArcRem}_{k, N}(\xi)\| \le C k^{-B_0}$ uniformly for $k \ge K_0$,
$N \in [2^k, 2^{k+1}]$, and $\xi \in \mathbb{R}^d$. -/
theorem exists_norm_minorArcRem_le (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool)
    {B₀ : ℝ} (hB₀ : 0 < B₀) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ {M : ℕ}, M₀ ≤ M → ∀ {ρ : ℝ}, 0 < ρ → (M : ℝ) * ρ < 1 →
      ∃ (C : ℝ) (K₀ : ℕ), 0 < C ∧ 2 ≤ K₀ ∧
        ∀ (k N : ℕ), K₀ ≤ k → 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
          ∀ ξ : Fin d → ℝ,
            ‖minorArcRem d isPrime M ρ k N ξ‖ ≤ C * (k : ℝ) ^ (-B₀) := by
  obtain ⟨C_min, M_min, hC_min, hM_min1, hminor⟩ :=
    exists_arithMult_minorArc_bound d hd isPrime hB₀
  refine ⟨max 2 (Nat.ceil M_min), le_max_left _ _, fun {M} hM {ρ} hρ hMρ ↦ ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM_ge_min : M_min ≤ (M : ℝ) :=
    (Nat.le_ceil M_min).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hM))
  obtain ⟨C_exp, hC_exp, hqbd⟩ := exists_iwSet_qDen_bound d hρ
  obtain ⟨K₁, hK₁, hrad⟩ := exists_K_init_anisoRadius_le_exp d hM1 hρ hMρ
    (C := 2 * (C_exp : ℝ)) (by positivity)
  let C : ℝ := 2 * C_min * (Real.log 2) ^ (-B₀)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, K₁, by positivity, hK₁, fun k N hk hNlo hNhi ξ ↦ ?_⟩
  have hN3 : 3 ≤ N := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (hK₁.trans hk)
    omega
  have hN1 : 1 ≤ N := by omega
  set S : ℕ := activeShell M k
  set η : Fin d → ℝ := anisoRadius d M k N
  have hηpos : ∀ i, 0 < η i := anisoRadius_pos hN1
  obtain ⟨hη4, hsep⟩ := iwSet_aniso_sep_of_hrad
    (hqbd (2 ^ S) (Nat.one_le_pow _ _ (by decide))) (hrad k S N hk le_rfl hNlo)
  by_cases hnear_in : ∃ θ₀ ∈ iwSet d (2 ^ S) ρ, ∃ ℓ₀ : Fin d → ℤ,
      ∀ i : Fin d, |ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)| ≤ η i
  · obtain ⟨θ₀, hθ₀, ℓ₀, hle⟩ := hnear_in
    have hlt2 : ∀ i, |ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)| < 2 * η i := fun i ↦ by
      linarith [hle i, hηpos i]
    have hsum_one : ∑ θ ∈ iwSet d (2 ^ S) ρ,
        periodize 1 (anisoSmoothBump d η) (fun i ↦ ξ i - (θ i : ℝ)) = 1 := by
      rw [Finset.sum_eq_single θ₀]
      · rw [periodize_one_aniso_eq_single hηpos hη4
          (fun _ h ↦ anisoSmoothBump_eq_zero hηpos h) _ ℓ₀ hlt2]
        exact anisoSmoothBump_eq_one hηpos hle
      · intro θ hθ hne
        exact periodize_one_aniso_eq_zero (fun _ h ↦ anisoSmoothBump_eq_zero hηpos h) _
          (aniso_far_of_near_other hlt2 (hsep θ₀ hθ₀ θ hθ hne.symm))
      · intro h; exact absurd hθ₀ h
    rw [minorArcRem, hsum_one, sub_self, mul_zero, norm_zero]
    positivity
  · push Not at hnear_in
    have hsum_bd : ‖1 - ∑ θ ∈ iwSet d (2 ^ S) ρ,
        periodize 1 (anisoSmoothBump d η) (fun i ↦ ξ i - (θ i : ℝ))‖ ≤ 2 := by
      have htri : ‖∑ θ ∈ iwSet d (2 ^ S) ρ,
          periodize 1 (anisoSmoothBump d η) (fun i ↦ ξ i - (θ i : ℝ))‖ ≤ 1 := by
        by_cases hex : ∃ θ₀ ∈ iwSet d (2 ^ S) ρ, ∃ ℓ₀ : Fin d → ℤ,
            ∀ i : Fin d, |ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)| < 2 * η i
        · obtain ⟨θ₀, hθ₀, ℓ₀, hlt2⟩ := hex
          rw [Finset.sum_eq_single θ₀]
          · rw [periodize_one_aniso_eq_single hηpos hη4
              (fun _ h ↦ anisoSmoothBump_eq_zero hηpos h) _ ℓ₀ hlt2]
            exact norm_anisoSmoothBump_le_one d η _
          · intro θ hθ hne
            exact periodize_one_aniso_eq_zero (fun _ h ↦ anisoSmoothBump_eq_zero hηpos h) _
              (aniso_far_of_near_other hlt2 (hsep θ₀ hθ₀ θ hθ hne.symm))
          · intro h; exact absurd hθ₀ h
        · push Not at hex
          rw [Finset.sum_eq_zero fun θ hθ ↦
            periodize_one_aniso_eq_zero (fun _ h ↦ anisoSmoothBump_eq_zero hηpos h) _ (hex θ hθ),
            norm_zero]
          exact zero_le_one
      calc ‖1 - ∑ θ ∈ iwSet d (2 ^ S) ρ,
              periodize 1 (anisoSmoothBump d η) (fun i ↦ ξ i - (θ i : ℝ))‖
          ≤ ‖(1 : ℂ)‖ + ‖∑ θ ∈ iwSet d (2 ^ S) ρ,
              periodize 1 (anisoSmoothBump d η) (fun i ↦ ξ i - (θ i : ℝ))‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by simpa using htri
        _ = 2 := by norm_num
    have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
      have h3 : Real.exp 1 ≤ (N : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
        linarith
      simpa using Real.log_le_log (Real.exp_pos 1) h3
    have hlogN_le_X : Real.log (N : ℝ) ≤ (k + 1 : ℝ) * Real.log 2 := by
      have hle : (N : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hNhi
      calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
            Real.log_le_log (Nat.cast_pos.mpr hN1) hle
        _ = (k + 1 : ℝ) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have hmin_cond : ∀ θ : Fin d → ℚ, (∀ i, 0 ≤ θ i ∧ θ i < 1) →
        (qDen θ : ℝ) ≤ (Real.log (N : ℝ)) ^ M_min →
        ∀ ℓ : Fin d → ℤ, ∃ j : Fin d,
          (Real.log (N : ℝ)) ^ M_min / (N : ℝ) ^ (j.1 + 1) <
            |ξ j - (θ j : ℝ) - (ℓ j : ℝ)| := by
      intro θ hθb hqle ℓ
      have hq_le_2S : qDen θ ≤ 2 ^ S := by
        have hr : (qDen θ : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
          calc (qDen θ : ℝ) ≤ (Real.log (N : ℝ)) ^ M_min := hqle
            _ ≤ (Real.log (N : ℝ)) ^ (M : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hlogN_ge1 hM_ge_min
            _ = (Real.log (N : ℝ)) ^ M := Real.rpow_natCast _ M
            _ ≤ ((k + 1 : ℝ) * Real.log 2) ^ M :=
                pow_le_pow_left₀ (by linarith) hlogN_le_X M
            _ ≤ ((2 ^ S : ℕ) : ℝ) := pow_two_activeShell_ge M k
        exact_mod_cast hr
      have hθ_mem : θ ∈ iwSet d (2 ^ S) ρ :=
        mem_iwSet_of_denom_le hρ (fun i ↦ (hθb i).1) (fun i ↦ (hθb i).2)
          (qDen_pos θ) hq_le_2S (den_dvd_qDen θ)
      obtain ⟨j, hj⟩ := hnear_in θ hθ_mem ℓ
      refine ⟨j, lt_of_le_of_lt ?_ hj⟩
      have hnum : (Real.log (N : ℝ)) ^ M_min ≤ 2 * ((k + 1 : ℝ) * Real.log 2) ^ M := by
        have h1 : (Real.log (N : ℝ)) ^ M_min ≤ ((k + 1 : ℝ) * Real.log 2) ^ M := by
          calc (Real.log (N : ℝ)) ^ M_min ≤ (Real.log (N : ℝ)) ^ (M : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hlogN_ge1 hM_ge_min
            _ = (Real.log (N : ℝ)) ^ M := Real.rpow_natCast _ M
            _ ≤ ((k + 1 : ℝ) * Real.log 2) ^ M :=
                pow_le_pow_left₀ (by linarith) hlogN_le_X M
        have hnn : 0 ≤ ((k + 1 : ℝ) * Real.log 2) ^ M := by positivity
        linarith
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hma := hminor N hN3 ξ hmin_cond
    rw [minorArcRem, norm_mul]
    calc ‖arithMult d isPrime N ξ‖ * ‖1 - ∑ θ ∈ iwSet d (2 ^ S) ρ,
            periodize 1 (anisoSmoothBump d η) (fun i ↦ ξ i - (θ i : ℝ))‖
        ≤ (C_min * (Real.log (N : ℝ)) ^ (-B₀)) * 2 :=
          mul_le_mul hma hsum_bd (norm_nonneg _) (by positivity)
      _ ≤ (C_min * ((Real.log 2) ^ (-B₀) * (k : ℝ) ^ (-B₀))) * 2 := by
          have hrp := rpow_neg_log_N_le (hK₁.trans hk) hNlo hB₀
          gcongr
      _ = C * (k : ℝ) ^ (-B₀) := by dsimp only [C]; ring

/-- Two-case pointwise $L^\infty$ bound for `shellMajorA - shellMajorB`: combines Siegel–Walfisz
(when $q(\theta) \le (\log N)^M$) with minor-arc + Gauss-sum decay (when $q(\theta) > (\log N)^M$).
-/
theorem exists_norm_shellMajorA_sub_shellMajorB_le (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool)
    {B₀ : ℝ} (hB₀ : 0 < B₀) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ {M : ℕ}, M₀ ≤ M → ∀ {ρ : ℝ}, 0 < ρ → (M : ℝ) * ρ < 1 →
      ∃ (C : ℝ) (K₀ : ℕ), 0 < C ∧ 2 ≤ K₀ ∧
        ∀ (k s N : ℕ), K₀ ≤ k → s ≤ activeShell M k → 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
          ∀ ξ : Fin d → ℝ,
            ‖shellMajorA d isPrime M ρ s k N ξ - shellMajorB d isPrime M ρ s k N ξ‖ ≤
              C * (k : ℝ) ^ (-B₀) := by
  obtain ⟨C_G, σ, hC_G, hσ, hGdec⟩ := exists_arithGaussAt_decay d hd isPrime
  obtain ⟨C_min, M_min, hC_min, _, hminor⟩ := exists_arithMult_minorArc_bound d hd isPrime hB₀
  let M₀ : ℕ := max 2 (max (Nat.ceil M_min) (Nat.ceil (B₀ / σ)))
  refine ⟨M₀, le_max_left _ _, fun {M} hM {ρ} hρ hMρ ↦ ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM_ge_min : M_min ≤ (M : ℝ) :=
    (Nat.le_ceil M_min).trans
      (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hM))
  have hσM : B₀ ≤ σ * (M : ℝ) := by
    have h1 : B₀ / σ ≤ (M : ℝ) :=
      (Nat.le_ceil (B₀ / σ)).trans
        (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hM))
    exact (div_le_iff₀ hσ).mp h1 |>.trans_eq (mul_comm _ _)
  obtain ⟨C_maj, hC_maj, hmajor⟩ := exists_arithMult_majorArc_bound d isPrime
    (A := (M : ℝ)) (B := (M : ℝ) + B₀) (Nat.cast_pos.mpr hM1) (by positivity)
  obtain ⟨C_exp, hC_exp, hqbd⟩ := exists_iwSet_qDen_bound d hρ
  obtain ⟨K₁, hK₁, hrad⟩ := exists_K_init_anisoRadius_le_exp d hM1 hρ hMρ
    (C := 2 * (C_exp : ℝ)) (by positivity)
  obtain ⟨K₂, hK₂, hsep2⟩ := exists_K_init_two_case_sep d hM1 hρ hMρ
  let C_fac : ℝ := 1 + 4 * (d : ℝ) * (2 : ℝ) ^ M
  let C : ℝ := (C_maj * C_fac + C_min + C_G) * (Real.log 2) ^ (-B₀)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, max K₁ K₂, by positivity, (le_max_left _ _).trans' hK₁,
    fun k s N hk hs hNlo hNhi ξ ↦ ?_⟩
  have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : K₂ ≤ k := (le_max_right _ _).trans hk
  have hk_ge2 : 2 ≤ k := hK₁.trans hk1
  have hN3 : 3 ≤ N := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge2
    omega
  have hN1 : 1 ≤ N := by omega
  set S : ℕ := activeShell M k
  set η : Fin d → ℝ := anisoRadius d M k N
  have hηpos : ∀ i, 0 < η i := anisoRadius_pos hN1
  have hsh_sub : iwShell d ρ s ⊆ iwSet d (2 ^ S) ρ :=
    (iwShell_subset_iwSet d ρ s).trans
      (iwSet_mono hρ (Nat.one_le_pow _ _ (by decide)) (Nat.pow_le_pow_right (by decide) hs))
  obtain ⟨hη4, hsep_all⟩ := iwSet_aniso_sep_of_hrad
    (hqbd (2 ^ S) (Nat.one_le_pow _ _ (by decide))) (hrad k S N hk1 le_rfl hNlo)
  have hsep : ∀ θ₁ ∈ iwShell d ρ s, ∀ θ₂ ∈ iwShell d ρ s, θ₁ ≠ θ₂ →
      ∀ ℓ : Fin d → ℤ, ∃ i : Fin d, 4 * η i ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)| :=
    fun θ₁ hθ₁ θ₂ hθ₂ ↦ hsep_all θ₁ (hsh_sub hθ₁) θ₂ (hsh_sub hθ₂)
  have hsuppB : ∀ β, (∃ i, 2 * η i ≤ |β i|) →
      contPolyMult d (N : ℝ) β * anisoSmoothBump d η β = 0 := fun β h ↦ by
    rw [anisoSmoothBump_eq_zero hηpos h, mul_zero]
  by_cases hex : ∃ θ₀ ∈ iwShell d ρ s, ∃ ℓ₀ : Fin d → ℤ,
      ∀ i : Fin d, |ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)| < 2 * η i
  · obtain ⟨θ₀, hθ₀, ℓ₀, hnear⟩ := hex
    have hA_eq : shellMajorA d isPrime M ρ s k N ξ =
        arithMult d isPrime N ξ * anisoSmoothBump d η (fun i ↦ ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)) := by
      rw [shellMajorA, Finset.sum_eq_single θ₀]
      · rw [periodize_one_aniso_eq_single hηpos hη4
          (fun _ h ↦ anisoSmoothBump_eq_zero hηpos h) _ ℓ₀ hnear]
      · intro θ hθ hne
        exact periodize_one_aniso_eq_zero (fun _ h ↦ anisoSmoothBump_eq_zero hηpos h) _
          (aniso_far_of_near_other hnear (hsep θ₀ hθ₀ θ hθ hne.symm))
      · intro h; exact absurd hθ₀ h
    have hB_eq : shellMajorB d isPrime M ρ s k N ξ =
        arithGaussAt d isPrime θ₀ *
          (contPolyMult d (N : ℝ) (fun i ↦ ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)) *
            anisoSmoothBump d η (fun i ↦ ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ))) := by
      rw [shellMajorB, Finset.sum_eq_single θ₀]
      · rw [periodize_one_aniso_eq_single hηpos hη4 hsuppB _ ℓ₀ hnear]
      · intro θ hθ hne
        rw [periodize_one_aniso_eq_zero hsuppB _
          (aniso_far_of_near_other hnear (hsep θ₀ hθ₀ θ hθ hne.symm)), mul_zero]
      · intro h; exact absurd hθ₀ h
    set β : Fin d → ℝ := fun i ↦ ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)
    have hξ_eq : arithMult d isPrime N ξ =
        arithMult d isPrime N (fun j ↦ (θ₀ j : ℝ) + β j) := by
      have harg : ξ = fun j ↦ ((θ₀ j : ℝ) + β j) + (ℓ₀ j : ℝ) := by
        ext j; dsimp only [β]; ring
      conv_lhs => rw [harg]
      exact arithMult_add_int d isPrime N (fun j ↦ (θ₀ j : ℝ) + β j) ℓ₀
    have hdiff_fac : shellMajorA d isPrime M ρ s k N ξ - shellMajorB d isPrime M ρ s k N ξ =
        (arithMult d isPrime N (fun j ↦ (θ₀ j : ℝ) + β j) -
          arithGaussAt d isPrime θ₀ * contPolyMult d (N : ℝ) β) *
        anisoSmoothBump d η β := by
      rw [hA_eq, hB_eq, hξ_eq]; ring
    have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
      have h3 : Real.exp 1 ≤ (N : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
        linarith
      simpa using Real.log_le_log (Real.exp_pos 1) h3
    have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlogN_ge1
    have hnorm_le : ‖arithMult d isPrime N (fun j ↦ (θ₀ j : ℝ) + β j) -
          arithGaussAt d isPrime θ₀ * contPolyMult d (N : ℝ) β‖ ≤
        (C_maj * C_fac + C_min + C_G) * (Real.log (N : ℝ)) ^ (-B₀) := by
      by_cases hq_case : (qDen θ₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (M : ℝ)
      · have hmaj := hmajor N hN3 θ₀ hq_case β
        have hX_le : (k + 1 : ℝ) * Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
          have hklog := log_N_ge_half_k hNlo
          have hk1 : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
            linarith
          nlinarith
        have hsum_β : ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| ≤
            4 * (d : ℝ) * (2 : ℝ) ^ M * (Real.log (N : ℝ)) ^ M := by
          have hterm : ∀ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| ≤
              4 * ((k + 1 : ℝ) * Real.log 2) ^ M := fun j ↦ by
            have h1 := (hnear j).le
            have hNp : (0 : ℝ) < (N : ℝ) ^ (j.1 + 1) := by positivity
            calc (N : ℝ) ^ (j.1 + 1) * |β j|
                ≤ (N : ℝ) ^ (j.1 + 1) * (2 * η j) := mul_le_mul_of_nonneg_left h1 hNp.le
              _ = 4 * ((k + 1 : ℝ) * Real.log 2) ^ M := by
                  dsimp only [η, anisoRadius]; field_simp [hNp.ne']; ring
          calc ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|
              ≤ ∑ _j : Fin d, (4 * ((k + 1 : ℝ) * Real.log 2) ^ M) :=
                Finset.sum_le_sum fun j _ ↦ hterm j
            _ = 4 * (d : ℝ) * ((k + 1 : ℝ) * Real.log 2) ^ M := by
                simp [Finset.sum_const]; ring
            _ ≤ 4 * (d : ℝ) * (2 * Real.log (N : ℝ)) ^ M := by
                gcongr
            _ = 4 * (d : ℝ) * (2 : ℝ) ^ M * (Real.log (N : ℝ)) ^ M := by
                rw [mul_pow]; ring
        have h1_le : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ M := one_le_pow₀ hlogN_ge1
        have hV_le : 1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| ≤
            C_fac * (Real.log (N : ℝ)) ^ M := by
          dsimp only [C_fac]; nlinarith
        have hrp_split : (Real.log (N : ℝ)) ^ M * (Real.log (N : ℝ)) ^ (-((M : ℝ) + B₀)) =
            (Real.log (N : ℝ)) ^ (-B₀) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hlogN_pos]
          congr 1; ring
        calc ‖arithMult d isPrime N (fun j ↦ (θ₀ j : ℝ) + β j) -
                arithGaussAt d isPrime θ₀ * contPolyMult d (N : ℝ) β‖
            ≤ C_maj * (1 + ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) *
                (Real.log (N : ℝ)) ^ (-((M : ℝ) + B₀)) := hmaj
          _ ≤ C_maj * (C_fac * (Real.log (N : ℝ)) ^ M) *
                (Real.log (N : ℝ)) ^ (-((M : ℝ) + B₀)) := by gcongr
          _ = C_maj * C_fac *
                ((Real.log (N : ℝ)) ^ M * (Real.log (N : ℝ)) ^ (-((M : ℝ) + B₀))) := by ring
          _ = C_maj * C_fac * (Real.log (N : ℝ)) ^ (-B₀) := by rw [hrp_split]
          _ ≤ (C_maj * C_fac + C_min + C_G) * (Real.log (N : ℝ)) ^ (-B₀) := by
              have hnn : 0 ≤ (Real.log (N : ℝ)) ^ (-B₀) := by positivity
              nlinarith
      · push Not at hq_case
        have hmin_cond : ∀ θ' : Fin d → ℚ, (∀ i, 0 ≤ θ' i ∧ θ' i < 1) →
            (qDen θ' : ℝ) ≤ (Real.log (N : ℝ)) ^ M_min →
            ∀ ℓ : Fin d → ℤ, ∃ j : Fin d,
              (Real.log (N : ℝ)) ^ M_min / (N : ℝ) ^ (j.1 + 1) <
                |ξ j - (θ' j : ℝ) - (ℓ j : ℝ)| := by
          intro θ' hθ' hq' ℓ
          have hq'_M : (qDen θ' : ℝ) ≤ (Real.log (N : ℝ)) ^ M := by
            calc (qDen θ' : ℝ) ≤ (Real.log (N : ℝ)) ^ M_min := hq'
              _ ≤ (Real.log (N : ℝ)) ^ (M : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hlogN_ge1 hM_ge_min
              _ = (Real.log (N : ℝ)) ^ M := Real.rpow_natCast _ M
          have hne : θ₀ ≠ θ' := by
            intro heq; subst heq
            rw [Real.rpow_natCast] at hq_case
            linarith
          obtain ⟨i, hi⟩ := hsep2 k N hk2 hNlo hNhi θ₀ (hsh_sub hθ₀) θ' hθ' hq'_M hne
            (fun j ↦ ℓ j - ℓ₀ j)
          refine ⟨i, ?_⟩
          have htri : |(θ₀ i : ℝ) - (θ' i : ℝ) - ((ℓ i - ℓ₀ i : ℤ) : ℝ)| ≤
              |ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)| + |ξ i - (θ' i : ℝ) - (ℓ i : ℝ)| := by
            have heq : (θ₀ i : ℝ) - (θ' i : ℝ) - ((ℓ i - ℓ₀ i : ℤ) : ℝ) =
                (ξ i - (θ' i : ℝ) - (ℓ i : ℝ)) - (ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)) := by
              push_cast; ring
            rw [heq]; exact (abs_sub _ _).trans_eq (add_comm _ _)
          have hgt2 : 2 * η i < |ξ i - (θ' i : ℝ) - (ℓ i : ℝ)| := by linarith [hnear i]
          have hlogN_le_X : Real.log (N : ℝ) ≤ (k + 1 : ℝ) * Real.log 2 := by
            have hle : (N : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hNhi
            calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
                  Real.log_le_log (Nat.cast_pos.mpr hN1) hle
              _ = (k + 1 : ℝ) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
          have hle_η : (Real.log (N : ℝ)) ^ M_min / (N : ℝ) ^ (i.1 + 1) ≤ 2 * η i := by
            dsimp only [η, anisoRadius]
            rw [mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have h1 : (Real.log (N : ℝ)) ^ M_min ≤ ((k + 1 : ℝ) * Real.log 2) ^ M := by
              calc (Real.log (N : ℝ)) ^ M_min ≤ (Real.log (N : ℝ)) ^ (M : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hlogN_ge1 hM_ge_min
                _ = (Real.log (N : ℝ)) ^ M := Real.rpow_natCast _ M
                _ ≤ ((k + 1 : ℝ) * Real.log 2) ^ M :=
                    pow_le_pow_left₀ (by linarith) hlogN_le_X M
            have hnn : 0 ≤ ((k + 1 : ℝ) * Real.log 2) ^ M := by positivity
            linarith
          exact lt_of_le_of_lt hle_η hgt2
        have hma_min : ‖arithMult d isPrime N (fun j ↦ (θ₀ j : ℝ) + β j)‖ ≤
            C_min * (Real.log (N : ℝ)) ^ (-B₀) := by
          rw [← hξ_eq]
          exact hminor N hN3 ξ hmin_cond
        have hG_bd : ‖arithGaussAt d isPrime θ₀ * contPolyMult d (N : ℝ) β‖ ≤
            C_G * (Real.log (N : ℝ)) ^ (-B₀) := by
          rw [norm_mul]
          have hcp : ‖contPolyMult d (N : ℝ) β‖ ≤ 1 := norm_contPolyMult_le_one d (N : ℝ) β
          have hgd := hGdec θ₀
          have hpow : (qDen θ₀ : ℝ) ^ (-σ) ≤ (Real.log (N : ℝ)) ^ (-B₀) := by
            calc (qDen θ₀ : ℝ) ^ (-σ)
                ≤ ((Real.log (N : ℝ)) ^ (M : ℝ)) ^ (-σ) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hq_case.le (neg_nonpos.mpr hσ.le)
              _ = (Real.log (N : ℝ)) ^ (-(σ * (M : ℝ))) := by
                  rw [← Real.rpow_mul hlogN_pos.le]; congr 1; ring
              _ ≤ (Real.log (N : ℝ)) ^ (-B₀) :=
                  Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (by linarith)
          calc ‖arithGaussAt d isPrime θ₀‖ * ‖contPolyMult d (N : ℝ) β‖
              ≤ (C_G * (qDen θ₀ : ℝ) ^ (-σ)) * 1 :=
                mul_le_mul hgd hcp (norm_nonneg _) (by positivity)
            _ ≤ C_G * (Real.log (N : ℝ)) ^ (-B₀) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left hpow hC_G.le
        calc ‖arithMult d isPrime N (fun j ↦ (θ₀ j : ℝ) + β j) -
                arithGaussAt d isPrime θ₀ * contPolyMult d (N : ℝ) β‖
            ≤ ‖arithMult d isPrime N (fun j ↦ (θ₀ j : ℝ) + β j)‖ +
                ‖arithGaussAt d isPrime θ₀ * contPolyMult d (N : ℝ) β‖ := norm_sub_le _ _
          _ ≤ C_min * (Real.log (N : ℝ)) ^ (-B₀) + C_G * (Real.log (N : ℝ)) ^ (-B₀) :=
              add_le_add hma_min hG_bd
          _ ≤ (C_maj * C_fac + C_min + C_G) * (Real.log (N : ℝ)) ^ (-B₀) := by
              have hnn : 0 ≤ (Real.log (N : ℝ)) ^ (-B₀) := by positivity
              have hcm : 0 ≤ C_maj * C_fac := by positivity
              nlinarith
    rw [hdiff_fac, norm_mul]
    calc ‖arithMult d isPrime N (fun j ↦ (θ₀ j : ℝ) + β j) -
            arithGaussAt d isPrime θ₀ * contPolyMult d (N : ℝ) β‖ *
          ‖anisoSmoothBump d η β‖
        ≤ ((C_maj * C_fac + C_min + C_G) * (Real.log (N : ℝ)) ^ (-B₀)) * 1 :=
          mul_le_mul hnorm_le (norm_anisoSmoothBump_le_one d η β) (norm_nonneg _) (by positivity)
      _ ≤ (C_maj * C_fac + C_min + C_G) * ((Real.log 2) ^ (-B₀) * (k : ℝ) ^ (-B₀)) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (rpow_neg_log_N_le hk_ge2 hNlo hB₀) (by positivity)
      _ = C * (k : ℝ) ^ (-B₀) := by dsimp only [C]; ring
  · push Not at hex
    have hA0 : shellMajorA d isPrime M ρ s k N ξ = 0 := by
      rw [shellMajorA, Finset.sum_eq_zero fun θ hθ ↦
        periodize_one_aniso_eq_zero (fun _ h ↦ anisoSmoothBump_eq_zero hηpos h) _ (hex θ hθ),
        mul_zero]
    have hB0 : shellMajorB d isPrime M ρ s k N ξ = 0 := by
      rw [shellMajorB, Finset.sum_eq_zero fun θ hθ ↦ by
        rw [periodize_one_aniso_eq_zero hsuppB _ (hex θ hθ), mul_zero]]
    rw [hA0, hB0, sub_self, norm_zero]
    positivity

/-- Van der Corput pointwise $L^\infty$ decay for replacing `anisoSmoothBump` by `smoothBump d r`
inside `shellMajorB`: gives $C \cdot 2^{-\sigma s} \cdot k^{-M / d}$. -/
theorem exists_norm_shellMajorB_sub_shellMajorC_le (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool)
    (M : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C σ : ℝ), 0 < C ∧ 0 < σ ∧
      ∀ (s k N : ℕ) (r : ℝ), 1 ≤ k → 2 ^ k ≤ N → 0 < r → 4 * r ≤ 1 →
        (∀ θ₁ ∈ iwShell d ρ s, ∀ θ₂ ∈ iwShell d ρ s, θ₁ ≠ θ₂ →
          ∀ ℓ : Fin d → ℤ, ∃ i : Fin d, 4 * r ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)|) →
        (∀ j : Fin d, anisoRadius d M k N j ≤ r) →
        ∀ ξ : Fin d → ℝ,
          ‖shellMajorB d isPrime M ρ s k N ξ - shellMajorC d isPrime ρ s r N ξ‖ ≤
            C * (2 : ℝ) ^ (-σ * (s : ℝ)) * (k : ℝ) ^ (-((M : ℝ) / (d : ℝ))) := by
  obtain ⟨C_G, σ, hC_G, hσ, hGdec⟩ := exists_arithGaussAt_iwShell_decay d hd isPrime hρ
  obtain ⟨C_v, hC_v, hvdc⟩ := exists_norm_contPolyMult_mul_aniso_sub_smoothBump_le hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let C : ℝ := C_G * C_v * (Real.log 2) ^ (-((M : ℝ) / (d : ℝ)))
  refine ⟨C, σ, by positivity, hσ, fun s k N r hk hNlo hr hr4 hsep hηr ξ ↦ ?_⟩
  have hN1 : 1 ≤ N := (Nat.one_le_pow k 2 (by decide)).trans hNlo
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set η : Fin d → ℝ := anisoRadius d M k N
  have hηpos : ∀ i, 0 < η i := anisoRadius_pos hN1
  let mB : (Fin d → ℝ) → ℂ := fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d η β
  let mC : (Fin d → ℝ) → ℂ := fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d r β
  have hsuppB : ∀ β, (∃ i, 2 * r ≤ |β i|) → mB β = 0 := fun β ⟨i, hi⟩ ↦ by
    dsimp only [mB]
    rw [anisoSmoothBump_eq_zero hηpos ⟨i, by linarith [hηr i]⟩, mul_zero]
  have hsuppC : ∀ β, (∃ i, 2 * r ≤ |β i|) → mC β = 0 := fun β h ↦ by
    dsimp only [mC]
    rw [smoothBump_eq_zero hr h, mul_zero]
  have hconst_r : ∀ _ : Fin d, 0 < r := fun _ ↦ hr
  have hconst_r4 : ∀ _ : Fin d, 4 * r ≤ 1 := fun _ ↦ hr4
  by_cases hex : ∃ θ₀ ∈ iwShell d ρ s, ∃ ℓ₀ : Fin d → ℤ,
      ∀ i : Fin d, |ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)| < 2 * r
  · obtain ⟨θ₀, hθ₀, ℓ₀, hnear⟩ := hex
    have hB_eq : shellMajorB d isPrime M ρ s k N ξ =
        arithGaussAt d isPrime θ₀ * mB (fun i ↦ ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)) := by
      rw [shellMajorB, Finset.sum_eq_single θ₀]
      · exact congrArg (arithGaussAt d isPrime θ₀ * ·)
          (periodize_one_aniso_eq_single (r := fun _ ↦ r) hconst_r hconst_r4 hsuppB _ ℓ₀ hnear)
      · intro θ hθ hne
        rw [periodize_one_aniso_eq_zero (r := fun _ ↦ r) hsuppB _
          (aniso_far_of_near_other (r := fun _ ↦ r) hnear (hsep θ₀ hθ₀ θ hθ hne.symm)), mul_zero]
      · intro h; exact absurd hθ₀ h
    have hC_eq : shellMajorC d isPrime ρ s r N ξ =
        arithGaussAt d isPrime θ₀ * mC (fun i ↦ ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)) := by
      rw [shellMajorC, Finset.sum_eq_single θ₀]
      · exact congrArg (arithGaussAt d isPrime θ₀ * ·)
          (periodize_one_aniso_eq_single (r := fun _ ↦ r) hconst_r hconst_r4 hsuppC _ ℓ₀ hnear)
      · intro θ hθ hne
        rw [periodize_one_aniso_eq_zero (r := fun _ ↦ r) hsuppC _
          (aniso_far_of_near_other (r := fun _ ↦ r) hnear (hsep θ₀ hθ₀ θ hθ hne.symm)), mul_zero]
      · intro h; exact absurd hθ₀ h
    set β : Fin d → ℝ := fun i ↦ ξ i - (θ₀ i : ℝ) - (ℓ₀ i : ℝ)
    set R : ℝ := 2 * ((k + 1 : ℝ) * Real.log 2) ^ M
    have hR1 : 1 ≤ R := by
      have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hk1 : (2 : ℝ) ≤ (k + 1 : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hbase : (1 : ℝ) ≤ (k + 1 : ℝ) * Real.log 2 := by nlinarith
      have hpow : (1 : ℝ) ≤ ((k + 1 : ℝ) * Real.log 2) ^ M := one_le_pow₀ hbase
      dsimp only [R]; linarith
    have hv := hvdc hNp hR1 hr hηr β
    have hR_ge : ((k : ℝ) * Real.log 2) ^ M ≤ R := by
      have h1 : (k : ℝ) * Real.log 2 ≤ (k + 1 : ℝ) * Real.log 2 := by nlinarith
      have h2 : ((k : ℝ) * Real.log 2) ^ M ≤ ((k + 1 : ℝ) * Real.log 2) ^ M :=
        pow_le_pow_left₀ (by positivity) h1 M
      dsimp only [R]; linarith [pow_nonneg (by positivity : 0 ≤ (k + 1 : ℝ) * Real.log 2) M]
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hRpow : R ^ (-(1 / (d : ℝ))) ≤
        (Real.log 2) ^ (-((M : ℝ) / (d : ℝ))) * (k : ℝ) ^ (-((M : ℝ) / (d : ℝ))) := by
      calc R ^ (-(1 / (d : ℝ)))
          ≤ (((k : ℝ) * Real.log 2) ^ M) ^ (-(1 / (d : ℝ))) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hR_ge (neg_nonpos.mpr (by positivity))
        _ = ((k : ℝ) * Real.log 2) ^ (-((M : ℝ) / (d : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
        _ = (Real.log 2) ^ (-((M : ℝ) / (d : ℝ))) * (k : ℝ) ^ (-((M : ℝ) / (d : ℝ))) := by
            rw [Real.mul_rpow hkpos.le hlog2.le, mul_comm]
    have hfac : shellMajorB d isPrime M ρ s k N ξ - shellMajorC d isPrime ρ s r N ξ =
        arithGaussAt d isPrime θ₀ *
          (contPolyMult d (N : ℝ) β * (anisoSmoothBump d η β - smoothBump d r β)) := by
      rw [hB_eq, hC_eq]; dsimp only [mB, mC]; ring
    rw [hfac, norm_mul]
    calc ‖arithGaussAt d isPrime θ₀‖ *
            ‖contPolyMult d (N : ℝ) β * (anisoSmoothBump d η β - smoothBump d r β)‖
        ≤ (C_G * (2 : ℝ) ^ (-σ * (s : ℝ))) * (C_v * R ^ (-(1 / (d : ℝ)))) :=
          mul_le_mul (hGdec s θ₀ hθ₀) hv (norm_nonneg _) (by positivity)
      _ ≤ (C_G * (2 : ℝ) ^ (-σ * (s : ℝ))) *
            (C_v * ((Real.log 2) ^ (-((M : ℝ) / (d : ℝ))) *
              (k : ℝ) ^ (-((M : ℝ) / (d : ℝ))))) := by gcongr
      _ = C * (2 : ℝ) ^ (-σ * (s : ℝ)) * (k : ℝ) ^ (-((M : ℝ) / (d : ℝ))) := by
          dsimp only [C]; ring
  · push Not at hex
    have hB0 : shellMajorB d isPrime M ρ s k N ξ = 0 := by
      rw [shellMajorB, Finset.sum_eq_zero fun θ hθ ↦ by
        rw [periodize_one_aniso_eq_zero (r := fun _ ↦ r) hsuppB _ (hex θ hθ), mul_zero]]
    have hC0 : shellMajorC d isPrime ρ s r N ξ = 0 := by
      rw [shellMajorC, Finset.sum_eq_zero fun θ hθ ↦ by
        rw [periodize_one_aniso_eq_zero (r := fun _ ↦ r) hsuppC _ (hex θ hθ), mul_zero]]
    rw [hB0, hC0, sub_self, norm_zero]
    positivity

end MeasureTheory.ArcParams
