module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Count
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.NumberTheory.LSeries.MellinGrowth
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Order-One Growth and Hadamard Partial Fraction for `zetaEntireCompletion`

This module establishes the global order bound `OrderLE zetaEntireCompletion 1` and derives the
exact Hadamard partial-fraction expansion of the logarithmic derivative of
`TauCeti.LFunctions.zetaEntireCompletion` (twice Riemann's $\xi$-function) without constructing
infinite Weierstrass products.

## Proof architecture

1. **Order at most one**: from the explicit Gaussian tail of `HurwitzZeta.cosKernel 0` on
   $(1, \infty)$ and `WeakFEPair.orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow`, we deduce
   `OrderLE zetaEntireCompletion 1`.
2. **Blaschke–Borel–Carathéodory differentiation**: on disks $B(0, R)$ avoiding the zeros of
   $\xi$, factoring out the finite Blaschke product of the zeros inside $B(0, R)$ yields a
   holomorphic logarithm $L_R$ with $\mathrm{Re}\,L_R(0) \ge 0$ and
   $\mathrm{Re}\,L_R \le O(R^{3/2})$ on $\partial B(0, R)$. Borel–Carathéodory and Cauchy's
   second-derivative estimate force $L_R''(w) \to 0$ as $R \to \infty$, giving
   $(\xi'/\xi)'(w) = -\sum_\rho m(\rho)(w - \rho)^{-2}$.
3. **Paired partial fraction**: integrating on the connected complement
   $\mathbb{C} \setminus Z(\xi)$ and using the functional equation $\xi(1 - s) = \xi(s)$ at
   $s = 0, 1$ eliminates the constant of integration and yields the exact paired partial fraction
   for $\xi'/\xi$ and $-\zeta'/\zeta$.
-/

@[expose] public section

open Complex Real Filter Metric Set Topology ComplexConjugate
open scoped BigOperators ComplexOrder

namespace Nat.ExplicitPrimeAbundancy

/-- The support of the zero divisor of `TauCeti.LFunctions.zetaEntireCompletion` on `ℂ`. -/
noncomputable abbrev zetaZeroSupport : Set ℂ :=
  (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ).support

/-- The zero multiplicity of `TauCeti.LFunctions.zetaEntireCompletion` at `ρ : ℂ`. -/
noncomputable def zetaZeroMult (ρ : ℂ) : ℕ :=
  (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat

/-! ### Order at most one for `zetaEntireCompletion` -/

private lemma norm_cosKernel_zero_sub_one_le {u : ℝ} (hu : 1 < u) :
    ‖(HurwitzZeta.cosKernel 0 u : ℂ) - 1‖ ≤ 4 * Real.exp (-Real.pi * u) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hsum := HurwitzZeta.hasSum_nat_cosKernel₀ 0 hu0
  have hsimp : ∀ n : ℕ, 2 * Real.cos (2 * Real.pi * 0 * ((n : ℝ) + 1)) *
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * u) =
      2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * u) := by
    intro n; simp
  simp_rw [hsimp] at hsum
  have hpi_gt : (1 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  have hexp_lt : Real.exp (-Real.pi) < 1 / 2 := by
    have hlog2 : Real.log 2 < Real.pi := by
      have h1 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp zero_lt_two]
        linarith [Real.exp_one_gt_d9]
      linarith
    rw [Real.exp_neg, ← one_div, _root_.one_div_lt_one_div (Real.exp_pos _) zero_lt_two]
    exact (Real.log_lt_iff_lt_exp zero_lt_two).mp hlog2
  have hgeom : HasSum (fun n : ℕ ↦ 2 * Real.exp (-Real.pi * u) * (Real.exp (-Real.pi)) ^ n)
      (2 * Real.exp (-Real.pi * u) * (1 - Real.exp (-Real.pi))⁻¹) :=
    (hasSum_geometric_of_lt_one (Real.exp_pos _).le (hexp_lt.trans (by norm_num))).mul_left _
  have hbd : ∀ n : ℕ, 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * u) ≤
      2 * Real.exp (-Real.pi * u) * (Real.exp (-Real.pi)) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, mul_assoc (2 : ℝ), ← Real.exp_add]
    gcongr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnu : (n : ℝ) ≤ ((n : ℝ) ^ 2 + 2 * (n : ℝ)) * u := by nlinarith [sq_nonneg (n : ℝ)]
    nlinarith [Real.pi_pos]
  have hle : HurwitzZeta.cosKernel 0 u - 1 ≤
      2 * Real.exp (-Real.pi * u) * (1 - Real.exp (-Real.pi))⁻¹ :=
    hasSum_le hbd (by simpa using hsum) hgeom
  have hnonneg : 0 ≤ HurwitzZeta.cosKernel 0 u - 1 := by
    have htsum : ∑' n : ℕ, 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * u) =
        HurwitzZeta.cosKernel 0 u - 1 := by simpa using hsum.tsum_eq
    rw [← htsum]
    exact tsum_nonneg fun n ↦ by positivity
  have hinv_le : (1 - Real.exp (-Real.pi))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) zero_lt_two]
    linarith
  rw [show (HurwitzZeta.cosKernel 0 u : ℂ) - 1 = ((HurwitzZeta.cosKernel 0 u - 1 : ℝ) : ℂ) by
    push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc HurwitzZeta.cosKernel 0 u - 1
      ≤ 2 * Real.exp (-Real.pi * u) * (1 - Real.exp (-Real.pi))⁻¹ := hle
    _ ≤ 2 * Real.exp (-Real.pi * u) * 2 := by gcongr
    _ = 4 * Real.exp (-Real.pi * u) := by ring

/-- `TauCeti.LFunctions.zetaEntireCompletion` has growth order at most `1`. -/
theorem orderLE_zetaEntireCompletion :
    TauCeti.OrderLE TauCeti.LFunctions.zetaEntireCompletion 1 := by
  have hΛ₀ : TauCeti.OrderLE (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ 1 := by
    refine (HurwitzZeta.hurwitzEvenFEPair 0).orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow
      (C₁ := 4) (c₁ := Real.pi) (α₁ := 1) (C₂ := 4) (c₂ := Real.pi) (α₂ := 1)
      (by norm_num) Real.pi_pos zero_lt_one (by norm_num) Real.pi_pos zero_lt_one ?_ ?_
    · intro u hu
      simpa [HurwitzZeta.hurwitzEvenFEPair, HurwitzZeta.evenKernel_eq_cosKernel_of_zero,
        Real.rpow_one] using norm_cosKernel_zero_sub_one_le hu
    · intro u hu
      simpa [HurwitzZeta.hurwitzEvenFEPair, Real.rpow_one] using norm_cosKernel_zero_sub_one_le hu
  have hcomp : TauCeti.OrderLE completedRiemannZeta₀ 1 := by
    have h1 : TauCeti.OrderLE
        (fun s : ℂ ↦ (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ ((1 / 2) * s + 0)) 1 :=
      hΛ₀.comp_mul_add (1 / 2) 0
    have h2 : TauCeti.OrderLE
        (fun s : ℂ ↦ (1 / 2 : ℂ) * (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ ((1 / 2) * s + 0)) 1 :=
      h1.const_mul (1 / 2)
    have heq : (fun s : ℂ ↦ (1 / 2 : ℂ) *
        (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ ((1 / 2) * s + 0)) = completedRiemannZeta₀ := by
      funext s
      rw [completedRiemannZeta₀, HurwitzZeta.completedHurwitzZetaEven₀]
      have hs : (1 / 2 : ℂ) * s + 0 = s / 2 := by ring
      rw [hs]
      ring
    rwa [heq] at h2
  have hpoly : TauCeti.OrderLE (fun s : ℂ ↦ s * (s - 1)) 1 := by
    have hp : (Polynomial.X * (Polynomial.X - 1) : Polynomial ℂ).eval =
        fun s ↦ s * (s - 1) := by
      funext s; simp
    rw [← hp]
    exact (Polynomial.X * (Polynomial.X - 1) : Polynomial ℂ).orderLE_eval.mono zero_le_one
  have hmul : TauCeti.OrderLE (fun s : ℂ ↦ s * (s - 1) * completedRiemannZeta₀ s) 1 :=
    hpoly.mul hcomp
  rw [show TauCeti.LFunctions.zetaEntireCompletion =
      fun s ↦ s * (s - 1) * completedRiemannZeta₀ s + 1 from
      funext TauCeti.LFunctions.zetaEntireCompletion_def]
  exact hmul.add (TauCeti.orderLE_const 1 1)

/-! ### Symmetries, zero location, and multiplicity properties -/

/-- Reflection symmetry under complex conjugation: $\xi(\bar s) = \overline{\xi(s)}$. -/
theorem zetaEntireCompletion_conj (s : ℂ) :
    TauCeti.LFunctions.zetaEntireCompletion (conj s) =
      conj (TauCeti.LFunctions.zetaEntireCompletion s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  by_cases hs1 : s = 1
  · subst hs1; simp
  have hc0 : conj s ≠ 0 := by simpa using hs0
  have hc1 : conj s ≠ 1 := by
    intro h
    apply hs1
    simpa using congrArg conj h
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hc0 hc1,
    TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1, completedRiemannZeta_conj]
  simp

/-- `zetaEntireCompletion` does not vanish on the closed half-plane $\mathrm{Re}\,s \ge 1$. -/
theorem zetaEntireCompletion_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; norm_num at hs
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1]
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
  have hcomp : completedRiemannZeta s ≠ 0 := by
    intro h
    apply hζ
    rw [riemannZeta_def_of_ne_zero hs0, h, zero_div]
  exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hcomp

/-- `zetaEntireCompletion` does not vanish on the closed half-plane $\mathrm{Re}\,s \le 0$. -/
theorem zetaEntireCompletion_ne_zero_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) :
    TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := by
  rw [← TauCeti.LFunctions.zetaEntireCompletion_one_sub]
  exact zetaEntireCompletion_ne_zero_of_one_le_re (by simp; linarith)

/-- `zetaEntireCompletion` does not vanish at any real number. -/
theorem zetaEntireCompletion_ne_zero_of_real (σ : ℝ) :
    TauCeti.LFunctions.zetaEntireCompletion σ ≠ 0 := by
  rcases le_or_gt σ 0 with h0 | h0
  · exact zetaEntireCompletion_ne_zero_of_re_le_zero (by simpa using h0)
  rcases le_or_gt 1 σ with h1 | h1
  · exact zetaEntireCompletion_ne_zero_of_one_le_re (by simpa using h1)
  have hs0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hs1 : (σ : ℂ) ≠ 1 := by exact_mod_cast h1.ne
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1]
  have hζ : riemannZeta σ ≠ 0 := (TauCeti.riemannZeta_lt_zero h0 h1).ne
  have hcomp : completedRiemannZeta σ ≠ 0 := by
    intro h
    apply hζ
    rw [riemannZeta_def_of_ne_zero hs0, h, zero_div]
  exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hcomp

/-- Every zero of `zetaEntireCompletion` lies strictly inside the open critical strip
$0 < \mathrm{Re}\,\rho < 1$. -/
theorem re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero {ρ : ℂ}
    (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra h
    exact zetaEntireCompletion_ne_zero_of_re_le_zero (not_lt.mp h) hρ
  · by_contra h
    exact zetaEntireCompletion_ne_zero_of_one_le_re (not_lt.mp h) hρ

/-- Every zero of `zetaEntireCompletion` has nonzero imaginary part. -/
theorem im_ne_zero_of_zetaEntireCompletion_eq_zero {ρ : ℂ}
    (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0) : ρ.im ≠ 0 := by
  intro him
  have hreal : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hreal] at hρ
  exact zetaEntireCompletion_ne_zero_of_real ρ.re hρ

private lemma analyticOnNhd_zetaEntireCompletion :
    AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
  fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z

private lemma meromorphicOrderAt_zetaEntireCompletion_ne_top (z : ℂ) :
    meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion z ≠ ⊤ :=
  analyticOnNhd_zetaEntireCompletion.meromorphicOrderAt_ne_top_of_exists_ne_zero
    isConnected_univ ⟨0, Set.mem_univ _, by simp⟩ (Set.mem_univ z)

private lemma divisor_zetaEntireCompletion_eq_natCast (ρ : ℂ) :
    MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ =
      (zetaZeroMult ρ : ℤ) := by
  rw [zetaZeroMult, Int.toNat_of_nonneg]
  exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg analyticOnNhd_zetaEntireCompletion ρ

private lemma meromorphicOrderAt_zetaEntireCompletion_eq_zetaZeroMult (ρ : ℂ) :
    meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ = (zetaZeroMult ρ : ℤ) := by
  have hne := meromorphicOrderAt_zetaEntireCompletion_ne_top ρ
  have hd : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ =
      (meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ).untop₀ :=
    analyticOnNhd_zetaEntireCompletion.meromorphicOn.divisor_apply (Set.mem_univ ρ)
  rw [divisor_zetaEntireCompletion_eq_natCast] at hd
  rw [← WithTop.coe_untop₀_of_ne_top hne, ← hd]

/-- A point is a zero of `zetaEntireCompletion` iff its multiplicity `zetaZeroMult` is positive. -/
theorem zetaZeroMult_pos_iff {ρ : ℂ} :
    0 < zetaZeroMult ρ ↔ TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
  have hana : AnalyticAt ℂ TauCeti.LFunctions.zetaEntireCompletion ρ :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ
  have hord := meromorphicOrderAt_zetaEntireCompletion_eq_zetaZeroMult ρ
  rw [hana.meromorphicOrderAt_eq] at hord
  constructor
  · intro hpos
    by_contra hne
    have h0 := hana.analyticOrderAt_eq_zero.mpr hne
    rw [h0] at hord
    have : (0 : ℤ) = (zetaZeroMult ρ : ℤ) := by
      simp only [ENat.map_zero, Nat.cast_zero] at hord
      exact_mod_cast hord
    omega
  · intro hzero
    by_contra hle
    have h0 : zetaZeroMult ρ = 0 := by omega
    rw [h0] at hord
    have ha0 : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
      cases ho : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ with
      | top => rw [ho] at hord; simp at hord
      | coe n =>
        rw [ho] at hord
        have : (n : ℤ) = 0 := by simpa using hord
        have hn0 : n = 0 := by omega
        simp [hn0]
    exact hana.analyticOrderAt_eq_zero.mp ha0 hzero

/-- Membership in `zetaZeroSupport` is equivalent to vanishing of `zetaEntireCompletion`. -/
theorem mem_zetaZeroSupport_iff {ρ : ℂ} :
    ρ ∈ zetaZeroSupport ↔ TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
  rw [← zetaZeroMult_pos_iff]
  change MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ ≠ 0 ↔ _
  rw [divisor_zetaEntireCompletion_eq_natCast]
  omega

/-- Reflection symmetry preserves zero multiplicities: `m(1 - ρ) = m(ρ)`. -/
theorem zetaZeroMult_one_sub (ρ : ℂ) : zetaZeroMult (1 - ρ) = zetaZeroMult ρ := by
  have h := meromorphicOrderAt_comp_of_deriv_ne_zero
    (f := TauCeti.LFunctions.zetaEntireCompletion) (g := fun z : ℂ ↦ 1 - z) (x := ρ)
    (by fun_prop) (by simp)
  have heq : TauCeti.LFunctions.zetaEntireCompletion ∘ (fun z : ℂ ↦ 1 - z) =
      TauCeti.LFunctions.zetaEntireCompletion :=
    funext fun z ↦ TauCeti.LFunctions.zetaEntireCompletion_one_sub z
  rw [heq, meromorphicOrderAt_zetaEntireCompletion_eq_zetaZeroMult,
    meromorphicOrderAt_zetaEntireCompletion_eq_zetaZeroMult] at h
  have hcast : (zetaZeroMult (1 - ρ) : ℤ) = (zetaZeroMult ρ : ℤ) := by
    exact_mod_cast h.symm
  omega

private lemma zetaZeroMult_conj_le (ρ : ℂ) : zetaZeroMult ρ ≤ zetaZeroMult (conj ρ) := by
  by_cases hρ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0
  · have hana : AnalyticAt ℂ TauCeti.LFunctions.zetaEntireCompletion ρ :=
      TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ
    have hord := meromorphicOrderAt_zetaEntireCompletion_eq_zetaZeroMult ρ
    rw [hana.meromorphicOrderAt_eq] at hord
    have ha : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ = zetaZeroMult ρ := by
      cases ho : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ with
      | top => rw [ho] at hord; simp at hord
      | coe n =>
        rw [ho] at hord
        have : (n : ℤ) = (zetaZeroMult ρ : ℤ) := by simpa using hord
        have : n = zetaZeroMult ρ := by omega
        simp [this]
    have hana_c : AnalyticAt ℂ TauCeti.LFunctions.zetaEntireCompletion (conj ρ) :=
      TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt (conj ρ)
    obtain ⟨g, hg_ana, hg0, hfg⟩ := hana.analyticOrderAt_eq_natCast.mp ha
    have hfg_c : ∀ᶠ z in 𝓝 (conj ρ),
        TauCeti.LFunctions.zetaEntireCompletion z =
          (z - conj ρ) ^ zetaZeroMult ρ * conj (g (conj z)) := by
      have hmap : Tendsto (starRingEnd ℂ) (𝓝 (conj ρ)) (𝓝 ρ) := by
        simpa only [conj_conj] using (continuous_conj.continuousAt (x := conj ρ)).tendsto
      filter_upwards [hmap.eventually hfg] with z hz
      simp only [smul_eq_mul] at hz
      have h1 := congrArg conj hz
      rw [← zetaEntireCompletion_conj, conj_conj, map_mul, map_pow, map_sub, conj_conj] at h1
      exact h1
    have hquot_lim : Tendsto (fun z ↦ (z - conj ρ) ^ (-(zetaZeroMult ρ : ℤ)) *
        TauCeti.LFunctions.zetaEntireCompletion z) (𝓝[≠] conj ρ) (𝓝 (conj (g ρ))) := by
      have hcg : ContinuousAt (fun z ↦ conj (g (conj z))) (conj ρ) := by
        have h1 : ContinuousAt (fun z ↦ g (conj z)) (conj ρ) :=
          ContinuousAt.comp (g := g) (f := starRingEnd ℂ)
            (by simpa using hg_ana.continuousAt) continuous_conj.continuousAt
        exact continuous_conj.continuousAt.comp h1
      have hlim : Tendsto (fun z ↦ conj (g (conj z))) (𝓝[≠] conj ρ) (𝓝 (conj (g ρ))) := by
        simpa using hcg.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hfg_c, self_mem_nhdsWithin] with z hz hzne
      rw [hz, ← mul_assoc, zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hzne)), one_mul]
    have hmc : MeromorphicAt TauCeti.LFunctions.zetaEntireCompletion (conj ρ) :=
      hana_c.meromorphicAt
    have hmp : MeromorphicAt (fun z ↦ (z - conj ρ) ^ (-(zetaZeroMult ρ : ℤ))) (conj ρ) := by
      fun_prop
    have hmord := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hmp.mul hmc)).mp
      ⟨conj (g ρ), by simpa using hg0, hquot_lim⟩
    rw [meromorphicOrderAt_mul hmp hmc,
      show (fun z ↦ (z - conj ρ) ^ (-(zetaZeroMult ρ : ℤ))) =
        (fun z : ℂ ↦ z - conj ρ) ^ (-(zetaZeroMult ρ : ℤ)) from rfl,
      meromorphicOrderAt_zpow (by fun_prop), meromorphicOrderAt_id_sub_const,
      meromorphicOrderAt_zetaEntireCompletion_eq_zetaZeroMult] at hmord
    have hcast : -(zetaZeroMult ρ : ℤ) + (zetaZeroMult (conj ρ) : ℤ) = 0 := by
      rw [mul_one, ← WithTop.coe_add] at hmord
      exact WithTop.coe_injective hmord
    omega
  · have h0 : zetaZeroMult ρ = 0 := by
      by_contra hne
      exact hρ (zetaZeroMult_pos_iff.mp (Nat.pos_of_ne_zero hne))
    omega

/-- Complex conjugation preserves zero multiplicities: `m(conj ρ) = m(ρ)`. -/
theorem zetaZeroMult_conj (ρ : ℂ) : zetaZeroMult (conj ρ) = zetaZeroMult ρ :=
  le_antisymm (by simpa using zetaZeroMult_conj_le (conj ρ)) (zetaZeroMult_conj_le ρ)

/-- For every `p > 1`, `∑' ρ, m(ρ) * ‖ρ‖ ^ (-p)` is summable over `zetaZeroSupport`. -/
theorem summable_zetaZeroMult_div_norm_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : zetaZeroSupport ↦ (zetaZeroMult ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p)) := by
  have h := orderLE_zetaEntireCompletion.summable_divisor_mul_norm_rpow
    TauCeti.LFunctions.differentiable_zetaEntireCompletion hp
  refine h.congr fun ρ ↦ ?_
  rw [divisor_zetaEntireCompletion_eq_natCast]
  norm_cast

/-- The inverse-square zero sum `∑' ρ, m(ρ) / ‖ρ‖ ^ 2` converges. -/
theorem summable_zetaZeroMult_div_norm_sq :
    Summable (fun ρ : zetaZeroSupport ↦ (zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  have h := summable_zetaZeroMult_div_norm_rpow (p := 2) (by norm_num)
  refine h.congr fun ρ ↦ ?_
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_eq_mul_inv]

/-- `zetaZeroSupport` is countable. -/
theorem countable_zetaZeroSupport : zetaZeroSupport.Countable := by
  have hcov : zetaZeroSupport ⊆ ⋃ n : ℕ, {z : ℂ | z ∈ zetaZeroSupport ∧ ‖z‖ ≤ (n : ℝ)} := by
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    exact Set.mem_iUnion.mpr ⟨n, hz, hn⟩
  refine (Set.countable_iUnion fun n ↦ ?_).mono hcov
  have hfin := MeromorphicOn.divisor_norm_sublevel_finite
    TauCeti.LFunctions.zetaEntireCompletion (n : ℝ)
  have himg := hfin.image (Subtype.val : zetaZeroSupport → ℂ)
  refine himg.countable.mono ?_
  rintro z ⟨hz, hzn⟩
  exact ⟨⟨z, hz⟩, hzn, rfl⟩

/-! ### Blaschke–Borel–Carathéodory second-derivative identity -/

private lemma norm_blaschkeFactor_eq_one {R : ℝ} (hR : 0 < R) {ρ ζ : ℂ}
    (hρ : ‖ρ‖ < R) (hζ : ‖ζ‖ = R) :
    ‖((R : ℂ) * (ζ - ρ)) / ((R : ℂ) ^ 2 - conj ρ * ζ)‖ = 1 := by
  have hne : ζ - ρ ≠ 0 := by
    intro h
    have h1 : ζ = ρ := sub_eq_zero.mp h
    rw [h1] at hζ
    linarith
  have hR2 : (R : ℂ) ^ 2 = conj ζ * ζ := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    push_cast; rfl
  have hden : (R : ℂ) ^ 2 - conj ρ * ζ = conj (ζ - ρ) * ζ := by
    rw [hR2, map_sub]
    ring
  rw [hden, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    Complex.norm_conj, hζ]
  field_simp [hR.ne', norm_ne_zero_iff.mpr hne]

private lemma exists_good_radius (R₀ : ℝ) :
    ∃ R ∈ Ioo R₀ (R₀ + 1),
      ∀ ζ ∈ sphere (0 : ℂ) R, TauCeti.LFunctions.zetaEntireCompletion ζ ≠ 0 := by
  have hfin := MeromorphicOn.divisor_norm_sublevel_finite
    TauCeti.LFunctions.zetaEntireCompletion (R₀ + 1)
  have hA : ((fun ρ : zetaZeroSupport ↦ ‖(ρ : ℂ)‖) ''
      {ρ : zetaZeroSupport | ‖(ρ : ℂ)‖ ≤ R₀ + 1}).Finite := hfin.image _
  have hinf : (Ioo R₀ (R₀ + 1)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨R, hR, hRnot⟩ := (hinf.sdiff hA).nonempty
  refine ⟨R, hR, fun ζ hζ hzero ↦ hRnot ?_⟩
  have hζR : ‖ζ‖ = R := by simpa [mem_sphere_iff_norm] using hζ
  exact ⟨⟨ζ, mem_zetaZeroSupport_iff.mpr hzero⟩, by simp [hζR, hR.2.le], hζR⟩

private lemma blaschke_second_deriv_bound {w : ℂ}
    (hw : TauCeti.LFunctions.zetaEntireCompletion w ≠ 0)
    {R C : ℝ} (hR : max (4 * ‖w‖ + 4) 2 < R) (hC : 1 ≤ C)
    (hgood : ∀ ζ ∈ sphere (0 : ℂ) R, TauCeti.LFunctions.zetaEntireCompletion ζ ≠ 0)
    (hgrowth : ∀ ζ ∈ sphere (0 : ℂ) R,
      ‖TauCeti.LFunctions.zetaEntireCompletion ζ‖ ≤ C * Real.exp (R ^ (3 / 2 : ℝ))) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ ∈ zetaZeroSupport ∧ ‖ρ‖ < R) ∧
      (∀ ρ : zetaZeroSupport, ‖(ρ : ℂ)‖ < R → (ρ : ℂ) ∈ S) ∧
      ‖deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) w +
          ∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) / (w - ρ) ^ 2‖ ≤
        (4 / R ^ 2) * (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ)) +
          64 * (Real.log C + R ^ (3 / 2 : ℝ) + 1) / R ^ 2 := by
  classical
  have hRpos : 0 < R := by
    have : (2 : ℝ) < R := (le_max_right _ _).trans_lt hR
    linarith
  have hwR4 : ‖w‖ < R / 4 := by
    have : 4 * ‖w‖ + 4 < R := (le_max_left _ _).trans_lt hR
    linarith
  have hfin_ball : (ball (0 : ℂ) R ∩ zetaZeroSupport).Finite :=
    MeromorphicOn.divisor_finite_inter_support (f := TauCeti.LFunctions.zetaEntireCompletion)
      isBounded_ball (Set.subset_univ _)
  set S : Finset ℂ := hfin_ball.toFinset with hS_def
  have hmemS : ∀ ρ : ℂ, ρ ∈ S ↔ ‖ρ‖ < R ∧ ρ ∈ zetaZeroSupport := by
    intro ρ
    simp [hS_def, Metric.mem_ball, dist_zero_right]
  have hfin_out : ({z : ℂ | z ∈ zetaZeroSupport ∧ R < ‖z‖ ∧ ‖z‖ ≤ R + 1}).Finite := by
    refine (MeromorphicOn.divisor_finite_inter_support
      (f := TauCeti.LFunctions.zetaEntireCompletion)
      (R := closedBall (0 : ℂ) (R + 1)) isBounded_closedBall (Set.subset_univ _)).subset ?_
    rintro z ⟨hz, _, hle⟩
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hz⟩
  set T : Finset ℂ := hfin_out.toFinset
  set r_out : ℝ := if hT : T.Nonempty then T.inf' hT (fun z ↦ ‖z‖) else R + 1
  have hr_out_gt : R < r_out := by
    dsimp [r_out]
    split_ifs with hT
    · rw [Finset.lt_inf'_iff]
      intro z hz
      have hz' : z ∈ zetaZeroSupport ∧ R < ‖z‖ ∧ ‖z‖ ≤ R + 1 := by
        simpa [T] using hz
      exact hz'.2.1
    · linarith
  have hr_out_le : r_out ≤ R + 1 := by
    dsimp [r_out]
    split_ifs with hT
    · obtain ⟨z, hz⟩ := hT
      have hz' : z ∈ zetaZeroSupport ∧ R < ‖z‖ ∧ ‖z‖ ≤ R + 1 := by
        simpa [T] using hz
      exact (Finset.inf'_le (fun z ↦ ‖z‖) hz).trans hz'.2.2
    · exact le_rfl
  set r_pole : ℝ := if hS : S.Nonempty then S.inf' hS (fun ρ ↦ R ^ 2 / ‖ρ‖) else R + 1
  have hr_pole_gt : R < r_pole := by
    dsimp [r_pole]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      intro ρ hρ
      obtain ⟨hρR, hρz⟩ := (hmemS ρ).mp hρ
      have hρ0 : ρ ≠ 0 := by
        intro h0
        have := mem_zetaZeroSupport_iff.mp hρz
        rw [h0] at this
        simp at this
      have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
      rw [lt_div_iff₀ hρpos]
      nlinarith
    · linarith
  set R₁ : ℝ := min ((R + r_out) / 2) ((R + r_pole) / 2)
  have hRR₁ : R < R₁ := lt_min (by linarith) (by linarith)
  have hR₁_pos : 0 < R₁ := hRpos.trans hRR₁
  have hR₁_out : R₁ < r_out := (min_le_left _ _).trans_lt (by linarith)
  have hR₁_pole : R₁ < r_pole := (min_le_right _ _).trans_lt (by linarith)
  have hden_ne : ∀ ρ ∈ S, ∀ z ∈ ball (0 : ℂ) R₁, (R : ℂ) ^ 2 - conj ρ * z ≠ 0 := by
    intro ρ hρ z hz h0
    have hmul : conj ρ * z = (R : ℂ) ^ 2 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm hmul
    rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hRpos] at hnorm
    have hzR₁ : ‖z‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hρ0 : 0 < ‖ρ‖ := by
      refine norm_pos_iff.mpr fun h ↦ ?_
      have := mem_zetaZeroSupport_iff.mp ((hmemS ρ).mp hρ).2
      rw [h] at this; simp at this
    have hle : r_pole ≤ R ^ 2 / ‖ρ‖ := by
      dsimp [r_pole]
      split_ifs with hS
      · exact Finset.inf'_le (fun x ↦ R ^ 2 / ‖x‖) hρ
      · exact absurd ⟨ρ, hρ⟩ hS
    have hR₁_lt : R₁ < R ^ 2 / ‖ρ‖ := hR₁_pole.trans_le hle
    have : ‖ρ‖ * ‖z‖ < R ^ 2 := by
      have h1 : ‖ρ‖ * ‖z‖ < ‖ρ‖ * R₁ := mul_lt_mul_of_pos_left hzR₁ hρ0
      have h2 : ‖ρ‖ * R₁ < R ^ 2 := by
        rwa [lt_div_iff₀ hρ0, mul_comm] at hR₁_lt
      exact h1.trans h2
    linarith
  set b : ℂ → ℂ → ℂ := fun ρ z ↦ ((R : ℂ) * (z - ρ)) / ((R : ℂ) ^ 2 - conj ρ * z)
  set B : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (b ρ z) ^ zetaZeroMult ρ
  have hb_ana : ∀ ρ ∈ S, AnalyticOnNhd ℂ (b ρ) (ball 0 R₁) := by
    intro ρ hρ z hz
    have hnum : AnalyticAt ℂ (fun x : ℂ ↦ (R : ℂ) * (x - ρ)) z := by fun_prop
    have hden : AnalyticAt ℂ (fun x : ℂ ↦ (R : ℂ) ^ 2 - conj ρ * x) z := by fun_prop
    exact hnum.div hden (hden_ne ρ hρ z hz)
  have hB_ana : AnalyticOnNhd ℂ B (ball 0 R₁) := by
    intro z hz
    exact Finset.analyticAt_fun_prod S fun ρ hρ ↦ (hb_ana ρ hρ z hz).pow _
  have hB_ord : ∀ z ∈ ball (0 : ℂ) R₁,
      meromorphicOrderAt B z =
        meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion z := by
    intro z hz
    have hprod_ord : meromorphicOrderAt B z =
        ∑ ρ ∈ S, meromorphicOrderAt (fun x ↦ (b ρ x) ^ zetaZeroMult ρ) z :=
      meromorphicOrderAt_fun_prod (s := S) (f := fun ρ x ↦ (b ρ x) ^ zetaZeroMult ρ) (x := z)
        fun ρ hρ ↦ ((hb_ana ρ hρ z hz).pow _).meromorphicAt
    have hterm : ∀ ρ ∈ S, meromorphicOrderAt (fun x ↦ (b ρ x) ^ zetaZeroMult ρ) z =
        if z = ρ then ((zetaZeroMult ρ : ℕ) : WithTop ℤ) else 0 := by
      intro ρ hρ
      have hfactor : b ρ = (fun x : ℂ ↦ x - ρ) *
          (fun x : ℂ ↦ (R : ℂ) / ((R : ℂ) ^ 2 - conj ρ * x)) := by
        funext x; dsimp [b]; ring
      have hg_ana : AnalyticAt ℂ (fun x : ℂ ↦ (R : ℂ) / ((R : ℂ) ^ 2 - conj ρ * x)) z :=
        analyticAt_const.div (by fun_prop) (hden_ne ρ hρ z hz)
      have hg_ne : (R : ℂ) / ((R : ℂ) ^ 2 - conj ρ * z) ≠ 0 :=
        div_ne_zero (Complex.ofReal_ne_zero.mpr hRpos.ne') (hden_ne ρ hρ z hz)
      have hb_ord : meromorphicOrderAt (b ρ) z = if z = ρ then 1 else 0 := by
        rw [hfactor, meromorphicOrderAt_mul (by fun_prop) hg_ana.meromorphicAt,
          hg_ana.meromorphicOrderAt_eq, hg_ana.analyticOrderAt_eq_zero.mpr hg_ne]
        simp only [ENat.map_zero, Nat.cast_zero, WithTop.coe_zero, add_zero]
        split_ifs with hzr
        · subst hzr; exact meromorphicOrderAt_id_sub_const (𝕜 := ℂ)
        · have hsub_ana : AnalyticAt ℂ (fun x : ℂ ↦ x - ρ) z := by fun_prop
          rw [hsub_ana.meromorphicOrderAt_eq,
            hsub_ana.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hzr)]
          simp [ENat.map_zero]
      rw [show (fun x ↦ (b ρ x) ^ zetaZeroMult ρ) = (b ρ) ^ zetaZeroMult ρ from rfl,
        meromorphicOrderAt_pow (hb_ana ρ hρ z hz).meromorphicAt, hb_ord]
      split_ifs <;> simp
    rw [hprod_ord, Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq S z (fun ρ ↦ ((zetaZeroMult ρ : ℕ) : WithTop ℤ))]
    rw [meromorphicOrderAt_zetaEntireCompletion_eq_zetaZeroMult]
    split_ifs with hzS
    · rfl
    · have hz_ne : TauCeti.LFunctions.zetaEntireCompletion z ≠ 0 := by
        intro hzero
        have hz_supp : z ∈ zetaZeroSupport := mem_zetaZeroSupport_iff.mpr hzero
        have hzR₁ : ‖z‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hz
        rcases lt_trichotomy ‖z‖ R with hlt | heq | hgt
        · exact hzS ((hmemS z).mpr ⟨hlt, hz_supp⟩)
        · exact hgood z (by simpa [Metric.mem_sphere, dist_zero_right] using heq) hzero
        · have hz_le : ‖z‖ ≤ R + 1 := hzR₁.le.trans (hR₁_out.le.trans hr_out_le)
          have hzT : z ∈ T := by simpa [T] using ⟨hz_supp, hgt, hz_le⟩
          have hr_le : r_out ≤ ‖z‖ := by
            dsimp [r_out]
            split_ifs with hT
            · exact Finset.inf'_le (fun x ↦ ‖x‖) hzT
            · exact absurd ⟨z, hzT⟩ hT
          linarith
      have h0 : zetaZeroMult z = 0 := by
        by_contra hne
        exact hz_ne (zetaZeroMult_pos_iff.mp (Nat.pos_of_ne_zero hne))
      simp [h0]
  have hdiv_eq : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion (ball 0 R₁) =
      MeromorphicOn.divisor B (ball 0 R₁) := by
    ext z
    by_cases hz : z ∈ ball (0 : ℂ) R₁
    · rw [(analyticOnNhd_zetaEntireCompletion.mono (Set.subset_univ _)).meromorphicOn.divisor_apply
        hz, hB_ana.meromorphicOn.divisor_apply hz, hB_ord z hz]
    · simp [hz]
  have hB0 : B 0 ≠ 0 := by
    change (∏ ρ ∈ S, (b ρ 0) ^ zetaZeroMult ρ) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro ρ hρ
    refine pow_ne_zero _ ?_
    dsimp [b]
    have hρ0 : ρ ≠ 0 := by
      intro h0
      have := mem_zetaZeroSupport_iff.mp ((hmemS ρ).mp hρ).2
      rw [h0] at this; simp at this
    refine div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hRpos.ne')
      (by simpa using hρ0)) ?_
    simpa using pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hRpos.ne')
  obtain ⟨L, hL_diff, hL_eq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    ((convex_ball (0 : ℂ) R₁).isSimplyConnected (Metric.nonempty_ball.mpr hR₁_pos))
    isOpen_ball (analyticOnNhd_zetaEntireCompletion.mono (Set.subset_univ _)) hB_ana
    ⟨0, Metric.mem_ball_self hR₁_pos, by simp⟩ ⟨0, Metric.mem_ball_self hR₁_pos, hB0⟩ hdiv_eq
  have hB_sphere : ∀ ζ ∈ sphere (0 : ℂ) R, ‖B ζ‖ = 1 := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    dsimp [B]
    rw [norm_prod]
    refine Finset.prod_eq_one fun ρ hρ ↦ ?_
    rw [norm_pow, norm_blaschkeFactor_eq_one hRpos ((hmemS ρ).mp hρ).1 hζR, one_pow]
  have hB0_le : ‖B 0‖ ≤ 1 := by
    dsimp [B]
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun ρ hρ ↦ ?_
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    dsimp [b]
    simp only [zero_sub, mul_zero, sub_zero, norm_div, norm_mul, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
    have hρR : ‖ρ‖ < R := ((hmemS ρ).mp hρ).1
    rw [div_le_one (by positivity)]
    nlinarith
  have hL0_re : 0 ≤ (L 0).re := by
    have h0eq := hL_eq (Metric.mem_ball_self hR₁_pos)
    have hnorm := congrArg norm h0eq
    rw [TauCeti.LFunctions.zetaEntireCompletion_zero, norm_one, norm_mul, Complex.norm_exp] at hnorm
    have hexp_ge : 1 ≤ Real.exp (L 0).re := by
      have hpos : 0 < ‖B 0‖ := norm_pos_iff.mpr hB0
      nlinarith [Real.exp_pos (L 0).re]
    exact Real.one_le_exp_iff.mp hexp_ge
  have hcl_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) R₁ :=
    Metric.closedBall_subset_ball hRR₁
  have hL_re_le : ∀ z ∈ ball (0 : ℂ) R, (L z).re ≤ Real.log C + R ^ (3 / 2 : ℝ) := by
    intro z hz
    have hexp_diff : DiffContOnCl ℂ (fun x ↦ Complex.exp (L x)) (ball 0 R) := by
      have hd : DifferentiableOn ℂ (fun x ↦ Complex.exp (L x)) (ball 0 R₁) :=
        fun x hx ↦ (hL_diff x hx).cexp
      refine ⟨hd.mono (Metric.ball_subset_ball hRR₁.le), ?_⟩
      rw [closure_ball (0 : ℂ) hRpos.ne']
      exact hd.continuousOn.mono hcl_sub
    have hbd_fr : ∀ ζ ∈ frontier (ball (0 : ℂ) R),
        ‖Complex.exp (L ζ)‖ ≤ C * Real.exp (R ^ (3 / 2 : ℝ)) := by
      intro ζ hζ
      have hζs : ζ ∈ sphere (0 : ℂ) R := Metric.frontier_ball_subset_sphere hζ
      have hζball : ζ ∈ ball (0 : ℂ) R₁ := hcl_sub (Metric.sphere_subset_closedBall hζs)
      have heq := congrArg norm (hL_eq hζball)
      rw [norm_mul, hB_sphere ζ hζs, one_mul] at heq
      rw [← heq]
      exact hgrowth ζ hζs
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hexp_diff
      hbd_fr (subset_closure hz)
    rw [Complex.norm_exp] at hmax
    have hCpos : 0 < C := by linarith
    have hlog : Real.log (C * Real.exp (R ^ (3 / 2 : ℝ))) = Real.log C + R ^ (3 / 2 : ℝ) := by
      rw [Real.log_mul hCpos.ne' (Real.exp_ne_zero _), Real.log_exp]
    rw [← hlog]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hmax
  set M : ℝ := Real.log C + R ^ (3 / 2 : ℝ) + 1
  have hMpos : 0 < M := by
    have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
    dsimp [M]; positivity
  set f : ℂ → ℂ := fun z ↦ L z - L 0
  have hf_diff : DifferentiableOn ℂ f (ball 0 R₁) := hL_diff.sub_const (L 0)
  have hf_re : Set.MapsTo f (ball (0 : ℂ) R) {z : ℂ | z.re ≤ M} := by
    intro z hz
    change (f z).re ≤ M
    simp only [f, sub_re]
    linarith [hL_re_le z hz]
  have hf_half : ∀ z ∈ closedBall (0 : ℂ) (R / 2), ‖f z‖ ≤ 2 * M := by
    intro z hz
    have hzR2 : ‖z‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzball : z ∈ ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hbc := Complex.borelCaratheodory_zero hMpos
      (hf_diff.mono (Metric.ball_subset_ball hRR₁.le)) hf_re hRpos hzball (by simp [f])
    refine hbc.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hiter_bd : ‖deriv (deriv L) w‖ ≤ 64 * M / R ^ 2 := by
    have hsub_ball : closedBall w (R / 4) ⊆ closedBall (0 : ℂ) (R / 2) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have := norm_add_le (z - w) w
      rw [sub_add_cancel] at this
      linarith
    have hf_cl : DiffContOnCl ℂ f (ball w (R / 4)) := by
      refine ⟨hf_diff.mono (Metric.ball_subset_closedBall.trans (hsub_ball.trans
        ((Metric.closedBall_subset_closedBall (by linarith : R / 2 ≤ R)).trans hcl_sub))), ?_⟩
      rw [closure_ball w (by positivity)]
      exact hf_diff.continuousOn.mono (hsub_ball.trans
        ((Metric.closedBall_subset_closedBall (by linarith : R / 2 ≤ R)).trans hcl_sub))
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      (by positivity : 0 < R / 4) hf_cl (C := 2 * M)
      fun z hz ↦ hf_half z (hsub_ball (Metric.sphere_subset_closedBall hz))
    have hderiv_eq : iteratedDeriv 2 f w = deriv (deriv L) w := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hopen : ball (0 : ℂ) R₁ ∈ 𝓝 w :=
        isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith)
      have hev : deriv f =ᶠ[𝓝 w] deriv L := by
        filter_upwards [hopen] with z hz
        have hdL : DifferentiableAt ℂ L z := hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)
        exact (hdL.hasDerivAt.sub_const (L 0)).deriv
      exact hev.deriv_eq
    rw [hderiv_eq] at hcauchy
    refine hcauchy.trans (le_of_eq ?_)
    have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hfac]
    field_simp [hRpos.ne']
    ring
  -- Now relate `deriv (logDeriv ξ) w` to `deriv (logDeriv B) w + deriv (deriv L) w`.
  have hw_ball : w ∈ ball (0 : ℂ) R₁ := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hBw : B w ≠ 0 := by
    intro h0
    apply hw
    rw [hL_eq hw_ball]
    dsimp only
    rw [h0, zero_mul]
  have hlogDeriv_ev : logDeriv TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 w]
      fun z ↦ (∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) *
        ((z - ρ)⁻¹ + conj ρ / ((R : ℂ) ^ 2 - conj ρ * z))) + deriv L z := by
    have hopen1 : ball (0 : ℂ) R₁ ∈ 𝓝 w := isOpen_ball.mem_nhds hw_ball
    have hopen2 : ∀ᶠ z in 𝓝 w, B z ≠ 0 :=
      ((hB_ana w hw_ball).continuousAt.eventually_ne hBw)
    filter_upwards [hopen1, hopen2] with z hz hBz
    have hxi_ev : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 z]
        fun x ↦ B x * Complex.exp (L x) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx using hL_eq hx
    have hld_eq : logDeriv TauCeti.LFunctions.zetaEntireCompletion z =
        logDeriv (fun x ↦ B x * Complex.exp (L x)) z := by
      rw [logDeriv_apply, logDeriv_apply, hxi_ev.deriv_eq, hxi_ev.eq_of_nhds]
    have hdL : DifferentiableAt ℂ L z := hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hld_mul := logDeriv_fun_mul (f := B) (g := fun x ↦ Complex.exp (L x)) z hBz
      (Complex.exp_ne_zero (L z)) (hB_ana z hz).differentiableAt hdL.cexp
    have hld_exp : logDeriv (fun x ↦ Complex.exp (L x)) z = deriv L z := by
      rw [logDeriv_apply, (hdL.hasDerivAt.cexp).deriv,
        mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have hld_B : logDeriv B z = ∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) *
        ((z - ρ)⁻¹ + conj ρ / ((R : ℂ) ^ 2 - conj ρ * z)) := by
      have hne_fac : ∀ ρ ∈ S, (b ρ z) ^ zetaZeroMult ρ ≠ 0 := by
        intro ρ hρ
        exact (Finset.prod_ne_zero_iff.mp hBz) ρ hρ
      have hld_prod := logDeriv_fun_prod (s := S) (f := fun ρ x ↦ (b ρ x) ^ zetaZeroMult ρ) (x := z)
        hne_fac (fun ρ hρ ↦ ((hb_ana ρ hρ z hz).pow _).differentiableAt)
      rw [show B = fun x ↦ ∏ ρ ∈ S, (b ρ x) ^ zetaZeroMult ρ from rfl, hld_prod]
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have hbz_ne : b ρ z ≠ 0 := by
        intro h0
        have h1 := hne_fac ρ hρ
        have hpos : 0 < zetaZeroMult ρ := zetaZeroMult_pos_iff.mpr
          (mem_zetaZeroSupport_iff.mp ((hmemS ρ).mp hρ).2)
        rw [h0, zero_pow hpos.ne'] at h1
        exact h1 rfl
      have hzr : z - ρ ≠ 0 := by
        intro h0
        apply hbz_ne
        simp [b, h0]
      have hdenz : (R : ℂ) ^ 2 - conj ρ * z ≠ 0 := hden_ne ρ hρ z hz
      rw [logDeriv_fun_pow (hb_ana ρ hρ z hz).differentiableAt]
      congr 1
      have hnum : HasDerivAt (fun x : ℂ ↦ (R : ℂ) * (x - ρ)) (R : ℂ) z := by
        simpa using ((hasDerivAt_id' z).sub_const ρ).const_mul (R : ℂ)
      have hden : HasDerivAt (fun x : ℂ ↦ (R : ℂ) ^ 2 - conj ρ * x) (-conj ρ) z :=
        (((hasDerivAt_id' z).const_mul (conj ρ)).const_sub ((R : ℂ) ^ 2)).congr_deriv (by ring)
      have hdb : HasDerivAt (b ρ)
          (((R : ℂ) * ((R : ℂ) ^ 2 - conj ρ * z) - (R : ℂ) * (z - ρ) * (-conj ρ)) /
            ((R : ℂ) ^ 2 - conj ρ * z) ^ 2) z := hnum.div hden hdenz
      rw [logDeriv_apply, hdb.deriv]
      dsimp [b]
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
      field_simp [hRc, hzr, hdenz]
      ring
    rw [hld_eq, hld_mul, hld_exp, hld_B]
  have hderiv_rhs : HasDerivAt (fun z ↦ (∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) *
        ((z - ρ)⁻¹ + conj ρ / ((R : ℂ) ^ 2 - conj ρ * z))) + deriv L z)
      ((∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) *
        (-((w - ρ) ^ 2)⁻¹ + (conj ρ) ^ 2 / ((R : ℂ) ^ 2 - conj ρ * w) ^ 2)) +
        deriv (deriv L) w) w := by
    have hsum_d : HasDerivAt (fun z ↦ ∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) *
          ((z - ρ)⁻¹ + conj ρ / ((R : ℂ) ^ 2 - conj ρ * z)))
        (∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) *
          (-((w - ρ) ^ 2)⁻¹ + (conj ρ) ^ 2 / ((R : ℂ) ^ 2 - conj ρ * w) ^ 2)) w := by
      refine HasDerivAt.fun_sum fun ρ hρ ↦ ?_
      have hwr : w - ρ ≠ 0 := by
        intro h0
        have h1 : w = ρ := sub_eq_zero.mp h0
        rw [h1] at hw
        exact hw (mem_zetaZeroSupport_iff.mp ((hmemS ρ).mp hρ).2)
      have hdenw : (R : ℂ) ^ 2 - conj ρ * w ≠ 0 := hden_ne ρ hρ w hw_ball
      have h1 : HasDerivAt (fun z : ℂ ↦ (z - ρ)⁻¹) (-((w - ρ) ^ 2)⁻¹) w := by
        have h := ((hasDerivAt_id' w).sub_const ρ).inv hwr
        exact h.congr_deriv (by ring)
      have h2 : HasDerivAt (fun z : ℂ ↦ conj ρ / ((R : ℂ) ^ 2 - conj ρ * z))
          ((conj ρ) ^ 2 / ((R : ℂ) ^ 2 - conj ρ * w) ^ 2) w := by
        have hden : HasDerivAt (fun z : ℂ ↦ (R : ℂ) ^ 2 - conj ρ * z) (-conj ρ) w :=
          (((hasDerivAt_id' w).const_mul (conj ρ)).const_sub ((R : ℂ) ^ 2)).congr_deriv (by ring)
        have h := (hasDerivAt_const w (conj ρ)).div hden hdenw
        refine h.congr_deriv ?_
        ring
      exact (h1.add h2).const_mul _
    have hd2L : HasDerivAt (deriv L) (deriv (deriv L) w) w :=
      ((hL_diff.analyticOnNhd isOpen_ball w hw_ball).deriv.differentiableAt).hasDerivAt
    exact hsum_d.add hd2L
  have hderiv_xi : deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) w =
      (∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) *
        (-((w - ρ) ^ 2)⁻¹ + (conj ρ) ^ 2 / ((R : ℂ) ^ 2 - conj ρ * w) ^ 2)) +
        deriv (deriv L) w := by
    rw [hlogDeriv_ev.deriv_eq, hderiv_rhs.deriv]
  refine ⟨S, fun ρ hρ ↦ ⟨((hmemS ρ).mp hρ).2, ((hmemS ρ).mp hρ).1⟩,
    fun ρ hρ ↦ (hmemS ρ).mpr ⟨hρ, ρ.2⟩, ?_⟩
  have hcancel : deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) w +
      ∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) / (w - ρ) ^ 2 =
      (∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) *
        ((conj ρ) ^ 2 / ((R : ℂ) ^ 2 - conj ρ * w) ^ 2)) + deriv (deriv L) w := by
    rw [hderiv_xi, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    ring
  rw [hcancel]
  have hsum_bd : ‖∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) *
        ((conj ρ) ^ 2 / ((R : ℂ) ^ 2 - conj ρ * w) ^ 2)‖ ≤
      (4 / R ^ 2) * ∑ ρ ∈ S, (zetaZeroMult ρ : ℝ) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    have hρR : ‖ρ‖ < R := ((hmemS ρ).mp hρ).1
    have hden_ge : R ^ 2 / 2 ≤ ‖(R : ℂ) ^ 2 - conj ρ * w‖ := by
      have htri := norm_sub_norm_le ((R : ℂ) ^ 2) (conj ρ * w)
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos,
        norm_mul, Complex.norm_conj] at htri
      have hprod : ‖ρ‖ * ‖w‖ ≤ R * (R / 4) := by
        exact mul_le_mul hρR.le hwR4.le (norm_nonneg w) hRpos.le
      nlinarith
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_pow, Complex.norm_conj, norm_pow]
    have hterm_le : ‖ρ‖ ^ 2 / ‖(R : ℂ) ^ 2 - conj ρ * w‖ ^ 2 ≤ 4 / R ^ 2 := by
      have hnum : ‖ρ‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg ρ]) hρR.le
      have hden2 : (R ^ 2 / 2) ^ 2 ≤ ‖(R : ℂ) ^ 2 - conj ρ * w‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ((R : ℂ) ^ 2 - conj ρ * w), sq_nonneg R]) hden_ge
      calc ‖ρ‖ ^ 2 / ‖(R : ℂ) ^ 2 - conj ρ * w‖ ^ 2
          ≤ R ^ 2 / (R ^ 2 / 2) ^ 2 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden2
        _ = 4 / R ^ 2 := by field_simp [hRpos.ne']; ring
    calc (zetaZeroMult ρ : ℝ) * (‖ρ‖ ^ 2 / ‖(R : ℂ) ^ 2 - conj ρ * w‖ ^ 2)
        ≤ (zetaZeroMult ρ : ℝ) * (4 / R ^ 2) := by gcongr
      _ = 4 / R ^ 2 * (zetaZeroMult ρ : ℝ) := by ring
  exact (norm_add_le _ _).trans (_root_.add_le_add hsum_bd hiter_bd)

/-- For any `w : ℂ`, the inverse-square zero sum `∑' ρ, m(ρ) / (w - ρ)²` is summable. -/
theorem summable_zetaZeroMult_div_sub_sq {w : ℂ} :
    Summable (fun ρ : zetaZeroSupport ↦ (zetaZeroMult ρ : ℂ) / (w - (ρ : ℂ)) ^ 2) := by
  refine Summable.of_norm ?_
  have hbase := (summable_zetaZeroMult_div_norm_sq).mul_left (4 : ℝ)
  refine Summable.of_norm_bounded_eventually (g := fun ρ : zetaZeroSupport ↦
      4 * ((zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) hbase ?_
  have hfin := MeromorphicOn.divisor_norm_sublevel_finite
    TauCeti.LFunctions.zetaEntireCompletion (2 * ‖w‖)
  filter_upwards [hfin.eventually_cofinite_notMem] with ρ hρ
  have hgt : 2 * ‖w‖ < ‖(ρ : ℂ)‖ := lt_of_not_ge hρ
  have hsub : ‖(ρ : ℂ)‖ / 2 ≤ ‖w - (ρ : ℂ)‖ := by
    have h := norm_sub_norm_le (ρ : ℂ) w
    rw [norm_sub_rev] at h
    linarith
  have hρpos : 0 < ‖(ρ : ℂ)‖ := by linarith [norm_nonneg w]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_div, Complex.norm_natCast, norm_pow]
  have hsq : (‖(ρ : ℂ)‖ / 2) ^ 2 ≤ ‖w - (ρ : ℂ)‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (w - (ρ : ℂ))]) hsub
  calc (zetaZeroMult ρ : ℝ) / ‖w - (ρ : ℂ)‖ ^ 2
      ≤ (zetaZeroMult ρ : ℝ) / (‖(ρ : ℂ)‖ / 2) ^ 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hsq
    _ = 4 * ((zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by field_simp [hρpos.ne']; ring

/-- Exact derivative of `logDeriv zetaEntireCompletion`: away from the zeros of `ξ`,
$$(\xi'/\xi)'(w) = -\sum_{\rho} \frac{m(\rho)}{(w - \rho)^2}.$$ -/
theorem deriv_logDeriv_zetaEntireCompletion_eq {w : ℂ}
    (hw : TauCeti.LFunctions.zetaEntireCompletion w ≠ 0) :
    deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) w =
      -∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (w - (ρ : ℂ)) ^ 2 := by
  classical
  rw [eq_neg_iff_add_eq_zero]
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hsum := summable_zetaZeroMult_div_sub_sq (w := w)
  obtain ⟨F₀, hF₀⟩ := (Metric.tendsto_atTop.mp hsum.hasSum) (ε / 3) (by linarith)
  set R_F : ℝ := if h : F₀.Nonempty then F₀.sup' h (fun ρ ↦ ‖(ρ : ℂ)‖) + 1 else 1
  obtain ⟨C_g, hC_g_pos, hgrowth_ev⟩ :=
    (orderLE_zetaEntireCompletion.isBigO (by norm_num : (1 : ℝ) < 3 / 2)).exists_pos
  obtain ⟨L_g, _, hL_g⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hgrowth_ev.bound
  obtain ⟨C_cnt, hC_cnt_pos, hcnt_ev⟩ :=
    orderLE_zetaEntireCompletion.eventually_sum_divisor_le
      TauCeti.LFunctions.differentiable_zetaEntireCompletion
      (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨L_cnt, hL_cnt⟩ := Filter.eventually_atTop.mp hcnt_ev
  set C : ℝ := max C_g 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hsqrt_tendsto : Tendsto (fun R : ℝ ↦
      (4 * C_cnt + 64 * (Real.log C + 1) + 64) / Real.sqrt R) atTop (𝓝 0) := by
    have hsq : Tendsto Real.sqrt atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
      exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)
    simpa using tendsto_const_nhds.div_atTop hsq
  obtain ⟨L_eps, hL_eps⟩ := (Metric.tendsto_atTop.mp hsqrt_tendsto) (ε / 3) (by linarith)
  set R₀ : ℝ := max (max (max (4 * ‖w‖ + 4) 2) (max R_F L_g)) (max L_cnt L_eps)
  obtain ⟨R, hR_mem, hgood⟩ := exists_good_radius R₀
  have hR_gt : max (4 * ‖w‖ + 4) 2 < R :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hR_mem.1
  have hRpos : 0 < R := by
    have : (2 : ℝ) < R := (le_max_right _ _).trans_lt hR_gt
    linarith
  have hR1 : 1 ≤ R := by
    have : (2 : ℝ) < R := (le_max_right _ _).trans_lt hR_gt
    linarith
  have hR_RF : R_F < R :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt hR_mem.1
  have hR_Lg : L_g ≤ R :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hR_mem.1.le)
  have hR_Lcnt : L_cnt ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_mem.1.le
  have hR_Leps : L_eps ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_mem.1.le
  have hgrowth : ∀ ζ ∈ sphere (0 : ℂ) R,
      ‖TauCeti.LFunctions.zetaEntireCompletion ζ‖ ≤ C * Real.exp (R ^ (3 / 2 : ℝ)) := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hb := hL_g (show ζ ∈ {x : ℂ | L_g ≤ ‖x‖} by simp [hζR, hR_Lg])
    change ‖TauCeti.LFunctions.zetaEntireCompletion ζ‖ ≤
      C_g * ‖Real.exp (‖ζ‖ ^ (3 / 2 : ℝ))‖ at hb
    simp only [Real.norm_eq_abs, Real.abs_exp, hζR] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  obtain ⟨S, hS_sub, hS_sup, hbd⟩ := blaschke_second_deriv_bound hw hR_gt hC1 hgood hgrowth
  set F : Finset zetaZeroSupport := S.attach.map
    ⟨fun x ↦ ⟨x.1, (hS_sub x.1 x.2).1⟩, fun a b h ↦
      Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hF_sup : F₀ ⊆ F := by
    intro ρ hρ
    have hρR : ‖(ρ : ℂ)‖ < R := by
      have hle : ‖(ρ : ℂ)‖ + 1 ≤ R_F := by
        dsimp [R_F]
        split_ifs with hF0
        · linarith [Finset.le_sup' (fun x : zetaZeroSupport ↦ ‖(x : ℂ)‖) hρ]
        · exact absurd ⟨ρ, hρ⟩ hF0
      linarith
    have hmem : (ρ : ℂ) ∈ S := hS_sup ρ hρR
    exact Finset.mem_map.mpr ⟨⟨(ρ : ℂ), hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hsum_eq : ∑ ρ ∈ F, (zetaZeroMult ρ : ℂ) / (w - (ρ : ℂ)) ^ 2 =
      ∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) / (w - ρ) ^ 2 := by
    rw [Finset.sum_map]
    exact Finset.sum_attach S (fun ρ ↦ (zetaZeroMult ρ : ℂ) / (w - ρ) ^ 2)
  have htail : ‖(∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) / (w - ρ) ^ 2) -
      ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (w - (ρ : ℂ)) ^ 2‖ < ε / 3 := by
    rw [← hsum_eq, ← dist_eq_norm]
    exact hF₀ F hF_sup
  have hcnt : (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ)) ≤ C_cnt * R ^ (3 / 2 : ℝ) := by
    have hF_count : (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ)) =
        ∑' ρ : {ρ : zetaZeroSupport | (ρ : ℂ) ∈ S},
          (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ.val : ℝ) := by
      let emb : {x // x ∈ S} ↪ {ρ : zetaZeroSupport | (ρ : ℂ) ∈ S} :=
        ⟨fun x ↦ ⟨⟨x.1, (hS_sub x.1 x.2).1⟩, x.2⟩,
          fun a b h ↦ Subtype.ext (congrArg (fun u : {ρ : zetaZeroSupport | (ρ : ℂ) ∈ S} ↦
            (u.1 : ℂ)) h)⟩
      set s_sub : Finset {ρ : zetaZeroSupport | (ρ : ℂ) ∈ S} := S.attach.map emb
      rw [tsum_eq_sum (s := s_sub) (fun x hx ↦ absurd (Finset.mem_map.mpr
        ⟨⟨(x.1 : ℂ), x.2⟩, Finset.mem_attach _ _, Subtype.ext (Subtype.ext rfl)⟩) hx)]
      rw [Finset.sum_map, ← Finset.sum_attach S fun ρ ↦ (zetaZeroMult ρ : ℝ)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (zetaZeroMult x.1 : ℝ) =
        (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ x.1 : ℝ)
      rw [divisor_zetaEntireCompletion_eq_natCast]
      norm_cast
    rw [hF_count]
    exact (analyticOnNhd_zetaEntireCompletion.tsum_divisor_subtype_le_sum_closedBall
      {ρ : zetaZeroSupport | (ρ : ℂ) ∈ S} fun ρ hρ ↦ (hS_sub ρ hρ).2.le).trans (hL_cnt R hR_Lcnt)
  have hR_32 : R ^ (3 / 2 : ℝ) / R ^ 2 = 1 / Real.sqrt R := by
    rw [show (3 / 2 : ℝ) = 2 - 1 / 2 by norm_num, Real.rpow_sub hRpos, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    field_simp [hRpos.ne', (Real.sqrt_pos.mpr hRpos).ne']
  have h1_le : 1 / R ^ 2 ≤ 1 / Real.sqrt R := by
    rw [_root_.one_div_le_one_div (by positivity) (Real.sqrt_pos.mpr hRpos)]
    have hsq : Real.sqrt R ≤ R := Real.sqrt_le_iff.mpr ⟨hRpos.le, by nlinarith⟩
    nlinarith
  have herr_le : (4 / R ^ 2) * (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ)) +
      64 * (Real.log C + R ^ (3 / 2 : ℝ) + 1) / R ^ 2 ≤
      (4 * C_cnt + 64 * (Real.log C + 1) + 64) / Real.sqrt R := by
    have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC1
    calc (4 / R ^ 2) * (∑ ρ ∈ S, (zetaZeroMult ρ : ℝ)) +
          64 * (Real.log C + R ^ (3 / 2 : ℝ) + 1) / R ^ 2
        ≤ (4 / R ^ 2) * (C_cnt * R ^ (3 / 2 : ℝ)) +
          64 * (Real.log C + R ^ (3 / 2 : ℝ) + 1) / R ^ 2 := by gcongr
      _ = (4 * C_cnt + 64) * (R ^ (3 / 2 : ℝ) / R ^ 2) +
          64 * (Real.log C + 1) * (1 / R ^ 2) := by ring
      _ ≤ (4 * C_cnt + 64) * (1 / Real.sqrt R) +
          64 * (Real.log C + 1) * (1 / Real.sqrt R) := by
          rw [hR_32]; gcongr
      _ = (4 * C_cnt + 64 * (Real.log C + 1) + 64) / Real.sqrt R := by ring
  have herr_lt : (4 * C_cnt + 64 * (Real.log C + 1) + 64) / Real.sqrt R < ε / 3 := by
    have h := hL_eps R hR_Leps
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have := Real.log_nonneg hC1; positivity)] at h
    exact h
  have htri : ‖deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) w +
        ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (w - (ρ : ℂ)) ^ 2‖ ≤
      ‖deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) w +
        ∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) / (w - ρ) ^ 2‖ +
      ‖(∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) / (w - ρ) ^ 2) -
        ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (w - (ρ : ℂ)) ^ 2‖ := by
    rw [show deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) w +
        ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (w - (ρ : ℂ)) ^ 2 =
      (deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) w +
        ∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) / (w - ρ) ^ 2) -
      ((∑ ρ ∈ S, (zetaZeroMult ρ : ℂ) / (w - ρ) ^ 2) -
        ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (w - (ρ : ℂ)) ^ 2) by ring]
    exact norm_sub_le _ _
  linarith

/-! ### Paired Hadamard partial fraction -/

private noncomputable def reflEquivZetaZeros : zetaZeroSupport ≃ zetaZeroSupport where
  toFun ρ := ⟨1 - (ρ : ℂ), by
    rw [mem_zetaZeroSupport_iff, TauCeti.LFunctions.zetaEntireCompletion_one_sub]
    exact mem_zetaZeroSupport_iff.mp ρ.2⟩
  invFun ρ := ⟨1 - (ρ : ℂ), by
    rw [mem_zetaZeroSupport_iff, TauCeti.LFunctions.zetaEntireCompletion_one_sub]
    exact mem_zetaZeroSupport_iff.mp ρ.2⟩
  left_inv ρ := Subtype.ext (by ring)
  right_inv ρ := Subtype.ext (by ring)

private lemma summable_paired_term {s : ℂ}
    (hs : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0) :
    Summable (fun ρ : zetaZeroSupport ↦
      (zetaZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)) := by
  refine Summable.of_norm ?_
  have hbase := (summable_zetaZeroMult_div_norm_sq).mul_left (4 * ‖2 * s - 1‖)
  refine Summable.of_norm_bounded_eventually (g := fun ρ : zetaZeroSupport ↦
      4 * ‖2 * s - 1‖ * ((zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) hbase ?_
  have hfin := MeromorphicOn.divisor_norm_sublevel_finite
    TauCeti.LFunctions.zetaEntireCompletion (2 * ‖s‖ + 2)
  filter_upwards [hfin.eventually_cofinite_notMem] with ρ hρ
  have hgt : 2 * ‖s‖ + 2 < ‖(ρ : ℂ)‖ := lt_of_not_ge hρ
  have hρpos : 0 < ‖(ρ : ℂ)‖ := by linarith [norm_nonneg s]
  have hsρ : s - (ρ : ℂ) ≠ 0 := by
    intro h0; apply hs
    rw [sub_eq_zero.mp h0]; exact mem_zetaZeroSupport_iff.mp ρ.2
  have hs1ρ : s - (1 - (ρ : ℂ)) ≠ 0 := by
    intro h0; apply hs
    rw [sub_eq_zero.mp h0, TauCeti.LFunctions.zetaEntireCompletion_one_sub]
    exact mem_zetaZeroSupport_iff.mp ρ.2
  have hid : (s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹ =
      (2 * s - 1) / ((s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))) := by
    field_simp [hsρ, hs1ρ]; ring
  have hd1 : ‖(ρ : ℂ)‖ / 2 ≤ ‖s - (ρ : ℂ)‖ := by
    have := norm_sub_norm_le (ρ : ℂ) s; rw [norm_sub_rev] at this; linarith
  have hd2 : ‖(ρ : ℂ)‖ / 2 ≤ ‖s - (1 - (ρ : ℂ))‖ := by
    have h1 : s - (1 - (ρ : ℂ)) = (ρ : ℂ) - (1 - s) := by ring
    rw [h1]
    have h2 := norm_sub_norm_le (ρ : ℂ) (1 - s)
    have h3 : ‖(1 : ℂ) - s‖ ≤ 1 + ‖s‖ := by simpa using norm_sub_le (1 : ℂ) s
    linarith
  rw [hid, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_natCast,
    norm_div, norm_mul]
  have hden : (‖(ρ : ℂ)‖ / 2) ^ 2 ≤ ‖s - (ρ : ℂ)‖ * ‖s - (1 - (ρ : ℂ))‖ := by
    nlinarith
  calc (zetaZeroMult ρ : ℝ) * (‖2 * s - 1‖ / (‖s - (ρ : ℂ)‖ * ‖s - (1 - (ρ : ℂ))‖))
      ≤ (zetaZeroMult ρ : ℝ) * (‖2 * s - 1‖ / (‖(ρ : ℂ)‖ / 2) ^ 2) := by gcongr
    _ = 4 * ‖2 * s - 1‖ * ((zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
        field_simp [hρpos.ne']; ring

private lemma hasDerivAt_paired_sum {z₀ : ℂ}
    (hz₀ : TauCeti.LFunctions.zetaEntireCompletion z₀ ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ (1 / 2 : ℂ) * ∑' ρ : zetaZeroSupport,
        (zetaZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹))
      (-∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (z₀ - (ρ : ℂ)) ^ 2) z₀ := by
  classical
  have hopenU : IsOpen {z : ℂ | TauCeti.LFunctions.zetaEntireCompletion z ≠ 0} :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.continuous.isOpen_preimage _
      isOpen_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopenU z₀ hz₀
  set r' : ℝ := r / 2
  have hr'_pos : 0 < r' := by dsimp [r']; positivity
  have hsep : ∀ ρ : zetaZeroSupport, ∀ y ∈ ball z₀ r', r' ≤ ‖y - (ρ : ℂ)‖ := by
    intro ρ y hy
    have hρ_out : r ≤ ‖(ρ : ℂ) - z₀‖ := by
      rw [← dist_eq_norm]
      by_contra hlt
      exact hr_sub (not_le.mp hlt) (mem_zetaZeroSupport_iff.mp ρ.2)
    have hdist : ‖y - z₀‖ < r' := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri := norm_add_le ((ρ : ℂ) - y) (y - z₀)
    rw [sub_add_sub_cancel, norm_sub_rev (ρ : ℂ) y] at htri
    dsimp [r'] at *
    linarith
  have hsep1 : ∀ ρ : zetaZeroSupport, ∀ y ∈ ball z₀ r', r' ≤ ‖y - (1 - (ρ : ℂ))‖ := by
    intro ρ y hy
    simpa [reflEquivZetaZeros] using hsep (reflEquivZetaZeros ρ) y hy
  set K : ℝ := 2 * (‖z₀‖ + r') + 2
  set F_small : Finset zetaZeroSupport :=
    (MeromorphicOn.divisor_norm_sublevel_finite
      TauCeti.LFunctions.zetaEntireCompletion K).toFinset
  set u : zetaZeroSupport → ℝ := fun ρ ↦
    if ρ ∈ F_small then (zetaZeroMult ρ : ℝ) * (2 / r' ^ 2)
    else 8 * ((zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
  have hu_sum : Summable u := by
    have hbase := (summable_zetaZeroMult_div_norm_sq).mul_left (8 : ℝ)
    refine hbase.congr_cofinite ?_
    filter_upwards [F_small.finite_toSet.eventually_cofinite_notMem] with ρ hρ
    simp [u, Finset.mem_coe.not.mp hρ]
  have hg : ∀ ρ : zetaZeroSupport, ∀ y ∈ ball z₀ r',
      HasDerivAt (fun s : ℂ ↦ (zetaZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹))
        ((zetaZeroMult ρ : ℂ) * (-((y - (ρ : ℂ)) ^ 2)⁻¹ - ((y - (1 - (ρ : ℂ))) ^ 2)⁻¹)) y := by
    intro ρ y hy
    have hne1 : y - (ρ : ℂ) ≠ 0 := norm_pos_iff.mp (hr'_pos.trans_le (hsep ρ y hy))
    have hne2 : y - (1 - (ρ : ℂ)) ≠ 0 := norm_pos_iff.mp (hr'_pos.trans_le (hsep1 ρ y hy))
    have hd1 : HasDerivAt (fun s : ℂ ↦ (s - (ρ : ℂ))⁻¹) (-((y - (ρ : ℂ)) ^ 2)⁻¹) y := by
      exact (((hasDerivAt_id' y).sub_const _).inv hne1).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℂ ↦ (s - (1 - (ρ : ℂ)))⁻¹) (-((y - (1 - (ρ : ℂ))) ^ 2)⁻¹) y := by
      exact (((hasDerivAt_id' y).sub_const _).inv hne2).congr_deriv (by ring)
    exact ((hd1.add hd2).const_mul _).congr_deriv (by ring)
  have hg' : ∀ ρ : zetaZeroSupport, ∀ y ∈ ball z₀ r',
      ‖(zetaZeroMult ρ : ℂ) * (-((y - (ρ : ℂ)) ^ 2)⁻¹ - ((y - (1 - (ρ : ℂ))) ^ 2)⁻¹)‖ ≤ u ρ := by
    intro ρ y hy
    have hnorm_tri : ‖(zetaZeroMult ρ : ℂ) *
          (-((y - (ρ : ℂ)) ^ 2)⁻¹ - ((y - (1 - (ρ : ℂ))) ^ 2)⁻¹)‖ ≤
        (zetaZeroMult ρ : ℝ) * (1 / ‖y - (ρ : ℂ)‖ ^ 2 + 1 / ‖y - (1 - (ρ : ℂ))‖ ^ 2) := by
      rw [norm_mul, Complex.norm_natCast]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_inv, norm_inv, norm_pow, norm_pow, one_div, one_div]
    refine hnorm_tri.trans ?_
    dsimp [u]
    split_ifs with hmem
    · have h1 : 1 / ‖y - (ρ : ℂ)‖ ^ 2 ≤ 1 / r' ^ 2 := by
        gcongr; exact hsep ρ y hy
      have h2 : 1 / ‖y - (1 - (ρ : ℂ))‖ ^ 2 ≤ 1 / r' ^ 2 := by
        gcongr; exact hsep1 ρ y hy
      calc (zetaZeroMult ρ : ℝ) * (1 / ‖y - (ρ : ℂ)‖ ^ 2 + 1 / ‖y - (1 - (ρ : ℂ))‖ ^ 2)
          ≤ (zetaZeroMult ρ : ℝ) * (1 / r' ^ 2 + 1 / r' ^ 2) := by gcongr
        _ = (zetaZeroMult ρ : ℝ) * (2 / r' ^ 2) := by ring
    · have hgt : K < ‖(ρ : ℂ)‖ := by
        by_contra hle
        exact hmem (by simpa [F_small] using not_lt.mp hle)
      have hy_norm : ‖y‖ ≤ ‖z₀‖ + r' := by
        have h := Metric.mem_ball.mp hy
        rw [dist_eq_norm] at h
        have := norm_add_le (y - z₀) z₀
        rw [sub_add_cancel] at this
        linarith
      have hρpos : 0 < ‖(ρ : ℂ)‖ := by dsimp [K] at hgt; linarith [norm_nonneg z₀]
      have hd1 : ‖(ρ : ℂ)‖ / 2 ≤ ‖y - (ρ : ℂ)‖ := by
        have := norm_sub_norm_le (ρ : ℂ) y; rw [norm_sub_rev] at this
        dsimp [K] at hgt; linarith
      have hd2 : ‖(ρ : ℂ)‖ / 2 ≤ ‖y - (1 - (ρ : ℂ))‖ := by
        have h1 : y - (1 - (ρ : ℂ)) = (ρ : ℂ) - (1 - y) := by ring
        rw [h1]
        have h2 := norm_sub_norm_le (ρ : ℂ) (1 - y)
        have h3 : ‖(1 : ℂ) - y‖ ≤ 1 + ‖y‖ := by simpa using norm_sub_le (1 : ℂ) y
        dsimp [K] at hgt; linarith
      have h1 : 1 / ‖y - (ρ : ℂ)‖ ^ 2 ≤ 4 / ‖(ρ : ℂ)‖ ^ 2 := by
        calc 1 / ‖y - (ρ : ℂ)‖ ^ 2 ≤ 1 / (‖(ρ : ℂ)‖ / 2) ^ 2 := by gcongr
          _ = 4 / ‖(ρ : ℂ)‖ ^ 2 := by field_simp [hρpos.ne']; ring
      have h2 : 1 / ‖y - (1 - (ρ : ℂ))‖ ^ 2 ≤ 4 / ‖(ρ : ℂ)‖ ^ 2 := by
        calc 1 / ‖y - (1 - (ρ : ℂ))‖ ^ 2 ≤ 1 / (‖(ρ : ℂ)‖ / 2) ^ 2 := by gcongr
          _ = 4 / ‖(ρ : ℂ)‖ ^ 2 := by field_simp [hρpos.ne']; ring
      calc (zetaZeroMult ρ : ℝ) * (1 / ‖y - (ρ : ℂ)‖ ^ 2 + 1 / ‖y - (1 - (ρ : ℂ))‖ ^ 2)
          ≤ (zetaZeroMult ρ : ℝ) * (4 / ‖(ρ : ℂ)‖ ^ 2 + 4 / ‖(ρ : ℂ)‖ ^ 2) := by gcongr
        _ = 8 * ((zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball
    (convex_ball z₀ r').isPreconnected hg hg' (Metric.mem_ball_self hr'_pos)
    (summable_paired_term hz₀) (Metric.mem_ball_self hr'_pos)
  have hsum1 := summable_zetaZeroMult_div_sub_sq (w := z₀)
  have hsum2 : Summable (fun ρ : zetaZeroSupport ↦
      (zetaZeroMult ρ : ℂ) / (z₀ - (1 - (ρ : ℂ))) ^ 2) := by
    have h := hsum1.comp_injective reflEquivZetaZeros.injective
    refine h.congr fun ρ ↦ ?_
    simp [reflEquivZetaZeros, zetaZeroMult_one_sub]
  have heq_refl : ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (z₀ - (1 - (ρ : ℂ))) ^ 2 =
      ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (z₀ - (ρ : ℂ)) ^ 2 := by
    rw [← reflEquivZetaZeros.tsum_eq
      (fun ρ : zetaZeroSupport ↦ (zetaZeroMult ρ : ℂ) / (z₀ - (ρ : ℂ)) ^ 2)]
    congr 1; funext ρ
    simp [reflEquivZetaZeros, zetaZeroMult_one_sub]
  have hd_mul := hd_tsum.const_mul (1 / 2 : ℂ)
  refine hd_mul.congr_deriv ?_
  have hsplit : ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) *
        (-((z₀ - (ρ : ℂ)) ^ 2)⁻¹ - ((z₀ - (1 - (ρ : ℂ))) ^ 2)⁻¹) =
      -(∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (z₀ - (ρ : ℂ)) ^ 2) -
        ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℂ) / (z₀ - (1 - (ρ : ℂ))) ^ 2 := by
    have hfun : (fun ρ : zetaZeroSupport ↦ (zetaZeroMult ρ : ℂ) *
          (-((z₀ - (ρ : ℂ)) ^ 2)⁻¹ - ((z₀ - (1 - (ρ : ℂ))) ^ 2)⁻¹)) =
        fun ρ : zetaZeroSupport ↦ -((zetaZeroMult ρ : ℂ) / (z₀ - (ρ : ℂ)) ^ 2) -
          (zetaZeroMult ρ : ℂ) / (z₀ - (1 - (ρ : ℂ))) ^ 2 := by
      funext ρ; ring
    rw [hfun, hsum1.neg.tsum_sub hsum2, tsum_neg]
  rw [hsplit, heq_refl]
  ring

/-- **Exact paired Hadamard partial fraction for `zetaEntireCompletion`**: for every `s` where
`zetaEntireCompletion s ≠ 0`,
$$\frac{\xi'(s)}{\xi(s)} = \frac{1}{2} \sum_{\rho} m(\rho)\left(\frac{1}{s - \rho} +
\frac{1}{s - (1 - \rho)}\right).$$ -/
theorem logDeriv_zetaEntireCompletion_eq {s : ℂ}
    (hs : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0) :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      (1 / 2 : ℂ) * ∑' ρ : zetaZeroSupport,
        (zetaZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹) := by
  set U : Set ℂ := {z : ℂ | TauCeti.LFunctions.zetaEntireCompletion z ≠ 0}
  set S : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * ∑' ρ : zetaZeroSupport,
    (zetaZeroMult ρ : ℂ) * ((z - (ρ : ℂ))⁻¹ + (z - (1 - (ρ : ℂ)))⁻¹)
  have hUo : IsOpen U :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.continuous.isOpen_preimage _ isOpen_ne
  have hUc : IsPreconnected U := by
    have hcompl : U = zetaZeroSupportᶜ := by
      ext z
      rw [Set.mem_compl_iff, mem_zetaZeroSupport_iff]
      rfl
    rw [hcompl]
    exact (countable_zetaZeroSupport.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hdiff_ld : DifferentiableOn ℂ (logDeriv TauCeti.LFunctions.zetaEntireCompletion) U := by
    intro z hz
    have hana := (TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z)
    have hdiv : AnalyticAt ℂ (logDeriv TauCeti.LFunctions.zetaEntireCompletion) z := by
      change AnalyticAt ℂ (fun x ↦ deriv TauCeti.LFunctions.zetaEntireCompletion x /
        TauCeti.LFunctions.zetaEntireCompletion x) z
      exact hana.deriv.div hana hz
    exact hdiv.differentiableAt.differentiableWithinAt
  have hdiff_S : DifferentiableOn ℂ S U := fun z hz ↦
    (hasDerivAt_paired_sum hz).differentiableAt.differentiableWithinAt
  have hderiv_eq : U.EqOn (deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion)) (deriv S) := by
    intro z hz
    rw [deriv_logDeriv_zetaEntireCompletion_eq hz, (hasDerivAt_paired_sum hz).deriv]
  obtain ⟨B, hB⟩ := hUo.exists_eq_add_of_deriv_eq hUc hdiff_ld hdiff_S hderiv_eq
  have h0U : (0 : ℂ) ∈ U := by simp [U]
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  have hld_refl : logDeriv TauCeti.LFunctions.zetaEntireCompletion 0 +
      logDeriv TauCeti.LFunctions.zetaEntireCompletion 1 = 0 := by
    have h1 : logDeriv (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (1 - z)) 0 =
        -logDeriv TauCeti.LFunctions.zetaEntireCompletion 1 := by
      rw [logDeriv_apply, logDeriv_apply, deriv_comp_const_sub, sub_zero, neg_div]
    have hfun : (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (1 - z)) =
        TauCeti.LFunctions.zetaEntireCompletion :=
      funext fun z ↦ TauCeti.LFunctions.zetaEntireCompletion_one_sub z
    rw [hfun] at h1
    linear_combination h1
  have hS_refl : S 0 + S 1 = 0 := by
    have hterm : ∀ ρ : zetaZeroSupport,
        (zetaZeroMult ρ : ℂ) * ((1 - (ρ : ℂ))⁻¹ + (1 - (1 - (ρ : ℂ)))⁻¹) =
          -((zetaZeroMult ρ : ℂ) * ((0 - (ρ : ℂ))⁻¹ + (0 - (1 - (ρ : ℂ)))⁻¹)) := by
      intro ρ
      have h0 : (0 : ℂ) - (ρ : ℂ) = -(ρ : ℂ) := zero_sub _
      have h1 : (0 : ℂ) - (1 - (ρ : ℂ)) = -(1 - (ρ : ℂ)) := zero_sub _
      have h2 : (1 : ℂ) - (1 - (ρ : ℂ)) = (ρ : ℂ) := by ring
      rw [h0, h1, h2, inv_neg, inv_neg]
      ring
    dsimp [S]
    simp_rw [hterm, tsum_neg]
    ring
  have hB0 : B = 0 := by
    have e0 := hB h0U
    have e1 := hB h1U
    have h2B : 2 * B = 0 := by linear_combination hld_refl - e0 - e1 - hS_refl
    exact (_root_.mul_eq_zero.mp h2B).resolve_left two_ne_zero
  simpa [S, hB0] using hB hs

/-- For `1 < s.re`, the positive real-part series `∑' ρ, m(ρ) * Re(1 / (s - ρ))` is summable. -/
theorem summable_zetaZeroMult_mul_re_inv_sub {s : ℂ} (hs : 1 < s.re) :
    Summable (fun ρ : zetaZeroSupport ↦ (zetaZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re) := by
  have hxi : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
    zetaEntireCompletion_ne_zero_of_one_le_re hs.le
  have hre_pair : Summable (fun ρ : zetaZeroSupport ↦
      ((zetaZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)).re) :=
    Complex.reCLM.summable (summable_paired_term hxi)
  refine Summable.of_nonneg_of_le (fun ρ ↦ ?_) (fun ρ ↦ ?_) hre_pair
  · have hρ := re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero (mem_zetaZeroSupport_iff.mp ρ.2)
    have hpos : 0 < ((s - (ρ : ℂ))⁻¹).re := by
      rw [Complex.inv_re]
      refine _root_.div_pos (by simp; linarith) (Complex.normSq_pos.mpr fun h ↦ ?_)
      have := congrArg Complex.re h
      simp at this; linarith
    exact mul_nonneg (Nat.cast_nonneg _) hpos.le
  · have hρ := re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero (mem_zetaZeroSupport_iff.mp ρ.2)
    have hpos2 : 0 < ((s - (1 - (ρ : ℂ)))⁻¹).re := by
      rw [Complex.inv_re]
      refine _root_.div_pos (by simp; linarith) (Complex.normSq_pos.mpr fun h ↦ ?_)
      have := congrArg Complex.re h
      simp at this; linarith
    have hre_eq : ((zetaZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)).re =
        (zetaZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re +
        (zetaZeroMult ρ : ℝ) * ((s - (1 - (ρ : ℂ)))⁻¹).re := by
      simp [mul_add]
    rw [hre_eq]
    have : 0 ≤ (zetaZeroMult ρ : ℝ) * ((s - (1 - (ρ : ℂ)))⁻¹).re :=
      mul_nonneg (Nat.cast_nonneg _) hpos2.le
    linarith

/-- For `1 < s.re`, the real part of `logDeriv zetaEntireCompletion s` equals the unconditionally
convergent sum `∑' ρ, m(ρ) * Re(1 / (s - ρ))`. -/
theorem re_logDeriv_zetaEntireCompletion_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    (logDeriv TauCeti.LFunctions.zetaEntireCompletion s).re =
      ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
  have hxi : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
    zetaEntireCompletion_ne_zero_of_one_le_re hs.le
  rw [logDeriv_zetaEntireCompletion_eq hxi]
  have hre_half : (((1 / 2 : ℂ) * ∑' ρ : zetaZeroSupport,
        (zetaZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹))).re =
      (1 / 2 : ℝ) * (∑' ρ : zetaZeroSupport,
        ((zetaZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)).re) := by
    have hmap := Complex.reCLM.map_tsum (summable_paired_term hxi)
    simp only [Complex.reCLM_apply] at hmap
    rw [← hmap]
    simp [mul_re]
  rw [hre_half]
  have hsum1 := summable_zetaZeroMult_mul_re_inv_sub hs
  have hsum2 : Summable (fun ρ : zetaZeroSupport ↦
      (zetaZeroMult ρ : ℝ) * ((s - (1 - (ρ : ℂ)))⁻¹).re) := by
    have h := hsum1.comp_injective reflEquivZetaZeros.injective
    refine h.congr fun ρ ↦ ?_
    simp [reflEquivZetaZeros, zetaZeroMult_one_sub]
  have hsplit : ∑' ρ : zetaZeroSupport,
        ((zetaZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)).re =
      (∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re) +
        ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℝ) * ((s - (1 - (ρ : ℂ)))⁻¹).re := by
    rw [← hsum1.tsum_add hsum2]
    congr 1; funext ρ
    simp [mul_add]
  have hrefl : ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℝ) * ((s - (1 - (ρ : ℂ)))⁻¹).re =
      ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
    rw [← reflEquivZetaZeros.tsum_eq
      (fun ρ : zetaZeroSupport ↦ (zetaZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re)]
    congr 1; funext ρ
    simp [reflEquivZetaZeros, zetaZeroMult_one_sub]
  rw [hsplit, hrefl]
  ring

/-! ### Partial-fraction formulas for `logDeriv riemannZeta` -/

/-- Complex partial-fraction formula for `logDeriv riemannZeta s` on the open right half-plane
away from `s = 1` and the zeros of `ζ`. -/
theorem logDeriv_riemannZeta_eq_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s =
      -((s - 1)⁻¹) - s⁻¹ - digamma (s / 2) / 2 + (Real.log Real.pi : ℂ) / 2 +
        (1 / 2 : ℂ) * ∑' ρ : zetaZeroSupport,
          (zetaZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hΓ : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hξ_ne : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := by
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1]
    have hcomp : completedRiemannZeta s ≠ 0 := by
      intro h; apply hζ; rw [riemannZeta_def_of_ne_zero hs0, h, zero_div]
    exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hcomp
  have hξ_ev : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 s]
      fun z ↦ (z * (z - 1)) * (Gammaℝ z * riemannZeta z) := by
    have hopen : {z : ℂ | 0 < z.re ∧ z ≠ 1} ∈ 𝓝 s :=
      ((isOpen_lt continuous_const continuous_re).inter isOpen_ne).mem_nhds ⟨hs, hs1⟩
    filter_upwards [hopen] with z ⟨hzre, hz1⟩
    have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
    have hΓz : Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hzre
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1,
      riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hΓz]
  have hld_eq : logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      logDeriv (fun z : ℂ ↦ (z * (z - 1)) * (Gammaℝ z * riemannZeta z)) s := by
    rw [logDeriv_apply, logDeriv_apply, hξ_ev.deriv_eq, hξ_ev.eq_of_nhds]
  have hd_Γ : DifferentiableAt ℂ Gammaℝ s := by
    have hne : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := by
      intro n hn
      have := congrArg Complex.re hn
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hΓ2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) s := by
      refine (Complex.differentiableAt_Gamma _ ?_).comp s (by fun_prop)
      intro n hn
      apply hne n
      linear_combination 2 * hn
    have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      fun_prop (disch := exact Or.inl hpi)
    rw [show Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from
      funext Complex.Gammaℝ_def]
    exact hpow.fun_mul hΓ2
  have hd_ζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hld1 := logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1))
    (g := fun z : ℂ ↦ Gammaℝ z * riemannZeta z) s
    (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hΓ hζ) (by fun_prop) (hd_Γ.fun_mul hd_ζ)
  have hld2 := logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) s
    hs0 (sub_ne_zero.mpr hs1) (by fun_prop) (by fun_prop)
  have hld3 := logDeriv_fun_mul (f := Gammaℝ) (g := riemannZeta) s hΓ hζ hd_Γ hd_ζ
  have hld_id : logDeriv (fun z : ℂ ↦ z) s = s⁻¹ := by simp [logDeriv_apply]
  have hld_sub : logDeriv (fun z : ℂ ↦ z - 1) s = (s - 1)⁻¹ := by
    rw [logDeriv_apply, ((hasDerivAt_id' s).sub_const 1).deriv, one_div]
  have hld_Γ : logDeriv Gammaℝ s = digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2 :=
    Complex.logDeriv_Gammaℝ fun n hn ↦ by
      have := congrArg Complex.re hn
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [hld1, hld2, hld3, hld_id, hld_sub, hld_Γ] at hld_eq
  rw [← logDeriv_zetaEntireCompletion_eq hξ_ne, hld_eq]
  ring

/-- Real-part Hadamard identity on `1 < s.re`:
$$-\mathrm{Re}\frac{\zeta'(s)}{\zeta(s)} = \mathrm{Re}\frac{1}{s-1} + \mathrm{Re}\frac{1}{s}
+ \frac{1}{2}\mathrm{Re}\,\psi\!\left(\frac{s}{2}\right) - \frac{1}{2}\log\pi
- \sum_{\rho} m(\rho)\,\mathrm{Re}\frac{1}{s - \rho}.$$ -/
theorem neg_re_logDeriv_riemannZeta_eq {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv riemannZeta s).re =
      ((s - 1)⁻¹).re + (s⁻¹).re + (digamma (s / 2)).re / 2 - Real.log Real.pi / 2 -
        ∑' ρ : zetaZeroSupport, (zetaZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hξ_ne : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
    zetaEntireCompletion_ne_zero_of_one_le_re hs.le
  have h := congrArg Complex.re (logDeriv_riemannZeta_eq_of_re_pos hs0 hs1 hζ)
  rw [← logDeriv_zetaEntireCompletion_eq hξ_ne] at h
  simp only [add_re, sub_re, neg_re, div_ofNat_re, ofReal_re] at h
  rw [re_logDeriv_zetaEntireCompletion_eq_tsum hs] at h
  linarith

end Nat.ExplicitPrimeAbundancy
