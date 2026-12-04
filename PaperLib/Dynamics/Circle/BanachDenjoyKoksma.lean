/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.OstrowskiBirkhoff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The Denjoy--Koksma Inequality for Circle Rotations

This module develops continued-fraction Diophantine approximations for `Int.fract θ` at
arbitrary irrational `θ : ℝ`, shift invariance of total variation and interval integrals under
`1`-periodicity, the rational-approximation Koksma inequality via interval pigeonhole bijection,
the irrational Denjoy--Koksma inequality for real- and complex-valued functions of bounded
variation, and a `ContDiff ℝ 1` bounded-variation criterion, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Dynamics.convNum_fract_nonneg`, `Dynamics.one_le_convDen_fract`,
  `Dynamics.isCoprime_convNum_convDen_fract`, `Dynamics.isCoprime_shift_convNum_convDen_fract`,
  `Dynamics.convDen_fract_mul_sub_abs_lt`, `Dynamics.convDen_fract_mul_sub_abs_le`,
  `Dynamics.tendsto_convDen_fract_atTop`, `Dynamics.tendsto_convDen_fract_mul_dist_zero`:
  continued-fraction return denominators `q_k = convDen (Int.fract θ) k`, shifted integer
  numerators `q_k ⌊θ⌋ + p_k`, coprimality, error bounds, and divergence to infinity.
- `Dynamics.eVariationOn_shift_Icc_of_periodic`, `Dynamics.intervalIntegral_shift_of_periodic`:
  translation invariance of `eVariationOn` on `[0, 1]` and `∫ t in 0..1, f t` for
  `1`-periodic maps.
- `Dynamics.exists_perm_sample_Icc_of_isCoprime`, `Dynamics.exists_perm_sample_Icc_periodic`:
  interval-pigeonhole sample-point bijection `Fin q ≃ Fin q` placing one point of
  `{-j * θ mod 1 : 0 ≤ j < q}` in each subinterval `[m / q, (m + 1) / q]`.
- `Dynamics.koksma_rational_approx_norm_le_eVariationOn`,
  `Dynamics.koksma_rational_approx_le_eVariationOn`,
  `Dynamics.denjoyKoksma_norm_le_eVariationOn`, `Dynamics.denjoyKoksma_le_eVariationOn`,
  `Dynamics.denjoyKoksma_complex_le`: rational and irrational Denjoy--Koksma inequalities in
  normed spaces, `ℝ`, and `ℂ`.
- `Dynamics.lipschitzOnWith_of_continuous_deriv`, `Dynamics.boundedVariationOn_Icc_of_contDiff`:
  `C^1` Lipschitz and bounded-variation criteria on compact intervals.
- `Dynamics.denjoyKoksma_cos_sqrt_two_witness`: non-vacuity witness for `θ = √2` and
  `t ↦ cos (2 π t)`.

## References

- M.-R. Herman, *Sur la conjugaison différentiable des difféomorphismes du cercle à des
  rotations*, Publ. Math. Inst. Hautes Études Sci. **49** (1979), 5–233, Section VI.3.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and Its Applications **54**, Cambridge University Press, 1995,
  ISBN 0-521-34187-6, doi:10.1017/CBO9780511809187, Section 12.1.
- L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*, Pure and Applied
  Mathematics, John Wiley & Sons, New York, 1974, Chapter 2, Theorem 5.1.

## Tags

circle rotation, Denjoy-Koksma inequality, bounded variation, continued fractions
-/

public section

noncomputable section

open MeasureTheory

namespace Dynamics

open PaperLib.Dynamics

/-! ### Continued-Fraction Convergents of the Fractional Part -/

private lemma irrational_fract {θ : ℝ} (hθ : Irrational θ) : Irrational (Int.fract θ) := by
  rw [← Int.self_sub_floor, sub_eq_add_neg, ← Int.cast_neg]
  exact hθ.add_intCast (-⌊θ⌋)

private lemma cfPartQuot_fract_nonneg (θ : ℝ) (m : ℕ) : 0 ≤ cfPartQuot (Int.fract θ) m := by
  cases m with
  | zero =>
    rw [cfPartQuot_zero, Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩]
  | succ k =>
    rw [cfPartQuot_def, cfIter_succ]
    exact Int.floor_nonneg.mpr (inv_nonneg.mpr (Int.fract_nonneg _))

/-- The continued-fraction convergent numerators of `Int.fract θ` are nonnegative. -/
theorem convNum_fract_nonneg (θ : ℝ) (k : ℕ) : 0 ≤ convNum (Int.fract θ) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [convNum_zero, cfPartQuot_zero,
        Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩]
    · rw [convNum_one, cfPartQuot_zero,
        Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩]
      norm_num
    · rw [convNum_add_two]
      exact add_nonneg
        (mul_nonneg (cfPartQuot_fract_nonneg θ (k + 2)) (ih (k + 1) (by omega)))
        (ih k (by omega))

/-- Every continued-fraction return denominator `convDen (Int.fract θ) k` of an irrational
parameter `θ` is at least `1`. -/
theorem one_le_convDen_fract {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    1 ≤ convDen (Int.fract θ) k :=
  one_le_convDen_of_le_cfLength
    (by rw [cfLength_eq_top_iff.mpr (irrational_fract hθ)]; exact le_top)

/-- The continued-fraction convergent numerator and denominator of `Int.fract θ` are coprime. -/
theorem isCoprime_convNum_convDen_fract (θ : ℝ) (k : ℕ) :
    IsCoprime (convNum (Int.fract θ) k) (convDen (Int.fract θ) k : ℤ) :=
  isCoprime_convNum_convDen_of_le_cfLength (Int.fract θ) k

/-- The shifted integer convergent `(convDen (Int.fract θ) k : ℤ) * ⌊θ⌋ + convNum (Int.fract θ) k`
for `θ` is coprime to `convDen (Int.fract θ) k`. -/
theorem isCoprime_shift_convNum_convDen_fract (θ : ℝ) (k : ℕ) :
    IsCoprime ((convDen (Int.fract θ) k : ℤ) * ⌊θ⌋ + convNum (Int.fract θ) k)
      (convDen (Int.fract θ) k : ℤ) := by
  simpa [mul_comm, add_comm] using (isCoprime_convNum_convDen_fract θ k).add_mul_left_left ⌊θ⌋

/-- Strict Diophantine approximation bound for the continued-fraction convergents of `Int.fract θ`
shifted by `⌊θ⌋`: `|q_k * θ - (q_k * ⌊θ⌋ + p_k)| < 1 / q_{k+1}`. -/
theorem convDen_fract_mul_sub_abs_lt {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    |(convDen (Int.fract θ) k : ℝ) * θ -
      ((convDen (Int.fract θ) k : ℤ) * ⌊θ⌋ + convNum (Int.fract θ) k : ℤ)| <
      1 / (convDen (Int.fract θ) (k + 1) : ℝ) := by
  have hα := irrational_fract hθ
  have heq : (convDen (Int.fract θ) k : ℝ) * θ -
      ((convDen (Int.fract θ) k : ℤ) * ⌊θ⌋ + convNum (Int.fract θ) k : ℤ) =
      (convDen (Int.fract θ) k : ℝ) * Int.fract θ - (convNum (Int.fract θ) k : ℝ) := by
    rw [← Int.self_sub_floor θ]
    push_cast
    ring
  rw [heq, ← cfApproxDist_def]
  exact cfApproxDist_lt_one_div_convDen hα k

/-- Diophantine approximation bound `|q_k * θ - (q_k * ⌊θ⌋ + p_k)| ≤ 1 / q_k` for the
continued-fraction convergents of `Int.fract θ`. -/
theorem convDen_fract_mul_sub_abs_le {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    |(convDen (Int.fract θ) k : ℝ) * θ -
      ((convDen (Int.fract θ) k : ℤ) * ⌊θ⌋ + convNum (Int.fract θ) k : ℤ)| ≤
      1 / (convDen (Int.fract θ) k : ℝ) := by
  have hα := irrational_fract hθ
  have hlt := convDen_fract_mul_sub_abs_lt hθ k
  have hle : (convDen (Int.fract θ) k : ℝ) ≤ (convDen (Int.fract θ) (k + 1) : ℝ) := by
    exact_mod_cast convDen_le_succ hα k
  have hpos : (0 : ℝ) < (convDen (Int.fract θ) k : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_convDen_fract hθ k)
  exact hlt.le.trans (one_div_le_one_div_of_le hpos hle)

/-- The continued-fraction return denominators `convDen (Int.fract θ) k` diverge to `+∞` for any
irrational `θ`. -/
theorem tendsto_convDen_fract_atTop {θ : ℝ} (hθ : Irrational θ) :
    Filter.Tendsto (fun k ↦ convDen (Int.fract θ) k) Filter.atTop Filter.atTop := by
  have hα := irrational_fract hθ
  have hmono : Monotone (convDen (Int.fract θ)) :=
    monotone_nat_of_le_succ (convDen_le_succ hα)
  rw [Filter.tendsto_atTop_atTop]
  intro N
  refine ⟨2 * N, fun k hk ↦ ?_⟩
  have h1 : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have h2 : 2 ^ N * convDen (Int.fract θ) 0 ≤ convDen (Int.fract θ) (0 + 2 * N) :=
    two_pow_mul_convDen_le hα 0 N
  rw [convDen_zero, mul_one, zero_add] at h2
  exact h1.trans (h2.trans (hmono hk))

/-- For any irrational `θ`, there exists an integer sequence `m` coprime to
`convDen (Int.fract θ) k` such that `|q_k * θ - m_k| ≤ 1 / q_k` and `|q_k * θ - m_k| → 0`. -/
theorem tendsto_convDen_fract_mul_dist_zero {θ : ℝ} (hθ : Irrational θ) :
    ∃ m : ℕ → ℤ, (∀ k, IsCoprime (m k) (convDen (Int.fract θ) k : ℤ)) ∧
      (∀ k, |(convDen (Int.fract θ) k : ℝ) * θ - (m k : ℝ)| ≤ 1 / (convDen (Int.fract θ) k : ℝ)) ∧
      Filter.Tendsto (fun k ↦ |(convDen (Int.fract θ) k : ℝ) * θ - (m k : ℝ)|)
        Filter.atTop (nhds 0) := by
  refine ⟨fun k ↦ (convDen (Int.fract θ) k : ℤ) * ⌊θ⌋ + convNum (Int.fract θ) k, ?_, ?_, ?_⟩
  · exact isCoprime_shift_convNum_convDen_fract θ
  · exact convDen_fract_mul_sub_abs_le hθ
  · have hq : Filter.Tendsto (fun k ↦ (convDen (Int.fract θ) k : ℝ))
        Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_convDen_fract_atTop hθ)
    have hinv : Filter.Tendsto (fun k ↦ (1 : ℝ) / (convDen (Int.fract θ) k : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun k ↦ abs_nonneg _) (convDen_fract_mul_sub_abs_le hθ)

/-! ### Periodicity, Shift Invariance, and Interval Pigeonhole -/

private lemma eVariationOn_comp_add_Icc {E : Type*} [PseudoEMetricSpace E]
    (g : ℝ → E) (c a b : ℝ) :
    eVariationOn (fun t ↦ g (c + t)) (Set.Icc a b) =
      eVariationOn g (Set.Icc (c + a) (c + b)) := by
  have h := eVariationOn.comp_eq_of_monotoneOn g (fun t ↦ c + t)
    (fun _ _ _ _ hab ↦ by linarith) (t := Set.Icc a b)
  have himg : (fun t ↦ c + t) '' Set.Icc a b = Set.Icc (c + a) (c + b) := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy1⟩
      exact ⟨y - c, ⟨by linarith, by linarith⟩, by ring⟩
  rw [himg] at h
  exact h

/-- The total variation on `[0, 1]` of a `1`-periodic function into any pseudo-extended-metric
space is invariant under arbitrary real translations. -/
theorem eVariationOn_shift_Icc_of_periodic {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E}
    (hper : Function.Periodic f 1) (x : ℝ) :
    eVariationOn (fun t ↦ f (x + t)) (Set.Icc 0 1) = eVariationOn f (Set.Icc 0 1) := by
  -- Step 1: Reduce `x` to its fractional part `r = Int.fract x ∈ [0, 1)`.
  set r := Int.fract x
  have hr0 : 0 ≤ r := Int.fract_nonneg x
  have hr1 : r ≤ 1 := (Int.fract_lt_one x).le
  have hshift : (fun t ↦ f (x + t)) = fun t ↦ f (r + t) := by
    ext t
    have hx : x + t = r + t + (⌊x⌋ : ℤ) • (1 : ℝ) := by
      dsimp only [r]
      rw [zsmul_eq_mul, mul_one, ← Int.self_sub_floor]
      ring
    rw [hx, hper.zsmul ⌊x⌋ (r + t)]
  rw [hshift]
  -- Step 2: Map `[0, 1]` to `[r, r + 1]` and split at `1`.
  have hcomp1 : eVariationOn (fun t ↦ f (r + t)) (Set.Icc 0 1) =
      eVariationOn f (Set.Icc r (r + 1)) := by
    simpa only [add_zero] using eVariationOn_comp_add_Icc f r 0 1
  have hsplit : eVariationOn f (Set.Icc r (r + 1)) =
      eVariationOn f (Set.Icc r 1) + eVariationOn f (Set.Icc 1 (r + 1)) := by
    have h := eVariationOn.Icc_add_Icc f hr1 (by linarith : 1 ≤ r + 1) (Set.mem_univ 1)
    simpa only [Set.univ_inter] using h.symm
  -- Step 3: Translate `[1, r + 1]` back to `[0, r]` via `1`-periodicity and reassemble `[0, 1]`.
  have hcomp2 : eVariationOn f (Set.Icc 1 (r + 1)) = eVariationOn f (Set.Icc 0 r) := by
    have hper_sub : eVariationOn f (Set.Icc 1 (r + 1)) =
        eVariationOn (fun u ↦ f (-1 + u)) (Set.Icc 1 (r + 1)) := by
      refine eVariationOn.congr fun u _ ↦ ?_
      have hu : u = (-1 + u) + 1 := by ring
      conv_lhs => rw [hu, hper (-1 + u)]
    rw [hper_sub, eVariationOn_comp_add_Icc]
    ring_nf
  rw [hcomp1, hsplit, hcomp2, add_comm]
  have hjoin := eVariationOn.Icc_add_Icc f hr0 hr1 (Set.mem_univ r)
  simpa only [Set.univ_inter] using hjoin

/-- The interval integral over `[0, 1]` of a `1`-periodic function into a normed real vector
space is invariant under arbitrary real translations. -/
theorem intervalIntegral_shift_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hper : Function.Periodic f 1) (x : ℝ) :
    ∫ t in (0 : ℝ)..1, f (x + t) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  simpa only [zero_add] using hper.intervalIntegral_add_eq x 0

private lemma mul_nonneg_and_le_inv_of_le_sq {q x s : ℝ} (hq : 0 < q)
    (hx0 : 0 ≤ x) (hxq : x ≤ q) (hs0 : 0 ≤ s) (hsq : s ≤ 1 / q ^ 2) :
    0 ≤ x * s ∧ x * s ≤ 1 / q := by
  refine ⟨mul_nonneg hx0 hs0, ?_⟩
  calc x * s ≤ q * (1 / q ^ 2) := mul_le_mul hxq hsq hs0 hq.le
    _ = 1 / q := by field_simp [hq.ne']

/-- Core interval-pigeonhole sample-point bijection: if `0 < q`, `IsCoprime p q`, and
`|q * θ - p| ≤ 1 / q`, there is a permutation `σ : Fin q ≃ Fin q` and points `ξ : Fin q → ℝ`
such that `ξ m ∈ [m / q, (m + 1) / q]` and `ξ m ≡ -(σ m) * θ (mod 1)` for every `m : Fin q`. -/
theorem exists_perm_sample_Icc_of_isCoprime {θ : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) (happrox : |(q : ℝ) * θ - (p : ℝ)| ≤ 1 / (q : ℝ)) :
    ∃ (σ : Fin q ≃ Fin q) (ξ : Fin q → ℝ),
      (∀ m : Fin q, ξ m ∈ Set.Icc ((m : ℝ) / q) (((m : ℝ) + 1) / q)) ∧
      (∀ m : Fin q, ∃ k : ℤ, ξ m = (k : ℝ) - ((σ m : ℕ) : ℝ) * θ) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  -- Step 1: Invert multiplication by `-p` in `(ZMod q)ˣ` to obtain `τ` fixing `0`.
  have hcop_neg : IsCoprime (-p) (q : ℤ) := hcop.neg_left
  rcases hcop_neg with ⟨a, b, hab⟩
  have hu : (a : ZMod q) * ((-p : ℤ) : ZMod q) = 1 := by
    have hab' := congrArg (Int.cast : ℤ → ZMod q) hab
    push_cast at hab'
    simpa [ZMod.natCast_self] using hab'
  let u : (ZMod q)ˣ := ⟨((-p : ℤ) : ZMod q), (a : ZMod q), by rw [mul_comm]; exact hu, hu⟩
  let e : Fin q ≃ Fin q :=
    (ZMod.finEquiv q).toEquiv.trans ((Units.mulRight u).trans (ZMod.finEquiv q).toEquiv.symm)
  let τ : Fin q ≃ Fin q := e.symm
  have he0 : e 0 = 0 := by simp [e]
  have hτ0 : τ 0 = 0 := by
    calc τ 0 = τ (e 0) := by rw [he0]
      _ = 0 := e.symm_apply_apply 0
  have hfin : ∀ j : Fin q, ZMod.finEquiv q j = ((j : ℕ) : ZMod q) := by
    intro j
    cases q with
    | zero => exact absurd rfl hq.ne'
    | succ n => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) j)).symm
  have hcong : ∀ r : Fin q, ∃ k : ℤ,
      (k : ℝ) - ((τ r : ℕ) : ℝ) * ((p : ℝ) / q) = ((r : ℕ) : ℝ) / q := by
    intro r
    have hmul : (ZMod.finEquiv q (τ r)) * ((-p : ℤ) : ZMod q) = ZMod.finEquiv q r := by
      have her : e (τ r) = r := e.apply_symm_apply r
      have := congrArg (ZMod.finEquiv q) her
      simpa [e, u] using this
    have hz : ((((τ r : ℕ) : ℤ) * (-p) - (r : ℤ) : ℤ) : ZMod q) = 0 := by
      push_cast at hmul ⊢
      rw [← hfin (τ r), ← hfin r, hmul, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
    refine ⟨-k, ?_⟩
    have hZ : (-k : ℤ) * (q : ℤ) - ((τ r : ℕ) : ℤ) * p = (r : ℤ) := by linarith
    have hR : ((-k : ℤ) : ℝ) * (q : ℝ) - ((τ r : ℕ) : ℝ) * (p : ℝ) = ((r : ℕ) : ℝ) := by
      exact_mod_cast hZ
    field_simp [hq_ne]
    linarith
  -- Step 2: Bound the rational approximation offset `δ = θ - p / q` by `1 / q ^ 2`.
  set δ := θ - (p : ℝ) / q
  have hδ : |δ| ≤ 1 / (q : ℝ) ^ 2 := by
    have h1 : (q : ℝ) * |δ| = |(q : ℝ) * θ - (p : ℝ)| := by
      conv_lhs => rw [← abs_of_pos hq_pos, ← abs_mul]
      congr 1
      simp only [δ]
      field_simp [hq_ne]
    have h2 : (q : ℝ) * |δ| ≤ 1 / (q : ℝ) := h1.symm ▸ happrox
    calc |δ| = ((q : ℝ) * |δ|) / q := by field_simp [hq_ne]
      _ ≤ (1 / (q : ℝ)) / q := div_le_div_of_nonneg_right h2 hq_pos.le
      _ = 1 / (q : ℝ) ^ 2 := by ring
  -- Step 3: Split by the sign of `δ` to place one shifted orbit point in each subinterval.
  by_cases hδ_nonneg : 0 ≤ δ
  · let σ : Fin q ≃ Fin q := (Equiv.addRight (1 : Fin q)).trans τ
    let ξ : Fin q → ℝ := fun m ↦
      if m.val + 1 = q then 1 else ((m.val + 1 : ℕ) : ℝ) / q - ((σ m : ℕ) : ℝ) * δ
    refine ⟨σ, ξ, ?_, ?_⟩
    · intro m
      by_cases hm : m.val + 1 = q
      · simp only [ξ, hm, ↓reduceIte, Set.mem_Icc]
        constructor
        · rw [div_le_one hq_pos]
          exact_mod_cast m.isLt.le
        · have : ((m : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hm
          rw [this, div_self hq_ne]
      · simp only [ξ, hm, ↓reduceIte, Set.mem_Icc]
        obtain ⟨hprod1, hprod2⟩ := mul_nonneg_and_le_inv_of_le_sq hq_pos
          (Nat.cast_nonneg (σ m : ℕ)) (by exact_mod_cast (σ m).isLt.le)
          hδ_nonneg (abs_le.mp hδ).2
        have hsub : (((m : ℕ) : ℝ) + 1) / q - 1 / q = ((m : ℕ) : ℝ) / q := by ring
        push_cast
        exact ⟨by linarith [hsub], by linarith⟩
    · intro m
      by_cases hm : m.val + 1 = q
      · have hm1 : m + 1 = 0 := by
          ext
          simp [Fin.val_add, hm]
        have hσm : σ m = 0 := by
          change τ (m + 1) = 0
          rw [hm1, hτ0]
        refine ⟨1, ?_⟩
        simp [ξ, hm, hσm]
      · have hm_lt : m.val + 1 < q := lt_of_le_of_ne m.isLt hm
        have hm1_val : (m + 1 : Fin q).val = m.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt hm_lt]
        obtain ⟨k, hk⟩ := hcong (m + 1)
        refine ⟨k, ?_⟩
        have hσm : σ m = τ (m + 1) := rfl
        simp only [ξ, hm, ↓reduceIte, hσm, hm1_val] at *
        have hθ : θ = (p : ℝ) / q + δ := by simp [δ]
        rw [hθ]
        linarith
  · refine ⟨τ, fun m ↦ ((m : ℕ) : ℝ) / q - ((τ m : ℕ) : ℝ) * δ, ?_, ?_⟩
    · intro m
      have hnegδ_nonneg : 0 ≤ -δ := by linarith
      have hnegδ_le : -δ ≤ 1 / (q : ℝ) ^ 2 := by
        have := (abs_le.mp hδ).1
        linarith
      obtain ⟨hprod1, hprod2⟩ := mul_nonneg_and_le_inv_of_le_sq hq_pos
        (Nat.cast_nonneg (τ m : ℕ)) (by exact_mod_cast (τ m).isLt.le)
        hnegδ_nonneg hnegδ_le
      have hadd : ((m : ℕ) : ℝ) / q + 1 / q = (((m : ℕ) : ℝ) + 1) / q := by ring
      exact ⟨by linarith, by linarith [hadd]⟩
    · intro m
      obtain ⟨k, hk⟩ := hcong m
      refine ⟨k, ?_⟩
      have hθ : θ = (p : ℝ) / q + δ := by simp [δ]
      rw [hθ]
      linarith

/-- Periodic-function version of `Dynamics.exists_perm_sample_Icc_of_isCoprime`: for any
`1`-periodic map `h : ℝ → E`, there exist a permutation `σ : Fin q ≃ Fin q` and points
`ξ m ∈ [m / q, (m + 1) / q]` with `h (ξ m) = h (-(σ m) * θ)`. -/
theorem exists_perm_sample_Icc_periodic {E : Type*} {h : ℝ → E} (hper : Function.Periodic h 1)
    {θ : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : IsCoprime p (q : ℤ))
    (happrox : |(q : ℝ) * θ - (p : ℝ)| ≤ 1 / (q : ℝ)) :
    ∃ (σ : Fin q ≃ Fin q) (ξ : Fin q → ℝ),
      (∀ m : Fin q, ξ m ∈ Set.Icc ((m : ℝ) / q) (((m : ℝ) + 1) / q)) ∧
      (∀ m : Fin q, h (ξ m) = h (-((σ m : ℕ) : ℝ) * θ)) := by
  obtain ⟨σ, ξ, hIcc, hmod⟩ := exists_perm_sample_Icc_of_isCoprime hq hcop happrox
  refine ⟨σ, ξ, hIcc, fun m ↦ ?_⟩
  obtain ⟨k, hk⟩ := hmod m
  rw [hk, sub_eq_add_neg, add_comm (k : ℝ)]
  simpa only [neg_mul, zsmul_eq_mul, mul_one] using hper.zsmul k (-(((σ m : ℕ) : ℝ) * θ))

/-! ### Rational and Irrational Denjoy--Koksma Inequalities -/

private lemma subinterval_endpoints_mem {q : ℕ} (hq : 0 < q) (m : Fin q) :
    0 ≤ ((m : ℕ) : ℝ) / q ∧
      ((m : ℕ) : ℝ) / q ≤ (((m : ℕ) + 1 : ℕ) : ℝ) / q ∧
      (((m : ℕ) + 1 : ℕ) : ℝ) / q ≤ 1 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  exact ⟨div_nonneg (Nat.cast_nonneg _) hq_pos.le,
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hq_pos.le,
    (div_le_one hq_pos).mpr (by exact_mod_cast m.isLt)⟩

private lemma subinterval_width_eq {q : ℕ} (hq : 0 < q) (m : Fin q) :
    (((m : ℕ) + 1 : ℕ) : ℝ) / q - ((m : ℕ) : ℝ) / q = 1 / (q : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  push_cast
  field_simp [hq_ne]
  ring

private lemma intervalIntegral_eq_sum_range_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ → E} (hh : IntervalIntegrable h volume 0 1) {q : ℕ}
    (hq : 0 < q) :
    ∀ k ≤ q, ∫ t in (0 : ℝ)..((k : ℝ) / q), h t =
      ∑ m ∈ Finset.range k, ∫ t in ((m : ℝ) / q)..(((m + 1 : ℕ) : ℝ) / q), h t := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ q := Nat.le_of_succ_le hk
    rw [Finset.sum_range_succ, ← ih hk_le]
    have h1 : IntervalIntegrable h volume 0 ((k : ℝ) / q) := by
      refine hh.mono_set ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩
        ⟨div_nonneg (Nat.cast_nonneg _) hq_pos.le,
          (div_le_one hq_pos).mpr (by exact_mod_cast hk_le)⟩
    have h2 : IntervalIntegrable h volume ((k : ℝ) / q) (((k + 1 : ℕ) : ℝ) / q) := by
      refine hh.mono_set ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.uIcc_subset_Icc
        ⟨div_nonneg (Nat.cast_nonneg _) hq_pos.le,
          (div_le_one hq_pos).mpr (by exact_mod_cast hk_le)⟩
        ⟨div_nonneg (Nat.cast_nonneg _) hq_pos.le,
          (div_le_one hq_pos).mpr (by exact_mod_cast hk)⟩
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

private lemma koksma_subinterval_integral_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ → E} (hbv_h : BoundedVariationOn h (Set.Icc 0 1))
    {q : ℕ} (hq : 0 < q) {ξ : Fin q → ℝ}
    (hξ_mem : ∀ m : Fin q, ξ m ∈ Set.Icc ((m : ℝ) / q) (((m : ℝ) + 1) / q))
    (m : Fin q) :
    ‖(q : ℝ) • ∫ t in ((m : ℕ) : ℝ) / q..(((m : ℕ) + 1 : ℕ) : ℝ) / q, (h (ξ m) - h t)‖ ≤
      (eVariationOn h (Set.Icc (((m : ℕ) : ℝ) / q) ((((m : ℕ) + 1 : ℕ) : ℝ) / q))).toReal := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  set a : ℝ := ((m : ℕ) : ℝ) / q
  set b : ℝ := (((m : ℕ) + 1 : ℕ) : ℝ) / q
  have ⟨ha0, hab, hb1⟩ := subinterval_endpoints_mem hq m
  have hbv_sub : BoundedVariationOn h (Set.Icc a b) := hbv_h.mono (Set.Icc_subset_Icc ha0 hb1)
  have hξm : ξ m ∈ Set.Icc a b := by
    simpa only [a, b, Nat.cast_add, Nat.cast_one] using hξ_mem m
  have hpt : ∀ t ∈ Set.uIoc a b,
      ‖h (ξ m) - h t‖ ≤ (eVariationOn h (Set.Icc a b)).toReal := by
    intro t ht
    have ht_mem : t ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at ht
      exact Set.Ioc_subset_Icc_self ht
    rw [← dist_eq_norm]
    exact hbv_sub.dist_le hξm ht_mem
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hba_abs : |b - a| = 1 / (q : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact subinterval_width_eq hq m
  rw [hba_abs] at hint_norm
  rw [norm_smul, Real.norm_of_nonneg hq_pos.le]
  calc (q : ℝ) * ‖∫ t in a..b, (h (ξ m) - h t)‖
      ≤ (q : ℝ) * ((eVariationOn h (Set.Icc a b)).toReal * (1 / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_norm hq_pos.le
    _ = (eVariationOn h (Set.Icc a b)).toReal := by field_simp [hq_ne]

/-- Rational-approximation Koksma inequality in any complete normed real vector space `E`:
if `f : ℝ → E` is `1`-periodic with bounded variation on `[0, 1]`, `0 < q`, `IsCoprime p q`,
and `|q * θ - p| ≤ 1 / q`, then
`‖∑ j ∈ Finset.range q, f (x - j * θ) - q • ∫ t in 0..1, f t‖ ≤ (eVariationOn f [0, 1]).toReal`. -/
theorem koksma_rational_approx_norm_le_eVariationOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hper : Function.Periodic f 1)
    (hbv : BoundedVariationOn f (Set.Icc 0 1)) {θ : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) (happrox : |(q : ℝ) * θ - (p : ℝ)| ≤ 1 / (q : ℝ)) (x : ℝ) :
    ‖∑ j ∈ Finset.range q, f (x - (j : ℝ) * θ) -
      (q : ℝ) • ∫ t in (0 : ℝ)..1, f t‖ ≤ (eVariationOn f (Set.Icc 0 1)).toReal := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  -- Step 1: Translate `f` by `x`, preserving periodicity, total variation, and integral.
  set h : ℝ → E := fun t ↦ f (x + t)
  have hper_h : Function.Periodic h 1 := fun t ↦ by
    dsimp only [h]
    rw [← add_assoc]
    exact hper (x + t)
  have hvar_eq : eVariationOn h (Set.Icc 0 1) = eVariationOn f (Set.Icc 0 1) :=
    eVariationOn_shift_Icc_of_periodic hper x
  have hbv_h : BoundedVariationOn h (Set.Icc 0 1) := by
    rw [BoundedVariationOn, hvar_eq]
    exact hbv
  have hint_h : IntervalIntegrable h volume 0 1 :=
    hbv_h.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one])
  have hint_eq : ∫ t in (0 : ℝ)..1, h t = ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral_shift_of_periodic hper x
  -- Step 2: Obtain the interval-pigeonhole permutation `σ` and sample points `ξ m`.
  obtain ⟨σ, ξ, hξ_mem, hξ_eq⟩ := exists_perm_sample_Icc_periodic hper_h hq hcop happrox
  have hsum_eq : ∑ j ∈ Finset.range q, f (x - (j : ℝ) * θ) = ∑ m : Fin q, h (ξ m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ f (x - (j : ℝ) * θ))]
    rw [← σ.sum_comp (fun j ↦ f (x - ((j : ℕ) : ℝ) * θ))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := (hξ_eq m).symm
    simpa only [h, neg_mul, sub_eq_add_neg] using hm
  -- Step 3: Split `∫ t in 0..1, f t` across `[m / q, (m + 1) / q]` and pair with `h (ξ m)`.
  have hint_split : ∫ t in (0 : ℝ)..1, f t =
      ∑ m : Fin q, ∫ t in ((m : ℕ) : ℝ) / q..(((m : ℕ) + 1 : ℕ) : ℝ) / q, h t := by
    rw [← hint_eq]
    have hsplit := intervalIntegral_eq_sum_range_div hint_h hq q le_rfl
    rw [div_self hq_ne] at hsplit
    rw [hsplit, ← Fin.sum_univ_eq_sum_range
      (fun m ↦ ∫ t in ((m : ℝ) / q)..(((m + 1 : ℕ) : ℝ) / q), h t)]
  have hdiff_eq : ∑ j ∈ Finset.range q, f (x - (j : ℝ) * θ) -
      (q : ℝ) • ∫ t in (0 : ℝ)..1, f t =
      ∑ m : Fin q, (q : ℝ) • ∫ t in ((m : ℕ) : ℝ) / q..(((m : ℕ) + 1 : ℕ) : ℝ) / q,
        (h (ξ m) - h t) := by
    rw [hsum_eq, hint_split, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    set a : ℝ := ((m : ℕ) : ℝ) / q
    set b : ℝ := (((m : ℕ) + 1 : ℕ) : ℝ) / q
    have ⟨ha0, hab, hb1⟩ := subinterval_endpoints_mem hq m
    have hint_sub : IntervalIntegrable h volume a b := by
      refine hint_h.mono_set ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.uIcc_subset_Icc ⟨ha0, hab.trans hb1⟩ ⟨ha0.trans hab, hb1⟩
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_sub,
      intervalIntegral.integral_const, smul_sub, subinterval_width_eq hq m,
      smul_smul, mul_one_div_cancel hq_ne, one_smul]
  -- Step 4: Bound each subinterval integral by local variation and sum over `m : Fin q`.
  have hvar_sum : ∑ m : Fin q,
      (eVariationOn h (Set.Icc (((m : ℕ) : ℝ) / q) ((((m : ℕ) + 1 : ℕ) : ℝ) / q))).toReal =
      (eVariationOn f (Set.Icc 0 1)).toReal := by
    have hmono : Monotone (fun i : ℕ ↦ (i : ℝ) / q) :=
      fun i j hij ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hq_pos.le
    have hesum := eVariationOn.sum' h hmono (n := q)
    simp only [Nat.cast_zero, zero_div, div_self hq_ne] at hesum
    have hfin : ∀ i ∈ Finset.range q,
        eVariationOn h (Set.Icc ((i : ℝ) / q) (((i + 1 : ℕ) : ℝ) / q)) ≠ ⊤ := by
      intro i hi
      have hi_lt : i < q := Finset.mem_range.mp hi
      have hsub : Set.Icc ((i : ℝ) / q) (((i + 1 : ℕ) : ℝ) / q) ⊆ Set.Icc 0 1 :=
        Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hq_pos.le)
          ((div_le_one hq_pos).mpr (by exact_mod_cast hi_lt))
      exact ne_top_of_le_ne_top hbv_h (eVariationOn.mono h hsub)
    rw [Fin.sum_univ_eq_sum_range (fun i ↦
      (eVariationOn h (Set.Icc ((i : ℝ) / q) (((i + 1 : ℕ) : ℝ) / q))).toReal)]
    rw [← ENNReal.toReal_sum hfin, hesum, hvar_eq]
  calc ‖∑ j ∈ Finset.range q, f (x - (j : ℝ) * θ) - (q : ℝ) • ∫ t in (0 : ℝ)..1, f t‖
      = ‖∑ m : Fin q, (q : ℝ) • ∫ t in ((m : ℕ) : ℝ) / q..(((m : ℕ) + 1 : ℕ) : ℝ) / q,
          (h (ξ m) - h t)‖ := by rw [hdiff_eq]
    _ ≤ ∑ m : Fin q,
          ‖(q : ℝ) • ∫ t in ((m : ℕ) : ℝ) / q..(((m : ℕ) + 1 : ℕ) : ℝ) / q,
            (h (ξ m) - h t)‖ := norm_sum_le _ _
    _ ≤ ∑ m : Fin q,
          (eVariationOn h (Set.Icc (((m : ℕ) : ℝ) / q) ((((m : ℕ) + 1 : ℕ) : ℝ) / q))).toReal :=
        Finset.sum_le_sum fun m _ ↦ koksma_subinterval_integral_bound hbv_h hq hξ_mem m
    _ = (eVariationOn f (Set.Icc 0 1)).toReal := hvar_sum

/-- Rational-approximation Koksma inequality for real-valued `1`-periodic functions of bounded
variation on `[0, 1]`:
`|∑ j ∈ Finset.range q, f (x - j * θ) - q * ∫ t in 0..1, f t| ≤ (eVariationOn f [0, 1]).toReal`. -/
theorem koksma_rational_approx_le_eVariationOn {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hbv : BoundedVariationOn f (Set.Icc 0 1)) {θ : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) (happrox : |(q : ℝ) * θ - (p : ℝ)| ≤ 1 / (q : ℝ)) (x : ℝ) :
    |∑ j ∈ Finset.range q, f (x - (j : ℝ) * θ) - (q : ℝ) * ∫ t in (0 : ℝ)..1, f t| ≤
      (eVariationOn f (Set.Icc 0 1)).toReal := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using
    koksma_rational_approx_norm_le_eVariationOn hper hbv hq hcop happrox x

/-- Irrational Denjoy--Koksma inequality in any complete normed real vector space `E` along
the continued-fraction return times `q_n = convDen (Int.fract θ) n`. -/
theorem denjoyKoksma_norm_le_eVariationOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hper : Function.Periodic f 1)
    (hbv : BoundedVariationOn f (Set.Icc 0 1)) {θ : ℝ} (hθ : Irrational θ) (n : ℕ) (x : ℝ) :
    ‖∑ j ∈ Finset.range (convDen (Int.fract θ) n), f (x - (j : ℝ) * θ) -
      (convDen (Int.fract θ) n : ℝ) • ∫ t in (0 : ℝ)..1, f t‖ ≤
      (eVariationOn f (Set.Icc 0 1)).toReal :=
  koksma_rational_approx_norm_le_eVariationOn hper hbv
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_convDen_fract hθ n))
    (isCoprime_shift_convNum_convDen_fract θ n)
    (convDen_fract_mul_sub_abs_le hθ n) x

/-- Irrational Denjoy--Koksma inequality for real-valued `1`-periodic functions of bounded
variation on `[0, 1]`. -/
theorem denjoyKoksma_le_eVariationOn {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hbv : BoundedVariationOn f (Set.Icc 0 1)) {θ : ℝ} (hθ : Irrational θ) (n : ℕ) (x : ℝ) :
    |∑ j ∈ Finset.range (convDen (Int.fract θ) n), f (x - (j : ℝ) * θ) -
      (convDen (Int.fract θ) n : ℝ) * ∫ t in (0 : ℝ)..1, f t| ≤
      (eVariationOn f (Set.Icc 0 1)).toReal := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using
    denjoyKoksma_norm_le_eVariationOn hper hbv hθ n x

/-- Complex-valued Denjoy--Koksma inequality along continued-fraction return times
`q_n = convDen (Int.fract θ) n`. -/
theorem denjoyKoksma_complex_le {g : ℝ → ℂ} (hper : Function.Periodic g 1)
    (hbv : BoundedVariationOn g (Set.Icc 0 1)) {θ : ℝ} (hθ : Irrational θ) (n : ℕ) (x : ℝ) :
    ‖∑ j ∈ Finset.range (convDen (Int.fract θ) n), g (x - (j : ℝ) * θ) -
      (convDen (Int.fract θ) n : ℂ) * ∫ t in (0 : ℝ)..1, g t‖ ≤
      (eVariationOn g (Set.Icc 0 1)).toReal := by
  simpa only [Complex.real_smul, Complex.ofReal_natCast] using
    denjoyKoksma_norm_le_eVariationOn hper hbv hθ n x

/-! ### `C^1` Bounded-Variation Criterion and Non-Vacuity Witness -/

/-- A differentiable function on `ℝ` with continuous derivative is Lipschitz on every compact
interval `[a, b]`. -/
theorem lipschitzOnWith_of_continuous_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hd : Differentiable ℝ f) (hc : Continuous (deriv f)) (a b : ℝ) :
    ∃ C : NNReal, LipschitzOnWith C f (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.comp hc).continuousOn (s := Set.Icc a b)
  refine ⟨Real.toNNReal (max M 0), ?_⟩
  refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hd x) ?_
  intro x hx
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
  simpa only [Function.comp_apply, norm_norm] using (hM x hx).trans (le_max_left M 0)

/-- Every `ContDiff ℝ 1` function `f : ℝ → E` has bounded variation on any compact interval
`[a, b]`. -/
theorem boundedVariationOn_Icc_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    BoundedVariationOn f (Set.Icc a b) := by
  obtain ⟨C, hLip⟩ := lipschitzOnWith_of_continuous_deriv hf.differentiable_one
    hf.continuous_deriv_one a b
  exact hLip.comp_boundedVariationOn (Set.mapsTo_id _) (BoundedVariationOn.id_Icc a b)

/-- Non-vacuity witness: the `1`-periodic `C^1` observable `t ↦ Real.cos (2 * Real.pi * t)` at
the irrational rotation `θ = √2` satisfies the Denjoy--Koksma hypotheses and bound. -/
theorem denjoyKoksma_cos_sqrt_two_witness (n : ℕ) (x : ℝ) :
    |∑ j ∈ Finset.range (convDen (Int.fract (√2)) n),
      Real.cos (2 * Real.pi * (x - (j : ℝ) * √2)) -
      (convDen (Int.fract (√2)) n : ℝ) * ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t)| ≤
      (eVariationOn (fun t ↦ Real.cos (2 * Real.pi * t)) (Set.Icc 0 1)).toReal := by
  let f : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * t)
  have hper : Function.Periodic f 1 := fun t ↦ by
    simp only [f]
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hC1 : ContDiff ℝ 1 f := by
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  exact denjoyKoksma_le_eVariationOn hper (boundedVariationOn_Icc_of_contDiff hC1 0 1)
    irrational_sqrt_two n x

end Dynamics
