/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P2.ExpSchwartzReal

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

/-!
# Kernel Characterization, Open Surjectivity, and Quotient Schauder Bases for $\Phi_L$

Completes the fiber-level theory of the periodization operator
$\Phi_L : \mathcal{S}_E(\mathbb{R}) \to C^\infty(\mathbb{R}/L\mathbb{Z})$ on
`ExpSchwartzReal`:

1. **Exact kernel theorem**:
   `ker(periodizeCLM L) = range(diffOpCLM L) = closure(range(diffOpCLM L))`, proved by explicit
   causal/anti-causal cumulative summation
   $g(u) = \sum_{n=0}^{\infty} f(u + n L) = -\sum_{n=1}^{\infty} f(u - n L)$.
2. **Smooth compactly supported periodic partition of unity & continuous right inverse**:
   `exists_smooth_compactSupport_partition`, `periodizeRightInverseCLM`,
   `periodizeCLM_rightInverse`, `periodizeCLM_surjective`, `periodizeCLM_isOpenMap`, and the
   canonical topological linear isomorphism
   `periodizeQuotientEquiv : ExpSchwartzReal ⧸ ker(periodizeCLM L) ≃L[ℂ] SmoothPeriodic L`.
3. **Quotient Schauder bases and topological freeness**:
   - `isAbsoluteBasis_quotientFourierBasis`: absolute Schauder basis of the quotient
     $\mathcal{S}_E(\mathbb{R}) / \ker(\Phi_L)$.
   - `isUnconditionalBasis_strongDual_quotientFourierCoord`: unconditional Schauder basis of the
     strong dual $(\mathcal{S}_E(\mathbb{R}) / \ker(\Phi_L))'_\beta$.
   - `isTopologicallyFree_quotientFourierCoord`: topological freeness of the Mellin
     point-evaluation functionals.

## Main declarations

- `PeriodicSchauder.Monogenic.ExpSchwartzReal.exists_diffOpCLM_eq_of_periodizeCLM_eq_zero`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.ker_periodizeCLM_eq_range_diffOpCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.ker_periodizeCLM_eq_closure_range_diffOpCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.exists_smooth_compactSupport_partition`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.periodizeRightInverseCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.periodizeCLM_rightInverse`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.periodizeCLM_surjective`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.periodizeCLM_isOpenMap`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.periodizeQuotientEquiv`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.quotientFourierBasis`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.quotientFourierCoord`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.isAbsoluteBasis_quotientFourierBasis`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.isUnconditionalBasis_strongDual_quotientFourierCoord`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.isTopologicallyFree_quotientFourierCoord`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff NNReal

namespace PeriodicSchauder.Monogenic

namespace ExpSchwartzReal

section KernelAndQuotient

variable {L : ℝ}

/-! ### 1. Exact kernel theorem $\ker(\Phi_L) = \mathrm{range}(I - T_L)$ -/

/-- **Explicit inversion of `id - T_L` on `ker(Φ_L)`**: for any `f ∈ ker(periodizeCLM L)`, the
one-sided causal sum `g(x) = ∑' n : ℕ, f (x + n * L)` equals the negative anti-causal sum
`- ∑' n : ℕ, f (x - (n + 1) * L)`, belongs to `ExpSchwartzReal`, and satisfies
`diffOpCLM L g = f`. -/
theorem exists_diffOpCLM_eq_of_periodizeCLM_eq_zero [hL : Fact (0 < L)]
    {f : ExpSchwartzReal} (hf : periodizeCLM (L := L) f = 0) :
    ∃ g : ExpSchwartzReal, diffOpCLM L g = f := by
  have hsum_int_fn : ∀ (k : ℕ) (x : ℝ),
      Summable (fun n : ℤ ↦ iteratedDeriv k f (x + (n : ℝ) * L)) := fun k x ↦
    Summable.of_norm_bounded
      ((summable_exp_neg_shift hL.out zero_lt_one x).mul_left (expSeminorm 1 k f))
      fun n ↦ by
        simpa [Nat.cast_one, neg_one_mul] using
          norm_iteratedDeriv_le_exp_neg 1 k f (x + (n : ℝ) * L)
  have hpos_sum : ∀ (k : ℕ) (x : ℝ),
      Summable (fun n : ℕ ↦ iteratedDeriv k f (x + (n : ℝ) * L)) := fun k x ↦
    (summable_int_iff_summable_nat_and_neg.mp (hsum_int_fn k x)).1.congr fun _ ↦ by simp
  have hcausal_eq : ∀ (k : ℕ) (x : ℝ),
      (∑' n : ℕ, iteratedDeriv k f (x + (n : ℝ) * L)) =
        -(∑' n : ℕ, iteratedDeriv k f (x + (-(n + 1 : ℕ) : ℤ) * L)) := fun k x ↦ by
    have hzero : ∑' n : ℤ, iteratedDeriv k f (x + (n : ℝ) * L) = 0 := by
      have hd := congr_fun (iteratedDeriv_tsum_periodize hL.out f k) x
      have hfn0 : (fun y : ℝ ↦ ∑' n : ℤ, f (y + (n : ℝ) * L)) = 0 := by
        ext y
        have hy := congr_arg (fun u : SmoothPeriodic L ↦ u y) hf
        simpa [periodizeCLM_apply] using hy
      rw [hfn0, iteratedDeriv_const_zero] at hd
      exact hd.symm
    have hsplit := tsum_int_eq_nat_add_neg_succ (hsum_int_fn k x)
    rw [hzero] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit.symm
  have hderiv_g : ∀ (k : ℕ) (x : ℝ),
      HasDerivAt (fun y : ℝ ↦ ∑' n : ℕ, iteratedDeriv k f (y + (n : ℝ) * L))
        (∑' n : ℕ, iteratedDeriv (k + 1) f (x + (n : ℝ) * L)) x := fun k x ↦ by
    set R : ℝ := |x| + 1
    have hbound : ∀ (j : ℕ) (n : ℕ) (y : ℝ), y ∈ Set.Ioo (x - 1) (x + 1) →
        ‖iteratedDeriv j f (y + (n : ℝ) * L)‖ ≤
          (expSeminorm 1 j f * Real.exp R) * (Real.exp (-L)) ^ n := fun j n y hy ↦ by
      have hyR : |y| ≤ R := by
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2, le_abs_self x, neg_abs_le x]
      have htri : (n : ℝ) * L - R ≤ |y + (n : ℝ) * L| := by
        have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) * L) (-y)
        rw [sub_neg_eq_add, add_comm, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
          abs_of_pos hL.out, abs_neg] at h1
        linarith
      have hraw := norm_iteratedDeriv_le_exp_neg 1 j f (y + (n : ℝ) * L)
      simp only [Nat.cast_one, one_mul] at hraw
      calc ‖iteratedDeriv j f (y + (n : ℝ) * L)‖
          ≤ expSeminorm 1 j f * Real.exp (-|y + (n : ℝ) * L|) := hraw
        _ ≤ expSeminorm 1 j f * Real.exp (R + (n : ℝ) * (-L)) := by
            gcongr
            linarith
        _ = (expSeminorm 1 j f * Real.exp R) * (Real.exp (-L)) ^ n := by
            rw [Real.exp_add, Real.exp_nat_mul]; ring
    have hq1 : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hL.out]
    have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-L)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hq1
    have hmem : x ∈ Set.Ioo (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℕ ↦ (expSeminorm 1 (k + 1) f * Real.exp R) * (Real.exp (-L)) ^ n)
      (t := Set.Ioo (x - 1) (x + 1)) (hgeom.mul_left _) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ ?_) (fun n y hy ↦ hbound (k + 1) n y hy) hmem (hpos_sum k x) hmem
    rw [iteratedDeriv_succ]
    have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) (y + (n : ℝ) * L))
        (y + (n : ℝ) * L) :=
      (f.differentiable_iteratedDeriv k _).hasDerivAt
    have hadd : HasDerivAt (fun z : ℝ ↦ z + (n : ℝ) * L) 1 y := (hasDerivAt_id' y).add_const _
    simpa only [one_smul, Function.comp_def] using hd.scomp y hadd
  have hiter_g : ∀ k : ℕ,
      iteratedDeriv k (fun y : ℝ ↦ ∑' n : ℕ, f (y + (n : ℝ) * L)) =
        fun y : ℝ ↦ ∑' n : ℕ, iteratedDeriv k f (y + (n : ℝ) * L) := fun k ↦ by
    induction k with
    | zero => ext y; simp [iteratedDeriv_zero]
    | succ k ih => ext y; rw [iteratedDeriv_succ, ih]; exact (hderiv_g k y).deriv
  have hsmooth_g : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ ∑' n : ℕ, f (y + (n : ℝ) * L)) := by
    refine contDiff_top_of_forall_differentiable_iteratedDeriv fun k ↦ ?_
    rw [hiter_g k]
    exact fun y ↦ (hderiv_g k y).differentiableAt
  have hdecay_g : ∀ (k m : ℕ), ∃ C : ℝ, ∀ x : ℝ,
      Real.exp ((k : ℝ) * |x|) *
        ‖iteratedDeriv m (fun y : ℝ ↦ ∑' n : ℕ, f (y + (n : ℝ) * L)) x‖ ≤ C := by
    intro k m
    set q : ℝ := Real.exp (-L)
    have hq1 : q < 1 := by rw [Real.exp_lt_one_iff]; linarith [hL.out]
    have hgeom : Summable (fun n : ℕ ↦ q ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hq1
    refine ⟨expSeminorm (k + 1) m f * (1 - q)⁻¹, fun x ↦ ?_⟩
    rw [hiter_g m]
    dsimp only
    rcases le_or_gt (0 : ℝ) x with hx | hx
    · have hterm : ∀ n : ℕ, ‖iteratedDeriv m f (x + (n : ℝ) * L)‖ ≤
          expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * |x|)) * q ^ n := fun n ↦ by
        have hnn : 0 ≤ x + (n : ℝ) * L := add_nonneg hx (mul_nonneg (Nat.cast_nonneg n) hL.out.le)
        have hraw := norm_iteratedDeriv_le_exp_neg (k + 1) m f (x + (n : ℝ) * L)
        rw [abs_of_nonneg hnn] at hraw
        rw [abs_of_nonneg hx]
        calc ‖iteratedDeriv m f (x + (n : ℝ) * L)‖
            ≤ expSeminorm (k + 1) m f *
                Real.exp (-(((k + 1 : ℕ) : ℝ) * (x + (n : ℝ) * L))) := hraw
          _ ≤ expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * x) + (n : ℝ) * (-L)) := by
              gcongr
              push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) hL.out.le]
          _ = expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * x)) * q ^ n := by
              rw [Real.exp_add, Real.exp_nat_mul]; ring
      have hsn : Summable (fun n : ℕ ↦ ‖iteratedDeriv m f (x + (n : ℝ) * L)‖) :=
        (hgeom.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
      have hle : ‖∑' n : ℕ, iteratedDeriv m f (x + (n : ℝ) * L)‖ ≤
          expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * |x|)) * (1 - q)⁻¹ := by
        calc ‖∑' n : ℕ, iteratedDeriv m f (x + (n : ℝ) * L)‖
            ≤ ∑' n : ℕ, ‖iteratedDeriv m f (x + (n : ℝ) * L)‖ := norm_tsum_le_tsum_norm hsn
          _ ≤ ∑' n : ℕ, (expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * |x|))) * q ^ n :=
              hsn.tsum_le_tsum hterm (hgeom.mul_left _)
          _ = (expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * |x|))) * (1 - q)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq1]
      calc Real.exp ((k : ℝ) * |x|) * ‖∑' n : ℕ, iteratedDeriv m f (x + (n : ℝ) * L)‖
          ≤ Real.exp ((k : ℝ) * |x|) *
              (expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * |x|)) * (1 - q)⁻¹) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = expSeminorm (k + 1) m f * (1 - q)⁻¹ := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    · rw [hcausal_eq m x, norm_neg]
      have hterm : ∀ n : ℕ, ‖iteratedDeriv m f (x + (-(n + 1 : ℕ) : ℤ) * L)‖ ≤
          expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * |x|)) * q ^ n := fun n ↦ by
        have hnp : x + (-(n + 1 : ℕ) : ℤ) * L ≤ 0 := by
          push_cast; linarith [mul_nonneg (Nat.cast_nonneg n) hL.out.le, hL.out]
        have hraw := norm_iteratedDeriv_le_exp_neg (k + 1) m f (x + (-(n + 1 : ℕ) : ℤ) * L)
        rw [abs_of_nonpos hnp] at hraw
        rw [abs_of_neg hx]
        calc ‖iteratedDeriv m f (x + (-(n + 1 : ℕ) : ℤ) * L)‖
            ≤ expSeminorm (k + 1) m f *
                Real.exp (-(((k + 1 : ℕ) : ℝ) * -(x + (-(n + 1 : ℕ) : ℤ) * L))) := hraw
          _ ≤ expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * (-x)) + (n : ℝ) * (-L)) := by
              gcongr
              push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) hL.out.le, hL.out]
          _ = expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * (-x))) * q ^ n := by
              rw [Real.exp_add, Real.exp_nat_mul]; ring
      have hsn : Summable (fun n : ℕ ↦ ‖iteratedDeriv m f (x + (-(n + 1 : ℕ) : ℤ) * L)‖) :=
        (hgeom.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
      have hle : ‖∑' n : ℕ, iteratedDeriv m f (x + (-(n + 1 : ℕ) : ℤ) * L)‖ ≤
          expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * |x|)) * (1 - q)⁻¹ := by
        calc ‖∑' n : ℕ, iteratedDeriv m f (x + (-(n + 1 : ℕ) : ℤ) * L)‖
            ≤ ∑' n : ℕ, ‖iteratedDeriv m f (x + (-(n + 1 : ℕ) : ℤ) * L)‖ :=
              norm_tsum_le_tsum_norm hsn
          _ ≤ ∑' n : ℕ, (expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * |x|))) * q ^ n :=
              hsn.tsum_le_tsum hterm (hgeom.mul_left _)
          _ = (expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * |x|))) * (1 - q)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq1]
      calc Real.exp ((k : ℝ) * |x|) * ‖∑' n : ℕ, iteratedDeriv m f (x + (-(n + 1 : ℕ) : ℤ) * L)‖
          ≤ Real.exp ((k : ℝ) * |x|) *
              (expSeminorm (k + 1) m f * Real.exp (-((k : ℝ) * |x|)) * (1 - q)⁻¹) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = expSeminorm (k + 1) m f * (1 - q)⁻¹ := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
  refine ⟨⟨fun y ↦ ∑' n : ℕ, f (y + (n : ℝ) * L), hsmooth_g, hdecay_g⟩, ?_⟩
  ext x
  change (∑' n : ℕ, f (x + (n : ℝ) * L)) - (∑' n : ℕ, f (x + L + (n : ℝ) * L)) = f x
  have hsum0 : Summable (fun n : ℕ ↦ f (x + (n : ℝ) * L)) := by
    simpa [iteratedDeriv_zero] using hpos_sum 0 x
  rw [hsum0.tsum_eq_zero_add]
  have htail :
      (∑' n : ℕ, f (x + ((n + 1 : ℕ) : ℝ) * L)) = ∑' n : ℕ, f (x + L + (n : ℝ) * L) := by
    congr 1; ext n; push_cast; congr 1; ring
  rw [htail]
  simp

/-- **Exact kernel theorem**: `ker(periodizeCLM L) = range(diffOpCLM L)`, so `range(diffOpCLM L)`
is already closed in `ExpSchwartzReal`. -/
theorem ker_periodizeCLM_eq_range_diffOpCLM [hL : Fact (0 < L)] :
    LinearMap.ker (periodizeCLM (L := L)).toLinearMap =
      LinearMap.range (diffOpCLM L).toLinearMap := by
  ext f
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  exact ⟨exists_diffOpCLM_eq_of_periodizeCLM_eq_zero,
    fun ⟨g, hg⟩ ↦ hg ▸ periodizeCLM_comp_diffOpCLM g⟩

/-- The closure of the linear subspace generated by `{f - T_L f}` coincides with
`ker(periodizeCLM L)`. -/
theorem ker_periodizeCLM_eq_closure_range_diffOpCLM [hL : Fact (0 < L)] :
    (LinearMap.ker (periodizeCLM (L := L)).toLinearMap : Set ExpSchwartzReal) =
      closure (LinearMap.range (diffOpCLM L).toLinearMap : Set ExpSchwartzReal) := by
  rw [← ker_periodizeCLM_eq_range_diffOpCLM (L := L)]
  have hclosed :
      IsClosed (LinearMap.ker (periodizeCLM (L := L)).toLinearMap : Set ExpSchwartzReal) :=
    isClosed_singleton.preimage (periodizeCLM (L := L)).continuous
  exact hclosed.closure_eq.symm

/-! ### 2. Smooth periodic partition of unity, right inverse, surjectivity, and openness -/

/-- A smooth compactly supported window function `ψ : ℝ → ℝ` with `∑' n : ℤ, ψ(x + n * L) = 1`
for every `x : ℝ`. -/
theorem exists_smooth_compactSupport_partition (hL : 0 < L) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      ∀ x : ℝ, ∑' n : ℤ, ψ (x + (n : ℝ) * L) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨L / 2, L, by linarith, by linarith⟩
  have hb_supp : ∀ y : ℝ, L ≤ |y| → b y = 0 := fun y hy ↦ by
    apply b.zero_of_le_dist
    simpa [Real.dist_eq, sub_zero] using hy
  have hb_nonneg : ∀ y : ℝ, 0 ≤ b y := fun _ ↦ b.nonneg
  have hb_one : ∀ y : ℝ, |y| ≤ L / 2 → b y = 1 := fun y hy ↦ by
    apply b.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hy
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℤ, b (x + (n : ℝ) * L)
  have hS_locfin : ∀ x₀ : ℝ, ∃ F : Finset ℤ, ∀ x ∈ Set.Ioo (x₀ - L) (x₀ + L),
      S x = ∑ n ∈ F, b (x + (n : ℝ) * L) := fun x₀ ↦ by
    set N : ℤ := ⌈(|x₀| + 2 * L) / L⌉ + 1
    refine ⟨Finset.Icc (-N) N, fun x hx ↦ ?_⟩
    refine tsum_eq_sum fun n hn ↦ ?_
    apply hb_supp
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    have hx_le : |x| < |x₀| + L := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, le_abs_self x₀, neg_abs_le x₀]
    have hN_gt : (|x₀| + 2 * L) / L < (N : ℝ) := by
      have hceil : (|x₀| + 2 * L) / L ≤ (⌈(|x₀| + 2 * L) / L⌉ : ℝ) := Int.le_ceil _
      have hN_cast : (N : ℝ) = (⌈(|x₀| + 2 * L) / L⌉ : ℝ) + 1 := by
        dsimp only [N]; push_cast; ring
      linarith
    have hNL : |x₀| + 2 * L < (N : ℝ) * L := (div_lt_iff₀ hL).mp hN_gt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < (|x₀| + 2 * L) / L := by positivity
      linarith
    have hn_abs : (N : ℝ) < |(n : ℝ)| := by
      rcases hn with hlt | hgt
      · have : (n : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (N : ℝ) < (n : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * L) (-x)
    rw [sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hL, abs_neg] at htri
    nlinarith
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    obtain ⟨F, hF⟩ := hS_locfin x₀
    have hsum_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ ∑ n ∈ F, b (x + (n : ℝ) * L)) :=
      ContDiff.sum fun n _ ↦ b.contDiff.comp (contDiff_id.add contDiff_const)
    refine hsum_smooth.contDiffAt.congr_of_eventuallyEq ?_
    have hnhds : Set.Ioo (x₀ - L) (x₀ + L) ∈ 𝓝 x₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    exact Filter.eventually_of_mem hnhds (fun x hx ↦ hF x hx)
  have hS_pos : ∀ x : ℝ, 1 ≤ S x := fun x ↦ by
    set n₀ : ℤ := -round (x / L)
    have hdist : |x + (n₀ : ℝ) * L| ≤ L / 2 := by
      have hround := abs_sub_round (x / L)
      have heq : x + (n₀ : ℝ) * L = (x / L - (round (x / L) : ℝ)) * L := by
        dsimp only [n₀]; push_cast; field_simp [hL.ne']; ring
      rw [heq, abs_mul, abs_of_pos hL]
      nlinarith
    have hb1 : b (x + (n₀ : ℝ) * L) = 1 := hb_one _ hdist
    set N : ℤ := ⌈(|x| + 2 * L) / L⌉ + 1
    have hsum : Summable (fun n : ℤ ↦ b (x + (n : ℝ) * L)) := by
      refine summable_of_ne_finset_zero (s := Finset.Icc (-N) N) fun n hn ↦ ?_
      apply hb_supp
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      have hN_gt : (|x| + 2 * L) / L < (N : ℝ) := by
        have hceil : (|x| + 2 * L) / L ≤ (⌈(|x| + 2 * L) / L⌉ : ℝ) := Int.le_ceil _
        have hN_cast : (N : ℝ) = (⌈(|x| + 2 * L) / L⌉ : ℝ) + 1 := by
          dsimp only [N]; push_cast; ring
        linarith
      have hNL : |x| + 2 * L < (N : ℝ) * L := (div_lt_iff₀ hL).mp hN_gt
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have : 0 < (|x| + 2 * L) / L := by positivity
        linarith
      have hn_abs : (N : ℝ) < |(n : ℝ)| := by
        rcases hn with hlt | hgt
        · have : (n : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (N : ℝ) < (n : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * L) (-x)
      rw [sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hL, abs_neg] at htri
      nlinarith
    calc (1 : ℝ) = b (x + (n₀ : ℝ) * L) := hb1.symm
      _ ≤ ∑' n : ℤ, b (x + (n : ℝ) * L) := hsum.le_tsum n₀ fun _ _ ↦ hb_nonneg _
  have hS_per : Function.Periodic S L := fun x ↦ by
    dsimp only [S]
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ b (x + (n : ℝ) * L))]
    congr 1; ext n
    change b (x + L + (n : ℝ) * L) = b (x + ((n + 1 : ℤ) : ℝ) * L)
    push_cast; congr 1; ring
  have hS_ne : ∀ x : ℝ, S x ≠ 0 := fun x ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (hS_pos x))
  refine ⟨fun x ↦ b x / S x, ?_, ?_, fun x ↦ ?_⟩
  · have : (fun x ↦ b x / S x) = fun x ↦ b x * (S x)⁻¹ := by ext x; rw [div_eq_mul_inv]
    rw [this]
    exact b.contDiff.mul (hS_smooth.inv hS_ne)
  · have : (fun x ↦ b x / S x) = fun x ↦ b x * (S x)⁻¹ := by ext x; rw [div_eq_mul_inv]
    rw [this]
    exact b.hasCompactSupport.mul_right
  · have hper_n : ∀ n : ℤ, S (x + (n : ℝ) * L) = S x := fun n ↦ hS_per.int_mul n x
    simp_rw [hper_n, div_eq_mul_inv, tsum_mul_right]
    exact mul_inv_cancel₀ (hS_ne x)

/-- Continuous linear right inverse `SmoothPeriodic L →L[ℂ] ExpSchwartzReal` of `periodizeCLM L`,
constructed by multiplying by a smooth compactly supported partition-of-unity window `ψ`. -/
noncomputable def periodizeRightInverseCLM [hL : Fact (0 < L)] :
    SmoothPeriodic L →L[ℂ] ExpSchwartzReal :=
  let ψ := (exists_smooth_compactSupport_partition hL.out).choose
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (exists_smooth_compactSupport_partition hL.out).choose_spec.1
  have hψ_supp : HasCompactSupport ψ :=
    (exists_smooth_compactSupport_partition hL.out).choose_spec.2.1
  let ψC : ℝ → ℂ := fun x ↦ (ψ x : ℂ)
  have hψC_smooth : ContDiff ℝ (⊤ : ℕ∞) ψC := Complex.ofRealCLM.contDiff.comp hψ_smooth
  have hψC_supp : HasCompactSupport ψC := hψ_supp.comp_left Complex.ofReal_zero
  let toLin : SmoothPeriodic L →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := fun h ↦ ofCompactSupport (fun x ↦ ψC x * h x)
        (hψC_smooth.mul h.smooth) hψC_supp.mul_right
      map_add' := fun h₁ h₂ ↦ by
        ext x
        change ψC x * (h₁ x + h₂ x) = ψC x * h₁ x + ψC x * h₂ x
        ring
      map_smul' := fun c h ↦ by
        ext x
        change ψC x * (c * h x) = c * (ψC x * h x)
        ring }
  have hbound : ∀ k n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SmoothPeriodic L,
      expSeminorm k n (toLin h) ≤ C * SmoothPeriodic.ckSeminorm hL.out n h := by
    intro k n
    have hψ_bd : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ,
        Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv j ψC x‖ ≤ M := fun j ↦ by
      have hcs :
          HasCompactSupport (fun x : ℝ ↦ Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv j ψC x‖) :=
        (hasCompactSupport_iteratedDeriv hψC_supp j).norm.mul_left
      have hcont : Continuous (fun x : ℝ ↦ Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv j ψC x‖) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
          ((contDiff_iteratedDeriv_of_smooth hψC_smooth j).continuous.norm)
      obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
      refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
      have hnn : 0 ≤ Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv j ψC x‖ := by positivity
      have hxM : Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv j ψC x‖ ≤ M := by
        simpa [Real.norm_of_nonneg hnn] using hM x
      exact hxM.trans (le_max_left M 0)
    choose M hM_nn hM_le using hψ_bd
    set C : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * M j
    refine ⟨C, Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM_nn j), fun h ↦ ?_⟩
    refine expSeminorm_le_of_forall k n (toLin h) fun x ↦ ?_
    have hleib : iteratedDeriv n (fun y ↦ ψC y * h y) x =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * iteratedDeriv j ψC x *
          iteratedDeriv (n - j) h x := by
      have h1 := iteratedDeriv_mul (n := n) (x := x)
        (hψC_smooth.contDiffAt.of_le (mod_cast le_top))
        (h.smooth.contDiffAt.of_le (mod_cast le_top))
      change iteratedDeriv n (ψC * ⇑h) x = _
      simpa [mul_assoc] using h1
    change Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n (fun y ↦ ψC y * h y) x‖ ≤ _
    rw [hleib]
    calc Real.exp ((k : ℝ) * |x|) *
          ‖∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℂ) * iteratedDeriv j ψC x * iteratedDeriv (n - j) h x‖
        ≤ Real.exp ((k : ℝ) * |x|) *
            ∑ j ∈ Finset.range (n + 1),
              ‖(n.choose j : ℂ) * iteratedDeriv j ψC x * iteratedDeriv (n - j) h x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
      _ = ∑ j ∈ Finset.range (n + 1),
            Real.exp ((k : ℝ) * |x|) *
              ((n.choose j : ℝ) * ‖iteratedDeriv j ψC x‖ * ‖iteratedDeriv (n - j) h x‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]
      _ ≤ ∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℝ) * M j) * SmoothPeriodic.ckSeminorm hL.out n h := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hnj : n - j ≤ n := Nat.sub_le n j
          have hd_le : ‖iteratedDeriv (n - j) h x‖ ≤ SmoothPeriodic.ckSeminorm hL.out n h :=
            (SmoothPeriodic.norm_iteratedDeriv_le_derivSeminorm hL.out (n - j) h x).trans
              (SmoothPeriodic.derivSeminorm_le_ckSeminorm hL.out hnj h)
          calc Real.exp ((k : ℝ) * |x|) *
                ((n.choose j : ℝ) * ‖iteratedDeriv j ψC x‖ * ‖iteratedDeriv (n - j) h x‖)
              = (n.choose j : ℝ) * (Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv j ψC x‖) *
                  ‖iteratedDeriv (n - j) h x‖ := by ring
            _ ≤ (n.choose j : ℝ) * M j * SmoothPeriodic.ckSeminorm hL.out n h := by
                refine mul_le_mul ?_ hd_le (norm_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) (hM_nn j))
                exact mul_le_mul_of_nonneg_left (hM_le j x) (Nat.cast_nonneg _)
      _ = C * SmoothPeriodic.ckSeminorm hL.out n h := by rw [← Finset.sum_mul]
  { toLinearMap := toLin
    cont := (SmoothPeriodic.withSeminorms_ck (L := L)).continuous_of_isBounded
      withSeminorms toLin fun m ↦ by
        choose C hC_nn hC_le using hbound
        set Ctot : ℝ := ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (m + 1), C k n
        have hCtot_nn : 0 ≤ Ctot :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC_nn _ _
        refine ⟨{m}, ⟨Ctot, hCtot_nn⟩, fun h ↦ ?_⟩
        simp only [Seminorm.comp_apply, Finset.sup_singleton]
        change seminorm m (toLin h) ≤ Ctot * SmoothPeriodic.ckSeminorm hL.out m h
        rw [seminorm_apply]
        calc ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (m + 1), expSeminorm k n (toLin h)
            ≤ ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (m + 1),
                C k n * SmoothPeriodic.ckSeminorm hL.out n h :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦ hC_le k n h
          _ ≤ ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (m + 1),
                C k n * SmoothPeriodic.ckSeminorm hL.out m h :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n hn ↦
                mul_le_mul_of_nonneg_left
                  (SmoothPeriodic.monotone_ckSeminorm hL.out
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) h)
                  (hC_nn k n)
          _ = Ctot * SmoothPeriodic.ckSeminorm hL.out m h := by
              simp_rw [← Finset.sum_mul]; rfl }

/-- `periodizeRightInverseCLM` is a continuous linear right inverse of `periodizeCLM`:
`periodizeCLM (periodizeRightInverseCLM h) = h`. -/
theorem periodizeCLM_rightInverse [hL : Fact (0 < L)] (h : SmoothPeriodic L) :
    periodizeCLM (L := L) (periodizeRightInverseCLM (L := L) h) = h := by
  ext x
  change periodizeCLM (L := L) (periodizeRightInverseCLM (L := L) h) x = h x
  rw [periodizeCLM_apply]
  have hpart := (exists_smooth_compactSupport_partition hL.out).choose_spec.2.2 x
  set ψ := (exists_smooth_compactSupport_partition hL.out).choose
  have hterm : ∀ n : ℤ, (periodizeRightInverseCLM (L := L) h) (x + (n : ℝ) * L) =
      (ψ (x + (n : ℝ) * L) : ℂ) * h x := fun n ↦ by
    change (ψ (x + (n : ℝ) * L) : ℂ) * h (x + (n : ℝ) * L) = _
    rw [h.periodic.int_mul n x]
  simp_rw [hterm, tsum_mul_right]
  have hsum_ψ : Summable (fun n : ℤ ↦ ψ (x + (n : ℝ) * L)) := by
    have hψ_supp := (exists_smooth_compactSupport_partition hL.out).choose_spec.2.1
    obtain ⟨R, hR⟩ := hψ_supp.isBounded.subset_closedBall (0 : ℝ)
    set N : ℤ := ⌈(|x| + |R| + 1) / L⌉ + 1
    refine summable_of_ne_finset_zero (s := Finset.Icc (-N) N) fun n hn ↦ ?_
    by_contra hne
    have hmem : x + (n : ℝ) * L ∈ Metric.closedBall (0 : ℝ) R :=
      hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have htri := abs_sub_abs_le_abs_sub ((n : ℝ) * L) (-x)
    rw [sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hL.out, abs_neg] at htri
    have h1 : |(n : ℝ)| * L ≤ |x| + |R| := by linarith [le_abs_self R]
    have hN_gt : (|x| + |R| + 1) / L < (N : ℝ) := by
      have hceil : (|x| + |R| + 1) / L ≤ (⌈(|x| + |R| + 1) / L⌉ : ℝ) := Int.le_ceil _
      have hN_cast : (N : ℝ) = (⌈(|x| + |R| + 1) / L⌉ : ℝ) + 1 := by
        dsimp only [N]; push_cast; ring
      linarith
    have h2 : |(n : ℝ)| < (N : ℝ) := by
      have hNL : |x| + |R| + 1 < (N : ℝ) * L := (div_lt_iff₀ hL.out).mp hN_gt
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have hnum : 0 < |x| + |R| + 1 := by positivity
        exact lt_trans (div_pos hnum hL.out) hN_gt
      have hmul_lt : |(n : ℝ)| * L < (N : ℝ) * L := by linarith
      exact (mul_lt_mul_iff_left₀ hL.out).mp hmul_lt
    have habs := abs_lt.mp h2
    exact hn (Finset.mem_Icc.mpr ⟨by exact_mod_cast habs.1.le, by exact_mod_cast habs.2.le⟩)
  have hcast :
      (∑' n : ℤ, (ψ (x + (n : ℝ) * L) : ℂ)) = ((∑' n : ℤ, ψ (x + (n : ℝ) * L) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_tsum hsum_ψ).symm
  rw [hcast, hpart, Complex.ofReal_one, one_mul]

/-- Surjectivity of `periodizeCLM`. -/
theorem periodizeCLM_surjective [hL : Fact (0 < L)] :
    Function.Surjective (periodizeCLM (L := L)) :=
  fun h ↦ ⟨periodizeRightInverseCLM (L := L) h, periodizeCLM_rightInverse h⟩

/-- Openness of `periodizeCLM`: `periodizeCLM L` is an open map onto `SmoothPeriodic L`. -/
theorem periodizeCLM_isOpenMap [hL : Fact (0 < L)] :
    IsOpenMap (periodizeCLM (L := L)) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨x, hxU, rfl⟩ := hy
  have hU0 : (fun z ↦ z + x) ⁻¹' U ∈ 𝓝 (0 : ExpSchwartzReal) := by
    have : Continuous (fun z : ExpSchwartzReal ↦ z + x) := continuous_id.add continuous_const
    exact this.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hxU)
  set V : Set (SmoothPeriodic L) :=
    (periodizeRightInverseCLM (L := L)) ⁻¹' ((fun z ↦ z + x) ⁻¹' U)
  have hV0 : V ∈ 𝓝 (0 : SmoothPeriodic L) :=
    (periodizeRightInverseCLM (L := L)).continuous.continuousAt.preimage_mem_nhds
      (by simpa [map_zero] using hU0)
  have hVy :
      (fun w ↦ w - periodizeCLM (L := L) x) ⁻¹' V ∈ 𝓝 (periodizeCLM (L := L) x) := by
    have : Continuous (fun w : SmoothPeriodic L ↦ w - periodizeCLM (L := L) x) :=
      continuous_id.sub continuous_const
    exact this.continuousAt.preimage_mem_nhds (by simpa using hV0)
  refine Filter.mem_of_superset hVy fun w hw ↦ ?_
  refine ⟨periodizeRightInverseCLM (L := L) (w - periodizeCLM (L := L) x) + x, hw, ?_⟩
  rw [map_add, periodizeCLM_rightInverse, sub_add_cancel]

/-- **Canonical quotient topological linear isomorphism**:
`ExpSchwartzReal ⧸ ker(periodizeCLM L) ≃L[ℂ] SmoothPeriodic L`. -/
noncomputable def periodizeQuotientEquiv [hL : Fact (0 < L)] :
    (ExpSchwartzReal ⧸ LinearMap.ker (periodizeCLM (L := L)).toLinearMap) ≃L[ℂ]
      SmoothPeriodic L :=
  let N := LinearMap.ker (periodizeCLM (L := L)).toLinearMap
  let e : (ExpSchwartzReal ⧸ N) ≃ₗ[ℂ] SmoothPeriodic L :=
    LinearEquiv.ofBijective (N.liftQ (periodizeCLM (L := L)).toLinearMap le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
       fun y ↦ let ⟨x, hx⟩ := periodizeCLM_surjective (L := L) y; ⟨N.mkQ x, hx⟩⟩
  { toLinearEquiv := e
    continuous_toFun := by
      rw [N.isQuotientMap_mkQ.continuous_iff]
      exact (periodizeCLM (L := L)).continuous
    continuous_invFun := by
      have hinv : e.invFun = N.mkQ ∘ (periodizeRightInverseCLM (L := L)) := by
        ext y
        apply e.injective
        change e (e.symm y) = e (N.mkQ (periodizeRightInverseCLM (L := L) y))
        rw [e.apply_symm_apply]
        exact (periodizeCLM_rightInverse y).symm
      rw [hinv]
      exact N.continuous_mkQ.comp (periodizeRightInverseCLM (L := L)).continuous }

@[simp, grind =]
theorem periodizeQuotientEquiv_mk [hL : Fact (0 < L)] (f : ExpSchwartzReal) :
    periodizeQuotientEquiv (L := L)
      (Submodule.Quotient.mk (p := LinearMap.ker (periodizeCLM (L := L)).toLinearMap) f) =
        periodizeCLM (L := L) f := rfl

/-! ### 3. Quotient Schauder bases and topological freeness -/

/-- The dual basis elements `b_m = [ψ · e_m] ∈ ExpSchwartzReal ⧸ ker(periodizeCLM L)` mapping
bijectively under `periodizeCLM L` onto `fourierMode L m`. -/
noncomputable def quotientFourierBasis [hL : Fact (0 < L)] (m : ℤ) :
    ExpSchwartzReal ⧸ LinearMap.ker (periodizeCLM (L := L)).toLinearMap :=
  (periodizeQuotientEquiv (L := L)).symm (SmoothPeriodic.fourierMode L m)

@[simp, grind =]
theorem periodizeQuotientEquiv_quotientFourierBasis [hL : Fact (0 < L)] (m : ℤ) :
    periodizeQuotientEquiv (L := L) (quotientFourierBasis (L := L) m) =
      SmoothPeriodic.fourierMode L m :=
  (periodizeQuotientEquiv (L := L)).apply_symm_apply _

/-- The continuous dual functionals on `ExpSchwartzReal ⧸ ker(periodizeCLM L)` induced by
`fourierCoeffCLM L m`, equivalently the logarithmic Mellin point-evaluations
`f ↦ L⁻¹ ∫_ℝ f(u) exp(-2π i m u / L) du`. -/
noncomputable def quotientFourierCoord [hL : Fact (0 < L)] (m : ℤ) :
    StrongDual ℂ (ExpSchwartzReal ⧸ LinearMap.ker (periodizeCLM (L := L)).toLinearMap) :=
  (SmoothPeriodic.fourierCoeffCLM (L := L) m).comp
    (periodizeQuotientEquiv (L := L)).toContinuousLinearMap

@[simp, grind =]
theorem quotientFourierCoord_mk [hL : Fact (0 < L)] (m : ℤ) (f : ExpSchwartzReal) :
    quotientFourierCoord (L := L) m
      (Submodule.Quotient.mk (p := LinearMap.ker (periodizeCLM (L := L)).toLinearMap) f) =
        ((L⁻¹ : ℝ) : ℂ) * laplaceTransform f (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) := by
  change SmoothPeriodic.fourierCoeff L m (periodizeCLM (L := L) f) = _
  exact fourierCoeff_periodize f m

/-- **Absolute Schauder basis of `ExpSchwartzReal ⧸ ker(periodizeCLM L)`**. -/
theorem isAbsoluteBasis_quotientFourierBasis [hL : Fact (0 < L)] :
    IsAbsoluteBasis (quotientFourierBasis (L := L)) (quotientFourierCoord (L := L)) := by
  have h := (SmoothPeriodic.isAbsoluteBasis_fourierMode (L := L)).map_equiv
    (periodizeQuotientEquiv (L := L)).symm
  have h1 : quotientFourierBasis (L := L) =
      fun i ↦ (periodizeQuotientEquiv (L := L)).symm (SmoothPeriodic.fourierMode L i) := rfl
  have h2 : quotientFourierCoord (L := L) = fun i ↦
      (SmoothPeriodic.fourierCoeffCLM (L := L) i).comp
        (periodizeQuotientEquiv (L := L)).symm.symm.toContinuousLinearMap := by
    funext i; ext x; rfl
  rwa [h1, h2]

/-- **Unconditional Schauder basis of `StrongDual ℂ (ExpSchwartzReal ⧸ ker(periodizeCLM L))`**:
the Mellin point-evaluation functionals `quotientFourierCoord m` form an unconditional Schauder
basis of the strong dual `(ExpSchwartzReal ⧸ ker(periodizeCLM L))'_β`. -/
theorem isUnconditionalBasis_strongDual_quotientFourierCoord [hL : Fact (0 < L)] :
    IsUnconditionalBasis (quotientFourierCoord (L := L))
      (fun m ↦ evalStrongDualCLM (𝕜 := ℂ) (quotientFourierBasis (L := L) m)) := by
  have h := (SmoothPeriodic.isUnconditionalBasis_strongDual_fourierCoeff (L := L)).map_equiv
    (strongDualEquivOfEquiv (periodizeQuotientEquiv (L := L)))
  have h1 : quotientFourierCoord (L := L) = fun i ↦
      (strongDualEquivOfEquiv (periodizeQuotientEquiv (L := L)))
        (SmoothPeriodic.fourierCoeffCLM (L := L) i) := rfl
  have h2 : (fun m ↦ evalStrongDualCLM (𝕜 := ℂ) (quotientFourierBasis (L := L) m)) =
      fun i ↦ (evalStrongDualCLM (𝕜 := ℂ) (SmoothPeriodic.fourierMode L i)).comp
        (strongDualEquivOfEquiv (periodizeQuotientEquiv (L := L))).symm.toContinuousLinearMap := by
    funext i; ext φ
    change φ ((periodizeQuotientEquiv (L := L)).symm (SmoothPeriodic.fourierMode L i)) =
      φ ((periodizeQuotientEquiv (L := L)).symm (SmoothPeriodic.fourierMode L i))
    rfl
  rwa [h1, h2]

/-- **Topological freeness of the Mellin point-evaluation functionals**: the functionals
`quotientFourierCoord m` form a topologically free countable family in
`StrongDual ℂ (ExpSchwartzReal ⧸ ker(periodizeCLM L))`. -/
theorem isTopologicallyFree_quotientFourierCoord [hL : Fact (0 < L)] :
    IsTopologicallyFree ℂ (quotientFourierCoord (L := L)) :=
  isTopologicallyFree_of_biorthogonal
    (isUnconditionalBasis_strongDual_quotientFourierCoord (L := L)).biorthogonal

end KernelAndQuotient

end ExpSchwartzReal

end PeriodicSchauder.Monogenic
