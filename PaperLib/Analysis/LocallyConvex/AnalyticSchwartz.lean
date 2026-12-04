/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import PaperLib.Analysis.LocallyConvex.Completion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Analytic Schwartz Space on Vertical Strips

This module constructs the complex Fréchet space `PaperLib.AnalyticSchwartz`
($\mathcal{AS}(\mathbb{C})$) of entire functions that decay rapidly along vertical lines uniformly
on every bounded closed vertical strip $\{s \in \mathbb{C} \mid |\mathrm{Re}(s)| \le R\}$.

## Main definitions

- `PaperLib.AnalyticSchwartz.closedStrip`: the closed vertical strip `{s : ℂ | |s.re| ≤ R}`.
- `PaperLib.AnalyticSchwartz.IsRapidDecayOnStrips`,
  `PaperLib.AnalyticSchwartz.IsBoundedOnStrips`: rapid vertical decay and boundedness on strips.
- `PaperLib.AnalyticSchwartz`: the space of entire functions with rapid vertical decay on strips,
  with constructor `PaperLib.AnalyticSchwartz.ofImDecay` from imaginary-axis decay bounds.
- `PaperLib.AnalyticSchwartz.seminorm`, `PaperLib.AnalyticSchwartz.imSeminorm`: the equivalent
  canonical strip seminorm families weighted by `(1 + ‖s‖)^m` and `(1 + |s.im|)^k`.
- `PaperLib.AnalyticSchwartz.shiftedGaussian`, `PaperLib.AnalyticSchwartz.gaussian`,
  `PaperLib.AnalyticSchwartz.expSq`: nowhere-vanishing Gaussian witnesses.
- `PaperLib.AnalyticSchwartz.mulVerticalBounded`, `PaperLib.AnalyticSchwartz.evalCLM`,
  `PaperLib.AnalyticSchwartz.derivCLM`, `PaperLib.AnalyticSchwartz.derivEvalCLM`,
  `PaperLib.AnalyticSchwartz.negArgCLE`: continuous linear operators and functionals.
- `PaperLib.AnalyticSchwartz.divSubOne`, `PaperLib.AnalyticSchwartz.divSubPow`: iterated
  removable-singularity division by `(s - z₀)^j`.

## Main results

- `PaperLib.AnalyticSchwartz.isRapidDecayOnStrips_iff_im`: equivalence of `(1 + ‖s‖)^m` and
  `(1 + |s.im|)^k` rapid vertical decay on bounded vertical strips.
- `PaperLib.AnalyticSchwartz.withSeminorms`, `PaperLib.AnalyticSchwartz.withSeminorms_imSeminorm`,
  `PaperLib.AnalyticSchwartz.instCompleteSpace`, `PaperLib.AnalyticSchwartz.instIsFrechetSpace`:
  equivalence of the two strip seminorm families, completeness, and Fréchet space structure.
- `PaperLib.AnalyticSchwartz.seminorm_shiftedGaussian_le`: polynomial growth in `1 + ‖z₀‖` for
  vertically shifted Gaussians on the imaginary axis.
- `PaperLib.AnalyticSchwartz.deriv_strip_bound`,
  `PaperLib.AnalyticSchwartz.pow_mul_norm_derivEvalCLM_le`: Cauchy strip estimates for derivatives.
- `PaperLib.AnalyticSchwartz.seminorm_divSubPow_le`,
  `PaperLib.AnalyticSchwartz.analyticOrderAt_divSubPow`,
  `PaperLib.AnalyticSchwartz.iteratedDeriv_eq_factorial_mul_divSubPow`: uniform strip bounds
  independent of `z₀` and analytic-order formulas for iterated removable-singularity division.

## References

- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in Mathematics,
  Springer-Verlag, Berlin, 2003, DOI: 10.1007/978-3-642-61497-2.
- R. Meise and D. Vogt, *Introduction to Functional Analysis*, Oxford Graduate Texts in
  Mathematics 2, Clarendon Press, Oxford, 1997, DOI: 10.1093/oso/9780198514855.001.0001.
- C. A. Berenstein and B. A. Taylor, *A new look at interpolation theory for entire functions of
  one variable*, Adv. Math. 33 (1979), 109–143, DOI: 10.1016/s0001-8708(79)80002-x.
- B. Malgrange, *Existence et approximation des solutions des équations aux dérivées partielles
  et des équations de convolution*, Ann. Inst. Fourier 6 (1956), 271–355, DOI: 10.5802/aif.65.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology UniformSpace
open scoped BigOperators Nat NNReal

namespace PaperLib

namespace AnalyticSchwartz

/-! ### Bounded vertical strip predicates and Cauchy strip bounds -/

/-- The closed symmetric vertical strip `{s : ℂ | |s.re| ≤ R}` of half-width `R`. -/
@[expose]
def closedStrip (R : ℝ) : Set ℂ := {s : ℂ | |s.re| ≤ R}

@[simp, grind =]
theorem mem_closedStrip_iff {R : ℝ} {s : ℂ} : s ∈ closedStrip R ↔ |s.re| ≤ R := Iff.rfl

theorem closedStrip_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) : closedStrip R₁ ⊆ closedStrip R₂ :=
  fun _ hs ↦ le_trans hs h

theorem isClosed_closedStrip (R : ℝ) : IsClosed (closedStrip R) :=
  isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const

/-- A function `f : ℂ → ℂ` has rapid decay on vertical strips if for every `R m : ℕ`,
`(1 + ‖s‖) ^ m * ‖f s‖` is uniformly bounded on `closedStrip R`. -/
@[expose]
def IsRapidDecayOnStrips (f : ℂ → ℂ) : Prop :=
  ∀ (R m : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ closedStrip (R : ℝ), (1 + ‖s‖) ^ m * ‖f s‖ ≤ C

theorem isRapidDecayOnStrips_iff {f : ℂ → ℂ} :
    IsRapidDecayOnStrips f ↔
      ∀ (R m : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ closedStrip (R : ℝ), (1 + ‖s‖) ^ m * ‖f s‖ ≤ C :=
  Iff.rfl

/-- Rapid decay with imaginary-axis weight `(1 + |s.im|)^k` on strips implies
`IsRapidDecayOnStrips`. -/
theorem isRapidDecayOnStrips_of_im {f : ℂ → ℂ}
    (h : ∀ A k : ℕ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ A → (1 + |s.im|) ^ k * ‖f s‖ ≤ C) :
    IsRapidDecayOnStrips f := fun R m ↦ by
  obtain ⟨C, hC⟩ := h R m
  refine ⟨(1 + (R : ℝ)) ^ m * max C 0, by positivity, fun s hs ↦ ?_⟩
  have hre : |s.re| ≤ (R : ℝ) := mem_closedStrip_iff.mp hs
  have h1s : 1 + ‖s‖ ≤ (1 + (R : ℝ)) * (1 + |s.im|) := by
    have hnorm : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have him0 : 0 ≤ |s.im| := abs_nonneg s.im
    nlinarith
  have hpow : (1 + ‖s‖) ^ m ≤ (1 + (R : ℝ)) ^ m * (1 + |s.im|) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1s m
  calc (1 + ‖s‖) ^ m * ‖f s‖
      ≤ ((1 + (R : ℝ)) ^ m * (1 + |s.im|) ^ m) * ‖f s‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (1 + (R : ℝ)) ^ m * ((1 + |s.im|) ^ m * ‖f s‖) := by ring
    _ ≤ (1 + (R : ℝ)) ^ m * max C 0 :=
        mul_le_mul_of_nonneg_left ((hC s hre).trans (le_max_left C 0)) (by positivity)

/-- Rapid vertical decay weighted by `(1 + ‖s‖)^m` is equivalent to rapid vertical decay
weighted by `(1 + |s.im|)^k` on bounded closed vertical strips. -/
theorem isRapidDecayOnStrips_iff_im {f : ℂ → ℂ} :
    IsRapidDecayOnStrips f ↔
      ∀ A k : ℕ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ A → (1 + |s.im|) ^ k * ‖f s‖ ≤ C := by
  refine ⟨fun hf A k ↦ ?_, isRapidDecayOnStrips_of_im⟩
  obtain ⟨C, _, hC⟩ := hf A k
  refine ⟨C, fun s hs ↦ ?_⟩
  have hpow : (1 + |s.im|) ^ k ≤ (1 + ‖s‖) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith [Complex.abs_im_le_norm s]) k
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
    (hC s (mem_closedStrip_iff.mpr hs))

/-- Rapid decay on integer strips implies rapid decay on arbitrary real strips `closedStrip R`. -/
theorem IsRapidDecayOnStrips.exists_bound_real {f : ℂ → ℂ} (hf : IsRapidDecayOnStrips f)
    (R : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ closedStrip R, (1 + ‖s‖) ^ m * ‖f s‖ ≤ C := by
  obtain ⟨N, hN⟩ := exists_nat_ge R
  obtain ⟨C, hC, hbound⟩ := hf N m
  exact ⟨C, hC, fun s hs ↦ hbound s (le_trans hs hN)⟩

/-- A function `f : ℂ → ℂ` is bounded on vertical strips if for every `R : ℕ`, `‖f s‖` is
uniformly bounded on `closedStrip R`. -/
@[expose]
def IsBoundedOnStrips (f : ℂ → ℂ) : Prop :=
  ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ closedStrip (R : ℝ), ‖f s‖ ≤ C

theorem isBoundedOnStrips_iff {f : ℂ → ℂ} :
    IsBoundedOnStrips f ↔ ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ closedStrip (R : ℝ), ‖f s‖ ≤ C :=
  Iff.rfl

theorem IsRapidDecayOnStrips.isBoundedOnStrips {f : ℂ → ℂ} (hf : IsRapidDecayOnStrips f) :
    IsBoundedOnStrips f := fun R ↦ by
  obtain ⟨C, hC, hb⟩ := hf R 0
  exact ⟨C, hC, fun s hs ↦ by simpa using hb s hs⟩

theorem IsRapidDecayOnStrips.mul_left {g f : ℂ → ℂ} (hg : IsBoundedOnStrips g)
    (hf : IsRapidDecayOnStrips f) : IsRapidDecayOnStrips (fun s ↦ g s * f s) := by
  intro R m
  obtain ⟨Cg, hCg, hbg⟩ := hg R
  obtain ⟨Cf, hCf, hbf⟩ := hf R m
  refine ⟨Cg * Cf, mul_nonneg hCg hCf, fun s hs ↦ ?_⟩
  rw [norm_mul]
  calc (1 + ‖s‖) ^ m * (‖g s‖ * ‖f s‖)
      = ‖g s‖ * ((1 + ‖s‖) ^ m * ‖f s‖) := by ring
    _ ≤ Cg * Cf := mul_le_mul (hbg s hs) (hbf s hs) (by positivity) hCg

/-- Cauchy's derivative bound on a vertical strip: if `f` is entire and `‖f w‖ ≤ C` on
`closedStrip (R + 1)`, then `‖iteratedDeriv n f s‖ ≤ n! * C` on `closedStrip R`. -/
theorem norm_iteratedDeriv_le_of_closedStrip {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R C : ℝ} (hC : ∀ w ∈ closedStrip (R + 1), ‖f w‖ ≤ C) (n : ℕ) {s : ℂ}
    (hs : s ∈ closedStrip R) :
    ‖iteratedDeriv n f s‖ ≤ (n ! : ℝ) * C := by
  have hball : ∀ w ∈ sphere s 1, ‖f w‖ ≤ C := fun w hw ↦ by
    apply hC
    rw [mem_closedStrip_iff]
    rw [mem_sphere_iff_norm] at hw
    have hre : |w.re - s.re| ≤ 1 := by
      have h1 : |w.re - s.re| ≤ ‖w - s‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s)
      linarith
    have htri : |w.re| ≤ |w.re - s.re| + |s.re| := by
      simpa [sub_add_cancel] using abs_add_le (w.re - s.re) s.re
    linarith [mem_closedStrip_iff.mp hs]
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n zero_lt_one
    (hf.differentiableOn.diffContOnCl) hball
  simpa using h

private lemma weighted_norm_iteratedDeriv_le_of_closedStrip {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R m : ℕ} {C : ℝ} (hb : ∀ w ∈ closedStrip ((R + 1 : ℕ) : ℝ), (1 + ‖w‖) ^ m * ‖f w‖ ≤ C)
    (n : ℕ) {s : ℂ} (hs : s ∈ closedStrip (R : ℝ)) :
    (1 + ‖s‖) ^ m * ‖iteratedDeriv n f s‖ ≤ (n ! : ℝ) * 2 ^ m * C := by
  have hsphere : ∀ w ∈ sphere s 1, ‖f w‖ ≤ (2 ^ m * C) / (1 + ‖s‖) ^ m := fun w hw ↦ by
    rw [mem_sphere_iff_norm] at hw
    have hw_strip : w ∈ closedStrip ((R + 1 : ℕ) : ℝ) := by
      rw [mem_closedStrip_iff]
      have hre : |w.re - s.re| ≤ 1 := by
        have h1 : |w.re - s.re| ≤ ‖w - s‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s)
        linarith
      have htri : |w.re| ≤ |w.re - s.re| + |s.re| := by
        simpa [sub_add_cancel] using abs_add_le (w.re - s.re) s.re
      push_cast
      linarith [mem_closedStrip_iff.mp hs]
    have hnorm : 1 + ‖s‖ ≤ 2 * (1 + ‖w‖) := by
      have : ‖s‖ ≤ ‖w‖ + 1 := by
        have htri := norm_add_le (s - w) w
        rw [sub_add_cancel, norm_sub_rev, hw] at htri
        linarith
      linarith [norm_nonneg w]
    have hpow : (1 + ‖s‖) ^ m ≤ 2 ^ m * (1 + ‖w‖) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hnorm m
    rw [le_div_iff₀ (by positivity)]
    calc ‖f w‖ * (1 + ‖s‖) ^ m
        ≤ ‖f w‖ * (2 ^ m * (1 + ‖w‖) ^ m) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ m * ((1 + ‖w‖) ^ m * ‖f w‖) := by ring
      _ ≤ 2 ^ m * C := mul_le_mul_of_nonneg_left (hb w hw_strip) (by positivity)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n zero_lt_one
    (hf.differentiableOn.diffContOnCl) hsphere
  simp only [one_pow, div_one] at hcauchy
  have hpos : 0 < (1 + ‖s‖) ^ m := by positivity
  calc (1 + ‖s‖) ^ m * ‖iteratedDeriv n f s‖
      ≤ (1 + ‖s‖) ^ m * ((n ! : ℝ) * ((2 ^ m * C) / (1 + ‖s‖) ^ m)) :=
        mul_le_mul_of_nonneg_left hcauchy (by positivity)
    _ = (n ! : ℝ) * 2 ^ m * C := by field_simp [hpos.ne']

/-- For an entire function `f` with rapid decay on vertical strips, every iterated derivative
`iteratedDeriv n f` also has rapid decay on vertical strips. -/
theorem IsRapidDecayOnStrips.iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hdec : IsRapidDecayOnStrips f) (n : ℕ) :
    IsRapidDecayOnStrips (iteratedDeriv n f) := fun R m ↦ by
  obtain ⟨C, hC, hb⟩ := hdec (R + 1) m
  exact ⟨(n ! : ℝ) * 2 ^ m * C, by positivity,
    fun _ hs ↦ weighted_norm_iteratedDeriv_le_of_closedStrip hf hb n hs⟩

end AnalyticSchwartz

/-- The analytic Schwartz space $\mathcal{AS}(\mathbb{C})$: entire functions `f : ℂ → ℂ`
that are rapidly decreasing along vertical lines uniformly on every bounded vertical strip
`{|Re s| ≤ R}`. -/
structure AnalyticSchwartz where
  /-- The underlying entire function `ℂ → ℂ`. -/
  toFun : ℂ → ℂ
  /-- Entirety of the function. -/
  differentiable' : Differentiable ℂ toFun
  /-- Rapid vertical decay uniformly on every bounded closed vertical strip. -/
  rapidDecay' : AnalyticSchwartz.IsRapidDecayOnStrips toFun

namespace AnalyticSchwartz

instance instFunLike : FunLike AnalyticSchwartz ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : AnalyticSchwartz} (h : ∀ s, f s = g s) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hd : Differentiable ℂ f) (hr : IsRapidDecayOnStrips f) :
    ((⟨f, hd, hr⟩ : AnalyticSchwartz) : ℂ → ℂ) = f := rfl

/-- Construct an `AnalyticSchwartz` function from an entire function with `(1 + |s.im|)^k`
rapid decay on every vertical strip `|s.re| ≤ A`. -/
@[expose]
def ofImDecay (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    (hr : ∀ A k : ℕ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ A → (1 + |s.im|) ^ k * ‖f s‖ ≤ C) :
    AnalyticSchwartz :=
  ⟨f, hd, isRapidDecayOnStrips_of_im hr⟩

theorem ofImDecay_apply (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    (hr : ∀ A k : ℕ, ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ A → (1 + |s.im|) ^ k * ‖f s‖ ≤ C) (s : ℂ) :
    ofImDecay f hd hr s = f s := rfl

theorem differentiable (f : AnalyticSchwartz) : Differentiable ℂ (f : ℂ → ℂ) := f.differentiable'

theorem analyticAt (f : AnalyticSchwartz) (z : ℂ) : AnalyticAt ℂ (f : ℂ → ℂ) z :=
  f.differentiable.analyticAt z

@[fun_prop]
theorem continuous (f : AnalyticSchwartz) : Continuous (f : ℂ → ℂ) := f.differentiable.continuous

theorem rapidDecay (f : AnalyticSchwartz) : IsRapidDecayOnStrips (f : ℂ → ℂ) := f.rapidDecay'

/-- Uniform `(1 + |s.im|)^k` rapid-decay bound on every vertical strip `|s.re| ≤ A`. -/
theorem rapid_decay (f : AnalyticSchwartz) (A k : ℕ) :
    ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ A → (1 + |s.im|) ^ k * ‖f s‖ ≤ C :=
  isRapidDecayOnStrips_iff_im.mp f.rapidDecay A k

/-! ### Vector space structure on `AnalyticSchwartz` -/

instance instZero : Zero AnalyticSchwartz where
  zero := ⟨0, differentiable_const 0, fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩⟩

@[simp, grind =]
theorem zero_apply (s : ℂ) : (0 : AnalyticSchwartz) s = 0 := rfl

instance instAdd : Add AnalyticSchwartz where
  add f g :=
    { toFun := fun s ↦ f s + g s
      differentiable' := f.differentiable.add g.differentiable
      rapidDecay' := fun R m ↦ by
        obtain ⟨Cf, hCf, hbf⟩ := f.rapidDecay R m
        obtain ⟨Cg, hCg, hbg⟩ := g.rapidDecay R m
        refine ⟨Cf + Cg, add_nonneg hCf hCg, fun s hs ↦ ?_⟩
        calc (1 + ‖s‖) ^ m * ‖f s + g s‖
            ≤ (1 + ‖s‖) ^ m * (‖f s‖ + ‖g s‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
          _ = (1 + ‖s‖) ^ m * ‖f s‖ + (1 + ‖s‖) ^ m * ‖g s‖ := mul_add _ _ _
          _ ≤ Cf + Cg := add_le_add (hbf s hs) (hbg s hs) }

@[simp, grind =]
theorem add_apply (f g : AnalyticSchwartz) (s : ℂ) : (f + g) s = f s + g s := rfl

instance instNeg : Neg AnalyticSchwartz where
  neg f :=
    { toFun := fun s ↦ -f s
      differentiable' := f.differentiable.neg
      rapidDecay' := fun R m ↦ by
        obtain ⟨C, hC, hb⟩ := f.rapidDecay R m
        exact ⟨C, hC, fun s hs ↦ by simpa [norm_neg] using hb s hs⟩ }

@[simp, grind =]
theorem neg_apply (f : AnalyticSchwartz) (s : ℂ) : (-f) s = -f s := rfl

instance instSub : Sub AnalyticSchwartz where
  sub f g := f + (-g)

@[simp, grind =]
theorem sub_apply (f g : AnalyticSchwartz) (s : ℂ) : (f - g) s = f s - g s := sub_eq_add_neg _ _

instance instSMul : SMul ℂ AnalyticSchwartz where
  smul c f :=
    { toFun := fun s ↦ c * f s
      differentiable' := by exact Differentiable.const_mul f.differentiable c
      rapidDecay' := fun R m ↦ by
        obtain ⟨C, hC, hb⟩ := f.rapidDecay R m
        refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun s hs ↦ ?_⟩
        rw [norm_mul]
        calc (1 + ‖s‖) ^ m * (‖c‖ * ‖f s‖)
            = ‖c‖ * ((1 + ‖s‖) ^ m * ‖f s‖) := by ring
          _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hb s hs) (norm_nonneg _) }

@[simp, grind =]
theorem smul_apply (c : ℂ) (f : AnalyticSchwartz) (s : ℂ) : (c • f) s = c * f s := rfl

instance instSMulReal : SMul ℝ AnalyticSchwartz where
  smul r f := (r : ℂ) • f

@[simp, grind =]
theorem real_smul_apply (r : ℝ) (f : AnalyticSchwartz) (s : ℂ) :
    (r • f) s = (r : ℂ) * f s := rfl

instance instAddCommGroup : AddCommGroup AnalyticSchwartz where
  add_assoc _ _ _ := by ext s; simp [add_assoc]
  zero_add _ := by ext s; simp
  add_zero _ := by ext s; simp
  neg_add_cancel _ := by ext s; simp
  add_comm _ _ := by ext s; simp [add_comm]
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℂ AnalyticSchwartz where
  one_smul _ := by ext s; simp
  mul_smul _ _ _ := by ext s; simp [mul_assoc]
  smul_zero _ := by ext s; simp
  smul_add _ _ _ := by ext s; simp [mul_add]
  add_smul _ _ _ := by ext s; simp [add_mul]
  zero_smul _ := by ext s; simp

instance instModuleReal : Module ℝ AnalyticSchwartz where
  one_smul _ := by ext s; simp
  mul_smul _ _ _ := by ext s; simp [mul_assoc]
  smul_zero _ := by ext s; simp
  smul_add _ _ _ := by ext s; simp
  add_smul _ _ _ := by ext s; simp [add_mul]
  zero_smul _ := by ext s; simp

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ AnalyticSchwartz where
  smul_assoc r c f := ext fun s ↦ by
    change ((r : ℂ) * c) * f s = (r : ℂ) * (c * f s)
    exact mul_assoc _ _ _

/-! ### Strip seminorms and Fréchet space structure -/

/-- The `(R, m)` strip seminorm value on `AnalyticSchwartz`:
`sup_{s ∈ closedStrip R} (1 + ‖s‖) ^ m * ‖f s‖`. -/
def stripSeminormVal (R m : ℕ) (f : AnalyticSchwartz) : ℝ :=
  sSup ((fun s : ℂ ↦ (1 + ‖s‖) ^ m * ‖f s‖) '' closedStrip (R : ℝ))

theorem stripSeminormVal_eq (R m : ℕ) (f : AnalyticSchwartz) :
    stripSeminormVal R m f =
      sSup ((fun s : ℂ ↦ (1 + ‖s‖) ^ m * ‖f s‖) '' closedStrip (R : ℝ)) := by rfl

private lemma bddAbove_stripImage (R m : ℕ) (f : AnalyticSchwartz) :
    BddAbove ((fun s : ℂ ↦ (1 + ‖s‖) ^ m * ‖f s‖) '' closedStrip (R : ℝ)) := by
  obtain ⟨C, _, hb⟩ := f.rapidDecay R m
  exact ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hb s hs⟩

private lemma nonempty_stripImage (R m : ℕ) (f : AnalyticSchwartz) :
    ((fun s : ℂ ↦ (1 + ‖s‖) ^ m * ‖f s‖) '' closedStrip (R : ℝ)).Nonempty :=
  ⟨_, 0, by simp [mem_closedStrip_iff], rfl⟩

theorem mul_norm_le_stripSeminormVal (R m : ℕ) (f : AnalyticSchwartz) {s : ℂ}
    (hs : s ∈ closedStrip (R : ℝ)) :
    (1 + ‖s‖) ^ m * ‖f s‖ ≤ stripSeminormVal R m f :=
  le_csSup (bddAbove_stripImage R m f) ⟨s, hs, rfl⟩

theorem stripSeminormVal_le_iff {R m : ℕ} {f : AnalyticSchwartz} {C : ℝ} :
    stripSeminormVal R m f ≤ C ↔ ∀ s ∈ closedStrip (R : ℝ), (1 + ‖s‖) ^ m * ‖f s‖ ≤ C := by
  refine ⟨fun h s hs ↦ (mul_norm_le_stripSeminormVal R m f hs).trans h, fun h ↦ ?_⟩
  exact csSup_le (nonempty_stripImage R m f) (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)

theorem stripSeminormVal_nonneg (R m : ℕ) (f : AnalyticSchwartz) :
    0 ≤ stripSeminormVal R m f := by
  have h0 : (0 : ℂ) ∈ closedStrip (R : ℝ) := by simp [mem_closedStrip_iff]
  exact le_trans (by positivity) (mul_norm_le_stripSeminormVal R m f h0)

/-- The canonical `(R, m)` seminorm family `SeminormFamily ℂ AnalyticSchwartz (ℕ × ℕ)`. -/
def seminorm : SeminormFamily ℂ AnalyticSchwartz (ℕ × ℕ) := fun p ↦
  { toFun := stripSeminormVal p.1 p.2
    map_zero' := by
      apply le_antisymm
      · rw [stripSeminormVal_le_iff]; intro s _; simp
      · exact stripSeminormVal_nonneg p.1 p.2 0
    add_le' := fun f g ↦ by
      rw [stripSeminormVal_le_iff]
      intro s hs
      rw [add_apply]
      calc (1 + ‖s‖) ^ p.2 * ‖f s + g s‖
          ≤ (1 + ‖s‖) ^ p.2 * (‖f s‖ + ‖g s‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = (1 + ‖s‖) ^ p.2 * ‖f s‖ + (1 + ‖s‖) ^ p.2 * ‖g s‖ := mul_add _ _ _
        _ ≤ stripSeminormVal p.1 p.2 f + stripSeminormVal p.1 p.2 g :=
            add_le_add (mul_norm_le_stripSeminormVal p.1 p.2 f hs)
              (mul_norm_le_stripSeminormVal p.1 p.2 g hs)
    neg' := fun f ↦ by simp only [stripSeminormVal, neg_apply, norm_neg]
    smul' := fun c f ↦ by
      apply le_antisymm
      · rw [stripSeminormVal_le_iff]
        intro s hs
        rw [smul_apply, norm_mul]
        calc (1 + ‖s‖) ^ p.2 * (‖c‖ * ‖f s‖)
            = ‖c‖ * ((1 + ‖s‖) ^ p.2 * ‖f s‖) := by ring
          _ ≤ ‖c‖ * stripSeminormVal p.1 p.2 f :=
              mul_le_mul_of_nonneg_left (mul_norm_le_stripSeminormVal p.1 p.2 f hs) (norm_nonneg c)
      · by_cases hc : c = 0
        · subst hc
          have h0 : (0 : ℂ) • f = 0 := zero_smul ℂ f
          rw [h0, norm_zero, zero_mul]
          exact stripSeminormVal_nonneg p.1 p.2 0
        · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          rw [← le_div_iff₀' hpos, stripSeminormVal_le_iff]
          intro s hs
          rw [le_div_iff₀' hpos]
          have h := mul_norm_le_stripSeminormVal p.1 p.2 (c • f) hs
          rw [smul_apply, norm_mul] at h
          linarith }

theorem seminorm_apply (p : ℕ × ℕ) (f : AnalyticSchwartz) :
    seminorm p f = stripSeminormVal p.1 p.2 f := by rfl

theorem mul_norm_le_seminorm (R m : ℕ) (f : AnalyticSchwartz) {s : ℂ}
    (hs : s ∈ closedStrip (R : ℝ)) :
    (1 + ‖s‖) ^ m * ‖f s‖ ≤ seminorm (R, m) f :=
  mul_norm_le_stripSeminormVal R m f hs

theorem seminorm_le_iff {R m : ℕ} {f : AnalyticSchwartz} {C : ℝ} :
    seminorm (R, m) f ≤ C ↔ ∀ s ∈ closedStrip (R : ℝ), (1 + ‖s‖) ^ m * ‖f s‖ ≤ C :=
  stripSeminormVal_le_iff

/-- Monotonicity of `seminorm (R, m)` in both parameters. -/
theorem seminorm_mono {R₁ R₂ m₁ m₂ : ℕ} (hR : R₁ ≤ R₂) (hm : m₁ ≤ m₂) (f : AnalyticSchwartz) :
    seminorm (R₁, m₁) f ≤ seminorm (R₂, m₂) f := by
  rw [seminorm_le_iff]
  intro s hs
  have hs₂ : s ∈ closedStrip (R₂ : ℝ) := closedStrip_mono (Nat.cast_le.mpr hR) hs
  have hpow : (1 + ‖s‖) ^ m₁ ≤ (1 + ‖s‖) ^ m₂ :=
    pow_le_pow_right₀ (by linarith [norm_nonneg s]) hm
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
    (mul_norm_le_seminorm R₂ m₂ f hs₂)

/-- The seminorm family `seminorm : SeminormFamily ℂ AnalyticSchwartz (ℕ × ℕ)` is directed. -/
theorem directed_seminorm : Directed (· ≤ ·) seminorm := fun ⟨R₁, m₁⟩ ⟨R₂, m₂⟩ ↦
  ⟨(max R₁ R₂, max m₁ m₂),
    fun f ↦ seminorm_mono (le_max_left _ _) (le_max_left _ _) f,
    fun f ↦ seminorm_mono (le_max_right _ _) (le_max_right _ _) f⟩

/-- The canonical uniform structure on `AnalyticSchwartz` generated by the strip seminorms. -/
instance instUniformSpace : UniformSpace AnalyticSchwartz :=
  (SeminormFamily.moduleFilterBasis seminorm).toAddGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup AnalyticSchwartz :=
  (SeminormFamily.moduleFilterBasis seminorm).toAddGroupFilterBasis.isUniformAddGroup

/-- The canonical strip seminorms define the topology of `AnalyticSchwartz`. -/
theorem withSeminorms : WithSeminorms seminorm :=
  ⟨rfl⟩

instance instContinuousSMul : ContinuousSMul ℂ AnalyticSchwartz :=
  withSeminorms.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ AnalyticSchwartz :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ AnalyticSchwartz :=
  withSeminorms.toLocallyConvexSpace

instance instT2Space : T2Space AnalyticSchwartz := by
  have _ : T1Space AnalyticSchwartz := withSeminorms.T1_of_separating fun f hf ↦ by
    by_contra! hzero
    refine hf (ext fun s ↦ ?_)
    obtain ⟨R, hR⟩ := exists_nat_ge |s.re|
    have hle := mul_norm_le_seminorm R 0 f (mem_closedStrip_iff.mpr hR)
    rw [hzero (R, 0)] at hle
    simp only [pow_zero, one_mul] at hle
    exact norm_le_zero_iff.mp hle
  infer_instance

instance instPolynormableSpace : PolynormableSpace ℂ AnalyticSchwartz :=
  withSeminorms.toPolynormableSpace

instance instFirstCountableTopology : FirstCountableTopology AnalyticSchwartz :=
  withSeminorms.firstCountableTopology

instance instIsCountablyGeneratedUniformity :
    (uniformity AnalyticSchwartz).IsCountablyGenerated :=
  IsUniformAddGroup.uniformity_countably_generated

/-- Completeness of `AnalyticSchwartz`: any Cauchy sequence converges uniformly on every strip
with all polynomial weights, and the limit is entire by Weierstrass's theorem. -/
instance instCompleteSpace : CompleteSpace AnalyticSchwartz := by
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_sem : ∀ (R m : ℕ) (ε : ℝ), 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      seminorm (R, m) (u k - u l) < ε := fun R m ε hε ↦ by
    have hmem0 : {x : AnalyticSchwartz | seminorm (R, m) x < ε} ∈ 𝓝 (0 : AnalyticSchwartz) :=
      ((withSeminorms.continuous_seminorm (R, m)).isOpen_preimage _ isOpen_Iio).mem_nhds
        (by simpa using hε)
    have hU : {p : AnalyticSchwartz × AnalyticSchwartz |
        seminorm (R, m) (p.2 - p.1) < ε} ∈ uniformity AnalyticSchwartz := by
      rw [_root_.uniformity_eq_comap_nhds_zero]
      exact Filter.preimage_mem_comap hmem0
    obtain ⟨N, hN⟩ := _root_.cauchySeq_iff.mp hu _ hU
    exact ⟨N, fun k hk l hl ↦ hN l hl k hk⟩
  have hpt_cauchy : ∀ s : ℂ, CauchySeq (fun n ↦ u n s) := fun s ↦ by
    obtain ⟨R, hR⟩ := exists_nat_ge |s.re|
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_sem R 0 ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← sub_apply]
    have hle := mul_norm_le_seminorm R 0 (u m - u n) (mem_closedStrip_iff.mpr hR)
    simp only [pow_zero, one_mul] at hle
    exact lt_of_le_of_lt hle (hN m hm n hn)
  choose f hf using fun s ↦ cauchySeq_tendsto_of_complete (hpt_cauchy s)
  have hunif : ∀ (R m : ℕ) (ε : ℝ), 0 < ε → ∃ N, ∀ n ≥ N, ∀ s ∈ closedStrip (R : ℝ),
      (1 + ‖s‖) ^ m * ‖u n s - f s‖ ≤ ε := fun R m ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy_sem R m ε hε
    refine ⟨N, fun n hn s hs ↦ ?_⟩
    have hlim : Tendsto (fun k ↦ (1 + ‖s‖) ^ m * ‖u n s - u k s‖) atTop
        (𝓝 ((1 + ‖s‖) ^ m * ‖u n s - f s‖)) :=
      ((tendsto_const_nhds.sub (hf s)).norm).const_mul _
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    exact le_trans (mul_norm_le_seminorm R m (u n - u k) hs) (hN n hn k hk).le
  have hf_diff : Differentiable ℂ f := by
    have hloc : TendstoLocallyUniformlyOn (fun n s ↦ u n s) f atTop Set.univ := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
      intro K _ hK
      obtain ⟨R, hR⟩ : ∃ R : ℕ, K ⊆ closedStrip (R : ℝ) := by
        obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
        obtain ⟨R, hR⟩ := exists_nat_ge M
        exact ⟨R, fun s hs ↦ by
          rw [mem_closedStrip_iff]
          have h1 : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
          have h2 : ‖s‖ ≤ M := by simpa using hM hs
          linarith⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hunif R 0 (ε / 2) (half_pos hε)
      refine eventually_atTop.mpr ⟨N, fun n hn s hs ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have h1 := hN n hn s (hR hs)
      simp only [pow_zero, one_mul] at h1
      linarith
    exact differentiableOn_univ.mp (hloc.differentiableOn
      (Filter.Eventually.of_forall fun n ↦ (u n).differentiable.differentiableOn) isOpen_univ)
  have hf_dec : IsRapidDecayOnStrips f := fun R m ↦ by
    obtain ⟨N, hN⟩ := hunif R m 1 zero_lt_one
    refine ⟨seminorm (R, m) (u N) + 1, by linarith [apply_nonneg (seminorm (R, m)) (u N)],
      fun s hs ↦ ?_⟩
    have htri : ‖f s‖ ≤ ‖u N s‖ + ‖u N s - f s‖ := by
      have := norm_add_le (u N s) (f s - u N s)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this
    calc (1 + ‖s‖) ^ m * ‖f s‖
        ≤ (1 + ‖s‖) ^ m * (‖u N s‖ + ‖u N s - f s‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (1 + ‖s‖) ^ m * ‖u N s‖ + (1 + ‖s‖) ^ m * ‖u N s - f s‖ := mul_add _ _ _
      _ ≤ seminorm (R, m) (u N) + 1 :=
          add_le_add (mul_norm_le_seminorm R m (u N) hs) (hN N le_rfl s hs)
  let F : AnalyticSchwartz := ⟨f, hf_diff, hf_dec⟩
  refine ⟨F, ?_⟩
  rw [withSeminorms.tendsto_nhds u F]
  intro ⟨R, m⟩ ε hε
  obtain ⟨N, hN⟩ := hunif R m (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hle : seminorm (R, m) (u n - F) ≤ ε / 2 :=
    seminorm_le_iff.mpr fun s hs ↦ hN n hn s hs
  linarith

instance instIsFrechetSpace : IsFrechetSpace ℂ AnalyticSchwartz :=
  IsFrechetSpace.of_withSeminorms withSeminorms

/-! ### Equivalent imaginary-weighted strip seminorms -/

private lemma imStripImage_nonempty (f : AnalyticSchwartz) (A k : ℕ) :
    ((fun s : ℂ ↦ (1 + |s.im|) ^ k * ‖f s‖) '' {s : ℂ | |s.re| ≤ A}).Nonempty :=
  ⟨(1 + |(0 : ℂ).im|) ^ k * ‖f 0‖, 0, by simp, rfl⟩

private lemma imStripImage_bddAbove (f : AnalyticSchwartz) (A k : ℕ) :
    BddAbove ((fun s : ℂ ↦ (1 + |s.im|) ^ k * ‖f s‖) '' {s : ℂ | |s.re| ≤ A}) := by
  obtain ⟨C, hC⟩ := f.rapid_decay A k
  exact ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hC s hs⟩

/-- The imaginary-weighted strip seminorm
$p_{A, k}(f) = \sup_{|\mathrm{Re}(s)| \le A} (1 + |\mathrm{Im}(s)|)^k |f(s)|$. -/
def imSeminorm (A k : ℕ) : Seminorm ℂ AnalyticSchwartz where
  toFun f := sSup ((fun s : ℂ ↦ (1 + |s.im|) ^ k * ‖f s‖) '' {s : ℂ | |s.re| ≤ A})
  map_zero' := by
    refine le_antisymm (csSup_le (imStripImage_nonempty 0 A k) ?_)
      (le_csSup (imStripImage_bddAbove 0 A k) ⟨0, by simp, by simp⟩)
    rintro _ ⟨s, -, rfl⟩
    simp
  add_le' f g := by
    refine csSup_le (imStripImage_nonempty (f + g) A k) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hpow : 0 ≤ (1 + |s.im|) ^ k := by positivity
    have hf : (1 + |s.im|) ^ k * ‖f s‖ ≤
        sSup ((fun t : ℂ ↦ (1 + |t.im|) ^ k * ‖f t‖) '' {t : ℂ | |t.re| ≤ A}) :=
      le_csSup (imStripImage_bddAbove f A k) ⟨s, hs, rfl⟩
    have hg : (1 + |s.im|) ^ k * ‖g s‖ ≤
        sSup ((fun t : ℂ ↦ (1 + |t.im|) ^ k * ‖g t‖) '' {t : ℂ | |t.re| ≤ A}) :=
      le_csSup (imStripImage_bddAbove g A k) ⟨s, hs, rfl⟩
    calc (1 + |s.im|) ^ k * ‖(f + g) s‖
        ≤ (1 + |s.im|) ^ k * (‖f s‖ + ‖g s‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hpow
      _ = (1 + |s.im|) ^ k * ‖f s‖ + (1 + |s.im|) ^ k * ‖g s‖ := mul_add _ _ _
      _ ≤ _ := add_le_add hf hg
  neg' f := by
    congr 1; ext r
    simp only [mem_image, neg_apply, norm_neg]
  smul' c f := by
    have hset : ((fun s : ℂ ↦ (1 + |s.im|) ^ k * ‖(c • f) s‖) '' {s : ℂ | |s.re| ≤ A}) =
        (‖c‖ * ·) '' ((fun s : ℂ ↦ (1 + |s.im|) ^ k * ‖f s‖) '' {s : ℂ | |s.re| ≤ A}) := by
      ext r
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨(1 + |s.im|) ^ k * ‖f s‖, ⟨s, hs, rfl⟩, ?_⟩
        simp only [smul_apply, norm_mul]; ring
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        refine ⟨s, hs, ?_⟩
        simp only [smul_apply, norm_mul]; ring
    rw [hset]
    exact Real.sSup_smul_of_nonneg (norm_nonneg c) _

theorem imSeminorm_apply (A k : ℕ) (f : AnalyticSchwartz) :
    imSeminorm A k f = sSup ((fun s : ℂ ↦ (1 + |s.im|) ^ k * ‖f s‖) '' {s : ℂ | |s.re| ≤ A}) := by
  rfl

/-- Nonnegativity of `imSeminorm`. -/
theorem imSeminorm_nonneg (A k : ℕ) (f : AnalyticSchwartz) : 0 ≤ imSeminorm A k f :=
  apply_nonneg (imSeminorm A k) f

/-- Pointwise strip estimate `(1 + |s.im|)^k * ‖f s‖ ≤ imSeminorm A k f` for `|s.re| ≤ A`. -/
theorem le_imSeminorm (A k : ℕ) (f : AnalyticSchwartz) {s : ℂ} (hs : |s.re| ≤ A) :
    (1 + |s.im|) ^ k * ‖f s‖ ≤ imSeminorm A k f :=
  le_csSup (imStripImage_bddAbove f A k) ⟨s, hs, rfl⟩

/-- Upper bound criterion for `imSeminorm`. -/
theorem imSeminorm_le_bound (A k : ℕ) (f : AnalyticSchwartz) {C : ℝ}
    (hC : ∀ s : ℂ, |s.re| ≤ A → (1 + |s.im|) ^ k * ‖f s‖ ≤ C) :
    imSeminorm A k f ≤ C :=
  csSup_le (imStripImage_nonempty f A k) (by rintro _ ⟨s, hs, rfl⟩; exact hC s hs)

/-- Monotonicity of `imSeminorm` in strip half-width `A` and decay order `k`. -/
theorem imSeminorm_mono {A₁ A₂ k₁ k₂ : ℕ} (hA : A₁ ≤ A₂) (hk : k₁ ≤ k₂) :
    imSeminorm A₁ k₁ ≤ imSeminorm A₂ k₂ := fun f ↦
  imSeminorm_le_bound A₁ k₁ f fun s hs ↦ by
    have hA' : |s.re| ≤ (A₂ : ℝ) := hs.trans (Nat.cast_le.mpr hA)
    have h1 : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc (1 + |s.im|) ^ k₁ * ‖f s‖
        ≤ (1 + |s.im|) ^ k₂ * ‖f s‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hk) (norm_nonneg _)
      _ ≤ imSeminorm A₂ k₂ f := le_imSeminorm A₂ k₂ f hA'

/-- The imaginary-weighted strip seminorm family `(A, k) ↦ imSeminorm A k` is directed. -/
theorem directed_imSeminorm : Directed (· ≤ ·) (fun p : ℕ × ℕ ↦ imSeminorm p.1 p.2) :=
  fun ⟨A₁, k₁⟩ ⟨A₂, k₂⟩ ↦
    ⟨⟨max A₁ A₂, max k₁ k₂⟩,
      imSeminorm_mono (le_max_left A₁ A₂) (le_max_left k₁ k₂),
      imSeminorm_mono (le_max_right A₁ A₂) (le_max_right k₁ k₂)⟩

/-- Domination `imSeminorm A k f ≤ seminorm (A, k) f`. -/
theorem imSeminorm_le_seminorm (A k : ℕ) (f : AnalyticSchwartz) :
    imSeminorm A k f ≤ seminorm (A, k) f :=
  imSeminorm_le_bound A k f fun s hs ↦ by
    have hpow : (1 + |s.im|) ^ k ≤ (1 + ‖s‖) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith [Complex.abs_im_le_norm s]) k
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
      (mul_norm_le_seminorm A k f (mem_closedStrip_iff.mpr hs))

/-- Reverse domination `seminorm (A, k) f ≤ (1 + A)^k * imSeminorm A k f`. -/
theorem seminorm_le_imSeminorm (A k : ℕ) (f : AnalyticSchwartz) :
    seminorm (A, k) f ≤ (1 + (A : ℝ)) ^ k * imSeminorm A k f :=
  seminorm_le_iff.mpr fun s hs ↦ by
    have hre : |s.re| ≤ (A : ℝ) := mem_closedStrip_iff.mp hs
    have h1s : 1 + ‖s‖ ≤ (1 + (A : ℝ)) * (1 + |s.im|) := by
      have hnorm : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      have him0 : 0 ≤ |s.im| := abs_nonneg s.im
      nlinarith
    have hpow : (1 + ‖s‖) ^ k ≤ (1 + (A : ℝ)) ^ k * (1 + |s.im|) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1s k
    calc (1 + ‖s‖) ^ k * ‖f s‖
        ≤ ((1 + (A : ℝ)) ^ k * (1 + |s.im|) ^ k) * ‖f s‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (1 + (A : ℝ)) ^ k * ((1 + |s.im|) ^ k * ‖f s‖) := by ring
      _ ≤ (1 + (A : ℝ)) ^ k * imSeminorm A k f :=
          mul_le_mul_of_nonneg_left (le_imSeminorm A k f hre) (by positivity)

private lemma comap_nhds_zero_le_of_le_mul {r₁ r₂ : Seminorm ℂ AnalyticSchwartz} {C : ℝ}
    (hC : 0 < C) (hle : ∀ f, r₁ f ≤ C * r₂ f) :
    Filter.comap r₂ (𝓝 0) ≤ Filter.comap r₁ (𝓝 0) := by
  rw [(Metric.nhds_basis_ball.comap r₂).le_basis_iff (Metric.nhds_basis_ball.comap r₁)]
  intro ε hε
  refine ⟨ε / C, div_pos hε hC, fun f hf ↦ ?_⟩
  simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (apply_nonneg _ _)] at hf ⊢
  calc r₁ f ≤ C * r₂ f := hle f
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hf hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- The imaginary-weighted seminorm family `(A, k) ↦ imSeminorm A k` generates the same locally
convex topology on `AnalyticSchwartz` as `seminorm`. -/
theorem withSeminorms_imSeminorm :
    WithSeminorms (fun p : ℕ × ℕ ↦ imSeminorm p.1 p.2) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf seminorm).mp withSeminorms]
  congr 1
  funext p
  refine le_antisymm
    (comap_nhds_zero_le_of_le_mul (C := 1) one_pos fun f ↦ by
      simpa only [one_mul] using imSeminorm_le_seminorm p.1 p.2 f)
    (comap_nhds_zero_le_of_le_mul (C := (1 + (p.1 : ℝ)) ^ p.2) (by positivity) fun f ↦
      seminorm_le_imSeminorm p.1 p.2 f)

/-! ### Non-vanishing Gaussian and shifted Gaussian witnesses -/

private lemma pow_mul_exp_neg_sq_le (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t ^ k * Real.exp (-t ^ 2) ≤ (k ! : ℝ) + 1 := by
  by_cases ht1 : t ≤ 1
  · have h1 : t ^ k ≤ 1 := pow_le_one₀ ht ht1
    have h2 : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc t ^ k * Real.exp (-t ^ 2) ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ ≤ (k ! : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (k ! : ℝ) by positivity]
  · push Not at ht1
    have hterm : (t ^ 2) ^ k / (k ! : ℝ) ≤ Real.exp (t ^ 2) :=
      Real.pow_div_factorial_le_exp (t ^ 2) (by positivity) k
    have hexp_inv : Real.exp (-t ^ 2) ≤ (k ! : ℝ) / (t ^ 2) ^ k := by
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (k ! : ℝ))).mp hterm
      rw [inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith
    have htk : t ^ k ≤ (t ^ 2) ^ k := pow_le_pow_left₀ ht (by nlinarith) k
    calc t ^ k * Real.exp (-t ^ 2)
        ≤ (t ^ 2) ^ k * ((k ! : ℝ) / (t ^ 2) ^ k) :=
          mul_le_mul htk hexp_inv (Real.exp_pos _).le (by positivity)
      _ = (k ! : ℝ) := by field_simp [(by positivity : (t ^ 2) ^ k ≠ 0)]
      _ ≤ (k ! : ℝ) + 1 := by linarith

private lemma max_one_pow_mul_exp_neg_sq_le (m : ℕ) (y : ℝ) :
    (max 1 |y|) ^ m * Real.exp (-y ^ 2) ≤ (m ! : ℝ) + 2 := by
  rcases le_total |y| 1 with hle | hge
  · rw [max_eq_left hle, one_pow, one_mul]
    have hle1 : Real.exp (-y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [show (0 : ℝ) ≤ (m ! : ℝ) by positivity]
  · rw [max_eq_right hge]
    have h1 := pow_mul_exp_neg_sq_le m |y| (abs_nonneg _)
    rw [sq_abs] at h1
    linarith

private lemma norm_exp_sub_sq_le {s z₀ : ℂ} {A : ℝ} (hre : |(s - z₀).re| ≤ A) :
    ‖Complex.exp ((s - z₀) ^ 2)‖ ≤ Real.exp (A ^ 2) * Real.exp (-(s - z₀).im ^ 2) := by
  have hsq_re : ((s - z₀) ^ 2).re = (s - z₀).re ^ 2 - (s - z₀).im ^ 2 := by
    simp [sq, Complex.mul_re]
  rw [Complex.norm_exp, hsq_re, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (s - z₀).re ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs (s - z₀).re]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  linarith

/-- The vertically shifted Gaussian `s ↦ exp ((s - z₀) ^ 2)` in `AnalyticSchwartz`.
For `z₀.re = 0`, it satisfies `shiftedGaussian z₀ z₀ = 1` and its strip seminorms grow at most
polynomially in `1 + ‖z₀‖` (`seminorm_shiftedGaussian_le`). -/
def shiftedGaussian (z₀ : ℂ) : AnalyticSchwartz where
  toFun := fun s ↦ Complex.exp ((s - z₀) ^ 2)
  differentiable' := ((differentiable_id.sub_const z₀).pow 2).cexp
  rapidDecay' := fun R m ↦ by
    set A : ℝ := (R : ℝ) + |z₀.re|
    refine ⟨Real.exp (A ^ 2) * ((2 * (1 + (R : ℝ) + ‖z₀‖)) ^ m * ((m ! : ℝ) + 2)),
      by positivity, fun s hs ↦ ?_⟩
    have hre_s : |s.re| ≤ (R : ℝ) := mem_closedStrip_iff.mp hs
    have hre_diff : |(s - z₀).re| ≤ A := by
      rw [Complex.sub_re]
      linarith [abs_sub s.re z₀.re]
    have hnorm_exp := norm_exp_sub_sq_le hre_diff
    have h1s : 1 + ‖s‖ ≤ 2 * (1 + (R : ℝ) + ‖z₀‖) * max 1 |(s - z₀).im| := by
      have him : |s.im| ≤ |(s - z₀).im| + |z₀.im| := by
        simpa [Complex.sub_im, sub_add_cancel] using abs_add_le (s.im - z₀.im) z₀.im
      have hnorm_le : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      have hz_im : |z₀.im| ≤ ‖z₀‖ := Complex.abs_im_le_norm z₀
      have hmax1 : (1 : ℝ) ≤ max 1 |(s - z₀).im| := le_max_left _ _
      have hmax2 : |(s - z₀).im| ≤ max 1 |(s - z₀).im| := le_max_right _ _
      have hz0 : 0 ≤ ‖z₀‖ := norm_nonneg z₀
      nlinarith
    have hpow : (1 + ‖s‖) ^ m ≤
        (2 * (1 + (R : ℝ) + ‖z₀‖)) ^ m * (max 1 |(s - z₀).im|) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1s m
    have hmax_exp := max_one_pow_mul_exp_neg_sq_le m (s - z₀).im
    calc (1 + ‖s‖) ^ m * ‖Complex.exp ((s - z₀) ^ 2)‖
        ≤ ((2 * (1 + (R : ℝ) + ‖z₀‖)) ^ m * (max 1 |(s - z₀).im|) ^ m) *
            (Real.exp (A ^ 2) * Real.exp (-(s - z₀).im ^ 2)) :=
          mul_le_mul hpow hnorm_exp (norm_nonneg _) (by positivity)
      _ = Real.exp (A ^ 2) * ((2 * (1 + (R : ℝ) + ‖z₀‖)) ^ m *
            ((max 1 |(s - z₀).im|) ^ m * Real.exp (-(s - z₀).im ^ 2))) := by ring
      _ ≤ Real.exp (A ^ 2) * ((2 * (1 + (R : ℝ) + ‖z₀‖)) ^ m * ((m ! : ℝ) + 2)) := by gcongr

theorem shiftedGaussian_apply (z₀ s : ℂ) :
    shiftedGaussian z₀ s = Complex.exp ((s - z₀) ^ 2) := by rfl

theorem shiftedGaussian_self (z₀ : ℂ) : shiftedGaussian z₀ z₀ = 1 := by
  simp [shiftedGaussian_apply]

theorem shiftedGaussian_ne_zero (z₀ s : ℂ) : shiftedGaussian z₀ s ≠ 0 := Complex.exp_ne_zero _

/-- Explicit polynomial-in-`(1 + ‖z₀‖)` strip seminorm bound for `shiftedGaussian z₀` when
`z₀.re = 0`. -/
theorem seminorm_shiftedGaussian_le {z₀ : ℂ} (hz₀ : z₀.re = 0) (R m : ℕ) :
    seminorm (R, m) (shiftedGaussian z₀) ≤
      Real.exp ((R : ℝ) ^ 2) * ((2 * (1 + (R : ℝ))) ^ m * ((m ! : ℝ) + 2)) *
        (1 + ‖z₀‖) ^ m := by
  rw [seminorm_le_iff]
  intro s hs
  rw [shiftedGaussian_apply]
  have hre_s : |s.re| ≤ (R : ℝ) := mem_closedStrip_iff.mp hs
  have hnorm_exp : ‖Complex.exp ((s - z₀) ^ 2)‖ ≤
      Real.exp ((R : ℝ) ^ 2) * Real.exp (-(s - z₀).im ^ 2) :=
    norm_exp_sub_sq_le (by simpa [Complex.sub_re, hz₀] using hre_s)
  have h1s : 1 + ‖s‖ ≤ 2 * (1 + (R : ℝ)) * (1 + ‖z₀‖) * max 1 |(s - z₀).im| := by
    have him : |s.im| ≤ |(s - z₀).im| + |z₀.im| := by
      simpa [Complex.sub_im, sub_add_cancel] using abs_add_le (s.im - z₀.im) z₀.im
    have hnorm_le : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have hz_im : |z₀.im| ≤ ‖z₀‖ := Complex.abs_im_le_norm z₀
    have hmax1 : (1 : ℝ) ≤ max 1 |(s - z₀).im| := le_max_left _ _
    have hmax2 : |(s - z₀).im| ≤ max 1 |(s - z₀).im| := le_max_right _ _
    have hz0 : 0 ≤ ‖z₀‖ := norm_nonneg z₀
    have hstep2 : 1 + (R : ℝ) + ‖z₀‖ ≤ (1 + (R : ℝ)) * (1 + ‖z₀‖) := by nlinarith
    have hstep3 : |(s - z₀).im| ≤ (1 + (R : ℝ)) * (1 + ‖z₀‖) * max 1 |(s - z₀).im| := by
      nlinarith
    nlinarith
  have hpow : (1 + ‖s‖) ^ m ≤
      (2 * (1 + (R : ℝ))) ^ m * (1 + ‖z₀‖) ^ m * (max 1 |(s - z₀).im|) ^ m := by
    calc (1 + ‖s‖) ^ m
        ≤ (2 * (1 + (R : ℝ)) * (1 + ‖z₀‖) * max 1 |(s - z₀).im|) ^ m :=
          pow_le_pow_left₀ (by positivity) h1s m
      _ = (2 * (1 + (R : ℝ))) ^ m * (1 + ‖z₀‖) ^ m * (max 1 |(s - z₀).im|) ^ m := by
          rw [mul_pow, mul_pow]
  have hmax_exp := max_one_pow_mul_exp_neg_sq_le m (s - z₀).im
  calc (1 + ‖s‖) ^ m * ‖Complex.exp ((s - z₀) ^ 2)‖
      ≤ ((2 * (1 + (R : ℝ))) ^ m * (1 + ‖z₀‖) ^ m * (max 1 |(s - z₀).im|) ^ m) *
          (Real.exp ((R : ℝ) ^ 2) * Real.exp (-(s - z₀).im ^ 2)) :=
        mul_le_mul hpow hnorm_exp (norm_nonneg _) (by positivity)
    _ = Real.exp ((R : ℝ) ^ 2) * ((2 * (1 + (R : ℝ))) ^ m *
          ((max 1 |(s - z₀).im|) ^ m * Real.exp (-(s - z₀).im ^ 2))) * (1 + ‖z₀‖) ^ m := by ring
    _ ≤ Real.exp ((R : ℝ) ^ 2) * ((2 * (1 + (R : ℝ))) ^ m * ((m ! : ℝ) + 2)) *
          (1 + ‖z₀‖) ^ m := by gcongr

/-- The centered analytic Schwartz Gaussian `s ↦ exp(s^2)`. -/
@[expose]
def gaussian : AnalyticSchwartz := shiftedGaussian 0

theorem gaussian_apply (s : ℂ) : gaussian s = Complex.exp (s ^ 2) := by
  simp [gaussian, shiftedGaussian_apply]

theorem gaussian_ne_zero (s : ℂ) : gaussian s ≠ 0 := shiftedGaussian_ne_zero 0 s

/-- Alias for the centered analytic Schwartz Gaussian `s ↦ exp(s^2)`. -/
abbrev expSq : AnalyticSchwartz := gaussian

theorem expSq_apply (s : ℂ) : expSq s = Complex.exp (s ^ 2) := gaussian_apply s

/-- `expSq` is a nonzero element of `AnalyticSchwartz`. -/
theorem expSq_ne_zero : expSq ≠ 0 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp [expSq_apply] at h0

instance instNontrivial : Nontrivial AnalyticSchwartz :=
  ⟨⟨gaussian, 0, expSq_ne_zero⟩⟩

/-! ### Continuous linear operators and functionals on `AnalyticSchwartz` -/

/-- Multiplication of an `AnalyticSchwartz` function by an entire function that is uniformly
bounded on every bounded vertical strip. -/
def mulVerticalBounded (g : ℂ → ℂ) (hg_diff : Differentiable ℂ g)
    (hg_bdd : IsBoundedOnStrips g) : AnalyticSchwartz →L[ℂ] AnalyticSchwartz :=
  let L : AnalyticSchwartz →ₗ[ℂ] AnalyticSchwartz :=
    { toFun := fun f ↦ ⟨fun s ↦ g s * f s, hg_diff.mul f.differentiable,
        f.rapidDecay.mul_left hg_bdd⟩
      map_add' := fun f₁ f₂ ↦ by
        ext s
        change g s * (f₁ s + f₂ s) = g s * f₁ s + g s * f₂ s
        ring
      map_smul' := fun c f ↦ by
        ext s
        change g s * (c * f s) = c * (g s * f s)
        ring }
  { toLinearMap := L
    cont := by
      refine withSeminorms.continuous_of_isBounded withSeminorms L fun ⟨R, m⟩ ↦ ?_
      obtain ⟨C, hC, hb⟩ := hg_bdd R
      refine ⟨{(R, m)}, (⟨C, hC⟩ : ℝ≥0), fun f ↦ ?_⟩
      simp only [Finset.sup_singleton, Seminorm.comp_apply]
      change seminorm (R, m) (L f) ≤ C * seminorm (R, m) f
      rw [seminorm_le_iff]
      intro s hs
      change (1 + ‖s‖) ^ m * ‖g s * f s‖ ≤ C * seminorm (R, m) f
      rw [norm_mul]
      calc (1 + ‖s‖) ^ m * (‖g s‖ * ‖f s‖)
          = ‖g s‖ * ((1 + ‖s‖) ^ m * ‖f s‖) := by ring
        _ ≤ C * seminorm (R, m) f :=
            mul_le_mul (hb s hs) (mul_norm_le_seminorm R m f hs) (by positivity) hC }

theorem mulVerticalBounded_apply (g : ℂ → ℂ) (hg_diff : Differentiable ℂ g)
    (hg_bdd : IsBoundedOnStrips g) (f : AnalyticSchwartz) (s : ℂ) :
    mulVerticalBounded g hg_diff hg_bdd f s = g s * f s := by rfl

/-- Point evaluation `f ↦ f z` as a continuous linear functional on `AnalyticSchwartz`. -/
def evalCLM (z : ℂ) : StrongDual ℂ AnalyticSchwartz :=
  let L : AnalyticSchwartz →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ⟨L, WithSeminorms.continuous_normedSpace_rng ℂ withSeminorms_imSeminorm L
    ⟨{⟨⌈|z.re|⌉₊, 0⟩}, 1, fun f ↦ by
      simp only [Seminorm.comp_apply, coe_normSeminorm, one_smul, Finset.sup_singleton]
      change ‖f z‖ ≤ imSeminorm ⌈|z.re|⌉₊ 0 f
      simpa only [pow_zero, one_mul] using le_imSeminorm ⌈|z.re|⌉₊ 0 f (Nat.le_ceil _)⟩⟩

theorem evalCLM_apply (z : ℂ) (f : AnalyticSchwartz) : evalCLM z f = f z := by rfl

/-- Cauchy-estimate strip bound for the complex derivative of `f : AnalyticSchwartz`. -/
theorem deriv_strip_bound (f : AnalyticSchwartz) (A k : ℕ) (s : ℂ) (hs : |s.re| ≤ A) :
    (1 + |s.im|) ^ k * ‖deriv f s‖ ≤ (2 : ℝ) ^ k * imSeminorm (A + 1) k f := by
  have hcderiv : Complex.cderiv 1 f s = deriv f s :=
    Complex.cderiv_eq_deriv isOpen_univ f.differentiable.differentiableOn one_pos (subset_univ _)
  have hM : ∀ w ∈ sphere s 1, ‖f w‖ ≤ (2 : ℝ) ^ k / (1 + |s.im|) ^ k * imSeminorm (A + 1) k f := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have hw_re : |w.re| ≤ ((A + 1 : ℕ) : ℝ) := by
      have hdiff : |w.re - s.re| ≤ 1 := by
        simpa only [Complex.sub_re, hw] using Complex.abs_re_le_norm (w - s)
      have htri : |w.re| ≤ |s.re| + |w.re - s.re| := by
        simpa only [add_sub_cancel] using abs_add_le s.re (w.re - s.re)
      push_cast
      linarith
    have hw_im_diff : |s.im - w.im| ≤ 1 := by
      have hsw : ‖s - w‖ = 1 := by rw [norm_sub_rev]; exact hw
      have h1 : |s.im - w.im| ≤ ‖s - w‖ := by
        simpa only [Complex.sub_im] using Complex.abs_im_le_norm (s - w)
      exact h1.trans_eq hsw
    have him : 1 + |s.im| ≤ 2 * (1 + |w.im|) := by
      have htri : |s.im| ≤ |w.im| + |s.im - w.im| := by
        simpa only [add_sub_cancel] using abs_add_le w.im (s.im - w.im)
      linarith [abs_nonneg w.im]
    have hpow : (1 + |s.im|) ^ k ≤ 2 ^ k * (1 + |w.im|) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) him k
    have hpos : (0 : ℝ) < (1 + |s.im|) ^ k := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀' hpos]
    calc (1 + |s.im|) ^ k * ‖f w‖
        ≤ (2 ^ k * (1 + |w.im|) ^ k) * ‖f w‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 2 ^ k * ((1 + |w.im|) ^ k * ‖f w‖) := by ring
      _ ≤ 2 ^ k * imSeminorm (A + 1) k f :=
          mul_le_mul_of_nonneg_left (le_imSeminorm (A + 1) k f hw_re) (by positivity)
  have hle := Complex.norm_cderiv_le one_pos hM
  rw [hcderiv, div_one] at hle
  have hpos : (0 : ℝ) < (1 + |s.im|) ^ k := by positivity
  calc (1 + |s.im|) ^ k * ‖deriv f s‖
      ≤ (1 + |s.im|) ^ k * ((2 : ℝ) ^ k / (1 + |s.im|) ^ k * imSeminorm (A + 1) k f) :=
        mul_le_mul_of_nonneg_left hle hpos.le
    _ = (2 : ℝ) ^ k * imSeminorm (A + 1) k f := by field_simp [hpos.ne']

/-- Complex differentiation `f ↦ deriv f` as a continuous linear endomorphism of
`AnalyticSchwartz`. -/
def derivCLM : AnalyticSchwartz →L[ℂ] AnalyticSchwartz :=
  let L : AnalyticSchwartz →ₗ[ℂ] AnalyticSchwartz :=
    { toFun := fun f ↦
        ofImDecay (deriv f) (Differentiable.deriv f.differentiable) fun A k ↦
          ⟨(2 : ℝ) ^ k * imSeminorm (A + 1) k f, fun s hs ↦ deriv_strip_bound f A k s hs⟩
      map_add' := fun f g ↦ ext fun s ↦ deriv_add (f.differentiable s) (g.differentiable s)
      map_smul' := fun c f ↦ ext fun s ↦ by
        change deriv (fun z ↦ c * f z) s = c * deriv f s
        exact deriv_const_mul c (f.differentiable s) }
  ⟨L, WithSeminorms.continuous_of_isBounded withSeminorms_imSeminorm withSeminorms_imSeminorm L
    fun ⟨A, k⟩ ↦
      ⟨{⟨A + 1, k⟩}, (2 : ℝ≥0) ^ k, fun f ↦ by
        simp only [Seminorm.comp_apply, _root_.smul_apply, Finset.sup_singleton, NNReal.smul_def,
          smul_eq_mul, NNReal.coe_pow, NNReal.coe_ofNat]
        exact imSeminorm_le_bound A k (L f) fun s hs ↦ deriv_strip_bound f A k s hs⟩⟩

theorem derivCLM_apply (f : AnalyticSchwartz) (s : ℂ) : derivCLM f s = deriv f s := by rfl

/-- Iterated differentiation `derivCLM ^ k` computes `iteratedDeriv k f`. -/
theorem derivCLM_pow_apply (k : ℕ) (f : AnalyticSchwartz) (s : ℂ) :
    (derivCLM ^ k) f s = iteratedDeriv k f s := by
  induction k generalizing f s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', iteratedDeriv_succ]
    have hfun : ((derivCLM ^ k) f : ℂ → ℂ) = iteratedDeriv k f := funext (ih f)
    change deriv ((derivCLM ^ k) f) s = deriv (iteratedDeriv k f) s
    rw [hfun]

/-- Evaluation of the `m`-th derivative `f ↦ iteratedDeriv m f z₀` as a continuous linear
functional on `AnalyticSchwartz`. -/
def derivEvalCLM (z₀ : ℂ) (m : ℕ) : StrongDual ℂ AnalyticSchwartz :=
  (evalCLM z₀).comp (derivCLM ^ m)

theorem derivEvalCLM_apply (z₀ : ℂ) (m : ℕ) (f : AnalyticSchwartz) :
    derivEvalCLM z₀ m f = iteratedDeriv m (f : ℂ → ℂ) z₀ := by
  unfold derivEvalCLM
  simp only [ContinuousLinearMap.comp_apply, evalCLM_apply, derivCLM_pow_apply]

/-- Rapid decay of `derivEvalCLM z m f` as `‖z‖ → ∞` (uniformly on `closedStrip R`):
for every `k : ℕ`, `(1 + ‖z‖)^k * ‖derivEvalCLM z m f‖ ≤ m! * 2^k * seminorm (R + 1, k) f`. -/
theorem pow_mul_norm_derivEvalCLM_le (f : AnalyticSchwartz) {R : ℕ} {z : ℂ}
    (hz : z ∈ closedStrip (R : ℝ)) (m k : ℕ) :
    (1 + ‖z‖) ^ k * ‖derivEvalCLM z m f‖ ≤ (m ! : ℝ) * 2 ^ k * seminorm (R + 1, k) f := by
  rw [derivEvalCLM_apply]
  exact weighted_norm_iteratedDeriv_le_of_closedStrip f.differentiable
    (fun _ hw ↦ mul_norm_le_seminorm (R + 1) k f hw) m hz

/-- Argument reflection `f ↦ (s ↦ f (-s))` as a continuous linear automorphism of
`AnalyticSchwartz`. -/
def negArgCLE : AnalyticSchwartz ≃L[ℂ] AnalyticSchwartz :=
  let L : AnalyticSchwartz →ₗ[ℂ] AnalyticSchwartz :=
    { toFun := fun f ↦
        ofImDecay (fun s ↦ f (-s)) (f.differentiable.comp differentiable_neg) fun A k ↦ by
          obtain ⟨C, hC⟩ := f.rapid_decay A k
          refine ⟨C, fun s hs ↦ ?_⟩
          have hneg : |(-s).re| ≤ A := by simpa only [Complex.neg_re, abs_neg] using hs
          simpa only [Complex.neg_im, abs_neg] using hC (-s) hneg
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcont : Continuous L :=
    WithSeminorms.continuous_of_isBounded withSeminorms_imSeminorm withSeminorms_imSeminorm L
      fun ⟨A, k⟩ ↦
        ⟨{⟨A, k⟩}, 1, fun f ↦ by
          simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton]
          refine imSeminorm_le_bound A k (L f) fun s hs ↦ ?_
          have hneg : |(-s).re| ≤ A := by simpa only [Complex.neg_re, abs_neg] using hs
          change (1 + |s.im|) ^ k * ‖f (-s)‖ ≤ imSeminorm A k f
          simpa only [Complex.neg_im, abs_neg] using le_imSeminorm A k f hneg⟩
  { toLinearMap := L
    invFun := L
    left_inv := fun f ↦ ext fun s ↦ by change f (- -s) = f s; rw [neg_neg]
    right_inv := fun f ↦ ext fun s ↦ by change f (- -s) = f s; rw [neg_neg]
    continuous_toFun := hcont
    continuous_invFun := hcont }

theorem negArgCLE_apply (f : AnalyticSchwartz) (s : ℂ) : negArgCLE f s = f (-s) := by rfl

theorem negArgCLE_symm_apply (f : AnalyticSchwartz) (s : ℂ) : negArgCLE.symm f s = f (-s) := by
  rfl

/-! ### Iterated removable-singularity division by `(s - z₀)^j` in `AnalyticSchwartz` -/

/-- Uniform strip bound for `dslope f z₀` when `f z₀ = 0`, completely independent of `z₀`. -/
theorem norm_dslope_strip_bound (f : AnalyticSchwartz) (z₀ : ℂ) (hf : f z₀ = 0)
    (R m : ℕ) {s : ℂ} (hs : s ∈ closedStrip (R : ℝ)) :
    (1 + ‖s‖) ^ m * ‖dslope (f : ℂ → ℂ) z₀ s‖ ≤ 3 ^ m * seminorm (R + 2, m) f := by
  have hdiff_d : Differentiable ℂ (dslope (f : ℂ → ℂ) z₀) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ z₀))).mpr
        f.differentiable.differentiableOn)
  by_cases hdist : 1 ≤ ‖s - z₀‖
  · have hne : s ≠ z₀ := fun h ↦ by subst h; norm_num at hdist
    have hd : dslope (f : ℂ → ℂ) z₀ s = f s / (s - z₀) := by
      rw [dslope_of_ne _ hne, slope_def_field, hf, sub_zero]
    rw [hd, norm_div]
    have hdiv : ‖f s‖ / ‖s - z₀‖ ≤ ‖f s‖ := div_le_self (norm_nonneg _) hdist
    have hmono : seminorm (R, m) f ≤ seminorm (R + 2, m) f :=
      seminorm_mono (Nat.le_add_right R 2) le_rfl f
    have h13 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    calc (1 + ‖s‖) ^ m * (‖f s‖ / ‖s - z₀‖)
        ≤ (1 + ‖s‖) ^ m * ‖f s‖ := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ seminorm (R, m) f := mul_norm_le_seminorm R m f hs
      _ ≤ seminorm (R + 2, m) f := hmono
      _ ≤ 3 ^ m * seminorm (R + 2, m) f := le_mul_of_one_le_left (apply_nonneg _ _) h13
  · push Not at hdist
    have hsph : ∀ w ∈ sphere z₀ 1,
        ‖dslope (f : ℂ → ℂ) z₀ w‖ ≤ 3 ^ m * seminorm (R + 2, m) f / (1 + ‖s‖) ^ m := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have hw_ne : w ≠ z₀ := fun h ↦ by subst h; norm_num at hw
      have hdw : ‖dslope (f : ℂ → ℂ) z₀ w‖ = ‖f w‖ := by
        rw [dslope_of_ne _ hw_ne, slope_def_field, hf, sub_zero, norm_div, hw, div_one]
      rw [hdw]
      have hws : ‖w - s‖ ≤ 2 := by
        calc ‖w - s‖ = ‖(w - z₀) - (s - z₀)‖ := by ring_nf
          _ ≤ ‖w - z₀‖ + ‖s - z₀‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by linarith
          _ = 2 := by norm_num
      have hw_strip : w ∈ closedStrip ((R + 2 : ℕ) : ℝ) := by
        rw [mem_closedStrip_iff]
        have hre_abs : |w.re - s.re| ≤ ‖w - s‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s)
        have htri : |w.re| ≤ |w.re - s.re| + |s.re| := by
          simpa [sub_add_cancel] using abs_add_le (w.re - s.re) s.re
        push_cast
        linarith [mem_closedStrip_iff.mp hs]
      have h1s : 1 + ‖s‖ ≤ 3 * (1 + ‖w‖) := by
        have htri : ‖s‖ ≤ ‖w‖ + 2 := by
          have h1 := norm_add_le (s - w) w
          rw [sub_add_cancel, norm_sub_rev] at h1
          linarith
        linarith [norm_nonneg w]
      have hpow : (1 + ‖s‖) ^ m ≤ 3 ^ m * (1 + ‖w‖) ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h1s m
      rw [le_div_iff₀ (by positivity)]
      calc ‖f w‖ * (1 + ‖s‖) ^ m
          ≤ ‖f w‖ * (3 ^ m * (1 + ‖w‖) ^ m) :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = 3 ^ m * ((1 + ‖w‖) ^ m * ‖f w‖) := by ring
        _ ≤ 3 ^ m * seminorm (R + 2, m) f :=
            mul_le_mul_of_nonneg_left (mul_norm_le_seminorm (R + 2) m f hw_strip) (by positivity)
    have hmax : ‖dslope (f : ℂ → ℂ) z₀ s‖ ≤
        3 ^ m * seminorm (R + 2, m) f / (1 + ‖s‖) ^ m := by
      have hball_mem : s ∈ closure (ball z₀ 1) := by
        rw [closure_ball z₀ one_ne_zero, mem_closedBall, dist_eq_norm]
        exact hdist.le
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball z₀ 1) isBounded_ball
        hdiff_d.differentiableOn.diffContOnCl (fun w hw ↦ hsph w ?_) hball_mem
      rw [frontier_ball z₀ one_ne_zero] at hw
      exact hw
    have hpos : 0 < (1 + ‖s‖) ^ m := by positivity
    have hmul := (le_div_iff₀ hpos).mp hmax
    linarith

/-- One-step division by `(s - z₀)` via `dslope`, preserving `AnalyticSchwartz` when `f z₀ = 0`,
with uniform strip seminorm control independent of `z₀`. -/
def divSubOne (f : AnalyticSchwartz) (z₀ : ℂ) (hf : f z₀ = 0) : AnalyticSchwartz where
  toFun := dslope (f : ℂ → ℂ) z₀
  differentiable' := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ z₀))).mpr
      f.differentiable.differentiableOn
  rapidDecay' := fun R m ↦
    ⟨3 ^ m * seminorm (R + 2, m) f, by positivity,
      fun _ hs ↦ norm_dslope_strip_bound f z₀ hf R m hs⟩

theorem divSubOne_apply_of_ne (f : AnalyticSchwartz) (z₀ : ℂ) (hf : f z₀ = 0) {s : ℂ}
    (hs : s ≠ z₀) :
    divSubOne f z₀ hf s = f s / (s - z₀) := by
  change dslope (f : ℂ → ℂ) z₀ s = f s / (s - z₀)
  rw [dslope_of_ne _ hs, slope_def_field, hf, sub_zero]

theorem mul_sub_divSubOne (f : AnalyticSchwartz) (z₀ : ℂ) (hf : f z₀ = 0) (s : ℂ) :
    (s - z₀) * divSubOne f z₀ hf s = f s := by
  change (s - z₀) * dslope (f : ℂ → ℂ) z₀ s = f s
  simpa [hf] using sub_smul_dslope (f : ℂ → ℂ) z₀ s

/-- Uniform strip seminorm bound for `divSubOne`, independent of `z₀`. -/
theorem seminorm_divSubOne_le (f : AnalyticSchwartz) (z₀ : ℂ) (hf : f z₀ = 0) (R m : ℕ) :
    seminorm (R, m) (divSubOne f z₀ hf) ≤ 3 ^ m * seminorm (R + 2, m) f :=
  seminorm_le_iff.mpr fun _ hs ↦ norm_dslope_strip_bound f z₀ hf R m hs

/-- Analytic order drops by `1` under `divSubOne`. -/
theorem analyticOrderAt_divSubOne (f : AnalyticSchwartz) (z₀ : ℂ) (hf : f z₀ = 0) :
    1 + analyticOrderAt (divSubOne f z₀ hf : ℂ → ℂ) z₀ = analyticOrderAt (f : ℂ → ℂ) z₀ := by
  have heq : (f : ℂ → ℂ) = (fun s ↦ s - z₀) * (divSubOne f z₀ hf : ℂ → ℂ) := by
    ext s; exact (mul_sub_divSubOne f z₀ hf s).symm
  have hmul : analyticOrderAt (f : ℂ → ℂ) z₀ =
      analyticOrderAt (fun s ↦ s - z₀) z₀ + analyticOrderAt (divSubOne f z₀ hf : ℂ → ℂ) z₀ := by
    rw [heq]
    exact analyticOrderAt_mul (analyticAt_id.sub analyticAt_const)
      ((divSubOne f z₀ hf).analyticAt z₀)
  have hlin : analyticOrderAt (fun s : ℂ ↦ s - z₀) z₀ = 1 := by
    have hana : AnalyticAt ℂ (fun s : ℂ ↦ s - z₀) z₀ := analyticAt_id.sub analyticAt_const
    rw [show (1 : ℕ∞) = (1 : ℕ) from rfl, hana.analyticOrderAt_eq_natCast]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
      Filter.Eventually.of_forall fun z ↦ by simp⟩
  rw [hlin] at hmul
  exact hmul.symm

/-- If `j + 1 ≤ analyticOrderAt f z₀`, then `f z₀ = 0`. -/
theorem eq_zero_of_succ_le_order (f : AnalyticSchwartz) (z₀ : ℂ) {j : ℕ}
    (hj : ((j + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) : f z₀ = 0 := by
  have hpos : analyticOrderAt (f : ℂ → ℂ) z₀ ≠ 0 := by
    intro h0; rw [h0] at hj; exact absurd hj (by simp)
  exact (f.analyticAt z₀).analyticOrderAt_ne_zero.mp hpos

/-- If `j + 1 ≤ analyticOrderAt f z₀`, then `j ≤ analyticOrderAt (divSubOne f z₀ _) z₀`. -/
theorem le_order_divSubOne (f : AnalyticSchwartz) (z₀ : ℂ) {j : ℕ}
    (hj : ((j + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) :
    (j : ℕ∞) ≤ analyticOrderAt (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj) : ℂ → ℂ) z₀ := by
  have hf0 : f z₀ = 0 := eq_zero_of_succ_le_order f z₀ hj
  have hord := analyticOrderAt_divSubOne f z₀ hf0
  have h1 : (1 : ℕ∞) + (j : ℕ∞) ≤ 1 + analyticOrderAt (divSubOne f z₀ hf0 : ℂ → ℂ) z₀ := by
    rw [hord]; simpa [add_comm] using hj
  exact (WithTop.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp h1

/-- Iterated division `f(s) / (s - z₀)^j` in `AnalyticSchwartz` when `j ≤ analyticOrderAt f z₀`. -/
def divSubPow (f : AnalyticSchwartz) (z₀ : ℂ) :
    (j : ℕ) → ((j : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) → AnalyticSchwartz
  | 0, _ => f
  | j + 1, hj =>
    divSubPow (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj)) z₀ j
      (le_order_divSubOne f z₀ hj)

@[simp]
theorem divSubPow_zero (f : AnalyticSchwartz) (z₀ : ℂ)
    (h : ((0 : ℕ) : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) :
    divSubPow f z₀ 0 h = f := by rfl

theorem mul_pow_sub_divSubPow (f : AnalyticSchwartz) (z₀ : ℂ) (j : ℕ)
    (hj : (j : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) (s : ℂ) :
    (s - z₀) ^ j * divSubPow f z₀ j hj s = f s := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    simp only [divSubPow]
    have h1 := ih (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj)) (le_order_divSubOne f z₀ hj)
    calc (s - z₀) ^ (j + 1) *
          divSubPow (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj)) z₀ j
            (le_order_divSubOne f z₀ hj) s
        = (s - z₀) * ((s - z₀) ^ j *
          divSubPow (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj)) z₀ j
            (le_order_divSubOne f z₀ hj) s) := by ring
      _ = (s - z₀) * divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj) s := by rw [h1]
      _ = f s := mul_sub_divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj) s

theorem divSubPow_apply_of_ne (f : AnalyticSchwartz) (z₀ : ℂ) (j : ℕ)
    (hj : (j : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) {s : ℂ} (hs : s ≠ z₀) :
    divSubPow f z₀ j hj s = f s / (s - z₀) ^ j := by
  have hne : (s - z₀) ^ j ≠ 0 := pow_ne_zero j (sub_ne_zero.mpr hs)
  rw [eq_div_iff hne, mul_comm]
  exact mul_pow_sub_divSubPow f z₀ j hj s

/-- Exact analytic order of `divSubPow f z₀ j hj` at `z₀`. -/
theorem analyticOrderAt_divSubPow (f : AnalyticSchwartz) (z₀ : ℂ) (j : ℕ)
    (hj : (j : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) :
    (j : ℕ∞) + analyticOrderAt (divSubPow f z₀ j hj : ℂ → ℂ) z₀ =
      analyticOrderAt (f : ℂ → ℂ) z₀ := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    simp only [divSubPow]
    have h1 := ih (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj)) (le_order_divSubOne f z₀ hj)
    have h2 := analyticOrderAt_divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj)
    calc ((j + 1 : ℕ) : ℕ∞) +
          analyticOrderAt (divSubPow (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj)) z₀ j
            (le_order_divSubOne f z₀ hj) : ℂ → ℂ) z₀
        = 1 + ((j : ℕ∞) +
          analyticOrderAt (divSubPow (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj)) z₀ j
            (le_order_divSubOne f z₀ hj) : ℂ → ℂ) z₀) := by push_cast; ac_rfl
      _ = 1 + analyticOrderAt (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj) : ℂ → ℂ) z₀ := by
          rw [h1]
      _ = analyticOrderAt (f : ℂ → ℂ) z₀ := h2

/-- Uniform strip seminorm bound for `divSubPow`, completely independent of `z₀`:
`seminorm (R, m) (divSubPow f z₀ j hj) ≤ (3^m)^j * seminorm (R + 2*j, m) f`. -/
theorem seminorm_divSubPow_le (f : AnalyticSchwartz) (z₀ : ℂ) (j : ℕ)
    (hj : (j : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) (R m : ℕ) :
    seminorm (R, m) (divSubPow f z₀ j hj) ≤ (3 ^ m) ^ j * seminorm (R + 2 * j, m) f := by
  induction j generalizing f R with
  | zero => simp
  | succ j ih =>
    simp only [divSubPow]
    have h1 := ih (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj))
      (le_order_divSubOne f z₀ hj) R
    have h2 := seminorm_divSubOne_le f z₀ (eq_zero_of_succ_le_order f z₀ hj) (R + 2 * j) m
    calc seminorm (R, m) (divSubPow (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj)) z₀ j
          (le_order_divSubOne f z₀ hj))
        ≤ (3 ^ m) ^ j * seminorm (R + 2 * j, m)
            (divSubOne f z₀ (eq_zero_of_succ_le_order f z₀ hj)) := h1
      _ ≤ (3 ^ m) ^ j * (3 ^ m * seminorm (R + 2 * j + 2, m) f) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (3 ^ m) ^ (j + 1) * seminorm (R + 2 * (j + 1), m) f := by
          have hr : R + 2 * j + 2 = R + 2 * (j + 1) := by ring
          rw [hr, pow_succ]
          ring

/-- At any other point `z₁ ≠ z₀`, dividing by `(s - z₀)^j` preserves the analytic order at `z₁`. -/
theorem analyticOrderAt_divSubPow_of_ne (f : AnalyticSchwartz) (z₀ : ℂ) (j : ℕ)
    (hj : (j : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) {z₁ : ℂ} (hne : z₁ ≠ z₀) :
    analyticOrderAt (divSubPow f z₀ j hj : ℂ → ℂ) z₁ = analyticOrderAt (f : ℂ → ℂ) z₁ := by
  have heq : (f : ℂ → ℂ) = (fun s ↦ (s - z₀) ^ j) * (divSubPow f z₀ j hj : ℂ → ℂ) := by
    ext s; exact (mul_pow_sub_divSubPow f z₀ j hj s).symm
  have hmul : analyticOrderAt (f : ℂ → ℂ) z₁ =
      analyticOrderAt (fun s ↦ (s - z₀) ^ j) z₁ +
        analyticOrderAt (divSubPow f z₀ j hj : ℂ → ℂ) z₁ := by
    rw [heq]
    exact analyticOrderAt_mul ((analyticAt_id.sub analyticAt_const).pow j)
      ((divSubPow f z₀ j hj).analyticAt z₁)
  have hpow0 : analyticOrderAt (fun s : ℂ ↦ (s - z₀) ^ j) z₁ = 0 :=
    ((analyticAt_id.sub analyticAt_const).pow j).analyticOrderAt_eq_zero.mpr
      (pow_ne_zero j (sub_ne_zero.mpr hne))
  rw [hpow0, zero_add] at hmul
  exact hmul.symm

/-- Vanishing of iterated derivatives below the analytic order. -/
theorem iteratedDeriv_eq_zero_of_lt_analyticOrderAt (f : AnalyticSchwartz) {z₀ : ℂ} {k : ℕ}
    (hk : (k : ℕ∞) < analyticOrderAt (f : ℂ → ℂ) z₀) :
    iteratedDeriv k (f : ℂ → ℂ) z₀ = 0 := by
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀ := by
    cases hord : analyticOrderAt (f : ℂ → ℂ) z₀ with
    | top => simp
    | coe n =>
      rw [hord] at hk
      exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hk)
  let g := divSubPow f z₀ (k + 1) hle
  have hfac : ∀ z, (f : ℂ → ℂ) z = (z - z₀) ^ (k + 1) * (g : ℂ → ℂ) z :=
    fun z ↦ (mul_pow_sub_divSubPow f z₀ (k + 1) hle z).symm
  obtain ⟨R₂, _, hR₂⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := k) (t := 1)
    (fun z ↦ g.analyticAt z) hfac
  simpa using hR₂ z₀

/-- Explicit formula for the `n`-th derivative of `f` at `z₀` when `n ≤ analyticOrderAt f z₀`:
`iteratedDeriv n f z₀ = n! * divSubPow f z₀ n hn z₀`. -/
theorem iteratedDeriv_eq_factorial_mul_divSubPow (f : AnalyticSchwartz) {z₀ : ℂ} (n : ℕ)
    (hn : (n : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) :
    iteratedDeriv n (f : ℂ → ℂ) z₀ = (n ! : ℂ) * divSubPow f z₀ n hn z₀ := by
  let g := divSubPow f z₀ n hn
  have hfac : ∀ z, (f : ℂ → ℂ) z = (z - z₀) ^ (n + 0) * (g : ℂ → ℂ) z :=
    fun z ↦ by simpa using (mul_pow_sub_divSubPow f z₀ n hn z).symm
  obtain ⟨R₂, _, hR₂⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := n) (t := 0)
    (fun z ↦ g.analyticAt z) hfac
  have hval := hR₂ z₀
  simp only [pow_zero, one_mul, add_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self,
    zero_mul] at hval
  exact hval

/-- Nonvanishing of the `n`-th derivative when `analyticOrderAt f z₀ = n`. -/
theorem iteratedDeriv_ne_zero_of_analyticOrderAt_eq (f : AnalyticSchwartz) {z₀ : ℂ} {n : ℕ}
    (hn : analyticOrderAt (f : ℂ → ℂ) z₀ = (n : ℕ∞)) :
    iteratedDeriv n (f : ℂ → ℂ) z₀ ≠ 0 := by
  have hle : (n : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀ := le_of_eq hn.symm
  have hord_g : analyticOrderAt (divSubPow f z₀ n hle : ℂ → ℂ) z₀ = 0 := by
    have h := (analyticOrderAt_divSubPow f z₀ n hle).trans hn
    have h' : (n : ℕ∞) + analyticOrderAt (divSubPow f z₀ n hle : ℂ → ℂ) z₀ = (n : ℕ∞) + 0 := by
      simpa using h
    exact (WithTop.add_left_inj (by simp : (n : ℕ∞) ≠ ⊤)).mp h'
  have hg_ne : divSubPow f z₀ n hle z₀ ≠ 0 :=
    ((divSubPow f z₀ n hle).analyticAt z₀).analyticOrderAt_eq_zero.mp hord_g
  rw [iteratedDeriv_eq_factorial_mul_divSubPow f n hle]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hg_ne

/-- Exact analytic order of `divSubPow f z₀ j hj` when `analyticOrderAt f z₀ = M` and `j ≤ M`. -/
theorem analyticOrderAt_divSubPow_eq_sub (f : AnalyticSchwartz) {z₀ : ℂ} {M j : ℕ}
    (hM : analyticOrderAt (f : ℂ → ℂ) z₀ = (M : ℕ∞)) (hj : j ≤ M)
    (hle : (j : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) :
    analyticOrderAt (divSubPow f z₀ j hle : ℂ → ℂ) z₀ = ((M - j : ℕ) : ℕ∞) := by
  have h := (analyticOrderAt_divSubPow f z₀ j hle).trans hM
  have h' : (j : ℕ∞) + analyticOrderAt (divSubPow f z₀ j hle : ℂ → ℂ) z₀ =
      (j : ℕ∞) + ((M - j : ℕ) : ℕ∞) := by
    rw [h, ← Nat.cast_add, Nat.add_sub_of_le hj]
  exact (WithTop.add_left_inj (by simp : (j : ℕ∞) ≠ ⊤)).mp h'

/-- Nonvanishing of `iteratedDeriv (M - j) (divSubPow f z₀ j hle) z₀` when
`analyticOrderAt f z₀ = M` and `j ≤ M`. -/
theorem divSubPow_iteratedDeriv_ne_zero_at_exact (f : AnalyticSchwartz) {z₀ : ℂ} {M j : ℕ}
    (hM : analyticOrderAt (f : ℂ → ℂ) z₀ = (M : ℕ∞)) (hj : j ≤ M)
    (hle : (j : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) :
    iteratedDeriv (M - j) (divSubPow f z₀ j hle : ℂ → ℂ) z₀ ≠ 0 :=
  iteratedDeriv_ne_zero_of_analyticOrderAt_eq _
    (analyticOrderAt_divSubPow_eq_sub f hM hj hle)

/-- Vanishing of `iteratedDeriv k (divSubPow f z₀ j hle) z₀` for `k < M - j`. -/
theorem divSubPow_iteratedDeriv_eq_zero_of_lt (f : AnalyticSchwartz) {z₀ : ℂ} {M j k : ℕ}
    (hM : analyticOrderAt (f : ℂ → ℂ) z₀ = (M : ℕ∞)) (hj : j ≤ M)
    (hle : (j : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀) (hk : k < M - j) :
    iteratedDeriv k (divSubPow f z₀ j hle : ℂ → ℂ) z₀ = 0 := by
  apply iteratedDeriv_eq_zero_of_lt_analyticOrderAt
  rw [analyticOrderAt_divSubPow_eq_sub f hM hj hle]
  exact_mod_cast hk

/-- At any other point `z₁ ≠ z₀` where `M₁ ≤ analyticOrderAt f z₁`, all derivatives of
`divSubPow f z₀ j hj` of order `k < M₁` vanish at `z₁`. -/
theorem divSubPow_iteratedDeriv_eq_zero_of_ne (f : AnalyticSchwartz) {z₀ z₁ : ℂ} {j k M₁ : ℕ}
    (hj : (j : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₀)
    (hne : z₁ ≠ z₀) (hM₁ : (M₁ : ℕ∞) ≤ analyticOrderAt (f : ℂ → ℂ) z₁) (hk : k < M₁) :
    iteratedDeriv k (divSubPow f z₀ j hj : ℂ → ℂ) z₁ = 0 := by
  apply iteratedDeriv_eq_zero_of_lt_analyticOrderAt
  rw [analyticOrderAt_divSubPow_of_ne f z₀ j hj hne]
  exact lt_of_lt_of_le (by exact_mod_cast hk) hM₁

end AnalyticSchwartz

end PaperLib
