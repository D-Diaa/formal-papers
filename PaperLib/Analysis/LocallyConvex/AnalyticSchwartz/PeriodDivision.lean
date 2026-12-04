/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.AnalyticSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P3.DoubleQuotient

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Periodic and Euler-Product Multipliers and Division on `AnalyticSchwartz`

This module extends `PaperLib.Analysis.LocallyConvex.AnalyticSchwartz` with two families of
exponential-polynomial multipliers and exact division operators on the analytic Schwartz Fréchet
space $\mathcal{AS}(\mathbb{C})$:

1. **Euler factors and finite Euler products**: for complex coefficients $c_k \in \mathbb{C}$ and
   real bases $b_k \in \mathbb{R}$, the Euler factor $s \mapsto 1 - c e^{s \log b}$ and finite
   product $s \mapsto \prod_{k} (1 - c_k e^{s \log b_k})$ are entire, uniformly bounded together
   with all their derivatives on every bounded closed vertical strip, act continuously by
   multiplication on $\mathcal{AS}(\mathbb{C})$, and have exact analytic zero multiplicity equal
   to the number of vanishing factors whenever every $\log b_k \ne 0$.
2. **Periodic multipliers, closed range, continuous division, and $1 - \gamma^{-s}$**: for any
   $c \in \mathbb{C}$ and $L \in \mathbb{R}$, multiplication by $s \mapsto 1 - c e^{L s}$ defines
   a continuous linear endomorphism `mulPeriodCLM c L` on $\mathcal{AS}(\mathbb{C})$. When
   $|c| = 1$ and $L \ne 0$, it is injective with closed range equal to the subspace of functions
   vanishing at every zero of $1 - c e^{L s}$, admits a continuous linear division inverse
   `divPeriodCLM` and topological linear isomorphism `mulPeriodCLE` onto its range, and specializes
   for $1 - \gamma^{-s}$ ($\gamma > 1$) to closed range of $(1 - \gamma^{-s})^2$, topological
   exactness of the double quotient, an induced quotient topological isomorphism, and the explicit
   derivative-renormalization formula at each periodic zero $z_m = 2\pi i m / \log \gamma$.

## Main definitions

- `PaperLib.AnalyticSchwartz.eulerFactor`, `PaperLib.AnalyticSchwartz.eulerProd`,
  `PaperLib.AnalyticSchwartz.eulerProdCLM`, `PaperLib.AnalyticSchwartz.eulerMultiplicity`:
  Euler factors, finite Euler products, their continuous multiplier operator, and zero counts.
- `PaperLib.AnalyticSchwartz.mulPeriodCLM`, `PaperLib.AnalyticSchwartz.rawDivPeriod`,
  `PaperLib.AnalyticSchwartz.divPeriodCLM`, `PaperLib.AnalyticSchwartz.mulPeriodCLE`:
  periodic multiplier operators, entire quotient functions, continuous division inverses, and
  topological range isomorphisms.
- `PaperLib.AnalyticSchwartz.mulGammaCLM`, `PaperLib.AnalyticSchwartz.mulGammaSqCLM`,
  `PaperLib.AnalyticSchwartz.divGammaCLM`, `PaperLib.AnalyticSchwartz.mulGammaCLE`,
  `PaperLib.AnalyticSchwartz.mulGammaSqQuotientCLE`: specialization to $1 - \gamma^{-s}$ and
  $(1 - \gamma^{-s})^2$ for $\gamma > 1$.

## Main results

- `PaperLib.AnalyticSchwartz.iteratedDeriv_eulerFactor_succ`,
  `PaperLib.AnalyticSchwartz.isBoundedOnStrips_iteratedDeriv_eulerProd`,
  `PaperLib.AnalyticSchwartz.analyticOrderAt_eulerProd`,
  `PaperLib.AnalyticSchwartz.analyticOrderAt_eulerProdCLM`: derivative formulas, strip bounds,
  and exact zero multiplicities for Euler factors and finite Euler products.
- `PaperLib.AnalyticSchwartz.differentiable_rawDivPeriod`,
  `PaperLib.AnalyticSchwartz.rawDivPeriod_strip_bound`,
  `PaperLib.AnalyticSchwartz.mulPeriodCLM_injective`,
  `PaperLib.AnalyticSchwartz.mem_range_mulPeriodCLM_iff`,
  `PaperLib.AnalyticSchwartz.isClosed_range_mulPeriodCLM`: entireness, uniform maximum-modulus
  strip bounds, injectivity, range characterization, and closed range for periodic multipliers.
- `PaperLib.AnalyticSchwartz.isClosed_range_mulGammaSqCLM`,
  `PaperLib.AnalyticSchwartz.mulGammaSq_quotient_isInducing`,
  `PaperLib.AnalyticSchwartz.divGammaCLM_apply_zeroPoint`: closed range, double-quotient
  topological exactness, and periodic-zero derivative evaluation for $1 - \gamma^{-s}$.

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

open Complex Filter Function Metric PeriodicSchauder Set Topology UniformSpace
open scoped BigOperators NNReal Real

namespace PaperLib

namespace AnalyticSchwartz

/-! ### Euler factors, finite Euler products, and zero multiplicity -/

/-- Single Euler factor `s ↦ 1 - c * exp (s * log b)`. -/
@[expose]
def eulerFactor (c : ℂ) (b : ℝ) (s : ℂ) : ℂ :=
  1 - c * Complex.exp (s * (Real.log b : ℂ))

/-- Definitional expansion of `eulerFactor`. -/
theorem eulerFactor_def (c : ℂ) (b : ℝ) (s : ℂ) :
    eulerFactor c b s = 1 - c * Complex.exp (s * (Real.log b : ℂ)) := rfl

/-- Every Euler factor `eulerFactor c b` is entire. -/
theorem differentiable_eulerFactor (c : ℂ) (b : ℝ) :
    Differentiable ℂ (eulerFactor c b) :=
  (differentiable_const 1).sub
    ((differentiable_const c).mul ((differentiable_id.mul_const _).cexp))

/-- Every Euler factor `eulerFactor c b` is uniformly bounded on every closed vertical strip. -/
theorem isBoundedOnStrips_eulerFactor (c : ℂ) (b : ℝ) :
    IsBoundedOnStrips (eulerFactor c b) := fun R ↦ by
  refine ⟨1 + ‖c‖ * Real.exp ((R : ℝ) * |Real.log b|), by positivity, fun s hs ↦ ?_⟩
  rw [eulerFactor_def]
  have hre : (s * (Real.log b : ℂ)).re = s.re * Real.log b := by
    simp [Complex.mul_re]
  have h1 : s.re * Real.log b ≤ (R : ℝ) * |Real.log b| := by
    calc s.re * Real.log b ≤ |s.re * Real.log b| := le_abs_self _
      _ = |s.re| * |Real.log b| := abs_mul _ _
      _ ≤ (R : ℝ) * |Real.log b| :=
          mul_le_mul_of_nonneg_right (mem_closedStrip_iff.mp hs) (abs_nonneg _)
  calc ‖1 - c * Complex.exp (s * (Real.log b : ℂ))‖
      ≤ ‖(1 : ℂ)‖ + ‖c * Complex.exp (s * (Real.log b : ℂ))‖ := norm_sub_le _ _
    _ = 1 + ‖c‖ * Real.exp (s.re * Real.log b) := by
        rw [norm_one, norm_mul, Complex.norm_exp, hre]
    _ ≤ 1 + ‖c‖ * Real.exp ((R : ℝ) * |Real.log b|) := by gcongr

/-- Explicit formula for the `(k + 1)`-th derivative of an Euler factor:
`iteratedDeriv (k + 1) (eulerFactor c b) s = -c * (log b) ^ (k + 1) * exp (s * log b)`. -/
theorem iteratedDeriv_eulerFactor_succ (c : ℂ) (b : ℝ) (k : ℕ) (s : ℂ) :
    iteratedDeriv (k + 1) (eulerFactor c b) s =
      -c * (Real.log b : ℂ) ^ (k + 1) * Complex.exp (s * (Real.log b : ℂ)) := by
  induction k generalizing s with
  | zero =>
    rw [iteratedDeriv_one]
    have h1 : HasDerivAt (fun w : ℂ ↦ w * (Real.log b : ℂ)) (Real.log b : ℂ) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.log b : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ 1 - c * Complex.exp (w * (Real.log b : ℂ)))
        (0 - c * (Complex.exp (s * (Real.log b : ℂ)) * (Real.log b : ℂ))) s :=
      (hasDerivAt_const s (1 : ℂ)).sub (h1.cexp.const_mul c)
    have hderiv : deriv (eulerFactor c b) s =
        0 - c * (Complex.exp (s * (Real.log b : ℂ)) * (Real.log b : ℂ)) := h2.deriv
    rw [hderiv, pow_one]
    ring
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (k + 1) (eulerFactor c b) =
        fun w ↦ -c * (Real.log b : ℂ) ^ (k + 1) * Complex.exp (w * (Real.log b : ℂ)) :=
      funext ih
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ ↦ w * (Real.log b : ℂ)) (Real.log b : ℂ) s := by
      simpa using (hasDerivAt_id s).mul_const (Real.log b : ℂ)
    have h2 := h1.cexp.const_mul (-c * (Real.log b : ℂ) ^ (k + 1))
    rw [h2.deriv]
    ring

/-- Product of a finite family of Euler factors:
`eulerProd c b s = ∏ k : Fin N, (1 - c k * exp (s * log (b k)))`. -/
@[expose]
def eulerProd {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) (s : ℂ) : ℂ :=
  ∏ k : Fin N, eulerFactor (c k) (b k) s

/-- Definitional expansion of `eulerProd`. -/
theorem eulerProd_def {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) (s : ℂ) :
    eulerProd c b s = ∏ k : Fin N, eulerFactor (c k) (b k) s := rfl

/-- Every finite Euler product `eulerProd c b` is entire. -/
theorem differentiable_eulerProd {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) :
    Differentiable ℂ (eulerProd c b) := by
  intro s
  exact (Finset.analyticAt_fun_prod Finset.univ
    fun k _ ↦ (differentiable_eulerFactor (c k) (b k)).analyticAt s).differentiableAt

/-- Every finite Euler product `eulerProd c b` is uniformly bounded on closed vertical strips. -/
theorem isBoundedOnStrips_eulerProd {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) :
    IsBoundedOnStrips (eulerProd c b) := fun R ↦ by
  choose C hC hb using fun k : Fin N ↦ isBoundedOnStrips_eulerFactor (c k) (b k) R
  refine ⟨∏ k : Fin N, C k, Finset.prod_nonneg fun k _ ↦ hC k, fun s hs ↦ ?_⟩
  rw [eulerProd_def, norm_prod]
  gcongr with k
  exact hb k s hs

/-- Every `j`-th derivative of `eulerProd c b` is uniformly bounded on every bounded closed
vertical strip (via Cauchy bounds from `isBoundedOnStrips_eulerProd`). -/
theorem isBoundedOnStrips_iteratedDeriv_eulerProd {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ)
    (j : ℕ) : IsBoundedOnStrips (iteratedDeriv j (eulerProd c b)) := fun R ↦ by
  obtain ⟨C, hC, hb⟩ := isBoundedOnStrips_eulerProd c b (R + 1)
  refine ⟨(Nat.factorial j : ℝ) * C, by positivity, fun s hs ↦ ?_⟩
  exact norm_iteratedDeriv_le_of_closedStrip (differentiable_eulerProd c b)
    (fun w hw ↦ hb w (by simpa [mem_closedStrip_iff] using hw)) j hs

/-- The Euler-product multiplier `f ↦ (s ↦ eulerProd c b s * f s)` as a continuous linear
endomorphism of `AnalyticSchwartz`. -/
def eulerProdCLM {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) :
    AnalyticSchwartz →L[ℂ] AnalyticSchwartz :=
  mulVerticalBounded (eulerProd c b) (differentiable_eulerProd c b)
    (isBoundedOnStrips_eulerProd c b)

/-- Pointwise action of `eulerProdCLM`. -/
theorem eulerProdCLM_apply {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ)
    (f : AnalyticSchwartz) (s : ℂ) :
    eulerProdCLM c b f s = eulerProd c b s * f s :=
  mulVerticalBounded_apply (eulerProd c b) (differentiable_eulerProd c b)
    (isBoundedOnStrips_eulerProd c b) f s

/-- At any zero `z₀` of `eulerFactor c b`, its derivative is `-log b`. -/
theorem deriv_eulerFactor_eq_neg_log_of_zero {c : ℂ} {b : ℝ} {z₀ : ℂ}
    (hz : eulerFactor c b z₀ = 0) :
    deriv (eulerFactor c b) z₀ = -(Real.log b : ℂ) := by
  have h1 : c * Complex.exp (z₀ * (Real.log b : ℂ)) = 1 :=
    (sub_eq_zero.mp hz).symm
  have hd := iteratedDeriv_eulerFactor_succ c b 0 z₀
  rw [iteratedDeriv_one, pow_one] at hd
  rw [hd]
  calc -c * (Real.log b : ℂ) * Complex.exp (z₀ * (Real.log b : ℂ))
      = -(c * Complex.exp (z₀ * (Real.log b : ℂ))) * (Real.log b : ℂ) := by ring
    _ = -(Real.log b : ℂ) := by rw [h1]; ring

/-- Every zero of `eulerFactor c b` (whenever `Real.log b ≠ 0`) has analytic order `1`. -/
theorem analyticOrderAt_eulerFactor_of_zero {c : ℂ} {b : ℝ} (hb : Real.log b ≠ 0) {z₀ : ℂ}
    (hz : eulerFactor c b z₀ = 0) :
    analyticOrderAt (eulerFactor c b) z₀ = 1 := by
  have hana : AnalyticAt ℂ (eulerFactor c b) z₀ :=
    (differentiable_eulerFactor c b).analyticAt z₀
  have hlog_ne : -(Real.log b : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hb)
  rw [show (1 : ℕ∞) = (1 : ℕ) from rfl, hana.analyticOrderAt_eq_natCast]
  refine ⟨dslope (eulerFactor c b) z₀, hana.dslope z₀, ?_, Filter.Eventually.of_forall fun z ↦ ?_⟩
  · rw [dslope_same, deriv_eulerFactor_eq_neg_log_of_zero hz]
    exact hlog_ne
  · simpa [pow_one, hz] using (sub_smul_dslope (eulerFactor c b) z₀ z).symm

/-- Nonzero points of `eulerFactor c b` have analytic order `0`. -/
theorem analyticOrderAt_eulerFactor_of_ne_zero {c : ℂ} {b : ℝ} {z₀ : ℂ}
    (hz : eulerFactor c b z₀ ≠ 0) :
    analyticOrderAt (eulerFactor c b) z₀ = 0 :=
  ((differentiable_eulerFactor c b).analyticAt z₀).analyticOrderAt_eq_zero.mpr hz

/-- Multiplicity of `z₀` as a zero of `eulerProd c b`: the number of indices `k : Fin N`
for which `eulerFactor (c k) (b k) z₀ = 0`. -/
def eulerMultiplicity {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) (z₀ : ℂ) : ℕ :=
  by classical exact (Finset.univ.filter fun k : Fin N ↦ eulerFactor (c k) (b k) z₀ = 0).card

/-- Sum representation of `eulerMultiplicity`. -/
theorem eulerMultiplicity_eq_sum {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) (z₀ : ℂ) :
    eulerMultiplicity c b z₀ =
      ∑ k : Fin N, if eulerFactor (c k) (b k) z₀ = 0 then 1 else 0 := by
  classical
  simp only [eulerMultiplicity, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- `eulerMultiplicity c b z₀` is bounded above by the number of factors `N`. -/
theorem eulerMultiplicity_le {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) (z₀ : ℂ) :
    eulerMultiplicity c b z₀ ≤ N := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Positivity characterization of `eulerMultiplicity`. -/
theorem eulerMultiplicity_pos_iff {N : ℕ} (c : Fin N → ℂ) (b : Fin N → ℝ) (z₀ : ℂ) :
    0 < eulerMultiplicity c b z₀ ↔ ∃ k : Fin N, eulerFactor (c k) (b k) z₀ = 0 := by
  classical
  simp [eulerMultiplicity, Finset.card_pos, Finset.Nonempty]

private lemma analyticOrderAt_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    analyticOrderAt (fun z ↦ ∏ i ∈ s, f i z) z₀ = ∑ i ∈ s, analyticOrderAt (f i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  | @insert a t ha ih =>
    have ha_ana : AnalyticAt ℂ (f a) z₀ := hf a (Finset.mem_insert_self a t)
    have ht_ana : AnalyticAt ℂ (fun z ↦ ∏ i ∈ t, f i z) z₀ :=
      Finset.analyticAt_fun_prod t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_eq : (fun z ↦ ∏ i ∈ insert a t, f i z) =
        (f a) * (fun z ↦ ∏ i ∈ t, f i z) := by
      ext z; exact Finset.prod_insert ha
    rw [hprod_eq, Finset.sum_insert ha, analyticOrderAt_mul ha_ana ht_ana,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- When every `Real.log (b k) ≠ 0`, the analytic order of `eulerProd c b` at `z₀` equals
`eulerMultiplicity c b z₀`. -/
theorem analyticOrderAt_eulerProd {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hb : ∀ k, Real.log (b k) ≠ 0) (z₀ : ℂ) :
    analyticOrderAt (eulerProd c b) z₀ = (eulerMultiplicity c b z₀ : ℕ∞) := by
  classical
  change analyticOrderAt (fun s ↦ ∏ k ∈ Finset.univ, eulerFactor (c k) (b k) s) z₀ = _
  rw [analyticOrderAt_finset_prod' Finset.univ _ z₀
    fun k _ ↦ (differentiable_eulerFactor (c k) (b k)).analyticAt z₀]
  rw [eulerMultiplicity, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : eulerFactor (c k) (b k) z₀ = 0
  · simp [hk, analyticOrderAt_eulerFactor_of_zero (hb k) hk]
  · simp [hk, analyticOrderAt_eulerFactor_of_ne_zero hk]

/-- When `f z₀ ≠ 0`, `eulerProdCLM c b f` has the exact same zero multiplicity at `z₀` as
`eulerProd c b`. -/
theorem analyticOrderAt_eulerProdCLM {N : ℕ} {c : Fin N → ℂ} {b : Fin N → ℝ}
    (hb : ∀ k, Real.log (b k) ≠ 0) (f : AnalyticSchwartz) {z₀ : ℂ} (hf : f z₀ ≠ 0) :
    analyticOrderAt (eulerProdCLM c b f : ℂ → ℂ) z₀ = (eulerMultiplicity c b z₀ : ℕ∞) := by
  have heq : (eulerProdCLM c b f : ℂ → ℂ) = eulerProd c b * (f : ℂ → ℂ) := by
    ext s; exact eulerProdCLM_apply c b f s
  rw [heq, analyticOrderAt_mul ((differentiable_eulerProd c b).analyticAt z₀) (f.analyticAt z₀),
    analyticOrderAt_eulerProd hb z₀, (f.analyticAt z₀).analyticOrderAt_eq_zero.mpr hf, add_zero]

/-! ### Periodic multipliers `1 - c * exp (L * s)`, closed range, and continuous division -/

private lemma differentiable_periodFactor (c : ℂ) (L : ℝ) :
    Differentiable ℂ (fun s : ℂ ↦ 1 - c * Complex.exp ((L : ℂ) * s)) :=
  (differentiable_const (1 : ℂ)).sub
    (Differentiable.const_mul
      (Complex.differentiable_exp.comp
        (Differentiable.const_mul differentiable_id (L : ℂ))) c)

private lemma isBoundedOnStrips_periodFactor (c : ℂ) (L : ℝ) :
    IsBoundedOnStrips (fun s : ℂ ↦ 1 - c * Complex.exp ((L : ℂ) * s)) := fun R ↦ by
  refine ⟨1 + ‖c‖ * Real.exp (|L| * (R : ℝ)), by positivity, fun s hs ↦ ?_⟩
  have hre : ((L : ℂ) * s).re = L * s.re := by simp
  have hle : L * s.re ≤ |L| * (R : ℝ) :=
    (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (mem_closedStrip_iff.mp hs) (abs_nonneg L))
  calc ‖1 - c * Complex.exp ((L : ℂ) * s)‖
      ≤ ‖(1 : ℂ)‖ + ‖c * Complex.exp ((L : ℂ) * s)‖ := norm_sub_le _ _
    _ = 1 + ‖c‖ * Real.exp (L * s.re) := by rw [norm_one, norm_mul, Complex.norm_exp, hre]
    _ ≤ 1 + ‖c‖ * Real.exp (|L| * (R : ℝ)) := by gcongr

/-- Multiplication by the periodic entire function `s ↦ 1 - c * exp (L * s)` on
`AnalyticSchwartz`. -/
def mulPeriodCLM (c : ℂ) (L : ℝ) : AnalyticSchwartz →L[ℂ] AnalyticSchwartz :=
  mulVerticalBounded (fun s ↦ 1 - c * Complex.exp ((L : ℂ) * s))
    (differentiable_periodFactor c L) (isBoundedOnStrips_periodFactor c L)

/-- Pointwise action of `mulPeriodCLM`. -/
theorem mulPeriodCLM_apply (c : ℂ) (L : ℝ) (φ : AnalyticSchwartz) (s : ℂ) :
    mulPeriodCLM c L φ s = (1 - c * Complex.exp ((L : ℂ) * s)) * φ s :=
  mulVerticalBounded_apply (fun s ↦ 1 - c * Complex.exp ((L : ℂ) * s))
    (differentiable_periodFactor c L) (isBoundedOnStrips_periodFactor c L) φ s

section PeriodDivision

private lemma period_zero_iff {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0) (z : ℂ) :
    1 - c * Complex.exp ((L : ℂ) * z) = 0 ↔
      z.re = 0 ∧ ∃ n : ℤ, c.arg + L * z.im = 2 * Real.pi * n := by
  have hc_eq : c = Complex.exp ((c.arg : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [hc, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hprod : c * Complex.exp ((L : ℂ) * z) =
      Complex.exp (((L * z.re : ℝ) : ℂ) + (((c.arg + L * z.im : ℝ) : ℂ) * Complex.I)) := by
    nth_rw 1 [hc_eq]
    rw [← Complex.exp_add]
    congr 1
    apply Complex.ext
    · simp
    · simp
  rw [sub_eq_zero, eq_comm, hprod, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hre := congr_arg Complex.re hn
    have him := congr_arg Complex.im hn
    have hre' : L * z.re = 0 := by simpa using hre
    have him' : c.arg + L * z.im = (n : ℝ) * (2 * Real.pi) := by simpa using him
    refine ⟨mul_left_cancel₀ hL (by simpa only [mul_zero] using hre'), n, ?_⟩
    linarith
  · rintro ⟨hre, n, him⟩
    refine ⟨n, ?_⟩
    apply Complex.ext
    · simp [hre]
    · simp [him]; ring

private lemma period_lower_bound_away {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0) :
    ∃ m > 0, ∀ w : ℂ,
      (∀ z : ℂ, 1 - c * Complex.exp ((L : ℂ) * z) = 0 →
        min (1 / 2 : ℝ) (Real.pi / (4 * |L|)) ≤ ‖w - z‖) →
      m ≤ ‖1 - c * Complex.exp ((L : ℂ) * w)‖ := by
  let δ : ℝ := min (1 / 2 : ℝ) (Real.pi / (4 * |L|))
  have hL_pos : 0 < |L| := abs_pos.mpr hL
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos Real.pi_pos (by positivity))
  have hδ_pi : |L| * (δ / 2) ≤ Real.pi / 8 := by
    have h1 : δ ≤ Real.pi / (4 * |L|) := min_le_right _ _
    have h2 : |L| * δ ≤ Real.pi / 4 := by
      calc |L| * δ ≤ |L| * (Real.pi / (4 * |L|)) := mul_le_mul_of_nonneg_left h1 hL_pos.le
        _ = Real.pi / 4 := by field_simp [hL_pos.ne']
    linarith
  let m₁ : ℝ := min (1 - Real.exp (-(|L| * (δ / 2)))) (Real.exp (|L| * (δ / 2)) - 1)
  let m₂ : ℝ := Real.sin (|L| * (δ / 2)) / 2
  have hLd_pos : 0 < |L| * (δ / 2) := mul_pos hL_pos (half_pos hδ_pos)
  have hm₁_pos : 0 < m₁ := by
    refine lt_min ?_ ?_
    · have : Real.exp (-(|L| * (δ / 2))) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hLd_pos)
      linarith
    · have : 1 < Real.exp (|L| * (δ / 2)) := Real.one_lt_exp_iff.mpr hLd_pos
      linarith
  have hm₂_pos : 0 < m₂ := by
    refine div_pos (Real.sin_pos_of_pos_of_lt_pi hLd_pos ?_) two_pos
    linarith [Real.pi_pos]
  let m : ℝ := min m₁ m₂
  refine ⟨m, lt_min hm₁_pos hm₂_pos, fun w hw ↦ ?_⟩
  have hre_norm : ‖c * Complex.exp ((L : ℂ) * w)‖ = Real.exp (L * w.re) := by
    rw [norm_mul, hc, one_mul, Complex.norm_exp]; simp
  by_cases hre : δ / 2 ≤ |w.re|
  · have htri : |1 - Real.exp (L * w.re)| ≤ ‖1 - c * Complex.exp ((L : ℂ) * w)‖ := by
      simpa only [norm_one, hre_norm] using
        abs_norm_sub_norm_le (1 : ℂ) (c * Complex.exp ((L : ℂ) * w))
    have hlow : m₁ ≤ |1 - Real.exp (L * w.re)| := by
      have habs : |L| * (δ / 2) ≤ |L * w.re| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hre hL_pos.le
      rcases le_total 0 (L * w.re) with hpos | hneg
      · rw [abs_of_nonneg hpos] at habs
        have hexp : Real.exp (|L| * (δ / 2)) ≤ Real.exp (L * w.re) := Real.exp_le_exp.mpr habs
        have h1le : 1 ≤ Real.exp (L * w.re) := Real.one_le_exp hpos
        rw [abs_of_nonpos (by linarith)]
        exact (min_le_right _ _).trans (by linarith)
      · rw [abs_of_nonpos hneg] at habs
        have hexp : Real.exp (L * w.re) ≤ Real.exp (-(|L| * (δ / 2))) :=
          Real.exp_le_exp.mpr (by linarith)
        have hle1 : Real.exp (L * w.re) ≤ 1 := Real.exp_le_one_iff.mpr hneg
        rw [abs_of_nonneg (by linarith)]
        exact (min_le_left _ _).trans (by linarith)
    exact (min_le_left m₁ m₂).trans (hlow.trans htri)
  · push Not at hre
    let θ : ℝ := c.arg + L * w.im
    let n : ℤ := round (θ / (2 * Real.pi))
    let z : ℂ := ((2 * Real.pi * n - c.arg) / L : ℝ) * Complex.I
    have hz_zero : 1 - c * Complex.exp ((L : ℂ) * z) = 0 := by
      rw [period_zero_iff hc hL]
      refine ⟨by simp [z], n, ?_⟩
      simp only [z, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      field_simp [hL]
      ring
    have hwz : δ ≤ ‖w - z‖ := hw z hz_zero
    have hnorm_le : ‖w - z‖ ≤ |w.re| + |w.im - z.im| := by
      have h1 : ‖w - z‖ ≤ |(w - z).re| + |(w - z).im| :=
        Complex.norm_le_abs_re_add_abs_im (w - z)
      have hzre : z.re = 0 := by simp [z]
      simpa only [Complex.sub_re, hzre, sub_zero, Complex.sub_im] using h1
    have him_ge : δ / 2 ≤ |w.im - z.im| := by linarith
    have hdiff_eq : θ - 2 * Real.pi * n = L * (w.im - z.im) := by
      have hzim : z.im = (2 * Real.pi * n - c.arg) / L := by simp [z]
      rw [hzim]
      field_simp [hL]
      simp only [θ]
      ring
    have hα_ge : |L| * (δ / 2) ≤ |θ - 2 * Real.pi * n| := by
      rw [hdiff_eq, abs_mul]
      exact mul_le_mul_of_nonneg_left him_ge hL_pos.le
    have hα_le : |θ - 2 * Real.pi * n| ≤ Real.pi := by
      have hr : |θ / (2 * Real.pi) - (n : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hEq : θ - 2 * Real.pi * n = (θ / (2 * Real.pi) - (n : ℝ)) * (2 * Real.pi) := by
        field_simp [Real.pi_pos.ne']
      rw [hEq, abs_mul, abs_of_pos h2pi]
      nlinarith
    have hc_eq : c = Complex.exp ((c.arg : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I c
      rw [hc, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hprod_eq : c * Complex.exp ((L : ℂ) * w) =
        (Real.exp (L * w.re) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      nth_rw 1 [hc_eq]
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp [θ]
      · simp [θ]
    have hprod_im : (1 - c * Complex.exp ((L : ℂ) * w)).im =
        -Real.exp (L * w.re) * Real.sin θ := by
      rw [hprod_eq, Complex.exp_mul_I, Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.add_im,
        Complex.cos_ofReal_im, zero_add, Complex.mul_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, neg_mul]
    have hprod_re : (1 - c * Complex.exp ((L : ℂ) * w)).re =
        1 - Real.exp (L * w.re) * Real.cos θ := by
      rw [hprod_eq, Complex.exp_mul_I, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
        Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hr_low : (1 / 2 : ℝ) ≤ Real.exp (L * w.re) := by
      have h1 : -(Real.pi / 8) ≤ L * w.re := by
        have : |L * w.re| ≤ Real.pi / 8 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left hre.le hL_pos.le).trans hδ_pi
        linarith [(abs_le.mp this).1]
      have h3 : (1 / 2 : ℝ) ≤ Real.exp (-(Real.pi / 8)) := by
        have := Real.add_one_le_exp (-(Real.pi / 8))
        linarith [Real.pi_lt_four]
      exact h3.trans (Real.exp_le_exp.mpr h1)
    let α : ℝ := θ - 2 * Real.pi * n
    have hα_le' : |α| ≤ Real.pi := hα_le
    have hα_ge' : |L| * (δ / 2) ≤ |α| := hα_ge
    have hsin_eq : |Real.sin θ| = |Real.sin α| := by
      have hper : Real.sin θ = Real.sin α := by
        have h : θ = α + n * (2 * Real.pi) := by simp only [α]; ring
        rw [h, Real.sin_add_int_mul_two_pi]
      rw [hper]
    have hcos_eq : Real.cos θ = Real.cos α := by
      have h : θ = α + n * (2 * Real.pi) := by simp only [α]; ring
      rw [h, Real.cos_add_int_mul_two_pi]
    rcases le_or_gt |α| (Real.pi / 2) with hα_half | hα_half
    · have hsin_ge : Real.sin (|L| * (δ / 2)) ≤ |Real.sin α| := by
        have hsin_abs : |Real.sin α| = Real.sin |α| := by
          rcases le_total 0 α with h | h
          · rw [abs_of_nonneg h,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
                ((le_abs_self α).trans hα_le'))]
          · have hneg_le : -α ≤ Real.pi := by
              rw [← abs_of_nonpos h]; exact hα_le'
            have hsin_nonpos : Real.sin α ≤ 0 := by
              have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) hneg_le
              rw [Real.sin_neg] at hpos
              linarith
            rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos hsin_nonpos]
        rw [hsin_abs]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hLd_pos]) hα_half hα_ge'
      have hnorm_ge : m₂ ≤ ‖1 - c * Complex.exp ((L : ℂ) * w)‖ := by
        calc m₂ = (1 / 2) * Real.sin (|L| * (δ / 2)) := by ring
          _ ≤ Real.exp (L * w.re) * |Real.sin θ| := by
              rw [hsin_eq]
              exact mul_le_mul hr_low hsin_ge (Real.sin_nonneg_of_nonneg_of_le_pi
                hLd_pos.le (by linarith [Real.pi_pos])) (Real.exp_pos _).le
          _ = |(1 - c * Complex.exp ((L : ℂ) * w)).im| := by
              rw [hprod_im, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
          _ ≤ ‖1 - c * Complex.exp ((L : ℂ) * w)‖ := Complex.abs_im_le_norm _
      exact (min_le_right m₁ m₂).trans hnorm_ge
    · have hcos_le : Real.cos α ≤ 0 := by
        rw [← Real.cos_abs]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hα_half.le
          (hα_le'.trans (by linarith [Real.pi_pos]))
      have hre_ge : 1 ≤ (1 - c * Complex.exp ((L : ℂ) * w)).re := by
        rw [hprod_re, hcos_eq]
        nlinarith [Real.exp_pos (L * w.re)]
      have hm₂_le1 : m₂ ≤ 1 := by
        have hsin1 := Real.sin_le_one (|L| * (δ / 2))
        change Real.sin (|L| * (δ / 2)) / 2 ≤ 1
        linarith
      have hnorm_ge : m₂ ≤ ‖1 - c * Complex.exp ((L : ℂ) * w)‖ :=
        hm₂_le1.trans (hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
      exact (min_le_right m₁ m₂).trans hnorm_ge

/-- The raw quotient function dividing `φ` by `1 - c * exp (L * s)` with removable singularities
filled by `-(deriv φ s) / L`. -/
def rawDivPeriod (c : ℂ) (L : ℝ) (φ : AnalyticSchwartz) (s : ℂ) : ℂ :=
  if 1 - c * Complex.exp ((L : ℂ) * s) = 0 then -(deriv φ s) / (L : ℂ)
  else φ s / (1 - c * Complex.exp ((L : ℂ) * s))

/-- Pointwise evaluation formula for `rawDivPeriod`. -/
theorem rawDivPeriod_apply (c : ℂ) (L : ℝ) (φ : AnalyticSchwartz) (s : ℂ) :
    rawDivPeriod c L φ s =
      if 1 - c * Complex.exp ((L : ℂ) * s) = 0 then -(deriv φ s) / (L : ℂ)
      else φ s / (1 - c * Complex.exp ((L : ℂ) * s)) := by rfl

private lemma rawDivPeriod_of_eq (c : ℂ) (L : ℝ) (φ : AnalyticSchwartz) {s : ℂ}
    (hs : 1 - c * Complex.exp ((L : ℂ) * s) = 0) :
    rawDivPeriod c L φ s = -(deriv φ s) / (L : ℂ) := by
  simp [rawDivPeriod, hs]

private lemma rawDivPeriod_of_ne (c : ℂ) (L : ℝ) (φ : AnalyticSchwartz) {s : ℂ}
    (hs : 1 - c * Complex.exp ((L : ℂ) * s) ≠ 0) :
    rawDivPeriod c L φ s = φ s / (1 - c * Complex.exp ((L : ℂ) * s)) := by
  simp [rawDivPeriod, hs]

/-- The raw quotient function `rawDivPeriod c L φ` is entire whenever `φ` vanishes at every zero
of `1 - c * exp (L * s)` (for `L ≠ 0`). -/
theorem differentiable_rawDivPeriod {c : ℂ} {L : ℝ} (hL : L ≠ 0)
    (φ : AnalyticSchwartz)
    (hzero : ∀ z : ℂ, 1 - c * Complex.exp ((L : ℂ) * z) = 0 → φ z = 0) :
    Differentiable ℂ (rawDivPeriod c L φ) := by
  let g : ℂ → ℂ := fun s ↦ 1 - c * Complex.exp ((L : ℂ) * s)
  have hg_diff : Differentiable ℂ g := differentiable_periodFactor c L
  have hg_deriv : ∀ z : ℂ, HasDerivAt g (-(c * Complex.exp ((L : ℂ) * z)) * (L : ℂ)) z :=
    fun z ↦ by
      have h1 : HasDerivAt (fun s : ℂ ↦ (L : ℂ) * s) (L : ℂ) z := by
        have := (hasDerivAt_id z).const_mul (L : ℂ)
        rwa [mul_one] at this
      have h2 : HasDerivAt (fun s : ℂ ↦ Complex.exp ((L : ℂ) * s))
          (Complex.exp ((L : ℂ) * z) * (L : ℂ)) z := h1.cexp
      have h3 : HasDerivAt (fun s : ℂ ↦ c * Complex.exp ((L : ℂ) * s))
          (c * (Complex.exp ((L : ℂ) * z) * (L : ℂ))) z := h2.const_mul c
      have h4 : HasDerivAt g (0 - c * (Complex.exp ((L : ℂ) * z) * (L : ℂ))) z :=
        (hasDerivAt_const z (1 : ℂ)).sub h3
      convert h4 using 1
      ring
  intro z
  by_cases hgz : g z = 0
  · have hdslope_g_diff : DifferentiableAt ℂ (dslope g z) z :=
      ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr
        hg_diff.differentiableOn).differentiableAt univ_mem
    have hdslope_φ_diff : DifferentiableAt ℂ (dslope φ z) z :=
      ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr
        φ.differentiable.differentiableOn).differentiableAt univ_mem
    have hcexp : c * Complex.exp ((L : ℂ) * z) = 1 := (sub_eq_zero.mp hgz).symm
    have hdg_val : dslope g z z = -(L : ℂ) := by
      rw [dslope_same, (hg_deriv z).deriv, hcexp, neg_one_mul]
    have hdg_ne : dslope g z z ≠ 0 := by
      rw [hdg_val, neg_ne_zero]
      exact Complex.ofReal_ne_zero.mpr hL
    have hquot_diff : DifferentiableAt ℂ (fun s ↦ dslope φ z s / dslope g z s) z :=
      hdslope_φ_diff.div hdslope_g_diff hdg_ne
    have hne_ev : ∀ᶠ s in 𝓝 z, dslope g z s ≠ 0 :=
      hdslope_g_diff.continuousAt.eventually_ne hdg_ne
    refine hquot_diff.congr_of_eventuallyEq (hne_ev.mono fun s hs ↦ ?_)
    by_cases hsz : s = z
    · subst hsz
      dsimp only
      rw [rawDivPeriod_of_eq c L φ hgz, dslope_same, hdg_val, div_neg, neg_div]
    · have hgs_ne : 1 - c * Complex.exp ((L : ℂ) * s) ≠ 0 := by
        have hfac : (s - z) * dslope g z s = g s := by
          simpa only [smul_eq_mul] using sub_smul_dslope_of_zero hgz s
        change g s ≠ 0
        rw [← hfac]
        exact mul_ne_zero (sub_ne_zero.mpr hsz) hs
      have hfac_φ : (s - z) * dslope φ z s = φ s := by
        simpa only [smul_eq_mul] using sub_smul_dslope_of_zero (hzero z hgz) s
      have hfac_g : (s - z) * dslope g z s = 1 - c * Complex.exp ((L : ℂ) * s) := by
        simpa only [smul_eq_mul] using sub_smul_dslope_of_zero hgz s
      dsimp only
      rw [rawDivPeriod_of_ne c L φ hgs_ne, ← hfac_φ, ← hfac_g,
        mul_div_mul_left _ _ (sub_ne_zero.mpr hsz)]
  · have hne_ev : ∀ᶠ s in 𝓝 z, g s ≠ 0 := (hg_diff z).continuousAt.eventually_ne hgz
    have hquot_diff : DifferentiableAt ℂ (fun s ↦ φ s / g s) z :=
      (φ.differentiable z).div (hg_diff z) hgz
    refine hquot_diff.congr_of_eventuallyEq (hne_ev.mono fun s hs ↦ ?_)
    dsimp only
    exact rawDivPeriod_of_ne c L φ hs

/-- Explicit quantitative strip bound for `rawDivPeriod c L φ` via the maximum modulus principle
on disks around the zeros of `1 - c * exp (L * s)`. -/
theorem rawDivPeriod_strip_bound {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0) :
    ∀ A k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : AnalyticSchwartz,
      (∀ z : ℂ, 1 - c * Complex.exp ((L : ℂ) * z) = 0 → φ z = 0) →
      ∀ s : ℂ, |s.re| ≤ A →
        (1 + |s.im|) ^ k * ‖rawDivPeriod c L φ s‖ ≤ C * imSeminorm (A + 1) k φ := by
  obtain ⟨m, hm_pos, hm⟩ := period_lower_bound_away hc hL
  let δ : ℝ := min (1 / 2 : ℝ) (Real.pi / (4 * |L|))
  have hL_pos : 0 < |L| := abs_pos.mpr hL
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos Real.pi_pos (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_pi : 4 * δ ≤ Real.pi / |L| := by
    have h1 : δ ≤ Real.pi / (4 * |L|) := min_le_right _ _
    calc 4 * δ ≤ 4 * (Real.pi / (4 * |L|)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = Real.pi / |L| := by field_simp [hL_pos.ne']
  intro A k
  refine ⟨(2 : ℝ) ^ k / m, by positivity, fun φ hzero s hs ↦ ?_⟩
  have hψ_diff : Differentiable ℂ (rawDivPeriod c L φ) := differentiable_rawDivPeriod hL φ hzero
  have haway : ∀ w : ℂ, |w.re| ≤ ((A + 1 : ℕ) : ℝ) →
      (∀ z : ℂ, 1 - c * Complex.exp ((L : ℂ) * z) = 0 → δ ≤ ‖w - z‖) →
      (1 + |w.im|) ^ k * ‖rawDivPeriod c L φ w‖ ≤ (1 / m) * imSeminorm (A + 1) k φ := by
    intro w hw_re hw_far
    have hgw_ge : m ≤ ‖1 - c * Complex.exp ((L : ℂ) * w)‖ := hm w hw_far
    have hgw_ne : 1 - c * Complex.exp ((L : ℂ) * w) ≠ 0 :=
      norm_pos_iff.mp (hm_pos.trans_le hgw_ge)
    rw [rawDivPeriod_of_ne c L φ hgw_ne, norm_div, ← mul_div_assoc, one_div, inv_mul_eq_div]
    exact div_le_div₀ (imSeminorm_nonneg (A + 1) k φ) (le_imSeminorm (A + 1) k φ hw_re)
      hm_pos hgw_ge
  by_cases hfar : ∀ z : ℂ, 1 - c * Complex.exp ((L : ℂ) * z) = 0 → δ ≤ ‖s - z‖
  · have hs1 : |s.re| ≤ ((A + 1 : ℕ) : ℝ) := hs.trans (Nat.cast_le.mpr (Nat.le_succ A))
    have h1 := haway s hs1 hfar
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h3 : (1 / m) * imSeminorm (A + 1) k φ ≤
        ((2 : ℝ) ^ k / m) * imSeminorm (A + 1) k φ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 hm_pos.le)
        (imSeminorm_nonneg (A + 1) k φ)
    exact h1.trans h3
  · push Not at hfar
    obtain ⟨z₀, hz₀_zero, hsz₀⟩ := hfar
    have hmax : ∀ w ∈ frontier (ball z₀ δ),
        ‖rawDivPeriod c L φ w‖ ≤
          ((2 : ℝ) ^ k / ((1 + |s.im|) ^ k * m)) * imSeminorm (A + 1) k φ := by
      intro w hw
      have hw_sphere : ‖w - z₀‖ = δ := by
        rw [frontier_ball z₀ hδ_pos.ne'] at hw
        exact mem_sphere_iff_norm.mp hw
      have hw_far : ∀ z : ℂ, 1 - c * Complex.exp ((L : ℂ) * z) = 0 → δ ≤ ‖w - z‖ := by
        intro z hz_zero
        by_cases hzz : z = z₀
        · subst hzz; exact hw_sphere.ge
        · obtain ⟨hz_re, n, hn⟩ := (period_zero_iff hc hL z).mp hz_zero
          obtain ⟨hz₀_re, n₀, hn₀⟩ := (period_zero_iff hc hL z₀).mp hz₀_zero
          have hn_ne : n ≠ n₀ := by
            intro hEq
            subst hEq
            apply hzz
            apply Complex.ext
            · rw [hz_re, hz₀_re]
            · apply mul_left_cancel₀ hL
              linarith
          have hgap : 2 * Real.pi / |L| ≤ ‖z - z₀‖ := by
            have h1 : (1 : ℝ) ≤ |(n : ℝ) - (n₀ : ℝ)| := by
              have : (1 : ℤ) ≤ |n - n₀| := Int.one_le_abs (sub_ne_zero.mpr hn_ne)
              exact_mod_cast this
            have h2 : |L| * |z.im - z₀.im| = 2 * Real.pi * |(n : ℝ) - (n₀ : ℝ)| := by
              rw [← abs_mul,
                show L * (z.im - z₀.im) = 2 * Real.pi * ((n : ℝ) - (n₀ : ℝ)) by linarith,
                abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            have h3 : 2 * Real.pi / |L| ≤ |z.im - z₀.im| := by
              rw [div_le_iff₀' hL_pos]
              nlinarith [Real.pi_pos]
            exact h3.trans (by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀))
          have htri : ‖z - z₀‖ ≤ ‖w - z‖ + ‖w - z₀‖ := by
            calc ‖z - z₀‖ = ‖(w - z₀) - (w - z)‖ := by ring_nf
              _ ≤ ‖w - z₀‖ + ‖w - z‖ := norm_sub_le (w - z₀) (w - z)
              _ = ‖w - z‖ + ‖w - z₀‖ := add_comm _ _
          have h8δ : 8 * δ ≤ 2 * Real.pi / |L| := by
            have : 2 * (4 * δ) ≤ 2 * (Real.pi / |L|) := by linarith
            linarith [mul_div_assoc (2 : ℝ) Real.pi |L|]
          linarith
      have hws : ‖w - s‖ ≤ 2 * δ := by
        have htri : ‖w - s‖ ≤ ‖w - z₀‖ + ‖z₀ - s‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (w - z₀) (z₀ - s)
        have hsz' : ‖z₀ - s‖ < δ := by rwa [norm_sub_rev]
        linarith
      have hw_re : |w.re| ≤ ((A + 1 : ℕ) : ℝ) := by
        have hdiff : |w.re - s.re| ≤ 1 := by
          have := (Complex.abs_re_le_norm (w - s)).trans hws
          simp only [Complex.sub_re] at this
          linarith
        have htri : |w.re| ≤ |s.re| + |w.re - s.re| := by
          simpa only [add_sub_cancel] using abs_add_le s.re (w.re - s.re)
        push_cast
        linarith
      have him : 1 + |s.im| ≤ 2 * (1 + |w.im|) := by
        have hdiff : |s.im - w.im| ≤ 1 := by
          have := (Complex.abs_im_le_norm (w - s)).trans hws
          simp only [Complex.sub_im, abs_sub_comm] at this
          linarith
        have htri : |s.im| ≤ |w.im| + |s.im - w.im| := by
          simpa only [add_sub_cancel] using abs_add_le w.im (s.im - w.im)
        linarith [abs_nonneg w.im]
      have hpow : (1 + |s.im|) ^ k ≤ 2 ^ k * (1 + |w.im|) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) him k
      have hw_bd := haway w hw_re hw_far
      have hpos : (0 : ℝ) < (1 + |s.im|) ^ k := by positivity
      have hnum : (1 + |s.im|) ^ k * ‖rawDivPeriod c L φ w‖ ≤
          2 ^ k * ((1 / m) * imSeminorm (A + 1) k φ) := by
        calc (1 + |s.im|) ^ k * ‖rawDivPeriod c L φ w‖
            ≤ (2 ^ k * (1 + |w.im|) ^ k) * ‖rawDivPeriod c L φ w‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = 2 ^ k * ((1 + |w.im|) ^ k * ‖rawDivPeriod c L φ w‖) := by ring
          _ ≤ 2 ^ k * ((1 / m) * imSeminorm (A + 1) k φ) :=
              mul_le_mul_of_nonneg_left hw_bd (by positivity)
      calc ‖rawDivPeriod c L φ w‖
          = (1 + |s.im|) ^ k * ‖rawDivPeriod c L φ w‖ / (1 + |s.im|) ^ k := by
              field_simp [hpos.ne']
        _ ≤ (2 ^ k * ((1 / m) * imSeminorm (A + 1) k φ)) / (1 + |s.im|) ^ k :=
              div_le_div_of_nonneg_right hnum hpos.le
        _ = ((2 : ℝ) ^ k / ((1 + |s.im|) ^ k * m)) * imSeminorm (A + 1) k φ := by ring
    have hs_mem : s ∈ closure (ball z₀ δ) :=
      subset_closure (by rwa [mem_ball, dist_eq_norm])
    have hmmp := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hψ_diff.diffContOnCl hmax hs_mem
    have hpos : (0 : ℝ) < (1 + |s.im|) ^ k := by positivity
    calc (1 + |s.im|) ^ k * ‖rawDivPeriod c L φ s‖
        ≤ (1 + |s.im|) ^ k *
            (((2 : ℝ) ^ k / ((1 + |s.im|) ^ k * m)) * imSeminorm (A + 1) k φ) :=
          mul_le_mul_of_nonneg_left hmmp hpos.le
      _ = ((2 : ℝ) ^ k / m) * imSeminorm (A + 1) k φ := by field_simp [hpos.ne']

/-- When `‖c‖ = 1` and `L ≠ 0`, `mulPeriodCLM c L` is injective on `AnalyticSchwartz`. -/
theorem mulPeriodCLM_injective {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0) :
    Injective (mulPeriodCLM c L) := by
  intro φ₁ φ₂ hEq
  have hdiff : ∀ s : ℂ, (1 - c * Complex.exp ((L : ℂ) * s)) * (φ₁ s - φ₂ s) = 0 := fun s ↦ by
    have hs := congr_arg (fun ψ : AnalyticSchwartz ↦ ψ s) hEq
    rw [mulPeriodCLM_apply, mulPeriodCLM_apply] at hs
    linear_combination hs
  have hne_zero : ∀ s : ℂ, s.re ≠ 0 → 1 - c * Complex.exp ((L : ℂ) * s) ≠ 0 := fun s hs h0 ↦
    hs ((period_zero_iff hc hL s).mp h0).1
  refine ext fun s ↦ ?_
  by_cases hs : s.re = 0
  · have htend_seq : Tendsto (fun n : ℕ ↦ s + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 s) := by
      have h0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        have hcomp := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0
        simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
      simpa only [add_zero] using tendsto_const_nhds.add h1
    have hzero_seq : ∀ n : ℕ,
        φ₁ (s + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) = φ₂ (s + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) := by
      intro n
      have hre_ne : (s + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)).re ≠ 0 := by
        rw [Complex.add_re, hs, zero_add, Complex.ofReal_re]
        positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hdiff _)).resolve_left (hne_zero _ hre_ne))
    have h1 : Tendsto (fun n : ℕ ↦ φ₁ (s + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))) atTop (𝓝 (φ₁ s)) :=
      (φ₁.continuous.tendsto s).comp htend_seq
    have h2 : Tendsto (fun n : ℕ ↦ φ₂ (s + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))) atTop (𝓝 (φ₂ s)) :=
      (φ₂.continuous.tendsto s).comp htend_seq
    exact tendsto_nhds_unique h1 (by simpa only [hzero_seq] using h2)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (hdiff s)).resolve_left (hne_zero s hs))

/-- Characterization of the range of `mulPeriodCLM c L` (for `‖c‖ = 1`, `L ≠ 0`):
`φ ∈ range (mulPeriodCLM c L)` if and only if `φ` vanishes at every zero of
`1 - c * exp (L * s)`. -/
theorem mem_range_mulPeriodCLM_iff {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0)
    (φ : AnalyticSchwartz) :
    φ ∈ LinearMap.range (mulPeriodCLM c L).toLinearMap ↔
      ∀ z : ℂ, 1 - c * Complex.exp ((L : ℂ) * z) = 0 → φ z = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩ z hz
    change mulPeriodCLM c L ψ z = 0
    rw [mulPeriodCLM_apply, hz, zero_mul]
  · intro hzero
    let ψ : AnalyticSchwartz :=
      ofImDecay (rawDivPeriod c L φ) (differentiable_rawDivPeriod hL φ hzero) fun A k ↦ by
        obtain ⟨C, -, hC⟩ := rawDivPeriod_strip_bound hc hL A k
        exact ⟨C * imSeminorm (A + 1) k φ, hC φ hzero⟩
    refine ⟨ψ, ext fun s ↦ ?_⟩
    change mulPeriodCLM c L ψ s = φ s
    rw [mulPeriodCLM_apply, ofImDecay_apply]
    by_cases hs : 1 - c * Complex.exp ((L : ℂ) * s) = 0
    · rw [hs, zero_mul, hzero s hs]
    · rw [rawDivPeriod_of_ne c L φ hs, mul_div_cancel₀ _ hs]

/-- When `‖c‖ = 1` and `L ≠ 0`, `LinearMap.range (mulPeriodCLM c L)` is a closed submodule of
`AnalyticSchwartz`. -/
theorem isClosed_range_mulPeriodCLM {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0) :
    IsClosed (LinearMap.range (mulPeriodCLM c L).toLinearMap : Set AnalyticSchwartz) := by
  have heq : (LinearMap.range (mulPeriodCLM c L).toLinearMap : Set AnalyticSchwartz) =
      ⋂ z ∈ {z : ℂ | 1 - c * Complex.exp ((L : ℂ) * z) = 0}, (evalCLM z) ⁻¹' {0} := by
    ext φ
    simp only [SetLike.mem_coe, mem_range_mulPeriodCLM_iff hc hL, mem_iInter, mem_preimage,
      mem_singleton_iff, evalCLM_apply]
    rfl
  rw [heq]
  exact isClosed_biInter fun z _ ↦ isClosed_singleton.preimage (evalCLM z).continuous

/-- Continuous linear division inverse `LinearMap.range (mulPeriodCLM c L) →L[ℂ] AnalyticSchwartz`
for `‖c‖ = 1` and `L ≠ 0`. -/
def divPeriodCLM {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0) :
    LinearMap.range (mulPeriodCLM c L).toLinearMap →L[ℂ] AnalyticSchwartz :=
  have hmem : ∀ φ : LinearMap.range (mulPeriodCLM c L).toLinearMap,
      ∀ z : ℂ, 1 - c * Complex.exp ((L : ℂ) * z) = 0 → φ.1 z = 0 := fun φ ↦
    (mem_range_mulPeriodCLM_iff hc hL φ.1).mp φ.2
  let f : LinearMap.range (mulPeriodCLM c L).toLinearMap →ₗ[ℂ] AnalyticSchwartz :=
    { toFun := fun φ ↦
        ofImDecay (rawDivPeriod c L φ.1) (differentiable_rawDivPeriod hL φ.1 (hmem φ)) fun A k ↦ by
          obtain ⟨C, -, hC⟩ := rawDivPeriod_strip_bound hc hL A k
          exact ⟨C * imSeminorm (A + 1) k φ.1, hC φ.1 (hmem φ)⟩
      map_add' := fun φ ψ ↦ ext fun s ↦ by
        change rawDivPeriod c L (φ.1 + ψ.1) s = rawDivPeriod c L φ.1 s + rawDivPeriod c L ψ.1 s
        by_cases hs : 1 - c * Complex.exp ((L : ℂ) * s) = 0
        · rw [rawDivPeriod_of_eq c L _ hs, rawDivPeriod_of_eq c L _ hs,
            rawDivPeriod_of_eq c L _ hs]
          have hderiv : deriv (φ.1 + ψ.1) s = deriv φ.1 s + deriv ψ.1 s :=
            deriv_add (φ.1.differentiable s) (ψ.1.differentiable s)
          rw [hderiv]; ring
        · rw [rawDivPeriod_of_ne c L _ hs, rawDivPeriod_of_ne c L _ hs,
            rawDivPeriod_of_ne c L _ hs, add_apply, add_div]
      map_smul' := fun a φ ↦ ext fun s ↦ by
        change rawDivPeriod c L (a • φ.1) s = a * rawDivPeriod c L φ.1 s
        by_cases hs : 1 - c * Complex.exp ((L : ℂ) * s) = 0
        · rw [rawDivPeriod_of_eq c L _ hs, rawDivPeriod_of_eq c L _ hs]
          have hderiv : deriv (fun z ↦ a * φ.1 z) s = a * deriv φ.1 s :=
            deriv_const_mul a (φ.1.differentiable s)
          change -(deriv (fun z ↦ a * φ.1 z) s) / (L : ℂ) = a * (-(deriv φ.1 s) / (L : ℂ))
          rw [hderiv]; ring
        · rw [rawDivPeriod_of_ne c L _ hs, rawDivPeriod_of_ne c L _ hs, smul_apply, mul_div_assoc] }
  have hsub_ws : WithSeminorms (fun p : ℕ × ℕ ↦
      (imSeminorm p.1 p.2).comp (LinearMap.range (mulPeriodCLM c L).toLinearMap).subtype) :=
    Topology.IsInducing.subtypeVal.withSeminorms withSeminorms_imSeminorm
  ⟨f, WithSeminorms.continuous_of_isBounded hsub_ws withSeminorms_imSeminorm f fun ⟨A, k⟩ ↦ by
    obtain ⟨C, hC_nn, hC⟩ := rawDivPeriod_strip_bound hc hL A k
    refine ⟨{⟨A + 1, k⟩}, C.toNNReal, fun φ ↦ ?_⟩
    simp only [Seminorm.comp_apply, _root_.smul_apply, Finset.sup_singleton, NNReal.smul_def,
      smul_eq_mul, Real.coe_toNNReal _ hC_nn, Submodule.coe_subtype]
    exact imSeminorm_le_bound A k (f φ) fun s hs ↦ hC φ.1 (hmem φ) s hs⟩

/-- Away from the zeros of `1 - c * exp (L * s)`, `divPeriodCLM` divides pointwise. -/
theorem divPeriodCLM_apply_of_ne_zero {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0)
    (φ : LinearMap.range (mulPeriodCLM c L).toLinearMap) {s : ℂ}
    (hs : 1 - c * Complex.exp ((L : ℂ) * s) ≠ 0) :
    divPeriodCLM hc hL φ s = φ.1 s / (1 - c * Complex.exp ((L : ℂ) * s)) := by
  change rawDivPeriod c L φ.1 s = _
  exact rawDivPeriod_of_ne c L φ.1 hs

/-- At any zero `z` of `1 - c * exp (L * s)`, `divPeriodCLM` evaluates to `-(deriv φ z) / L`. -/
theorem divPeriodCLM_apply_of_eq_zero {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0)
    (φ : LinearMap.range (mulPeriodCLM c L).toLinearMap) {z : ℂ}
    (hz : 1 - c * Complex.exp ((L : ℂ) * z) = 0) :
    divPeriodCLM hc hL φ z = -(deriv φ.1 z) / (L : ℂ) := by
  change rawDivPeriod c L φ.1 z = _
  exact rawDivPeriod_of_eq c L φ.1 hz

/-- `mulPeriodCLM c L` composed with `divPeriodCLM hc hL` is the inclusion of the range. -/
@[simp, grind =]
theorem mulPeriodCLM_divPeriodCLM {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0)
    (φ : LinearMap.range (mulPeriodCLM c L).toLinearMap) :
    mulPeriodCLM c L (divPeriodCLM hc hL φ) = φ.1 := by
  refine ext fun s ↦ ?_
  by_cases hs : 1 - c * Complex.exp ((L : ℂ) * s) = 0
  · rw [mulPeriodCLM_apply, hs, zero_mul, ((mem_range_mulPeriodCLM_iff hc hL φ.1).mp φ.2) s hs]
  · rw [mulPeriodCLM_apply, divPeriodCLM_apply_of_ne_zero hc hL φ hs, mul_div_cancel₀ _ hs]

/-- Topological linear isomorphism `AnalyticSchwartz ≃L[ℂ] LinearMap.range (mulPeriodCLM c L)`
induced by multiplication by `1 - c * exp (L * s)` when `‖c‖ = 1` and `L ≠ 0`. -/
@[expose]
def mulPeriodCLE {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0) :
    AnalyticSchwartz ≃L[ℂ] LinearMap.range (mulPeriodCLM c L).toLinearMap :=
  let fwd : AnalyticSchwartz →L[ℂ] LinearMap.range (mulPeriodCLM c L).toLinearMap :=
    (mulPeriodCLM c L).codRestrict (LinearMap.range (mulPeriodCLM c L).toLinearMap)
      fun φ ↦ LinearMap.mem_range_self _ φ
  { toLinearMap := fwd.toLinearMap
    invFun := divPeriodCLM hc hL
    left_inv := fun φ ↦ mulPeriodCLM_injective hc hL (mulPeriodCLM_divPeriodCLM hc hL (fwd φ))
    right_inv := fun φ ↦ Subtype.ext (mulPeriodCLM_divPeriodCLM hc hL φ)
    continuous_toFun := fwd.continuous
    continuous_invFun := (divPeriodCLM hc hL).continuous }

/-- Underlying value of `mulPeriodCLE`. -/
theorem mulPeriodCLE_apply_val {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0)
    (φ : AnalyticSchwartz) :
    (mulPeriodCLE hc hL φ : AnalyticSchwartz) = mulPeriodCLM c L φ := rfl

/-- Inverse of `mulPeriodCLE` is `divPeriodCLM`. -/
theorem mulPeriodCLE_symm_apply {c : ℂ} (hc : ‖c‖ = 1) {L : ℝ} (hL : L ≠ 0)
    (φ : LinearMap.range (mulPeriodCLM c L).toLinearMap) :
    (mulPeriodCLE hc hL).symm φ = divPeriodCLM hc hL φ := rfl

end PeriodDivision

/-! ### Specialization to `1 - γ ^ (-s)` for `γ > 1` -/

section GammaSpecialization

/-- Multiplication by `1 - γ ^ (-s)` on `AnalyticSchwartz`, defined as
`mulPeriodCLM 1 (-Real.log γ)`. -/
@[expose]
def mulGammaCLM (γ : ℝ) : AnalyticSchwartz →L[ℂ] AnalyticSchwartz :=
  mulPeriodCLM 1 (-Real.log γ)

/-- Definitional formula for `mulGammaCLM`. -/
theorem mulGammaCLM_def (γ : ℝ) : mulGammaCLM γ = mulPeriodCLM 1 (-Real.log γ) := rfl

/-- Pointwise formula `(mulGammaCLM γ φ) s = (1 - (γ : ℂ) ^ (-s)) * φ s` for `γ > 0`. -/
@[simp, grind =]
theorem mulGammaCLM_apply {γ : ℝ} (hγ : 0 < γ) (φ : AnalyticSchwartz) (s : ℂ) :
    mulGammaCLM γ φ s = (1 - (γ : ℂ) ^ (-s)) * φ s := by
  have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hpow : (γ : ℂ) ^ (-s) = Complex.exp (((-Real.log γ : ℝ) : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero hγ_ne, ← Complex.ofReal_log hγ.le]
    congr 1
    push_cast
    ring
  simp only [mulGammaCLM, mulPeriodCLM_apply, one_mul, hpow]

/-- Multiplication by `(1 - γ ^ (-s)) ^ 2` on `AnalyticSchwartz`. -/
def mulGammaSqCLM (γ : ℝ) : AnalyticSchwartz →L[ℂ] AnalyticSchwartz :=
  (mulGammaCLM γ).comp (mulGammaCLM γ)

/-- Pointwise formula `(mulGammaSqCLM γ φ) s = (1 - (γ : ℂ) ^ (-s)) ^ 2 * φ s` for `γ > 0`. -/
@[simp, grind =]
theorem mulGammaSqCLM_apply {γ : ℝ} (hγ : 0 < γ) (φ : AnalyticSchwartz) (s : ℂ) :
    mulGammaSqCLM γ φ s = (1 - (γ : ℂ) ^ (-s)) ^ 2 * φ s := by
  simp only [mulGammaSqCLM, ContinuousLinearMap.comp_apply, mulGammaCLM_apply hγ, sq, mul_assoc]

/-- For `γ > 1`, `-Real.log γ ≠ 0`. -/
theorem neg_log_ne_zero {γ : ℝ} (hγ : 1 < γ) : -Real.log γ ≠ 0 :=
  neg_ne_zero.mpr (Real.log_pos hγ).ne'

/-- Continuous linear division inverse of `mulGammaCLM γ` on its range for `γ > 1`. -/
def divGammaCLM {γ : ℝ} (hγ : 1 < γ) :
    LinearMap.range (mulGammaCLM γ).toLinearMap →L[ℂ] AnalyticSchwartz :=
  divPeriodCLM norm_one (neg_log_ne_zero hγ)

/-- Topological isomorphism `AnalyticSchwartz ≃L[ℂ] LinearMap.range (mulGammaCLM γ)` for
`γ > 1`. -/
def mulGammaCLE {γ : ℝ} (hγ : 1 < γ) :
    AnalyticSchwartz ≃L[ℂ] LinearMap.range (mulGammaCLM γ).toLinearMap :=
  mulPeriodCLE norm_one (neg_log_ne_zero hγ)

/-- Underlying value of `mulGammaCLE`. -/
theorem mulGammaCLE_apply_val {γ : ℝ} (hγ : 1 < γ) (φ : AnalyticSchwartz) :
    (mulGammaCLE hγ φ : AnalyticSchwartz) = mulGammaCLM γ φ := by rfl

/-- Inverse of `mulGammaCLE` is `divGammaCLM`. -/
theorem mulGammaCLE_symm_apply {γ : ℝ} (hγ : 1 < γ)
    (φ : LinearMap.range (mulGammaCLM γ).toLinearMap) :
    (mulGammaCLE hγ).symm φ = divGammaCLM hγ φ := by rfl

/-- For `γ > 1`, the range of `(1 - γ ^ (-s)) ^ 2` on `AnalyticSchwartz` is closed. -/
theorem isClosed_range_mulGammaSqCLM {γ : ℝ} (hγ : 1 < γ) :
    IsClosed (LinearMap.range (mulGammaSqCLM γ).toLinearMap : Set AnalyticSchwartz) := by
  let T := mulGammaCLM γ
  let R := LinearMap.range T.toLinearMap
  have hR_closed : IsClosed (R : Set AnalyticSchwartz) :=
    isClosed_range_mulPeriodCLM norm_one (neg_log_ne_zero hγ)
  have heq : (LinearMap.range (mulGammaSqCLM γ).toLinearMap : Set AnalyticSchwartz) =
      (R : Set AnalyticSchwartz) ∩
        Subtype.val '' (((mulGammaCLE hγ).symm) ⁻¹' (R : Set AnalyticSchwartz)) := by
    ext φ
    constructor
    · rintro ⟨ψ, rfl⟩
      have hmem : T (T ψ) ∈ R := LinearMap.mem_range_self T.toLinearMap (T ψ)
      refine ⟨hmem, ⟨T (T ψ), hmem⟩, ?_, rfl⟩
      have hsymm : (mulGammaCLE hγ).symm ⟨T (T ψ), hmem⟩ = T ψ :=
        (mulGammaCLE hγ).symm_apply_apply (T ψ)
      rw [mem_preimage, hsymm]
      exact LinearMap.mem_range_self T.toLinearMap ψ
    · rintro ⟨-, ⟨y, hyR, rfl⟩⟩
      obtain ⟨ψ, hψ⟩ := hyR
      refine ⟨ψ, ?_⟩
      have hTψ : T ψ = (mulGammaCLE hγ).symm y := hψ
      change T (T ψ) = y.1
      rw [hTψ]
      exact congr_arg Subtype.val ((mulGammaCLE hγ).apply_symm_apply y)
  rw [heq]
  have hsub_closed : IsClosed (((mulGammaCLE hγ).symm) ⁻¹' (R : Set AnalyticSchwartz)) :=
    hR_closed.preimage (mulGammaCLE hγ).symm.continuous
  exact hR_closed.inter (hR_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hsub_closed)

/-- Containment `range (mulGammaSqCLM γ) ≤ range (mulGammaCLM γ)`. -/
theorem range_mulGammaSqCLM_le (γ : ℝ) :
    LinearMap.range (mulGammaSqCLM γ).toLinearMap ≤
      LinearMap.range (mulGammaCLM γ).toLinearMap := by
  rintro _ ⟨ψ, rfl⟩
  exact ⟨mulGammaCLM γ ψ, rfl⟩

/-- Topological exactness of the double quotient
`(1 - γ ^ (-s)) AS(ℂ) / (1 - γ ^ (-s)) ^ 2 AS(ℂ) ↪ AS(ℂ) / (1 - γ ^ (-s)) ^ 2 AS(ℂ)`. -/
theorem mulGammaSq_quotient_isInducing (γ : ℝ) :
    Topology.IsInducing
      (quotientSubmoduleIncl
        (LinearMap.range (mulGammaSqCLM γ).toLinearMap)
        (LinearMap.range (mulGammaCLM γ).toLinearMap)) :=
  quotientSubmoduleIncl_isInducing withSeminorms_imSeminorm directed_imSeminorm _ _
    (range_mulGammaSqCLM_le γ)

/-- Linear topological isomorphism
`(1 - γ ^ (-s)) AS(ℂ) / (1 - γ ^ (-s)) ^ 2 AS(ℂ) ≃L[ℂ] AS(ℂ) / (1 - γ ^ (-s)) AS(ℂ)` for
`γ > 1`. -/
def mulGammaSqQuotientCLE {γ : ℝ} (hγ : 1 < γ) :
    (LinearMap.range (mulGammaCLM γ).toLinearMap ⧸
      ((LinearMap.range (mulGammaCLM γ).toLinearMap).map (mulGammaCLM γ).toLinearMap).comap
        (LinearMap.range (mulGammaCLM γ).toLinearMap).subtype) ≃L[ℂ]
      (AnalyticSchwartz ⧸ LinearMap.range (mulGammaCLM γ).toLinearMap) :=
  quotientCLEOfRangeEquiv (mulGammaCLM γ) (mulGammaCLE hγ) (fun _ ↦ rfl)
    (LinearMap.range (mulGammaCLM γ).toLinearMap)

/-- Action of `mulGammaSqQuotientCLE` on cosets of `mulGammaCLE hγ φ`. -/
theorem mulGammaSqQuotientCLE_apply_mk {γ : ℝ} (hγ : 1 < γ) (φ : AnalyticSchwartz) :
    mulGammaSqQuotientCLE hγ
      (Submodule.Quotient.mk (p := ((LinearMap.range (mulGammaCLM γ).toLinearMap).map
        (mulGammaCLM γ).toLinearMap).comap (LinearMap.range (mulGammaCLM γ).toLinearMap).subtype)
        (mulGammaCLE hγ φ)) =
      Submodule.Quotient.mk (p := LinearMap.range (mulGammaCLM γ).toLinearMap) φ :=
  quotientCLEOfRangeEquiv_apply_mk (mulGammaCLM γ) (mulGammaCLE hγ) (fun _ ↦ rfl)
    (LinearMap.range (mulGammaCLM γ).toLinearMap) φ

/-- Action of `(mulGammaSqQuotientCLE hγ).symm` on cosets. -/
theorem mulGammaSqQuotientCLE_symm_apply_mk {γ : ℝ} (hγ : 1 < γ) (φ : AnalyticSchwartz) :
    (mulGammaSqQuotientCLE hγ).symm
      (Submodule.Quotient.mk (p := LinearMap.range (mulGammaCLM γ).toLinearMap) φ) =
      Submodule.Quotient.mk (p := ((LinearMap.range (mulGammaCLM γ).toLinearMap).map
        (mulGammaCLM γ).toLinearMap).comap (LinearMap.range (mulGammaCLM γ).toLinearMap).subtype)
        (mulGammaCLE hγ φ) := by rfl

/-- At each periodic zero `z_m = 2π i m / log γ` (`m : ℤ`), `divGammaCLM hγ φ` evaluates to
`deriv φ z_m / (log γ * γ ^ (-z_m))` and equivalently `deriv φ z_m / log γ`. -/
theorem divGammaCLM_apply_zeroPoint {γ : ℝ} (hγ : 1 < γ)
    (φ : LinearMap.range (mulGammaCLM γ).toLinearMap) (m : ℤ) :
    let z : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log γ : ℂ)
    divGammaCLM hγ φ z = deriv φ.1 z / ((Real.log γ : ℂ) * (γ : ℂ) ^ (-z)) ∧
      divGammaCLM hγ φ z = deriv φ.1 z / (Real.log γ : ℂ) := by
  intro z
  have hlog_ne : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hγ).ne'
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_pos.ne'
  have hexp_eq : Complex.exp (((-Real.log γ : ℝ) : ℂ) * z) = 1 := by
    have hmul : ((-Real.log γ : ℝ) : ℂ) * z = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [z, Complex.ofReal_neg, Int.cast_neg]
      field_simp [hlog_ne]
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I (-m)
  have hzero : 1 - (1 : ℂ) * Complex.exp (((-Real.log γ : ℝ) : ℂ) * z) = 0 := by
    rw [one_mul, hexp_eq, sub_self]
  have hpow : (γ : ℂ) ^ (-z) = 1 := by
    rw [Complex.cpow_def_of_ne_zero hγ_ne, ← Complex.ofReal_log hγ_pos.le]
    simpa only [Complex.ofReal_neg, neg_mul, mul_neg] using hexp_eq
  have hval : divGammaCLM hγ φ z = deriv φ.1 z / (Real.log γ : ℂ) := by
    change rawDivPeriod 1 (-Real.log γ) φ.1 z = deriv φ.1 z / (Real.log γ : ℂ)
    rw [rawDivPeriod_of_eq 1 (-Real.log γ) φ.1 hzero]
    simp only [Complex.ofReal_neg, neg_div_neg_eq]
  exact ⟨by rw [hpow, mul_one, hval], hval⟩

end GammaSpecialization

end AnalyticSchwartz

end PaperLib
