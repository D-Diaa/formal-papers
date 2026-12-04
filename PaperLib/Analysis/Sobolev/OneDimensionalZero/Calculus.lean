module

public import PaperLib.Analysis.Sobolev.OneDimensionalZero.Constructor
public import PaperLib.Analysis.Sobolev.OneDimensionalZero.Ladder
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.Poincare.Slab
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Poincaré Inequality, `n`-Fold IBP, Affine Scaling, and Witnesses in `W^{n,p}_0(a, b)`

Establishes the analytic calculus and quantitative estimates on higher-order zero-boundary interval
Sobolev spaces `W^{n,p}_0(a, b)` (`a < b`, `1 ≤ p ≤ ∞`):

1. **Iterated Poincaré inequality and injectivity**: one-dimensional Poincaré inequality
   `‖W1p.value u‖ ≤ (b - a) * ‖W1p.gradient u‖`, explicit bound
   `‖u‖ ≤ (1 + (b - a)) ^ n * ‖Wkp0.intervalTopDerivL a b p n u‖`, and injectivity of
   `Wkp0.intervalTopDerivL`.
2. **One-step and `n`-fold integration by parts and polynomial orthogonality**:
   `TauCeti.Wkp0.integral_intervalDerivRepL_mul_deriv_eq`,
   `TauCeti.Wkp0.integral_intervalTopDerivL_mul_iteratedDeriv_eq`, and
   `TauCeti.Wkp0.integral_intervalTopDerivL_mul_poly_eq_zero` for polynomials `Q` of degree `< n`.
3. **Affine change of variables**: `TauCeti.Wkp0.affineCompL`,
   `TauCeti.Wkp0.intervalDerivRepL_affineCompL`, and the exact `L^2` scaling identity
   `TauCeti.Wkp0.norm_intervalTopDerivL_affineCompL_sq`.
4. **Nontrivial positive and sharpness witnesses on `(0, 1)`**:
   `x ↦ x^2 (1 - x)^2 ∈ W^{2,2}_0(0, 1)` with `‖u''‖^2 = 4 / 5`, and
   `x ↦ x (1 - x) ∈ W^{1,2}_0(0, 1) ∩ W^{2,2}(0, 1) \ W^{2,2}_0(0, 1)`.

## Main declarations

* `TauCeti.W1p.norm_value_le_mul_norm_gradient_Ioo`,
  `TauCeti.Wkp0.norm_le_pow_mul_norm_intervalTopDerivL`,
  `TauCeti.Wkp0.norm_le_const_mul_norm_intervalTopDerivL`,
  `TauCeti.Wkp0.intervalTopDerivL_injective`, `TauCeti.Wkp0.intervalTopDerivL_eq_zero_iff`
* `TauCeti.Wkp0.integral_intervalDerivRepL_mul_deriv_eq`,
  `TauCeti.Wkp0.integral_intervalTopDerivL_mul_iteratedDeriv_eq`,
  `TauCeti.Wkp0.integral_intervalTopDerivL_mul_poly_eq_zero`
* `TauCeti.Wkp0.affineCompL`, `TauCeti.Wkp0.intervalDerivRepL_affineCompL`,
  `TauCeti.Wkp0.norm_intervalTopDerivL_affineCompL_sq`
* `TauCeti.Wkp0.exists_two_bumpPoly_Ioo`, `TauCeti.Wkp0.exists_one_quad_Ioo`,
  `TauCeti.Wkp.exists_two_quad_Ioo`, `TauCeti.Wkp.not_exists_mem_wkp0Submodule_two_quad_Ioo`
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Interval Topology

/-! ### Section 5: Iterated Poincaré, `n`-fold IBP, polynomial orthogonality, and affine scaling -/

section PoincareAndIBP

namespace TauCeti.W1p

private lemma norm_fderiv_real_eq_norm_deriv (g : ℝ → ℝ) (t : ℝ) :
    ‖fderiv ℝ g t‖ = ‖deriv g t‖ := by
  have h : fderiv ℝ g t = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g t) :=
    ContinuousLinearMap.ext_ring (by simp)
  rw [h, ContinuousLinearMap.norm_smulRight_apply]
  simp

/-- **One-dimensional Poincaré inequality on `(a, b)` for all `1 ≤ p ≤ ∞`:**
`‖W1p.value u‖ ≤ (b - a) * ‖W1p.gradient u‖` for every `u ∈ W^{1,p}_0(a, b)`. -/
theorem norm_value_le_mul_norm_gradient_Ioo {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ‖W1p.value u‖ ≤ (b - a) * ‖W1p.gradient u‖ := by
  have hclosed : IsClosed {v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p |
      ‖W1p.valueL v‖ ≤ (b - a) * ‖W1p.gradientL v‖} :=
    isClosed_le
      (W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p)).continuous.norm
      ((W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := p)).continuous.norm.const_mul _)
  have hclosed' : IsClosed {v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p |
      ‖W1p.value v‖ ≤ (b - a) * ‖W1p.gradient v‖} := by
    simpa only [W1p.valueL_apply, W1p.gradientL_apply] using hclosed
  refine w1p0Submodule_subset_of_isClosed hclosed' (fun φ ↦ ?_) hu
  have hsupp : Function.support (φ : ℝ → ℝ) ⊆ Icc a b :=
    (subset_tsupport _).trans (φ.tsupport_subset.trans Ioo_subset_Icc_self)
  have hslab := eLpNorm_le_eLpNorm_deriv_of_support_subset_Icc
    (fun t ↦ (φ.contDiff.differentiable (by simp) t).hasDerivAt)
    (φ.contDiff.continuous_deriv (by simp)) hsupp (Fact.out : 1 ≤ p)
  have hval : ‖W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ p φ)‖ =
      (eLpNorm (φ : ℝ → ℝ) p volume).toReal := by
    rw [W1p.value_ofTestFunctionₗ, Lp.norm_def, ← MeasureTheory.Lp.eNorm_def,
      enorm_testFunctionLp_eq_eLpNorm]
  have hgrad : ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ p φ)‖ =
      (eLpNorm (deriv (φ : ℝ → ℝ)) p volume).toReal := by
    rw [W1p.gradient_ofTestFunctionₗ, Lp.norm_def, ← MeasureTheory.Lp.eNorm_def,
      enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
    congr 1
    exact eLpNorm_congr_norm_ae ((φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
      ((φ.contDiff.continuous_deriv (by simp)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ norm_fderiv_real_eq_norm_deriv (φ : ℝ → ℝ) t)
  have hfin : eLpNorm (deriv (φ : ℝ → ℝ)) p volume ≠ ⊤ :=
    ((φ.contDiff.continuous_deriv (by simp)).memLp_of_hasCompactSupport
      φ.hasCompactSupport.deriv).ne
  rw [Set.mem_ofPred_eq, hval, hgrad, ← ENNReal.toReal_ofReal (sub_nonneg.2 hab.le),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hfin) hslab

end TauCeti.W1p

namespace TauCeti.Wkp0

/-- **Explicit iterated Poincaré inequality on `W^{n,p}_0(a, b)`:**
every `u ∈ W^{n,p}_0(a, b)` satisfies
`‖u‖ ≤ (1 + (b - a)) ^ n * ‖Wkp0.intervalTopDerivL a b p n u‖`. -/
theorem norm_le_pow_mul_norm_intervalTopDerivL {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] :
    ∀ (n : ℕ) (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n),
      ‖u‖ ≤ (1 + (b - a)) ^ n * ‖Wkp0.intervalTopDerivL a b p n u‖
  | 0, u => by
    rw [pow_zero, one_mul, Wkp0.intervalTopDerivL_apply, Wkp.intervalTopDerivL_zero, Wkp.value_zero]
    rfl
  | n + 1, u => by
    let u0 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (n + 1) := u
    have hlow := Wkp0.norm_le_pow_mul_norm_intervalTopDerivL hab n (Wkp0.lowerOrderL n u)
    rw [← Submodule.norm_coe, Wkp0.coe_lowerOrderL] at hlow
    let w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
      Wkp.intervalDerivOneL a b p n (Nat.lt_succ_self n) u0
    have hpoinc := W1p.norm_value_le_mul_norm_gradient_Ioo hab
      (Wkp.intervalDerivOneL_mem_w1p0Submodule n (Nat.lt_succ_self n) u.2)
    have hval : W1p.value w = Wkp0.intervalTopDerivL a b p n (Wkp0.lowerOrderL n u) := by
      dsimp only [w]
      rw [Wkp.value_intervalDerivOneL, Wkp0.intervalTopDerivL_apply, Wkp0.coe_lowerOrderL]
      change Wkp.intervalTopDerivL a b p n (Wkp.intervalLowerOrderL a b p
          ((le_refl n).trans (Nat.le_succ n)) u0) =
        Wkp.intervalTopDerivL a b p n (Wkp.lowerOrder n u0)
      rw [Wkp.intervalLowerOrderL_succ (le_refl n) u0, Wkp.intervalLowerOrderL_self]
    have hgrad : W1p.gradient w = Wkp0.intervalTopDerivL a b p (n + 1) u := by
      dsimp only [w]
      rw [Wkp.gradient_intervalDerivOneL, Wkp.intervalLowerOrderL_self,
        Wkp0.intervalTopDerivL_apply]
    rw [hval, hgrad] at hpoinc
    have htop : ‖Wkp.iteratedGradient n u0‖ = ‖Wkp0.intervalTopDerivL a b p (n + 1) u‖ := by
      rw [Wkp0.intervalTopDerivL_apply, Wkp.norm_intervalTopDerivL_succ]
    have hL : 0 ≤ b - a := (sub_pos.2 hab).le
    have hpow1 : (1 : ℝ) ≤ (1 + (b - a)) ^ n := one_le_pow₀ (by linarith)
    have hconst : (1 + (b - a)) ^ n * (b - a) + 1 ≤ (1 + (b - a)) ^ (n + 1) := by
      rw [pow_succ]; nlinarith
    have hmain : ‖u0‖ ≤ ((1 + (b - a)) ^ n * (b - a) + 1) *
        ‖Wkp0.intervalTopDerivL a b p (n + 1) u‖ := by
      calc ‖u0‖ ≤ ‖Wkp.lowerOrder n u0‖ + ‖Wkp.iteratedGradient n u0‖ :=
            Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient n u0
        _ ≤ (1 + (b - a)) ^ n * ((b - a) * ‖Wkp0.intervalTopDerivL a b p (n + 1) u‖) +
              ‖Wkp0.intervalTopDerivL a b p (n + 1) u‖ := by
            rw [htop]
            gcongr
            exact hlow.trans (mul_le_mul_of_nonneg_left hpoinc (by positivity))
        _ = ((1 + (b - a)) ^ n * (b - a) + 1) * ‖Wkp0.intervalTopDerivL a b p (n + 1) u‖ := by
            ring
    exact hmain.trans (mul_le_mul_of_nonneg_right hconst (norm_nonneg _))

/-- **Iterated Poincaré inequality on `W^{n,p}_0(a, b)`:**
there exists `C > 0` such that `‖u‖ ≤ C * ‖Wkp0.intervalTopDerivL a b p n u‖` for every
`u ∈ W^{n,p}_0(a, b)`. -/
theorem norm_le_const_mul_norm_intervalTopDerivL {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (n : ℕ) :
    ∃ C > 0, ∀ u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n,
      ‖u‖ ≤ C * ‖Wkp0.intervalTopDerivL a b p n u‖ :=
  ⟨(1 + (b - a)) ^ n, pow_pos (by linarith) n, Wkp0.norm_le_pow_mul_norm_intervalTopDerivL hab n⟩

/-- For `a < b`, `Wkp0.intervalTopDerivL a b p n` is injective on `W^{n,p}_0(a, b)`. -/
theorem intervalTopDerivL_injective {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (n : ℕ) :
    Function.Injective (Wkp0.intervalTopDerivL a b p n) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hbound := Wkp0.norm_le_pow_mul_norm_intervalTopDerivL hab n u
  rw [hu, norm_zero, mul_zero] at hbound
  exact norm_le_zero_iff.mp hbound

/-- For `a < b` and `u ∈ W^{n,p}_0(a, b)`, `Wkp0.intervalTopDerivL a b p n u = 0` iff `u = 0`. -/
theorem intervalTopDerivL_eq_zero_iff {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n : ℕ} (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n) :
    Wkp0.intervalTopDerivL a b p n u = 0 ↔ u = 0 :=
  ⟨fun h ↦ Wkp0.intervalTopDerivL_injective hab n (h.trans (map_zero _).symm),
   fun h ↦ by rw [h, map_zero]⟩

private lemma integral_intervalDerivRepL_mul_deriv_eq_of_Ioo {a b c d : ℝ} (hab : a < b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n k : ℕ} (hk : k < n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n)
    {v v' : ℝ → ℝ} (hvc : ContinuousOn v (Icc c d))
    (hv : ∀ t ∈ Ioo c d, HasDerivAt v (v' t) t) (hv' : ContinuousOn v' (Icc c d)) :
    ∫ t in c..d, Wkp.intervalDerivRepL hab k hk u (projIcc a b hab.le t) * v' t =
      Wkp.intervalDerivRepL hab k hk u ⟨d, hd⟩ * v d -
        Wkp.intervalDerivRepL hab k hk u ⟨c, hc⟩ * v c -
        ∫ t in c..d, (Wkp.intervalTopDerivL a b p (k + 1)
          (Wkp.intervalLowerOrderL a b p hk u) : ℝ → ℝ) t * v t := by
  let w := Wkp.intervalDerivOneL a b p k hk u
  have hw_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ Wkp.intervalDerivRepL hab k hk u (projIcc a b hab.le t)) c d := by
    have hsub : uIcc c d ⊆ uIcc a b := by
      rw [uIcc_of_le hcd, uIcc_of_le hab.le]
      exact Icc_subset_Icc hc.1 hd.2
    have heq : (fun t ↦ Wkp.intervalDerivRepL hab k hk u (projIcc a b hab.le t)) =
        fun t ↦ W1p.intervalRepresentativeL hab w (projIcc a b hab.le t) := by
      ext t; rw [Wkp.intervalDerivRepL_def]
    rw [heq]
    exact (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab w).mono hsub
  have hv_ac : AbsolutelyContinuousOnInterval v c d := by
    have hvc' : ContinuousOn v (uIcc c d) := by rwa [uIcc_of_le hcd]
    refine hvc'.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      (fun t ht ↦ ?_) ((hv'.mono (by rw [uIcc_of_le hcd])).intervalIntegrable)
    rw [min_eq_left hcd, max_eq_right hcd, sdiff_empty] at ht
    exact hv t ht
  have hw_deriv : ∀ᵐ t, t ∈ uIoc c d → HasDerivAt
      (fun s ↦ Wkp.intervalDerivRepL hab k hk u (projIcc a b hab.le s))
      ((Wkp.intervalTopDerivL a b p (k + 1) (Wkp.intervalLowerOrderL a b p hk u) : ℝ → ℝ) t) t := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab w] with t ht hmem
    have hmem' : t ∈ uIoc a b := by
      rw [uIoc_of_le hcd] at hmem; rw [uIoc_of_le hab.le]
      exact ⟨lt_of_le_of_lt hc.1 hmem.1, le_trans hmem.2 hd.2⟩
    have hd := ht hmem'
    dsimp only [w] at hd
    rw [← Wkp.intervalDerivRepL_def, Wkp.gradient_intervalDerivOneL] at hd
    exact hd
  have hv_deriv : ∀ᵐ t, t ∈ uIoc c d → HasDerivAt v (v' t) t := by
    filter_upwards [volume.ae_ne d] with t hne hmem
    rw [uIoc_of_le hcd] at hmem
    exact hv t ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hw_ac hv_ac hw_deriv hv_deriv
  simpa only [projIcc_of_mem hab.le hc, projIcc_of_mem hab.le hd] using hibp

/-- **One-step integration by parts on `[c, d] ⊆ [a, b]`** against a function `v` with
`HasDerivAt v (v' t) t` on `[c, d]` and continuous `v'` on `[c, d]`. -/
theorem integral_intervalDerivRepL_mul_deriv_eq {a b c d : ℝ} (hab : a < b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n k : ℕ} (hk : k < n) (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n)
    {v v' : ℝ → ℝ} (hv : ∀ t ∈ Icc c d, HasDerivAt v (v' t) t)
    (hv' : ContinuousOn v' (Icc c d)) :
    ∫ t in c..d,
        Wkp.intervalDerivRepL hab k hk (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n)
          (projIcc a b hab.le t) * v' t =
      Wkp.intervalDerivRepL hab k hk (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) ⟨d, hd⟩ * v d -
        Wkp.intervalDerivRepL hab k hk (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) ⟨c, hc⟩ * v c -
        ∫ t in c..d, (Wkp.intervalTopDerivL a b p (k + 1)
          (Wkp.intervalLowerOrderL a b p hk (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n)) :
            ℝ → ℝ) t * v t :=
  integral_intervalDerivRepL_mul_deriv_eq_of_Ioo hab hc hd hcd hk
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n)
    (fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hv t (Ioo_subset_Icc_self ht)) hv'

/-- **`n`-fold integration by parts on `[a, b]`** for `u ∈ W^{n,p}_0(a, b)` against
`v` satisfying `ContDiffOn ℝ n v (Icc a b)`. -/
theorem integral_intervalTopDerivL_mul_iteratedDeriv_eq {a b : ℝ} (hab : a < b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ n v (Icc a b)) :
    ∫ t in a..b, (Wkp0.intervalTopDerivL a b p n u : ℝ → ℝ) t * v t =
      (-1 : ℝ) ^ n *
        ∫ t in a..b, (Wkp.value n (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) : ℝ → ℝ) t *
          iteratedDeriv n v t := by
  have hstep : ∀ (j : ℕ) (hj : j ≤ n),
      ∫ t in a..b, (Wkp.intervalTopDerivL a b p j (Wkp.intervalLowerOrderL a b p hj
        (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n)) : ℝ → ℝ) t *
          iteratedDerivWithin (n - j) v (Icc a b) t =
      (-1 : ℝ) ^ j *
        ∫ t in a..b, (Wkp.value n (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) : ℝ → ℝ) t *
          iteratedDerivWithin n v (Icc a b) t := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero, one_mul]
      rw [Wkp.intervalTopDerivL_zero, Wkp.value_intervalLowerOrderL]
    | succ j ih =>
      intro hj
      have hj0 : j < n := hj
      let u_n : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n := u
      let w : ℝ → ℝ := iteratedDerivWithin (n - (j + 1)) v (Icc a b)
      let w' : ℝ → ℝ := iteratedDerivWithin (n - j) v (Icc a b)
      have hw_cont : ContinuousOn w (Icc a b) :=
        hv.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : n - (j + 1) ≤ n))
          (uniqueDiffOn_Icc hab)
      have hw'_cont : ContinuousOn w' (Icc a b) :=
        hv.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : n - j ≤ n))
          (uniqueDiffOn_Icc hab)
      have hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t := fun t ht ↦ by
        have hdiff : DifferentiableAt ℝ w t :=
          ((hv.differentiableOn_iteratedDerivWithin
            (by exact_mod_cast (by omega : n - (j + 1) < n)) (uniqueDiffOn_Icc hab)) t
            (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
        have hdw : deriv w t = w' t := by
          have hsub : n - j = (n - (j + 1)) + 1 := by omega
          rw [show w' t = iteratedDerivWithin ((n - (j + 1)) + 1) v (Icc a b) t by rw [← hsub],
            iteratedDerivWithin_succ]
          exact (hdiff.derivWithin ((uniqueDiffOn_Icc hab) t (Ioo_subset_Icc_self ht))).symm
        rw [← hdw]; exact hdiff.hasDerivAt
      have hibp := integral_intervalDerivRepL_mul_deriv_eq_of_Ioo hab
        (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le hj0 u_n hw_cont hw_deriv hw'_cont
      rw [Wkp0.intervalDerivRepL_left_eq_zero hab j hj0 u,
        Wkp0.intervalDerivRepL_right_eq_zero hab j hj0 u,
        zero_mul, zero_mul, sub_self, zero_sub] at hibp
      have hcongr : ∫ t in a..b, Wkp.intervalDerivRepL hab j hj0 u_n (projIcc a b hab.le t) *
            w' t =
          ∫ t in a..b, (Wkp.intervalTopDerivL a b p j (Wkp.intervalLowerOrderL a b p hj0.le
            u_n) : ℝ → ℝ) t * w' t := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
          (Wkp.value_ae_eq_intervalDerivRepL hab j hj0 u_n), volume.ae_ne b] with t ht htb hmem
        rw [uIoc_of_le hab.le] at hmem
        rw [ht ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩]
      have hneg := congrArg Neg.neg hibp
      rw [neg_neg] at hneg
      rw [← hneg, hcongr, ih hj0.le, pow_succ]
      ring
  have hmain := hstep n le_rfl
  rw [Nat.sub_self, iteratedDerivWithin_zero, Wkp.intervalLowerOrderL_self,
    ← Wkp0.intervalTopDerivL_apply] at hmain
  rw [hmain]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne b] with t hne hmem
  rw [uIoc_of_le hab.le] at hmem
  have htIoo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hv.contDiffAt (Icc_mem_nhds htIoo.1 htIoo.2)) (Ioo_subset_Icc_self htIoo)]

/-- **Orthogonality of `Wkp0.intervalTopDerivL` to polynomials of degree `< n`:**
for every `u ∈ W^{n,p}_0(a, b)` and `Q : ℝ[X]` with `Q.degree < n`,
`∫ t in a..b, (Wkp0.intervalTopDerivL a b p n u : ℝ → ℝ) t * Q.eval t = 0`. -/
theorem integral_intervalTopDerivL_mul_poly_eq_zero {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (n : ℕ) (u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n) {Q : ℝ[X]}
    (hQ : Q.degree < n) :
    ∫ t in a..b, (Wkp0.intervalTopDerivL a b p n u : ℝ → ℝ) t * Q.eval t = 0 := by
  have hQc : ContDiff ℝ n (fun x : ℝ ↦ Q.eval x) := by
    have heq : (fun x : ℝ ↦ Q.eval x) = fun x : ℝ ↦ Q.aeval x :=
      funext fun x ↦ (congrFun (Polynomial.coe_aeval_eq_eval x) Q).symm
    rw [heq]
    exact Q.contDiff_aeval (𝕜 := ℝ) n
  rw [Wkp0.integral_intervalTopDerivL_mul_iteratedDeriv_eq hab n u hQc.contDiffOn]
  have hgen : ∀ (k : ℕ) (P : ℝ[X]) (t : ℝ),
      iteratedDeriv k (fun x : ℝ ↦ P.eval x) t = (Polynomial.derivative^[k] P).eval t := by
    intro k
    induction k with
    | zero => intro P t; simp
    | succ k ih =>
      intro P t
      rw [iteratedDeriv_succ, Function.iterate_succ_apply',
        show iteratedDeriv k (fun x : ℝ ↦ P.eval x) =
          fun x ↦ (Polynomial.derivative^[k] P).eval x from funext (ih P),
        Polynomial.deriv]
  simp [hgen, Polynomial.iterate_derivative_eq_zero_of_degree_lt hQ]

private lemma iteratedDeriv_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (α β : ℝ) :
    ∀ (i : ℕ) (x : ℝ),
      iteratedDeriv i (fun y ↦ f (α * y + β)) x = α ^ i * iteratedDeriv i f (α * x + β) := by
  intro i x
  have hadd : ContDiff ℝ ∞ (fun z : ℝ ↦ f (z + β)) := hf.comp (contDiff_id.add contDiff_const)
  have hmul := congrFun (iteratedDeriv_comp_const_mul (n := i) (hadd.of_le (by simp)) α) x
  have hadd_deriv : iteratedDeriv i (fun z : ℝ ↦ f (z + β)) (α * x) =
      iteratedDeriv i f (α * x + β) :=
    congrFun (iteratedDeriv_comp_add_const i f β) (α * x)
  have hcomp : (fun y ↦ f (α * y + β)) = fun y ↦ (fun z ↦ f (z + β)) (α * y) := rfl
  rw [hcomp, hmul, hadd_deriv]

/-- Pullback of a test function on `(a₂, b₂)` along an increasing affine bijection
`x ↦ α * x + β` mapping `(a₁, b₁)` onto `(a₂, b₂)`. -/
private def affineTestFun {a₁ b₁ a₂ b₂ α β : ℝ} (hα : 0 < α)
    (ha : α * a₁ + β = a₂) (hb : α * b₁ + β = b₂)
    (φ : 𝓓((⟨Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    𝓓((⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ), ℝ) where
  toFun x := φ (α * x + β)
  contDiff' := φ.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  hasCompactSupport' := by
    let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ α hα.ne').trans (Homeomorph.addRight β)
    exact HasCompactSupport.of_support_subset_isCompact
      (e.isClosedEmbedding.isCompact_preimage φ.hasCompactSupport.isCompact)
      (fun x hx ↦ subset_tsupport _ hx)
  tsupport_subset' x hx := by
    let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ α hα.ne').trans (Homeomorph.addRight β)
    have hsub : tsupport (fun y : ℝ ↦ φ (α * y + β)) ⊆ e ⁻¹' tsupport (φ : ℝ → ℝ) :=
      closure_minimal (fun y hy ↦ subset_tsupport _ hy)
        ((isClosed_tsupport _).preimage e.continuous)
    have hmem := φ.tsupport_subset (hsub hx)
    have hmem' : α * x + β ∈ Ioo (α * a₁ + β) (α * b₁ + β) := by
      simpa only [Opens.coe_mk, mem_preimage, Homeomorph.trans_apply,
        Homeomorph.coe_mulLeft₀, Homeomorph.coe_addRight, e, ha, hb] using hmem
    exact ⟨by nlinarith [hmem'.1], by nlinarith [hmem'.2]⟩

private lemma eLpNorm_comp_affine_Ioo {a₁ b₁ a₂ b₂ α β : ℝ} (hα : 0 < α)
    (ha : α * a₁ + β = a₂) (hb : α * b₁ + β = b₂) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : ℝ → ℝ) (hg : AEStronglyMeasurable g (volume.restrict (Ioo a₂ b₂))) :
    eLpNorm (fun x ↦ g (α * x + β)) p (volume.restrict (Ioo a₁ b₁)) =
      ENNReal.ofReal (α ^ (-(1 / p.toReal))) * eLpNorm g p (volume.restrict (Ioo a₂ b₂)) := by
  have hpre : (fun x ↦ α * x + β) ⁻¹' Ioo a₂ b₂ = Ioo a₁ b₁ := by
    ext x; simp only [mem_preimage, mem_Ioo, ← ha, ← hb]
    constructor <;> intro h <;> exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    (α • ContinuousLinearMap.id ℝ ℝ) (α⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul])
    (fun x ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul])
  have he : ∀ x, e x = α * x := fun x ↦ by simp [e, smul_eq_mul]
  have hdet : |(LinearMap.det (e : ℝ →ₗ[ℝ] ℝ))⁻¹| = α⁻¹ := by
    have hl : (e : ℝ →ₗ[ℝ] ℝ) = α • LinearMap.id := by
      ext; simp [he]
    rw [hl, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one,
      abs_inv, abs_of_pos hα]
  have hadd := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage (volume : Measure ℝ)
    (fun y ↦ g (y + β)) e p (s := (· + β) ⁻¹' Ioo a₂ b₂)
  have hpre' : e ⁻¹' ((· + β) ⁻¹' Ioo a₂ b₂) = Ioo a₁ b₁ := by
    ext x; simp only [mem_preimage, he]; exact hpre ▸ Iff.rfl
  rw [hpre', hdet] at hadd
  have hmp : MeasurePreserving (· + β) (volume.restrict ((· + β) ⁻¹' Ioo a₂ b₂))
      (volume.restrict (Ioo a₂ b₂)) :=
    (measurePreserving_add_right (volume : Measure ℝ) β).restrict_preimage_emb
      (measurableEmbedding_addRight β) (Ioo a₂ b₂)
  have htrans : eLpNorm (fun y ↦ g (y + β)) p (volume.restrict ((· + β) ⁻¹' Ioo a₂ b₂)) =
      eLpNorm g p (volume.restrict (Ioo a₂ b₂)) :=
    eLpNorm_comp_measurePreserving hg hmp
  have hcoef : ENNReal.ofReal α⁻¹ ^ (1 / p).toReal = ENNReal.ofReal (α ^ (-(1 / p.toReal))) := by
    by_cases hp : p = ⊤
    · subst hp; simp
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      rw [ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.ofReal_rpow_of_pos (inv_pos.2 hα), Real.inv_rpow hα.le, ← Real.rpow_neg hα.le]
  rw [← htrans, ← hcoef]
  simpa only [Function.comp_def, he] using hadd

private lemma norm_ofTestFunctionₗ_affineTestFun_le {a₁ b₁ a₂ b₂ α β : ℝ} (hα : 0 < α)
    (ha : α * a₁ + β = a₂) (hb : α * b₁ + β = b₂) {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ)
    (φ : 𝓓((⟨Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) (Omega := ⟨Ioo a₁ b₁, isOpen_Ioo⟩) (p := p)
        n (affineTestFun hα ha hb φ)‖ ≤
      (∑ i ∈ Finset.range (n + 1), α ^ i * α ^ (-(1 / p.toReal))) *
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) (Omega := ⟨Ioo a₂ b₂, isOpen_Ioo⟩)
          (p := p) n φ‖ := by
  let ψ := affineTestFun hα ha hb φ
  have h1 := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn n
    (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⟨Ioo a₁ b₁, isOpen_Ioo⟩) (p := p) n ψ)
    (ψ.contDiff.of_le (by simp)).contDiffOn
    (by rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae p ψ)
  have h2 : ∀ i ≤ n, lpNorm (iteratedFDeriv ℝ i (ψ : ℝ → ℝ)) p (volume.restrict (Ioo a₁ b₁)) ≤
      (α ^ i * α ^ (-(1 / p.toReal))) *
        ‖Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⟨Ioo a₂ b₂, isOpen_Ioo⟩) (p := p) n φ‖ := by
    intro i hi
    have hnorm : lpNorm (iteratedFDeriv ℝ i (ψ : ℝ → ℝ)) p (volume.restrict (Ioo a₁ b₁)) ≤
        (α ^ i * α ^ (-(1 / p.toReal))) *
          lpNorm (iteratedFDeriv ℝ i (φ : ℝ → ℝ)) p (volume.restrict (Ioo a₂ b₂)) := by
      have hmL : AEStronglyMeasurable (iteratedFDeriv ℝ i (ψ : ℝ → ℝ))
          (volume.restrict (Ioo a₁ b₁)) :=
        (ψ.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      have hmR : AEStronglyMeasurable (fun x ↦ α ^ i * iteratedDeriv i (φ : ℝ → ℝ) (α * x + β))
          (volume.restrict (Ioo a₁ b₁)) :=
        (continuous_const.mul ((φ.contDiff.continuous_iteratedDeriv i (by simp)).comp
          ((continuous_const.mul continuous_id).add continuous_const))).aestronglyMeasurable
      have hcongr := eLpNorm_congr_norm_ae (p := p) hmL hmR
        (Eventually.of_forall fun x ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          exact congrArg norm (iteratedDeriv_comp_affine φ.contDiff α β i x))
      have hL_eq : eLpNorm (iteratedFDeriv ℝ i (ψ : ℝ → ℝ)) p (volume.restrict (Ioo a₁ b₁)) =
          ENNReal.ofReal (α ^ i) *
            eLpNorm (fun x ↦ iteratedDeriv i (φ : ℝ → ℝ) (α * x + β)) p
              (volume.restrict (Ioo a₁ b₁)) := by
        rw [hcongr,
          show (fun x ↦ α ^ i * iteratedDeriv i (φ : ℝ → ℝ) (α * x + β)) =
            (α ^ i) • fun x ↦ iteratedDeriv i (φ : ℝ → ℝ) (α * x + β) from rfl,
          eLpNorm_const_smul, Real.eNorm_eq_ofReal (pow_nonneg hα.le i)]
      have hR_eq : eLpNorm (iteratedFDeriv ℝ i (φ : ℝ → ℝ)) p (volume.restrict (Ioo a₂ b₂)) =
          eLpNorm (iteratedDeriv i (φ : ℝ → ℝ)) p (volume.restrict (Ioo a₂ b₂)) :=
        eLpNorm_congr_norm_ae (p := p)
          (φ.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
          (φ.contDiff.continuous_iteratedDeriv i (by simp)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ norm_iteratedFDeriv_eq_norm_iteratedDeriv)
      have he := eLpNorm_comp_affine_Ioo hα ha hb p (iteratedDeriv i (φ : ℝ → ℝ))
        ((φ.contDiff.continuous_iteratedDeriv i (by simp)).aestronglyMeasurable.restrict)
      rw [lpNorm, lpNorm, hL_eq, he, hR_eq, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg hα.le i), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    have hle := Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn n
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⟨Ioo a₂ b₂, isOpen_Ioo⟩) (p := p) n φ)
      (φ.contDiff.of_le (by simp)).contDiffOn
      (by rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae p φ) i hi
    exact hnorm.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  refine h1.trans ?_
  calc ∑ i ∈ Finset.range (n + 1), lpNorm (iteratedFDeriv ℝ i (ψ : ℝ → ℝ)) p
        (volume.restrict (Ioo a₁ b₁))
      ≤ ∑ i ∈ Finset.range (n + 1), (α ^ i * α ^ (-(1 / p.toReal))) *
          ‖Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⟨Ioo a₂ b₂, isOpen_Ioo⟩) (p := p) n φ‖ :=
        Finset.sum_le_sum fun i hi' ↦ h2 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi'))
    _ = _ := (Finset.sum_mul _ _ _).symm

private def affineTestFunₗ {a₁ b₁ a₂ b₂ α β : ℝ} (hα : 0 < α)
    (ha : α * a₁ + β = a₂) (hb : α * b₁ + β = b₂) :
    𝓓((⟨Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ), ℝ) →ₗ[ℝ]
      𝓓((⟨Ioo a₁ b₁, isOpen_Ioo⟩ : Opens ℝ), ℝ) where
  toFun := affineTestFun hα ha hb
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- **Affine change of variables on `W^{n,p}_0`:** precomposition `u ↦ u(α · + β)` maps
`W^{n,p}_0(a₂, b₂)` continuously and linearly into `W^{n,p}_0(a₁, b₁)` whenever `α > 0`,
`α * a₁ + β = a₂`, and `α * b₁ + β = b₂`. -/
def affineCompL {a₁ b₁ a₂ b₂ α β : ℝ} (hα : 0 < α)
    (ha : α * a₁ + β = a₂) (hb : α * b₁ + β = b₂) (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    Wkp0 volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ p n →L[ℝ]
      Wkp0 volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ p n :=
  ((Wkp0.ofTestFunctionₗ n).comp (affineTestFunₗ hα ha hb)).extendOfNorm
    (Wkp0.ofTestFunctionₗ n)

/-- On test functions, `Wkp0.affineCompL` precomposes with `x ↦ α * x + β`. -/
private lemma affineCompL_ofTestFunctionₗ {a₁ b₁ a₂ b₂ α β : ℝ} (hα : 0 < α)
    (ha : α * a₁ + β = a₂) (hb : α * b₁ + β = b₂) (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    (φ : 𝓓((⟨Ioo a₂ b₂, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    Wkp0.affineCompL hα ha hb p n (Wkp0.ofTestFunctionₗ n φ) =
      Wkp0.ofTestFunctionₗ n (affineTestFun hα ha hb φ) := by
  rw [Wkp0.affineCompL]
  exact LinearMap.extendOfNorm_eq (Wkp0.denseRange_ofTestFunctionₗ n)
    ⟨∑ i ∈ Finset.range (n + 1), α ^ i * α ^ (-(1 / p.toReal)), fun ψ ↦ by
      rw [LinearMap.comp_apply, show (affineTestFunₗ hα ha hb) ψ =
          affineTestFun hα ha hb ψ from rfl]
      simpa only [← Submodule.norm_coe, Wkp0.coe_ofTestFunctionₗ] using
        norm_ofTestFunctionₗ_affineTestFun_le (p := p) hα ha hb n ψ⟩ φ

private lemma intervalDerivRepL_ofTestFunctionₗ {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {n : ℕ} (k : ℕ) (hk : k < n)
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (t : Icc a b) :
    Wkp.intervalDerivRepL hab k hk (Wkp.ofTestFunctionₗ (mu := volume) (p := p) n φ) t =
      iteratedDeriv k (φ : ℝ → ℝ) t := by
  let w : C(Icc a b, ℝ) :=
    ⟨fun s ↦ iteratedDeriv k (φ : ℝ → ℝ) s,
      ((φ.contDiff.continuous_iteratedDeriv k (by simp)).comp continuous_subtype_val)⟩
  have heq : Wkp.intervalDerivRepL hab k hk
      (Wkp.ofTestFunctionₗ (mu := volume) (p := p) n φ) = w := by
    refine (Wkp.intervalDerivRepL_eq_iff hab k hk _ w).2 ?_
    have htop := Wkp.intervalTopDerivL_ae_eq_of_contDiffOn
      (Wkp.intervalLowerOrderL a b p hk.le (Wkp.ofTestFunctionₗ (mu := volume) (p := p) n φ))
      (φ.contDiff.of_le (by simp)).contDiffOn
      (by rw [Wkp.value_intervalLowerOrderL, Wkp.value_ofTestFunctionₗ]
          exact testFunctionLp_apply_ae p φ)
    filter_upwards [htop, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]; simp only [w, ContinuousMap.coe_mk, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI)]
  exact congrArg (fun q : C(Icc a b, ℝ) ↦ q t) heq

/-- **Derivative-representative scaling under `Wkp0.affineCompL`:** for `a₁ < b₁`, `a₂ < b₂`,
`k < n`, and `t ∈ [a₁, b₁]`,
`R_k(A_{α,β} u)(t) = α ^ k * R_k(u)(α * t + β)`. -/
theorem intervalDerivRepL_affineCompL {a₁ b₁ a₂ b₂ α β : ℝ} (hα : 0 < α)
    (ha : α * a₁ + β = a₂) (hb : α * b₁ + β = b₂) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (k : ℕ) (hk : k < n)
    (u : Wkp0 volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ p n) (t : Icc a₁ b₁) :
    Wkp.intervalDerivRepL hab₁ k hk
        (Wkp0.affineCompL hα ha hb p n u : Wkp volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ p n) t =
      α ^ k * Wkp.intervalDerivRepL hab₂ k hk
        (u : Wkp volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ p n)
        ⟨α * t.1 + β, by constructor <;> nlinarith [t.2.1, t.2.2]⟩ := by
  let t₂ : Icc a₂ b₂ := ⟨α * t.1 + β, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  have hEv : ∀ {a b : ℝ} (s : Icc a b), Continuous (fun q : C(Icc a b, ℝ) ↦ q s) :=
    fun s ↦ (LipschitzWith.of_dist_le_mul (K := 1) fun q₁ q₂ ↦ by
      simpa using ContinuousMap.dist_apply_le_dist (f := q₁) (g := q₂) s).continuous
  have hc1 : Continuous (fun v : Wkp0 volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ p n ↦
      Wkp.intervalDerivRepL hab₁ k hk
        (Wkp0.affineCompL hα ha hb p n v : Wkp volume ⟨Ioo a₁ b₁, isOpen_Ioo⟩ p n) t) :=
    (hEv t).comp
      ((Wkp.intervalDerivRepL hab₁ k hk).continuous.comp
        (continuous_subtype_val.comp (Wkp0.affineCompL hα ha hb p n).continuous))
  have hc2 : Continuous (fun v : Wkp0 volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ p n ↦
      α ^ k * Wkp.intervalDerivRepL hab₂ k hk
        (v : Wkp volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ p n) t₂) :=
    continuous_const.mul ((hEv t₂).comp
      ((Wkp.intervalDerivRepL hab₂ k hk).continuous.comp continuous_subtype_val))
  refine congrFun ((Wkp0.denseRange_ofTestFunctionₗ n).equalizer hc1 hc2 (funext fun φ ↦ ?_)) u
  simp only [Function.comp_apply, affineCompL_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ,
    intervalDerivRepL_ofTestFunctionₗ]
  exact iteratedDeriv_comp_affine φ.contDiff α β k t.1

/-- Exact top-`L^2` scaling under `Wkp0.affineCompL`: for `1 ≤ n`,
`‖Wkp0.intervalTopDerivL a₁ b₁ 2 n (Wkp0.affineCompL hα ha hb 2 n u)‖ ^ 2 =
α ^ (2 * n - 1) * ‖Wkp0.intervalTopDerivL a₂ b₂ 2 n u‖ ^ 2`. -/
theorem norm_intervalTopDerivL_affineCompL_sq {a₁ b₁ a₂ b₂ α β : ℝ} (hα : 0 < α)
    (ha : α * a₁ + β = a₂) (hb : α * b₁ + β = b₂) {n : ℕ} (hn : 1 ≤ n)
    (u : Wkp0 volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2 n) :
    ‖Wkp0.intervalTopDerivL a₁ b₁ 2 n (Wkp0.affineCompL hα ha hb 2 n u)‖ ^ 2 =
      α ^ (2 * n - 1) * ‖Wkp0.intervalTopDerivL a₂ b₂ 2 n u‖ ^ 2 := by
  have hc1 : Continuous (fun v : Wkp0 volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2 n ↦
      ‖Wkp0.intervalTopDerivL a₁ b₁ 2 n (Wkp0.affineCompL hα ha hb 2 n v)‖ ^ 2) :=
    ((Wkp0.intervalTopDerivL a₁ b₁ 2 n).continuous.comp
      (Wkp0.affineCompL hα ha hb 2 n).continuous).norm.pow 2
  have hc2 : Continuous (fun v : Wkp0 volume ⟨Ioo a₂ b₂, isOpen_Ioo⟩ 2 n ↦
      α ^ (2 * n - 1) * ‖Wkp0.intervalTopDerivL a₂ b₂ 2 n v‖ ^ 2) :=
    continuous_const.mul ((Wkp0.intervalTopDerivL a₂ b₂ 2 n).continuous.norm.pow 2)
  refine congrFun ((Wkp0.denseRange_ofTestFunctionₗ n).equalizer hc1 hc2 (funext fun φ ↦ ?_)) u
  simp only [Function.comp_apply, affineCompL_ofTestFunctionₗ]
  set φ₁ := affineTestFun hα ha hb φ
  have h1 : (Wkp0.intervalTopDerivL a₁ b₁ 2 n (Wkp0.ofTestFunctionₗ n φ₁) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a₁ b₁)] iteratedDeriv n (φ₁ : ℝ → ℝ) := by
    rw [Wkp0.intervalTopDerivL_apply, Wkp0.coe_ofTestFunctionₗ]
    exact Wkp.intervalTopDerivL_ae_eq_of_contDiffOn _ (φ₁.contDiff.of_le (by simp)).contDiffOn
      (by rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae 2 φ₁)
  have h2 : (Wkp0.intervalTopDerivL a₂ b₂ 2 n (Wkp0.ofTestFunctionₗ n φ) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a₂ b₂)] iteratedDeriv n (φ : ℝ → ℝ) := by
    rw [Wkp0.intervalTopDerivL_apply, Wkp0.coe_ofTestFunctionₗ]
    exact Wkp.intervalTopDerivL_ae_eq_of_contDiffOn _ (φ.contDiff.of_le (by simp)).contDiffOn
      (by rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae 2 φ)
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [MeasureTheory.integral_congr_ae (h1.mono fun x hx ↦ by rw [hx]),
    MeasureTheory.integral_congr_ae (h2.mono fun x hx ↦ by rw [hx])]
  have hzero : ∀ {U : Opens ℝ} (χ : 𝓓(U, ℝ)) {x : ℝ}, x ∉ (U : Set ℝ) →
      iteratedDeriv n (χ : ℝ → ℝ) x = 0 := fun {U} χ {x} hx ↦ by
    have hx' : x ∉ tsupport (χ : ℝ → ℝ) := fun hm ↦ hx (χ.tsupport_subset hm)
    have hev : (χ : ℝ → ℝ) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx')
        fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
    rw [hev.iteratedDeriv_eq n]; simp
  have h1_ext : ∫ x in Ioo a₁ b₁, iteratedDeriv n (φ₁ : ℝ → ℝ) x ^ 2 =
      ∫ x, iteratedDeriv n (φ₁ : ℝ → ℝ) x ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [hzero φ₁ hx, sq, zero_mul]
  have h2_ext : ∫ x in Ioo a₂ b₂, iteratedDeriv n (φ : ℝ → ℝ) x ^ 2 =
      ∫ x, iteratedDeriv n (φ : ℝ → ℝ) x ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [hzero φ hx, sq, zero_mul]
  rw [h1_ext, h2_ext]
  have hfun : (fun x ↦ iteratedDeriv n (φ₁ : ℝ → ℝ) x ^ 2) =
      fun x ↦ α ^ (2 * n) * iteratedDeriv n (φ : ℝ → ℝ) (α * x + β) ^ 2 := by
    ext x
    change iteratedDeriv n (fun y ↦ φ (α * y + β)) x ^ 2 = _
    rw [iteratedDeriv_comp_affine φ.contDiff α β n x, mul_pow, ← pow_mul, mul_comm n 2]
  rw [hfun, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add_right_eq_self
      (fun y ↦ iteratedDeriv n (φ : ℝ → ℝ) y ^ 2) β]
  have hcomp : ∫ x, iteratedDeriv n (φ : ℝ → ℝ) (α * x + β) ^ 2 =
      α⁻¹ * ∫ x, iteratedDeriv n (φ : ℝ → ℝ) (x + β) ^ 2 := by
    simpa only [abs_inv, abs_of_pos hα, smul_eq_mul] using
      Measure.integral_comp_mul_left (fun z ↦ iteratedDeriv n (φ : ℝ → ℝ) (z + β) ^ 2) α
  rw [hcomp, ← mul_assoc]
  congr 1
  have hpow : 2 * n - 1 + 1 = 2 * n := Nat.sub_add_cancel (by omega)
  calc α ^ (2 * n) * α⁻¹ = α ^ (2 * n - 1 + 1) * α⁻¹ := by rw [hpow]
    _ = α ^ (2 * n - 1) * (α * α⁻¹) := by rw [pow_succ]; ring
    _ = α ^ (2 * n - 1) := by rw [mul_inv_cancel₀ hα.ne', mul_one]

end TauCeti.Wkp0

end PoincareAndIBP

/-! ### Section 6: Nontrivial positive and sharpness witnesses on `(0, 1)` -/

section Witnesses

namespace TauCeti.Wkp0

/-- **Positive witness on `(0, 1)`:** `x ↦ x ^ 2 * (1 - x) ^ 2` defines a nonzero element
`u ∈ W^{2,2}_0(0, 1)` with exact top `L^2` norm squared `‖u''‖_{L^2}^2 = 4 / 5`. -/
theorem exists_two_bumpPoly_Ioo :
    ∃ u : Wkp0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      u ≠ 0 ∧
      (∀ t : Icc (0 : ℝ) 1,
        Wkp.intervalDerivRepL (n := 2) (by norm_num : (0 : ℝ) < 1) 0 (by norm_num)
          (u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) t = t.1 ^ 2 * (1 - t.1) ^ 2) ∧
      ‖Wkp0.intervalTopDerivL 0 1 2 2 u‖ ^ 2 = (4 / 5 : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2
  let f' : ℝ → ℝ := fun x ↦ 2 * x - 6 * x ^ 2 + 4 * x ^ 3
  let f'' : ℝ → ℝ := fun x ↦ 2 - 12 * x + 12 * x ^ 2
  let F : ℕ → ℝ → ℝ := fun j ↦ if j = 0 then f else f'
  have hf_d : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have h := (hasDerivAt_pow 2 x).mul (((hasDerivAt_id x).const_sub (1 : ℝ)).pow 2)
    have h' := h.congr_of_eventuallyEq (f := f) (Eventually.of_forall fun _ ↦ rfl)
    exact h'.congr_deriv (by dsimp only [f']; simp only [Pi.pow_apply, id_eq]; push_cast; ring)
  have hf'_d : ∀ x : ℝ, HasDerivAt f' (f'' x) x := fun x ↦ by
    have h := (((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
      ((hasDerivAt_pow 3 x).const_mul 4)
    exact h.congr_deriv (by dsimp [f'']; ring)
  have hFc : ∀ j < 2, ContinuousOn (F j) (Icc 0 1) := fun j _ ↦ by
    dsimp only [F]; split_ifs
    · exact ((continuous_pow 2).mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
    · exact (((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_pow 2))).add
        (continuous_const.mul (continuous_pow 3))).continuousOn
  have hFa : ∀ j < 2, F j 0 = 0 := fun j _ ↦ by dsimp only [F, f, f']; split_ifs <;> norm_num
  have hFb : ∀ j < 2, F j 1 = 0 := fun j _ ↦ by dsimp only [F, f, f']; split_ifs <;> norm_num
  have hf''_cont : Continuous f'' :=
    (continuous_const.sub (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))
  have hf''_mem : MemLp f'' 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hf''_cont.continuousOn : ContinuousOn f'' (Icc 0 1)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hFd : ∀ j, j + 1 < 2 →
      HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (F j) (F (j + 1)) 1 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    refine HasWeakLineDerivOn.of_continuousOn_Ioo zero_le_one (hFc 0 (by norm_num))
      (fun x _ ↦ hf_d x) ((hFc 1 (by norm_num)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hgd : HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (F 1) f'' 1 :=
    HasWeakLineDerivOn.of_continuousOn_Ioo zero_le_one (hFc 1 (by norm_num))
      (fun x _ ↦ hf'_d x) (hf''_mem.integrable Fact.out)
  obtain ⟨u, hrep, htop⟩ := Wkp0.exists_of_hasWeakLineDerivOn (by norm_num : (0 : ℝ) < 1)
    (by norm_num) (by norm_num : 1 ≤ 2) hFc hFa hFb hFd hgd hf''_mem
  have hnorm_sq : ‖Wkp0.intervalTopDerivL 0 1 2 2 u‖ ^ 2 = (4 / 5 : ℝ) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [MeasureTheory.integral_congr_ae (htop.mono fun x hx ↦ by rw [hx]),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hanti : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ 4 * (t - 6 * t ^ 2 + 16 * t ^ 3 - 18 * t ^ 4 + 36 / 5 * t ^ 5))
          (f'' x ^ 2) x := fun x _ ↦ by
      have h := (((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
        ((hasDerivAt_pow 3 x).const_mul 16)).sub ((hasDerivAt_pow 4 x).const_mul 18)).add
        ((hasDerivAt_pow 5 x).const_mul (36 / 5))).const_mul 4
      exact h.congr_deriv (by dsimp [f'']; ring)
    have hcont_sq : Continuous (fun x : ℝ ↦ f'' x ^ 2) := hf''_cont.pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hcont_sq.intervalIntegrable 0 1)]
    norm_num
  refine ⟨u, fun h0 ↦ ?_, fun t ↦ hrep 0 (by norm_num) t, hnorm_sq⟩
  rw [h0, map_zero, norm_zero, zero_pow two_ne_zero] at hnorm_sq
  norm_num at hnorm_sq

/-- **Sharpness witness (order 1 membership):** `x ↦ x * (1 - x)` belongs to `W^{1,2}_0(0, 1)`. -/
theorem exists_one_quad_Ioo :
    ∃ u : Wkp0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1,
      (Wkp.value 1 (u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x * (1 - x) := by
  let h : ℝ → ℝ := fun x ↦ x * (1 - x)
  let h' : ℝ → ℝ := fun x ↦ 1 - 2 * x
  let F : ℕ → ℝ → ℝ := fun _ ↦ h
  have hFc : ∀ j < 1, ContinuousOn (F j) (Icc 0 1) := fun _ _ ↦
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  have h_mem : MemLp h' 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn :
      ContinuousOn h' (Icc 0 1)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hgd : HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (F 0) h' 1 :=
    HasWeakLineDerivOn.of_continuousOn_Ioo zero_le_one (hFc 0 zero_lt_one)
      (fun x _ ↦ (((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv
        (by dsimp [h']; ring))) (h_mem.integrable Fact.out)
  obtain ⟨u, hrep, -⟩ := Wkp0.exists_of_hasWeakLineDerivOn (by norm_num : (0 : ℝ) < 1)
    (by norm_num) le_rfl hFc (fun _ _ ↦ by simp [F, h]) (fun _ _ ↦ by simp [F, h])
    (fun _ hj ↦ absurd hj (by omega)) hgd h_mem
  refine ⟨u, ?_⟩
  filter_upwards [Wkp.value_ae_eq_intervalDerivRepL_zero (by norm_num : (0 : ℝ) < 1) zero_lt_one
    (u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1), ae_restrict_mem measurableSet_Ioo]
    with x hx hxI
  rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI),
    hrep 0 zero_lt_one ⟨x, Ioo_subset_Icc_self hxI⟩]

end TauCeti.Wkp0

namespace TauCeti.Wkp

/-- **Sharpness witness (order 2 interior membership):** `x ↦ x * (1 - x)` belongs to
`W^{2,2}(0, 1)`. -/
theorem exists_two_quad_Ioo :
    ∃ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x * (1 - x) := by
  have hc : ContDiffOn ℝ 2 (fun x : ℝ ↦ x * (1 - x)) (Ioo 0 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have h0 : MemLp (fun x : ℝ ↦ x * (1 - x)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn :
      ContinuousOn (fun x : ℝ ↦ x * (1 - x)) (Icc 0 1)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hd : deriv (fun x : ℝ ↦ x * (1 - x)) = fun x ↦ 1 - 2 * x := by
    ext x
    exact ((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).deriv.trans
      (by dsimp; ring)
  have h1 : MemLp (deriv fun x : ℝ ↦ x * (1 - x)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hd]
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn :
      ContinuousOn (fun x : ℝ ↦ 1 - 2 * x) (Icc 0 1)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ x * (1 - x)) = fun _ ↦ -2 := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    exact (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).deriv).trans
      (by norm_num)
  have h2 : MemLp (iteratedDeriv 2 fun x : ℝ ↦ x * (1 - x)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hd2]
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-2 : ℝ))
      (Icc 0 1)).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨w, hw, -⟩ := Wkp.exists_two_of_contDiffOn hc h0 h1 h2
  exact ⟨w, hw⟩

/-- **Sharpness witness (order 2 boundary obstruction):** `x ↦ x * (1 - x)` has NO
representative in `wkp0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2`. -/
theorem not_exists_mem_wkp0Submodule_two_quad_Ioo :
    ¬ ∃ u ∈ wkp0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x * (1 - x) := by
  rintro ⟨u, hu, huae⟩
  let u0 : Wkp0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 := ⟨u, hu⟩
  have hab : (0 : ℝ) < 1 := by norm_num
  have hrep0 : EqOn (fun t ↦ Wkp.intervalDerivRepL (n := 2) hab 0 (by norm_num) u
        (projIcc 0 1 hab.le t))
      (fun x ↦ x * (1 - x)) (Ioo 0 1) :=
    Measure.eqOn_open_of_ae_eq
      ((Wkp.value_ae_eq_intervalDerivRepL_zero hab (by norm_num) u).symm.trans huae)
      isOpen_Ioo ((Wkp.intervalDerivRepL (n := 2) hab 0 (by norm_num) u).continuous.comp
        continuous_projIcc).continuousOn
      (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  have hrep1 : EqOn (fun t ↦ Wkp.intervalDerivRepL (n := 2) hab 1 (by norm_num) u
        (projIcc 0 1 hab.le t))
      (fun x ↦ 1 - 2 * x) (Ioo 0 1) := fun x hx ↦ by
    have hd1 := (Wkp.hasDerivAt_intervalDerivRepL hab (by norm_num : 0 + 1 < 2) u hx).deriv
    have heq : (fun t ↦ Wkp.intervalDerivRepL (n := 2) hab 0 (by norm_num) u
          (projIcc 0 1 hab.le t)) =ᶠ[𝓝 x]
        fun t ↦ t * (1 - t) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ hrep0 ht
    have hd2 : deriv (fun t : ℝ ↦ t * (1 - t)) x = 1 - 2 * x := by
      have h := ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub (1 : ℝ))).congr_of_eventuallyEq
        (f := fun t : ℝ ↦ t * (1 - t)) (Eventually.of_forall fun _ ↦ rfl)
      exact h.deriv.trans (by simp only [id_eq]; ring)
    dsimp only
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hx), ← hd1, heq.deriv_eq, hd2]
  have hcl := hrep1.of_subset_closure
    ((Wkp.intervalDerivRepL (n := 2) hab 1 (by norm_num) u).continuous.comp
      continuous_projIcc).continuousOn
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
  have h0 := hcl (left_mem_Icc.2 hab.le)
  dsimp only at h0
  rw [projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)] at h0
  have hz := Wkp0.intervalDerivRepL_left_eq_zero hab 1 (by norm_num) u0
  change Wkp.intervalDerivRepL (n := 2) hab 1 (by norm_num) u ⟨0, left_mem_Icc.2 hab.le⟩ = 0 at hz
  linarith

end TauCeti.Wkp

end Witnesses

end
