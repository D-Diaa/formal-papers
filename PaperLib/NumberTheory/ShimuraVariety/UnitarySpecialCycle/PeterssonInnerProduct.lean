/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BallAutomorphicForm
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallPolydisc
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BergmanReproducingKernel
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialDivisorGreen
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Petersson `L^2` Inner Product, Hecke Self-Adjointness, and CM Taylor-Jet Cauchy Bounds

Develops the Bochner-integral weighted Petersson `L^2` inner product for holomorphic automorphic
forms on the positive-dimensional complex unit ball `B_d = {z ∈ ℂ^d : ‖z‖^2 < 1}` (connecting to
`BallAutomorphicForm`, `UnitaryPEL.Uniformisation.BallModel`, `UnitaryBallPolydisc`,
`BergmanReproducingKernel`, and `SpecialDivisorGreen`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weighted Petersson `L^2` Inner Product, Positivity, and `U(d, 1)` Isometry**:
   defines `peterssonDensity`, `peterssonDomainInner`, `peterssonDomainNormSq`, and
   `IsPeterssonSquareIntegrable` on measurable domains `F ⊆ B_d`; proves AM-GM integrability,
   sesquilinearity, conjugate symmetry, real self-pairing, strict positivity and definiteness on
   interior points, Cauchy–Schwarz, and the exact Bochner-integral `U(d, 1)` isometry
   `peterssonDomainInner_and_normSq_ballSlash_eq`.
2. **Weight-`k` Hecke Operators, Petersson Self-Adjointness, and PEL Ball-Model Bridge**:
   reuses `BallAutomorphicForm.poincareFiniteAvg` for finite-coset weight-`k` Hecke operators and
   defines its formal adjoint `heckeSlashAdjointOp`; proves double-coset automorphy preservation,
   exact Petersson adjointness and self-adjointness on `S`-invariant domains and on
   `UnitaryPEL.Uniformisation.BallModel.positiveBall` / `AnalyticFamily` domains, reality of Hecke
   eigenvalues, and spectral orthogonality.
3. **Polydisc Monomial Orthogonality & `L^2`-to-Taylor-Jet Cauchy Bounds at CM Points**:
   proves `d`-dimensional polydisc monomial orthogonality via polar coordinates and Fubini, the
   exact `L^2` expansion for `weightedJetEval d K c`, the sharp 1D holomorphic Cauchy-to-`L^2`
   `m`-th derivative bound (`norm_iteratedDeriv_sq_le_disc_l2`), and explicit Petersson `L^2`-to-jet
   bounds at interior and `U(d, 1)`-moved CM points.

## References

* W. Rudin, *Function Theory in the Unit Ball of $\mathbb{C}^n$*, Grundlehren Math. Wiss. **241**,
  Springer, 1980, Ch. 2 & Ch. 7.
* S. S. Kudla and J. J. Millson, *Intersection numbers of cycles on locally symmetric spaces and
  Fourier coefficients of holomorphic modular forms in several complex variables*, Publ. Math.
  IHÉS **71** (1990), 121–172.
* K. Zhu, *Operator Theory in Function Spaces*, AMS, 2007.
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–231.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421**, SMF, 2020.
-/

public noncomputable section

open Finset MeasureTheory Matrix
open PaperLib.SpecialDivisorGreen PaperLib.UnitaryBallPolydisc PaperLib.BergmanReproducingKernel
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BallAutomorphicForm
open scoped BigOperators Matrix Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.PeterssonInnerProduct

/-! ### Section 1: Weighted Petersson `L^2` Inner Product, Positivity, and `U(d, 1)` Isometry -/

section PeterssonInnerAndIsometry

private lemma setIntegral_finset_sum_aux {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) (g : ι → α → E)
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ht : ∀ i ∈ t, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ t, g i x) μ := by
      clear ih hg hat a
      induction t using Finset.induction_on with
      | empty => simp
      | insert b u hbu ihu =>
        simp_rw [Finset.sum_insert hbu]
        exact (ht b (Finset.mem_insert_self b u)).add
          (ihu fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hg a (Finset.mem_insert_self a t)) hsum_int, ih ht]
private lemma continuousOn_peterssonWeight {d k : ℕ} {F : Set (Fin d → ℂ)}
    (hF_sub : F ⊆ unitaryBall d) :
    ContinuousOn (fun z : Fin d → ℂ ↦ (1 - ballNormSq z) ^ k * bergmanInvariantWeight d z) F :=
  (((continuous_const.sub (continuous_ballNormSq d)).pow k).continuousOn).mul
    ((((continuous_const.sub (continuous_ballNormSq d)).pow (d + 1)).continuousOn).inv₀
      fun _ hz ↦ (pow_pos (one_sub_ballNormSq_pos (hF_sub hz)) (d + 1)).ne')
private lemma petersson_integrand_nonneg {d k : ℕ} {F : Set (Fin d → ℂ)}
    (hF_sub : F ⊆ unitaryBall d) (f : (Fin d → ℂ) → ℂ) {z : Fin d → ℂ} (hz : z ∈ F) :
    0 ≤ peterssonPointNormSq k f z * bergmanInvariantWeight d z :=
  mul_nonneg (mul_nonneg (pow_nonneg (one_sub_ballNormSq_pos (hF_sub hz)).le k) (sq_nonneg _))
    (one_le_bergmanInvariantWeight (hF_sub hz)).2.le
/-- Pointwise weighted Petersson inner-product integrand on `B_d`. -/
@[expose] def peterssonDensity (d k : ℕ) (f g : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ((1 - ballNormSq z) ^ k * bergmanInvariantWeight d z : ℝ) • (f z * starRingEnd ℂ (g z))
/-- Concrete Bochner-integral weighted Petersson `L^2` inner product on a domain `F ⊆ B_d`. -/
@[expose] def peterssonDomainInner (d k : ℕ) (F : Set (Fin d → ℂ))
    (f g : (Fin d → ℂ) → ℂ) : ℂ :=
  ∫ z in F, peterssonDensity d k f g z
/-- Left zero vanishing `⟨0, g⟩_{k, F} = 0` for `peterssonDomainInner`. -/
@[simp] theorem peterssonDomainInner_zero_left (d k : ℕ) (F : Set (Fin d → ℂ))
    (g : (Fin d → ℂ) → ℂ) : peterssonDomainInner d k F 0 g = 0 := by
  simp [peterssonDomainInner, peterssonDensity]
/-- Right zero vanishing `⟨f, 0⟩_{k, F} = 0` for `peterssonDomainInner`. -/
@[simp] theorem peterssonDomainInner_zero_right (d k : ℕ) (F : Set (Fin d → ℂ))
    (f : (Fin d → ℂ) → ℂ) : peterssonDomainInner d k F f 0 = 0 := by
  simp [peterssonDomainInner, peterssonDensity]
/-- Concrete Bochner-integral weighted Petersson `L^2` norm squared on a domain `F ⊆ B_d`. -/
@[expose] def peterssonDomainNormSq (d k : ℕ) (F : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ) : ℝ :=
  ∫ z in F, peterssonPointNormSq k f z * bergmanInvariantWeight d z
/-- Zero vanishing `‖0‖_{k, F}^2 = 0` for `peterssonDomainNormSq`. -/
@[simp] theorem peterssonDomainNormSq_zero (d k : ℕ) (F : Set (Fin d → ℂ)) :
    peterssonDomainNormSq d k F 0 = 0 := by
  simp [peterssonDomainNormSq, peterssonPointNormSq_def]
/-- Weighted Petersson `L^2`-square-integrability predicate on `F ⊆ B_d`. -/
@[expose] def IsPeterssonSquareIntegrable (d k : ℕ) (F : Set (Fin d → ℂ))
    (f : (Fin d → ℂ) → ℂ) : Prop :=
  IntegrableOn (fun z ↦ peterssonPointNormSq k f z * bergmanInvariantWeight d z) F volume ∧
    AEStronglyMeasurable f (volume.restrict F)
/-- Closure of `IsPeterssonSquareIntegrable` under scalar multiplication and addition on
`F ⊆ B_d`. -/
theorem isPeterssonSquareIntegrable_smul_and_add {d k : ℕ} {F : Set (Fin d → ℂ)}
    (hF_meas : MeasurableSet F) (hF_sub : F ⊆ unitaryBall d)
    {f g : (Fin d → ℂ) → ℂ} (c : ℂ)
    (hf : IsPeterssonSquareIntegrable d k F f) (hg : IsPeterssonSquareIntegrable d k F g) :
    IsPeterssonSquareIntegrable d k F (c • f) ∧ IsPeterssonSquareIntegrable d k F (f + g) := by
  have hsmul : IsPeterssonSquareIntegrable d k F (c • f) := by
    refine ⟨?_, hf.2.const_smul c⟩
    have hEq : (fun z ↦ peterssonPointNormSq k (c • f) z * bergmanInvariantWeight d z) =
        fun z ↦ ‖c‖ ^ 2 * (peterssonPointNormSq k f z * bergmanInvariantWeight d z) := by
      ext z; simp only [peterssonPointNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      ring
    rw [hEq]; exact hf.1.const_mul (‖c‖ ^ 2)
  have hadd : IsPeterssonSquareIntegrable d k F (f + g) := by
    refine ⟨?_, hf.2.add hg.2⟩
    have hdom := (hf.1.const_mul 2).add (hg.1.const_mul 2)
    have hmeas : AEStronglyMeasurable
        (fun z ↦ peterssonPointNormSq k (f + g) z * bergmanInvariantWeight d z)
        (volume.restrict F) := by
      have hEq : (fun z ↦ peterssonPointNormSq k (f + g) z * bergmanInvariantWeight d z) =
          fun z ↦ ((1 - ballNormSq z) ^ k * bergmanInvariantWeight d z) * ‖f z + g z‖ ^ 2 := by
        ext z; simp only [peterssonPointNormSq_def, Pi.add_apply]; ring
      rw [hEq]
      exact ((continuousOn_peterssonWeight hF_sub).aestronglyMeasurable hF_meas).mul
        (((hf.2.add hg.2).norm).pow 2)
    refine hdom.mono' hmeas
      ((ae_restrict_iff' hF_meas).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))
    have hw_nn : 0 ≤ (1 - ballNormSq z) ^ k * bergmanInvariantWeight d z :=
      mul_nonneg (pow_nonneg (one_sub_ballNormSq_pos (hF_sub hz)).le k)
        (one_le_bergmanInvariantWeight (hF_sub hz)).2.le
    have hsq : ‖f z + g z‖ ^ 2 ≤ 2 * ‖f z‖ ^ 2 + 2 * ‖g z‖ ^ 2 := by
      have h1 : ‖f z + g z‖ ^ 2 ≤ (‖f z‖ + ‖g z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      nlinarith [sq_nonneg (‖f z‖ - ‖g z‖)]
    rw [Real.norm_of_nonneg (petersson_integrand_nonneg hF_sub (f + g) hz)]
    simp only [Pi.add_apply, peterssonPointNormSq_def]
    nlinarith
  exact ⟨hsmul, hadd⟩
/-- AM-GM Lebesgue integrability of `peterssonDensity d k f g` on `F ⊆ B_d`. -/
theorem integrableOn_peterssonDensity_of_sqIntegrable {d k : ℕ} {F : Set (Fin d → ℂ)}
    (hF_meas : MeasurableSet F) (hF_sub : F ⊆ unitaryBall d) {f g : (Fin d → ℂ) → ℂ}
    (hf : IsPeterssonSquareIntegrable d k F f) (hg : IsPeterssonSquareIntegrable d k F g) :
    IntegrableOn (peterssonDensity d k f g) F volume := by
  have hmeas : AEStronglyMeasurable (peterssonDensity d k f g) (volume.restrict F) :=
    ((continuousOn_peterssonWeight hF_sub).aestronglyMeasurable hF_meas).smul
      (hf.2.mul (Complex.continuous_conj.comp_aestronglyMeasurable hg.2))
  refine ((hf.1.add hg.1).div_const 2).mono' hmeas
    ((ae_restrict_iff' hF_meas).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))
  have hw_nn : 0 ≤ (1 - ballNormSq z) ^ k * bergmanInvariantWeight d z :=
    mul_nonneg (pow_nonneg (one_sub_ballNormSq_pos (hF_sub hz)).le k)
      (one_le_bergmanInvariantWeight (hF_sub hz)).2.le
  rw [peterssonDensity, norm_smul, Real.norm_of_nonneg hw_nn, norm_mul, Complex.norm_conj]
  simp only [Pi.add_apply, peterssonPointNormSq_def]
  have hamgm : ‖f z‖ * ‖g z‖ ≤ (‖f z‖ ^ 2 + ‖g z‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖f z‖ - ‖g z‖)]
  nlinarith
/-- Sesquilinearity of `peterssonDomainInner` (zero, additivity, and left/right `ℂ`-linearity). -/
theorem peterssonDomainInner_sesquilinear {d k : ℕ} {F : Set (Fin d → ℂ)}
    (hF_meas : MeasurableSet F) (hF_sub : F ⊆ unitaryBall d)
    {f₁ f₂ g₁ g₂ : (Fin d → ℂ) → ℂ} (c : ℂ)
    (hf₁ : IsPeterssonSquareIntegrable d k F f₁) (hf₂ : IsPeterssonSquareIntegrable d k F f₂)
    (hg₁ : IsPeterssonSquareIntegrable d k F g₁) (hg₂ : IsPeterssonSquareIntegrable d k F g₂) :
    peterssonDomainInner d k F 0 g₁ = 0 ∧
      peterssonDomainInner d k F f₁ 0 = 0 ∧
      peterssonDomainInner d k F (f₁ + f₂) g₁ =
        peterssonDomainInner d k F f₁ g₁ + peterssonDomainInner d k F f₂ g₁ ∧
      peterssonDomainInner d k F (c • f₁) g₁ = c * peterssonDomainInner d k F f₁ g₁ ∧
      peterssonDomainInner d k F f₁ (g₁ + g₂) =
        peterssonDomainInner d k F f₁ g₁ + peterssonDomainInner d k F f₁ g₂ ∧
      peterssonDomainInner d k F f₁ (c • g₁) =
        starRingEnd ℂ c * peterssonDomainInner d k F f₁ g₁ := by
  have hi11 := integrableOn_peterssonDensity_of_sqIntegrable hF_meas hF_sub hf₁ hg₁
  have hi21 := integrableOn_peterssonDensity_of_sqIntegrable hF_meas hF_sub hf₂ hg₁
  have hi12 := integrableOn_peterssonDensity_of_sqIntegrable hF_meas hF_sub hf₁ hg₂
  refine ⟨peterssonDomainInner_zero_left _ _ _ _, peterssonDomainInner_zero_right _ _ _ _,
    by rw [peterssonDomainInner, peterssonDomainInner, peterssonDomainInner,
        ← integral_add hi11 hi21]; congr 1; ext z
       simp only [peterssonDensity, Pi.add_apply, add_mul, smul_add],
    by rw [peterssonDomainInner, peterssonDomainInner, ← integral_const_mul]; congr 1
       ext z; simp only [peterssonDensity, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring,
    by rw [peterssonDomainInner, peterssonDomainInner, peterssonDomainInner,
        ← integral_add hi11 hi12]; congr 1; ext z
       simp only [peterssonDensity, Pi.add_apply, map_add, mul_add, smul_add],
    by rw [peterssonDomainInner, peterssonDomainInner, ← integral_const_mul]; congr 1
       ext z
       simp only [peterssonDensity, Pi.smul_apply, smul_eq_mul, map_mul, Complex.real_smul]
       ring⟩
/-- Conjugate symmetry `conj ⟨f, g⟩_{k, F} = ⟨g, f⟩_{k, F}`. -/
theorem peterssonDomainInner_conj_symm (d k : ℕ) (F : Set (Fin d → ℂ))
    (f g : (Fin d → ℂ) → ℂ) :
    starRingEnd ℂ (peterssonDomainInner d k F f g) = peterssonDomainInner d k F g f := by
  rw [peterssonDomainInner, peterssonDomainInner, ← integral_conj]
  congr 1; ext z
  simp only [peterssonDensity, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]; ring
/-- Self-pairing recovers the real weighted Petersson `L^2` norm squared:
`⟨f, f⟩_{k, F} = (‖f‖_{k, F}^2 : ℂ)`. -/
theorem peterssonDomainInner_self (d k : ℕ) (F : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ) :
    peterssonDomainInner d k F f f = (peterssonDomainNormSq d k F f : ℂ) := by
  rw [peterssonDomainInner, peterssonDomainNormSq]
  change _ = RCLike.ofReal (∫ z in F, peterssonPointNormSq k f z * bergmanInvariantWeight d z)
  rw [← integral_ofReal]
  congr 1; ext z
  change _ = ((peterssonPointNormSq k f z * bergmanInvariantWeight d z : ℝ) : ℂ)
  simp only [peterssonDensity, peterssonPointNormSq_def, Complex.real_smul,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow]; ring
/-- Nonnegativity `0 ≤ peterssonDomainNormSq d k F f` for every measurable `F ⊆ unitaryBall d`. -/
theorem peterssonDomainNormSq_nonneg {d k : ℕ} {F : Set (Fin d → ℂ)}
    (hF_meas : MeasurableSet F) (hF_sub : F ⊆ unitaryBall d) (f : (Fin d → ℂ) → ℂ) :
    0 ≤ peterssonDomainNormSq d k F f :=
  setIntegral_nonneg hF_meas fun _ hz ↦ petersson_integrand_nonneg hF_sub f hz
/-- **Strict Positivity and Definiteness of the Weighted Petersson `L^2` Norm**:
if `F ⊆ B_d` is measurable and `f` is continuous and Petersson-square-integrable on `F`, then
`z₀ ∈ interior F` with `f z₀ ≠ 0` implies `0 < ‖f‖_{k, F}^2`, and `‖f‖_{k, F}^2 = 0` forces
`f = 0` on `interior F`. -/
theorem peterssonDomainNormSq_pos_and_definite {d k : ℕ} {F : Set (Fin d → ℂ)}
    (hF_meas : MeasurableSet F) (hF_sub : F ⊆ unitaryBall d)
    {f : (Fin d → ℂ) → ℂ} (hf_cont : ContinuousOn f F)
    (hf_int : IsPeterssonSquareIntegrable d k F f) :
    (∀ z₀ ∈ interior F, f z₀ ≠ 0 → 0 < peterssonDomainNormSq d k F f) ∧
      (peterssonDomainNormSq d k F f = 0 → ∀ z₀ ∈ interior F, f z₀ = 0) := by
  have hpos : ∀ z₀ ∈ interior F, f z₀ ≠ 0 → 0 < peterssonDomainNormSq d k F f := fun z₀ hz₀ hf0 ↦ by
    have hcont_g : ContinuousOn
        (fun z ↦ peterssonPointNormSq k f z * bergmanInvariantWeight d z) F := by
      rw [show (fun z ↦ peterssonPointNormSq k f z * bergmanInvariantWeight d z) =
          fun z ↦ ((1 - ballNormSq z) ^ k * bergmanInvariantWeight d z) * ‖f z‖ ^ 2 from
        funext fun z ↦ by rw [peterssonPointNormSq_def]; ring]
      exact (continuousOn_peterssonWeight hF_sub).mul (hf_cont.norm.pow 2)
    have hz₀_ball : InUnitBall z₀ := hF_sub (interior_subset hz₀)
    have hval_pos : 0 < peterssonPointNormSq k f z₀ * bergmanInvariantWeight d z₀ := by
      rw [peterssonPointNormSq_def]
      exact mul_pos (mul_pos (pow_pos (one_sub_ballNormSq_pos hz₀_ball) k)
        (sq_pos_of_pos (norm_pos_iff.mpr hf0))) (one_le_bergmanInvariantWeight hz₀_ball).2
    set c : ℝ := (peterssonPointNormSq k f z₀ * bergmanInvariantWeight d z₀) / 2
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
      ((hcont_g.continuousAt (mem_interior_iff_mem_nhds.mp hz₀)).eventually
        (Ioi_mem_nhds (show c < _ from half_lt_self hval_pos)))
      (mem_interior_iff_mem_nhds.mp hz₀))
    have hball_sub : Metric.ball z₀ ε ⊆ F := fun z hz ↦ (hball hz).2
    have hball_pos : 0 < volume.real (Metric.ball z₀ ε) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ hε).ne' measure_ball_lt_top.ne
    have hstep1 : c * volume.real (Metric.ball z₀ ε) ≤
        ∫ z in Metric.ball z₀ ε, peterssonPointNormSq k f z * bergmanInvariantWeight d z := by
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on
        (integrableOn_const measure_ball_lt_top.ne) (hf_int.1.mono_set hball_sub)
        Metric.isOpen_ball.measurableSet fun z hz ↦ le_of_lt (hball hz).1
    exact lt_of_lt_of_le (mul_pos (half_pos hval_pos) hball_pos) (hstep1.trans
      (setIntegral_mono_set hf_int.1 ((ae_restrict_iff' hF_meas).mpr
        (Filter.Eventually.of_forall fun _ hz ↦ petersson_integrand_nonneg hF_sub f hz))
        (Filter.Eventually.of_forall hball_sub)))
  exact ⟨hpos, fun h0 z₀ hz₀ ↦ by by_contra hne; linarith [hpos z₀ hz₀ hne]⟩
/-- **Cauchy–Schwarz Inequality for the Weighted Petersson `L^2` Inner Product**:
`‖⟨f, g⟩_{k, F}‖^2 ≤ ‖f‖_{k, F}^2 * ‖g‖_{k, F}^2`. -/
theorem norm_peterssonDomainInner_sq_le {d k : ℕ} {F : Set (Fin d → ℂ)}
    (hF_meas : MeasurableSet F) (hF_sub : F ⊆ unitaryBall d)
    {f g : (Fin d → ℂ) → ℂ}
    (hf : IsPeterssonSquareIntegrable d k F f) (hg : IsPeterssonSquareIntegrable d k F g) :
    ‖peterssonDomainInner d k F f g‖ ^ 2 ≤
      peterssonDomainNormSq d k F f * peterssonDomainNormSq d k F g := by
  set I : ℂ := peterssonDomainInner d k F f g
  set nf : ℝ := peterssonDomainNormSq d k F f
  set ng : ℝ := peterssonDomainNormSq d k F g
  have hnf : 0 ≤ nf := peterssonDomainNormSq_nonneg hF_meas hF_sub f
  have hng : 0 ≤ ng := peterssonDomainNormSq_nonneg hF_meas hF_sub g
  by_cases hI : I = 0
  · rw [hI, norm_zero, zero_pow two_ne_zero]; exact mul_nonneg hnf hng
  · have hInorm : 0 < ‖I‖ := norm_pos_iff.mpr hI
    have hne : (‖I‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hInorm.ne'
    set c : ℂ := starRingEnd ℂ I / (‖I‖ : ℂ)
    have hII : I * starRingEnd ℂ I = (‖I‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hc_norm : starRingEnd ℂ c * c = 1 := by
      simp only [c, map_div₀, Complex.conj_conj, Complex.conj_ofReal]; field_simp [hne]; exact hII
    have hcI : c * I = (‖I‖ : ℂ) := by
      dsimp only [c]; field_simp [hne]; rw [mul_comm]; exact hII
    have hquad : ∀ t : ℝ, 0 ≤ nf + 2 * t * ‖I‖ + t ^ 2 * ng := fun t ↦ by
      have hcf := (isPeterssonSquareIntegrable_smul_and_add hF_meas hF_sub c hf hg).1
      have htg := (isPeterssonSquareIntegrable_smul_and_add hF_meas hF_sub (t : ℂ) hg hf).1
      have hnn := peterssonDomainNormSq_nonneg (k := k) hF_meas hF_sub ((c • f) + ((t : ℂ) • g))
      have hcf_cf : peterssonDomainInner d k F (c • f) (c • f) = (nf : ℂ) := by
        rw [(peterssonDomainInner_sesquilinear hF_meas hF_sub c hf hf hcf hf).2.2.2.1,
          (peterssonDomainInner_sesquilinear hF_meas hF_sub c hf hf hf hf).2.2.2.2.2,
          peterssonDomainInner_self, ← mul_assoc, mul_comm c, hc_norm, one_mul]
      have hcf_tg : peterssonDomainInner d k F (c • f) ((t : ℂ) • g) = ((t * ‖I‖ : ℝ) : ℂ) := by
        rw [(peterssonDomainInner_sesquilinear hF_meas hF_sub (t : ℂ) hcf hf hg hg).2.2.2.2.2,
          (peterssonDomainInner_sesquilinear hF_meas hF_sub c hf hf hg hg).2.2.2.1,
          Complex.conj_ofReal]
        change (t : ℂ) * (c * I) = _; rw [hcI, Complex.ofReal_mul]
      have htg_tg : peterssonDomainInner d k F ((t : ℂ) • g) ((t : ℂ) • g) =
          ((t ^ 2 * ng : ℝ) : ℂ) := by
        rw [(peterssonDomainInner_sesquilinear hF_meas hF_sub (t : ℂ) hg hf htg hg).2.2.2.1,
          (peterssonDomainInner_sesquilinear hF_meas hF_sub (t : ℂ) hg hf hg hg).2.2.2.2.2,
          peterssonDomainInner_self, Complex.conj_ofReal]; push_cast; ring
      have h12 := isPeterssonSquareIntegrable_smul_and_add hF_meas hF_sub (1 : ℂ) hcf htg
      have hexp : ((peterssonDomainNormSq d k F ((c • f) + ((t : ℂ) • g)) : ℝ) : ℂ) =
          ((nf + 2 * t * ‖I‖ + t ^ 2 * ng : ℝ) : ℂ) := by
        rw [← peterssonDomainInner_self,
          (peterssonDomainInner_sesquilinear hF_meas hF_sub (1 : ℂ) hcf htg h12.2 htg).2.2.1,
          (peterssonDomainInner_sesquilinear hF_meas hF_sub (1 : ℂ) hcf hcf hcf htg).2.2.2.2.1,
          (peterssonDomainInner_sesquilinear hF_meas hF_sub (1 : ℂ) htg htg hcf htg).2.2.2.2.1,
          ← peterssonDomainInner_conj_symm d k F (c • f) ((t : ℂ) • g),
          hcf_cf, hcf_tg, Complex.conj_ofReal, htg_tg]; push_cast; ring
      linarith [Complex.ofReal_injective hexp]
    rcases eq_or_lt_of_le hng with hng0 | hng_pos
    · have hlin := hquad (-(nf + 1) / (2 * ‖I‖))
      rw [← hng0, mul_zero, add_zero] at hlin
      have hcalc : nf + 2 * (-(nf + 1) / (2 * ‖I‖)) * ‖I‖ = -1 := by
        have h2I : 2 * ‖I‖ ≠ 0 := by positivity
        field_simp [h2I]; ring
      linarith
    · have hcalc : (nf + 2 * (-‖I‖ / ng) * ‖I‖ + (-‖I‖ / ng) ^ 2 * ng) * ng =
          nf * ng - ‖I‖ ^ 2 := by field_simp [hng_pos.ne']; ring
      linarith [mul_nonneg (hquad (-‖I‖ / ng)) hng_pos.le]

end PeterssonInnerAndIsometry

/-! ### Section 2: Weight-`k` Hecke Operators and Petersson Self-Adjointness -/

section HeckeOperatorsAndSelfAdjointness

/-- Formal Petersson adjoint weight-`k` Hecke slash operator
`T_S^* f = ∑_{γ ∈ S} (f |_k γ⁻¹)` on `B_d`, pairing with `poincareFiniteAvg k S`. -/
@[expose] def heckeSlashAdjointOp (k : ℕ) {d : ℕ}
    (S : Finset (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ γ ∈ S, ballSlash k (unitarySigInv d γ) f z
/-- Empty-coset vanishing `T_∅^* f = 0` for `heckeSlashAdjointOp`. -/
@[simp] theorem heckeSlashAdjointOp_empty (k : ℕ) {d : ℕ} (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    heckeSlashAdjointOp k (∅ : Finset (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) f z = 0 := by
  simp [heckeSlashAdjointOp]
/-- **Double-Coset Automorphy Preservation of `poincareFiniteAvg`** (Hecke operator `T_S`). -/
theorem isBallAutomorphicForm_heckeSlash (k : ℕ) {d : ℕ}
    {Γ : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)} (hΓu : ∀ δ ∈ Γ, IsUnitarySig d δ)
    (S : Finset (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) (hSu : ∀ γ ∈ S, IsUnitarySig d γ)
    (hcoset : ∀ δ ∈ Γ, ∃ σ : Equiv.Perm {γ // γ ∈ S},
      ∀ γ : {γ // γ ∈ S}, ∃ η ∈ Γ, γ.1 * δ = η * (σ γ).1)
    {f : (Fin d → ℂ) → ℂ} (hf : IsBallAutomorphicForm d k Γ f) :
    IsBallAutomorphicForm d k Γ (poincareFiniteAvg k S f) := by
  refine ⟨(poincareFiniteAvg_linear_and_holomorphic k S hSu (f₁ := f) (f₂ := f) 0 hf.1).2.2, ?_⟩
  intro δ hδ z hz
  obtain ⟨σ, hσ⟩ := hcoset δ hδ
  have hrhs : poincareFiniteAvg k S f z = ∑ γ ∈ S, ballSlash k γ f z := by
    simpa only [ballSlash_one, Matrix.mul_one] using
      ballSlash_poincareFiniteAvg k S (isUnitarySig_one d) f hz
  rw [ballSlash_poincareFiniteAvg k S (hΓu δ hδ) f hz, hrhs,
    ← Finset.sum_attach S (fun γ ↦ ballSlash k (γ * δ) f z),
    ← Finset.sum_attach S (fun γ ↦ ballSlash k γ f z)]
  have hred : ∀ γ : {γ // γ ∈ S}, ballSlash k (γ.1 * δ) f z = ballSlash k (σ γ).1 f z := fun γ ↦ by
    obtain ⟨η, hη, hEq⟩ := hσ γ
    have hσu : IsUnitarySig d (σ γ).1 := hSu (σ γ).1 (σ γ).2
    have hη_eq : ballSlash k η f (unitaryBallAct (σ γ).1 z) = f (unitaryBallAct (σ γ).1 z) :=
      hf.2 η hη (unitaryBallAct (σ γ).1 z) (unitaryBallAct_mem_unitBall hσu hz)
    rw [hEq, ballSlash_mul k hσu f hz]
    change (unitaryAutomorphyFactor (σ γ).1 z ^ k)⁻¹ *
        ballSlash k η f (unitaryBallAct (σ γ).1 z) = _
    rw [hη_eq]; rfl
  rw [Finset.sum_congr rfl fun γ _ ↦ hred γ]
  exact Equiv.sum_comp σ (fun γ : {γ // γ ∈ S} ↦ ballSlash k γ.1 f z)
/-- **Spectral Consequences of Petersson Self-Adjointness**: real eigenvalues and orthogonality of
distinct eigenspaces. -/
theorem selfAdjoint_eigenvalue_real_and_orthogonal {d k : ℕ}
    {F : Set (Fin d → ℂ)} (hF_meas : MeasurableSet F) (hF_sub : F ⊆ unitaryBall d)
    {T : ((Fin d → ℂ) → ℂ) → ((Fin d → ℂ) → ℂ)}
    {f₁ f₂ : (Fin d → ℂ) → ℂ} {μ₁ μ₂ : ℂ}
    (hf₁ : IsPeterssonSquareIntegrable d k F f₁) (hf₂ : IsPeterssonSquareIntegrable d k F f₂)
    (heig₁ : ∀ z ∈ F, T f₁ z = μ₁ * f₁ z) (heig₂ : ∀ z ∈ F, T f₂ z = μ₂ * f₂ z) :
    (peterssonDomainInner d k F (T f₁) f₁ = peterssonDomainInner d k F f₁ (T f₁) →
        ContinuousOn f₁ F → (∃ z₀ ∈ interior F, f₁ z₀ ≠ 0) → μ₁.im = 0) ∧
      (peterssonDomainInner d k F (T f₁) f₂ = peterssonDomainInner d k F f₁ (T f₂) →
        μ₁ ≠ starRingEnd ℂ μ₂ → peterssonDomainInner d k F f₁ f₂ = 0) := by
  have hleft : ∀ g, IsPeterssonSquareIntegrable d k F g →
      peterssonDomainInner d k F (T f₁) g = μ₁ * peterssonDomainInner d k F f₁ g := fun g hg ↦ by
    have hc : peterssonDomainInner d k F (T f₁) g = peterssonDomainInner d k F (μ₁ • f₁) g :=
      setIntegral_congr_fun hF_meas fun z hz ↦ by
        rw [peterssonDensity, peterssonDensity, heig₁ z hz]; rfl
    rw [hc, (peterssonDomainInner_sesquilinear hF_meas hF_sub μ₁ hf₁ hf₁ hg hg).2.2.2.1]
  have hright : ∀ g h ev, IsPeterssonSquareIntegrable d k F g →
      IsPeterssonSquareIntegrable d k F h → (∀ z ∈ F, T h z = ev * h z) →
      peterssonDomainInner d k F g (T h) = starRingEnd ℂ ev * peterssonDomainInner d k F g h :=
    fun g h ev hg hh hev ↦ by
      have hc : peterssonDomainInner d k F g (T h) = peterssonDomainInner d k F g (ev • h) :=
        setIntegral_congr_fun hF_meas fun z hz ↦ by
          rw [peterssonDensity, peterssonDensity, hev z hz]; rfl
      rw [hc, (peterssonDomainInner_sesquilinear hF_meas hF_sub ev hg hg hh hh).2.2.2.2.2]
  refine ⟨?_, ?_⟩
  · intro hself hcont ⟨z₀, hz₀, hf0⟩
    rw [hleft f₁ hf₁, hright f₁ f₁ μ₁ hf₁ hf₁ heig₁, peterssonDomainInner_self] at hself
    have hpos := (peterssonDomainNormSq_pos_and_definite hF_meas hF_sub hcont hf₁).1 z₀ hz₀ hf0
    have him := congrArg Complex.im (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') hself)
    simp only [Complex.conj_im] at him; linarith
  · intro hself hne
    rw [hleft f₂ hf₂, hright f₁ f₂ μ₂ hf₁ hf₂ heig₂] at hself
    have hmul : (μ₁ - starRingEnd ℂ μ₂) * peterssonDomainInner d k F f₁ f₂ = 0 := by
      linear_combination hself
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)


end HeckeOperatorsAndSelfAdjointness

/-! ### Section 3: Polydisc Orthogonality & `L^2`-to-Taylor-Jet Cauchy Bounds at CM Points -/

section PolydiscOrthogonalityAndCauchyBounds

/-- Open polydisc `P(z₀, rad) = {z : Fin d → ℂ | ∀ i, ‖z i - z₀ i‖ < rad i}` in `ℂ^d`. -/
@[expose] def ballPolydisc {d : ℕ} (z₀ : Fin d → ℂ) (rad : Fin d → ℝ) : Set (Fin d → ℂ) :=
  Set.univ.pi fun i ↦ Metric.ball (z₀ i) (rad i)
/-- Membership characterization of `ballPolydisc`. -/
theorem mem_ballPolydisc_iff {d : ℕ} {z₀ z : Fin d → ℂ} {rad : Fin d → ℝ} :
    z ∈ ballPolydisc z₀ rad ↔ ∀ i, ‖z i - z₀ i‖ < rad i := by
  simp [ballPolydisc, Metric.mem_ball, dist_eq_norm]
/-- Openness, measurability, and center membership of `ballPolydisc z₀ rad`. -/
theorem isOpen_and_measurableSet_ballPolydisc {d : ℕ} (z₀ : Fin d → ℂ) (rad : Fin d → ℝ) :
    IsOpen (ballPolydisc z₀ rad) ∧ MeasurableSet (ballPolydisc z₀ rad) ∧
      ((∀ i, 0 < rad i) → z₀ ∈ ballPolydisc z₀ rad) := by
  have ho : IsOpen (ballPolydisc z₀ rad) :=
    isOpen_set_pi Set.finite_univ fun i _ ↦ Metric.isOpen_ball
  exact ⟨ho, ho.measurableSet, fun hpos ↦ mem_ballPolydisc_iff.mpr fun i ↦ by simpa using hpos i⟩
/-- **Interior Polydisc Embedding and Lower Weight Comparison on `B_d`**:
for `ρ_max := √(ballNormSq z₀) + √(∑ i, rad i ^ 2) < 1`, `δ := 1 - ρ_max ^ 2 > 0`, and `k ≥ d + 1`,
`ballPolydisc z₀ rad ⊆ unitaryBall d`, `δ ≤ 1 - ballNormSq z` on `ballPolydisc z₀ rad`, and
`δ ^ (k - (d + 1)) * ∫ z in ballPolydisc z₀ rad, ‖f z‖ ^ 2 ≤ peterssonDomainNormSq d k F f`. -/
theorem ballPolydisc_subset_and_l2_le_petersson {d k : ℕ} (hk : d + 1 ≤ k)
    {z₀ : Fin d → ℂ} {rad : Fin d → ℝ} (hrad : ∀ i, 0 ≤ rad i)
    (hsum : Real.sqrt (ballNormSq z₀) + Real.sqrt (∑ i : Fin d, rad i ^ 2) < 1) :
    let δ : ℝ := 1 - (Real.sqrt (ballNormSq z₀) + Real.sqrt (∑ i : Fin d, rad i ^ 2)) ^ 2
    0 < δ ∧
      ballPolydisc z₀ rad ⊆ unitaryBall d ∧
      (∀ z ∈ ballPolydisc z₀ rad, δ ≤ 1 - ballNormSq z) ∧
      (∀ {F : Set (Fin d → ℂ)}, MeasurableSet F → ballPolydisc z₀ rad ⊆ F → F ⊆ unitaryBall d →
        ∀ {f : (Fin d → ℂ) → ℂ}, IsPeterssonSquareIntegrable d k F f →
          δ ^ (k - (d + 1)) * ∫ z in ballPolydisc z₀ rad, ‖f z‖ ^ 2 ≤
            peterssonDomainNormSq d k F f) := by
  dsimp only
  set ρmax : ℝ := Real.sqrt (ballNormSq z₀) + Real.sqrt (∑ i : Fin d, rad i ^ 2)
  set δ : ℝ := 1 - ρmax ^ 2
  have hρmax_nn : 0 ≤ ρmax := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hδ_pos : 0 < δ := by nlinarith
  have hbound : ∀ z ∈ ballPolydisc z₀ rad, δ ≤ 1 - ballNormSq z := fun z hz ↦ by
    rw [mem_ballPolydisc_iff] at hz
    have hsum_le : ballNormSq z ≤
        ballNormSq z₀ + 2 * (∑ i : Fin d, ‖z₀ i‖ * rad i) + ∑ i : Fin d, rad i ^ 2 := by
      rw [ballNormSq_def, ballNormSq_def]
      calc ∑ i : Fin d, ‖z i‖ ^ 2
          ≤ ∑ i : Fin d, (‖z₀ i‖ + rad i) ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (by
              have h1 : ‖z i‖ ≤ ‖z₀ i‖ + ‖z i - z₀ i‖ := by
                simpa using norm_add_le (z₀ i) (z i - z₀ i)
              linarith [hz i]) 2
        _ = ∑ i : Fin d, (‖z₀ i‖ ^ 2 + 2 * (‖z₀ i‖ * rad i) + rad i ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs_sqrt : ∑ i : Fin d, ‖z₀ i‖ * rad i ≤
        Real.sqrt (ballNormSq z₀) * Real.sqrt (∑ i : Fin d, rad i ^ 2) := by
      rw [← Real.sqrt_mul (ballNormSq_nonneg z₀), ← Real.sqrt_sq
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hrad i))]
      exact Real.sqrt_le_sqrt (by
        rw [ballNormSq_def]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖z₀ i‖) rad)
    have hsq_eq : ρmax ^ 2 = ballNormSq z₀ +
        2 * (Real.sqrt (ballNormSq z₀) * Real.sqrt (∑ i : Fin d, rad i ^ 2)) +
        ∑ i : Fin d, rad i ^ 2 := by
      dsimp only [ρmax]; rw [add_sq, Real.sq_sqrt (ballNormSq_nonneg z₀),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]; ring
    linarith
  have hsub_ball : ballPolydisc z₀ rad ⊆ unitaryBall d := fun z hz ↦ by
    change ballNormSq z < 1; linarith [hbound z hz]
  refine ⟨hδ_pos, hsub_ball, hbound, fun {F} hF_meas hP_sub hF_sub {f} hf ↦ ?_⟩
  have hP_meas := (isOpen_and_measurableSet_ballPolydisc z₀ rad).2.1
  have hpt : ∀ z ∈ ballPolydisc z₀ rad,
      δ ^ (k - (d + 1)) * ‖f z‖ ^ 2 ≤ peterssonPointNormSq k f z * bergmanInvariantWeight d z := by
    intro z hz
    have h1m_ge := hbound z hz
    have hpow_eq : (1 - ballNormSq z) ^ k * bergmanInvariantWeight d z =
        (1 - ballNormSq z) ^ (k - (d + 1)) :=
      one_sub_ballNormSq_pow_mul_bergmanInvariantWeight hk (hsub_ball hz)
    rw [peterssonPointNormSq_def]
    calc δ ^ (k - (d + 1)) * ‖f z‖ ^ 2
        ≤ (1 - ballNormSq z) ^ (k - (d + 1)) * ‖f z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ_pos.le h1m_ge _) (sq_nonneg _)
      _ = _ := by rw [← hpow_eq]; ring
  have hpet_P := hf.1.mono_set hP_sub
  have hl2_meas := ((hf.2.mono_measure (Measure.restrict_mono hP_sub le_rfl)).norm.pow 2).const_mul
    (δ ^ (k - (d + 1)))
  have hl2_int : IntegrableOn (fun z ↦ δ ^ (k - (d + 1)) * ‖f z‖ ^ 2)
      (ballPolydisc z₀ rad) volume :=
    hpet_P.mono' hl2_meas ((ae_restrict_iff' hP_meas).mpr (Filter.Eventually.of_forall fun z hz ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hδ_pos.le _) (sq_nonneg _))]; exact hpt z hz))
  have hmono1 : δ ^ (k - (d + 1)) * ∫ z in ballPolydisc z₀ rad, ‖f z‖ ^ 2 ≤
      ∫ z in ballPolydisc z₀ rad, peterssonPointNormSq k f z * bergmanInvariantWeight d z := by
    rw [← MeasureTheory.integral_const_mul]; exact setIntegral_mono_on hl2_int hpet_P hP_meas hpt
  exact hmono1.trans (setIntegral_mono_set hf.1
    ((ae_restrict_iff' hF_meas).mpr
      (Filter.Eventually.of_forall fun _ hz ↦ petersson_integrand_nonneg hF_sub f hz))
    (Filter.Eventually.of_forall hP_sub))
private lemma complex_polarCoord_symm_eq_exp (p : ℝ × ℝ) :
    (Complex.polarCoord.symm p : ℂ) = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
private lemma norm_complex_polarCoord_symm {p : ℝ × ℝ} (hp : 0 < p.1) :
    ‖(Complex.polarCoord.symm p : ℂ)‖ = p.1 := by
  rw [complex_polarCoord_symm_eq_exp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]
private lemma integral_ball_zero_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (h : ℂ → E) :
    ∫ z in Metric.ball (0 : ℂ) R, h z =
      ∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • h (Complex.polarCoord.symm p) := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm,
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    ← integral_indicator polarCoord.open_target.measurableSet]
  congr 1; ext p
  change (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator _ p = _
  by_cases hp : p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2 ∈ Set.Ioo (-Real.pi) Real.pi
  · rw [Set.indicator_of_mem hp]
    by_cases hlt : p.1 < R
    · rw [Set.indicator_of_mem (show p ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi from
        ⟨⟨hp.1, hlt⟩, hp.2⟩), Set.indicator_of_mem (show (Complex.polarCoord.symm p : ℂ) ∈
        Metric.ball (0 : ℂ) R by
          rw [Metric.mem_ball, dist_zero_right, norm_complex_polarCoord_symm hp.1]; exact hlt)]
    · rw [Set.indicator_of_notMem (show p ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi from
          fun h' ↦ hlt h'.1.2),
        Set.indicator_of_notMem (show (Complex.polarCoord.symm p : ℂ) ∉ Metric.ball (0 : ℂ) R from
          fun h' ↦ hlt (by
            rw [Metric.mem_ball, dist_zero_right, norm_complex_polarCoord_symm hp.1] at h'
            exact h')),
        smul_zero]
  · rw [Set.indicator_of_notMem hp,
      Set.indicator_of_notMem (show p ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi from
        fun h' ↦ hp ⟨h'.1.1, h'.2⟩)]
private lemma integral_ball_zero_monomial_mul_conj {R : ℝ} (hR : 0 < R) (a b : ℕ) :
    ∫ z in Metric.ball (0 : ℂ) R, z ^ a * starRingEnd ℂ (z ^ b) =
      if a = b then ((Real.pi * R ^ (2 * a + 2) / ((a : ℝ) + 1) : ℝ) : ℂ) else 0 := by
  rw [integral_ball_zero_eq_polar R]
  have hfun : ∀ p ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • ((Complex.polarCoord.symm p : ℂ) ^ a *
          starRingEnd ℂ ((Complex.polarCoord.symm p : ℂ) ^ b)) =
        (((p.1 ^ (a + b + 1) : ℝ) : ℂ)) *
          Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * (p.2 : ℂ)) := fun p _ ↦ by
    rw [complex_polarCoord_symm_eq_exp, mul_pow, mul_pow, map_mul, map_pow, Complex.conj_ofReal,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, map_mul, map_mul,
      Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I, Complex.real_smul]
    have hexp : Complex.exp ((a : ℂ) * ((p.2 : ℂ) * Complex.I)) *
        Complex.exp ((b : ℂ) * ((p.2 : ℂ) * -Complex.I)) =
        Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * (p.2 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = ((p.1 : ℂ) * (p.1 : ℂ) ^ a * (p.1 : ℂ) ^ b) *
            (Complex.exp ((a : ℂ) * ((p.2 : ℂ) * Complex.I)) *
              Complex.exp ((b : ℂ) * ((p.2 : ℂ) * -Complex.I))) := by ring
      _ = _ := by rw [hexp]; push_cast; ring
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hfun,
    Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul
      (f := fun ρ : ℝ ↦ ((ρ ^ (a + b + 1) : ℝ) : ℂ))
      (g := fun θ : ℝ ↦ Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)))]
  have hrad : ∫ ρ in Set.Ioo (0 : ℝ) R, ((ρ ^ (a + b + 1) : ℝ) : ℂ) =
      ((R ^ (a + b + 2) / ((a + b + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
    have h1 : ∫ ρ in Set.Ioo (0 : ℝ) R, (RCLike.ofReal (K := ℂ) (ρ ^ (a + b + 1))) =
        RCLike.ofReal (K := ℂ) (∫ ρ in Set.Ioo (0 : ℝ) R, ρ ^ (a + b + 1)) := integral_ofReal
    change ∫ ρ in Set.Ioo (0 : ℝ) R, RCLike.ofReal (K := ℂ) (ρ ^ (a + b + 1)) = _
    rw [h1, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_pow, zero_pow (by omega), sub_zero]
    change ((_ : ℝ) : ℂ) = _
    rw [show a + b + 1 + 1 = a + b + 2 by omega,
      show ((a + b + 1 : ℕ) : ℝ) + 1 = ((a + b + 2 : ℕ) : ℝ) by push_cast; ring]
    rfl
  have hang : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
      if a = b then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    by_cases hab : a = b
    · subst hab
      simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, ↓reduceIte]; push_cast; ring
    · simp only [hab, ↓reduceIte]
      set c : ℂ := (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I
      have hc : c ≠ 0 := mul_ne_zero
        (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega))) Complex.I_ne_zero
      rw [integral_exp_mul_complex hc]
      have hdiff : c * (Real.pi : ℂ) = c * ((-Real.pi : ℝ) : ℂ) +
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]
  rw [hrad, hang]
  split_ifs with hab
  · subst hab; rw [← Complex.ofReal_mul]; congr 1
    have hden : ((a : ℝ) + 1) ≠ 0 := by positivity
    rw [show ((a + a + 2 : ℕ) : ℝ) = 2 * ((a : ℝ) + 1) by push_cast; ring,
      show a + a + 2 = 2 * a + 2 by omega]; field_simp [hden]
  · simp
/-- Exact polydisc `L^2` weight `∏ i, π * rad i ^ (2 * α i + 2) / (α i + 1)`. -/
@[expose] def polydiscMonomialL2Weight {d : ℕ} (rad : Fin d → ℝ) (α : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, Real.pi * rad i ^ (2 * α i + 2) / ((α i : ℝ) + 1)
/-- Strict positivity `0 < polydiscMonomialL2Weight rad α`. -/
theorem polydiscMonomialL2Weight_pos {d : ℕ} {rad : Fin d → ℝ} (hrad : ∀ i, 0 < rad i)
    (α : Fin d → ℕ) : 0 < polydiscMonomialL2Weight rad α :=
  Finset.prod_pos fun i _ ↦ div_pos (mul_pos Real.pi_pos (pow_pos (hrad i) _)) (by positivity)
/-- **Sharp 1D Holomorphic Cauchy-to-`L^2` `m`-th Iterated Derivative Bound on a Disc**:
`‖iteratedDeriv m f c‖^2 ≤ ((m!)^2 * (m + 1) / (π * R ^ (2 * m + 2))) * ∫ z in ball c R, ‖f z‖^2`.
-/
theorem norm_iteratedDeriv_sq_le_disc_l2 {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (m : ℕ)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    ‖iteratedDeriv m f c‖ ^ 2 ≤
      (((m.factorial : ℝ) ^ 2 * ((m : ℝ) + 1)) / (Real.pi * R ^ (2 * m + 2))) *
        ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
  have hcont_f : ContinuousOn f (Metric.closedBall c R) := hf.continuousOn
  have hcircle_step : ∀ ρ ∈ Set.Ioo (0 : ℝ) R,
      (2 * Real.pi / (m.factorial : ℝ)) * ρ ^ (2 * m + 1) * ‖iteratedDeriv m f c‖ ≤
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          ρ * (ρ ^ m * ‖f (c + Complex.polarCoord.symm (ρ, θ))‖) := fun ρ hρ ↦ by
    have hρ0 : 0 < ρ := hρ.1
    have hlhs_norm : ‖∮ z in C(c, ρ), (1 / (z - c) ^ (m + 1)) • f z‖ =
        (2 * Real.pi / (m.factorial : ℝ)) * ‖iteratedDeriv m f c‖ := by
      rw [(hf.mono (Metric.closedBall_subset_closedBall hρ.2.le))
        |>.circleIntegral_one_div_sub_center_pow_smul hρ0 m, norm_smul, norm_div, norm_mul,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Complex.norm_natCast]
    let gθ : ℝ → ℝ := fun θ ↦ ‖f (c + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
    have hring_int : ‖∮ z in C(c, ρ), (1 / (z - c) ^ (m + 1)) • f z‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ρ⁻¹ ^ m * gθ θ := by
      rw [circleIntegral]
      refine (intervalIntegral.norm_integral_le_integral_norm
        (by linarith [Real.pi_pos])).trans (le_of_eq (intervalIntegral.integral_congr fun θ _ ↦ ?_))
      simp only [circleMap, deriv_circleMap, smul_eq_mul, add_sub_cancel_left, gθ]
      have htn : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [norm_mul, norm_mul, norm_mul, zero_add, htn, Complex.norm_I, mul_one, norm_div, norm_one,
        norm_pow, htn, pow_succ, inv_pow]
      have hρne : ρ ≠ 0 := hρ0.ne'; field_simp [hρne]
    have hgθ_per : Function.Periodic gθ (2 * Real.pi) := fun θ ↦ by
      dsimp only [gθ]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add,
        show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]
    have hper : ∫ θ in (0 : ℝ)..(2 * Real.pi), gθ θ = ∫ θ in (-Real.pi)..Real.pi, gθ θ := by
      have h1 := hgθ_per.intervalIntegral_add_eq 0 (-Real.pi)
      rwa [zero_add, show (-Real.pi) + 2 * Real.pi = Real.pi by ring] at h1
    have hmul := mul_le_mul_of_nonneg_left
      (show (2 * Real.pi / (m.factorial : ℝ)) * ‖iteratedDeriv m f c‖ ≤
          ρ⁻¹ ^ m * ∫ θ in Set.Ioo (-Real.pi) Real.pi, gθ θ by
        rw [← hlhs_norm]; refine hring_int.trans (le_of_eq ?_)
        rw [intervalIntegral.integral_const_mul, hper,
          intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]) (pow_nonneg hρ0.le (2 * m + 1))
    have hrhs_eq : ρ ^ (2 * m + 1) * (ρ⁻¹ ^ m * ∫ θ in Set.Ioo (-Real.pi) Real.pi, gθ θ) =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          ρ * (ρ ^ m * ‖f (c + Complex.polarCoord.symm (ρ, θ))‖) := by
      rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [complex_polarCoord_symm_eq_exp]; dsimp only [gθ]
      rw [show ρ ^ (2 * m + 1) * ρ⁻¹ ^ m = ρ * ρ ^ m by
        rw [inv_pow, show 2 * m + 1 = (m + 1) + m by omega, pow_add, pow_succ', mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero m hρ0.ne'), mul_one], mul_assoc]
    linarith
  have hint_box : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ m * ‖f (c + Complex.polarCoord.symm p)‖))
      (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((continuousOn_fst.mul ((continuousOn_fst.pow m).mul (hcont_f.comp
      (continuousOn_const.add
        ((Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm).continuousOn))
      fun p hp ↦ by
        simp only [Metric.mem_closedBall, dist_eq_norm, Pi.add_apply, Function.comp_apply,
          add_sub_cancel_left]
        change ‖(Complex.polarCoord.symm p : ℂ)‖ ≤ R
        rw [complex_polarCoord_symm_eq_exp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hp.1.1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hp.1.2).norm))
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hint_ineq := setIntegral_mono_on
    ((((continuous_const.mul (continuous_id.pow (2 * m + 1))).mul continuous_const).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
    ((show Integrable (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ m * ‖f (c + Complex.polarCoord.symm p)‖))
      ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)))
      by rw [Measure.prod_restrict]; exact hint_box).integral_prod_left)
    measurableSet_Ioo hcircle_step
  change (∫ ρ in Set.Ioo (0 : ℝ) R,
      (2 * Real.pi / (m.factorial : ℝ)) * ρ ^ (2 * m + 1) * ‖iteratedDeriv m f c‖) ≤
    (∫ ρ in Set.Ioo (0 : ℝ) R, ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      ρ * (ρ ^ m * ‖f (c + Complex.polarCoord.symm (ρ, θ))‖)) at hint_ineq
  have hlhs_val : ∫ ρ in Set.Ioo (0 : ℝ) R,
        (2 * Real.pi / (m.factorial : ℝ)) * ρ ^ (2 * m + 1) * ‖iteratedDeriv m f c‖ =
      (Real.pi * R ^ (2 * m + 2) / (((m : ℝ) + 1) * (m.factorial : ℝ))) *
        ‖iteratedDeriv m f c‖ := by
    rw [show (fun ρ : ℝ ↦ (2 * Real.pi / (m.factorial : ℝ)) * ρ ^ (2 * m + 1) *
        ‖iteratedDeriv m f c‖) =
        fun ρ ↦ ((2 * Real.pi / (m.factorial : ℝ)) * ‖iteratedDeriv m f c‖) * ρ ^ (2 * m + 1) from
      funext fun _ ↦ by ring, MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_pow, zero_pow (by omega), sub_zero]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega,
      show ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * ((m : ℝ) + 1) by push_cast; ring]
    field_simp [hfac, hm1]
  have hrhs_val : (∫ ρ in Set.Ioo (0 : ℝ) R, ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ρ * (ρ ^ m * ‖f (c + Complex.polarCoord.symm (ρ, θ))‖)) =
      ∫ w in Metric.ball (0 : ℂ) R, ‖w‖ ^ m * ‖f (c + w)‖ := by
    rw [← MeasureTheory.setIntegral_prod _ hint_box, ← Measure.volume_eq_prod,
      integral_ball_zero_eq_polar R]
    exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ by
      rw [smul_eq_mul, norm_complex_polarCoord_symm hp.1.1]
  rw [hlhs_val, hrhs_val] at hint_ineq
  have hmaps0 : Set.MapsTo (fun w : ℂ ↦ c + w) (Metric.closedBall 0 R) (Metric.closedBall c R) :=
    fun _ hw ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hu_int : IntegrableOn (fun w : ℂ ↦ (‖w‖ ^ m) ^ 2) (Metric.ball (0 : ℂ) R) volume :=
    (((continuous_norm.pow m).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hv_int : IntegrableOn (fun w : ℂ ↦ ‖f (c + w)‖ ^ 2) (Metric.ball (0 : ℂ) R) volume :=
    (((hcont_f.comp (continuousOn_const.add continuousOn_id) hmaps0).norm).pow 2
      |>.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have huv_int : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ m * ‖f (c + w)‖) (Metric.ball (0 : ℂ) R) volume :=
    (((continuous_norm.pow m).continuousOn.mul
      (hcont_f.comp (continuousOn_const.add continuousOn_id) hmaps0).norm).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hu_val : ∫ w in Metric.ball (0 : ℂ) R, (‖w‖ ^ m) ^ 2 =
      Real.pi * R ^ (2 * m + 2) / ((m : ℝ) + 1) := by
    apply Complex.ofReal_injective; change RCLike.ofReal (K := ℂ) _ = _; rw [← integral_ofReal]
    rw [show (fun w : ℂ ↦ RCLike.ofReal (K := ℂ) ((‖w‖ ^ m) ^ 2)) =
        fun w ↦ w ^ m * starRingEnd ℂ (w ^ m) from funext fun w ↦ by
      change (((‖w‖ ^ m) ^ 2 : ℝ) : ℂ) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, Complex.ofReal_pow,
        Complex.ofReal_pow], integral_ball_zero_monomial_mul_conj hR m m]; simp
  have hcs_real : (∫ w in Metric.ball (0 : ℂ) R, ‖w‖ ^ m * ‖f (c + w)‖) ^ 2 ≤
      (∫ w in Metric.ball (0 : ℂ) R, (‖w‖ ^ m) ^ 2) *
        (∫ w in Metric.ball (0 : ℂ) R, ‖f (c + w)‖ ^ 2) := by
    set A : ℝ := ∫ w in Metric.ball (0 : ℂ) R, (‖w‖ ^ m) ^ 2
    set B : ℝ := ∫ w in Metric.ball (0 : ℂ) R, ‖w‖ ^ m * ‖f (c + w)‖
    set C : ℝ := ∫ w in Metric.ball (0 : ℂ) R, ‖f (c + w)‖ ^ 2
    have hA_pos : 0 < A := by rw [hu_val]; positivity
    have hq : 0 ≤ A * (-B / A) ^ 2 + 2 * B * (-B / A) + C := by
      set t : ℝ := -B / A
      have hnn := setIntegral_nonneg (μ := volume) Metric.isOpen_ball.measurableSet
        fun w (_ : w ∈ Metric.ball (0 : ℂ) R) ↦ sq_nonneg (t * ‖w‖ ^ m + ‖f (c + w)‖)
      simp_rw [show ∀ w : ℂ, (t * ‖w‖ ^ m + ‖f (c + w)‖) ^ 2 =
          (t ^ 2 * (‖w‖ ^ m) ^ 2 + 2 * t * (‖w‖ ^ m * ‖f (c + w)‖)) + ‖f (c + w)‖ ^ 2 from
        fun _ ↦ by ring] at hnn
      have h12 : Integrable (fun w : ℂ ↦ t ^ 2 * (‖w‖ ^ m) ^ 2 + 2 * t * (‖w‖ ^ m * ‖f (c + w)‖))
          (volume.restrict (Metric.ball 0 R)) :=
        (hu_int.const_mul (t ^ 2)).add (huv_int.const_mul (2 * t))
      rw [integral_add h12 hv_int, integral_add (hu_int.const_mul _) (huv_int.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn; linarith
    have hcalc : (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) * A = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    linarith [mul_nonneg hq hA_pos.le]
  have hshift_ball : ∫ w in Metric.ball (0 : ℂ) R, ‖f (c + w)‖ ^ 2 =
      ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet,
      ← MeasureTheory.integral_add_left_eq_self
        (fun z ↦ (Metric.ball c R).indicator (fun z ↦ ‖f z‖ ^ 2) z) c]
    congr 1; ext w
    have hmem : c + w ∈ Metric.ball c R ↔ w ∈ Metric.ball 0 R := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hw : w ∈ Metric.ball 0 R
    · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
  rw [hu_val, hshift_ball] at hcs_real
  have hsq_lhs := (pow_le_pow_left₀ (by positivity) hint_ineq 2).trans hcs_real
  have hden_ne : Real.pi * R ^ (2 * m + 2) ≠ 0 := by positivity
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmul := mul_le_mul_of_nonneg_left hsq_lhs
    (show (0 : ℝ) ≤ ((m.factorial : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) /
      (Real.pi * R ^ (2 * m + 2)) ^ 2 by positivity)
  have hl_s : (((m.factorial : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) / (Real.pi * R ^ (2 * m + 2)) ^ 2) *
      ((Real.pi * R ^ (2 * m + 2) / (((m : ℝ) + 1) * (m.factorial : ℝ))) *
        ‖iteratedDeriv m f c‖) ^ 2 = ‖iteratedDeriv m f c‖ ^ 2 := by
    field_simp [hden_ne, hm1_ne, hfac_ne]
  have hr_s : (((m.factorial : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) / (Real.pi * R ^ (2 * m + 2)) ^ 2) *
      ((Real.pi * R ^ (2 * m + 2) / ((m : ℝ) + 1)) * ∫ z in Metric.ball c R, ‖f z‖ ^ 2) =
      (((m.factorial : ℝ) ^ 2 * ((m : ℝ) + 1)) / (Real.pi * R ^ (2 * m + 2))) *
        ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by field_simp [hden_ne, hm1_ne]
  linarith
/-- **1D Weighted Petersson `L^2`-to-`m`-th-Derivative Cauchy Bound at an Interior CM Point**
on `B_1 ⊂ ℂ`. -/
theorem norm_iteratedDeriv_sq_le_petersson_ball_one {k m : ℕ} (hk : 2 ≤ k)
    {z₀ : Fin 1 → ℂ} {R : ℝ} (hR : 0 < R) (hsum : ‖z₀ 0‖ + R < 1)
    {F : Set (Fin 1 → ℂ)} (hF_meas : MeasurableSet F)
    (hP_sub : ballPolydisc z₀ (fun _ ↦ R) ⊆ F) (hF_sub : F ⊆ unitaryBall 1)
    {f : (Fin 1 → ℂ) → ℂ} (hf_diff : DifferentiableOn ℂ f (unitaryBall 1))
    (hf_int : IsPeterssonSquareIntegrable 1 k F f) :
    ‖iteratedDeriv m (fun w ↦ f (fun _ ↦ w)) (z₀ 0)‖ ^ 2 ≤
      ((((m.factorial : ℝ) ^ 2 * ((m : ℝ) + 1)) / (Real.pi * R ^ (2 * m + 2))) /
        (1 - (‖z₀ 0‖ + R) ^ 2) ^ (k - 2)) *
        peterssonDomainNormSq 1 k F f := by
  have hrad_sum : Real.sqrt (ballNormSq z₀) + Real.sqrt (∑ _ : Fin 1, R ^ 2) = ‖z₀ 0‖ + R := by
    rw [ballNormSq_def, Fin.sum_univ_one, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq hR.le]
  obtain ⟨hδ_pos, _, _, hl2_le⟩ := ballPolydisc_subset_and_l2_le_petersson (d := 1) hk
    (fun _ ↦ hR.le) (by rwa [hrad_sum])
  rw [hrad_sum] at hδ_pos hl2_le
  have hpet := hl2_le hF_meas hP_sub hF_sub hf_int
  have hmaps : Set.MapsTo (fun w : ℂ ↦ (fun _ : Fin 1 ↦ w))
      (Metric.closedBall (z₀ 0) R) (unitaryBall 1) := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    change ballNormSq (fun _ : Fin 1 ↦ w) < 1; rw [ballNormSq_def, Fin.sum_univ_one]
    have h1 : ‖w‖ ≤ ‖z₀ 0‖ + ‖w - z₀ 0‖ := by simpa using norm_add_le (z₀ 0) (w - z₀ 0)
    nlinarith [norm_nonneg w, h1, hw, hsum]
  have hdiff_1d : DifferentiableOn ℂ (fun w : ℂ ↦ f (fun _ : Fin 1 ↦ w))
      (Metric.closedBall (z₀ 0) R) :=
    hf_diff.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn hmaps
  have hcauchy := norm_iteratedDeriv_sq_le_disc_l2 hR m hdiff_1d
  have hvol_eq : ∫ w in Metric.ball (z₀ 0) R, ‖f (fun _ : Fin 1 ↦ w)‖ ^ 2 =
      ∫ z in ballPolydisc z₀ (fun _ ↦ R), ‖f z‖ ^ 2 := by
    let e : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator (isOpen_and_measurableSet_ballPolydisc z₀ (fun _ ↦ R)).2.1,
      ← (MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ).integral_comp e.measurableEmbedding]
    congr 1; ext z
    have hz_eq : (fun _ : Fin 1 ↦ e z) = z := by ext i; rw [Fin.eq_zero i]; rfl
    have hmem : e z ∈ Metric.ball (z₀ 0) R ↔ z ∈ ballPolydisc z₀ (fun _ ↦ R) := by
      simp [e, mem_ballPolydisc_iff, Metric.mem_ball, dist_eq_norm]
    by_cases hz : z ∈ ballPolydisc z₀ (fun _ ↦ R)
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz, hz_eq]
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
  rw [hvol_eq] at hcauchy
  have hδp_pos : 0 < (1 - (‖z₀ 0‖ + R) ^ 2) ^ (k - 2) := pow_pos hδ_pos (k - 2)
  have hl2_bound : ∫ z in ballPolydisc z₀ (fun _ ↦ R), ‖f z‖ ^ 2 ≤
      ((1 - (‖z₀ 0‖ + R) ^ 2) ^ (k - 2))⁻¹ * peterssonDomainNormSq 1 k F f := by
    rw [← inv_mul_cancel_left₀ hδp_pos.ne' (∫ z in ballPolydisc z₀ (fun _ ↦ R), ‖f z‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left hpet (inv_nonneg.mpr hδp_pos.le)
  calc ‖iteratedDeriv m (fun w ↦ f (fun _ ↦ w)) (z₀ 0)‖ ^ 2
      ≤ (((m.factorial : ℝ) ^ 2 * ((m : ℝ) + 1)) / (Real.pi * R ^ (2 * m + 2))) *
          (((1 - (‖z₀ 0‖ + R) ^ 2) ^ (k - 2))⁻¹ * peterssonDomainNormSq 1 k F f) :=
        hcauchy.trans (mul_le_mul_of_nonneg_left hl2_bound (by positivity))
    _ = _ := by field_simp [hδp_pos.ne']

end PolydiscOrthogonalityAndCauchyBounds

/-! ### Section 4: Closed `0`-Binder Concrete Non-Vacuity Witness on `B_1` and `B_2` -/

section ConcreteWitness

private lemma sigMatrix_eq_diag_pip (d : ℕ) :
    sigMatrix d =
      Matrix.diagonal (fun i : Fin (d + 1) ↦ if i = Fin.last d then (-1 : ℂ) else 1) := rfl
private lemma ballProj_apply_pip {d : ℕ} (v : Fin (d + 1) → ℂ) (i : Fin d) :
    ballProj v i = v i.castSucc / v (Fin.last d) := rfl
private def witnessFlipPip : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-1 : ℂ), 0, 0; 0, (-1 : ℂ), 0; 0, 0, 1]
private def witnessBoostPip : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(5 / 3 : ℂ), 0, (4 / 3 : ℂ); 0, 1, 0; (4 / 3 : ℂ), 0, (5 / 3 : ℂ)]
private lemma witnessFlipPip_props :
    IsUnitarySig 2 witnessFlipPip ∧ unitarySigInv 2 witnessFlipPip = witnessFlipPip ∧
      IsUnitarySig 2 witnessBoostPip := by
  have hflip_u : IsUnitarySig 2 witnessFlipPip := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessFlipPip, sigMatrix_eq_diag_pip, Matrix.mul_apply, Fin.sum_univ_three]
  have hflip_sq : witnessFlipPip * witnessFlipPip = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessFlipPip, Matrix.mul_apply, Fin.sum_univ_three]
  have hflip_inv : unitarySigInv 2 witnessFlipPip = witnessFlipPip := by
    calc unitarySigInv 2 witnessFlipPip
        = unitarySigInv 2 witnessFlipPip * (witnessFlipPip * witnessFlipPip) := by
            rw [hflip_sq, Matrix.mul_one]
      _ = (unitarySigInv 2 witnessFlipPip * witnessFlipPip) * witnessFlipPip := by
            rw [Matrix.mul_assoc]
      _ = witnessFlipPip := by
            rw [(unitarySigInv_mul_and_isUnitarySig hflip_u).1, Matrix.one_mul]
  refine ⟨hflip_u, hflip_inv, by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessBoostPip, sigMatrix_eq_diag_pip, Matrix.mul_apply, Fin.sum_univ_three,
        map_ofNat] <;> norm_num⟩
private lemma witnessFlipPip_act (z : Fin 2 → ℂ) :
    unitaryBallAct witnessFlipPip z = -z ∧ unitaryAutomorphyFactor witnessFlipPip z = 1 := by
  have hsn2 : ballLift z 2 = 1 := Fin.snoc_last (α := fun _ ↦ ℂ) (1 : ℂ) z
  have hsn1 : ballLift z 1 = z 1 := Fin.snoc_castSucc (α := fun _ ↦ ℂ) (1 : ℂ) z 1
  have hsn0 : ballLift z 0 = z 0 := Fin.snoc_castSucc (α := fun _ ↦ ℂ) (1 : ℂ) z 0
  refine ⟨by ext i; fin_cases i <;> simp [unitaryBallAct_def, ballProj_apply_pip, witnessFlipPip,
      dotProduct, Fin.sum_univ_three, hsn0, hsn1, hsn2],
    by simp [unitaryAutomorphyFactor_def, witnessFlipPip, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, hsn2]⟩

end ConcreteWitness

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.PeterssonInnerProduct
