module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Function.Monotone
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Radon–Nikodym Frobenius–Perron Operator, Exactness, and Convex Branch Representation

This module defines the canonical Radon–Nikodym Frobenius–Perron operator
`PaperLib.MeasureTheory.frobeniusPerron` on $L^1(\mu)$ for a non-singular
(`QuasiMeasurePreserving`) measurable self-map $\tau : X \to X$ on a finite measure space
$(X, \mathcal{B}, \mu)$, establishes its fundamental operator, functoriality, Koopman duality, and
invariant-density characterizations, defines exactness
(`PaperLib.MeasureTheory.IsFrobeniusPerronExact`) and derives exactness and uniqueness from global
$L^1$-convergence of iterates, and proves the countable monotone convex branch representation on
$[0, 1]$ together with preservation of antitone densities.

## Main definitions

- `PaperLib.MeasureTheory.frobeniusPerron`: canonical Radon–Nikodym Frobenius–Perron operator
  $P_\tau : L^1(\mu) \to L^1(\mu)$.
- `PaperLib.MeasureTheory.IsFrobeniusPerronExact`: tail $\sigma$-algebra triviality (exactness)
  predicate for $(\tau, \mu)$.
- `PaperLib.MeasureTheory.unitRightDeriv`: right-hand derivative
  $\tau'_+(x) := \mathrm{derivWithin}\ \tau\ (x, \infty)\ x$.
- `PaperLib.MeasureTheory.IsCountableConvexBranchMap`: countable pairwise-disjoint monotone convex
  branch map on $[0, 1]$.
- `PaperLib.MeasureTheory.convexBranchInv`, `PaperLib.MeasureTheory.convexBranchSum`: branch
  inverses and branch pullback density sum.

## Main results

- `PaperLib.MeasureTheory.setIntegral_frobeniusPerron`,
  `PaperLib.MeasureTheory.frobeniusPerron_nonneg`, `PaperLib.MeasureTheory.frobeniusPerron_mono`,
  `PaperLib.MeasureTheory.norm_frobeniusPerron_le`,
  `PaperLib.MeasureTheory.opNorm_frobeniusPerron_le_one`,
  `PaperLib.MeasureTheory.integral_frobeniusPerron`, `PaperLib.MeasureTheory.frobeniusPerron_id`,
  `PaperLib.MeasureTheory.frobeniusPerron_comp`, `PaperLib.MeasureTheory.frobeniusPerron_pow`,
  `PaperLib.MeasureTheory.frobeniusPerron_iterate`,
  `PaperLib.MeasureTheory.map_withDensity_ofReal_frobeniusPerron`,
  `PaperLib.MeasureTheory.integral_mul_frobeniusPerron_of_ae_bound`,
  `PaperLib.MeasureTheory.integral_mul_frobeniusPerron`,
  `PaperLib.MeasureTheory.integral_lp_mul_frobeniusPerron`,
  `PaperLib.MeasureTheory.frobeniusPerron_eq_self_iff_measurePreserving`: fundamental properties of
  `PaperLib.MeasureTheory.frobeniusPerron`.
- `PaperLib.MeasureTheory.isFrobeniusPerronExact_def`,
  `PaperLib.MeasureTheory.isFrobeniusPerronExact_iff`,
  `PaperLib.MeasureTheory.eq_of_frobeniusPerron_eq_self_of_forall_tendsto`,
  `PaperLib.MeasureTheory.isFrobeniusPerronExact_of_forall_tendsto_frobeniusPerron`:
  exactness and uniqueness criterion from convergence of $L^1$-iterates.
- `PaperLib.MeasureTheory.unitRightDeriv_def`,
  `PaperLib.ConvexOn.differentiableWithinAt_Ioi_left`,
  `PaperLib.ConvexOn.differentiableWithinAt_Ioi_left_of_le`,
  `PaperLib.ConvexOn.monotoneOn_unitRightDeriv_Ico`,
  `PaperLib.ConvexOn.strictMonoOn_Ico_of_unitRightDeriv_pos`,
  `PaperLib.MeasureTheory.strictMonoOn_of_convexOn_Ico`: right-derivative and strict monotonicity
  results for convex functions on `[a, b)`.
- `PaperLib.MeasureTheory.isCountableConvexBranchMap_iff`,
  `PaperLib.MeasureTheory.aemeasurable_of_countableConvexBranchMap`,
  `PaperLib.MeasureTheory.quasiMeasurePreserving_of_countableConvexBranchMap`,
  `PaperLib.MeasureTheory.frobeniusPerron_eq_ae_convexBranchSum`,
  `PaperLib.MeasureTheory.convexBranchSum_nonneg`,
  `PaperLib.MeasureTheory.summable_convexBranchSum_of_mem_Ioc`,
  `PaperLib.MeasureTheory.antitoneOn_convexBranchSum_Ioc`,
  `PaperLib.MeasureTheory.antitoneOn_convexBranchSum`,
  `PaperLib.MeasureTheory.convexBranchSum_le_tsum`: countable monotone convex branch representation
  on $[0, 1]$ and preservation of non-negative antitone functions.

## References

- A. Lasota and M. C. Mackey, *Chaos, Fractals, and Noise*, 2nd ed., Applied Mathematical
  Sciences 97, Springer-Verlag, New York, 1994, DOI `10.1007/978-1-4612-4286-4`.
- A. Lasota and J. A. Yorke, *Exact dynamical systems and the Frobenius-Perron operator*, Trans.
  Amer. Math. Soc. 273 (1982), no. 1, 375–384, DOI `10.1090/s0002-9947-1982-0664049-x`.
- A. Boyarsky and P. Góra, *Laws of Chaos*, Birkhäuser, Boston, MA, 1997, DOI
  `10.1007/978-1-4612-2024-4`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology
open _root_.MeasureTheory

namespace PaperLib

namespace MeasureTheory

section FrobeniusPerron
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private noncomputable def fpPosMeasure (τ : X → X) (μ : Measure X) (f : X → ℝ) : Measure X :=
  Measure.map τ (μ.withDensity fun x ↦ ENNReal.ofReal (max (f x) 0))

private noncomputable def fpPosDensity (τ : X → X) (μ : Measure X) (f : X → ℝ) : X → ℝ :=
  fun x ↦ ((fpPosMeasure τ μ f).rnDeriv μ x).toReal

omit [IsFiniteMeasure μ] in
private lemma isFiniteMeasure_withDensity_ofReal_max {f : X → ℝ} (hf : Integrable f μ) :
    IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (max (f x) 0)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hf.hasFiniteIntegral
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))

omit [IsFiniteMeasure μ] in
private lemma fpPosMeasure_absolutelyContinuous {τ : X → X}
    (hτ : QuasiMeasurePreserving τ μ μ) (f : X → ℝ) : fpPosMeasure τ μ f ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
  rw [fpPosMeasure, Measure.map_apply_of_aemeasurable
    (hτ.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)) hA]
  exact withDensity_absolutelyContinuous _ _ (hτ.preimage_null hμA)

omit [IsFiniteMeasure μ] in
private lemma integrable_fpPosDensity (τ : X → X) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fpPosDensity τ μ f) μ := by
  have := isFiniteMeasure_withDensity_ofReal_max hf
  have : IsFiniteMeasure (fpPosMeasure τ μ f) := Measure.isFiniteMeasure_map _ _
  exact integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))

private lemma setIntegral_fpPosDensity {τ : X → X} (hτ : QuasiMeasurePreserving τ μ μ)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) {A : Set X} (hA : MeasurableSet A) :
    ∫ x in A, fpPosDensity τ μ f x ∂μ = ∫ x in τ ⁻¹' A, max (f x) 0 ∂μ := by
  have := isFiniteMeasure_withDensity_ofReal_max hf
  have : IsFiniteMeasure (fpPosMeasure τ μ f) := Measure.isFiniteMeasure_map _ _
  dsimp only [fpPosDensity]; rw [Measure.setIntegral_toReal_rnDeriv'
      (fpPosMeasure_absolutelyContinuous hτ f) hA, measureReal_def, fpPosMeasure,
    Measure.map_apply_of_aemeasurable
      (hτ.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)) hA,
    withDensity_apply' _,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ le_max_right (f x) 0)
      (hfm.max measurable_const).aestronglyMeasurable]

private noncomputable def fpL1 (τ : X → X) (f : Lp ℝ 1 μ) : Lp ℝ 1 μ :=
  let hpos : Integrable (fpPosDensity τ μ f) μ :=
    integrable_fpPosDensity τ (L1.integrable_coeFn f)
  let hneg : Integrable (fpPosDensity τ μ (-(f : X → ℝ))) μ :=
    integrable_fpPosDensity τ (L1.integrable_coeFn f).neg
  (hpos.sub hneg).toL1 (fun x ↦ fpPosDensity τ μ f x - fpPosDensity τ μ (-(f : X → ℝ)) x)

private lemma setIntegral_fpL1 {τ : X → X} (hτ : QuasiMeasurePreserving τ μ μ)
    (f : Lp ℝ 1 μ) {A : Set X} (hA : MeasurableSet A) :
    ∫ x in A, (fpL1 τ f : X → ℝ) x ∂μ = ∫ x in τ ⁻¹' A, (f : X → ℝ) x ∂μ := by
  have hf_int : Integrable (f : X → ℝ) μ := L1.integrable_coeFn f
  have hf_meas : Measurable (f : X → ℝ) := L1.measurable_coeFn f
  have hpos : Integrable (fpPosDensity τ μ f) μ := integrable_fpPosDensity τ hf_int
  have hneg : Integrable (fpPosDensity τ μ (-(f : X → ℝ))) μ :=
    integrable_fpPosDensity τ hf_int.neg
  have hcongr : ∫ x in A, (fpL1 τ f : X → ℝ) x ∂μ =
      ∫ x in A, (fpPosDensity τ μ f x - fpPosDensity τ μ (-(f : X → ℝ)) x) ∂μ :=
    setIntegral_congr_ae hA (((hpos.sub hneg).coeFn_toL1).mono fun _ hx _ ↦ hx)
  rw [hcongr, integral_sub hpos.integrableOn hneg.integrableOn,
    setIntegral_fpPosDensity hτ hf_meas hf_int hA,
    setIntegral_fpPosDensity hτ hf_meas.neg hf_int.neg hA]
  change ∫ x in τ ⁻¹' A, ((f : X → ℝ) ⊔ 0) x ∂μ -
      ∫ x in τ ⁻¹' A, (-(f : X → ℝ) ⊔ 0) x ∂μ = _
  rw [← integral_sub (hf_int.sup (integrable_zero _ _ _)).integrableOn
    (hf_int.neg.sup (integrable_zero _ _ _)).integrableOn]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  rcases le_total ((f : X → ℝ) x) 0 with hx | hx <;> simp [hx]

private lemma fpL1_add {τ : X → X} (hτ : QuasiMeasurePreserving τ μ μ) (f g : Lp ℝ 1 μ) :
    fpL1 τ (f + g) = fpL1 τ f + fpL1 τ g := by
  refine Lp.ext (Lp.ae_eq_of_forall_setIntegral_eq _ _ one_ne_zero ENNReal.one_ne_top
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn)
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn) fun A hA _ ↦ ?_)
  rw [setIntegral_fpL1 hτ (f + g) hA, integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g)),
    setIntegral_congr_ae hA ((Lp.coeFn_add (fpL1 τ f) (fpL1 τ g)).mono fun _ hx _ ↦ hx)]
  simp only [Pi.add_apply]
  rw [integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn,
    integral_add (L1.integrable_coeFn _).integrableOn (L1.integrable_coeFn _).integrableOn,
    setIntegral_fpL1 hτ f hA, setIntegral_fpL1 hτ g hA]

private lemma fpL1_smul {τ : X → X} (hτ : QuasiMeasurePreserving τ μ μ) (c : ℝ)
    (f : Lp ℝ 1 μ) :
    fpL1 τ (c • f) = c • fpL1 τ f := by
  refine Lp.ext (Lp.ae_eq_of_forall_setIntegral_eq _ _ one_ne_zero ENNReal.one_ne_top
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn)
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn) fun A hA _ ↦ ?_)
  rw [setIntegral_fpL1 hτ (c • f) hA, integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f)),
    setIntegral_congr_ae hA ((Lp.coeFn_smul c (fpL1 τ f)).mono fun _ hx _ ↦ hx)]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_const_mul, setIntegral_fpL1 hτ f hA]

omit [IsFiniteMeasure μ] in
private lemma l1_norm_eq_integral_abs (u : Lp ℝ 1 μ) :
    ‖u‖ = ∫ x, |(u : X → ℝ) x| ∂μ := by
  simp_rw [← Real.norm_eq_abs]
  rw [L1.norm_def, integral_norm_eq_lintegral_eNorm (L1.aestronglyMeasurable_coeFn u)]

private lemma norm_fpL1_le {τ : X → X} (hτ : QuasiMeasurePreserving τ μ μ) (f : Lp ℝ 1 μ) :
    ‖fpL1 τ f‖ ≤ ‖f‖ := by
  let g := fpL1 τ f; let A : Set X := {x | 0 ≤ (g : X → ℝ) x}
  have hA : MeasurableSet A := measurableSet_le measurable_const (L1.measurable_coeFn g)
  have hτA : NullMeasurableSet (τ ⁻¹' A) μ := hA.nullMeasurableSet.preimage hτ
  have hg_int : Integrable (fun x ↦ |(g : X → ℝ) x|) μ := (L1.integrable_coeFn g).norm
  have hf_int : Integrable (fun x ↦ |(f : X → ℝ) x|) μ := (L1.integrable_coeFn f).norm
  have h_pos : ∫ x in A, |(g : X → ℝ) x| ∂μ = ∫ x in A, (g : X → ℝ) x ∂μ :=
    setIntegral_congr_fun hA fun _ hx ↦ abs_of_nonneg hx
  have h_neg : ∫ x in Aᶜ, |(g : X → ℝ) x| ∂μ = -∫ x in Aᶜ, (g : X → ℝ) x ∂μ :=
    integral_neg (fun x ↦ (g : X → ℝ) x) ▸
      setIntegral_congr_fun hA.compl fun _ hx ↦ abs_of_neg (lt_of_not_ge hx)
  calc ‖g‖ = ∫ x, |(g : X → ℝ) x| ∂μ := l1_norm_eq_integral_abs g
    _ = ∫ x in A, |(g : X → ℝ) x| ∂μ + ∫ x in Aᶜ, |(g : X → ℝ) x| ∂μ :=
      (integral_add_compl hA hg_int).symm
    _ = ∫ x in τ ⁻¹' A, (f : X → ℝ) x ∂μ + ∫ x in τ ⁻¹' Aᶜ, -(f : X → ℝ) x ∂μ := by
      rw [h_pos, h_neg, setIntegral_fpL1 hτ f hA, setIntegral_fpL1 hτ f hA.compl, ← integral_neg]
    _ ≤ ∫ x in τ ⁻¹' A, |(f : X → ℝ) x| ∂μ + ∫ x in τ ⁻¹' Aᶜ, |(f : X → ℝ) x| ∂μ :=
      add_le_add
        (setIntegral_mono (L1.integrable_coeFn f).integrableOn hf_int.integrableOn
          fun _ ↦ le_abs_self _)
        (setIntegral_mono (L1.integrable_coeFn f).neg.integrableOn hf_int.integrableOn
          fun _ ↦ neg_le_abs _)
    _ = ∫ x, |(f : X → ℝ) x| ∂μ := by rw [preimage_compl, integral_add_compl₀ hτA hf_int]
    _ = ‖f‖ := (l1_norm_eq_integral_abs f).symm

/-- The canonical Radon–Nikodym **Frobenius–Perron operator** $P_\tau : L^1(\mu) \to L^1(\mu)$
associated with a quasi-measure-preserving transformation $\tau : X \to X$ on a finite measure
space $(X, \mu)$. For $f \ge 0$, $P_\tau f$ is the Radon–Nikodym derivative of
$\tau_*(f \cdot \mu)$ with respect to $\mu$; for general $f \in L^1(\mu)$, it is defined by
linearity via $P_\tau f := P_\tau(f^+) - P_\tau(f^-)$. -/
noncomputable def frobeniusPerron (τ : X → X) (hτ : QuasiMeasurePreserving τ μ μ) :
    Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fpL1 τ
      map_add' := fpL1_add hτ
      map_smul' := fpL1_smul hτ }
    1
    (fun f ↦ (one_mul ‖f‖).symm ▸ norm_fpL1_le hτ f)

/-- Defining set-integral adjointness of `frobeniusPerron`:
$\int_A P_\tau f \, \mathrm{d}\mu = \int_{\tau^{-1}(A)} f \, \mathrm{d}\mu$ for every measurable
set $A \subseteq X$. -/
theorem setIntegral_frobeniusPerron {τ : X → X} {hτ : QuasiMeasurePreserving τ μ μ}
    (f : Lp ℝ 1 μ) {A : Set X} (hA : MeasurableSet A) :
    ∫ x in A, (frobeniusPerron τ hτ f : X → ℝ) x ∂μ = ∫ x in τ ⁻¹' A, (f : X → ℝ) x ∂μ :=
  setIntegral_fpL1 hτ f hA

/-- Positivity of `frobeniusPerron`: $0 \le f \implies 0 \le P_\tau f$. -/
theorem frobeniusPerron_nonneg {τ : X → X} {hτ : QuasiMeasurePreserving τ μ μ}
    {f : Lp ℝ 1 μ} (hf : 0 ≤ f) : 0 ≤ frobeniusPerron τ hτ f := by
  rw [← Lp.coeFn_nonneg] at hf ⊢
  refine ae_nonneg_of_forall_setIntegral_nonneg (L1.integrable_coeFn _) fun A hA _ ↦ ?_
  rw [setIntegral_frobeniusPerron f hA]
  exact setIntegral_nonneg_of_ae hf

/-- Monotonicity of `frobeniusPerron`: $f \le g \implies P_\tau f \le P_\tau g$. -/
theorem frobeniusPerron_mono {τ : X → X} {hτ : QuasiMeasurePreserving τ μ μ}
    {f g : Lp ℝ 1 μ} (hfg : f ≤ g) : frobeniusPerron τ hτ f ≤ frobeniusPerron τ hτ g := by
  rw [← sub_nonneg, ← map_sub]
  exact frobeniusPerron_nonneg (sub_nonneg.mpr hfg)

/-- $L^1$-contraction property of `frobeniusPerron`: $\|P_\tau f\|_1 \le \|f\|_1$. -/
theorem norm_frobeniusPerron_le {τ : X → X} {hτ : QuasiMeasurePreserving τ μ μ}
    (f : Lp ℝ 1 μ) : ‖frobeniusPerron τ hτ f‖ ≤ ‖f‖ :=
  norm_fpL1_le hτ f

/-- Operator norm bound $\|P_\tau\| \le 1$ on $L^1(\mu)$. -/
theorem opNorm_frobeniusPerron_le_one (τ : X → X) (hτ : QuasiMeasurePreserving τ μ μ) :
    ‖frobeniusPerron τ hτ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Integral preservation of `frobeniusPerron`:
$\int P_\tau f \, \mathrm{d}\mu = \int f \, \mathrm{d}\mu$. -/
theorem integral_frobeniusPerron {τ : X → X} {hτ : QuasiMeasurePreserving τ μ μ}
    (f : Lp ℝ 1 μ) :
    ∫ x, (frobeniusPerron τ hτ f : X → ℝ) x ∂μ = ∫ x, (f : X → ℝ) x ∂μ := by
  rw [← setIntegral_univ, setIntegral_frobeniusPerron f MeasurableSet.univ, preimage_univ,
    setIntegral_univ]

/-- The Frobenius–Perron operator of the identity map is the identity operator on $L^1(\mu)$. -/
@[simp]
theorem frobeniusPerron_id :
    frobeniusPerron id (QuasiMeasurePreserving.id μ) = ContinuousLinearMap.id ℝ (Lp ℝ 1 μ) := by
  ext1 f
  refine Lp.ext (Lp.ae_eq_of_forall_setIntegral_eq _ _ one_ne_zero ENNReal.one_ne_top
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn)
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn) fun A hA _ ↦ ?_)
  rw [ContinuousLinearMap.id_apply, setIntegral_frobeniusPerron f hA, preimage_id]

/-- Functoriality of `frobeniusPerron`: $P_{\tau_1 \circ \tau_2} = P_{\tau_1} \circ P_{\tau_2}$. -/
theorem frobeniusPerron_comp {τ₁ τ₂ : X → X} (hτ₁ : QuasiMeasurePreserving τ₁ μ μ)
    (hτ₂ : QuasiMeasurePreserving τ₂ μ μ) :
    frobeniusPerron (τ₁ ∘ τ₂) (hτ₁.comp hτ₂) =
      (frobeniusPerron τ₁ hτ₁).comp (frobeniusPerron τ₂ hτ₂) := by
  ext1 f
  refine Lp.ext (Lp.ae_eq_of_forall_setIntegral_eq _ _ one_ne_zero ENNReal.one_ne_top
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn)
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn) fun A hA _ ↦ ?_)
  have hB : toMeasurable μ (τ₁ ⁻¹' A) =ᵐ[μ] τ₁ ⁻¹' A :=
    (hA.nullMeasurableSet.preimage hτ₁).toMeasurable_ae_eq
  simp only [ContinuousLinearMap.comp_apply]
  rw [setIntegral_frobeniusPerron f hA, setIntegral_frobeniusPerron _ hA,
    ← setIntegral_congr_set hB, setIntegral_frobeniusPerron f (measurableSet_toMeasurable μ _),
    setIntegral_congr_set (hτ₂.preimage_ae_eq hB), preimage_comp]

private lemma frobeniusPerron_congr_map {τ₁ τ₂ : X → X} (h₁ : QuasiMeasurePreserving τ₁ μ μ)
    (h₂ : QuasiMeasurePreserving τ₂ μ μ) (heq : τ₁ = τ₂) :
    frobeniusPerron τ₁ h₁ = frobeniusPerron τ₂ h₂ := by subst heq; rfl

/-- Power formula for iterates: $P_{\tau^n} = P_\tau^n$ in `Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ`. -/
theorem frobeniusPerron_pow {τ : X → X} (hτ : QuasiMeasurePreserving τ μ μ) (n : ℕ) :
    frobeniusPerron (τ^[n]) (hτ.iterate n) = (frobeniusPerron τ hτ) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (frobeniusPerron_congr_map _ (QuasiMeasurePreserving.id μ) rfl).trans frobeniusPerron_id
  | succ n ih =>
    rw [pow_succ', ← ih]
    exact (frobeniusPerron_congr_map _ (hτ.comp (hτ.iterate n))
      (Function.iterate_succ' τ n)).trans (frobeniusPerron_comp hτ (hτ.iterate n))

/-- Iterate identity $P_{\tau^n} f = P_\tau^{[n]} f$ on $L^1(\mu)$. -/
theorem frobeniusPerron_iterate {τ : X → X} (hτ : QuasiMeasurePreserving τ μ μ) (n : ℕ)
    (f : Lp ℝ 1 μ) :
    frobeniusPerron (τ^[n]) (hτ.iterate n) f = (frobeniusPerron τ hτ)^[n] f := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun
        ((frobeniusPerron_congr_map _ (QuasiMeasurePreserving.id μ) rfl).trans frobeniusPerron_id) f
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact DFunLike.congr_fun ((frobeniusPerron_congr_map _ (hτ.comp (hτ.iterate n))
      (Function.iterate_succ' τ n)).trans (frobeniusPerron_comp hτ (hτ.iterate n))) f

private lemma withDensity_ofReal_apply_eq {f : Lp ℝ 1 μ} (hf : 0 ≤ f) (A : Set X) :
    (μ.withDensity fun x ↦ ENNReal.ofReal ((f : X → ℝ) x)) A =
      ENNReal.ofReal (∫ x in A, (f : X → ℝ) x ∂μ) := by
  rw [withDensity_apply' _,
    ← ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn f).integrableOn
      (ae_restrict_of_ae ((Lp.coeFn_nonneg f).mpr hf))]

/-- For $0 \le f$ in $L^1(\mu)$, pushing forward $f \cdot \mu$ along $\tau$ yields
$(P_\tau f) \cdot \mu$. -/
theorem map_withDensity_ofReal_frobeniusPerron {τ : X → X}
    {hτ : QuasiMeasurePreserving τ μ μ} {f : Lp ℝ 1 μ} (hf : 0 ≤ f) :
    Measure.map τ (μ.withDensity fun x ↦ ENNReal.ofReal ((f : X → ℝ) x)) =
      μ.withDensity fun x ↦ ENNReal.ofReal ((frobeniusPerron τ hτ f : X → ℝ) x) := by
  ext A hA
  rw [Measure.map_apply_of_aemeasurable
      (hτ.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)) hA,
    withDensity_ofReal_apply_eq hf (τ ⁻¹' A),
    withDensity_ofReal_apply_eq (frobeniusPerron_nonneg hf) A, setIntegral_frobeniusPerron f hA]

omit [IsFiniteMeasure μ] in
private lemma integral_withDensity_ofReal_Lp {f : Lp ℝ 1 μ} (hf : 0 ≤ f) (g : X → ℝ) :
    ∫ x, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal ((f : X → ℝ) x)) =
      ∫ x, g x * (f : X → ℝ) x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (L1.measurable_coeFn f).ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (((Lp.coeFn_nonneg f).mpr hf).mono fun x hx ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

private lemma integral_mul_frobeniusPerron_of_nonneg {τ : X → X}
    {hτ : QuasiMeasurePreserving τ μ μ} {f : Lp ℝ 1 μ} (hf : 0 ≤ f) {g : X → ℝ}
    (hgm : AEStronglyMeasurable g μ) :
    ∫ x, g x * (frobeniusPerron τ hτ f : X → ℝ) x ∂μ =
      ∫ x, g (τ x) * (f : X → ℝ) x ∂μ := by
  have h_eq := map_withDensity_ofReal_frobeniusPerron (hτ := hτ) hf
  rw [← integral_withDensity_ofReal_Lp (frobeniusPerron_nonneg hf),
    ← integral_withDensity_ofReal_Lp hf, ← h_eq]
  exact integral_map (hτ.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _))
    (hgm.mono_ac (h_eq ▸ withDensity_absolutelyContinuous _ _))

/-- General Koopman duality for `AEStronglyMeasurable` essentially bounded observables. -/
theorem integral_mul_frobeniusPerron_of_ae_bound {τ : X → X}
    {hτ : QuasiMeasurePreserving τ μ μ} (f : Lp ℝ 1 μ) {g : X → ℝ}
    (hgm : AEStronglyMeasurable g μ) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂μ, |g x| ≤ M) :
    ∫ x, g x * (frobeniusPerron τ hτ f : X → ℝ) x ∂μ =
      ∫ x, g (τ x) * (f : X → ℝ) x ∂μ := by
  let fpos : Lp ℝ 1 μ := f ⊔ 0
  let fneg : Lp ℝ 1 μ := (-f) ⊔ 0
  have hf_eq : f = fpos - fneg := Lp.ext (by
    filter_upwards [Lp.coeFn_sub fpos fneg, Lp.coeFn_sup f 0, Lp.coeFn_sup (-f) 0,
      Lp.coeFn_zero ℝ 1 μ, Lp.coeFn_neg f] with x hx hsup1 hsup2 h0 hn
    rw [hx, Pi.sub_apply, hsup1, hsup2, Pi.sup_apply, Pi.sup_apply, h0, hn, Pi.zero_apply,
      Pi.neg_apply]
    rcases le_total ((f : X → ℝ) x) 0 with h | h <;> simp [h])
  obtain ⟨M, hM⟩ := hbdd
  have hM' : ∀ᵐ x ∂μ, ‖g x‖ ≤ M := by simpa only [Real.norm_eq_abs] using hM
  have hM_comp : ∀ᵐ x ∂μ, ‖g (τ x)‖ ≤ M := hτ.ae hM'
  have hgm_comp : AEStronglyMeasurable (g ∘ τ) μ := hgm.comp_quasiMeasurePreserving hτ
  have h_lhs_eq : ∫ x, g x * (frobeniusPerron τ hτ f : X → ℝ) x ∂μ =
      ∫ x, g x * (frobeniusPerron τ hτ fpos : X → ℝ) x ∂μ -
        ∫ x, g x * (frobeniusPerron τ hτ fneg : X → ℝ) x ∂μ := by
    rw [← integral_sub (Integrable.bdd_mul (L1.integrable_coeFn _) hgm hM')
      (Integrable.bdd_mul (L1.integrable_coeFn _) hgm hM'), hf_eq, map_sub]
    refine integral_congr_ae
      ((Lp.coeFn_sub (frobeniusPerron τ hτ fpos) (frobeniusPerron τ hτ fneg)).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Pi.sub_apply, mul_sub]
  have h_rhs_eq : ∫ x, g (τ x) * (f : X → ℝ) x ∂μ =
      ∫ x, g (τ x) * (fpos : X → ℝ) x ∂μ - ∫ x, g (τ x) * (fneg : X → ℝ) x ∂μ := by
    have hp2 : Integrable (fun x ↦ g (τ x) * (fpos : X → ℝ) x) μ :=
      Integrable.bdd_mul (L1.integrable_coeFn _) hgm_comp hM_comp
    have hn2 : Integrable (fun x ↦ g (τ x) * (fneg : X → ℝ) x) μ :=
      Integrable.bdd_mul (L1.integrable_coeFn _) hgm_comp hM_comp
    rw [← integral_sub hp2 hn2, hf_eq]
    refine integral_congr_ae ((Lp.coeFn_sub fpos fneg).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Pi.sub_apply, mul_sub]
  rw [h_lhs_eq, h_rhs_eq,
    integral_mul_frobeniusPerron_of_nonneg (le_sup_right : 0 ≤ fpos) hgm,
    integral_mul_frobeniusPerron_of_nonneg (le_sup_right : 0 ≤ fneg) hgm]

/-- **Koopman duality** for bounded measurable observables:
$\int g \, P_\tau f \, \mathrm{d}\mu = \int (g \circ \tau) f \, \mathrm{d}\mu$. -/
theorem integral_mul_frobeniusPerron {τ : X → X} {hτ : QuasiMeasurePreserving τ μ μ}
    (f : Lp ℝ 1 μ) {g : X → ℝ} (hg : Measurable g) (hbdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    ∫ x, g x * (frobeniusPerron τ hτ f : X → ℝ) x ∂μ =
      ∫ x, g (τ x) * (f : X → ℝ) x ∂μ :=
  integral_mul_frobeniusPerron_of_ae_bound f hg.aestronglyMeasurable
    (hbdd.imp fun _ hM ↦ Eventually.of_forall hM)

/-- **Koopman duality** for $L^\infty(\mu)$ observables:
$\int g \, P_\tau f \, \mathrm{d}\mu = \int (g \circ \tau) f \, \mathrm{d}\mu$ for all
$f \in L^1(\mu)$ and $g \in L^\infty(\mu)$. -/
theorem integral_lp_mul_frobeniusPerron {τ : X → X} {hτ : QuasiMeasurePreserving τ μ μ}
    (f : Lp ℝ 1 μ) (g : Lp ℝ ∞ μ) :
    ∫ x, (g : X → ℝ) x * (frobeniusPerron τ hτ f : X → ℝ) x ∂μ =
      ∫ x, (g : X → ℝ) (τ x) * (f : X → ℝ) x ∂μ := by
  refine integral_mul_frobeniusPerron_of_ae_bound f (Lp.aestronglyMeasurable g) ⟨‖g‖, ?_⟩
  have hle : ∀ᵐ x ∂μ, ‖(g : X → ℝ) x‖ₑ ≤ ‖g‖ₑ := by
    rw [_root_.MeasureTheory.Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
    exact ae_le_eLpNormEssSup
  filter_upwards [hle] with x hx
  have hx' : ENNReal.ofReal |(g : X → ℝ) x| ≤ ENNReal.ofReal ‖g‖ := by
    simpa [Real.eNorm_eq_ofReal_abs, ofReal_norm] using hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg g)).mp hx'

/-- **Invariant density characterization**: for $f \in L^1(\mu)$ with $0 \le f$, $P_\tau f = f$
if and only if $\tau$ preserves the measure $f \cdot \mu$. -/
theorem frobeniusPerron_eq_self_iff_measurePreserving {τ : X → X}
    {hτ : QuasiMeasurePreserving τ μ μ} {f : Lp ℝ 1 μ} (hf : 0 ≤ f)
    (hτm : Measurable τ := by first | measurability | fun_prop) :
    frobeniusPerron τ hτ f = f ↔
      MeasurePreserving τ (μ.withDensity fun x ↦ ENNReal.ofReal ((f : X → ℝ) x))
        (μ.withDensity fun x ↦ ENNReal.ofReal ((f : X → ℝ) x)) := by
  refine ⟨fun hfp ↦ ⟨hτm, by
      rw [map_withDensity_ofReal_frobeniusPerron (hτ := hτ) hf, hfp]⟩, fun hmp ↦ ?_⟩
  refine Lp.ext (Lp.ae_eq_of_forall_setIntegral_eq _ _ one_ne_zero ENNReal.one_ne_top
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn)
    (fun _ _ _ ↦ (L1.integrable_coeFn _).integrableOn) fun A hA _ ↦ ?_)
  have hf_nn : 0 ≤ᵐ[μ] (f : X → ℝ) := (Lp.coeFn_nonneg f).mpr hf
  rw [setIntegral_frobeniusPerron f hA,
    ← ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae hf_nn),
    ← withDensity_ofReal_apply_eq hf (τ ⁻¹' A), ← Measure.map_apply hτm hA,
    hmp.map_eq, withDensity_ofReal_apply_eq hf A,
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae hf_nn)]

end FrobeniusPerron

section Exactness

variable {X : Type*} [MeasurableSpace X]

/-- A measurable transformation $\tau : X \to X$ is **exact** with respect to a measure $\mu$
if its tail $\sigma$-algebra is $\mu$-trivial: every measurable set $A$ admitting measurable sets
$B_n$ with $A = \tau^{-n}(B_n)$ ($\mu$-a.e.) for all $n \in \mathbb{N}$ satisfies
$\mu(A) = 0$ or $\mu(A^c) = 0$. -/
@[expose]
def IsFrobeniusPerronExact (τ : X → X) (μ : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    (∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ A =ᵐ[μ] τ^[n] ⁻¹' B) →
    μ A = 0 ∨ μ Aᶜ = 0

/-- Definitional equality unfolding `PaperLib.MeasureTheory.IsFrobeniusPerronExact`. -/
lemma isFrobeniusPerronExact_def (τ : X → X) (μ : Measure X) :
    IsFrobeniusPerronExact τ μ = (∀ A : Set X, MeasurableSet A →
      (∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ A =ᵐ[μ] τ^[n] ⁻¹' B) → μ A = 0 ∨ μ Aᶜ = 0) :=
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsFrobeniusPerronExact`. -/
@[grind =]
lemma isFrobeniusPerronExact_iff {τ : X → X} {μ : Measure X} :
    IsFrobeniusPerronExact τ μ ↔ ∀ A : Set X, MeasurableSet A →
      (∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ A =ᵐ[μ] τ^[n] ⁻¹' B) → μ A = 0 ∨ μ Aᶜ = 0 :=
  Iff.rfl

variable {μ : Measure X} [IsFiniteMeasure μ]

/-- Uniqueness of invariant probability densities under global $L^1$-convergence of
`frobeniusPerron` iterates. -/
theorem eq_of_frobeniusPerron_eq_self_of_forall_tendsto {τ : X → X}
    {hτ : QuasiMeasurePreserving τ μ μ} {fStar : Lp ℝ 1 μ}
    (htend : ∀ g : Lp ℝ 1 μ, 0 ≤ g → ∫ x, (g : X → ℝ) x ∂μ = 1 →
      Tendsto (fun n ↦ (frobeniusPerron τ hτ)^[n] g) atTop (𝓝 fStar))
    {g : Lp ℝ 1 μ} (hg0 : 0 ≤ g) (hg1 : ∫ x, (g : X → ℝ) x ∂μ = 1)
    (hfix : frobeniusPerron τ hτ g = g) :
    g = fStar := by
  have hconst : ∀ n : ℕ, (frobeniusPerron τ hτ)^[n] g = g := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
  simpa [hconst] using htend g hg0 hg1

omit [IsFiniteMeasure μ] in
private lemma indicator_ae_eq_of_ae_eq_withDensity {f : Lp ℝ 1 μ} (hf : 0 ≤ f)
    {A S : Set X} (hAS : A =ᵐ[μ.withDensity fun x ↦ ENNReal.ofReal ((f : X → ℝ) x)] S) :
    A.indicator (f : X → ℝ) =ᵐ[μ] S.indicator (f : X → ℝ) := by
  have hf_nn : 0 ≤ᵐ[μ] (f : X → ℝ) := (Lp.coeFn_nonneg f).mpr hf
  have hmeas : Measurable fun x ↦ ENNReal.ofReal ((f : X → ℝ) x) :=
    (L1.measurable_coeFn f).ennreal_ofReal
  have h_ae : ∀ᵐ x ∂μ, ENNReal.ofReal ((f : X → ℝ) x) ≠ 0 → (x ∈ A ↔ x ∈ S) := by
    rw [← ae_withDensity_iff hmeas]
    filter_upwards [hAS] with x hx using hx
  filter_upwards [hf_nn, h_ae] with x hfx hx
  by_cases h0 : (f : X → ℝ) x = 0
  · by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ S <;> simp [hxA, hxS, h0]
  · have hpos : ENNReal.ofReal ((f : X → ℝ) x) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne hfx (Ne.symm h0))
    by_cases hxA : x ∈ A
    · have hxS : x ∈ S := (hx hpos).mp hxA; simp [hxA, hxS]
    · have hxS : x ∉ S := fun h ↦ hxA ((hx hpos).mpr h); simp [hxA, hxS]

private lemma exactness_setIntegral_match {τ : X → X} {hτ : QuasiMeasurePreserving τ μ μ}
    {fStar : Lp ℝ 1 μ} {S T : Set X} {c : ℝ} {g : Lp ℝ 1 μ} (n : ℕ)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hc : c * ∫ x in S, (fStar : X → ℝ) x ∂μ = 1)
    (hg_ae : (g : X → ℝ) =ᵐ[μ] c • S.indicator (fStar : X → ℝ)) :
    (S.indicator (fStar : X → ℝ) =ᵐ[μ] (τ^[n] ⁻¹' T).indicator (fStar : X → ℝ) →
      ∫ x in T, ((frobeniusPerron τ hτ)^[n] g : X → ℝ) x ∂μ = 1) ∧
    (S.indicator (fStar : X → ℝ) =ᵐ[μ] (τ^[n] ⁻¹' Tᶜ).indicator (fStar : X → ℝ) →
      ∫ x in T, ((frobeniusPerron τ hτ)^[n] g : X → ℝ) x ∂μ = 0) := by
  have hmST : NullMeasurableSet (τ^[n] ⁻¹' T) μ := hT.nullMeasurableSet.preimage (hτ.iterate n)
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · rw [← frobeniusPerron_iterate hτ n g, setIntegral_frobeniusPerron g hT,
      integral_congr_ae (ae_restrict_of_ae hg_ae)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [integral_congr_ae (ae_restrict_of_ae hi), ← integral_indicator₀ hmST,
      indicator_indicator, Set.inter_self, ← integral_congr_ae hi, integral_indicator hS, hc]
  · rw [← frobeniusPerron_iterate hτ n g, setIntegral_frobeniusPerron g hT,
      integral_congr_ae (ae_restrict_of_ae hg_ae)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [integral_congr_ae (ae_restrict_of_ae hi), ← integral_indicator₀ hmST,
      indicator_indicator, preimage_compl, Set.inter_compl_self, indicator_empty, integral_zero,
      mul_zero]

/-- **Exactness from $L^1$-stability**: if every probability density $g \in L^1(\mu)$ satisfies
$P_\tau^{[n]} g \to f^*$ in $L^1(\mu)$, then $(\tau, f^* \cdot \mu)$ is exact. -/
theorem isFrobeniusPerronExact_of_forall_tendsto_frobeniusPerron {τ : X → X}
    {hτ : QuasiMeasurePreserving τ μ μ} {fStar : Lp ℝ 1 μ} (hfStar0 : 0 ≤ fStar)
    (hfStar1 : ∫ x, (fStar : X → ℝ) x ∂μ = 1)
    (htend : ∀ g : Lp ℝ 1 μ, 0 ≤ g → ∫ x, (g : X → ℝ) x ∂μ = 1 →
      Tendsto (fun n ↦ (frobeniusPerron τ hτ)^[n] g) atTop (𝓝 fStar)) :
    IsFrobeniusPerronExact τ (μ.withDensity fun x ↦ ENNReal.ofReal ((fStar : X → ℝ) x)) := by
  let ν := μ.withDensity fun x ↦ ENNReal.ofReal ((fStar : X → ℝ) x)
  have hfStar_nn : 0 ≤ᵐ[μ] (fStar : X → ℝ) := (Lp.coeFn_nonneg fStar).mpr hfStar0
  have hν_univ : ν Set.univ = 1 := by
    rw [withDensity_ofReal_apply_eq hfStar0 Set.univ, setIntegral_univ, hfStar1,
      ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  intro A hA htail; by_contra hnot; push Not at hnot
  have hνA_pos : 0 < ν.real A := ENNReal.toReal_pos hnot.1 (measure_ne_top ν A)
  have hνAc_pos : 0 < ν.real Aᶜ := ENNReal.toReal_pos hnot.2 (measure_ne_top ν Aᶜ)
  let c₁ : ℝ := (ν.real A)⁻¹; let c₂ : ℝ := (ν.real Aᶜ)⁻¹
  have hf₁_int : Integrable (c₁ • A.indicator (fStar : X → ℝ)) μ :=
    ((L1.integrable_coeFn fStar).indicator hA).smul c₁
  have hf₂_int : Integrable (c₂ • Aᶜ.indicator (fStar : X → ℝ)) μ :=
    ((L1.integrable_coeFn fStar).indicator hA.compl).smul c₂
  let g₁ : Lp ℝ 1 μ := hf₁_int.toL1 (c₁ • A.indicator (fStar : X → ℝ))
  let g₂ : Lp ℝ 1 μ := hf₂_int.toL1 (c₂ • Aᶜ.indicator (fStar : X → ℝ))
  have h_nn_of : ∀ {c : ℝ} {S : Set X} (_hc : 0 ≤ c)
      (hi : Integrable (c • S.indicator (fStar : X → ℝ)) μ),
      0 ≤ hi.toL1 (c • S.indicator (fStar : X → ℝ)) := fun hc hi ↦
    (Lp.coeFn_nonneg _).mp ((hi.coeFn_toL1.and hfStar_nn).mono fun _ ⟨hx, hfx⟩ ↦
      hx ▸ smul_nonneg hc (Set.indicator_nonneg (fun _ _ ↦ hfx) _))
  have hg₁_nn : 0 ≤ g₁ := h_nn_of (inv_pos.mpr hνA_pos).le hf₁_int
  have hg₂_nn : 0 ≤ g₂ := h_nn_of (inv_pos.mpr hνAc_pos).le hf₂_int
  have hν_real_eq : ∀ {S : Set X}, MeasurableSet S →
      ν.real S = ∫ x in S, (fStar : X → ℝ) x ∂μ := fun {S} _ ↦ by
    rw [measureReal_def, withDensity_ofReal_apply_eq hfStar0 S,
      ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae hfStar_nn)]
  have hg₁_c : c₁ * ∫ x in A, (fStar : X → ℝ) x ∂μ = 1 :=
    hν_real_eq hA ▸ inv_mul_cancel₀ hνA_pos.ne'
  have hg₂_c : c₂ * ∫ x in Aᶜ, (fStar : X → ℝ) x ∂μ = 1 :=
    hν_real_eq hA.compl ▸ inv_mul_cancel₀ hνAc_pos.ne'
  have hg_int1_of : ∀ {c : ℝ} {S : Set X} (_hS : MeasurableSet S)
      (hi : Integrable (c • S.indicator (fStar : X → ℝ)) μ),
      c * ∫ x in S, (fStar : X → ℝ) x ∂μ = 1 →
      ∫ x, (hi.toL1 (c • S.indicator (fStar : X → ℝ)) : X → ℝ) x ∂μ = 1 := by
    intro c S hS hi hc
    rw [integral_congr_ae hi.coeFn_toL1]
    simpa [Pi.smul_apply, smul_eq_mul, integral_const_mul, integral_indicator hS] using hc
  have hg₁_int1 : ∫ x, (g₁ : X → ℝ) x ∂μ = 1 := hg_int1_of hA hf₁_int hg₁_c
  have hg₂_int1 : ∫ x, (g₂ : X → ℝ) x ∂μ = 1 := hg_int1_of hA.compl hf₂_int hg₂_c
  have h_norm_ge :
      ∀ n : ℕ, 2 ≤ ‖(frobeniusPerron τ hτ)^[n] g₁ - (frobeniusPerron τ hτ)^[n] g₂‖ := by
    intro n
    obtain ⟨B, hB, hAB⟩ := htail n
    have h_ind₁ : A.indicator (fStar : X → ℝ) =ᵐ[μ] (τ^[n] ⁻¹' B).indicator (fStar : X → ℝ) :=
      indicator_ae_eq_of_ae_eq_withDensity hfStar0 hAB
    have h_ind₂ :
        Aᶜ.indicator (fStar : X → ℝ) =ᵐ[μ] (τ^[n] ⁻¹' Bᶜ).indicator (fStar : X → ℝ) := by
      simpa only [preimage_compl] using indicator_ae_eq_of_ae_eq_withDensity hfStar0 hAB.compl
    let u₁ := (frobeniusPerron τ hτ)^[n] g₁
    let u₂ := (frobeniusPerron τ hτ)^[n] g₂
    have h_u₁B : ∫ x in B, (u₁ : X → ℝ) x ∂μ = 1 :=
      (exactness_setIntegral_match n hA hB hg₁_c hf₁_int.coeFn_toL1).1 h_ind₁
    have h_u₁Bc : ∫ x in Bᶜ, (u₁ : X → ℝ) x ∂μ = 0 :=
      (exactness_setIntegral_match n hA hB.compl hg₁_c hf₁_int.coeFn_toL1).2
        (by simpa only [compl_compl] using h_ind₁)
    have h_u₂B : ∫ x in B, (u₂ : X → ℝ) x ∂μ = 0 :=
      (exactness_setIntegral_match n hA.compl hB hg₂_c hf₂_int.coeFn_toL1).2 h_ind₂
    have h_u₂Bc : ∫ x in Bᶜ, (u₂ : X → ℝ) x ∂μ = 1 :=
      (exactness_setIntegral_match n hA.compl hB.compl hg₂_c hf₂_int.coeFn_toL1).1 h_ind₂
    have h_norm : ‖u₁ - u₂‖ = ∫ x, |(u₁ : X → ℝ) x - (u₂ : X → ℝ) x| ∂μ := by
      rw [l1_norm_eq_integral_abs]
      refine integral_congr_ae ((Lp.coeFn_sub u₁ u₂).mono fun x hx ↦ ?_)
      change |((u₁ - u₂ : Lp ℝ 1 μ) : X → ℝ) x| = |(u₁ : X → ℝ) x - (u₂ : X → ℝ) x|
      rw [hx, Pi.sub_apply]
    have h_abs_int : Integrable (fun x ↦ |(u₁ : X → ℝ) x - (u₂ : X → ℝ) x|) μ :=
      ((L1.integrable_coeFn u₁).sub (L1.integrable_coeFn u₂)).norm
    have hB_le : 1 ≤ ∫ x in B, |(u₁ : X → ℝ) x - (u₂ : X → ℝ) x| ∂μ :=
      (by rw [integral_sub (L1.integrable_coeFn u₁).integrableOn
          (L1.integrable_coeFn u₂).integrableOn, h_u₁B, h_u₂B, sub_zero] :
          (1 : ℝ) = ∫ x in B, ((u₁ : X → ℝ) x - (u₂ : X → ℝ) x) ∂μ) ▸
        setIntegral_mono_on ((L1.integrable_coeFn u₁).sub
          (L1.integrable_coeFn u₂)).integrableOn h_abs_int.integrableOn hB fun _ _ ↦ le_abs_self _
    have hBc_le : 1 ≤ ∫ x in Bᶜ, |(u₁ : X → ℝ) x - (u₂ : X → ℝ) x| ∂μ :=
      (by rw [integral_sub (L1.integrable_coeFn u₂).integrableOn
          (L1.integrable_coeFn u₁).integrableOn, h_u₂Bc, h_u₁Bc, sub_zero] :
          (1 : ℝ) = ∫ x in Bᶜ, ((u₂ : X → ℝ) x - (u₁ : X → ℝ) x) ∂μ) ▸
        setIntegral_mono_on ((L1.integrable_coeFn u₂).sub
          (L1.integrable_coeFn u₁)).integrableOn h_abs_int.integrableOn hB.compl
          fun _ _ ↦ by rw [abs_sub_comm]; exact le_abs_self _
    rw [h_norm, ← integral_add_compl hB h_abs_int]
    linarith
  have ht_sub : Tendsto
      (fun n ↦ ‖(frobeniusPerron τ hτ)^[n] g₁ - (frobeniusPerron τ hτ)^[n] g₂‖)
      atTop (𝓝 0) := by
    simpa using ((htend g₁ hg₁_nn hg₁_int1).sub (htend g₂ hg₂_nn hg₂_int1)).norm
  linarith [ge_of_tendsto ht_sub (Eventually.of_forall h_norm_ge)]

end Exactness

section RightDeriv

/-- Right-hand derivative $\tau'_+(x) := \mathrm{derivWithin}\ \tau\ (x, \infty)\ x$. -/
@[expose]
noncomputable def unitRightDeriv (τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin τ (Set.Ioi x) x

/-- Definitional equality unfolding `PaperLib.MeasureTheory.unitRightDeriv`. -/
lemma unitRightDeriv_def (τ : ℝ → ℝ) (x : ℝ) : unitRightDeriv τ x = derivWithin τ (Set.Ioi x) x :=
  rfl

end RightDeriv
end MeasureTheory

namespace ConvexOn
open PaperLib.MeasureTheory

/-- A convex function on `[a, b)` whose secant slopes from `a` are bounded below is
right-differentiable at `a`. -/
theorem differentiableWithinAt_Ioi_left {τ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcvx : ConvexOn ℝ (Set.Ico a b) τ) (hbdd : BddBelow (slope τ a '' Set.Ioo a b)) :
    DifferentiableWithinAt ℝ τ (Set.Ioi a) a := by
  have hmono : MonotoneOn (slope τ a) (Set.Ioo a b) :=
    (hcvx.monotoneOn_slope_gt (left_mem_Ico.mpr hab)).mono fun _ hy ↦ ⟨Ioo_subset_Ico_self hy, hy.1⟩
  have htend := hmono.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hab) hbdd
  exact ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr htend).differentiableWithinAt

/-- A convex function on `[a, b)` satisfying $\tau(a) \le \tau(x)$ for all $x \in (a, b)$ is
right-differentiable at `a`. -/
theorem differentiableWithinAt_Ioi_left_of_le {τ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcvx : ConvexOn ℝ (Set.Ico a b) τ) (hle : ∀ x ∈ Set.Ioo a b, τ a ≤ τ x) :
    DifferentiableWithinAt ℝ τ (Set.Ioi a) a :=
  differentiableWithinAt_Ioi_left hab hcvx ⟨0, by
    rintro _ ⟨x, hx, rfl⟩; rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hle x hx)) (sub_pos.mpr hx.1).le⟩

private lemma convexOn_hasDerivWithinAt_Ioi_Ico {τ : ℝ → ℝ} {a b : ℝ}
    (hcvx : ConvexOn ℝ (Set.Ico a b) τ) (hdiff : DifferentiableWithinAt ℝ τ (Set.Ioi a) a)
    {x : ℝ} (hx : x ∈ Set.Ico a b) :
    HasDerivWithinAt τ (unitRightDeriv τ x) (Set.Ioi x) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact hdiff.hasDerivWithinAt
  · exact hcvx.hasDerivWithinAt_rightDeriv_of_mem_interior (by rw [interior_Ico]; exact ⟨hax, hx.2⟩)

/-- For a convex function on `[a, b)` right-differentiable at `a`, `unitRightDeriv τ` is monotone
on `[a, b)`. -/
theorem monotoneOn_unitRightDeriv_Ico {τ : ℝ → ℝ} {a b : ℝ}
    (hcvx : ConvexOn ℝ (Set.Ico a b) τ) (hdiff : DifferentiableWithinAt ℝ τ (Set.Ioi a) a) :
    MonotoneOn (unitRightDeriv τ) (Set.Ico a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · rfl
  have hy_int : y ∈ interior (Set.Ico a b) := by
    rw [interior_Ico]; exact ⟨lt_of_le_of_lt hx.1 hxy_lt, hy.2⟩
  exact (hcvx.rightDeriv_le_slope hx hy hxy_lt
      (convexOn_hasDerivWithinAt_Ioi_Ico hcvx hdiff hx).differentiableWithinAt).trans
    ((hcvx.slope_le_leftDeriv_of_mem_interior hx hy_int hxy_lt).trans
      (hcvx.leftDeriv_le_rightDeriv_of_mem_interior hy_int))

/-- A convex function on `[a, b)` with positive right derivative at `a` is strictly increasing on
`[a, b)`. -/
theorem strictMonoOn_Ico_of_unitRightDeriv_pos {τ : ℝ → ℝ} {a b : ℝ}
    (hcvx : ConvexOn ℝ (Set.Ico a b) τ) (hdiff : DifferentiableWithinAt ℝ τ (Set.Ioi a) a)
    (hpos : 0 < unitRightDeriv τ a) :
    StrictMonoOn τ (Set.Ico a b) := by
  intro x hx y hy hxy
  have ha_mem : a ∈ Set.Ico a b := ⟨le_rfl, lt_of_le_of_lt hx.1 (hxy.trans hy.2)⟩
  have hsl : 0 < slope τ x y := lt_of_lt_of_le hpos
    (((monotoneOn_unitRightDeriv_Ico hcvx hdiff) ha_mem hx hx.1).trans
      (hcvx.rightDeriv_le_slope hx hy hxy
        (convexOn_hasDerivWithinAt_Ioi_Ico hcvx hdiff hx).differentiableWithinAt))
  rwa [slope_def_field, lt_div_iff₀ (sub_pos.mpr hxy), zero_mul, sub_pos] at hsl

end ConvexOn

namespace MeasureTheory
section ConvexBranch

/-- Combined strict monotonicity and derivative monotonicity/lower-bound statement on `[a, b)`
for convex functions with positive right derivative at `a`. -/
theorem strictMonoOn_of_convexOn_Ico {τ : ℝ → ℝ} {a b : ℝ}
    (hcvx : ConvexOn ℝ (Set.Ico a b) τ) (hdiff : DifferentiableWithinAt ℝ τ (Set.Ioi a) a)
    (hpos : 0 < unitRightDeriv τ a) :
    StrictMonoOn τ (Set.Ico a b) ∧ MonotoneOn (unitRightDeriv τ) (Set.Ico a b) ∧
      ∀ x ∈ Set.Ico a b, unitRightDeriv τ a ≤ unitRightDeriv τ x :=
  ⟨PaperLib.ConvexOn.strictMonoOn_Ico_of_unitRightDeriv_pos hcvx hdiff hpos,
    PaperLib.ConvexOn.monotoneOn_unitRightDeriv_Ico hcvx hdiff, fun _ hx ↦
      PaperLib.ConvexOn.monotoneOn_unitRightDeriv_Ico hcvx hdiff
        ⟨le_rfl, hx.1.trans_lt hx.2⟩ hx hx.1⟩

/-- A self-map $\tau : \mathbb{R} \to \mathbb{R}$ is a **countable monotone convex branch map**
on $[0, 1]$ with respect to a countable family of intervals $([l_i, r_i))_{i \in \iota}$ if the
intervals are pairwise disjoint subintervals of $[0, 1]$ covering $[0, 1]$ up to a Lebesgue-null
set, $\tau([0, 1]) \subseteq [0, 1]$, and on each $[l_i, r_i)$ the map $\tau$ is continuous,
convex, satisfies $\tau(l_i) = 0$, and has strictly positive right derivative
$\tau'_+(l_i) > 0$. -/
structure IsCountableConvexBranchMap (ι : Type*) [Countable ι] (l r : ι → ℝ) (τ : ℝ → ℝ) :
    Prop where
  /-- Each branch interval `[l i, r i)` is a nonempty subinterval of `[0, 1]`. -/
  subset_unitInterval : ∀ i, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 1
  /-- The branch intervals `[l i, r i)` are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint fun i ↦ Set.Ico (l i) (r i))
  /-- The branch intervals cover `[0, 1]` up to a Lebesgue-null set. -/
  volume_sdiff_eq_zero : volume (Set.Icc (0 : ℝ) 1 \ ⋃ i, Set.Ico (l i) (r i)) = 0
  /-- The transformation maps `[0, 1]` into `[0, 1]`. -/
  mapsTo_unitInterval : ∀ x ∈ Set.Icc (0 : ℝ) 1, τ x ∈ Set.Icc (0 : ℝ) 1
  /-- On each branch `[l i, r i)`, `τ` is continuous, convex, vanishes at `l i`, and has positive
  right derivative at `l i`. -/
  branch_spec : ∀ i, ContinuousOn τ (Set.Ico (l i) (r i)) ∧
    ConvexOn ℝ (Set.Ico (l i) (r i)) τ ∧ τ (l i) = 0 ∧ 0 < unitRightDeriv τ (l i)

/-- Logical characterization of `PaperLib.MeasureTheory.IsCountableConvexBranchMap`. -/
@[grind =]
theorem isCountableConvexBranchMap_iff {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ} :
    IsCountableConvexBranchMap ι l r τ ↔
      (∀ i, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 1) ∧
      Pairwise (Function.onFun Disjoint fun i ↦ Set.Ico (l i) (r i)) ∧
      volume (Set.Icc (0 : ℝ) 1 \ ⋃ i, Set.Ico (l i) (r i)) = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, τ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, ContinuousOn τ (Set.Ico (l i) (r i)) ∧
        ConvexOn ℝ (Set.Ico (l i) (r i)) τ ∧ τ (l i) = 0 ∧ 0 < unitRightDeriv τ (l i)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

namespace IsCountableConvexBranchMap

/-- Constructor for `IsCountableConvexBranchMap` when the uncovered set in `[0, 1]` is
countable. -/
theorem of_countable_sdiff {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}
    (hsub : ∀ i, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 1)
    (hdisj : Pairwise (Function.onFun Disjoint fun i ↦ Set.Ico (l i) (r i)))
    (hcount : (Set.Icc (0 : ℝ) 1 \ ⋃ i, Set.Ico (l i) (r i)).Countable)
    (hmaps : ∀ x ∈ Set.Icc (0 : ℝ) 1, τ x ∈ Set.Icc (0 : ℝ) 1)
    (hbranch : ∀ i, ContinuousOn τ (Set.Ico (l i) (r i)) ∧
      ConvexOn ℝ (Set.Ico (l i) (r i)) τ ∧ τ (l i) = 0 ∧ 0 < unitRightDeriv τ (l i)) :
    IsCountableConvexBranchMap ι l r τ :=
  ⟨hsub, hdisj, hcount.measure_zero volume, hmaps, hbranch⟩

variable {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}

/-- Every branch interval `[l i, r i)` is contained in `[0, 1]`. -/
lemma Ico_subset_Icc (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    Set.Ico (l i) (r i) ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦
  ⟨(h.subset_unitInterval i).1.trans hx.1, hx.2.le.trans (h.subset_unitInterval i).2.2⟩

/-- The union of all branch intervals is contained in `[0, 1]`. -/
lemma iUnion_Ico_subset_Icc (h : IsCountableConvexBranchMap ι l r τ) :
    (⋃ i, Set.Ico (l i) (r i)) ⊆ Set.Icc (0 : ℝ) 1 :=
  iUnion_subset h.Ico_subset_Icc

/-- On each branch, `τ` is right-differentiable at the left endpoint `l i`. -/
lemma differentiableWithinAt_Ioi_left (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    DifferentiableWithinAt ℝ τ (Set.Ioi (l i)) (l i) := by
  refine PaperLib.ConvexOn.differentiableWithinAt_Ioi_left_of_le
    (h.subset_unitInterval i).2.1 (h.branch_spec i).2.1 fun x hx ↦ ?_
  rw [(h.branch_spec i).2.2.1]
  exact (h.mapsTo_unitInterval x (h.Ico_subset_Icc i (Ioo_subset_Ico_self hx))).1

/-- On each branch `[l i, r i)`, $\tau$ is strictly increasing. -/
theorem strictMonoOn_branch (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    StrictMonoOn τ (Set.Ico (l i) (r i)) :=
  PaperLib.ConvexOn.strictMonoOn_Ico_of_unitRightDeriv_pos (h.branch_spec i).2.1
    (h.differentiableWithinAt_Ioi_left i) (h.branch_spec i).2.2.2

/-- On each branch `[l i, r i)`, `unitRightDeriv τ` is monotone non-decreasing. -/
theorem monotoneOn_unitRightDeriv (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    MonotoneOn (unitRightDeriv τ) (Set.Ico (l i) (r i)) :=
  PaperLib.ConvexOn.monotoneOn_unitRightDeriv_Ico (h.branch_spec i).2.1
    (h.differentiableWithinAt_Ioi_left i)

/-- Lower bound `unitRightDeriv τ (l i) ≤ unitRightDeriv τ x` on `[l i, r i)`. -/
lemma unitRightDeriv_le (h : IsCountableConvexBranchMap ι l r τ) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Ico (l i) (r i)) :
    unitRightDeriv τ (l i) ≤ unitRightDeriv τ x :=
  h.monotoneOn_unitRightDeriv i ⟨le_rfl, (h.subset_unitInterval i).2.1⟩ hx hx.1

/-- Positivity of `unitRightDeriv τ x` everywhere on `[l i, r i)`. -/
lemma unitRightDeriv_pos (h : IsCountableConvexBranchMap ι l r τ) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Ico (l i) (r i)) :
    0 < unitRightDeriv τ x :=
  lt_of_lt_of_le (h.branch_spec i).2.2.2 (h.unitRightDeriv_le i hx)

/-- The image $\tau([l_i, r_i))$ is a half-open interval $[0, b_i)$ with $0 < b_i \le 1$. -/
theorem image_Ico_eq_Ico (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    τ '' Set.Ico (l i) (r i) = Set.Ico (0 : ℝ) (sSup (τ '' Set.Ico (l i) (r i))) := by
  have hne : (τ '' Set.Ico (l i) (r i)).Nonempty :=
    ⟨τ (l i), l i, ⟨le_rfl, (h.subset_unitInterval i).2.1⟩, rfl⟩
  have hsub : τ '' Set.Ico (l i) (r i) ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩; exact h.mapsTo_unitInterval x (h.Ico_subset_Icc i hx)
  have hbdd : BddAbove (τ '' Set.Ico (l i) (r i)) := ⟨1, fun _ hy ↦ (hsub hy).2⟩
  have hconn := (isPreconnected_Ico.image τ (h.branch_spec i).1).ordConnected
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(hsub ⟨x, hx, rfl⟩).1, ?_⟩
    obtain ⟨z, hxz, hzr⟩ := exists_between hx.2
    have hz : z ∈ Set.Ico (l i) (r i) := ⟨hx.1.trans hxz.le, hzr⟩
    exact lt_of_lt_of_le (h.strictMonoOn_branch i hx hz hxz) (le_csSup hbdd ⟨z, hz, rfl⟩)
  · rintro ⟨hy0, hysup⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hyw⟩ := (lt_csSup_iff hbdd hne).mp hysup
    exact hconn.out ⟨l i, ⟨le_rfl, (h.subset_unitInterval i).2.1⟩, (h.branch_spec i).2.2.1⟩
      ⟨z, hz, rfl⟩ ⟨hy0, hyw.le⟩

/-- Every branch image supremum is bounded above by `1`. -/
lemma sSup_image_Ico_le_one (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    sSup (τ '' Set.Ico (l i) (r i)) ≤ 1 :=
  csSup_le ⟨τ (l i), l i, ⟨le_rfl, (h.subset_unitInterval i).2.1⟩, rfl⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact (h.mapsTo_unitInterval x (h.Ico_subset_Icc i hx)).2)

/-- `1` never belongs to any half-open branch image `τ '' Set.Ico (l i) (r i)`. -/
lemma notMem_image_Ico_one (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    (1 : ℝ) ∉ τ '' Set.Ico (l i) (r i) := by
  rw [h.image_Ico_eq_Ico i]
  exact fun h1 ↦ not_lt_of_ge (h.sSup_image_Ico_le_one i) h1.2

/-- Each branch image `τ '' Set.Ico (l i) (r i)` is Borel measurable. -/
lemma measurableSet_image_Ico (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    MeasurableSet (τ '' Set.Ico (l i) (r i)) := by
  rw [h.image_Ico_eq_Ico i]; exact measurableSet_Ico

/-- Borel measurability of the branchwise indicator `(⋃ i, Set.Ico (l i) (r i)).indicator τ`. -/
theorem measurable_indicator_iUnion (h : IsCountableConvexBranchMap ι l r τ) :
    Measurable ((⋃ i, Set.Ico (l i) (r i)).indicator τ) := by
  classical
  have h1 : ∀ i, Measurable ((Set.Ico (l i) (r i)).indicator τ) := fun i s hs ↦ by
    have hsub := (continuousOn_iff_continuous_domRestrict.mp (h.branch_spec i).1).measurable
    have hinter : MeasurableSet (Set.Ico (l i) (r i) ∩ τ ⁻¹' s) := by
      rw [show Set.Ico (l i) (r i) ∩ τ ⁻¹' s =
        Subtype.val '' ((fun x : Set.Ico (l i) (r i) ↦ τ x.1) ⁻¹' s) by ext x; simp [and_comm]]
      exact (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr
        (hs.preimage hsub)
    by_cases h0 : (0 : ℝ) ∈ s
    · rw [show (Set.Ico (l i) (r i)).indicator τ ⁻¹' s =
          (Set.Ico (l i) (r i))ᶜ ∪ (Set.Ico (l i) (r i) ∩ τ ⁻¹' s) by
        ext x; by_cases hx : x ∈ Set.Ico (l i) (r i) <;> simp [hx, h0]]
      exact measurableSet_Ico.compl.union hinter
    · rw [show (Set.Ico (l i) (r i)).indicator τ ⁻¹' s = Set.Ico (l i) (r i) ∩ τ ⁻¹' s by
        ext x; by_cases hx : x ∈ Set.Ico (l i) (r i) <;> simp [hx, h0]]
      exact hinter
  have heq : (⋃ i, Set.Ico (l i) (r i)).indicator τ =
      fun x ↦ ∑' i : ι, (Set.Ico (l i) (r i)).indicator τ x := by
    ext x
    by_cases hx : x ∈ ⋃ i, Set.Ico (l i) (r i)
    · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx
      rw [Set.indicator_of_mem hx, tsum_eq_single i₀, Set.indicator_of_mem hi₀]
      exact fun i hi ↦ Set.indicator_of_notMem
        (fun hxi ↦ disjoint_left.mp (h.pairwise_disjoint hi) hxi hi₀) _
    · rw [Set.indicator_of_notMem hx]
      simp [fun i : ι ↦ Set.indicator_of_notMem (fun hxi ↦ hx (mem_iUnion.mpr ⟨i, hxi⟩)) τ]
  exact heq ▸ Measurable.tsum h1

private lemma ae_eq_indicator_iUnion (h : IsCountableConvexBranchMap ι l r τ) :
    τ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (⋃ i, Set.Ico (l i) (r i)).indicator τ := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [compl_mem_ae_iff.mpr (by simpa using h.volume_sdiff_eq_zero)] with x hx hxIcc
  have hxU : x ∈ ⋃ i, Set.Ico (l i) (r i) := by by_contra hnot; exact hx ⟨hxIcc, hnot⟩
  exact (Set.indicator_of_mem hxU τ).symm

/-- `τ` is `AEMeasurable` with respect to `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem aemeasurable (h : IsCountableConvexBranchMap ι l r τ) :
    AEMeasurable τ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨(⋃ i, Set.Ico (l i) (r i)).indicator τ, h.measurable_indicator_iUnion, h.ae_eq_indicator_iUnion⟩

/-- If the complement of $\bigcup_i [l_i, r_i)$ in $[0, 1]$ is countable and $\tau$ vanishes
outside $[0, 1]$, then $\tau$ is Borel measurable on $\mathbb{R}$. -/
theorem measurable_of_countable_sdiff (h : IsCountableConvexBranchMap ι l r τ)
    (hcount : (Set.Icc (0 : ℝ) 1 \ ⋃ i, Set.Ico (l i) (r i)).Countable)
    (hout : ∀ x ∉ Set.Icc (0 : ℝ) 1, τ x = 0) :
    Measurable τ := by
  let U := ⋃ i, Set.Ico (l i) (r i); let C := Set.Icc (0 : ℝ) 1 \ U
  intro s hs
  have heq : τ ⁻¹' s = (U.indicator τ ⁻¹' s ∩ Cᶜ) ∪ (τ ⁻¹' s ∩ C) := by
    ext x
    by_cases hxC : x ∈ C
    · simp [hxC]
    · by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
      · have hxU : x ∈ U := by by_contra hnot; exact hxC ⟨hxI, hnot⟩
        simp [hxC, Set.indicator_of_mem hxU]
      · have hxU : x ∉ U := fun hxU ↦ hxI (h.iUnion_Ico_subset_Icc hxU)
        simp [hxC, Set.indicator_of_notMem hxU, hout x hxI]
  exact heq ▸ ((hs.preimage h.measurable_indicator_iUnion).inter hcount.measurableSet.compl).union
    (hcount.mono inter_subset_right).measurableSet

private lemma restrict_Icc_eq_restrict_iUnion (h : IsCountableConvexBranchMap ι l r τ) :
    volume.restrict (Set.Icc (0 : ℝ) 1) = volume.restrict (⋃ i, Set.Ico (l i) (r i)) :=
  Measure.restrict_congr_set (ae_eq_set.mpr ⟨h.volume_sdiff_eq_zero,
    by simp [Set.sdiff_eq_empty.mpr h.iUnion_Ico_subset_Icc]⟩)

private noncomputable def diffLocus (τ : ℝ → ℝ) (l r : ι → ℝ) (i : ι) : Set ℝ :=
  Set.Ioo (l i) (r i) \
    (toMeasurable volume {x ∈ Set.Ioo (l i) (r i) | ¬ DifferentiableAt ℝ τ x} ∩ Set.Ioo (l i) (r i))

omit [Countable ι] in
private lemma measurableSet_diffLocus (i : ι) : MeasurableSet (diffLocus τ l r i) :=
  measurableSet_Ioo.diff ((measurableSet_toMeasurable _ _).inter measurableSet_Ioo)

omit [Countable ι] in
private lemma diffLocus_subset_Ioo (i : ι) : diffLocus τ l r i ⊆ Set.Ioo (l i) (r i) :=
  Set.sdiff_subset

private lemma volume_Ioo_diff_diffLocus_eq_zero (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    volume (Set.Ioo (l i) (r i) \ diffLocus τ l r i) = 0 := by
  have hsub : Set.Ioo (l i) (r i) \ diffLocus τ l r i ⊆
      toMeasurable volume {x ∈ Set.Ioo (l i) (r i) | ¬ DifferentiableAt ℝ τ x} := fun x hx ↦ by
    rw [diffLocus, Set.sdiff_sdiff_right, mem_union] at hx
    exact hx.elim (fun h1 ↦ False.elim (h1.2 h1.1)) (fun h2 ↦ h2.2.1)
  refine measure_mono_null hsub ?_
  rw [measure_toMeasurable, measure_eq_zero_iff_ae_notMem]
  have hrad := (h.branch_spec i).2.1.ae_differentiableAt_of_mem_interior (μ := volume)
  rw [interior_Ico] at hrad
  filter_upwards [hrad] with x hx hmem
  exact hmem.2 (hx hmem.1)

private lemma volume_image_null_of_subset_Ioo (h : IsCountableConvexBranchMap ι l r τ) (i : ι)
    {S : Set ℝ} (hS_sub : S ⊆ Set.Ioo (l i) (r i)) (hS_null : volume S = 0) :
    volume (τ '' S) = 0 := by
  have hloc : LocallyLipschitzOn (Set.Ioo (l i) (r i)) τ := by
    have hloc' := (h.branch_spec i).2.1.locallyLipschitzOn_interior; rwa [interior_Ico] at hloc'
  have hcov_pts : ∀ y ∈ Set.Ioo (l i) (r i), ∃ U, IsOpen U ∧ y ∈ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K τ (Set.Ioo (l i) (r i) ∩ U) := fun y hy ↦ by
    obtain ⟨K, t, ht, hK⟩ := hloc hy; obtain ⟨U, hU, hyU, hUt⟩ := mem_nhdsWithin.mp ht
    exact ⟨U, hU, hyU, K, hK.mono ((inter_comm (Set.Ioo (l i) (r i)) U).subset.trans hUt)⟩
  choose! U hU hyU K hK using hcov_pts
  obtain ⟨c, hcs, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun y ↦ Set.Ioo (l i) (r i) ∩ U y) fun y hy ↦
    inter_mem_nhdsWithin _ ((hU y hy).mem_nhds (hyU y hy))
  refine measure_mono_null (show τ '' S ⊆ ⋃ y ∈ c, τ '' (S ∩ U y) by
      rintro _ ⟨x, hxS, rfl⟩; obtain ⟨y, hyc, hxy⟩ := mem_iUnion₂.mp (hcov (hS_sub hxS))
      exact mem_iUnion₂.mpr ⟨y, hyc, x, ⟨hxS, hxy.2⟩, rfl⟩)
    ((measure_biUnion_null_iff hc).mpr fun y hyc ↦
      ((hK y (hcs hyc)).mono (inter_subset_inter_left (U y) hS_sub)).addHaar_image_eq_zero
        volume volume le_rfl (measure_mono_null inter_subset_left hS_null))

private lemma diffLocus_ae_eq_Ico (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    diffLocus τ l r i =ᵐ[volume] Set.Ico (l i) (r i) :=
  (ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr (diffLocus_subset_Ioo i)],
    h.volume_Ioo_diff_diffLocus_eq_zero i⟩).trans Ioo_ae_eq_Ico

private lemma image_diffLocus_ae_eq_image_Ico (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    τ '' diffLocus τ l r i =ᵐ[volume] τ '' Set.Ico (l i) (r i) := by
  refine ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr
    (image_mono ((diffLocus_subset_Ioo i).trans Ioo_subset_Ico_self))], ?_⟩
  have h_sub : τ '' Set.Ico (l i) (r i) \ τ '' diffLocus τ l r i ⊆
      τ '' {l i} ∪ τ '' (Set.Ioo (l i) (r i) \ diffLocus τ l r i) := by
    rintro _ ⟨⟨x, hxIco, rfl⟩, hnot⟩
    rcases eq_or_lt_of_le hxIco.1 with rfl | hlt
    · exact Or.inl ⟨l i, rfl, rfl⟩
    · exact Or.inr ⟨x, ⟨⟨hlt, hxIco.2⟩, fun hxD ↦ hnot ⟨x, hxD, rfl⟩⟩, rfl⟩
  exact measure_mono_null h_sub (measure_union_null (by simp [image_singleton])
    (h.volume_image_null_of_subset_Ioo i Set.sdiff_subset (h.volume_Ioo_diff_diffLocus_eq_zero i)))

omit [Countable ι] in
private lemma hasDerivWithinAt_diffLocus (i : ι) {x : ℝ} (hx : x ∈ diffLocus τ l r i) :
    HasDerivWithinAt τ (unitRightDeriv τ x) (diffLocus τ l r i) x := by
  have hxD : DifferentiableAt ℝ τ x := by
    by_contra hnot; exact hx.2 ⟨subset_toMeasurable _ _ ⟨hx.1, hnot⟩, hx.1⟩
  have hderiv : unitRightDeriv τ x = deriv τ x := by
    rw [unitRightDeriv_def, hxD.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)]
  exact hderiv ▸ hxD.hasDerivAt.hasDerivWithinAt

end IsCountableConvexBranchMap

/-- Inverse of the $i$-th branch $\tau|_{[l_i, r_i)}$ on $\tau([l_i, r_i))$. -/
@[expose]
noncomputable def convexBranchInv {ι : Type*} (τ : ℝ → ℝ) (l r : ι → ℝ) (i : ι) : ℝ → ℝ :=
  Function.invFunOn τ (Set.Ico (l i) (r i))

/-- Definitional equality unfolding `PaperLib.MeasureTheory.convexBranchInv`. -/
lemma convexBranchInv_def {ι : Type*} (τ : ℝ → ℝ) (l r : ι → ℝ) (i : ι) :
    convexBranchInv τ l r i = Function.invFunOn τ (Set.Ico (l i) (r i)) := rfl

/-- Sum of branch pullback densities over the countable monotone convex branches of $\tau$:
$\sum_{i \in \iota} \mathbf{1}_{\tau([l_i, r_i))}(x) \,
f(\tau_i^{-1}(x)) / \tau'_+(\tau_i^{-1}(x))$. -/
@[expose]
noncomputable def convexBranchSum {ι : Type*} (τ : ℝ → ℝ) (l r : ι → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' i : ι, (τ '' Set.Ico (l i) (r i)).indicator
    (fun y ↦ f (convexBranchInv τ l r i y) / unitRightDeriv τ (convexBranchInv τ l r i y)) x

/-- Definitional equality unfolding `PaperLib.MeasureTheory.convexBranchSum`. -/
lemma convexBranchSum_def {ι : Type*} (τ : ℝ → ℝ) (l r : ι → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convexBranchSum τ l r f x = ∑' i : ι, (τ '' Set.Ico (l i) (r i)).indicator
      (fun y ↦ f (convexBranchInv τ l r i y) / unitRightDeriv τ (convexBranchInv τ l r i y)) x :=
  rfl

namespace IsCountableConvexBranchMap
section InvBasic
variable {ι : Type*} {l r : ι → ℝ} {τ : ℝ → ℝ}

/-- Each point `y ∈ τ '' Set.Ico (l i) (r i)` maps via `convexBranchInv` into
`Set.Ico (l i) (r i)`. -/
lemma convexBranchInv_mem (i : ι) {y : ℝ} (hy : y ∈ τ '' Set.Ico (l i) (r i)) :
    convexBranchInv τ l r i y ∈ Set.Ico (l i) (r i) := Function.invFunOn_mem hy

/-- Right-inverse property `τ (convexBranchInv τ l r i y) = y` on the branch image. -/
lemma apply_convexBranchInv (i : ι) {y : ℝ} (hy : y ∈ τ '' Set.Ico (l i) (r i)) :
    τ (convexBranchInv τ l r i y) = y := Function.invFunOn_eq hy

end InvBasic

variable {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}

/-- Left-inverse property `convexBranchInv τ l r i (τ x) = x` on `Set.Ico (l i) (r i)`. -/
lemma convexBranchInv_apply (h : IsCountableConvexBranchMap ι l r τ) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Ico (l i) (r i)) : convexBranchInv τ l r i (τ x) = x :=
  (h.strictMonoOn_branch i).injOn.leftInvOn_invFunOn hx

/-- At `0`, the branch inverse `convexBranchInv τ l r i 0` recovers the left endpoint `l i`. -/
lemma convexBranchInv_zero (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    convexBranchInv τ l r i 0 = l i := by
  have hl : l i ∈ Set.Ico (l i) (r i) := ⟨le_rfl, (h.subset_unitInterval i).2.1⟩
  simpa only [(h.branch_spec i).2.2.1] using h.convexBranchInv_apply i hl

/-- Each branch inverse `convexBranchInv τ l r i` is strictly increasing on $\tau([l_i, r_i))$. -/
theorem strictMonoOn_convexBranchInv (h : IsCountableConvexBranchMap ι l r τ) (i : ι) :
    StrictMonoOn (convexBranchInv τ l r i) (τ '' Set.Ico (l i) (r i)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge
  have hle := (h.strictMonoOn_branch i).monotoneOn (convexBranchInv_mem i hy₂)
    (convexBranchInv_mem i hy₁) (not_lt.mp hge)
  rw [apply_convexBranchInv i hy₂, apply_convexBranchInv i hy₁] at hle
  exact not_lt_of_ge hle hlt

private lemma measurable_indicator_of_monotone_branch (h : IsCountableConvexBranchMap ι l r τ)
    (i : ι) {g : ℝ → ℝ} (hg : MonotoneOn g (τ '' Set.Ico (l i) (r i))) :
    Measurable ((τ '' Set.Ico (l i) (r i)).indicator g) := by
  let b := sSup (τ '' Set.Ico (l i) (r i))
  have him : τ '' Set.Ico (l i) (r i) = Set.Ico 0 b := h.image_Ico_eq_Ico i
  refine MonotoneOn.measurable_of_eq_const (a := 0) (b := b) (c := 0)
    (fun y₁ hy₁ y₂ hy₂ hle ↦ by
      have hy₁' : y₁ ∈ τ '' Set.Ico (l i) (r i) := him ▸ Ioo_subset_Ico_self hy₁
      have hy₂' : y₂ ∈ τ '' Set.Ico (l i) (r i) := him ▸ Ioo_subset_Ico_self hy₂
      rw [Set.indicator_of_mem hy₁', Set.indicator_of_mem hy₂']; exact hg hy₁' hy₂' hle)
    (fun y hy ↦ Set.indicator_of_notMem (by
      rw [him]; exact hy.elim (fun h1 h2 ↦ not_lt_of_ge h2.1 h1)
        (fun h1 h2 ↦ not_lt_of_ge h2.2.le h1)) _)

private lemma measurable_branchTerm_ennreal (h : IsCountableConvexBranchMap ι l r τ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (i : ι) :
    Measurable ((τ '' Set.Ico (l i) (r i)).indicator
      (fun y ↦ f (convexBranchInv τ l r i y) /
        ENNReal.ofReal (unitRightDeriv τ (convexBranchInv τ l r i y)))) := by
  have hφ := h.measurable_indicator_of_monotone_branch i
    (h.strictMonoOn_convexBranchInv i).monotoneOn
  have hd := h.measurable_indicator_of_monotone_branch i fun y₁ hy₁ y₂ hy₂ hle ↦
    h.monotoneOn_unitRightDeriv i (convexBranchInv_mem i hy₁) (convexBranchInv_mem i hy₂)
      ((h.strictMonoOn_convexBranchInv i).monotoneOn hy₁ hy₂ hle)
  have hmeas := ((hf.comp hφ).div hd.ennreal_ofReal).indicator (h.measurableSet_image_Ico i)
  have heq : (τ '' Set.Ico (l i) (r i)).indicator
      (fun y ↦ f ((τ '' Set.Ico (l i) (r i)).indicator (convexBranchInv τ l r i) y) /
        ENNReal.ofReal ((τ '' Set.Ico (l i) (r i)).indicator
          (fun z ↦ unitRightDeriv τ (convexBranchInv τ l r i z)) y)) =
      (τ '' Set.Ico (l i) (r i)).indicator
        (fun y ↦ f (convexBranchInv τ l r i y) /
          ENNReal.ofReal (unitRightDeriv τ (convexBranchInv τ l r i y))) := by
    ext y; by_cases hy : y ∈ τ '' Set.Ico (l i) (r i) <;> simp [hy]
  rwa [← heq]

private lemma lintegral_preimage_eq_branch_tsum (h : IsCountableConvexBranchMap ι l r τ)
    {A : Set ℝ} (hA : MeasurableSet A) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in τ ⁻¹' A, f x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ∫⁻ y in A, ∑' i : ι, (τ '' Set.Ico (l i) (r i)).indicator
        (fun z ↦ f (convexBranchInv τ l r i z) /
          ENNReal.ofReal (unitRightDeriv τ (convexBranchInv τ l r i z)))
        y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let μ₀ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let τ₀ := (⋃ i, Set.Ico (l i) (r i)).indicator τ
  let gᵢ : ι → ℝ → ℝ≥0∞ := fun i ↦ (τ '' Set.Ico (l i) (r i)).indicator
    fun z ↦ f (convexBranchInv τ l r i z) /
      ENNReal.ofReal (unitRightDeriv τ (convexBranchInv τ l r i z))
  have h_ae_pre : τ ⁻¹' A =ᵐ[μ₀] τ₀ ⁻¹' A :=
    h.ae_eq_indicator_iUnion.mono fun x hx ↦ by simp [τ₀, hx]
  have h_lhs1 : ∫⁻ x in τ ⁻¹' A, f x ∂μ₀ =
      ∫⁻ x in ⋃ i, Set.Ico (l i) (r i), (τ₀ ⁻¹' A).indicator f x ∂volume := by
    rw [setLIntegral_congr h_ae_pre,
      show μ₀ = volume.restrict (⋃ i, Set.Ico (l i) (r i)) from h.restrict_Icc_eq_restrict_iUnion,
      lintegral_indicator (h.measurable_indicator_iUnion hA)]
  have h_lhs2 : ∫⁻ x in ⋃ i, Set.Ico (l i) (r i), (τ₀ ⁻¹' A).indicator f x ∂volume =
      ∑' i : ι, ∫⁻ x in Set.Ico (l i) (r i), (τ₀ ⁻¹' A).indicator f x ∂volume :=
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) h.pairwise_disjoint _
  have h_branch : ∀ i : ι,
      ∫⁻ x in Set.Ico (l i) (r i), (τ₀ ⁻¹' A).indicator f x ∂volume = ∫⁻ y in A, gᵢ i y ∂μ₀ := by
    intro i
    have h_eq1 : ∫⁻ x in Set.Ico (l i) (r i), (τ₀ ⁻¹' A).indicator f x ∂volume =
        ∫⁻ x in diffLocus τ l r i, (τ ⁻¹' A).indicator f x ∂volume := by
      rw [← setLIntegral_congr (h.diffLocus_ae_eq_Ico i)]
      refine setLIntegral_congr_fun (measurableSet_diffLocus i) fun x hx ↦ ?_
      have hxIco : x ∈ Set.Ico (l i) (r i) := Ioo_subset_Ico_self (diffLocus_subset_Ioo i hx)
      have hτx : τ₀ x = τ x := Set.indicator_of_mem (mem_iUnion.mpr ⟨i, hxIco⟩) τ
      by_cases hxA : τ x ∈ A <;> simp [τ₀, hτx, hxA]
    let uᵢ : ℝ → ℝ≥0∞ := A.indicator (gᵢ i)
    have h_cov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
      (measurableSet_diffLocus i) (fun x hx ↦ hasDerivWithinAt_diffLocus i hx)
      ((h.strictMonoOn_branch i).monotoneOn.mono
        ((diffLocus_subset_Ioo i).trans Ioo_subset_Ico_self)) uᵢ
    have h_mul : ∫⁻ x in diffLocus τ l r i, ENNReal.ofReal (unitRightDeriv τ x) * uᵢ (τ x) ∂volume =
        ∫⁻ x in diffLocus τ l r i, (τ ⁻¹' A).indicator f x ∂volume := by
      refine setLIntegral_congr_fun (measurableSet_diffLocus i) fun x hx ↦ ?_
      have hxIco := Ioo_subset_Ico_self (diffLocus_subset_Ioo i hx)
      have hτx_mem : τ x ∈ τ '' Set.Ico (l i) (r i) := ⟨x, hxIco, rfl⟩
      have hne0 := ENNReal.ofReal_ne_zero_iff.mpr (h.unitRightDeriv_pos i hxIco)
      by_cases hxA : τ x ∈ A
      · simp only [uᵢ, gᵢ, Set.indicator_of_mem hxA, Set.indicator_of_mem hτx_mem,
          h.convexBranchInv_apply i hxIco, div_eq_mul_inv, mul_left_comm,
          ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, mul_one]
        rw [Set.indicator_of_mem (Set.mem_preimage.mpr hxA)]
      · simp [uᵢ, hxA]
    have h_img : ∫⁻ y in τ '' diffLocus τ l r i, uᵢ y ∂volume = ∫⁻ y in A, gᵢ i y ∂μ₀ := by
      rw [setLIntegral_congr (h.image_diffLocus_ae_eq_image_Ico i),
        ← lintegral_indicator (h.measurableSet_image_Ico i)]
      have h_u_eq : (τ '' Set.Ico (l i) (r i)).indicator uᵢ = A.indicator (gᵢ i) := by
        ext y; by_cases hy : y ∈ τ '' Set.Ico (l i) (r i) <;>
          by_cases hyA : y ∈ A <;> simp [uᵢ, gᵢ, hy, hyA]
      have h_ind_eq : ∫⁻ y, A.indicator (gᵢ i) y ∂volume =
          ∫⁻ y in A ∩ Set.Icc (0 : ℝ) 1, gᵢ i y ∂volume := by
        rw [← lintegral_indicator (hA.inter measurableSet_Icc)]
        refine lintegral_congr fun y ↦ ?_
        by_cases hyA : y ∈ A
        · by_cases hyI : y ∈ Set.Icc (0 : ℝ) 1
          · simp [hyA, hyI]
          · simp [gᵢ, hyA, hyI, show y ∉ τ '' Set.Ico (l i) (r i) by
              rintro ⟨x, hx, rfl⟩; exact hyI (h.mapsTo_unitInterval x (h.Ico_subset_Icc i hx))]
        · simp [hyA]
      rw [h_u_eq, h_ind_eq, Measure.restrict_restrict hA]
    rw [h_eq1, ← h_mul, ← h_cov, h_img]
  rw [h_lhs1, h_lhs2]
  simp_rw [h_branch]
  exact (lintegral_tsum fun i ↦ (h.measurable_branchTerm_ennreal hf i).aemeasurable.restrict).symm

/-- Pushforward of restricted Lebesgue measure under a `IsCountableConvexBranchMap` is
absolutely continuous with respect to restricted Lebesgue measure. -/
theorem map_absolutelyContinuous (h : IsCountableConvexBranchMap ι l r τ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map τ ≪ volume.restrict (Set.Icc (0 : ℝ) 1) := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
  rw [Measure.map_apply₀ h.aemeasurable hA.nullMeasurableSet]
  have h_one := h.lintegral_preimage_eq_branch_tsum hA (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [setLIntegral_one] at h_one
  rw [h_one, setLIntegral_measure_zero A _ hμA]

/-- Any `IsCountableConvexBranchMap` is quasi-measure-preserving for
`volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem quasiMeasurePreserving (h : IsCountableConvexBranchMap ι l r τ) :
    QuasiMeasurePreserving τ (volume.restrict (Set.Icc (0 : ℝ) 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨h.aemeasurable, h.map_absolutelyContinuous⟩

/-- The branchwise measurable modification `(⋃ i, Set.Ico (l i) (r i)).indicator τ` is
always quasi-measure-preserving for `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem quasiMeasurePreserving_indicator (h : IsCountableConvexBranchMap ι l r τ) :
    QuasiMeasurePreserving ((⋃ i, Set.Ico (l i) (r i)).indicator τ)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨h.measurable_indicator_iUnion.aemeasurable,
    (Measure.map_congr h.ae_eq_indicator_iUnion).symm ▸ h.map_absolutelyContinuous⟩

/-- Evaluating `convexBranchSum τ l r f` at `1` always yields `0`. -/
lemma convexBranchSum_one_eq_zero (h : IsCountableConvexBranchMap ι l r τ) (f : ℝ → ℝ) :
    convexBranchSum τ l r f 1 = 0 := by
  rw [convexBranchSum_def]; simp [h.notMem_image_Ico_one]

/-- Evaluating `convexBranchSum τ l r f` at `0` sums the left-endpoint terms
`f (l i) / unitRightDeriv τ (l i)`. -/
lemma convexBranchSum_zero_eq_tsum (h : IsCountableConvexBranchMap ι l r τ) (f : ℝ → ℝ) :
    convexBranchSum τ l r f 0 = ∑' i : ι, f (l i) / unitRightDeriv τ (l i) := by
  rw [convexBranchSum_def]
  refine tsum_congr fun i ↦ ?_
  have h0_mem : (0 : ℝ) ∈ τ '' Set.Ico (l i) (r i) :=
    ⟨l i, ⟨le_rfl, (h.subset_unitInterval i).2.1⟩, (h.branch_spec i).2.2.1⟩
  rw [Set.indicator_of_mem h0_mem, h.convexBranchInv_zero i]

end IsCountableConvexBranchMap

/-- Almost everywhere measurability of `τ` on `[0, 1]` from `IsCountableConvexBranchMap`. -/
theorem aemeasurable_of_countableConvexBranchMap {ι : Type*} [Countable ι] {l r : ι → ℝ}
    {τ : ℝ → ℝ} (h : IsCountableConvexBranchMap ι l r τ) :
    AEMeasurable τ (volume.restrict (Set.Icc (0 : ℝ) 1)) := h.aemeasurable

/-- Quasi-measure-preservation on `[0, 1]` for an `IsCountableConvexBranchMap`. -/
theorem quasiMeasurePreserving_of_countableConvexBranchMap {ι : Type*} [Countable ι]
    {l r : ι → ℝ} {τ : ℝ → ℝ} (h : IsCountableConvexBranchMap ι l r τ) :
    QuasiMeasurePreserving τ (volume.restrict (Set.Icc (0 : ℝ) 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := h.quasiMeasurePreserving

private lemma convexBranchTerm_nonneg {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}
    (h : IsCountableConvexBranchMap ι l r τ) {f₀ : ℝ → ℝ}
    (hf₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x) (i : ι) (x : ℝ) :
    0 ≤ (τ '' Set.Ico (l i) (r i)).indicator
      (fun y ↦ f₀ (convexBranchInv τ l r i y) / unitRightDeriv τ (convexBranchInv τ l r i y))
      x := by
  by_cases hx : x ∈ τ '' Set.Ico (l i) (r i)
  · rw [Set.indicator_of_mem hx]
    have hmem := IsCountableConvexBranchMap.convexBranchInv_mem i hx
    exact div_nonneg (hf₀ _ (h.Ico_subset_Icc i hmem)) (h.unitRightDeriv_pos i hmem).le
  · rw [Set.indicator_of_notMem hx]

private lemma convexBranchTerm_antitoneOn {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}
    (h : IsCountableConvexBranchMap ι l r τ) {f₀ : ℝ → ℝ}
    (hf₀_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x)
    (hf₀_anti : AntitoneOn f₀ (Set.Icc (0 : ℝ) 1)) (i : ι) :
    AntitoneOn ((τ '' Set.Ico (l i) (r i)).indicator
      (fun y ↦ f₀ (convexBranchInv τ l r i y) / unitRightDeriv τ (convexBranchInv τ l r i y)))
      (Set.Icc (0 : ℝ) 1) := by
  intro x hx y _hy hxy
  by_cases hy_mem : y ∈ τ '' Set.Ico (l i) (r i)
  · have hx_mem : x ∈ τ '' Set.Ico (l i) (r i) := by
      rw [h.image_Ico_eq_Ico i] at hy_mem ⊢
      exact ⟨hx.1, lt_of_le_of_lt hxy hy_mem.2⟩
    rw [Set.indicator_of_mem hx_mem, Set.indicator_of_mem hy_mem]
    have hix := IsCountableConvexBranchMap.convexBranchInv_mem i hx_mem
    have hiy := IsCountableConvexBranchMap.convexBranchInv_mem i hy_mem
    have hi_le : convexBranchInv τ l r i x ≤ convexBranchInv τ l r i y :=
      (h.strictMonoOn_convexBranchInv i).monotoneOn hx_mem hy_mem hxy
    exact div_le_div₀ (hf₀_nn _ (h.Ico_subset_Icc i hix))
      (hf₀_anti (h.Ico_subset_Icc i hix) (h.Ico_subset_Icc i hiy) hi_le)
      (h.unitRightDeriv_pos i hix) (h.monotoneOn_unitRightDeriv i hix hiy hi_le)
  · rw [Set.indicator_of_notMem hy_mem]
    exact convexBranchTerm_nonneg h hf₀_nn i x

/-- Non-negativity of `convexBranchSum τ l r f₀` everywhere when `f₀` is non-negative on
$[0, 1]$. -/
theorem convexBranchSum_nonneg {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}
    (hbranch : IsCountableConvexBranchMap ι l r τ) {f₀ : ℝ → ℝ}
    (hf₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x) :
    0 ≤ convexBranchSum τ l r f₀ := fun x ↦ by
  rw [convexBranchSum_def]
  exact tsum_nonneg fun i ↦ convexBranchTerm_nonneg hbranch hf₀ i x

private lemma branchTerm_ofReal_eq {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}
    (hbranch : IsCountableConvexBranchMap ι l r τ) {f₀ : ℝ → ℝ} (F : ℝ → ℝ≥0∞)
    (hF : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = ENNReal.ofReal (f₀ x)) (i : ι) (y : ℝ) :
    ENNReal.ofReal ((τ '' Set.Ico (l i) (r i)).indicator
        (fun z ↦ f₀ (convexBranchInv τ l r i z) /
          unitRightDeriv τ (convexBranchInv τ l r i z)) y) =
      (τ '' Set.Ico (l i) (r i)).indicator
        (fun z ↦ F (convexBranchInv τ l r i z) /
          ENNReal.ofReal (unitRightDeriv τ (convexBranchInv τ l r i z))) y := by
  by_cases hy : y ∈ τ '' Set.Ico (l i) (r i)
  · have hmem := IsCountableConvexBranchMap.convexBranchInv_mem i hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      ENNReal.ofReal_div_of_pos (hbranch.unitRightDeriv_pos i hmem),
      hF _ (hbranch.Ico_subset_Icc i hmem)]
  · simp [hy]

/-- **Countable monotone convex branch representation** (`\label{thm:fp-convex-branch-formula}`):
for $f \in L^1([0, 1], \lambda)$ with $f \ge 0$,
$$P_\tau f(x) = \sum_{i \in \iota} \frac{f(\tau_i^{-1}(x))}{\tau'_+(\tau_i^{-1}(x))}
\mathbf{1}_{\tau([l_i, r_i))}(x) \qquad \text{for $\lambda$-a.e. } x \in [0, 1].$$ -/
theorem frobeniusPerron_eq_ae_convexBranchSum {ι : Type*} [Countable ι] {l r : ι → ℝ}
    {τ : ℝ → ℝ} (hbranch : IsCountableConvexBranchMap ι l r τ)
    (hτ : QuasiMeasurePreserving τ (volume.restrict (Set.Icc (0 : ℝ) 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {f : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))} (hf : 0 ≤ f) :
    (frobeniusPerron τ hτ f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      convexBranchSum τ l r (fun x ↦ max ((f : ℝ → ℝ) x) 0) := by
  let μ₀ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let fpos : ℝ → ℝ := fun x ↦ max ((f : ℝ → ℝ) x) 0
  have hfpos_meas : Measurable fpos := (L1.measurable_coeFn f).max measurable_const
  have hfpos_nn : ∀ x, 0 ≤ fpos x := fun x ↦ le_max_right _ _
  have hfpos_ae : fpos =ᵐ[μ₀] (f : ℝ → ℝ) :=
    ((Lp.coeFn_nonneg f).mpr hf).mono fun _ hx ↦ max_eq_left hx
  have hfpos_int : Integrable fpos μ₀ := (L1.integrable_coeFn f).congr hfpos_ae.symm
  let F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (fpos x)
  have hF_meas : Measurable F := hfpos_meas.ennreal_ofReal
  let G : ℝ → ℝ≥0∞ := fun y ↦ ∑' i : ι, (τ '' Set.Ico (l i) (r i)).indicator
    (fun z ↦ F (convexBranchInv τ l r i z) /
      ENNReal.ofReal (unitRightDeriv τ (convexBranchInv τ l r i z))) y
  have hG_meas : Measurable G :=
    Measurable.tsum fun i ↦ hbranch.measurable_branchTerm_ennreal hF_meas i
  have hG_int_eq : ∀ {A : Set ℝ}, MeasurableSet A →
      ∫⁻ y in A, G y ∂μ₀ = ∫⁻ x in τ ⁻¹' A, F x ∂μ₀ := fun hA ↦
    (hbranch.lintegral_preimage_eq_branch_tsum hA hF_meas).symm
  have hG_lint_lt_top : ∫⁻ y, G y ∂μ₀ < ∞ := by
    rw [← setLIntegral_univ, hG_int_eq MeasurableSet.univ, preimage_univ, setLIntegral_univ]
    exact (lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hfpos_nn x)] :
      ∫⁻ x, F x ∂μ₀ = ∫⁻ x, ‖fpos x‖ₑ ∂μ₀) ▸ hfpos_int.hasFiniteIntegral
  have hG_ae_ofReal : G =ᵐ[μ₀] fun y ↦ ENNReal.ofReal (convexBranchSum τ l r fpos y) := by
    filter_upwards [ae_lt_top hG_meas hG_lint_lt_top.ne] with y hy_top
    have htoReal : (G y).toReal = convexBranchSum τ l r fpos y := by
      rw [convexBranchSum_def, show G y = ∑' i : ι, ENNReal.ofReal
          ((τ '' Set.Ico (l i) (r i)).indicator
            (fun z ↦ fpos (convexBranchInv τ l r i z) /
              unitRightDeriv τ (convexBranchInv τ l r i z)) y) from
        tsum_congr fun i ↦ (branchTerm_ofReal_eq hbranch F (fun _ _ ↦ rfl) i y).symm,
        ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
      exact tsum_congr fun i ↦ ENNReal.toReal_ofReal
        (convexBranchTerm_nonneg hbranch (fun x _ ↦ hfpos_nn x) i y)
    rw [← htoReal, ENNReal.ofReal_toReal hy_top.ne]
  have hsum_ae_meas : AEStronglyMeasurable (convexBranchSum τ l r fpos) μ₀ :=
    hG_meas.ennreal_toReal.aestronglyMeasurable.congr (hG_ae_ofReal.mono fun y hy ↦ by
      dsimp only
      rw [hy, ENNReal.toReal_ofReal (convexBranchSum_nonneg hbranch (fun x _ ↦ hfpos_nn x) y)])
  have hsum_int : Integrable (convexBranchSum τ l r fpos) μ₀ := ⟨hsum_ae_meas, by
    rw [HasFiniteIntegral]
    exact (lintegral_congr fun y ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (convexBranchSum_nonneg hbranch (fun x _ ↦ hfpos_nn x) y)] :
        ∫⁻ y, ‖convexBranchSum τ l r fpos y‖ₑ ∂μ₀ =
          ∫⁻ y, ENNReal.ofReal (convexBranchSum τ l r fpos y) ∂μ₀) ▸
      (lintegral_congr_ae hG_ae_ofReal.symm) ▸ hG_lint_lt_top⟩
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _) hsum_int
    fun A hA _ ↦ ?_
  have h_l : ∫ y in A, (frobeniusPerron τ hτ f : ℝ → ℝ) y ∂μ₀ =
      (∫⁻ x in τ ⁻¹' A, F x ∂μ₀).toReal := by
    rw [setIntegral_frobeniusPerron f hA,
      integral_congr_ae (ae_restrict_of_ae hfpos_ae.symm),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hfpos_nn)
        hfpos_meas.aestronglyMeasurable]
  have h_r : ∫ y in A, convexBranchSum τ l r fpos y ∂μ₀ = (∫⁻ y in A, G y ∂μ₀).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (convexBranchSum_nonneg hbranch (fun x _ ↦ hfpos_nn x)))
      hsum_ae_meas.restrict]
    exact congrArg ENNReal.toReal (lintegral_congr_ae (ae_restrict_of_ae hG_ae_ofReal.symm))
  rw [h_l, h_r, hG_int_eq hA]

/-- Summability of the convex branch series at every $x \in (0, 1]$ when $f_0 \ge 0$ is antitone
on $[0, 1]$. -/
theorem summable_convexBranchSum_of_mem_Ioc {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}
    (hbranch : IsCountableConvexBranchMap ι l r τ) {f₀ : ℝ → ℝ}
    (hf₀_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x)
    (hf₀_anti : AntitoneOn f₀ (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    Summable fun i : ι ↦ (τ '' Set.Ico (l i) (r i)).indicator
      (fun y ↦ f₀ (convexBranchInv τ l r i y) / unitRightDeriv τ (convexBranchInv τ l r i y))
      x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · simp only [Set.indicator_of_notMem (hbranch.notMem_image_Ico_one _)]; exact summable_zero
  let f₁ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f₀
  have hf₁_meas : Measurable f₁ := by
    have hneg : Measurable (-f₁) :=
      MonotoneOn.measurable_of_eq_const (a := 0) (b := 1) (c := 0)
        (fun u hu v hv huv ↦ by
          simp only [Pi.neg_apply, f₁, Set.indicator_of_mem (Ioo_subset_Icc_self hu),
            Set.indicator_of_mem (Ioo_subset_Icc_self hv), neg_le_neg_iff]
          exact hf₀_anti (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv)
        (fun u hu ↦ by
          have hu' : u ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
            hu.elim (fun h1 ↦ not_lt_of_ge hm.1 h1) (fun h2 ↦ not_lt_of_ge hm.2 h2)
          simp [f₁, Set.indicator_of_notMem hu'])
    simpa only [neg_neg] using hneg.neg
  let F₁ : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f₁ z)
  have hF₁_meas : Measurable F₁ := hf₁_meas.ennreal_ofReal
  let gᵢ : ι → ℝ → ℝ := fun i ↦ (τ '' Set.Ico (l i) (r i)).indicator
    fun z ↦ f₀ (convexBranchInv τ l r i z) / unitRightDeriv τ (convexBranchInv τ l r i z)
  refine summable_of_sum_le (fun i ↦ convexBranchTerm_nonneg hbranch hf₀_nn i x) (c := f₀ 0 / x)
    fun s ↦ ?_
  have hgᵢ_ennreal : ∀ i y, ENNReal.ofReal (gᵢ i y) = (τ '' Set.Ico (l i) (r i)).indicator
      (fun z ↦ F₁ (convexBranchInv τ l r i z) /
        ENNReal.ofReal (unitRightDeriv τ (convexBranchInv τ l r i z))) y :=
    branchTerm_ofReal_eq hbranch F₁ fun z hz ↦ by simp [F₁, f₁, Set.indicator_of_mem hz]
  have hgᵢ_meas : ∀ i, Measurable (fun y ↦ ENNReal.ofReal (gᵢ i y)) := fun i ↦ by
    simpa only [hgᵢ_ennreal i] using hbranch.measurable_branchTerm_ennreal hF₁_meas i
  have h_restrict_eq : (volume.restrict (Set.Icc (0 : ℝ) 1)).restrict (Set.Ioo 0 x) =
      volume.restrict (Set.Ioo 0 x) := by
    rw [Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hx_lt.le))]
  have h_term_le : ENNReal.ofReal x * ∑ i ∈ s, ENNReal.ofReal (gᵢ i x) ≤ ENNReal.ofReal (f₀ 0) :=
    calc ENNReal.ofReal x * ∑ i ∈ s, ENNReal.ofReal (gᵢ i x)
        = ∑ i ∈ s, ENNReal.ofReal x * ENNReal.ofReal (gᵢ i x) := Finset.mul_sum _ _ _
      _ = ∑ i ∈ s, ∫⁻ _ in Set.Ioo 0 x, ENNReal.ofReal (gᵢ i x) ∂volume :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
      _ ≤ ∑ i ∈ s, ∫⁻ y in Set.Ioo 0 x, ENNReal.ofReal (gᵢ i y) ∂volume :=
          Finset.sum_le_sum fun i _ ↦ setLIntegral_mono_ae (hgᵢ_meas i).aemeasurable.restrict
            (ae_of_all _ fun y hy ↦ ENNReal.ofReal_le_ofReal (convexBranchTerm_antitoneOn hbranch
              hf₀_nn hf₀_anti i ⟨hy.1.le, hy.2.le.trans hx_lt.le⟩ ⟨hx.1.le, hx.2⟩ hy.2.le))
      _ ≤ ∑' i : ι, ∫⁻ y in Set.Ioo 0 x, ENNReal.ofReal (gᵢ i y) ∂volume := sum_le_tsum s
      _ = ∫⁻ y in Set.Ioo 0 x, ∑' i : ι, ENNReal.ofReal (gᵢ i y) ∂volume :=
          (lintegral_tsum fun i ↦ (hgᵢ_meas i).aemeasurable.restrict).symm
      _ = ∫⁻ y in Set.Ioo 0 x, ∑' i : ι, (τ '' Set.Ico (l i) (r i)).indicator
            (fun z ↦ F₁ (convexBranchInv τ l r i z) /
              ENNReal.ofReal (unitRightDeriv τ (convexBranchInv τ l r i z)))
            y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) :=
          h_restrict_eq ▸ setLIntegral_congr_fun measurableSet_Ioo
            fun y _ ↦ tsum_congr fun i ↦ hgᵢ_ennreal i y
      _ = ∫⁻ z in τ ⁻¹' Set.Ioo 0 x, F₁ z ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) :=
          (hbranch.lintegral_preimage_eq_branch_tsum measurableSet_Ioo hF₁_meas).symm
      _ ≤ ∫⁻ z in Set.Icc (0 : ℝ) 1, F₁ z ∂volume := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (f₀ 0) ∂volume :=
          setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun z hz ↦ by
            simp only [F₁, f₁, Set.indicator_of_mem hz]
            exact ENNReal.ofReal_le_ofReal (hf₀_anti ⟨le_rfl, zero_le_one⟩ hz hz.1))
      _ = ENNReal.ofReal (f₀ 0) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  have h_fin_le : ∑ i ∈ s, ENNReal.ofReal (gᵢ i x) ≤ ENNReal.ofReal (f₀ 0 / x) := by
    rw [ENNReal.ofReal_div_of_pos hx.1, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hx.1)) (Or.inl ENNReal.ofReal_ne_top)]
    rwa [mul_comm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ convexBranchTerm_nonneg hbranch hf₀_nn i x)]
    at h_fin_le
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (hf₀_nn 0 ⟨le_rfl, zero_le_one⟩) hx.1.le)).mp
    h_fin_le

/-- For $f_0 \ge 0$ antitone on $[0, 1]$, `convexBranchSum τ l r f₀` is antitone on
$(0, 1]$ without any extra summability assumption. -/
theorem antitoneOn_convexBranchSum_Ioc {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}
    (hbranch : IsCountableConvexBranchMap ι l r τ) {f₀ : ℝ → ℝ}
    (hf₀_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x)
    (hf₀_anti : AntitoneOn f₀ (Set.Icc (0 : ℝ) 1)) :
    AntitoneOn (convexBranchSum τ l r f₀) (Set.Ioc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [convexBranchSum_def, convexBranchSum_def]
  exact (summable_convexBranchSum_of_mem_Ioc hbranch hf₀_nn hf₀_anti hy).tsum_le_tsum
    (fun i ↦ convexBranchTerm_antitoneOn hbranch hf₀_nn hf₀_anti i
      (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy) hxy)
    (summable_convexBranchSum_of_mem_Ioc hbranch hf₀_nn hf₀_anti hx)

/-- For $f_0 \ge 0$ antitone on $[0, 1]$ with $\sum_i f_0(l_i) / \tau'_+(l_i) < \infty$,
`convexBranchSum τ l r f₀` is antitone on all of $[0, 1]$. -/
theorem antitoneOn_convexBranchSum {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}
    (hbranch : IsCountableConvexBranchMap ι l r τ) {f₀ : ℝ → ℝ}
    (hf₀_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x)
    (hf₀_anti : AntitoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hsumm : Summable fun i : ι ↦ f₀ (l i) / unitRightDeriv τ (l i)) :
    AntitoneOn (convexBranchSum τ l r f₀) (Set.Icc (0 : ℝ) 1) := by
  have hsumm_all : ∀ x ∈ Set.Icc (0 : ℝ) 1, Summable fun i : ι ↦
      (τ '' Set.Ico (l i) (r i)).indicator
        (fun y ↦ f₀ (convexBranchInv τ l r i y) / unitRightDeriv τ (convexBranchInv τ l r i y))
        x := fun x hx ↦
    Summable.of_nonneg_of_le (fun i ↦ convexBranchTerm_nonneg hbranch hf₀_nn i x) (fun i ↦ by
      have h0_mem : (0 : ℝ) ∈ τ '' Set.Ico (l i) (r i) :=
        ⟨l i, ⟨le_rfl, (hbranch.subset_unitInterval i).2.1⟩, (hbranch.branch_spec i).2.2.1⟩
      have hle :=
        convexBranchTerm_antitoneOn hbranch hf₀_nn hf₀_anti i ⟨le_rfl, zero_le_one⟩ hx hx.1
      rwa [Set.indicator_of_mem h0_mem, hbranch.convexBranchInv_zero i] at hle) hsumm
  intro x hx y hy hxy
  rw [convexBranchSum_def, convexBranchSum_def]
  exact (hsumm_all y hy).tsum_le_tsum
    (fun i ↦ convexBranchTerm_antitoneOn hbranch hf₀_nn hf₀_anti i hx hy hxy) (hsumm_all x hx)

/-- Uniform upper bound `convexBranchSum τ l r f₀ x ≤ ∑' i, f₀ (l i) / unitRightDeriv τ (l i)`
for all $x \in [0, 1]$ when $f_0 \ge 0$ is antitone on $[0, 1]$ and the series at $0$ is
summable. -/
theorem convexBranchSum_le_tsum {ι : Type*} [Countable ι] {l r : ι → ℝ} {τ : ℝ → ℝ}
    (hbranch : IsCountableConvexBranchMap ι l r τ) {f₀ : ℝ → ℝ}
    (hf₀_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₀ x)
    (hf₀_anti : AntitoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hsumm : Summable fun i : ι ↦ f₀ (l i) / unitRightDeriv τ (l i))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    convexBranchSum τ l r f₀ x ≤ ∑' i : ι, f₀ (l i) / unitRightDeriv τ (l i) :=
  (antitoneOn_convexBranchSum hbranch hf₀_nn hf₀_anti hsumm ⟨le_rfl, zero_le_one⟩ hx hx.1).trans_eq
    (hbranch.convexBranchSum_zero_eq_tsum f₀)

end ConvexBranch

end MeasureTheory

end PaperLib
