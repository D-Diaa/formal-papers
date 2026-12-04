module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ParabolicDisintegration
public import PaperLib.LinearAlgebra.Projectivization.RealLineTopology

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Teichmüller Geodesic Flow, Spherical Spectral Gap, and Exponential Mixing Foundations

Foundational definitions and standard-axiom results for $\mathrm{SL}_2(\mathbb{R})$ geodesic
dynamics, $\mathrm{SO}(2)$-spherical observables, $L^2$ spectral gaps, exponential decay of
correlations, $\mathrm{SO}(2)$-ergodicity, and Kontsevich–Zorich cocycle norm envelopes:

1. **Canonical $\mathrm{SL}_2(\mathbb{R})$ one-parameter subgroups and geodesic flow**:
   reuses the diagonal geodesic subgroup `Dynamics.sl2Geodesic` (aliased as
   `Dynamics.teichGeodesicMat`) and the planar rotation subgroup `Dynamics.sl2Rotation`
   (aliased as `Dynamics.so2RotMat`), establishes periodicity and bundled homomorphism APIs, and
   defines the geodesic flow `Dynamics.sl2GeodesicFlow` and $\mathrm{SO}(2)$-invariance
   `Dynamics.IsSO2Invariant` on any $\mathrm{SL}_2(\mathbb{R})$-space.
2. **Flow correlations and Cauchy–Schwarz bound**: defines `Dynamics.flowCorrelation`, proves
   linearity/centering identities (`flowCorrelation_const_left`, `flowCorrelation_const_right`,
   `flowCorrelation_zero_mean_left`, `flowCorrelation_zero_mean_right`,
   `flowCorrelation_sub_const`), and proves the $L^2$ Cauchy–Schwarz correlation bound
   `Dynamics.abs_flowCorrelation_le_eLpNorm_mul`.
3. **$L^2$ spherical spectral gap, strong mixing, and $\mathrm{SO}(2)$-ergodicity**: defines
   `Dynamics.HasSL2SphericalSpectralGap` and proves under standard Lean axioms that any
   $\mathrm{SL}_2(\mathbb{R})$-invariant probability measure with an $L^2$ spherical spectral gap
   satisfies exponential mixing for general $\mathrm{SO}(2)$-invariant $L^2$ observables
   (`Dynamics.HasSL2SphericalSpectralGap.exponential_mixing_general`), strong mixing on
   $\mathrm{SO}(2)$-invariant $L^2$ observables
   (`Dynamics.HasSL2SphericalSpectralGap.tendsto_flowCorrelation_zero`), and
   $\mathrm{SO}(2)$-ergodicity (`Dynamics.HasSL2SphericalSpectralGap.ae_eq_const_of_invariant`).
4. **Kontsevich–Zorich cocycle norm envelope bridge and non-vacuity/sharpness witnesses**:
   connects `Dynamics.sl2GeodesicFlow` to `Dynamics.IsCocycleNormEnvelope`, constructs positive
   witnesses on `PUnit` and on the uncountable real projective line $\mathbb{R}\mathbb{P}^1$
   (via transitivity of $\mathrm{SO}(2)$ on $\mathbb{R}\mathbb{P}^1$), and constructs a negative
   sharpness witness on `Fin 2` with the trivial $\mathrm{SL}_2(\mathbb{R})$ action and uniform
   probability measure.

## Main declarations

- `Dynamics.teichGeodesicMat`, `Dynamics.so2RotMat`, `Dynamics.so2RotMat_two_pi`,
  `Dynamics.so2RotMat_add_two_pi`, `Dynamics.so2RotHom`, `Dynamics.so2RotHom_def`,
  `Dynamics.so2RotHom_ofAdd`.
- `Dynamics.sl2GeodesicFlow`, `Dynamics.sl2GeodesicFlow_def`, `Dynamics.sl2GeodesicFlow_apply`,
  `Dynamics.sl2GeodesicFlow_zero`, `Dynamics.sl2GeodesicFlow_add`,
  `Dynamics.continuous_sl2GeodesicFlow`, `Dynamics.measurePreserving_sl2GeodesicFlow`.
- `Dynamics.IsSO2Invariant`, `Dynamics.isSO2Invariant_def`, `Dynamics.isSO2Invariant_iff`,
  `Dynamics.isSO2Invariant_const`, `Dynamics.IsSO2Invariant.add`, `Dynamics.IsSO2Invariant.smul`,
  `Dynamics.IsSO2Invariant.sub`, `Dynamics.IsSO2Invariant.sub_const`,
  `Dynamics.IsSO2Invariant.comp_so2RotMat`.
- `Dynamics.flowCorrelation`, `Dynamics.flowCorrelation_def`,
  `Dynamics.flowCorrelation_const_left`, `Dynamics.flowCorrelation_const_right`,
  `Dynamics.flowCorrelation_zero_mean_left`, `Dynamics.flowCorrelation_zero_mean_right`,
  `Dynamics.flowCorrelation_sub_const`, `Dynamics.abs_flowCorrelation_le_eLpNorm_mul`.
- `Dynamics.HasSL2SphericalSpectralGap`, `Dynamics.hasSL2SphericalSpectralGap_def`,
  `Dynamics.hasSL2SphericalSpectralGap_iff`,
  `Dynamics.HasSL2SphericalSpectralGap.exponential_mixing_general`,
  `Dynamics.HasSL2SphericalSpectralGap.tendsto_flowCorrelation_zero`,
  `Dynamics.HasSL2SphericalSpectralGap.ae_eq_const_of_invariant`.
- `Dynamics.isCocycleNormEnvelope_sl2GeodesicFlow_clmMaxOne`,
  `Dynamics.isCocycleNormEnvelope_sl2GeodesicFlow_opNorm`,
  `Dynamics.hasSL2SphericalSpectralGap_dirac_unit`,
  `Dynamics.so2RotMat_smul_infty_surjective`,
  `Dynamics.IsSO2Invariant.eq_const_on_projRealLine`,
  `Dynamics.hasSL2SphericalSpectralGap_projRealLine`,
  `Dynamics.not_hasSL2SphericalSpectralGap_twoPoint_uniform`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Dynamics ENNReal LinearAlgebra.Projectivization MatrixGroups NNReal Pointwise

namespace Dynamics

/-! ### 1. Canonical $\mathrm{SL}_2(\mathbb{R})$ one-parameter subgroups and geodesic flow -/

section OneParamSubgroups

/-- Canonical diagonal Teichmüller geodesic one-parameter subgroup
$g_t = \mathrm{diag}(e^t, e^{-t}) \in \mathrm{SL}_2(\mathbb{R})$, reusing `Dynamics.sl2Geodesic`. -/
noncomputable abbrev teichGeodesicMat (t : ℝ) : SL(2, ℝ) := sl2Geodesic t

/-- Canonical planar rotation one-parameter subgroup
$r_\theta = \bigl(\begin{smallmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta
\end{smallmatrix}\bigr) \in \mathrm{SL}_2(\mathbb{R})$, reusing `Dynamics.sl2Rotation`. -/
noncomputable abbrev so2RotMat (θ : ℝ) : SL(2, ℝ) := sl2Rotation θ

/-- Full-turn periodicity $r_{2\pi} = 1$ in $\mathrm{SL}_2(\mathbb{R})$. -/
@[simp, grind =] theorem so2RotMat_two_pi : so2RotMat (2 * Real.pi) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Periodicity $r_{\theta + 2\pi} = r_\theta$ for planar rotations in
$\mathrm{SL}_2(\mathbb{R})$. -/
@[simp, grind =] theorem so2RotMat_add_two_pi (θ : ℝ) :
    so2RotMat (θ + 2 * Real.pi) = so2RotMat θ := by
  change sl2Rotation (θ + 2 * Real.pi) = so2RotMat θ
  rw [sl2Rotation_add]
  change so2RotMat θ * so2RotMat (2 * Real.pi) = so2RotMat θ
  rw [so2RotMat_two_pi, mul_one]

/-- Subtraction law $r_{\theta_1 - \theta_2} = r_{\theta_1} r_{\theta_2}^{-1}$ for planar
rotations in $\mathrm{SL}_2(\mathbb{R})$. -/
@[simp, grind =] lemma so2RotMat_sub (θ₁ θ₂ : ℝ) :
    so2RotMat (θ₁ - θ₂) = so2RotMat θ₁ * (so2RotMat θ₂)⁻¹ := by
  change sl2Rotation (θ₁ - θ₂) = sl2Rotation θ₁ * (sl2Rotation θ₂)⁻¹
  rw [sub_eq_add_neg, sl2Rotation_add, sl2Rotation_neg]

/-- Bundled one-parameter group homomorphism
$\mathrm{Multiplicative}\,\mathbb{R} \to* \mathrm{SL}_2(\mathbb{R})$ for $\mathrm{SO}(2)$
rotations. -/
noncomputable def so2RotHom : Multiplicative ℝ →* SL(2, ℝ) where
  toFun θ := so2RotMat (Multiplicative.toAdd θ)
  map_one' := sl2Rotation_zero
  map_mul' θ₁ θ₂ := sl2Rotation_add (Multiplicative.toAdd θ₁) (Multiplicative.toAdd θ₂)

/-- Definitional expansion of `Dynamics.so2RotHom`. -/
lemma so2RotHom_def (θ : Multiplicative ℝ) :
    so2RotHom θ = so2RotMat (Multiplicative.toAdd θ) := by rw [so2RotHom]; rfl

/-- Evaluation of `Dynamics.so2RotHom` on `Multiplicative.ofAdd θ`. -/
@[simp, grind =] lemma so2RotHom_ofAdd (θ : ℝ) :
    so2RotHom (Multiplicative.ofAdd θ) = so2RotMat θ := by
  rw [so2RotHom_def, toAdd_ofAdd]

end OneParamSubgroups

section GeodesicFlowAndSO2

variable {Y : Type*} [MulAction SL(2, ℝ) Y]

/-- The **$\mathrm{SL}_2(\mathbb{R})$ geodesic flow** $\phi_t(y) = g_t \cdot y$ induced by the
diagonal subgroup $g_t = \mathrm{diag}(e^t, e^{-t})$ on any $\mathrm{SL}_2(\mathbb{R})$-space
`Y`. -/
noncomputable def sl2GeodesicFlow (t : ℝ) (y : Y) : Y :=
  teichGeodesicMat t • y

/-- Definitional unfolding of `Dynamics.sl2GeodesicFlow`. -/
lemma sl2GeodesicFlow_def (t : ℝ) (y : Y) :
    sl2GeodesicFlow t y = teichGeodesicMat t • y := by rw [sl2GeodesicFlow]

/-- Evaluation formula for `Dynamics.sl2GeodesicFlow`. -/
@[simp, grind =] lemma sl2GeodesicFlow_apply (t : ℝ) (y : Y) :
    sl2GeodesicFlow t y = teichGeodesicMat t • y := by rw [sl2GeodesicFlow]

/-- Time-zero identity law $\phi_0(y) = y$ for `Dynamics.sl2GeodesicFlow`. -/
@[grind =] theorem sl2GeodesicFlow_zero (y : Y) :
    sl2GeodesicFlow 0 y = y := by
  simp [sl2GeodesicFlow_apply]

/-- Flow composition law $\phi_{s + t}(y) = \phi_s(\phi_t(y))$ for `Dynamics.sl2GeodesicFlow`. -/
theorem sl2GeodesicFlow_add (s t : ℝ) (y : Y) :
    sl2GeodesicFlow (s + t) y = sl2GeodesicFlow s (sl2GeodesicFlow t y) := by
  simp [sl2GeodesicFlow_apply, sl2Geodesic_add, mul_smul]

/-- Commuted flow composition law $\phi_{s + t}(y) = \phi_t(\phi_s(y))$ for
`Dynamics.sl2GeodesicFlow`. -/
theorem sl2GeodesicFlow_add_comm (s t : ℝ) (y : Y) :
    sl2GeodesicFlow (s + t) y = sl2GeodesicFlow t (sl2GeodesicFlow s y) := by
  rw [add_comm, sl2GeodesicFlow_add]

/-- Time-reversal identity $\phi_{-t}(\phi_t(y)) = y$ for `Dynamics.sl2GeodesicFlow`. -/
@[grind =] theorem sl2GeodesicFlow_neg_apply (t : ℝ) (y : Y) :
    sl2GeodesicFlow (-t) (sl2GeodesicFlow t y) = y := by
  rw [← sl2GeodesicFlow_add, neg_add_cancel, sl2GeodesicFlow_zero]

/-- Joint continuity of `(t, y) ↦ sl2GeodesicFlow t y` when the $\mathrm{SL}_2(\mathbb{R})$-action
on `Y` is jointly continuous. -/
theorem continuous_sl2GeodesicFlow [TopologicalSpace Y] [ContinuousSMul SL(2, ℝ) Y] :
    Continuous (Function.uncurry (sl2GeodesicFlow : ℝ → Y → Y)) := by
  change Continuous fun p : ℝ × Y ↦ sl2Geodesic p.1 • p.2
  exact (continuous_sl2Geodesic.comp continuous_fst).smul continuous_snd

/-- Continuity of the time-$t$ map `sl2GeodesicFlow t` when the
$\mathrm{SL}_2(\mathbb{R})$-action on `Y` is jointly continuous. -/
theorem continuous_sl2GeodesicFlow_const [TopologicalSpace Y] [ContinuousSMul SL(2, ℝ) Y]
    (t : ℝ) : Continuous (sl2GeodesicFlow t : Y → Y) := by
  change Continuous fun y : Y ↦ sl2Geodesic t • y
  exact continuous_const_smul (sl2Geodesic t)

/-- For any $\mathrm{SL}_2(\mathbb{R})$-invariant measure `ν` with measurable scalar
multiplication, the time-$t$ geodesic flow map `sl2GeodesicFlow t` is measure-preserving. -/
theorem measurePreserving_sl2GeodesicFlow [MeasurableSpace Y] (ν : Measure Y)
    [SMulInvariantMeasure SL(2, ℝ) Y ν] [MeasurableConstSMul SL(2, ℝ) Y] (t : ℝ) :
    MeasurePreserving (sl2GeodesicFlow t) ν ν where
  measurable := measurable_const_smul (teichGeodesicMat t)
  map_eq := by
    refine Measure.ext fun s hs ↦ ?_
    change (Measure.map (fun y : Y ↦ teichGeodesicMat t • y) ν) s = ν s
    rw [Measure.map_apply (measurable_const_smul (teichGeodesicMat t)) hs]
    exact SMulInvariantMeasure.measure_preimage_smul (teichGeodesicMat t) hs

/-- Predicate that a real-valued observable $f : Y \to \mathbb{R}$ is **$\mathrm{SO}(2)$-invariant**
(spherical), i.e. $f(r_\theta \cdot y) = f(y)$ for all $\theta \in \mathbb{R}$ and $y \in Y$. -/
def IsSO2Invariant (f : Y → ℝ) : Prop :=
  ∀ (θ : ℝ) (y : Y), f (so2RotMat θ • y) = f y

/-- Definitional unfolding of `Dynamics.IsSO2Invariant`. -/
lemma isSO2Invariant_def (f : Y → ℝ) :
    IsSO2Invariant f = ∀ (θ : ℝ) (y : Y), f (so2RotMat θ • y) = f y := by rw [IsSO2Invariant]

/-- Logical characterization of `Dynamics.IsSO2Invariant`. -/
@[simp, grind =] lemma isSO2Invariant_iff {f : Y → ℝ} :
    IsSO2Invariant f ↔ ∀ (θ : ℝ) (y : Y), f (so2RotMat θ • y) = f y := by rw [isSO2Invariant_def]

/-- Every constant observable is $\mathrm{SO}(2)$-invariant. -/
theorem isSO2Invariant_const (c : ℝ) : IsSO2Invariant (fun _ : Y ↦ c) :=
  fun _ _ ↦ rfl

/-- Pointwise sum of two $\mathrm{SO}(2)$-invariant observables is $\mathrm{SO}(2)$-invariant. -/
theorem IsSO2Invariant.add {f g : Y → ℝ} (hf : IsSO2Invariant f) (hg : IsSO2Invariant g) :
    IsSO2Invariant (fun y ↦ f y + g y) :=
  fun θ y ↦ by dsimp only; rw [hf θ y, hg θ y]

/-- Scalar multiple of an $\mathrm{SO}(2)$-invariant observable is $\mathrm{SO}(2)$-invariant. -/
theorem IsSO2Invariant.smul {f : Y → ℝ} (c : ℝ) (hf : IsSO2Invariant f) :
    IsSO2Invariant (fun y ↦ c * f y) :=
  fun θ y ↦ by dsimp only; rw [hf θ y]

/-- Pointwise negation of an $\mathrm{SO}(2)$-invariant observable is $\mathrm{SO}(2)$-invariant. -/
theorem IsSO2Invariant.neg {f : Y → ℝ} (hf : IsSO2Invariant f) :
    IsSO2Invariant (fun y ↦ -f y) :=
  fun θ y ↦ by dsimp only; rw [hf θ y]

/-- Pointwise difference of two $\mathrm{SO}(2)$-invariant observables is
$\mathrm{SO}(2)$-invariant. -/
theorem IsSO2Invariant.sub {f g : Y → ℝ} (hf : IsSO2Invariant f) (hg : IsSO2Invariant g) :
    IsSO2Invariant (fun y ↦ f y - g y) :=
  fun θ y ↦ by dsimp only; rw [hf θ y, hg θ y]

/-- Subtracting a constant from an $\mathrm{SO}(2)$-invariant observable preserves
$\mathrm{SO}(2)$-invariance. -/
theorem IsSO2Invariant.sub_const {f : Y → ℝ} (hf : IsSO2Invariant f) (c : ℝ) :
    IsSO2Invariant (fun y ↦ f y - c) :=
  hf.sub (isSO2Invariant_const c)

/-- Precomposing an $\mathrm{SO}(2)$-invariant observable with a rotation $r_{\theta_0}$ preserves
$\mathrm{SO}(2)$-invariance. -/
theorem IsSO2Invariant.comp_so2RotMat {f : Y → ℝ} (hf : IsSO2Invariant f) (θ₀ : ℝ) :
    IsSO2Invariant (fun y ↦ f (so2RotMat θ₀ • y)) :=
  fun θ y ↦ by
    dsimp only
    rw [← mul_smul, ← sl2Rotation_add, add_comm, sl2Rotation_add, mul_smul, hf θ]

end GeodesicFlowAndSO2

/-! ### 2. Flow correlations and the $L^2$ Cauchy–Schwarz correlation bound -/

section FlowCorrelation

variable {Y : Type*} [MeasurableSpace Y]

/-- The **time-$t$ flow correlation** of two real-valued observables $f, g : Y \to \mathbb{R}$
along a flow $\phi : \mathbb{R} \to Y \to Y$ with respect to a measure $\nu$:
$$\mathrm{Cor}_{\phi, \nu}(f, g; t) = \int_Y f(\phi_t(y))\,g(y)\,\mathrm{d}\nu(y) -
  \Bigl(\int_Y f(y)\,\mathrm{d}\nu(y)\Bigr)\Bigl(\int_Y g(y)\,\mathrm{d}\nu(y)\Bigr).$$ -/
noncomputable def flowCorrelation (φ : ℝ → Y → Y) (ν : Measure Y)
    (f g : Y → ℝ) (t : ℝ) : ℝ :=
  ∫ y, f (φ t y) * g y ∂ν - (∫ y, f y ∂ν) * (∫ y, g y ∂ν)

/-- Definitional expansion of `Dynamics.flowCorrelation`. -/
lemma flowCorrelation_def (φ : ℝ → Y → Y) (ν : Measure Y) (f g : Y → ℝ) (t : ℝ) :
    flowCorrelation φ ν f g t =
      ∫ y, f (φ t y) * g y ∂ν - (∫ y, f y ∂ν) * (∫ y, g y ∂ν) := by rw [flowCorrelation]

/-- Flow correlation vanishes when the left observable is constant on a probability space. -/
theorem flowCorrelation_const_left (φ : ℝ → Y → Y) (ν : Measure Y) [IsProbabilityMeasure ν]
    (c : ℝ) (g : Y → ℝ) (t : ℝ) :
    flowCorrelation φ ν (fun _ ↦ c) g t = 0 := by
  simp [flowCorrelation_def, integral_const_mul]

/-- Flow correlation vanishes when the right observable is constant along a measure-preserving
flow on a probability space. -/
theorem flowCorrelation_const_right {φ : ℝ → Y → Y} {ν : Measure Y} [IsProbabilityMeasure ν]
    {t : ℝ} (hmp : MeasurePreserving (φ t) ν ν) (f : Y → ℝ) (hf : AEMeasurable f ν) (c : ℝ) :
    flowCorrelation φ ν f (fun _ ↦ c) t = 0 := by
  have hf_map : AEStronglyMeasurable f (Measure.map (φ t) ν) :=
    hmp.map_eq.symm ▸ hf.aestronglyMeasurable
  rw [flowCorrelation_def, integral_mul_const, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_smul, ← integral_map hmp.measurable.aemeasurable hf_map,
    hmp.map_eq, sub_self]

/-- When $f$ has zero mean under $\nu$, `Dynamics.flowCorrelation` reduces to the uncentered
inner product $\int_Y f(\phi_t(y))\,g(y)\,\mathrm{d}\nu(y)$. -/
theorem flowCorrelation_zero_mean_left {φ : ℝ → Y → Y} {ν : Measure Y} {f : Y → ℝ}
    (hf : ∫ y, f y ∂ν = 0) (g : Y → ℝ) (t : ℝ) :
    flowCorrelation φ ν f g t = ∫ y, f (φ t y) * g y ∂ν := by
  simp [flowCorrelation_def, hf]

/-- When $g$ has zero mean under $\nu$, `Dynamics.flowCorrelation` reduces to the uncentered
inner product $\int_Y f(\phi_t(y))\,g(y)\,\mathrm{d}\nu(y)$. -/
theorem flowCorrelation_zero_mean_right {φ : ℝ → Y → Y} {ν : Measure Y} (f : Y → ℝ)
    {g : Y → ℝ} (hg : ∫ y, g y ∂ν = 0) (t : ℝ) :
    flowCorrelation φ ν f g t = ∫ y, f (φ t y) * g y ∂ν := by
  simp [flowCorrelation_def, hg]

/-- **Mean-centering identity**: for any measure-preserving map $\phi_t$ on a probability space
$(Y, \nu)$ and $f, g \in L^2(\nu)$, subtracting the means $\bar f = \int f\,\mathrm{d}\nu$ and
$\bar g = \int g\,\mathrm{d}\nu$ leaves the flow correlation invariant:
$$\mathrm{Cor}_{\phi, \nu}(f - \bar f, g - \bar g; t) = \mathrm{Cor}_{\phi, \nu}(f, g; t).$$ -/
theorem flowCorrelation_sub_const {φ : ℝ → Y → Y} {ν : Measure Y} [IsProbabilityMeasure ν]
    {t : ℝ} (hmp : MeasurePreserving (φ t) ν ν) {f g : Y → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    flowCorrelation φ ν (fun y ↦ f y - ∫ z, f z ∂ν)
      (fun y ↦ g y - ∫ z, g z ∂ν) t = flowCorrelation φ ν f g t := by
  set mf : ℝ := ∫ z, f z ∂ν
  set mg : ℝ := ∫ z, g z ∂ν
  have hf_int : Integrable f ν := hf.integrable one_le_two
  have hg_int : Integrable g ν := hg.integrable one_le_two
  have hf_comp : MemLp (fun y ↦ f (φ t y)) 2 ν := hf.comp_measurePreserving hmp
  have hf_comp_int : Integrable (fun y ↦ f (φ t y)) ν := hf_comp.integrable one_le_two
  have hfg_int : Integrable (fun y ↦ f (φ t y) * g y) ν := hf_comp.integrable_mul hg
  have hmf0 : ∫ y, (f y - mf) ∂ν = 0 := by
    rw [integral_sub hf_int (integrable_const mf)]
    simp [mf]
  have hf_map : AEStronglyMeasurable f (Measure.map (φ t) ν) :=
    hmp.map_eq.symm ▸ hf.aestronglyMeasurable
  have hf_comp_eq : ∫ y, f (φ t y) ∂ν = mf := by
    calc ∫ y, f (φ t y) ∂ν = ∫ z, f z ∂(Measure.map (φ t) ν) :=
          (integral_map hmp.measurable.aemeasurable hf_map).symm
      _ = mf := by rw [hmp.map_eq]
  rw [flowCorrelation_zero_mean_left hmf0, flowCorrelation_def]
  have h_expand : ∀ y, (f (φ t y) - mf) * (g y - mg) =
      f (φ t y) * g y - mf * g y - f (φ t y) * mg + mf * mg := fun y ↦ by ring
  simp_rw [h_expand]
  have hint1 : Integrable (fun y ↦ f (φ t y) * g y - mf * g y) ν :=
    hfg_int.sub (hg_int.const_mul mf)
  have hint2 : Integrable (fun y ↦ f (φ t y) * g y - mf * g y - f (φ t y) * mg) ν :=
    hint1.sub (hf_comp_int.mul_const mg)
  rw [integral_add hint2 (integrable_const (mf * mg)),
    integral_sub hint1 (hf_comp_int.mul_const mg),
    integral_sub hfg_int (hg_int.const_mul mf),
    integral_const_mul, integral_mul_const, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, hf_comp_eq]
  change (∫ y, f (φ t y) * g y ∂ν - mf * mg) - mf * mg + mf * mg =
    ∫ y, f (φ t y) * g y ∂ν - mf * mg
  ring

/-- **Cauchy–Schwarz correlation bound**: for a measure-preserving flow map $\phi_t$ and
$f, g \in L^2(\nu)$ with $\int f\,\mathrm{d}\nu = 0$,
$$|\mathrm{Cor}_{\phi, \nu}(f, g; t)| \le \|f\|_{L^2(\nu)} \|g\|_{L^2(\nu)}.$$ -/
theorem abs_flowCorrelation_le_eLpNorm_mul {φ : ℝ → Y → Y} {ν : Measure Y}
    {t : ℝ} (hmp : MeasurePreserving (φ t) ν ν) {f g : Y → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hf0 : ∫ y, f y ∂ν = 0) :
    |flowCorrelation φ ν f g t| ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  rw [flowCorrelation_zero_mean_left hf0]
  have hf_comp : MemLp (fun y ↦ f (φ t y)) 2 ν := hf.comp_measurePreserving hmp
  have h_norm_eq : eLpNorm (fun y ↦ f (φ t y)) 2 ν = eLpNorm f 2 ν :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
  have hf_eLp : (∫⁻ y, ‖f (φ t y)‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) = eLpNorm f 2 ν := by
    rw [← h_norm_eq,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf_comp.aestronglyMeasurable]
    norm_num
  have hg_eLp : (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) = eLpNorm g 2 ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]
    norm_num
  have h_holder : ∫⁻ y, ‖f (φ t y)‖ₑ * ‖g y‖ₑ ∂ν ≤ eLpNorm f 2 ν * eLpNorm g 2 ν := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      hf_comp.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
    simpa only [Pi.mul_apply, hf_eLp, hg_eLp] using h1
  have h_cs : ∫ y, ‖f (φ t y)‖ * ‖g y‖ ∂ν ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
    have h1 : ∫ y, ‖f (φ t y) * g y‖ ∂ν = (∫⁻ y, ‖f (φ t y) * g y‖ₑ ∂ν).toReal := by
      simpa only [Pi.mul_apply] using
        integral_norm_eq_lintegral_eNorm (hf_comp.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    have h_int_eq : ∫ y, ‖f (φ t y)‖ * ‖g y‖ ∂ν = (∫⁻ y, ‖f (φ t y)‖ₑ * ‖g y‖ₑ ∂ν).toReal := by
      simp_rw [← norm_mul, ← eNorm_mul]
      exact h1
    rw [h_int_eq, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h_holder
  calc |∫ y, f (φ t y) * g y ∂ν|
      ≤ ∫ y, ‖f (φ t y) * g y‖ ∂ν := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y ↦ f (φ t y) * g y)
    _ = ∫ y, ‖f (φ t y)‖ * ‖g y‖ ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ norm_mul _ _)
    _ ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := h_cs

/-- **Centered Cauchy–Schwarz correlation bound**: for any measure-preserving map $\phi_t$ on a
probability space $(Y, \nu)$ and arbitrary $f, g \in L^2(\nu)$,
$$|\mathrm{Cor}_{\phi, \nu}(f, g; t)| \le \|f - \bar f\|_{L^2(\nu)} \|g - \bar g\|_{L^2(\nu)}.$$ -/
theorem abs_flowCorrelation_le_eLpNorm_sub_mean_mul {φ : ℝ → Y → Y} {ν : Measure Y}
    [IsProbabilityMeasure ν] {t : ℝ} (hmp : MeasurePreserving (φ t) ν ν) {f g : Y → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    |flowCorrelation φ ν f g t| ≤
      (eLpNorm (fun y ↦ f y - ∫ z, f z ∂ν) 2 ν).toReal *
        (eLpNorm (fun y ↦ g y - ∫ z, g z ∂ν) 2 ν).toReal := by
  rw [← flowCorrelation_sub_const hmp hf hg]
  have hf0 : ∫ y, (f y - ∫ z, f z ∂ν) ∂ν = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _)]
    simp
  exact abs_flowCorrelation_le_eLpNorm_mul hmp
    (hf.sub (memLp_const _)) (hg.sub (memLp_const _)) hf0

end FlowCorrelation

/-! ### 3. $L^2$ spherical spectral gap, strong mixing, and $\mathrm{SO}(2)$-ergodicity -/

section SphericalSpectralGap

variable {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]

/-- Predicate that a measure $\nu$ on an $\mathrm{SL}_2(\mathbb{R})$-space $Y$ has an
**$L^2$ spherical spectral gap** (exponential decay of geodesic-flow correlations on mean-zero
$\mathrm{SO}(2)$-invariant $L^2(\nu)$ observables): there exist $\delta > 0$ and $C \ge 0$ such
that for all mean-zero $\mathrm{SO}(2)$-invariant $f, g \in L^2(\nu)$ and all $t \ge 0$,
$$\Bigl|\int_Y f(g_t \cdot y)\,g(y)\,\mathrm{d}\nu(y)\Bigr| \le
  C\,e^{-\delta t}\,\|f\|_{L^2(\nu)}\,\|g\|_{L^2(\nu)}.$$ -/
def HasSL2SphericalSpectralGap (ν : Measure Y) : Prop :=
  ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
    ∀ (f g : Y → ℝ), MemLp f 2 ν → MemLp g 2 ν →
      (∫ y, f y ∂ν = 0) → (∫ y, g y ∂ν = 0) →
      IsSO2Invariant f → IsSO2Invariant g →
      ∀ t : ℝ, 0 ≤ t →
        |∫ y, f (sl2GeodesicFlow t y) * g y ∂ν| ≤
          C * Real.exp (-δ * t) * (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal

/-- Definitional unfolding of `Dynamics.HasSL2SphericalSpectralGap`. -/
lemma hasSL2SphericalSpectralGap_def (ν : Measure Y) :
    HasSL2SphericalSpectralGap ν =
      (∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
        ∀ (f g : Y → ℝ), MemLp f 2 ν → MemLp g 2 ν →
          (∫ y, f y ∂ν = 0) → (∫ y, g y ∂ν = 0) →
          IsSO2Invariant f → IsSO2Invariant g →
          ∀ t : ℝ, 0 ≤ t →
            |∫ y, f (sl2GeodesicFlow t y) * g y ∂ν| ≤
              C * Real.exp (-δ * t) * (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal) := by
  rw [HasSL2SphericalSpectralGap]

/-- Logical characterization of `Dynamics.HasSL2SphericalSpectralGap`. -/
@[simp, grind =] lemma hasSL2SphericalSpectralGap_iff {ν : Measure Y} :
    HasSL2SphericalSpectralGap ν ↔
      ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
        ∀ (f g : Y → ℝ), MemLp f 2 ν → MemLp g 2 ν →
          (∫ y, f y ∂ν = 0) → (∫ y, g y ∂ν = 0) →
          IsSO2Invariant f → IsSO2Invariant g →
          ∀ t : ℝ, 0 ≤ t →
            |∫ y, f (sl2GeodesicFlow t y) * g y ∂ν| ≤
              C * Real.exp (-δ * t) * (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  rw [hasSL2SphericalSpectralGap_def]

/-- **Exponential mixing for general $\mathrm{SO}(2)$-invariant $L^2(\nu)$ observables**: if $\nu$
is an $\mathrm{SL}_2(\mathbb{R})$-invariant probability measure with an $L^2$ spherical spectral
gap, there exist $\delta > 0$ and $C \ge 0$ such that for all (not necessarily mean-zero)
$\mathrm{SO}(2)$-invariant $f, g \in L^2(\nu)$ and all $t \ge 0$,
$$|\mathrm{Cor}_{g_\bullet, \nu}(f, g; t)| \le
  C\,e^{-\delta t}\,\|f - \bar f\|_{L^2(\nu)}\,\|g - \bar g\|_{L^2(\nu)}.$$ -/
theorem HasSL2SphericalSpectralGap.exponential_mixing_general {ν : Measure Y}
    [IsProbabilityMeasure ν] [SMulInvariantMeasure SL(2, ℝ) Y ν]
    [MeasurableConstSMul SL(2, ℝ) Y] (hgap : HasSL2SphericalSpectralGap ν) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ (f g : Y → ℝ), MemLp f 2 ν → MemLp g 2 ν →
        IsSO2Invariant f → IsSO2Invariant g →
        ∀ t : ℝ, 0 ≤ t →
          |flowCorrelation sl2GeodesicFlow ν f g t| ≤
            C * Real.exp (-δ * t) *
              (eLpNorm (fun y ↦ f y - ∫ z, f z ∂ν) 2 ν).toReal *
              (eLpNorm (fun y ↦ g y - ∫ z, g z ∂ν) 2 ν).toReal := by
  obtain ⟨δ, C, hδ, hC, hbound⟩ := hgap
  refine ⟨δ, C, hδ, hC, fun f g hf hg hfSO2 hgSO2 t ht ↦ ?_⟩
  let f₀ : Y → ℝ := fun y ↦ f y - ∫ z, f z ∂ν
  let g₀ : Y → ℝ := fun y ↦ g y - ∫ z, g z ∂ν
  have hf₀_mean : ∫ y, f₀ y ∂ν = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _)]
    simp
  have hg₀_mean : ∫ y, g₀ y ∂ν = 0 := by
    rw [integral_sub (hg.integrable one_le_two) (integrable_const _)]
    simp
  rw [← flowCorrelation_sub_const (measurePreserving_sl2GeodesicFlow ν t) hf hg,
    flowCorrelation_zero_mean_left hf₀_mean]
  exact hbound f₀ g₀ (hf.sub (memLp_const _)) (hg.sub (memLp_const _))
    hf₀_mean hg₀_mean (hfSO2.sub_const _) (hgSO2.sub_const _) t ht

/-- **Strong mixing on $\mathrm{SO}(2)$-invariant $L^2(\nu)$ observables**: under an $L^2$
spherical spectral gap for an $\mathrm{SL}_2(\mathbb{R})$-invariant probability measure $\nu$,
$$\lim_{t \to +\infty} \mathrm{Cor}_{g_\bullet, \nu}(f, g; t) = 0$$
for all $\mathrm{SO}(2)$-invariant $f, g \in L^2(\nu)$. -/
theorem HasSL2SphericalSpectralGap.tendsto_flowCorrelation_zero {ν : Measure Y}
    [IsProbabilityMeasure ν] [SMulInvariantMeasure SL(2, ℝ) Y ν]
    [MeasurableConstSMul SL(2, ℝ) Y] (hgap : HasSL2SphericalSpectralGap ν)
    {f g : Y → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hfSO2 : IsSO2Invariant f) (hgSO2 : IsSO2Invariant g) :
    Tendsto (flowCorrelation sl2GeodesicFlow ν f g) atTop (𝓝 0) := by
  obtain ⟨δ, C, hδ, _, hmix⟩ := hgap.exponential_mixing_general
  let K : ℝ := C * (eLpNorm (fun y ↦ f y - ∫ z, f z ∂ν) 2 ν).toReal *
    (eLpNorm (fun y ↦ g y - ∫ z, g z ∂ν) 2 ν).toReal
  have hexp_lim : Tendsto (fun t : ℝ ↦ K * Real.exp (-δ * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -δ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hmul).const_mul K
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  calc |flowCorrelation sl2GeodesicFlow ν f g t|
      ≤ C * Real.exp (-δ * t) *
          (eLpNorm (fun y ↦ f y - ∫ z, f z ∂ν) 2 ν).toReal *
          (eLpNorm (fun y ↦ g y - ∫ z, g z ∂ν) 2 ν).toReal :=
        hmix f g hf hg hfSO2 hgSO2 t ht
    _ = K * Real.exp (-δ * t) := by dsimp [K]; ring

/-- **$\mathrm{SO}(2)$-ergodicity of the geodesic flow**: if $\nu$ is an
$\mathrm{SL}_2(\mathbb{R})$-invariant probability measure with an $L^2$ spherical spectral gap
and $f \in L^2(\nu)$ is both $\mathrm{SO}(2)$-invariant and $\nu$-a.e. invariant under
`Dynamics.sl2GeodesicFlow`, then $f$ is $\nu$-a.e. equal to its spatial mean
$\int f\,\mathrm{d}\nu$. -/
theorem HasSL2SphericalSpectralGap.ae_eq_const_of_invariant {ν : Measure Y}
    [IsProbabilityMeasure ν] [SMulInvariantMeasure SL(2, ℝ) Y ν]
    [MeasurableConstSMul SL(2, ℝ) Y] (hgap : HasSL2SphericalSpectralGap ν)
    {f : Y → ℝ} (hf : MemLp f 2 ν) (hfSO2 : IsSO2Invariant f)
    (hfinv : ∀ t : ℝ, ∀ᵐ y ∂ν, f (sl2GeodesicFlow t y) = f y) :
    f =ᵐ[ν] fun _ ↦ ∫ z, f z ∂ν := by
  let m : ℝ := ∫ z, f z ∂ν
  let f₀ : Y → ℝ := fun y ↦ f y - m
  have hf₀_mem : MemLp f₀ 2 ν := hf.sub (memLp_const m)
  have hf₀_mean : ∫ y, f₀ y ∂ν = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const m)]
    simp [m]
  have hf₀_so2 : IsSO2Invariant f₀ := hfSO2.sub_const m
  have hcor_eq : ∀ t : ℝ,
      flowCorrelation sl2GeodesicFlow ν f₀ f₀ t = ∫ y, (f₀ y) ^ 2 ∂ν := fun t ↦ by
    rw [flowCorrelation_zero_mean_left hf₀_mean]
    refine integral_congr_ae ?_
    filter_upwards [hfinv t] with y hy
    change (f (sl2GeodesicFlow t y) - m) * (f y - m) = (f y - m) ^ 2
    rw [hy, sq]
  have hlim := (hgap.tendsto_flowCorrelation_zero hf₀_mem hf₀_mem hf₀_so2 hf₀_so2).congr
    fun t ↦ hcor_eq t
  have hint_zero : ∫ y, (f₀ y) ^ 2 ∂ν = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hsq_int : Integrable (fun y ↦ (f₀ y) ^ 2) ν := by
    have hmul : Integrable (fun y ↦ f₀ y * f₀ y) ν := hf₀_mem.integrable_mul hf₀_mem
    simpa only [sq] using hmul
  have hsq_ae : (fun y ↦ (f₀ y) ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg (f₀ y)) hsq_int).mp hint_zero
  filter_upwards [hsq_ae] with y hy
  have hy0 : f y - m = 0 := sq_eq_zero_iff.mp hy
  exact sub_eq_zero.mp hy0

end SphericalSpectralGap

/-! ### 4. Kontsevich–Zorich cocycle norm envelope bridge and non-vacuity/sharpness witnesses -/

section EnvelopeBridgeAndWitnesses

/-- Any submultiplicative exponential-growth continuous linear cocycle $G$ over
`Dynamics.sl2GeodesicFlow` induces a norm-bounded cocycle envelope
`Dynamics.clmMaxOneEnvelope G` over `Dynamics.sl2GeodesicFlow`. -/
theorem isCocycleNormEnvelope_sl2GeodesicFlow_clmMaxOne {Y E : Type*} [MulAction SL(2, ℝ) Y]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → Y → E →L[ℝ] E}
    (hG0 : ∀ y, ‖G 0 y‖ ≤ 1)
    (hGadd : ∀ u v y, G (u + v) y = (G v (sl2GeodesicFlow u y)).comp (G u y))
    (hGexp : ∀ t y, ‖G t y‖ ≤ Real.exp |t|) :
    IsCocycleNormEnvelope (sl2GeodesicFlow : ℝ → Y → Y) (clmMaxOneEnvelope G) :=
  isCocycleNormEnvelope_clmMaxOneEnvelope hG0 hGadd hGexp

/-- Direct operator-norm cocycle envelope $(t, y) \mapsto \|G_t(y)\|$ over
`Dynamics.sl2GeodesicFlow` when $\|G_t(y)\| \ge 1$ everywhere (as for Hodge-norm cocycles). -/
theorem isCocycleNormEnvelope_sl2GeodesicFlow_opNorm {Y E : Type*} [MulAction SL(2, ℝ) Y]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → Y → E →L[ℝ] E}
    (hG0 : ∀ y, ‖G 0 y‖ = 1)
    (hGadd : ∀ u v y, G (u + v) y = (G v (sl2GeodesicFlow u y)).comp (G u y))
    (hG1 : ∀ t y, 1 ≤ ‖G t y‖) (hGexp : ∀ t y, ‖G t y‖ ≤ Real.exp |t|) :
    IsCocycleNormEnvelope (sl2GeodesicFlow : ℝ → Y → Y) (fun t y ↦ ‖G t y‖) :=
  isCocycleNormEnvelope_opNorm hG0 hGadd hG1 hGexp

/-- **Positive base witness (Dirac mass on `PUnit`)**: on `PUnit` equipped with the trivial
$\mathrm{SL}_2(\mathbb{R})$ action and `Measure.dirac PUnit.unit`, every mean-zero observable
vanishes identically, so `Dynamics.HasSL2SphericalSpectralGap` holds with $\delta = 1, C = 1$. -/
theorem hasSL2SphericalSpectralGap_dirac_unit :
    let _ : MulAction SL(2, ℝ) PUnit.{1} :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    HasSL2SphericalSpectralGap (Measure.dirac PUnit.unit) := by
  let _ : MulAction SL(2, ℝ) PUnit.{1} :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  refine ⟨1, 1, zero_lt_one, zero_le_one, fun f g _ _ hf0 _ _ _ t _ ↦ ?_⟩
  have hf_unit : f PUnit.unit = 0 := by simpa using hf0
  have hf_zero : ∀ y : PUnit.{1}, f y = 0 := fun y ↦ by cases y; exact hf_unit
  simp only [hf_zero, zero_mul, integral_zero, abs_zero]
  positivity

/-- **Transitivity of $\mathrm{SO}(2)$ on the real projective line $\mathbb{R}\mathbb{P}^1$**:
every point $p \in \mathbb{P}_{\mathbb{R}}(\mathbb{R}^2)$ lies in the $\mathrm{SO}(2)$-orbit of
`Projectivization.infty` $= [1 : 0]$. -/
theorem so2RotMat_smul_infty_surjective (p : ℙ ℝ (Fin 2 → ℝ)) :
    ∃ θ : ℝ, so2RotMat θ • Projectivization.infty = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    let z : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := by
      intro hz
      have h0 : v 0 = 0 := by simpa [z] using congrArg Complex.re hz
      have h1 : v 1 = 0 := by simpa [z] using congrArg Complex.im hz
      apply hv
      ext i; fin_cases i <;> simp [h0, h1]
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    refine ⟨Complex.arg z, ?_⟩
    have hcos : Real.cos (Complex.arg z) = v 0 / ‖z‖ := by
      rw [Complex.cos_arg hz_ne]; simp [z]
    have hsin : Real.sin (Complex.arg z) = v 1 / ‖z‖ := by
      rw [Complex.sin_arg]; simp [z]
    have hvec : so2RotMat (Complex.arg z) • (![1, 0] : Fin 2 → ℝ) = ‖z‖⁻¹ • v := by
      ext i
      change ((so2RotMat (Complex.arg z) : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0]) i =
        ‖z‖⁻¹ * v i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcos, hsin, div_eq_inv_mul]
    rw [Projectivization.infty_def, Projectivization.smul_mk]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ v _ hv).mpr ⟨‖z‖⁻¹, hvec.symm⟩

/-- Every $\mathrm{SO}(2)$-invariant real observable on $\mathbb{R}\mathbb{P}^1 =
\mathbb{P}_{\mathbb{R}}(\mathbb{R}^2)$ is constant. -/
theorem IsSO2Invariant.eq_const_on_projRealLine {f : ℙ ℝ (Fin 2 → ℝ) → ℝ}
    (hf : IsSO2Invariant f) (p : ℙ ℝ (Fin 2 → ℝ)) :
    f p = f Projectivization.infty := by
  obtain ⟨θ, rfl⟩ := so2RotMat_smul_infty_surjective p
  exact hf θ Projectivization.infty

/-- **Nontrivial uncountable positive witness on $\mathbb{R}\mathbb{P}^1$**: on the uncountable
compact manifold $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^2)$ with its canonical projective
$\mathrm{SL}_2(\mathbb{R})$ action, every Borel probability measure $\nu$ satisfies
`Dynamics.HasSL2SphericalSpectralGap` with $\delta = 1, C = 1$ (since transitivity of
$\mathrm{SO}(2)$ forces every mean-zero $\mathrm{SO}(2)$-invariant observable to vanish). -/
theorem hasSL2SphericalSpectralGap_projRealLine
    (m : MeasurableSpace (ℙ ℝ (Fin 2 → ℝ))) (ν : @Measure (ℙ ℝ (Fin 2 → ℝ)) m)
    [IsProbabilityMeasure ν] :
    let _ := m
    Uncountable (ℙ ℝ (Fin 2 → ℝ)) ∧ HasSL2SphericalSpectralGap ν := by
  let _ := m
  refine ⟨Projectivization.isOpenEmbedding_ofReal.injective.uncountable,
    1, 1, zero_lt_one, zero_le_one, fun f g _ _ hf0 _ hfSO2 _ t _ ↦ ?_⟩
  have hf_const : f = fun _ ↦ f Projectivization.infty :=
    funext fun p ↦ hfSO2.eq_const_on_projRealLine (f := f) p
  have hf_infty : f Projectivization.infty = 0 := by
    have h := hf0
    rw [hf_const, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul] at h
    exact h
  have hf_zero : ∀ p : ℙ ℝ (Fin 2 → ℝ), f p = 0 := fun p ↦ by
    rw [hfSO2.eq_const_on_projRealLine (f := f) p, hf_infty]
  simp only [hf_zero, zero_mul, integral_zero, abs_zero]
  positivity

private lemma not_hasSL2SphericalSpectralGap_twoPoint_uniform_aux
    {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]
    (e : Y ≃ Fin 2) (he_meas : Measurable e)
    [MeasurableSingletonClass Y]
    (hsmul : ∀ (g : SL(2, ℝ)) (y : Y), g • y = y) :
    ¬ HasSL2SphericalSpectralGap
      ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (e.symm 0) + Measure.dirac (e.symm 1))) := by
  let μ₀ : Measure Y := Measure.dirac (e.symm 0) + Measure.dirac (e.symm 1)
  let μ₂ : Measure Y := (2⁻¹ : ℝ≥0∞) • μ₀
  let f : Y → ℝ := fun y ↦ if e y = 0 then 1 else -1
  intro hgap
  rw [hasSL2SphericalSpectralGap_def] at hgap
  rcases hgap with ⟨δ, C, hδ, _, hbound⟩
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h_half_add : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel h2_ne_zero h2_ne_top]
  have hμ₀_univ : μ₀ Set.univ = 2 := by
    change (Measure.dirac (e.symm 0) + Measure.dirac (e.symm 1)) Set.univ = 2
    rw [add_apply, measure_univ, measure_univ, one_add_one_eq_two]
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by
    change ((2⁻¹ : ℝ≥0∞) • μ₀) Set.univ = 1
    rw [smul_apply, hμ₀_univ, smul_eq_mul, ENNReal.inv_mul_cancel h2_ne_zero h2_ne_top]⟩
  have hf_meas : Measurable f :=
    (measurable_of_countable (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)).comp he_meas
  have hf_case : ∀ y : Y, e y = 0 ∨ e y = 1 := fun y ↦ Fin.exists_fin_two.mp ⟨e y, rfl⟩
  have hf_bound : ∀ y : Y, ‖f y‖ ≤ 1 := fun y ↦ by
    rcases hf_case y with h0 | h1
    · simp [f, h0]
    · simp [f, h1]
  have hf_mem : MemLp f 2 μ₂ :=
    MemLp.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf_bound)
  have hf_mean : ∫ y, f y ∂μ₂ = 0 := by
    have hdir0 : ∫ y, f y ∂Measure.dirac (e.symm 0) = 1 := by
      rw [integral_dirac]
      simp [f]
    have hdir1 : ∫ y, f y ∂Measure.dirac (e.symm 1) = -1 := by
      rw [integral_dirac]
      simp [f]
    have hsm : ∫ y, f y ∂((2⁻¹ : ℝ≥0∞) • μ₀) = (2⁻¹ : ℝ≥0∞).toReal • ∫ y, f y ∂μ₀ := by
      rw [integral_smul_measure]
    have hadd : ∫ y, f y ∂μ₀ =
        ∫ y, f y ∂Measure.dirac (e.symm 0) + ∫ y, f y ∂Measure.dirac (e.symm 1) :=
      integral_add_measure (integrable_dirac (by norm_num)) (integrable_dirac (by norm_num))
    change ∫ y, f y ∂((2⁻¹ : ℝ≥0∞) • μ₀) = 0
    rw [hsm, hadd, hdir0, hdir1, add_neg_cancel, smul_zero]
  have hf_so2 : IsSO2Invariant f := fun θ y ↦ by rw [hsmul]
  have hf_cor : ∀ t : ℝ, ∫ y, f (sl2GeodesicFlow t y) * f y ∂μ₂ = 1 := fun t ↦ by
    have hprod_one : ∀ y : Y, f (sl2GeodesicFlow t y) * f y = 1 := fun y ↦ by
      rw [sl2GeodesicFlow_apply, hsmul]
      rcases hf_case y with h0 | h1
      · simp [f, h0]
      · simp [f, h1]
    simp_rw [hprod_one]
    simp
  have hf_norm_eq : (eLpNorm f 2 μ₂).toReal = 1 := by
    have hsq_one : ∀ y : Y, (‖f y‖ₑ) ^ (2 : ℝ) = 1 := fun y ↦ by
      rcases hf_case y with h0 | h1
      · simp [f, h0]
      · simp [f, h1]
    have he2 : eLpNorm f 2 μ₂ = 1 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf_meas.aestronglyMeasurable]
      have hint1 : ∫⁻ y : Y, (‖f y‖ₑ) ^ (2 : ℝ) ∂μ₂ = 1 := by
        simp_rw [hsq_one]
        rw [lintegral_const, one_mul, measure_univ]
      have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2r, hint1, ENNReal.one_rpow]
    rw [he2, ENNReal.toReal_one]
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-δ * t) * 1 * 1) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -δ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-δ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa only [Function.comp_apply, mul_one, mul_zero] using hexp.const_mul C
  have hge : ∀ t : ℝ, 0 ≤ t → (1 : ℝ) ≤ C * Real.exp (-δ * t) * 1 * 1 := fun t ht ↦ by
    have hb := hbound f f hf_mem hf_mem hf_mean hf_mean hf_so2 hf_so2 t ht
    rw [hf_cor t, abs_one, hf_norm_eq] at hb
    exact hb
  have h1le0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      ((eventually_ge_atTop (0 : ℝ)).mono hge)
  exact not_le_of_gt zero_lt_one h1le0

/-- **Negative sharpness witness (failure without $\mathrm{SL}_2(\mathbb{R})$-mixing)**: on the
two-point space `Fin 2` with the trivial $\mathrm{SL}_2(\mathbb{R})$ action and uniform
probability measure $\mu_2 = \frac{1}{2}(\delta_0 + \delta_1)$, the mean-zero observable
$f(0) = 1, f(1) = -1$ is $\mathrm{SO}(2)$-invariant and flow-invariant with unit $L^2$ norm, so
`Dynamics.HasSL2SphericalSpectralGap` fails. -/
theorem not_hasSL2SphericalSpectralGap_twoPoint_uniform :
    let _ : MulAction SL(2, ℝ) (Fin 2) :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    ¬ HasSL2SphericalSpectralGap
      ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2))) :=
  @not_hasSL2SphericalSpectralGap_twoPoint_uniform_aux
    (Fin 2) inferInstance
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    (Equiv.refl (Fin 2)) measurable_id inferInstance fun _ _ ↦ rfl

end EnvelopeBridgeAndWitnesses

end Dynamics
end
