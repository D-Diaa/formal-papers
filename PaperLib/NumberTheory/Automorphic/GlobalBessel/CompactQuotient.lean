module

public import PaperLib.MeasureTheory.Group.UnitaryHaarMoments
public import PaperLib.NumberTheory.Automorphic.StrongApproximation
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Algebra.Group.Action.Opposite

/-!
# Compact Automorphic Quotients, Petersson Norms, and the Global Bessel Period

Measure-theoretic and harmonic-analytic formalization of Petersson inner products, global
Gan--Gross--Prasad Bessel periods along unitary quotient embeddings
$[U(V_n)] \hookrightarrow [U(V_{n+1})]$, and the normalized Ichino--Ikeda--Zhang central period
quotient, following W. Zhang, *Automorphic period and the central value of Rankin--Selberg
$L$-function*, J. Amer. Math. Soc. **27** (2014), 541--612 (§§1.2, 1.4, 4.4), and W. T. Gan,
B. H. Gross, and D. Prasad, *Symplectic local root numbers, central critical $L$-values, and
restriction problems in the representation theory of classical groups*, Astérisque **346** (2012),
§§24--27.

## Main declarations

- `GlobalBessel.IsRightMeasurePreserving`, `GlobalBessel.automorphicPetersson`,
  `GlobalBessel.automorphicPeterssonNormSq`, `GlobalBessel.IsCuspidalOrthogonal`:
  right-translation invariance predicate, Petersson inner product and squared $L^2$-norm,
  positivity on open-positive and compact quotients, and $L^2$ Cauchy--Schwarz / Pythagorean laws.
- `GlobalBessel.quotientBesselPeriod`, `GlobalBessel.normalizedBesselQuotient`:
  global Gan--Gross--Prasad Bessel period and scale-free Ichino--Ikeda--Zhang period quotient,
  diagonal $H(\mathbb{A}_F)$-invariance (`quotientBesselPeriod_rightTranslate_eq`,
  `normalizedBesselQuotient_rightTranslate_eq`), scalar invariance
  (`normalizedBesselQuotient_smul`), central-character obstruction
  (`quotientBesselPeriod_eq_zero_of_eigencharacter_ne`), and the $L^2$ Cauchy--Schwarz bound
  (`normSq_quotientBesselPeriod_le`).
- `GlobalBessel.quotientBesselPeriod_prod_eq_mul`,
  `GlobalBessel.normalizedBesselQuotient_prod_eq_mul`,
  `GlobalBessel.quotientBesselPeriod_pi_eq_prod`,
  `GlobalBessel.normalizedBesselQuotient_pi_eq_prod`,
  `GlobalBessel.quotientBesselPeriod_strongApprox_slice_eq`,
  `GlobalBessel.normalizedBesselQuotient_strongApprox_slice_eq`:
  s-finite binary and finite-place `Measure.pi` Fubini--Euler factorizations and
  strong-approximation classical slice reduction.
- `GlobalBessel.torusBesselUnitaryOneHom`, `GlobalBessel.torusBesselRankOneEmb`,
  `GlobalBessel.torusBesselRankOneOpHom`, `GlobalBessel.torusBesselModeG`,
  `GlobalBessel.torusBesselModeH`, `GlobalBessel.quotientBesselPeriod_torusBesselMode_eq_ite`,
  `GlobalBessel.normalizedBesselQuotient_torusBesselMode_pos_iff`,
  `GlobalBessel.normalizedBesselQuotient_torusBesselMode_one`,
  `GlobalBessel.normalizedBesselQuotient_torusBesselMode_two`,
  `GlobalBessel.exists_nonconstant_torusBesselMode_quotient_eq_two`,
  `GlobalBessel.torusBesselMode_branching_obstruction`:
  unconditional rank-$1$ compact unitary pair $U(1) \hookrightarrow U(2)$ branching dichotomy,
  exact formal-degree evaluations ($= 2$, $= 3$, $= 2^r$), non-constant witness, and sharpness.
-/

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix

namespace GlobalBessel

/-! ### 1. Right Measure-Preserving Actions, Petersson Inner Product & Cuspidal Orthogonality -/

section Petersson

/-- A scalar/group action of `H` on `(X, μ)` is *right-translation measure-preserving* if every
translation `x ↦ h • x` (`h : H`) preserves `μ` (encoding right translation via `H = G(𝔸_F)ᵐᵒᵖ`). -/
def IsRightMeasurePreserving (H : Type*) {X : Type*} [SMul H X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  ∀ h : H, MeasurePreserving (fun x ↦ h • x) μ μ

/-- Definitional unfolding of `GlobalBessel.IsRightMeasurePreserving`. -/
theorem isRightMeasurePreserving_def (H : Type*) {X : Type*} [SMul H X] [MeasurableSpace X]
    (μ : Measure X) :
    IsRightMeasurePreserving H μ = ∀ h : H, MeasurePreserving (fun x ↦ h • x) μ μ := rfl

/-- Elementwise characterization of `GlobalBessel.IsRightMeasurePreserving`. -/
@[simp] theorem isRightMeasurePreserving_iff {H X : Type*} [SMul H X] [MeasurableSpace X]
    {μ : Measure X} :
    IsRightMeasurePreserving H μ ↔ ∀ h : H, MeasurePreserving (fun x ↦ h • x) μ μ := Iff.rfl

private def smulMeasurableEquiv {G_ad X : Type*} [Group G_ad] [MulAction G_ad X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsRightMeasurePreserving G_ad μ) (g : G_ad) :
    X ≃ᵐ X where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv x := inv_smul_smul g x
  right_inv x := smul_inv_smul g x
  measurable_toFun := (hμ g).measurable
  measurable_invFun := (hμ g⁻¹).measurable

/-- Diagonal product of two `IsRightMeasurePreserving` actions preserves `μ₁.prod μ₂`. -/
theorem isRightMeasurePreserving_prod {H X₁ X₂ : Type*} [SMul H X₁] [SMul H X₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂]
    (h₁ : IsRightMeasurePreserving H μ₁) (h₂ : IsRightMeasurePreserving H μ₂) :
    IsRightMeasurePreserving H (μ₁.prod μ₂) :=
  fun h ↦ (h₁ h).prod (h₂ h)

/-- Coordinatewise action on a finite product preserves `Measure.pi μ`. -/
theorem isRightMeasurePreserving_pi {ι : Type*} [Fintype ι] {H X : ι → Type*}
    [∀ v, SMul (H v) (X v)] [∀ v, MeasurableSpace (X v)] {μ : ∀ v, Measure (X v)}
    [∀ v, SigmaFinite (μ v)] (hμ : ∀ v, IsRightMeasurePreserving (H v) (μ v)) :
    IsRightMeasurePreserving (∀ v, H v) (Measure.pi μ) := by
  intro h
  refine ⟨Measurable.of_eval fun v ↦ (hμ v (h v)).measurable.comp (measurable_pi_apply v), ?_⟩
  have hsf : ∀ v, SigmaFinite ((μ v).map (fun x ↦ h v • x)) := fun v ↦ by
    rw [(hμ v (h v)).map_eq]
    infer_instance
  change (Measure.pi μ).map (fun x v ↦ h v • x v) = Measure.pi μ
  rw [Measure.pi_map_pi fun v ↦ (hμ v (h v)).measurable.aemeasurable]
  exact congrArg Measure.pi (funext fun v ↦ (hμ v (h v)).map_eq)

/-- Normalized Haar probability measure on `U(d)` is invariant under left multiplication. -/
theorem isRightMeasurePreserving_mulLeft_haarProbMeasure (d : ℕ) :
    IsRightMeasurePreserving (Matrix.unitaryGroup (Fin d) ℂ)
      (Matrix.UnitaryGroup.haarProbMeasure d) :=
  fun g ↦ ⟨(continuous_const.mul continuous_id).measurable,
    map_mul_left_eq_self (Matrix.UnitaryGroup.haarProbMeasure d) g⟩

/-- Normalized Haar probability measure on `U(d)` is invariant under right multiplication,
encoded as the natural left action `MulOpposite.op g • x = x * g` of `(U(d))ᵐᵒᵖ`. -/
theorem isRightMeasurePreserving_mulRight_haarProbMeasure (d : ℕ) :
    IsRightMeasurePreserving (Matrix.unitaryGroup (Fin d) ℂ)ᵐᵒᵖ
      (Matrix.UnitaryGroup.haarProbMeasure d) :=
  fun g ↦ ⟨(continuous_id.mul continuous_const).measurable,
    map_mul_right_eq_self (Matrix.UnitaryGroup.haarProbMeasure d) g.unop⟩

/-- The **Petersson inner product** `⟨φ, ψ⟩_μ = ∫ x, conj(φ x) * ψ x ∂μ` on `(X, μ)`. -/
noncomputable def automorphicPetersson {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ ψ : X → ℂ) : ℂ := ∫ x, star (φ x) * ψ x ∂μ

/-- Definitional unfolding of `GlobalBessel.automorphicPetersson`. -/
theorem automorphicPetersson_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (φ ψ : X → ℂ) :
    automorphicPetersson μ φ ψ = ∫ x, star (φ x) * ψ x ∂μ := rfl

/-- The **Petersson squared `L²`-norm** `‖φ‖_μ² = ∫ x, ‖φ x‖ ^ 2 ∂μ` on `(X, μ)`. -/
noncomputable def automorphicPeterssonNormSq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : X → ℂ) : ℝ := ∫ x, ‖φ x‖ ^ 2 ∂μ

/-- Definitional unfolding of `GlobalBessel.automorphicPeterssonNormSq`. -/
theorem automorphicPeterssonNormSq_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : X → ℂ) : automorphicPeterssonNormSq μ φ = ∫ x, ‖φ x‖ ^ 2 ∂μ := rfl

/-- Vanishing of `automorphicPetersson` in the left argument. -/
@[simp] theorem automorphicPetersson_zero_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ψ : X → ℂ) : automorphicPetersson μ 0 ψ = 0 := by
  simp [automorphicPetersson_def]

/-- Vanishing of `automorphicPetersson` in the right argument. -/
@[simp] theorem automorphicPetersson_zero_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : X → ℂ) : automorphicPetersson μ φ 0 = 0 := by
  simp [automorphicPetersson_def]

/-- Vanishing of `automorphicPeterssonNormSq` on the zero function. -/
@[simp] theorem automorphicPeterssonNormSq_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    automorphicPeterssonNormSq μ 0 = 0 := by simp [automorphicPeterssonNormSq_def]

/-- Hermitian conjugate symmetry of the Petersson inner product. -/
theorem automorphicPetersson_conj_symm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ ψ : X → ℂ) :
    star (automorphicPetersson μ φ ψ) = automorphicPetersson μ ψ φ := by
  rw [automorphicPetersson_def, automorphicPetersson_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [starRingEnd_apply, star_mul, star_star]

/-- Right complex linearity of `automorphicPetersson` under scalar multiplication. -/
@[simp] theorem automorphicPetersson_smul_right {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : ℂ) (φ ψ : X → ℂ) :
    automorphicPetersson μ φ (c • ψ) = c * automorphicPetersson μ φ ψ := by
  rw [automorphicPetersson_def, automorphicPetersson_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Left conjugate-linearity of `automorphicPetersson` under scalar multiplication. -/
@[simp] theorem automorphicPetersson_smul_left {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : ℂ) (φ ψ : X → ℂ) :
    automorphicPetersson μ (c • φ) ψ = star c * automorphicPetersson μ φ ψ := by
  rw [automorphicPetersson_def, automorphicPetersson_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  ring

/-- Pointwise conjugation preserves `automorphicPeterssonNormSq`. -/
theorem automorphicPeterssonNormSq_star {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : X → ℂ) :
    automorphicPeterssonNormSq μ (fun x ↦ star (φ x)) = automorphicPeterssonNormSq μ φ := by
  simp [automorphicPeterssonNormSq_def]

/-- Quadratic scaling of `automorphicPeterssonNormSq` under complex scalar multiplication. -/
@[simp] theorem automorphicPeterssonNormSq_smul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : ℂ) (φ : X → ℂ) :
    automorphicPeterssonNormSq μ (c • φ) = ‖c‖ ^ 2 * automorphicPeterssonNormSq μ φ := by
  rw [automorphicPeterssonNormSq_def, automorphicPeterssonNormSq_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Self-inner-product identity: `automorphicPetersson μ φ φ = automorphicPeterssonNormSq μ φ`. -/
theorem automorphicPetersson_self_eq_ofReal_normSq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : X → ℂ) :
    automorphicPetersson μ φ φ = (automorphicPeterssonNormSq μ φ : ℂ) := by
  rw [automorphicPetersson_def, automorphicPeterssonNormSq_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Real part of `automorphicPetersson μ φ φ` equals `automorphicPeterssonNormSq μ φ`. -/
@[simp] theorem automorphicPetersson_self_re {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : X → ℂ) :
    (automorphicPetersson μ φ φ).re = automorphicPeterssonNormSq μ φ := by
  rw [automorphicPetersson_self_eq_ofReal_normSq, Complex.ofReal_re]

/-- Imaginary part of `automorphicPetersson μ φ φ` vanishes identically. -/
@[simp] theorem automorphicPetersson_self_im {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : X → ℂ) : (automorphicPetersson μ φ φ).im = 0 := by
  rw [automorphicPetersson_self_eq_ofReal_normSq, Complex.ofReal_im]

/-- Nonnegativity of the Petersson squared `L²`-norm. -/
theorem automorphicPeterssonNormSq_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : X → ℂ) : 0 ≤ automorphicPeterssonNormSq μ φ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Right-translation invariance of `automorphicPetersson` under `IsRightMeasurePreserving`. -/
theorem automorphicPetersson_rightTranslate_eq {G_ad X : Type*} [Group G_ad] [MulAction G_ad X]
    [MeasurableSpace X] (μ : Measure X) (hμ : IsRightMeasurePreserving G_ad μ)
    (φ ψ : X → ℂ) (g : G_ad) :
    automorphicPetersson μ (fun x ↦ φ (g • x)) (fun x ↦ ψ (g • x)) = automorphicPetersson μ φ ψ :=
  (hμ g).integral_comp' (f := smulMeasurableEquiv hμ g) (fun x ↦ star (φ x) * ψ x)

/-- Right-translation invariance of `automorphicPeterssonNormSq` under
`IsRightMeasurePreserving`. -/
theorem automorphicPeterssonNormSq_rightTranslate_eq {G_ad X : Type*} [Group G_ad]
    [MulAction G_ad X] [MeasurableSpace X] (μ : Measure X) (hμ : IsRightMeasurePreserving G_ad μ)
    (φ : X → ℂ) (g : G_ad) :
    automorphicPeterssonNormSq μ (fun x ↦ φ (g • x)) = automorphicPeterssonNormSq μ φ :=
  (hμ g).integral_comp' (f := smulMeasurableEquiv hμ g) (fun x ↦ ‖φ x‖ ^ 2)

/-- **Strict positivity of the Petersson squared norm** on `[μ.IsOpenPosMeasure]` for continuous
nonzero functions with integrable squared modulus. -/
theorem automorphicPeterssonNormSq_pos_of_continuous_ne_zero {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] {φ : X → ℂ}
    (hcont : Continuous φ) (hint : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ) (hne : φ ≠ 0) :
    0 < automorphicPeterssonNormSq μ φ := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  exact integral_pos_of_integrable_nonneg_ne_zero (hcont.norm.pow 2) hint (fun _ ↦ sq_nonneg _)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀))

/-- **Strict positivity on compact automorphic quotients**: every continuous nonzero `φ` on a
compact space with open-positive measure finite on compacts satisfies `0 < ‖φ‖_μ²`. -/
theorem automorphicPeterssonNormSq_pos_of_compact_ne_zero {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {φ : X → ℂ}
    (hcont : Continuous φ) (hne : φ ≠ 0) : 0 < automorphicPeterssonNormSq μ φ :=
  automorphicPeterssonNormSq_pos_of_continuous_ne_zero μ hcont
    ((hcont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hne

/-- On a compact space with open-positive measure finite on compacts, a continuous `φ` satisfies
`automorphicPeterssonNormSq μ φ = 0 ↔ φ = 0`. -/
theorem automorphicPeterssonNormSq_eq_zero_iff_of_compact {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {φ : X → ℂ}
    (hcont : Continuous φ) : automorphicPeterssonNormSq μ φ = 0 ↔ φ = 0 := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ by rw [h, automorphicPeterssonNormSq_zero]⟩
  by_contra hne
  exact (automorphicPeterssonNormSq_pos_of_compact_ne_zero μ hcont hne).ne' hzero

private lemma integrable_star_mul_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ ψ : X → ℂ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) :
    Integrable (fun x ↦ star (φ x) * ψ x) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hφ.toLp φ) (hψ.toLp ψ)).congr ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma automorphicPetersson_add_right {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {φ ψ₁ ψ₂ : X → ℂ} (hφ : MemLp φ 2 μ) (hψ₁ : MemLp ψ₁ 2 μ) (hψ₂ : MemLp ψ₂ 2 μ) :
    automorphicPetersson μ φ (ψ₁ + ψ₂) =
      automorphicPetersson μ φ ψ₁ + automorphicPetersson μ φ ψ₂ := by
  rw [automorphicPetersson_def, automorphicPetersson_def, automorphicPetersson_def,
    ← integral_add (integrable_star_mul_of_memLp hφ hψ₁) (integrable_star_mul_of_memLp hφ hψ₂)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_add _ _ _)

private lemma automorphicPetersson_add_left {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {φ₁ φ₂ ψ : X → ℂ} (hφ₁ : MemLp φ₁ 2 μ) (hφ₂ : MemLp φ₂ 2 μ) (hψ : MemLp ψ 2 μ) :
    automorphicPetersson μ (φ₁ + φ₂) ψ =
      automorphicPetersson μ φ₁ ψ + automorphicPetersson μ φ₂ ψ := by
  rw [automorphicPetersson_def, automorphicPetersson_def, automorphicPetersson_def,
    ← integral_add (integrable_star_mul_of_memLp hφ₁ hψ) (integrable_star_mul_of_memLp hφ₂ hψ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, star_add, add_mul]

private lemma automorphicPetersson_eq_inner_toLp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {φ ψ : X → ℂ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) :
    automorphicPetersson μ φ ψ = ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℂ := by
  rw [automorphicPetersson_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma automorphicPeterssonNormSq_eq_norm_toLp_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {φ : X → ℂ} (hφ : MemLp φ 2 μ) :
    automorphicPeterssonNormSq μ φ = ‖hφ.toLp φ‖ ^ 2 := by
  rw [← automorphicPetersson_self_re, automorphicPetersson_eq_inner_toLp μ hφ hφ]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (hφ.toLp φ)).symm

private lemma automorphicPetersson_norm_le_sqrt_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {φ ψ : X → ℂ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) :
    ‖automorphicPetersson μ φ ψ‖ ≤
      Real.sqrt (automorphicPeterssonNormSq μ φ) *
        Real.sqrt (automorphicPeterssonNormSq μ ψ) := by
  rw [automorphicPetersson_eq_inner_toLp μ hφ hψ, automorphicPeterssonNormSq_eq_norm_toLp_sq μ hφ,
    automorphicPeterssonNormSq_eq_norm_toLp_sq μ hψ, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm (hφ.toLp φ) (hψ.toLp ψ)

/-- Squared Cauchy--Schwarz inequality for `automorphicPetersson` on `L²(X, μ)`. -/
theorem automorphicPetersson_normSq_le_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {φ ψ : X → ℂ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) :
    ‖automorphicPetersson μ φ ψ‖ ^ 2 ≤
      automorphicPeterssonNormSq μ φ * automorphicPeterssonNormSq μ ψ := by
  rw [automorphicPetersson_eq_inner_toLp μ hφ hψ, automorphicPeterssonNormSq_eq_norm_toLp_sq μ hφ,
    automorphicPeterssonNormSq_eq_norm_toLp_sq μ hψ, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (hφ.toLp φ) (hψ.toLp ψ)) 2

/-- Two automorphic functions `φ, ψ : X → ℂ` are *cuspidally orthogonal* with respect to `μ` if
their Petersson inner product vanishes (`automorphicPetersson μ φ ψ = 0`). -/
def IsCuspidalOrthogonal {X : Type*} [MeasurableSpace X] (μ : Measure X) (φ ψ : X → ℂ) : Prop :=
  automorphicPetersson μ φ ψ = 0

/-- Definitional unfolding of `GlobalBessel.IsCuspidalOrthogonal`. -/
theorem isCuspidalOrthogonal_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (φ ψ : X → ℂ) :
    IsCuspidalOrthogonal μ φ ψ = (automorphicPetersson μ φ ψ = 0) := rfl

/-- Characterization of `GlobalBessel.IsCuspidalOrthogonal`. -/
@[simp] theorem isCuspidalOrthogonal_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ ψ : X → ℂ} : IsCuspidalOrthogonal μ φ ψ ↔ automorphicPetersson μ φ ψ = 0 :=
  Iff.rfl

/-- Symmetry of `IsCuspidalOrthogonal` via Hermitian conjugation. -/
theorem IsCuspidalOrthogonal.symm {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ ψ : X → ℂ}
    (h : IsCuspidalOrthogonal μ φ ψ) : IsCuspidalOrthogonal μ ψ φ := by
  rw [isCuspidalOrthogonal_iff, ← automorphicPetersson_conj_symm, h, star_zero]

/-- Right-translation invariance of `IsCuspidalOrthogonal` under `IsRightMeasurePreserving`. -/
theorem IsCuspidalOrthogonal.rightTranslate {G_ad X : Type*} [Group G_ad] [MulAction G_ad X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsRightMeasurePreserving G_ad μ) {φ ψ : X → ℂ}
    (horth : IsCuspidalOrthogonal μ φ ψ) (g : G_ad) :
    IsCuspidalOrthogonal μ (fun x ↦ φ (g • x)) (fun x ↦ ψ (g • x)) := by
  rw [isCuspidalOrthogonal_iff, automorphicPetersson_rightTranslate_eq μ hμ, horth]

/-- **Pythagorean Theorem for Cuspidally Orthogonal `L²` Automorphic Forms**. -/
theorem IsCuspidalOrthogonal.automorphicPeterssonNormSq_add {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ ψ : X → ℂ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ)
    (horth : IsCuspidalOrthogonal μ φ ψ) :
    automorphicPeterssonNormSq μ (φ + ψ) =
      automorphicPeterssonNormSq μ φ + automorphicPeterssonNormSq μ ψ := by
  have hsymm : automorphicPetersson μ ψ φ = 0 := horth.symm
  have hexp : automorphicPetersson μ (φ + ψ) (φ + ψ) =
      automorphicPetersson μ φ φ + automorphicPetersson μ ψ ψ := by
    rw [automorphicPetersson_add_left μ hφ hψ (hφ.add hψ),
      automorphicPetersson_add_right μ hφ hφ hψ, automorphicPetersson_add_right μ hψ hφ hψ,
      horth, hsymm, add_zero, zero_add]
  simpa only [automorphicPetersson_self_re, Complex.add_re] using congrArg Complex.re hexp

end Petersson

/-! ### 2. Global Gan--Gross--Prasad Bessel Period, Adelic Invariance & Cauchy--Schwarz Bound -/

section BesselPeriod

/-- The **global Gan--Gross--Prasad Bessel period** `∫ x, φ_G (ι_X x) * φ_H x ∂μ_H` along a
quotient embedding `ι_X : X_H → X_G` (W. Zhang 2014, §1.2, and Gan--Gross--Prasad 2012, §24). -/
noncomputable def quotientBesselPeriod {X_G X_H : Type*} [MeasurableSpace X_H]
    (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) : ℂ :=
  ∫ x, φ_G (ι_X x) * φ_H x ∂μ_H

/-- Definitional unfolding of `GlobalBessel.quotientBesselPeriod`. -/
theorem quotientBesselPeriod_def {X_G X_H : Type*} [MeasurableSpace X_H]
    (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) :
    quotientBesselPeriod μ_H ι_X φ_G φ_H = ∫ x, φ_G (ι_X x) * φ_H x ∂μ_H := rfl

/-- The **normalized Ichino--Ikeda--Zhang period quotient**
`‖quotientBesselPeriod μ_H ι_X φ_G φ_H‖ ^ 2 / (‖φ_G‖_{μ_G}² * ‖φ_H‖_{μ_H}²)`
(W. Zhang 2014, §1.4, and Gan--Gross--Prasad 2012, §27). -/
noncomputable def normalizedBesselQuotient {X_G X_H : Type*}
    [MeasurableSpace X_G] [MeasurableSpace X_H]
    (μ_G : Measure X_G) (μ_H : Measure X_H) (ι_X : X_H → X_G)
    (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) : ℝ :=
  ‖quotientBesselPeriod μ_H ι_X φ_G φ_H‖ ^ 2 /
    (automorphicPeterssonNormSq μ_G φ_G * automorphicPeterssonNormSq μ_H φ_H)

/-- Definitional unfolding of `GlobalBessel.normalizedBesselQuotient`. -/
theorem normalizedBesselQuotient_def {X_G X_H : Type*} [MeasurableSpace X_G] [MeasurableSpace X_H]
    (μ_G : Measure X_G) (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) :
    normalizedBesselQuotient μ_G μ_H ι_X φ_G φ_H =
      ‖quotientBesselPeriod μ_H ι_X φ_G φ_H‖ ^ 2 /
        (automorphicPeterssonNormSq μ_G φ_G * automorphicPeterssonNormSq μ_H φ_H) := rfl

/-- Vanishing of `quotientBesselPeriod` when `φ_G = 0`. -/
@[simp] theorem quotientBesselPeriod_zero_left {X_G X_H : Type*} [MeasurableSpace X_H]
    (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_H : X_H → ℂ) :
    quotientBesselPeriod μ_H ι_X 0 φ_H = 0 := by simp [quotientBesselPeriod_def]

/-- Vanishing of `quotientBesselPeriod` when `φ_H = 0`. -/
@[simp] theorem quotientBesselPeriod_zero_right {X_G X_H : Type*} [MeasurableSpace X_H]
    (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_G : X_G → ℂ) :
    quotientBesselPeriod μ_H ι_X φ_G 0 = 0 := by simp [quotientBesselPeriod_def]

/-- Left complex linearity of `quotientBesselPeriod` under scalar multiplication on `φ_G`. -/
@[simp] theorem quotientBesselPeriod_smul_left {X_G X_H : Type*} [MeasurableSpace X_H]
    (μ_H : Measure X_H) (ι_X : X_H → X_G) (c : ℂ) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) :
    quotientBesselPeriod μ_H ι_X (c • φ_G) φ_H = c * quotientBesselPeriod μ_H ι_X φ_G φ_H := by
  rw [quotientBesselPeriod_def, quotientBesselPeriod_def, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_assoc _ _ _)

/-- Right complex linearity of `quotientBesselPeriod` under scalar multiplication on `φ_H`. -/
@[simp] theorem quotientBesselPeriod_smul_right {X_G X_H : Type*} [MeasurableSpace X_H]
    (μ_H : Measure X_H) (ι_X : X_H → X_G) (c : ℂ) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) :
    quotientBesselPeriod μ_H ι_X φ_G (c • φ_H) = c * quotientBesselPeriod μ_H ι_X φ_G φ_H := by
  rw [quotientBesselPeriod_def, quotientBesselPeriod_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Petersson-duality representation of `quotientBesselPeriod`. -/
theorem quotientBesselPeriod_eq_automorphicPetersson_star {X_G X_H : Type*} [MeasurableSpace X_H]
    (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) :
    quotientBesselPeriod μ_H ι_X φ_G φ_H =
      automorphicPetersson μ_H (fun x ↦ star (φ_G (ι_X x))) φ_H := by
  rw [quotientBesselPeriod_def, automorphicPetersson_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [star_star]

/-- **Spectral / Hecke Orthogonal Projection Formula**: if `φ_G ∘ ι_X = c • star φ_H + ψ` with
`IsCuspidalOrthogonal μ_H (star ∘ ψ) φ_H`, then `quotientBesselPeriod = c * ‖φ_H‖_{μ_H}²`. -/
theorem quotientBesselPeriod_orthogonal_decomp {X_G X_H : Type*} [MeasurableSpace X_H]
    (μ_H : Measure X_H) (ι_X : X_H → X_G) {φ_G : X_G → ℂ} {φ_H ψ : X_H → ℂ} {c : ℂ}
    (hH : MemLp φ_H 2 μ_H) (hψ : MemLp ψ 2 μ_H)
    (hdecomp : ∀ x, φ_G (ι_X x) = c * star (φ_H x) + ψ x)
    (horth : IsCuspidalOrthogonal μ_H (fun x ↦ star (ψ x)) φ_H) :
    quotientBesselPeriod μ_H ι_X φ_G φ_H = c * (automorphicPeterssonNormSq μ_H φ_H : ℂ) := by
  rw [quotientBesselPeriod_eq_automorphicPetersson_star]
  have hfun : (fun x ↦ star (φ_G (ι_X x))) = (star c • φ_H) + star ψ := funext fun x ↦ by
    rw [hdecomp x, star_add, star_mul, star_star]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
    ring
  have horth' : automorphicPetersson μ_H (star ψ) φ_H = 0 := horth
  rw [hfun, automorphicPetersson_add_left μ_H (hH.const_smul (star c)) hψ.star hH,
    automorphicPetersson_smul_left, star_star, horth', add_zero,
    automorphicPetersson_self_eq_ofReal_normSq]

/-- Nonnegativity of `normalizedBesselQuotient`. -/
theorem normalizedBesselQuotient_nonneg {X_G X_H : Type*}
    [MeasurableSpace X_G] [MeasurableSpace X_H]
    (μ_G : Measure X_G) (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) :
    0 ≤ normalizedBesselQuotient μ_G μ_H ι_X φ_G φ_H :=
  div_nonneg (sq_nonneg _)
    (mul_nonneg (automorphicPeterssonNormSq_nonneg μ_G φ_G)
      (automorphicPeterssonNormSq_nonneg μ_H φ_H))

/-- Vanishing of `normalizedBesselQuotient` when `φ_G = 0`. -/
@[simp] theorem normalizedBesselQuotient_zero_left {X_G X_H : Type*}
    [MeasurableSpace X_G] [MeasurableSpace X_H]
    (μ_G : Measure X_G) (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_H : X_H → ℂ) :
    normalizedBesselQuotient μ_G μ_H ι_X 0 φ_H = 0 := by simp [normalizedBesselQuotient_def]

/-- Vanishing of `normalizedBesselQuotient` when `φ_H = 0`. -/
@[simp] theorem normalizedBesselQuotient_zero_right {X_G X_H : Type*}
    [MeasurableSpace X_G] [MeasurableSpace X_H]
    (μ_G : Measure X_G) (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_G : X_G → ℂ) :
    normalizedBesselQuotient μ_G μ_H ι_X φ_G 0 = 0 := by simp [normalizedBesselQuotient_def]

/-- When both Petersson squared norms are strictly positive, `normalizedBesselQuotient > 0` iff
`quotientBesselPeriod ≠ 0`. -/
theorem normalizedBesselQuotient_pos_iff {X_G X_H : Type*}
    [MeasurableSpace X_G] [MeasurableSpace X_H]
    {μ_G : Measure X_G} {μ_H : Measure X_H} {ι_X : X_H → X_G} {φ_G : X_G → ℂ} {φ_H : X_H → ℂ}
    (hG : 0 < automorphicPeterssonNormSq μ_G φ_G) (hH : 0 < automorphicPeterssonNormSq μ_H φ_H) :
    0 < normalizedBesselQuotient μ_G μ_H ι_X φ_G φ_H ↔
      quotientBesselPeriod μ_H ι_X φ_G φ_H ≠ 0 := by
  rw [normalizedBesselQuotient_def, div_pos_iff_of_pos_right (mul_pos hG hH),
    sq_pos_iff, norm_ne_zero_iff]

/-- **Exact Diagonal `H_ad`-Invariance of the Global Bessel Period**. -/
theorem quotientBesselPeriod_rightTranslate_eq {H_ad G_ad X_G X_H : Type*}
    [Group H_ad] [Group G_ad] [MulAction H_ad X_H] [MulAction G_ad X_G]
    [MeasurableSpace X_H] (μ_H : Measure X_H) (ι_ad : H_ad →* G_ad) (ι_X : X_H → X_G)
    (hμ_H : IsRightMeasurePreserving H_ad μ_H)
    (heqv : ∀ (h : H_ad) (x : X_H), ι_X (h • x) = ι_ad h • ι_X x)
    (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) (h : H_ad) :
    quotientBesselPeriod μ_H ι_X (fun y ↦ φ_G (ι_ad h • y)) (fun x ↦ φ_H (h • x)) =
      quotientBesselPeriod μ_H ι_X φ_G φ_H := by
  rw [quotientBesselPeriod_def, quotientBesselPeriod_def]
  have hcomp : (fun x ↦ φ_G (ι_ad h • ι_X x) * φ_H (h • x)) =
      fun x ↦ (fun z ↦ φ_G (ι_X z) * φ_H z) (smulMeasurableEquiv hμ_H h x) := funext fun x ↦ by
    change φ_G (ι_ad h • ι_X x) * φ_H (h • x) = φ_G (ι_X (h • x)) * φ_H (h • x)
    rw [heqv h x]
  rw [hcomp]
  exact (hμ_H h).integral_comp' (f := smulMeasurableEquiv hμ_H h) (fun z ↦ φ_G (ι_X z) * φ_H z)

/-- **Simultaneous Diagonal `H_ad`-Invariance of the Normalized Period Quotient**. -/
theorem normalizedBesselQuotient_rightTranslate_eq {H_ad G_ad X_G X_H : Type*}
    [Group H_ad] [Group G_ad] [MulAction H_ad X_H] [MulAction G_ad X_G]
    [MeasurableSpace X_G] [MeasurableSpace X_H]
    (μ_G : Measure X_G) (μ_H : Measure X_H) (ι_ad : H_ad →* G_ad) (ι_X : X_H → X_G)
    (hμ_G : IsRightMeasurePreserving G_ad μ_G) (hμ_H : IsRightMeasurePreserving H_ad μ_H)
    (heqv : ∀ (h : H_ad) (x : X_H), ι_X (h • x) = ι_ad h • ι_X x)
    (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) (h : H_ad) :
    normalizedBesselQuotient μ_G μ_H ι_X (fun y ↦ φ_G (ι_ad h • y)) (fun x ↦ φ_H (h • x)) =
      normalizedBesselQuotient μ_G μ_H ι_X φ_G φ_H := by
  rw [normalizedBesselQuotient_def, normalizedBesselQuotient_def,
    quotientBesselPeriod_rightTranslate_eq μ_H ι_ad ι_X hμ_H heqv φ_G φ_H h,
    automorphicPeterssonNormSq_rightTranslate_eq μ_G hμ_G φ_G (ι_ad h),
    automorphicPeterssonNormSq_rightTranslate_eq μ_H hμ_H φ_H h]

/-- **Projective Scale-Freeness of the Normalized Period Quotient** (`c₁ ≠ 0`, `c₂ ≠ 0`). -/
theorem normalizedBesselQuotient_smul {X_G X_H : Type*} [MeasurableSpace X_G] [MeasurableSpace X_H]
    (μ_G : Measure X_G) (μ_H : Measure X_H) (ι_X : X_H → X_G)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ) :
    normalizedBesselQuotient μ_G μ_H ι_X (c₁ • φ_G) (c₂ • φ_H) =
      normalizedBesselQuotient μ_G μ_H ι_X φ_G φ_H := by
  have hc_sq : ‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc₁))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc₂))
  rw [normalizedBesselQuotient_def, normalizedBesselQuotient_def, quotientBesselPeriod_smul_left,
    quotientBesselPeriod_smul_right, automorphicPeterssonNormSq_smul,
    automorphicPeterssonNormSq_smul, norm_mul, norm_mul, mul_pow, mul_pow]
  have hnum : ‖c₁‖ ^ 2 * (‖c₂‖ ^ 2 * ‖quotientBesselPeriod μ_H ι_X φ_G φ_H‖ ^ 2) =
      (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2) * ‖quotientBesselPeriod μ_H ι_X φ_G φ_H‖ ^ 2 := by ring
  have hden : (‖c₁‖ ^ 2 * automorphicPeterssonNormSq μ_G φ_G) *
      (‖c₂‖ ^ 2 * automorphicPeterssonNormSq μ_H φ_H) =
      (‖c₁‖ ^ 2 * ‖c₂‖ ^ 2) *
        (automorphicPeterssonNormSq μ_G φ_G * automorphicPeterssonNormSq μ_H φ_H) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc_sq]

/-- **Central / Diagonal Eigencharacter Vanishing Obstruction**: if `φ_G` transforms under `ι_ad z`
by `χ_G` and `φ_H` under `z` by `χ_H` with `χ_G * χ_H ≠ 1`, then `quotientBesselPeriod = 0`. -/
theorem quotientBesselPeriod_eq_zero_of_eigencharacter_ne {H_ad G_ad X_G X_H : Type*}
    [Group H_ad] [Group G_ad] [MulAction H_ad X_H] [MulAction G_ad X_G]
    [MeasurableSpace X_H] (μ_H : Measure X_H) (ι_ad : H_ad →* G_ad) (ι_X : X_H → X_G)
    (hμ_H : IsRightMeasurePreserving H_ad μ_H)
    (heqv : ∀ (h : H_ad) (x : X_H), ι_X (h • x) = ι_ad h • ι_X x)
    {φ_G : X_G → ℂ} {φ_H : X_H → ℂ} (z : H_ad) {χ_G χ_H : ℂ}
    (hχG : ∀ y, φ_G (ι_ad z • y) = χ_G * φ_G y) (hχH : ∀ x, φ_H (z • x) = χ_H * φ_H x)
    (hne : χ_G * χ_H ≠ 1) :
    quotientBesselPeriod μ_H ι_X φ_G φ_H = 0 := by
  have hinv := quotientBesselPeriod_rightTranslate_eq μ_H ι_ad ι_X hμ_H heqv φ_G φ_H z
  have hfunG : (fun y ↦ φ_G (ι_ad z • y)) = χ_G • φ_G := funext hχG
  have hfunH : (fun x ↦ φ_H (z • x)) = χ_H • φ_H := funext hχH
  rw [hfunG, hfunH, quotientBesselPeriod_smul_left, quotientBesselPeriod_smul_right,
    ← mul_assoc] at hinv
  have hsub : (1 - χ_G * χ_H) * quotientBesselPeriod μ_H ι_X φ_G φ_H = 0 := by
    linear_combination -hinv
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Eigencharacter incompatibility (`χ_G * χ_H ≠ 1`) forces `normalizedBesselQuotient = 0`. -/
theorem normalizedBesselQuotient_eq_zero_of_eigencharacter_ne {H_ad G_ad X_G X_H : Type*}
    [Group H_ad] [Group G_ad] [MulAction H_ad X_H] [MulAction G_ad X_G]
    [MeasurableSpace X_G] [MeasurableSpace X_H]
    (μ_G : Measure X_G) (μ_H : Measure X_H) (ι_ad : H_ad →* G_ad) (ι_X : X_H → X_G)
    (hμ_H : IsRightMeasurePreserving H_ad μ_H)
    (heqv : ∀ (h : H_ad) (x : X_H), ι_X (h • x) = ι_ad h • ι_X x)
    {φ_G : X_G → ℂ} {φ_H : X_H → ℂ} (z : H_ad) {χ_G χ_H : ℂ}
    (hχG : ∀ y, φ_G (ι_ad z • y) = χ_G * φ_G y) (hχH : ∀ x, φ_H (z • x) = χ_H * φ_H x)
    (hne : χ_G * χ_H ≠ 1) :
    normalizedBesselQuotient μ_G μ_H ι_X φ_G φ_H = 0 := by
  rw [normalizedBesselQuotient_def,
    quotientBesselPeriod_eq_zero_of_eigencharacter_ne μ_H ι_ad ι_X hμ_H heqv z hχG hχH hne]
  simp

/-- Square-root `L²` Cauchy--Schwarz bound for `quotientBesselPeriod`. -/
theorem norm_quotientBesselPeriod_le_sqrt {X_G X_H : Type*} [MeasurableSpace X_H]
    (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ)
    (hG : MemLp (φ_G ∘ ι_X) 2 μ_H) (hH : MemLp φ_H 2 μ_H) :
    ‖quotientBesselPeriod μ_H ι_X φ_G φ_H‖ ≤
      Real.sqrt (automorphicPeterssonNormSq μ_H (φ_G ∘ ι_X)) *
        Real.sqrt (automorphicPeterssonNormSq μ_H φ_H) := by
  rw [quotientBesselPeriod_eq_automorphicPetersson_star]
  have hcs := automorphicPetersson_norm_le_sqrt_mul μ_H hG.star hH
  have hst : automorphicPeterssonNormSq μ_H (star (φ_G ∘ ι_X)) =
      automorphicPeterssonNormSq μ_H (φ_G ∘ ι_X) :=
    automorphicPeterssonNormSq_star μ_H (φ_G ∘ ι_X)
  rwa [hst] at hcs

/-- **`L²` Cauchy--Schwarz Period Bound**: for `MemLp (φ_G ∘ ι_X) 2 μ_H` and `MemLp φ_H 2 μ_H`,
`‖quotientBesselPeriod μ_H ι_X φ_G φ_H‖ ^ 2 ≤ ‖φ_G ∘ ι_X‖_{μ_H}² * ‖φ_H‖_{μ_H}²`. -/
theorem normSq_quotientBesselPeriod_le {X_G X_H : Type*} [MeasurableSpace X_H]
    (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ)
    (hG : MemLp (φ_G ∘ ι_X) 2 μ_H) (hH : MemLp φ_H 2 μ_H) :
    ‖quotientBesselPeriod μ_H ι_X φ_G φ_H‖ ^ 2 ≤
      automorphicPeterssonNormSq μ_H (φ_G ∘ ι_X) * automorphicPeterssonNormSq μ_H φ_H := by
  rw [quotientBesselPeriod_eq_automorphicPetersson_star]
  have hcs := automorphicPetersson_normSq_le_mul μ_H hG.star hH
  have hst : automorphicPeterssonNormSq μ_H (star (φ_G ∘ ι_X)) =
      automorphicPeterssonNormSq μ_H (φ_G ∘ ι_X) :=
    automorphicPeterssonNormSq_star μ_H (φ_G ∘ ι_X)
  rwa [hst] at hcs

/-- **Restriction-to-Ambient Norm Ratio Bound** for `normalizedBesselQuotient`. -/
theorem normalizedBesselQuotient_le_restriction_ratio {X_G X_H : Type*}
    [MeasurableSpace X_G] [MeasurableSpace X_H]
    (μ_G : Measure X_G) (μ_H : Measure X_H) (ι_X : X_H → X_G) (φ_G : X_G → ℂ) (φ_H : X_H → ℂ)
    (hG : MemLp (φ_G ∘ ι_X) 2 μ_H) (hH : MemLp φ_H 2 μ_H) :
    normalizedBesselQuotient μ_G μ_H ι_X φ_G φ_H ≤
      automorphicPeterssonNormSq μ_H (φ_G ∘ ι_X) / automorphicPeterssonNormSq μ_G φ_G := by
  rw [normalizedBesselQuotient_def]
  have hcs := normSq_quotientBesselPeriod_le μ_H ι_X φ_G φ_H hG hH
  have hG_nn := automorphicPeterssonNormSq_nonneg μ_G φ_G
  have hH_nn := automorphicPeterssonNormSq_nonneg μ_H φ_H
  have hres_nn := automorphicPeterssonNormSq_nonneg μ_H (φ_G ∘ ι_X)
  by_cases hH0 : automorphicPeterssonNormSq μ_H φ_H = 0
  · rw [hH0, mul_zero, div_zero]
    exact div_nonneg hres_nn hG_nn
  · have hH_pos : 0 < automorphicPeterssonNormSq μ_H φ_H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
    by_cases hG0 : automorphicPeterssonNormSq μ_G φ_G = 0
    · rw [hG0, zero_mul, div_zero, div_zero]
    · have hG_pos : 0 < automorphicPeterssonNormSq μ_G φ_G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      calc ‖quotientBesselPeriod μ_H ι_X φ_G φ_H‖ ^ 2 /
              (automorphicPeterssonNormSq μ_G φ_G * automorphicPeterssonNormSq μ_H φ_H)
          ≤ (automorphicPeterssonNormSq μ_H (φ_G ∘ ι_X) * automorphicPeterssonNormSq μ_H φ_H) /
              (automorphicPeterssonNormSq μ_G φ_G * automorphicPeterssonNormSq μ_H φ_H) :=
            div_le_div_of_nonneg_right hcs (mul_pos hG_pos hH_pos).le
        _ = automorphicPeterssonNormSq μ_H (φ_G ∘ ι_X) / automorphicPeterssonNormSq μ_G φ_G :=
            mul_div_mul_right _ _ hH0

end BesselPeriod

/-! ### 3. Fubini Product Factorization, Multi-Place Euler Products & Strong Approximation -/

section ProductFactorization

/-- Binary product factorization of `automorphicPetersson` on s-finite product spaces. -/
theorem automorphicPetersson_prod_eq_mul {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SFinite μ₁] [SFinite μ₂]
    (φ₁ ψ₁ : X₁ → ℂ) (φ₂ ψ₂ : X₂ → ℂ) :
    automorphicPetersson (μ₁.prod μ₂) (fun x ↦ φ₁ x.1 * φ₂ x.2) (fun x ↦ ψ₁ x.1 * ψ₂ x.2) =
      automorphicPetersson μ₁ φ₁ ψ₁ * automorphicPetersson μ₂ φ₂ ψ₂ := by
  rw [automorphicPetersson_def, automorphicPetersson_def, automorphicPetersson_def,
    ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [star_mul]
  ring

/-- Binary product factorization of `automorphicPeterssonNormSq` on s-finite product spaces. -/
theorem automorphicPeterssonNormSq_prod_eq_mul {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SFinite μ₁] [SFinite μ₂] (φ₁ : X₁ → ℂ) (φ₂ : X₂ → ℂ) :
    automorphicPeterssonNormSq (μ₁.prod μ₂) (fun x ↦ φ₁ x.1 * φ₂ x.2) =
      automorphicPeterssonNormSq μ₁ φ₁ * automorphicPeterssonNormSq μ₂ φ₂ := by
  rw [automorphicPeterssonNormSq_def, automorphicPeterssonNormSq_def,
    automorphicPeterssonNormSq_def, ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, mul_pow]

/-- **Fubini Product Quotient Factorization for `quotientBesselPeriod`** on `[SFinite]` spaces. -/
theorem quotientBesselPeriod_prod_eq_mul {X_G1 X_G2 X_H1 X_H2 : Type*}
    [MeasurableSpace X_H1] [MeasurableSpace X_H2]
    (μ_H1 : Measure X_H1) (μ_H2 : Measure X_H2) [SFinite μ_H1] [SFinite μ_H2]
    (ι_1 : X_H1 → X_G1) (ι_2 : X_H2 → X_G2)
    (φ_G1 : X_G1 → ℂ) (φ_G2 : X_G2 → ℂ) (φ_H1 : X_H1 → ℂ) (φ_H2 : X_H2 → ℂ) :
    quotientBesselPeriod (μ_H1.prod μ_H2) (Prod.map ι_1 ι_2)
        (fun y ↦ φ_G1 y.1 * φ_G2 y.2) (fun x ↦ φ_H1 x.1 * φ_H2 x.2) =
      quotientBesselPeriod μ_H1 ι_1 φ_G1 φ_H1 * quotientBesselPeriod μ_H2 ι_2 φ_G2 φ_H2 := by
  rw [quotientBesselPeriod_def, quotientBesselPeriod_def, quotientBesselPeriod_def,
    ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Prod.map]
  ring

/-- **Fubini Product Quotient Factorization for `normalizedBesselQuotient`** (`[SFinite]`). -/
theorem normalizedBesselQuotient_prod_eq_mul {X_G1 X_G2 X_H1 X_H2 : Type*}
    [MeasurableSpace X_G1] [MeasurableSpace X_G2] [MeasurableSpace X_H1] [MeasurableSpace X_H2]
    (μ_G1 : Measure X_G1) (μ_G2 : Measure X_G2) [SFinite μ_G1] [SFinite μ_G2]
    (μ_H1 : Measure X_H1) (μ_H2 : Measure X_H2) [SFinite μ_H1] [SFinite μ_H2]
    (ι_1 : X_H1 → X_G1) (ι_2 : X_H2 → X_G2)
    (φ_G1 : X_G1 → ℂ) (φ_G2 : X_G2 → ℂ) (φ_H1 : X_H1 → ℂ) (φ_H2 : X_H2 → ℂ) :
    normalizedBesselQuotient (μ_G1.prod μ_G2) (μ_H1.prod μ_H2) (Prod.map ι_1 ι_2)
        (fun y ↦ φ_G1 y.1 * φ_G2 y.2) (fun x ↦ φ_H1 x.1 * φ_H2 x.2) =
      normalizedBesselQuotient μ_G1 μ_H1 ι_1 φ_G1 φ_H1 *
        normalizedBesselQuotient μ_G2 μ_H2 ι_2 φ_G2 φ_H2 := by
  rw [normalizedBesselQuotient_def, normalizedBesselQuotient_def, normalizedBesselQuotient_def,
    quotientBesselPeriod_prod_eq_mul, automorphicPeterssonNormSq_prod_eq_mul,
    automorphicPeterssonNormSq_prod_eq_mul, norm_mul, mul_pow, div_mul_div_comm,
    mul_mul_mul_comm]

/-- Finite-place `Measure.pi` factorization of `automorphicPetersson`. -/
theorem automorphicPetersson_pi_eq_prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (φ ψ : ∀ v, X v → ℂ) :
    automorphicPetersson (Measure.pi μ) (fun x ↦ ∏ v, φ v (x v)) (fun x ↦ ∏ v, ψ v (x v)) =
      ∏ v, automorphicPetersson (μ v) (φ v) (ψ v) := by
  rw [automorphicPetersson_def]
  simp_rw [automorphicPetersson_def]
  rw [← integral_fintype_prod_eq_prod (fun v x ↦ star (φ v x) * ψ v x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [star_prod, ← Finset.prod_mul_distrib]

/-- Finite-place `Measure.pi` factorization of `automorphicPeterssonNormSq`. -/
theorem automorphicPeterssonNormSq_pi_eq_prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (φ : ∀ v, X v → ℂ) :
    automorphicPeterssonNormSq (Measure.pi μ) (fun x ↦ ∏ v, φ v (x v)) =
      ∏ v, automorphicPeterssonNormSq (μ v) (φ v) := by
  rw [automorphicPeterssonNormSq_def]
  simp_rw [automorphicPeterssonNormSq_def]
  rw [← integral_fintype_prod_eq_prod (fun v x ↦ ‖φ v x‖ ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_prod, Finset.prod_pow]

/-- **Finite-Place Euler Factorization of `quotientBesselPeriod`** on `Measure.pi μ_H`. -/
theorem quotientBesselPeriod_pi_eq_prod {ι : Type*} [Fintype ι] {X_G X_H : ι → Type*}
    [∀ v, MeasurableSpace (X_H v)] (μ_H : ∀ v, Measure (X_H v)) [∀ v, SigmaFinite (μ_H v)]
    (ι_X : ∀ v, X_H v → X_G v) (φ_G : ∀ v, X_G v → ℂ) (φ_H : ∀ v, X_H v → ℂ) :
    quotientBesselPeriod (Measure.pi μ_H) (fun x v ↦ ι_X v (x v))
        (fun y ↦ ∏ v, φ_G v (y v)) (fun x ↦ ∏ v, φ_H v (x v)) =
      ∏ v, quotientBesselPeriod (μ_H v) (ι_X v) (φ_G v) (φ_H v) := by
  rw [quotientBesselPeriod_def]
  simp_rw [quotientBesselPeriod_def]
  rw [← integral_fintype_prod_eq_prod (fun v x ↦ φ_G v (ι_X v x) * φ_H v x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Finset.prod_mul_distrib]

/-- **Finite-Place Euler Factorization of `normalizedBesselQuotient`** on `Measure.pi`. -/
theorem normalizedBesselQuotient_pi_eq_prod {ι : Type*} [Fintype ι] {X_G X_H : ι → Type*}
    [∀ v, MeasurableSpace (X_G v)] [∀ v, MeasurableSpace (X_H v)]
    (μ_G : ∀ v, Measure (X_G v)) [∀ v, SigmaFinite (μ_G v)]
    (μ_H : ∀ v, Measure (X_H v)) [∀ v, SigmaFinite (μ_H v)]
    (ι_X : ∀ v, X_H v → X_G v) (φ_G : ∀ v, X_G v → ℂ) (φ_H : ∀ v, X_H v → ℂ) :
    normalizedBesselQuotient (Measure.pi μ_G) (Measure.pi μ_H) (fun x v ↦ ι_X v (x v))
        (fun y ↦ ∏ v, φ_G v (y v)) (fun x ↦ ∏ v, φ_H v (x v)) =
      ∏ v, normalizedBesselQuotient (μ_G v) (μ_H v) (ι_X v) (φ_G v) (φ_H v) := by
  rw [normalizedBesselQuotient_def, quotientBesselPeriod_pi_eq_prod,
    automorphicPeterssonNormSq_pi_eq_prod, automorphicPeterssonNormSq_pi_eq_prod,
    norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  rfl

/-- Specialization of `quotientBesselPeriod_pi_eq_prod` to `Fin m`-indexed place families. -/
theorem quotientBesselPeriod_fin_pi_eq_prod {m : ℕ} {X_G X_H : Fin m → Type*}
    [∀ v, MeasurableSpace (X_H v)] (μ_H : ∀ v, Measure (X_H v)) [∀ v, SigmaFinite (μ_H v)]
    (ι_X : ∀ v, X_H v → X_G v) (φ_G : ∀ v, X_G v → ℂ) (φ_H : ∀ v, X_H v → ℂ) :
    quotientBesselPeriod (Measure.pi μ_H) (fun x v ↦ ι_X v (x v))
        (fun y ↦ ∏ v, φ_G v (y v)) (fun x ↦ ∏ v, φ_H v (x v)) =
      ∏ v, quotientBesselPeriod (μ_H v) (ι_X v) (φ_G v) (φ_H v) :=
  quotientBesselPeriod_pi_eq_prod μ_H ι_X φ_G φ_H

/-- Specialization of `normalizedBesselQuotient_pi_eq_prod` to `Fin m`-indexed place families. -/
theorem normalizedBesselQuotient_fin_pi_eq_prod {m : ℕ} {X_G X_H : Fin m → Type*}
    [∀ v, MeasurableSpace (X_G v)] [∀ v, MeasurableSpace (X_H v)]
    (μ_G : ∀ v, Measure (X_G v)) [∀ v, SigmaFinite (μ_G v)]
    (μ_H : ∀ v, Measure (X_H v)) [∀ v, SigmaFinite (μ_H v)]
    (ι_X : ∀ v, X_H v → X_G v) (φ_G : ∀ v, X_G v → ℂ) (φ_H : ∀ v, X_H v → ℂ) :
    normalizedBesselQuotient (Measure.pi μ_G) (Measure.pi μ_H) (fun x v ↦ ι_X v (x v))
        (fun y ↦ ∏ v, φ_G v (y v)) (fun x ↦ ∏ v, φ_H v (x v)) =
      ∏ v, normalizedBesselQuotient (μ_G v) (μ_H v) (ι_X v) (φ_G v) (φ_H v) :=
  normalizedBesselQuotient_pi_eq_prod μ_G μ_H ι_X φ_G φ_H

/-- **Strong-Approximation Classical Slice Reduction for `quotientBesselPeriod`**. -/
theorem quotientBesselPeriod_strongApprox_slice_eq
    {Γ_G G_inf G_f Γ_H H_inf H_f X_Ginf X_Hinf : Type*}
    [Group Γ_G] [Group G_inf] [Group G_f] [Group Γ_H] [Group H_inf] [Group H_f]
    [MeasurableSpace X_Hinf] (μ_Hinf : Measure X_Hinf) [SFinite μ_Hinf]
    (ι_Ginf : Γ_G →* G_inf) (ι_Gf : Γ_G →* G_f) (K_Ginf : Subgroup G_inf) (K_Gf : Subgroup G_f)
    (χ_Ginf : K_Ginf →* ℂˣ) (hsa_G : ι_Gf.range.IsStrongApproximationPair K_Gf)
    (ι_Hinf : Γ_H →* H_inf) (ι_Hf : Γ_H →* H_f) (K_Hinf : Subgroup H_inf) (K_Hf : Subgroup H_f)
    (χ_Hinf : K_Hinf →* ℂˣ) (hsa_H : ι_Hf.range.IsStrongApproximationPair K_Hf)
    [MeasurableSpace K_Hf] (μ_Hf : Measure K_Hf) [IsProbabilityMeasure μ_Hf]
    (σ_G : X_Ginf → G_inf) (σ_H : X_Hinf → H_inf) (ι_inf : X_Hinf → X_Ginf) (ι_f : K_Hf → K_Gf)
    (Φ_G : Subgroup.adelicAutomorphicSubmodule ι_Ginf ι_Gf K_Ginf K_Gf χ_Ginf ℂ)
    (Φ_H : Subgroup.adelicAutomorphicSubmodule ι_Hinf ι_Hf K_Hinf K_Hf χ_Hinf ℂ) :
    quotientBesselPeriod (μ_Hinf.prod μ_Hf) (Prod.map ι_inf ι_f)
        (fun y ↦ Φ_G.1 (σ_G y.1, (y.2 : G_f))) (fun x ↦ Φ_H.1 (σ_H x.1, (x.2 : H_f))) =
      quotientBesselPeriod μ_Hinf ι_inf
        (fun y ↦ (Subgroup.adelicAutomorphicEquivOfStrongApprox
          ι_Ginf ι_Gf K_Ginf K_Gf χ_Ginf ℂ hsa_G Φ_G : G_inf → ℂ) (σ_G y))
        (fun x ↦ (Subgroup.adelicAutomorphicEquivOfStrongApprox
          ι_Hinf ι_Hf K_Hinf K_Hf χ_Hinf ℂ hsa_H Φ_H : H_inf → ℂ) (σ_H x)) := by
  let fG : X_Ginf → ℂ := fun y ↦ (Subgroup.adelicAutomorphicEquivOfStrongApprox
    ι_Ginf ι_Gf K_Ginf K_Gf χ_Ginf ℂ hsa_G Φ_G : G_inf → ℂ) (σ_G y)
  let fH : X_Hinf → ℂ := fun x ↦ (Subgroup.adelicAutomorphicEquivOfStrongApprox
    ι_Hinf ι_Hf K_Hinf K_Hf χ_Hinf ℂ hsa_H Φ_H : H_inf → ℂ) (σ_H x)
  let oneGf : K_Gf → ℂ := fun _ ↦ 1
  let oneHf : K_Hf → ℂ := fun _ ↦ 1
  have hG_mem := Subgroup.mem_adelicAutomorphicSubmodule_iff.mp Φ_G.2
  have hH_mem := Subgroup.mem_adelicAutomorphicSubmodule_iff.mp Φ_H.2
  have hG_slice : (fun y : X_Ginf × K_Gf ↦ Φ_G.1 (σ_G y.1, (y.2 : G_f))) =
      fun y ↦ fG y.1 * oneGf y.2 := funext fun y ↦ by
    dsimp only [fG, oneGf]
    rw [mul_one, Subgroup.adelicAutomorphicEquivOfStrongApprox_apply]
    simpa only [one_mul] using hG_mem.2.1 (σ_G y.1) 1 y.2.1 y.2.2
  have hH_slice : (fun x : X_Hinf × K_Hf ↦ Φ_H.1 (σ_H x.1, (x.2 : H_f))) =
      fun x ↦ fH x.1 * oneHf x.2 := funext fun x ↦ by
    dsimp only [fH, oneHf]
    rw [mul_one, Subgroup.adelicAutomorphicEquivOfStrongApprox_apply]
    simpa only [one_mul] using hH_mem.2.1 (σ_H x.1) 1 x.2.1 x.2.2
  rw [hG_slice, hH_slice, quotientBesselPeriod_prod_eq_mul μ_Hinf μ_Hf ι_inf ι_f fG oneGf fH oneHf]
  have hprob : quotientBesselPeriod μ_Hf ι_f oneGf oneHf = 1 := by
    simp [quotientBesselPeriod_def, oneGf, oneHf]
  rw [hprob, mul_one]

/-- **Strong-Approximation Classical Slice Reduction for `normalizedBesselQuotient`**. -/
theorem normalizedBesselQuotient_strongApprox_slice_eq
    {Γ_G G_inf G_f Γ_H H_inf H_f X_Ginf X_Hinf : Type*}
    [Group Γ_G] [Group G_inf] [Group G_f] [Group Γ_H] [Group H_inf] [Group H_f]
    [MeasurableSpace X_Ginf] [MeasurableSpace X_Hinf]
    (μ_Ginf : Measure X_Ginf) [SFinite μ_Ginf] (μ_Hinf : Measure X_Hinf) [SFinite μ_Hinf]
    (ι_Ginf : Γ_G →* G_inf) (ι_Gf : Γ_G →* G_f) (K_Ginf : Subgroup G_inf) (K_Gf : Subgroup G_f)
    (χ_Ginf : K_Ginf →* ℂˣ) (hsa_G : ι_Gf.range.IsStrongApproximationPair K_Gf)
    (ι_Hinf : Γ_H →* H_inf) (ι_Hf : Γ_H →* H_f) (K_Hinf : Subgroup H_inf) (K_Hf : Subgroup H_f)
    (χ_Hinf : K_Hinf →* ℂˣ) (hsa_H : ι_Hf.range.IsStrongApproximationPair K_Hf)
    [MeasurableSpace K_Gf] (μ_Gf : Measure K_Gf) [IsProbabilityMeasure μ_Gf]
    [MeasurableSpace K_Hf] (μ_Hf : Measure K_Hf) [IsProbabilityMeasure μ_Hf]
    (σ_G : X_Ginf → G_inf) (σ_H : X_Hinf → H_inf) (ι_inf : X_Hinf → X_Ginf) (ι_f : K_Hf → K_Gf)
    (Φ_G : Subgroup.adelicAutomorphicSubmodule ι_Ginf ι_Gf K_Ginf K_Gf χ_Ginf ℂ)
    (Φ_H : Subgroup.adelicAutomorphicSubmodule ι_Hinf ι_Hf K_Hinf K_Hf χ_Hinf ℂ) :
    normalizedBesselQuotient (μ_Ginf.prod μ_Gf) (μ_Hinf.prod μ_Hf) (Prod.map ι_inf ι_f)
        (fun y ↦ Φ_G.1 (σ_G y.1, (y.2 : G_f))) (fun x ↦ Φ_H.1 (σ_H x.1, (x.2 : H_f))) =
      normalizedBesselQuotient μ_Ginf μ_Hinf ι_inf
        (fun y ↦ (Subgroup.adelicAutomorphicEquivOfStrongApprox
          ι_Ginf ι_Gf K_Ginf K_Gf χ_Ginf ℂ hsa_G Φ_G : G_inf → ℂ) (σ_G y))
        (fun x ↦ (Subgroup.adelicAutomorphicEquivOfStrongApprox
          ι_Hinf ι_Hf K_Hinf K_Hf χ_Hinf ℂ hsa_H Φ_H : H_inf → ℂ) (σ_H x)) := by
  let fG : X_Ginf → ℂ := fun y ↦ (Subgroup.adelicAutomorphicEquivOfStrongApprox
    ι_Ginf ι_Gf K_Ginf K_Gf χ_Ginf ℂ hsa_G Φ_G : G_inf → ℂ) (σ_G y)
  let fH : X_Hinf → ℂ := fun x ↦ (Subgroup.adelicAutomorphicEquivOfStrongApprox
    ι_Hinf ι_Hf K_Hinf K_Hf χ_Hinf ℂ hsa_H Φ_H : H_inf → ℂ) (σ_H x)
  let oneGf : K_Gf → ℂ := fun _ ↦ 1
  let oneHf : K_Hf → ℂ := fun _ ↦ 1
  have hG_mem := Subgroup.mem_adelicAutomorphicSubmodule_iff.mp Φ_G.2
  have hH_mem := Subgroup.mem_adelicAutomorphicSubmodule_iff.mp Φ_H.2
  have hG_slice : (fun y : X_Ginf × K_Gf ↦ Φ_G.1 (σ_G y.1, (y.2 : G_f))) =
      fun y ↦ fG y.1 * oneGf y.2 := funext fun y ↦ by
    dsimp only [fG, oneGf]
    rw [mul_one, Subgroup.adelicAutomorphicEquivOfStrongApprox_apply]
    simpa only [one_mul] using hG_mem.2.1 (σ_G y.1) 1 y.2.1 y.2.2
  have hH_slice : (fun x : X_Hinf × K_Hf ↦ Φ_H.1 (σ_H x.1, (x.2 : H_f))) =
      fun x ↦ fH x.1 * oneHf x.2 := funext fun x ↦ by
    dsimp only [fH, oneHf]
    rw [mul_one, Subgroup.adelicAutomorphicEquivOfStrongApprox_apply]
    simpa only [one_mul] using hH_mem.2.1 (σ_H x.1) 1 x.2.1 x.2.2
  rw [hG_slice, hH_slice,
    normalizedBesselQuotient_prod_eq_mul μ_Ginf μ_Gf μ_Hinf μ_Hf ι_inf ι_f fG oneGf fH oneHf]
  have hq_one : normalizedBesselQuotient μ_Gf μ_Hf ι_f oneGf oneHf = 1 := by
    simp [normalizedBesselQuotient_def, quotientBesselPeriod_def, automorphicPeterssonNormSq_def,
      oneGf, oneHf]
  rw [hq_one, mul_one]

end ProductFactorization

/-! ### 4. Rank-1 Compact Unitary Pair `U(1) ↪ U(2)`, Branching Dichotomy & Multi-Place Laws -/

section RankOneUnitary

open Matrix.UnitaryGroup

/-- The `(0, 0)` matrix entry of any element of `U(1)` lies in the unit circle `unitary ℂ`. -/
theorem torusBesselEntry_mem_unitary (h : Matrix.unitaryGroup (Fin 1) ℂ) :
    (h : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ∈ unitary ℂ := by
  rw [Unitary.mem_iff_star_mul_self]
  simpa [Matrix.mul_apply, Matrix.star_apply] using
    congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp h.2) 0) 0

private lemma star_mul_self_entry_unitaryOne (h : Matrix.unitaryGroup (Fin 1) ℂ) :
    star ((h : Matrix (Fin 1) (Fin 1) ℂ) 0 0) * (h : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 :=
  Unitary.mem_iff_star_mul_self.mp (torusBesselEntry_mem_unitary h)

private lemma norm_entry_unitaryOne (h : Matrix.unitaryGroup (Fin 1) ℂ) :
    ‖(h : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = 1 := by
  have hsq : ‖(h : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (star_mul_self_entry_unitaryOne h)
    simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.one_re] using hre
  have hnn := norm_nonneg ((h : Matrix (Fin 1) (Fin 1) ℂ) 0 0)
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)

/-- Scalar identification homomorphism `U(1) →* unitary ℂ` reading entry `(0, 0)`. -/
def torusBesselUnitaryOneHom : Matrix.unitaryGroup (Fin 1) ℂ →* unitary ℂ where
  toFun h := ⟨(h : Matrix (Fin 1) (Fin 1) ℂ) 0 0, torusBesselEntry_mem_unitary h⟩
  map_one' := Subtype.ext rfl
  map_mul' h₁ h₂ := Subtype.ext <| by simp [Submonoid.coe_mul, Matrix.mul_apply]

/-- Underlying complex value of `torusBesselUnitaryOneHom h` equals entry `(0, 0)` of `h`. -/
@[simp] theorem torusBesselUnitaryOneHom_coe_apply (h : Matrix.unitaryGroup (Fin 1) ℂ) :
    (torusBesselUnitaryOneHom h : ℂ) = (h : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := rfl

/-- Injectivity of `torusBesselUnitaryOneHom : U(1) →* unitary ℂ`. -/
theorem torusBesselUnitaryOneHom_injective : Function.Injective torusBesselUnitaryOneHom := by
  intro h₁ h₂ heq
  ext i j
  fin_cases i
  fin_cases j
  exact congrArg Subtype.val heq

/-- Block-diagonal rank-`1` unitary group embedding `U(1) →* U(2)` sending `h ↦ diag(h_{0,0}, 1)`.
-/
def torusBesselRankOneEmb : Matrix.unitaryGroup (Fin 1) ℂ →* Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.UnitaryGroup.prodBlockSucc ℂ 1).comp
    ((MonoidHom.inl (unitary ℂ) (Matrix.unitaryGroup (Fin 1) ℂ)).comp torusBesselUnitaryOneHom)

/-- Definitional unfolding of `GlobalBessel.torusBesselRankOneEmb`. -/
theorem torusBesselRankOneEmb_def :
    torusBesselRankOneEmb =
      (Matrix.UnitaryGroup.prodBlockSucc ℂ 1).comp
        ((MonoidHom.inl (unitary ℂ) (Matrix.unitaryGroup (Fin 1) ℂ)).comp
          torusBesselUnitaryOneHom) := rfl

/-- Entry `(0, 0)` of `torusBesselRankOneEmb h` equals `h_{0,0}`. -/
@[simp] theorem torusBesselRankOneEmb_apply_zero_zero (h : Matrix.unitaryGroup (Fin 1) ℂ) :
    (torusBesselRankOneEmb h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (h : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
  rw [torusBesselRankOneEmb_def]
  simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inl_apply,
    Matrix.UnitaryGroup.prodBlockSucc_apply_zero_zero, torusBesselUnitaryOneHom_coe_apply]

/-- Entry `(0, 1)` of `torusBesselRankOneEmb h` vanishes. -/
@[simp] theorem torusBesselRankOneEmb_apply_zero_one (h : Matrix.unitaryGroup (Fin 1) ℂ) :
    (torusBesselRankOneEmb h : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
  rw [torusBesselRankOneEmb_def]
  exact Matrix.UnitaryGroup.prodBlockSucc_apply_zero_succ _ 0

/-- Entry `(1, 0)` of `torusBesselRankOneEmb h` vanishes. -/
@[simp] theorem torusBesselRankOneEmb_apply_one_zero (h : Matrix.unitaryGroup (Fin 1) ℂ) :
    (torusBesselRankOneEmb h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  rw [torusBesselRankOneEmb_def]
  exact Matrix.UnitaryGroup.prodBlockSucc_apply_succ_zero _ 0

/-- Entry `(1, 1)` of `torusBesselRankOneEmb h` equals `1`. -/
@[simp] theorem torusBesselRankOneEmb_apply_one_one (h : Matrix.unitaryGroup (Fin 1) ℂ) :
    (torusBesselRankOneEmb h : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
  rw [torusBesselRankOneEmb_def]
  exact Matrix.UnitaryGroup.prodBlockSucc_apply_succ_succ _ 0 0

/-- Continuity of `torusBesselRankOneEmb`. -/
@[continuity, fun_prop] theorem continuous_torusBesselRankOneEmb :
    Continuous torusBesselRankOneEmb := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j ↦ ?_)
  fin_cases i
  · fin_cases j
    · simpa [Function.comp_def] using continuous_subtype_val.matrix_elem (0 : Fin 1) (0 : Fin 1)
    · simpa [Function.comp_def] using continuous_const
  · fin_cases j
    · simpa [Function.comp_def] using continuous_const
    · simpa [Function.comp_def] using continuous_const

/-- Injectivity of `torusBesselRankOneEmb : U(1) →* U(2)`. -/
theorem torusBesselRankOneEmb_injective : Function.Injective torusBesselRankOneEmb := by
  intro h₁ h₂ heq
  ext i j
  fin_cases i
  fin_cases j
  simpa using congrFun (congrFun (congrArg Subtype.val heq) 0) 0

/-- Opposite-group homomorphism `(U(1))ᵐᵒᵖ →* (U(2))ᵐᵒᵖ` induced by `torusBesselRankOneEmb`. -/
def torusBesselRankOneOpHom :
    (Matrix.unitaryGroup (Fin 1) ℂ)ᵐᵒᵖ →* (Matrix.unitaryGroup (Fin 2) ℂ)ᵐᵒᵖ where
  toFun h := MulOpposite.op (torusBesselRankOneEmb h.unop)
  map_one' := by simp
  map_mul' h₁ h₂ := by rw [MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]

/-- Unwrapping `MulOpposite.unop` on `torusBesselRankOneOpHom h`. -/
@[simp] theorem torusBesselRankOneOpHom_unop (h : (Matrix.unitaryGroup (Fin 1) ℂ)ᵐᵒᵖ) :
    (torusBesselRankOneOpHom h).unop = torusBesselRankOneEmb h.unop := rfl

/-- Injectivity of `torusBesselRankOneOpHom : (U(1))ᵐᵒᵖ →* (U(2))ᵐᵒᵖ`. -/
theorem torusBesselRankOneOpHom_injective : Function.Injective torusBesselRankOneOpHom := by
  intro h₁ h₂ heq
  exact MulOpposite.unop_injective
    (torusBesselRankOneEmb_injective (congrArg MulOpposite.unop heq))

/-- Right-multiplication equivariance of `torusBesselRankOneEmb`. -/
theorem torusBesselRankOneEmb_op_smul (h : (Matrix.unitaryGroup (Fin 1) ℂ)ᵐᵒᵖ)
    (x : Matrix.unitaryGroup (Fin 1) ℂ) :
    torusBesselRankOneEmb (h • x) = torusBesselRankOneOpHom h • torusBesselRankOneEmb x := by
  rw [MulOpposite.smul_eq_mul_unop, map_mul]
  rfl

/-- Degree-`k` upper-left matrix-coefficient automorphic mode `g ↦ g_{0,0}^k` on `U(2)`. -/
def torusBesselModeG (k : ℕ) (g : Matrix.unitaryGroup (Fin 2) ℂ) : ℂ :=
  (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ k

/-- Definitional unfolding of `GlobalBessel.torusBesselModeG`. -/
@[simp] theorem torusBesselModeG_apply (k : ℕ) (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    torusBesselModeG k g = (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ k := rfl

/-- Degree-`m` conjugate character mode `h ↦ conj(h_{0,0})^m` on `U(1)`. -/
def torusBesselModeH (m : ℕ) (h : Matrix.unitaryGroup (Fin 1) ℂ) : ℂ :=
  star ((h : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ m

/-- Definitional unfolding of `GlobalBessel.torusBesselModeH`. -/
@[simp] theorem torusBesselModeH_apply (m : ℕ) (h : Matrix.unitaryGroup (Fin 1) ℂ) :
    torusBesselModeH m h = star ((h : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ^ m := rfl

/-- Continuity of `torusBesselModeG k` on `U(2)`. -/
@[continuity, fun_prop] theorem continuous_torusBesselModeG (k : ℕ) :
    Continuous (torusBesselModeG k) := (continuous_subtype_val.matrix_elem 0 0).pow k

/-- Continuity of `torusBesselModeH m` on `U(1)`. -/
@[continuity, fun_prop] theorem continuous_torusBesselModeH (m : ℕ) :
    Continuous (torusBesselModeH m) :=
  (continuous_star.comp (continuous_subtype_val.matrix_elem 0 0)).pow m

private lemma torusBesselModeG_ne_zero (k : ℕ) : torusBesselModeG k ≠ 0 := by
  intro hzero
  simpa using congrFun hzero 1

private lemma circle_exp_pi_div_pow (d : ℕ) (hd : d ≠ 0) :
    (Circle.exp (Real.pi / d) : ℂ) ^ d = -1 := by
  have hd_cast : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hd_cast,
    Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi, Real.sin_pi]
  simp

private lemma circle_coe_mul_star (ζ : Circle) : (ζ : ℂ) * star (ζ : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', ζ.norm_coe, Complex.ofReal_one, one_pow]

private lemma phase_mismatch_mul_eq_neg_one {k m : ℕ} (hkm : k ≠ m) :
    ∃ ζ : Circle, (ζ : ℂ) ^ k * star (ζ : ℂ) ^ m = -1 := by
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · let d : ℕ := m - k
    have hd : d ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    refine ⟨Circle.exp (Real.pi / d), ?_⟩
    have hm : m = k + d := (Nat.add_sub_of_le hlt.le).symm
    rw [hm, pow_add, ← mul_assoc, ← mul_pow, circle_coe_mul_star, one_pow, one_mul, ← star_pow,
      circle_exp_pi_div_pow d hd, star_neg, star_one]
  · let d : ℕ := k - m
    have hd : d ≠ 0 := Nat.sub_ne_zero_of_lt hgt
    refine ⟨Circle.exp (Real.pi / d), ?_⟩
    have hk : k = m + d := (Nat.add_sub_of_le hgt.le).symm
    rw [hk, pow_add, mul_right_comm ((Circle.exp (Real.pi / d) : ℂ) ^ m), ← mul_pow,
      circle_coe_mul_star, one_pow, one_mul, circle_exp_pi_div_pow d hd]

/-- For every `k ≠ 0`, `torusBesselModeG k` is genuinely non-constant on `U(2)`. -/
theorem torusBesselModeG_nonconstant {k : ℕ} (hk : k ≠ 0) :
    ∃ g₁ g₂ : Matrix.unitaryGroup (Fin 2) ℂ, torusBesselModeG k g₁ ≠ torusBesselModeG k g₂ := by
  refine ⟨1, Matrix.permutationUnitary (Equiv.swap 0 1), ?_⟩
  have h1 : torusBesselModeG k 1 = 1 := by simp [torusBesselModeG_apply]
  rw [h1, torusBesselModeG_apply]
  have hswap : ((Matrix.permutationUnitary (Equiv.swap 0 1) :
      Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
    have hmul := coe_mul_permutationUnitary_apply (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      (Equiv.swap (0 : Fin 2) 1) 0 0
    simpa only [one_mul, OneMemClass.coe_one, Equiv.swap_apply_left,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] using hmul
  rw [hswap, zero_pow hk]
  exact one_ne_zero

/-- For every `m ≠ 0`, `torusBesselModeH m` is genuinely non-constant on `U(1)`. -/
theorem torusBesselModeH_nonconstant {m : ℕ} (hm : m ≠ 0) :
    ∃ h₁ h₂ : Matrix.unitaryGroup (Fin 1) ℂ, torusBesselModeH m h₁ ≠ torusBesselModeH m h₂ := by
  let u : Matrix.unitaryGroup (Fin 1) ℂ :=
    TauCeti.unitaryTorusHom (Fin 1) (fun _ ↦ Circle.exp (Real.pi / m))
  refine ⟨1, u, ?_⟩
  have h1 : torusBesselModeH m 1 = 1 := by simp [torusBesselModeH_apply]
  rw [h1, torusBesselModeH_apply]
  have hu : (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (Circle.exp (Real.pi / m) : ℂ) := by simp [u]
  rw [hu, ← star_pow, circle_exp_pi_div_pow m hm, star_neg, star_one]
  exact fun h ↦ (by norm_num : (1 : ℂ) ≠ -1) h

/-- Every character mode `torusBesselModeH m` has unit Petersson squared norm on `U(1)`. -/
@[simp] theorem automorphicPeterssonNormSq_torusBesselModeH (m : ℕ) :
    automorphicPeterssonNormSq (haarProbMeasure 1) (torusBesselModeH m) = 1 := by
  rw [automorphicPeterssonNormSq_def]
  have hpt : ∀ h : Matrix.unitaryGroup (Fin 1) ℂ, ‖torusBesselModeH m h‖ ^ 2 = 1 := fun h ↦ by
    rw [torusBesselModeH_apply, norm_pow, norm_star, norm_entry_unitaryOne h, one_pow, one_pow]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  simp

/-- Strict positivity of `automorphicPeterssonNormSq (haarProbMeasure 2) (torusBesselModeG k)`. -/
theorem automorphicPeterssonNormSq_torusBesselModeG_pos (k : ℕ) :
    0 < automorphicPeterssonNormSq (haarProbMeasure 2) (torusBesselModeG k) :=
  automorphicPeterssonNormSq_pos_of_compact_ne_zero (haarProbMeasure 2)
    (continuous_torusBesselModeG k) (torusBesselModeG_ne_zero k)

/-- Exact Petersson squared norm of `torusBesselModeG 0` on `U(2)` (`= 1`). -/
@[simp] theorem automorphicPeterssonNormSq_torusBesselModeG_zero :
    automorphicPeterssonNormSq (haarProbMeasure 2) (torusBesselModeG 0) = 1 := by
  simp [automorphicPeterssonNormSq_def, torusBesselModeG_apply]

/-- Exact Petersson squared norm of `torusBesselModeG 1` on `U(2)` (`= 1/2`). -/
@[simp] theorem automorphicPeterssonNormSq_torusBesselModeG_one :
    automorphicPeterssonNormSq (haarProbMeasure 2) (torusBesselModeG 1) = (2 : ℝ)⁻¹ := by
  rw [automorphicPeterssonNormSq_def]
  simpa only [torusBesselModeG_apply, pow_one, Nat.cast_ofNat] using
    Matrix.UnitaryGroup.integral_norm_sq_entry (d := 2) (by decide) 0 0

/-- Exact Petersson squared norm of `torusBesselModeG 2` on `U(2)` (`= 1/3`). -/
@[simp] theorem automorphicPeterssonNormSq_torusBesselModeG_two :
    automorphicPeterssonNormSq (haarProbMeasure 2) (torusBesselModeG 2) = (3 : ℝ)⁻¹ := by
  rw [automorphicPeterssonNormSq_def]
  have hpow : ∀ g : Matrix.unitaryGroup (Fin 2) ℂ,
      ‖torusBesselModeG 2 g‖ ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 4 := fun g ↦ by
    rw [torusBesselModeG_apply, norm_pow, ← pow_mul]
  simp_rw [hpow]
  rw [Matrix.UnitaryGroup.integral_norm_fourth_entry (d := 2) (by decide) 0 0]
  norm_num

/-- Distinct character modes `torusBesselModeH k` and `torusBesselModeH m` (`k ≠ m`) are cuspidally
orthogonal on `(U(1), haarProbMeasure 1)`. -/
theorem isCuspidalOrthogonal_torusBesselModeH_of_ne {k m : ℕ} (hkm : k ≠ m) :
    IsCuspidalOrthogonal (haarProbMeasure 1) (torusBesselModeH k) (torusBesselModeH m) := by
  rw [isCuspidalOrthogonal_iff, automorphicPetersson_def]
  obtain ⟨ζ, hζ⟩ := phase_mismatch_mul_eq_neg_one hkm
  let w : ℂ := (ζ : ℂ)
  have hw : w ^ k * star w ^ m = -1 := hζ
  let z : Fin 1 → Circle := fun _ ↦ ζ
  have hz0 : (z 0 : ℂ) = w := rfl
  have hinv := Matrix.UnitaryGroup.integral_mul_right_unitaryTorusHom z
    (fun h : Matrix.unitaryGroup (Fin 1) ℂ ↦ star (torusBesselModeH k h) * torusBesselModeH m h)
  have hpt : ∀ h : Matrix.unitaryGroup (Fin 1) ℂ,
      star (torusBesselModeH k (h * TauCeti.unitaryTorusHom (Fin 1) z)) *
        torusBesselModeH m (h * TauCeti.unitaryTorusHom (Fin 1) z) =
      -(star (torusBesselModeH k h) * torusBesselModeH m h) := fun h ↦ by
    rw [torusBesselModeH_apply, torusBesselModeH_apply, coe_mul_unitaryTorusHom_apply, hz0]
    let a : ℂ := (h : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    change star (star (a * w) ^ k) * star (a * w) ^ m = -(star (star a ^ k) * star a ^ m)
    simp only [star_pow, star_star, star_mul, mul_pow]
    linear_combination (a ^ k * star a ^ m) * hw
  simp_rw [hpt, integral_neg] at hinv
  rw [neg_eq_iff_add_eq_zero, ← two_mul] at hinv
  exact (mul_eq_zero.mp hinv).resolve_left two_ne_zero

/-- Distinct matrix-coefficient modes `torusBesselModeG k` and `torusBesselModeG m` (`k ≠ m`) are
cuspidally orthogonal on `(U(2), haarProbMeasure 2)`. -/
theorem isCuspidalOrthogonal_torusBesselModeG_of_ne {k m : ℕ} (hkm : k ≠ m) :
    IsCuspidalOrthogonal (haarProbMeasure 2) (torusBesselModeG k) (torusBesselModeG m) := by
  rw [isCuspidalOrthogonal_iff, automorphicPetersson_def]
  obtain ⟨ζ, hζ⟩ := phase_mismatch_mul_eq_neg_one hkm.symm
  let w : ℂ := (ζ : ℂ)
  have hw : w ^ m * star w ^ k = -1 := hζ
  let z : Fin 2 → Circle := Function.update 1 0 ζ
  have hz0 : (z 0 : ℂ) = w := by
    dsimp only [z]
    rw [Function.update_self]
  have hinv := Matrix.UnitaryGroup.integral_mul_right_unitaryTorusHom z
    (fun g : Matrix.unitaryGroup (Fin 2) ℂ ↦ star (torusBesselModeG k g) * torusBesselModeG m g)
  have hpt : ∀ g : Matrix.unitaryGroup (Fin 2) ℂ,
      star (torusBesselModeG k (g * TauCeti.unitaryTorusHom (Fin 2) z)) *
        torusBesselModeG m (g * TauCeti.unitaryTorusHom (Fin 2) z) =
      -(star (torusBesselModeG k g) * torusBesselModeG m g) := fun g ↦ by
    rw [torusBesselModeG_apply, torusBesselModeG_apply, coe_mul_unitaryTorusHom_apply, hz0]
    let a : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    change star ((a * w) ^ k) * (a * w) ^ m = -(star (a ^ k) * a ^ m)
    simp only [mul_pow, star_mul, star_pow]
    linear_combination (star a ^ k * a ^ m) * hw
  simp_rw [hpt, integral_neg] at hinv
  rw [neg_eq_iff_add_eq_zero, ← two_mul] at hinv
  exact (mul_eq_zero.mp hinv).resolve_left two_ne_zero

/-- Distinct matrix entries `(i₁, j₁) ≠ (i₂, j₂)` are cuspidally orthogonal on `U(d)`. -/
theorem isCuspidalOrthogonal_haarProbMeasure_entry_of_ne {d : ℕ} {i₁ j₁ i₂ j₂ : Fin d}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    IsCuspidalOrthogonal (haarProbMeasure d)
      (fun g : Matrix.unitaryGroup (Fin d) ℂ ↦ (g : Matrix (Fin d) (Fin d) ℂ) i₁ j₁)
      (fun g : Matrix.unitaryGroup (Fin d) ℂ ↦ (g : Matrix (Fin d) (Fin d) ℂ) i₂ j₂) :=
  Matrix.UnitaryGroup.integral_conj_entry_mul_entry_eq_zero hne

/-- **Matching-Weight Rank-1 Bessel Period Identity** (`k = m`). -/
@[simp] theorem quotientBesselPeriod_torusBesselMode_self (k : ℕ) :
    quotientBesselPeriod (haarProbMeasure 1) torusBesselRankOneEmb
        (torusBesselModeG k) (torusBesselModeH k) = 1 := by
  rw [quotientBesselPeriod_def]
  have hpt : ∀ h : Matrix.unitaryGroup (Fin 1) ℂ,
      torusBesselModeG k (torusBesselRankOneEmb h) * torusBesselModeH k h = 1 := fun h ↦ by
    rw [torusBesselModeG_apply, torusBesselModeH_apply, torusBesselRankOneEmb_apply_zero_zero,
      ← mul_pow, mul_comm, star_mul_self_entry_unitaryOne h, one_pow]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  simp

/-- **Mismatched-Weight Rank-1 Bessel Period Vanishing** (`k ≠ m`), deduced directly from
`quotientBesselPeriod_eq_zero_of_eigencharacter_ne`. -/
theorem quotientBesselPeriod_torusBesselMode_of_ne {k m : ℕ} (hkm : k ≠ m) :
    quotientBesselPeriod (haarProbMeasure 1) torusBesselRankOneEmb
        (torusBesselModeG k) (torusBesselModeH m) = 0 := by
  obtain ⟨ζ, hζ⟩ := phase_mismatch_mul_eq_neg_one hkm
  let u : Matrix.unitaryGroup (Fin 1) ℂ := TauCeti.unitaryTorusHom (Fin 1) (fun _ ↦ ζ)
  have hu00 : (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (ζ : ℂ) := by simp [u]
  refine quotientBesselPeriod_eq_zero_of_eigencharacter_ne
    (haarProbMeasure 1) torusBesselRankOneOpHom torusBesselRankOneEmb
    (isRightMeasurePreserving_mulRight_haarProbMeasure 1)
    torusBesselRankOneEmb_op_smul (MulOpposite.op u)
    (χ_G := (ζ : ℂ) ^ k) (χ_H := star (ζ : ℂ) ^ m) ?_ ?_ ?_
  · intro g
    change torusBesselModeG k (g * torusBesselRankOneEmb u) = (ζ : ℂ) ^ k * torusBesselModeG k g
    rw [torusBesselModeG_apply, torusBesselModeG_apply, Submonoid.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, torusBesselRankOneEmb_apply_zero_zero,
      torusBesselRankOneEmb_apply_one_zero, hu00, mul_zero, add_zero, mul_pow, mul_comm]
  · intro h
    change torusBesselModeH m (h * u) = star (ζ : ℂ) ^ m * torusBesselModeH m h
    rw [torusBesselModeH_apply, torusBesselModeH_apply, Submonoid.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_one, hu00, star_mul, mul_pow, mul_comm]
  · rw [hζ]
    norm_num

/-- **Exact Branching Dichotomy for the Rank-1 Bessel Period** across all `(k, m) ∈ ℕ × ℕ`. -/
theorem quotientBesselPeriod_torusBesselMode_eq_ite (k m : ℕ) :
    quotientBesselPeriod (haarProbMeasure 1) torusBesselRankOneEmb
        (torusBesselModeG k) (torusBesselModeH m) =
      if k = m then 1 else 0 := by
  split_ifs with hkm
  · subst hkm
    exact quotientBesselPeriod_torusBesselMode_self k
  · exact quotientBesselPeriod_torusBesselMode_of_ne hkm

/-- **Exact Central Nonvanishing Dichotomy for `normalizedBesselQuotient`** on `U(1) ↪ U(2)`. -/
theorem normalizedBesselQuotient_torusBesselMode_pos_iff (k m : ℕ) :
    0 < normalizedBesselQuotient (haarProbMeasure 2) (haarProbMeasure 1) torusBesselRankOneEmb
        (torusBesselModeG k) (torusBesselModeH m) ↔ k = m := by
  have hH_pos : 0 < automorphicPeterssonNormSq (haarProbMeasure 1) (torusBesselModeH m) := by
    rw [automorphicPeterssonNormSq_torusBesselModeH]
    exact zero_lt_one
  rw [normalizedBesselQuotient_pos_iff (automorphicPeterssonNormSq_torusBesselModeG_pos k) hH_pos,
    quotientBesselPeriod_torusBesselMode_eq_ite]
  split_ifs with hkm
  · simp [hkm]
  · simp [hkm]

/-- Vanishing characterization for `normalizedBesselQuotient` on `U(1) ↪ U(2)`. -/
theorem normalizedBesselQuotient_torusBesselMode_eq_zero_iff (k m : ℕ) :
    normalizedBesselQuotient (haarProbMeasure 2) (haarProbMeasure 1) torusBesselRankOneEmb
        (torusBesselModeG k) (torusBesselModeH m) = 0 ↔ k ≠ m := by
  have hnn := normalizedBesselQuotient_nonneg (haarProbMeasure 2) (haarProbMeasure 1)
    torusBesselRankOneEmb (torusBesselModeG k) (torusBesselModeH m)
  rw [← not_iff_not, not_ne_iff, ← normalizedBesselQuotient_torusBesselMode_pos_iff k m]
  exact ⟨fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne), fun hpos ↦ hpos.ne'⟩

/-- **Exact Ichino--Ikeda--Zhang Formal-Degree Evaluation at Weight `(1, 1)`** (`= 2`). -/
@[simp] theorem normalizedBesselQuotient_torusBesselMode_one :
    normalizedBesselQuotient (haarProbMeasure 2) (haarProbMeasure 1) torusBesselRankOneEmb
        (torusBesselModeG 1) (torusBesselModeH 1) = 2 := by
  rw [normalizedBesselQuotient_def, quotientBesselPeriod_torusBesselMode_self,
    automorphicPeterssonNormSq_torusBesselModeG_one, automorphicPeterssonNormSq_torusBesselModeH]
  norm_num

/-- **Exact Ichino--Ikeda--Zhang Formal-Degree Evaluation at Weight `(2, 2)`** (`= 3`). -/
@[simp] theorem normalizedBesselQuotient_torusBesselMode_two :
    normalizedBesselQuotient (haarProbMeasure 2) (haarProbMeasure 1) torusBesselRankOneEmb
        (torusBesselModeG 2) (torusBesselModeH 2) = 3 := by
  rw [normalizedBesselQuotient_def, quotientBesselPeriod_torusBesselMode_self,
    automorphicPeterssonNormSq_torusBesselModeG_two, automorphicPeterssonNormSq_torusBesselModeH]
  norm_num

/-- **Unconditional Non-Constant Positive Period Witness on `U(1) ↪ U(2)`**. -/
theorem exists_nonconstant_torusBesselMode_quotient_eq_two :
    ∃ (φ_G : Matrix.unitaryGroup (Fin 2) ℂ → ℂ) (φ_H : Matrix.unitaryGroup (Fin 1) ℂ → ℂ),
      Continuous φ_G ∧ Continuous φ_H ∧
      (∃ g₁ g₂, φ_G g₁ ≠ φ_G g₂) ∧ (∃ h₁ h₂, φ_H h₁ ≠ φ_H h₂) ∧
      quotientBesselPeriod (haarProbMeasure 1) torusBesselRankOneEmb φ_G φ_H = 1 ∧
      normalizedBesselQuotient (haarProbMeasure 2) (haarProbMeasure 1) torusBesselRankOneEmb
        φ_G φ_H = 2 ∧
      0 < normalizedBesselQuotient (haarProbMeasure 2) (haarProbMeasure 1) torusBesselRankOneEmb
        φ_G φ_H :=
  ⟨torusBesselModeG 1, torusBesselModeH 1,
    continuous_torusBesselModeG 1, continuous_torusBesselModeH 1,
    torusBesselModeG_nonconstant one_ne_zero, torusBesselModeH_nonconstant one_ne_zero,
    quotientBesselPeriod_torusBesselMode_self 1, normalizedBesselQuotient_torusBesselMode_one,
    by
      rw [normalizedBesselQuotient_torusBesselMode_one]
      norm_num⟩

/-- **Branching-Parity Sharpness Obstruction on `U(1) ↪ U(2)`** (`k ≠ m`): both Petersson squared
norms are strictly positive, yet `quotientBesselPeriod` and `normalizedBesselQuotient` vanish. -/
theorem torusBesselMode_branching_obstruction {k m : ℕ} (hkm : k ≠ m) :
    0 < automorphicPeterssonNormSq (haarProbMeasure 2) (torusBesselModeG k) ∧
    0 < automorphicPeterssonNormSq (haarProbMeasure 1) (torusBesselModeH m) ∧
    quotientBesselPeriod (haarProbMeasure 1) torusBesselRankOneEmb
      (torusBesselModeG k) (torusBesselModeH m) = 0 ∧
    normalizedBesselQuotient (haarProbMeasure 2) (haarProbMeasure 1) torusBesselRankOneEmb
      (torusBesselModeG k) (torusBesselModeH m) = 0 :=
  ⟨automorphicPeterssonNormSq_torusBesselModeG_pos k,
    by
      rw [automorphicPeterssonNormSq_torusBesselModeH]
      exact zero_lt_one,
    quotientBesselPeriod_torusBesselMode_of_ne hkm,
    (normalizedBesselQuotient_torusBesselMode_eq_zero_iff k m).mpr hkm⟩

/-- **Multi-Place Compact Unitary Euler Product Dichotomy for `quotientBesselPeriod`**. -/
theorem quotientBesselPeriod_pi_torusBesselMode_eq_ite {r : ℕ} (k m : Fin r → ℕ) :
    quotientBesselPeriod (Measure.pi fun _ : Fin r ↦ haarProbMeasure 1)
        (fun x v ↦ torusBesselRankOneEmb (x v))
        (fun y ↦ ∏ v, torusBesselModeG (k v) (y v))
        (fun x ↦ ∏ v, torusBesselModeH (m v) (x v)) =
      if ∀ v, k v = m v then 1 else 0 := by
  rw [quotientBesselPeriod_fin_pi_eq_prod]
  simp_rw [quotientBesselPeriod_torusBesselMode_eq_ite]
  split_ifs with hall
  · refine Finset.prod_eq_one fun v _ ↦ ?_
    simp [hall v]
  · rw [Classical.not_forall] at hall
    obtain ⟨v₀, hv₀⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    simp [hv₀]

/-- **Multi-Place Compact Unitary Euler Product Nonvanishing Criterion**. -/
theorem normalizedBesselQuotient_pi_torusBesselMode_pos_iff {r : ℕ} (k m : Fin r → ℕ) :
    0 < normalizedBesselQuotient
        (Measure.pi fun _ : Fin r ↦ haarProbMeasure 2)
        (Measure.pi fun _ : Fin r ↦ haarProbMeasure 1)
        (fun x v ↦ torusBesselRankOneEmb (x v))
        (fun y ↦ ∏ v, torusBesselModeG (k v) (y v))
        (fun x ↦ ∏ v, torusBesselModeH (m v) (x v)) ↔
      ∀ v, k v = m v := by
  rw [normalizedBesselQuotient_fin_pi_eq_prod]
  refine ⟨fun hpos v ↦ ?_, fun hall ↦ ?_⟩
  · rw [← normalizedBesselQuotient_torusBesselMode_pos_iff (k v) (m v)]
    by_contra hv
    have hnn := normalizedBesselQuotient_nonneg (haarProbMeasure 2) (haarProbMeasure 1)
      torusBesselRankOneEmb (torusBesselModeG (k v)) (torusBesselModeH (m v))
    have hz : normalizedBesselQuotient (haarProbMeasure 2) (haarProbMeasure 1)
        torusBesselRankOneEmb (torusBesselModeG (k v)) (torusBesselModeH (m v)) = 0 :=
      le_antisymm (not_lt.mp hv) hnn
    exact hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ v) hz)
  · refine Finset.prod_pos fun v _ ↦ ?_
    exact (normalizedBesselQuotient_torusBesselMode_pos_iff (k v) (m v)).mpr (hall v)

/-- **Multi-Place Formal-Degree Euler Product Evaluation** (`= 2 ^ r` at weight `(1, 1)`). -/
theorem normalizedBesselQuotient_pi_torusBesselMode_one (r : ℕ) :
    normalizedBesselQuotient
        (Measure.pi fun _ : Fin r ↦ haarProbMeasure 2)
        (Measure.pi fun _ : Fin r ↦ haarProbMeasure 1)
        (fun x v ↦ torusBesselRankOneEmb (x v))
        (fun y ↦ ∏ v, torusBesselModeG 1 (y v))
        (fun x ↦ ∏ v, torusBesselModeH 1 (x v)) = (2 : ℝ) ^ r := by
  rw [normalizedBesselQuotient_fin_pi_eq_prod]
  simp [normalizedBesselQuotient_torusBesselMode_one]

/-- Closed rank-`1` ground witness for `GlobalBessel.IsRightMeasurePreserving` on `U(1)`. -/
theorem isRightMeasurePreserving_mulRight_haarProbMeasure_one :
    IsRightMeasurePreserving (Matrix.unitaryGroup (Fin 1) ℂ)ᵐᵒᵖ (haarProbMeasure 1) :=
  isRightMeasurePreserving_mulRight_haarProbMeasure 1

/-- Closed rank-`2` ground witness for `GlobalBessel.IsRightMeasurePreserving` on `U(2)`. -/
theorem isRightMeasurePreserving_mulRight_haarProbMeasure_two :
    IsRightMeasurePreserving (Matrix.unitaryGroup (Fin 2) ℂ)ᵐᵒᵖ (haarProbMeasure 2) :=
  isRightMeasurePreserving_mulRight_haarProbMeasure 2

/-- Closed ground witness for `GlobalBessel.IsCuspidalOrthogonal` on `U(1)` modes `(0, 1)`. -/
theorem isCuspidalOrthogonal_torusBesselModeH_zero_one :
    IsCuspidalOrthogonal (haarProbMeasure 1) (torusBesselModeH 0) (torusBesselModeH 1) :=
  isCuspidalOrthogonal_torusBesselModeH_of_ne (by decide)

/-- Closed ground witness for `GlobalBessel.IsCuspidalOrthogonal` on `U(2)` modes `(1, 2)`. -/
theorem isCuspidalOrthogonal_torusBesselModeG_one_two :
    IsCuspidalOrthogonal (haarProbMeasure 2) (torusBesselModeG 1) (torusBesselModeG 2) :=
  isCuspidalOrthogonal_torusBesselModeG_of_ne (by decide)

end RankOneUnitary

end GlobalBessel
