module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Parametric Product-Measure Gamma Norms and Stochastic Inequalities

Parametric $L^2((X, \mu_x) \times (Z, \mu_z))$ averaged $\Gamma$-norms, Tonelli and
product-measure bridges between pointwise maps and $L^2(\mu_x)$-valued families, spatial and
stochastic Cauchy--Schwarz and Jensen inequalities, concrete probability models, and sharpness
counterexamples. All results are proved under standard Lean axioms.

## Main declarations

* `PDE.paramGammaNormSq`, `PDE.paramGammaNorm`, `PDE.lpGammaNormSq`, `PDE.lpGammaNorm`:
  parametric $\Gamma$-norm squared and $\Gamma$-norm for pointwise functions `X → Z → ℂ` and
  `L²`-valued families `Z → Lp ℂ 2 μx`, with `_def`, `_nonneg`, `_sq`, and algebraic API lemmas.
* `PDE.lpGammaNormSq_eq_paramGammaNormSq`, `PDE.lpGammaNorm_eq_paramGammaNorm`,
  `PDE.lpGammaNormSq_toLp_eq_paramGammaNormSq`, `PDE.lpGammaNorm_toLp_eq_paramGammaNorm`,
  `PDE.paramGammaNormSq_eq_integral_prod`, `PDE.paramGammaNormSq_eq_eLpNorm_prod_sq`,
  `PDE.paramGammaNorm_eq_eLpNorm_prod`, `PDE.lpGammaNormSq_eq_paramGammaNormSq_of_memLp_prod`,
  `PDE.lpGammaNorm_eq_norm_toLp`: Tonelli and `MemLp` bridges between `Z → Lp ℂ 2 μx`, pointwise
  slicewise `MemLp` maps, and product-measure `L²(μx.prod μz)`.
* `PDE.abs_integral_mul_conj_le_lp`, `PDE.integral_norm_mul_norm_le_lp`,
  `PDE.integrable_mul_star_of_memLp`, `PDE.integral_norm_mul_norm_le_sqrt_mul_sqrt`,
  `PDE.abs_integral_mul_conj_le_memLp`,
  `PDE.norm_integral_le_sqrt_measureReal_univ_mul_sqrt_integral_sq`,
  `PDE.norm_integral_le_sqrt_integral_sq`,
  `PDE.norm_integral_inner_le_sqrt_integral_sq_mul`,
  `PDE.norm_integral_inner_le_lpGammaNorm_mul`,
  `PDE.norm_integral_inner_le_sqrt_measure_mul_lpGammaNorm`,
  `PDE.abs_integral_integral_mul_conj_le_chain`,
  `PDE.abs_integral_integral_mul_conj_le_paramGammaNorm`,
  `PDE.abs_integral_integral_mul_conj_le_sqrt_integral_sq`: spatial Cauchy--Schwarz,
  finite-measure and probability-measure Jensen inequalities, and the stochastic Cauchy--Schwarz
  chain.
* `PDE.uniformFin2Measure`, `PDE.uniformIccNegOneOneMeasure`,
  `PDE.ae_mem_Icc_uniformIccNegOneOneMeasure`,
  `PDE.witness_fin2_gammaNorm_and_cauchySchwarz`,
  `PDE.not_jensen_of_measure_gt_one`,
  `PDE.not_sqrt_measure_cauchySchwarz_of_measure_lt_one`,
  `PDE.not_sqrt_integral_sq_spatial_le_paramGammaNorm_mul`: concrete probability spaces, positive
  Cauchy--Schwarz witness, and sharpness counterexamples.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace PDE

/-! ### Part 1: Product-measure averaged Gamma norms and Tonelli bridges -/

section GammaNorm

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Squared parametric $\Gamma$-norm `∫ z, ∫ x, ‖ψ x z‖ ^ 2 ∂μx ∂μz` on `(X, μx) × (Z, μz)`. -/
def paramGammaNormSq (μx : Measure X) (μz : Measure Z) (ψ : X → Z → ℂ) : ℝ :=
  ∫ z, ∫ x, ‖ψ x z‖ ^ 2 ∂μx ∂μz

/-- Definitional expansion of `paramGammaNormSq`. -/
theorem paramGammaNormSq_def (μx : Measure X) (μz : Measure Z) (ψ : X → Z → ℂ) :
    paramGammaNormSq μx μz ψ = ∫ z, ∫ x, ‖ψ x z‖ ^ 2 ∂μx ∂μz := by rfl

/-- The squared parametric $\Gamma$-norm is nonnegative. -/
theorem paramGammaNormSq_nonneg (μx : Measure X) (μz : Measure Z) (ψ : X → Z → ℂ) :
    0 ≤ paramGammaNormSq μx μz ψ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- The squared parametric $\Gamma$-norm of `0` vanishes. -/
@[simp] theorem paramGammaNormSq_zero (μx : Measure X) (μz : Measure Z) :
    paramGammaNormSq μx μz 0 = 0 := by simp [paramGammaNormSq_def]

/-- Negation preserves the squared parametric $\Gamma$-norm. -/
@[simp] theorem paramGammaNormSq_neg (μx : Measure X) (μz : Measure Z) (ψ : X → Z → ℂ) :
    paramGammaNormSq μx μz (-ψ) = paramGammaNormSq μx μz ψ := by simp [paramGammaNormSq_def]

/-- Scaling by `c : ℂ` multiplies `paramGammaNormSq` by `‖c‖ ^ 2`. -/
theorem paramGammaNormSq_smul (μx : Measure X) (μz : Measure Z) (c : ℂ) (ψ : X → Z → ℂ) :
    paramGammaNormSq μx μz (c • ψ) = ‖c‖ ^ 2 * paramGammaNormSq μx μz ψ := by
  simp only [paramGammaNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    integral_const_mul]

/-- Parametric $\Gamma$-norm `√(∫ z, ∫ x, ‖ψ x z‖ ^ 2 ∂μx ∂μz)` of `ψ : X → Z → ℂ`. -/
def paramGammaNorm (μx : Measure X) (μz : Measure Z) (ψ : X → Z → ℂ) : ℝ :=
  √(paramGammaNormSq μx μz ψ)

/-- Definitional expansion of `paramGammaNorm`. -/
theorem paramGammaNorm_def (μx : Measure X) (μz : Measure Z) (ψ : X → Z → ℂ) :
    paramGammaNorm μx μz ψ = √(paramGammaNormSq μx μz ψ) := by rfl

/-- The parametric $\Gamma$-norm is nonnegative. -/
theorem paramGammaNorm_nonneg (μx : Measure X) (μz : Measure Z) (ψ : X → Z → ℂ) :
    0 ≤ paramGammaNorm μx μz ψ := Real.sqrt_nonneg _

/-- Squaring `paramGammaNorm` recovers `paramGammaNormSq`. -/
@[simp, grind =] theorem paramGammaNorm_sq (μx : Measure X) (μz : Measure Z) (ψ : X → Z → ℂ) :
    paramGammaNorm μx μz ψ ^ 2 = paramGammaNormSq μx μz ψ :=
  Real.sq_sqrt (paramGammaNormSq_nonneg μx μz ψ)

/-- The parametric $\Gamma$-norm of `0` vanishes. -/
@[simp] theorem paramGammaNorm_zero (μx : Measure X) (μz : Measure Z) :
    paramGammaNorm μx μz 0 = 0 := by simp [paramGammaNorm_def]

/-- Negation preserves the parametric $\Gamma$-norm. -/
@[simp] theorem paramGammaNorm_neg (μx : Measure X) (μz : Measure Z) (ψ : X → Z → ℂ) :
    paramGammaNorm μx μz (-ψ) = paramGammaNorm μx μz ψ := by simp [paramGammaNorm_def]

/-- Scaling by `c : ℂ` multiplies `paramGammaNorm` by `‖c‖`. -/
theorem paramGammaNorm_smul (μx : Measure X) (μz : Measure Z) (c : ℂ) (ψ : X → Z → ℂ) :
    paramGammaNorm μx μz (c • ψ) = ‖c‖ * paramGammaNorm μx μz ψ := by
  rw [paramGammaNorm_def, paramGammaNormSq_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), ← paramGammaNorm_def]

/-- Squared parametric $\Gamma$-norm `∫ z, ‖ψ z‖ ^ 2 ∂μz` of `ψ : Z → Lp ℂ 2 μx`. -/
def lpGammaNormSq (μx : Measure X) (μz : Measure Z) (ψ : Z → Lp ℂ 2 μx) : ℝ :=
  ∫ z, ‖ψ z‖ ^ 2 ∂μz

/-- Definitional expansion of `lpGammaNormSq`. -/
theorem lpGammaNormSq_def (μx : Measure X) (μz : Measure Z) (ψ : Z → Lp ℂ 2 μx) :
    lpGammaNormSq μx μz ψ = ∫ z, ‖ψ z‖ ^ 2 ∂μz := by rfl

/-- The squared `Lp`-valued parametric $\Gamma$-norm is nonnegative. -/
theorem lpGammaNormSq_nonneg (μx : Measure X) (μz : Measure Z) (ψ : Z → Lp ℂ 2 μx) :
    0 ≤ lpGammaNormSq μx μz ψ := integral_nonneg fun _ ↦ sq_nonneg _

/-- The squared `Lp`-valued parametric $\Gamma$-norm of `0` vanishes. -/
@[simp] theorem lpGammaNormSq_zero (μx : Measure X) (μz : Measure Z) :
    lpGammaNormSq μx μz 0 = 0 := by simp [lpGammaNormSq_def]

/-- Negation preserves the squared `Lp`-valued parametric $\Gamma$-norm. -/
@[simp] theorem lpGammaNormSq_neg (μx : Measure X) (μz : Measure Z) (ψ : Z → Lp ℂ 2 μx) :
    lpGammaNormSq μx μz (-ψ) = lpGammaNormSq μx μz ψ := by simp [lpGammaNormSq_def]

/-- Scaling by `c : ℂ` multiplies `lpGammaNormSq` by `‖c‖ ^ 2`. -/
theorem lpGammaNormSq_smul (μx : Measure X) (μz : Measure Z) (c : ℂ) (ψ : Z → Lp ℂ 2 μx) :
    lpGammaNormSq μx μz (c • ψ) = ‖c‖ ^ 2 * lpGammaNormSq μx μz ψ := by
  simp only [lpGammaNormSq_def, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul]

/-- Almost everywhere equal `Lp`-valued curves have the same squared $\Gamma$-norm. -/
theorem lpGammaNormSq_congr_ae (μx : Measure X) {μz : Measure Z} {ψ₁ ψ₂ : Z → Lp ℂ 2 μx}
    (h : ψ₁ =ᵐ[μz] ψ₂) : lpGammaNormSq μx μz ψ₁ = lpGammaNormSq μx μz ψ₂ :=
  integral_congr_ae (h.mono fun _ hz ↦ by dsimp only; rw [hz])

/-- Parametric $\Gamma$-norm `√(∫ z, ‖ψ z‖ ^ 2 ∂μz)` of `ψ : Z → Lp ℂ 2 μx`. -/
def lpGammaNorm (μx : Measure X) (μz : Measure Z) (ψ : Z → Lp ℂ 2 μx) : ℝ :=
  √(lpGammaNormSq μx μz ψ)

/-- Definitional expansion of `lpGammaNorm`. -/
theorem lpGammaNorm_def (μx : Measure X) (μz : Measure Z) (ψ : Z → Lp ℂ 2 μx) :
    lpGammaNorm μx μz ψ = √(lpGammaNormSq μx μz ψ) := by rfl

/-- The `Lp`-valued parametric $\Gamma$-norm is nonnegative. -/
theorem lpGammaNorm_nonneg (μx : Measure X) (μz : Measure Z) (ψ : Z → Lp ℂ 2 μx) :
    0 ≤ lpGammaNorm μx μz ψ := Real.sqrt_nonneg _

/-- Squaring `lpGammaNorm` recovers `lpGammaNormSq`. -/
@[simp, grind =] theorem lpGammaNorm_sq (μx : Measure X) (μz : Measure Z) (ψ : Z → Lp ℂ 2 μx) :
    lpGammaNorm μx μz ψ ^ 2 = lpGammaNormSq μx μz ψ :=
  Real.sq_sqrt (lpGammaNormSq_nonneg μx μz ψ)

/-- The `Lp`-valued parametric $\Gamma$-norm of `0` vanishes. -/
@[simp] theorem lpGammaNorm_zero (μx : Measure X) (μz : Measure Z) :
    lpGammaNorm μx μz 0 = 0 := by simp [lpGammaNorm_def]

/-- Negation preserves the `Lp`-valued parametric $\Gamma$-norm. -/
@[simp] theorem lpGammaNorm_neg (μx : Measure X) (μz : Measure Z) (ψ : Z → Lp ℂ 2 μx) :
    lpGammaNorm μx μz (-ψ) = lpGammaNorm μx μz ψ := by simp [lpGammaNorm_def]

/-- Scaling by `c : ℂ` multiplies `lpGammaNorm` by `‖c‖`. -/
theorem lpGammaNorm_smul (μx : Measure X) (μz : Measure Z) (c : ℂ) (ψ : Z → Lp ℂ 2 μx) :
    lpGammaNorm μx μz (c • ψ) = ‖c‖ * lpGammaNorm μx μz ψ := by
  rw [lpGammaNorm_def, lpGammaNormSq_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), ← lpGammaNorm_def]

/-- Almost everywhere equal `Lp`-valued curves have the same $\Gamma$-norm. -/
theorem lpGammaNorm_congr_ae (μx : Measure X) {μz : Measure Z} {ψ₁ ψ₂ : Z → Lp ℂ 2 μx}
    (h : ψ₁ =ᵐ[μz] ψ₂) : lpGammaNorm μx μz ψ₁ = lpGammaNorm μx μz ψ₂ := by
  rw [lpGammaNorm_def, lpGammaNormSq_congr_ae μx h, ← lpGammaNorm_def]

/-- **Slicewise Tonelli bridge:** if `ψLp : Z → Lp ℂ 2 μx` agrees with `x ↦ ψ x z` for
`μz`-almost every `z`, then `lpGammaNormSq μx μz ψLp = paramGammaNormSq μx μz ψ`. -/
theorem lpGammaNormSq_eq_paramGammaNormSq (μx : Measure X) (μz : Measure Z)
    {ψLp : Z → Lp ℂ 2 μx} {ψ : X → Z → ℂ}
    (hψ : ∀ᵐ z ∂μz, (ψLp z : X → ℂ) =ᵐ[μx] fun x ↦ ψ x z) :
    lpGammaNormSq μx μz ψLp = paramGammaNormSq μx μz ψ := by
  rw [lpGammaNormSq_def, paramGammaNormSq_def]
  refine integral_congr_ae (hψ.mono fun z hz ↦ ?_)
  dsimp only; rw [← Lp.integral_norm_sq_eq_norm_sq (ψLp z)]
  exact integral_congr_ae (hz.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Slicewise equality of `lpGammaNorm` and `paramGammaNorm`. -/
theorem lpGammaNorm_eq_paramGammaNorm (μx : Measure X) (μz : Measure Z)
    {ψLp : Z → Lp ℂ 2 μx} {ψ : X → Z → ℂ}
    (hψ : ∀ᵐ z ∂μz, (ψLp z : X → ℂ) =ᵐ[μx] fun x ↦ ψ x z) :
    lpGammaNorm μx μz ψLp = paramGammaNorm μx μz ψ := by
  rw [lpGammaNorm_def, paramGammaNorm_def, lpGammaNormSq_eq_paramGammaNormSq μx μz hψ]

/-- Bridge from a family of `MemLp` slices to `lpGammaNormSq`. -/
theorem lpGammaNormSq_toLp_eq_paramGammaNormSq (μx : Measure X) (μz : Measure Z)
    {ψ : X → Z → ℂ} (hψ : ∀ z, MemLp (fun x ↦ ψ x z) 2 μx) :
    lpGammaNormSq μx μz (fun z ↦ (hψ z).toLp (fun x ↦ ψ x z)) = paramGammaNormSq μx μz ψ :=
  lpGammaNormSq_eq_paramGammaNormSq μx μz
    (Filter.Eventually.of_forall fun z ↦ (hψ z).coeFn_toLp)

/-- Bridge from a family of `MemLp` slices to `lpGammaNorm`. -/
theorem lpGammaNorm_toLp_eq_paramGammaNorm (μx : Measure X) (μz : Measure Z)
    {ψ : X → Z → ℂ} (hψ : ∀ z, MemLp (fun x ↦ ψ x z) 2 μx) :
    lpGammaNorm μx μz (fun z ↦ (hψ z).toLp (fun x ↦ ψ x z)) = paramGammaNorm μx μz ψ := by
  rw [lpGammaNorm_def, paramGammaNorm_def, lpGammaNormSq_toLp_eq_paramGammaNormSq μx μz hψ]

/-- For `ψ ∈ L²(μx.prod μz)`, `paramGammaNormSq` equals the product-measure `L²` integral. -/
theorem paramGammaNormSq_eq_integral_prod {μx : Measure X} {μz : Measure Z} [SFinite μx]
    [SFinite μz] {ψ : X → Z → ℂ} (hψ : MemLp (Function.uncurry ψ) 2 (μx.prod μz)) :
    paramGammaNormSq μx μz ψ = ∫ p : X × Z, ‖ψ p.1 p.2‖ ^ 2 ∂(μx.prod μz) := by
  have hint : Integrable (fun p : X × Z ↦ ‖ψ p.1 p.2‖ ^ 2) (μx.prod μz) :=
    (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).1 hψ
  rw [paramGammaNormSq_def, ← integral_prod_symm _ hint]

/-- For `ψ ∈ L²(μx.prod μz)`, `paramGammaNormSq` equals
`(eLpNorm (uncurry ψ) 2 (μx.prod μz)) ^ 2`. -/
theorem paramGammaNormSq_eq_eLpNorm_prod_sq {μx : Measure X} {μz : Measure Z} [SFinite μx]
    [SFinite μz] {ψ : X → Z → ℂ} (hψ : MemLp (Function.uncurry ψ) 2 (μx.prod μz)) :
    paramGammaNormSq μx μz ψ = (eLpNorm (Function.uncurry ψ) 2 (μx.prod μz)).toReal ^ 2 := by
  have h := hψ.norm_toLp_sq; rw [Lp.norm_toLp] at h
  rw [paramGammaNormSq_eq_integral_prod hψ]; simpa [Function.uncurry] using h.symm

/-- For `ψ ∈ L²(μx.prod μz)`, `paramGammaNorm` equals the product-space `L²` seminorm. -/
theorem paramGammaNorm_eq_eLpNorm_prod {μx : Measure X} {μz : Measure Z} [SFinite μx]
    [SFinite μz] {ψ : X → Z → ℂ} (hψ : MemLp (Function.uncurry ψ) 2 (μx.prod μz)) :
    paramGammaNorm μx μz ψ = (eLpNorm (Function.uncurry ψ) 2 (μx.prod μz)).toReal := by
  rw [paramGammaNorm_def, paramGammaNormSq_eq_eLpNorm_prod_sq hψ,
    Real.sqrt_sq ENNReal.toReal_nonneg]

/-- For `ψ ∈ L²(μx.prod μz)`, a.e. `z`-slice lies in `L²(μx)` and the integral swaps order. -/
theorem lpGammaNormSq_eq_paramGammaNormSq_of_memLp_prod {μx : Measure X} {μz : Measure Z}
    [SFinite μx] [SFinite μz] {ψ : X → Z → ℂ}
    (hψ : MemLp (Function.uncurry ψ) 2 (μx.prod μz)) :
    (∀ᵐ z ∂μz, MemLp (fun x ↦ ψ x z) 2 μx) ∧
      paramGammaNormSq μx μz ψ = ∫ x, ∫ z, ‖ψ x z‖ ^ 2 ∂μz ∂μx := by
  have hswap : MemLp (fun p : Z × X ↦ ψ p.2 p.1) 2 (μz.prod μx) :=
    hψ.comp_measurePreserving Measure.measurePreserving_swap
  have hint : Integrable (Function.uncurry fun x z ↦ ‖ψ x z‖ ^ 2) (μx.prod μz) :=
    (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).1 hψ
  exact ⟨hswap.ae_memLp_prod_right,
    (paramGammaNormSq_eq_integral_prod hψ).trans (integral_prod _ hint)⟩

/-- For `ψ ∈ MemLp _ 2 μz` into `Lp ℂ 2 μx`, `lpGammaNorm` equals `‖hψ.toLp ψ‖`. -/
theorem lpGammaNorm_eq_norm_toLp (μx : Measure X) {μz : Measure Z} {ψ : Z → Lp ℂ 2 μx}
    (hψ : MemLp ψ 2 μz) : lpGammaNorm μx μz ψ = ‖hψ.toLp ψ‖ := by
  rw [lpGammaNorm_def, lpGammaNormSq_def, ← hψ.norm_toLp_sq, Real.sqrt_sq (norm_nonneg _)]

end GammaNorm

/-! ### Part 2: Spatial Cauchy--Schwarz, Jensen, and Stochastic Cauchy--Schwarz Chain -/

section CauchySchwarzChain

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

private lemma integrable_mul_of_memLp_two {μ : Measure Z} {f g : Z → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun z ↦ f z * g z) μ := by
  have : ENNReal.HolderTriple 2 2 1 := by
    simpa [ENNReal.inv_two_add_inv_two] using ENNReal.HolderTriple.of (2 : ℝ≥0∞) 2
  exact hf.integrable_mul hg

/-- **Spatial Cauchy--Schwarz on `Lp ℂ 2 μx`:** `‖∫ x, f x * star (g x) ∂μx‖ ≤ ‖f‖ * ‖g‖`. -/
theorem abs_integral_mul_conj_le_lp (μx : Measure X) (f g : Lp ℂ 2 μx) :
    ‖∫ x, f x * star (g x) ∂μx‖ ≤ ‖f‖ * ‖g‖ := by
  have hinner : ∫ x, f x * star (g x) ∂μx = ⟪g, f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, starRingEnd_apply]
  rw [hinner, mul_comm ‖f‖ ‖g‖]
  exact norm_inner_le_norm g f

/-- Real spatial Cauchy--Schwarz on `Lp ℂ 2 μx`: `∫ x, ‖f x‖ * ‖g x‖ ∂μx ≤ ‖f‖ * ‖g‖`. -/
theorem integral_norm_mul_norm_le_lp (μx : Measure X) (f g : Lp ℂ 2 μx) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μx ≤ ‖f‖ * ‖g‖ := by
  have hsq : (∫ x, ‖f x‖ * ‖g x‖ ∂μx) ^ 2 ≤ (‖f‖ * ‖g‖) ^ 2 := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (Lp.memLp f).norm (Lp.memLp g).norm
    rwa [Lp.integral_norm_sq_eq_norm_sq f, Lp.integral_norm_sq_eq_norm_sq g, ← mul_pow] at hcs
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsq

/-- Pointwise product `x ↦ f x * star (g x)` of two `MemLp _ 2 μx` functions is integrable. -/
theorem integrable_mul_star_of_memLp {μx : Measure X} {f g : X → ℂ}
    (hf : MemLp f 2 μx) (hg : MemLp g 2 μx) : Integrable (fun x ↦ f x * star (g x)) μx := by
  have h : (fun x ↦ f x * star (g x)) = fun x ↦ ⟪g x, f x⟫_ℂ := by
    ext x; rw [RCLike.inner_apply, starRingEnd_apply]
  rw [h]; exact hg.integrable_inner hf

/-- Pointwise `MemLp` real spatial Cauchy--Schwarz:
`∫ x, ‖f x‖ * ‖g x‖ ∂μx ≤ √(∫ x, ‖f x‖ ^ 2 ∂μx) * √(∫ x, ‖g x‖ ^ 2 ∂μx)`. -/
theorem integral_norm_mul_norm_le_sqrt_mul_sqrt {μx : Measure X} {f g : X → ℂ}
    (hf : MemLp f 2 μx) (hg : MemLp g 2 μx) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μx ≤ √(∫ x, ‖f x‖ ^ 2 ∂μx) * √(∫ x, ‖g x‖ ^ 2 ∂μx) := by
  have hsq : (∫ x, ‖f x‖ * ‖g x‖ ∂μx) ^ 2 ≤
      (√(∫ x, ‖f x‖ ^ 2 ∂μx) * √(∫ x, ‖g x‖ ^ 2 ∂μx)) ^ 2 := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf.norm hg.norm
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsq

/-- Pointwise `MemLp` spatial Cauchy--Schwarz:
`‖∫ x, f x * star (g x) ∂μx‖ ≤ √(∫ x, ‖f x‖ ^ 2 ∂μx) * √(∫ x, ‖g x‖ ^ 2 ∂μx)`. -/
theorem abs_integral_mul_conj_le_memLp {μx : Measure X} {f g : X → ℂ}
    (hf : MemLp f 2 μx) (hg : MemLp g 2 μx) :
    ‖∫ x, f x * star (g x) ∂μx‖ ≤ √(∫ x, ‖f x‖ ^ 2 ∂μx) * √(∫ x, ‖g x‖ ^ 2 ∂μx) :=
  (norm_integral_le_integral_norm _).trans <|
    (by simp_rw [norm_mul, norm_star] :
      ∫ x, ‖f x * star (g x)‖ ∂μx = ∫ x, ‖f x‖ * ‖g x‖ ∂μx) ▸
      integral_norm_mul_norm_le_sqrt_mul_sqrt hf hg

/-- **Finite-measure Jensen / $L^1$--$L^2$ inequality:**
`‖∫ z, h z ∂μz‖ ≤ √(μz.real Set.univ) * √(∫ z, ‖h z‖ ^ 2 ∂μz)`. -/
theorem norm_integral_le_sqrt_measureReal_univ_mul_sqrt_integral_sq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μz : Measure Z} [IsFiniteMeasure μz] {h : Z → E}
    (hh : MemLp h 2 μz) :
    ‖∫ z, h z ∂μz‖ ≤ √(μz.real Set.univ) * √(∫ z, ‖h z‖ ^ 2 ∂μz) := by
  have hint_sq : IntegrableOn (fun z ↦ ‖h z‖ ^ 2) Set.univ μz := by
    rw [integrableOn_univ]
    exact (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have hcs := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun z ↦ ‖h z‖) Set.univ (measure_ne_top μz Set.univ) hint_sq
  rw [setIntegral_univ, setIntegral_univ] at hcs
  refine (norm_integral_le_integral_norm h).trans (le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_)
  rwa [mul_pow, Real.sq_sqrt measureReal_nonneg,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- **Probability-measure Jensen inequality:** `‖∫ z, h z ∂μz‖ ≤ √(∫ z, ‖h z‖ ^ 2 ∂μz)`. -/
theorem norm_integral_le_sqrt_integral_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μz : Measure Z} [IsProbabilityMeasure μz] {h : Z → E} (hh : MemLp h 2 μz) :
    ‖∫ z, h z ∂μz‖ ≤ √(∫ z, ‖h z‖ ^ 2 ∂μz) := by
  simpa [probReal_univ] using norm_integral_le_sqrt_measureReal_univ_mul_sqrt_integral_sq hh

/-- **Stochastic Cauchy--Schwarz in a complex inner product space `H`:**
`‖∫ z, ⟪f z, g z⟫_ℂ ∂μz‖ ≤ √(∫ z, ‖f z‖ ^ 2 ∂μz) * √(∫ z, ‖g z‖ ^ 2 ∂μz)`. -/
theorem norm_integral_inner_le_sqrt_integral_sq_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μz : Measure Z} {f g : Z → H}
    (hf : MemLp f 2 μz) (hg : MemLp g 2 μz) :
    ‖∫ z, ⟪f z, g z⟫_ℂ ∂μz‖ ≤ √(∫ z, ‖f z‖ ^ 2 ∂μz) * √(∫ z, ‖g z‖ ^ 2 ∂μz) := by
  have h1 : ‖∫ z, ⟪f z, g z⟫_ℂ ∂μz‖ ≤ ∫ z, ‖f z‖ * ‖g z‖ ∂μz :=
    (norm_integral_le_integral_norm _).trans (integral_mono (hf.integrable_inner hg).norm
      (integrable_mul_of_memLp_two hf.norm hg.norm) fun z ↦ norm_inner_le_norm (f z) (g z))
  have h2 : (∫ z, ‖f z‖ * ‖g z‖ ∂μz) ^ 2 ≤
      (√(∫ z, ‖f z‖ ^ 2 ∂μz) * √(∫ z, ‖g z‖ ^ 2 ∂μz)) ^ 2 := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf.norm hg.norm
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h2)

/-- **Stochastic Cauchy--Schwarz for `Lp ℂ 2 μx`-valued families:** for any measure `μz` (in
particular finite and probability measures),
`‖∫ z, ⟪f z, g z⟫_ℂ ∂μz‖ ≤ lpGammaNorm μx μz f * lpGammaNorm μx μz g`. -/
theorem norm_integral_inner_le_lpGammaNorm_mul (μx : Measure X) {μz : Measure Z}
    {f g : Z → Lp ℂ 2 μx} (hf : MemLp f 2 μz) (hg : MemLp g 2 μz) :
    ‖∫ z, ⟪f z, g z⟫_ℂ ∂μz‖ ≤ lpGammaNorm μx μz f * lpGammaNorm μx μz g :=
  norm_integral_inner_le_sqrt_integral_sq_mul hf hg

/-- Finite-measure scaled stochastic Cauchy--Schwarz when `1 ≤ μz.real Set.univ`. (Sharpness:
`not_sqrt_measure_cauchySchwarz_of_measure_lt_one` shows `√(μz.real Set.univ)` fails when
`0 < μz.real Set.univ < 1`.) -/
theorem norm_integral_inner_le_sqrt_measure_mul_lpGammaNorm (μx : Measure X) {μz : Measure Z}
    (hμ : 1 ≤ μz.real Set.univ) {f g : Z → Lp ℂ 2 μx} (hf : MemLp f 2 μz) (hg : MemLp g 2 μz) :
    ‖∫ z, ⟪f z, g z⟫_ℂ ∂μz‖ ≤
      √(μz.real Set.univ) * lpGammaNorm μx μz f * lpGammaNorm μx μz g := by
  have h1 : 1 ≤ √(μz.real Set.univ) := Real.one_le_sqrt.mpr hμ
  calc ‖∫ z, ⟪f z, g z⟫_ℂ ∂μz‖ ≤ 1 * (lpGammaNorm μx μz f * lpGammaNorm μx μz g) := by
        simpa only [one_mul] using norm_integral_inner_le_lpGammaNorm_mul μx hf hg
    _ ≤ √(μz.real Set.univ) * (lpGammaNorm μx μz f * lpGammaNorm μx μz g) :=
        mul_le_mul_of_nonneg_right h1
          (mul_nonneg (lpGammaNorm_nonneg _ _ _) (lpGammaNorm_nonneg _ _ _))
    _ = √(μz.real Set.univ) * lpGammaNorm μx μz f * lpGammaNorm μx μz g := (mul_assoc _ _ _).symm

/-- **Spatial-then-stochastic Cauchy--Schwarz chain for pointwise functions:**
`‖∫ z, ∫ x, f x z * star (g x z) ∂μx ∂μz‖ ≤ ∫ z, ∫ x, ‖f x z‖ * ‖g x z‖ ∂μx ∂μz ≤`
`∫ z, √(∫ x, ‖f x z‖ ^ 2 ∂μx) * √(∫ x, ‖g x z‖ ^ 2 ∂μx) ∂μz ≤`
`paramGammaNorm μx μz f * paramGammaNorm μx μz g`. -/
theorem abs_integral_integral_mul_conj_le_chain {μx : Measure X} {μz : Measure Z}
    {f g : X → Z → ℂ} (hf_slice : ∀ z, MemLp (fun x ↦ f x z) 2 μx)
    (hg_slice : ∀ z, MemLp (fun x ↦ g x z) 2 μx)
    (h_inner_int : Integrable (fun z ↦ ∫ x, f x z * star (g x z) ∂μx) μz)
    (h_abs_int : Integrable (fun z ↦ ∫ x, ‖f x z‖ * ‖g x z‖ ∂μx) μz)
    (hf_outer : MemLp (fun z ↦ √(∫ x, ‖f x z‖ ^ 2 ∂μx)) 2 μz)
    (hg_outer : MemLp (fun z ↦ √(∫ x, ‖g x z‖ ^ 2 ∂μx)) 2 μz) :
    ‖∫ z, ∫ x, f x z * star (g x z) ∂μx ∂μz‖ ≤ ∫ z, ∫ x, ‖f x z‖ * ‖g x z‖ ∂μx ∂μz ∧
      ∫ z, ∫ x, ‖f x z‖ * ‖g x z‖ ∂μx ∂μz ≤
        ∫ z, √(∫ x, ‖f x z‖ ^ 2 ∂μx) * √(∫ x, ‖g x z‖ ^ 2 ∂μx) ∂μz ∧
      ∫ z, √(∫ x, ‖f x z‖ ^ 2 ∂μx) * √(∫ x, ‖g x z‖ ^ 2 ∂μx) ∂μz ≤
        paramGammaNorm μx μz f * paramGammaNorm μx μz g := by
  have hstep1 : ‖∫ z, ∫ x, f x z * star (g x z) ∂μx ∂μz‖ ≤
      ∫ z, ∫ x, ‖f x z‖ * ‖g x z‖ ∂μx ∂μz :=
    (norm_integral_le_integral_norm _).trans (integral_mono h_inner_int.norm h_abs_int fun z ↦
      (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_mul, norm_star]))
  have hstep2 : ∫ z, ∫ x, ‖f x z‖ * ‖g x z‖ ∂μx ∂μz ≤
      ∫ z, √(∫ x, ‖f x z‖ ^ 2 ∂μx) * √(∫ x, ‖g x z‖ ^ 2 ∂μx) ∂μz :=
    integral_mono h_abs_int (integrable_mul_of_memLp_two hf_outer hg_outer) fun z ↦
      integral_norm_mul_norm_le_sqrt_mul_sqrt (hf_slice z) (hg_slice z)
  have hstep3 : ∫ z, √(∫ x, ‖f x z‖ ^ 2 ∂μx) * √(∫ x, ‖g x z‖ ^ 2 ∂μx) ∂μz ≤
      paramGammaNorm μx μz f * paramGammaNorm μx μz g := by
    have hsq : (∫ z, √(∫ x, ‖f x z‖ ^ 2 ∂μx) * √(∫ x, ‖g x z‖ ^ 2 ∂μx) ∂μz) ^ 2 ≤
        (paramGammaNorm μx μz f * paramGammaNorm μx μz g) ^ 2 := by
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_outer hg_outer
      simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs
      rwa [mul_pow, paramGammaNorm_sq, paramGammaNorm_sq, paramGammaNormSq_def,
        paramGammaNormSq_def]
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (paramGammaNorm_nonneg _ _ _) (paramGammaNorm_nonneg _ _ _)) hsq
  exact ⟨hstep1, hstep2, hstep3⟩

/-- Pointwise parametric $\Gamma$-norm Cauchy--Schwarz bound from the chain above. -/
theorem abs_integral_integral_mul_conj_le_paramGammaNorm {μx : Measure X} {μz : Measure Z}
    {f g : X → Z → ℂ} (hf_slice : ∀ z, MemLp (fun x ↦ f x z) 2 μx)
    (hg_slice : ∀ z, MemLp (fun x ↦ g x z) 2 μx)
    (h_inner_int : Integrable (fun z ↦ ∫ x, f x z * star (g x z) ∂μx) μz)
    (h_abs_int : Integrable (fun z ↦ ∫ x, ‖f x z‖ * ‖g x z‖ ∂μx) μz)
    (hf_outer : MemLp (fun z ↦ √(∫ x, ‖f x z‖ ^ 2 ∂μx)) 2 μz)
    (hg_outer : MemLp (fun z ↦ √(∫ x, ‖g x z‖ ^ 2 ∂μx)) 2 μz) :
    ‖∫ z, ∫ x, f x z * star (g x z) ∂μx ∂μz‖ ≤
      paramGammaNorm μx μz f * paramGammaNorm μx μz g := by
  obtain ⟨h1, h2, h3⟩ := abs_integral_integral_mul_conj_le_chain
    hf_slice hg_slice h_inner_int h_abs_int hf_outer hg_outer
  exact h1.trans (h2.trans h3)

/-- First (Jensen) step of the pointwise chain on a probability space:
`‖∫ z, ∫ x, f x z * star (g x z) ∂μx ∂μz‖ ≤ √(∫ z, (∫ x, ‖f x z‖ * ‖g x z‖ ∂μx) ^ 2 ∂μz)`.
(The further step to `paramGammaNorm f * paramGammaNorm g` fails in general even on a
probability space; see `not_sqrt_integral_sq_spatial_le_paramGammaNorm_mul`.) -/
theorem abs_integral_integral_mul_conj_le_sqrt_integral_sq {μx : Measure X} {μz : Measure Z}
    [IsProbabilityMeasure μz] {f g : X → Z → ℂ}
    (h_inner_int : Integrable (fun z ↦ ∫ x, f x z * star (g x z) ∂μx) μz)
    (h_abs_mem : MemLp (fun z ↦ ∫ x, ‖f x z‖ * ‖g x z‖ ∂μx) 2 μz) :
    ‖∫ z, ∫ x, f x z * star (g x z) ∂μx ∂μz‖ ≤
      √(∫ z, (∫ x, ‖f x z‖ * ‖g x z‖ ∂μx) ^ 2 ∂μz) := by
  have h1 : ‖∫ z, ∫ x, f x z * star (g x z) ∂μx ∂μz‖ ≤
      ∫ z, ∫ x, ‖f x z‖ * ‖g x z‖ ∂μx ∂μz :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono h_inner_int.norm (h_abs_mem.integrable one_le_two) fun z ↦
        (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_mul, norm_star]))
  have h2 := norm_integral_le_sqrt_integral_sq h_abs_mem
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  exact h1.trans h2

end CauchySchwarzChain

/-! ### Part 3: Concrete Probability Spaces and Sharpness Witnesses -/

section Witnesses

/-- Uniform probability measure on `Fin 2`. -/
def uniformFin2Measure : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count

/-- Definitional expansion of `uniformFin2Measure`. -/
theorem uniformFin2Measure_def : uniformFin2Measure = (1 / 2 : ℝ≥0∞) • Measure.count := by rfl

/-- Evaluation of `uniformFin2Measure` on a measurable set. -/
@[simp] theorem uniformFin2Measure_apply (s : Set (Fin 2)) :
    uniformFin2Measure s = (2 : ℝ≥0∞)⁻¹ * Measure.count s := by
  rw [uniformFin2Measure_def, smul_apply, smul_eq_mul, one_div]

/-- `uniformFin2Measure` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureUniformFin2Measure :
    IsProbabilityMeasure uniformFin2Measure where
  measure_univ := by
    rw [uniformFin2Measure_apply, Measure.count_univ]
    simp [ENNReal.inv_mul_cancel]

/-- Uniform probability measure on `[-1, 1] ⊆ ℝ` with density `1/2`. -/
def uniformIccNegOneOneMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)

/-- Definitional expansion of `uniformIccNegOneOneMeasure`. -/
theorem uniformIccNegOneOneMeasure_def :
    uniformIccNegOneOneMeasure = (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1) := by rfl

/-- Evaluation of `uniformIccNegOneOneMeasure` on a set. -/
@[simp] theorem uniformIccNegOneOneMeasure_apply (s : Set ℝ) :
    uniformIccNegOneOneMeasure s = (2 : ℝ≥0∞)⁻¹ * volume.restrict (Set.Icc (-1 : ℝ) 1) s := by
  rw [uniformIccNegOneOneMeasure_def, smul_apply, smul_eq_mul, one_div]

/-- `uniformIccNegOneOneMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniformIccNegOneOneMeasure :
    IsProbabilityMeasure uniformIccNegOneOneMeasure where
  measure_univ := by
    rw [uniformIccNegOneOneMeasure_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Icc]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Almost every point with respect to `uniformIccNegOneOneMeasure` lies in `[-1, 1]`. -/
theorem ae_mem_Icc_uniformIccNegOneOneMeasure :
    ∀ᵐ z ∂uniformIccNegOneOneMeasure, z ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff, uniformIccNegOneOneMeasure_apply, Measure.restrict_apply' measurableSet_Icc]
  have hemp : {a : ℝ | ¬ a ∈ Set.Icc (-1 : ℝ) 1} ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by ext x; simp
  rw [hemp, measure_empty, mul_zero]

/-- Positive witness on `Fin 2 × Fin 2` with `uniformFin2Measure`: nontrivial functions satisfy
exact `lpGammaNormSq_eq_paramGammaNormSq` and stochastic Cauchy--Schwarz. -/
theorem witness_fin2_gammaNorm_and_cauchySchwarz :
    ∃ (f g : Fin 2 → Fin 2 → ℂ), paramGammaNormSq Measure.count uniformFin2Measure f = 5 / 2 ∧
      lpGammaNormSq Measure.count uniformFin2Measure (fun z ↦
        (MemLp.of_discrete (μ := Measure.count) (f := fun x ↦ f x z)).toLp
          (fun x ↦ f x z)) = 5 / 2 ∧
      ‖∫ z, ∫ x, f x z * star (g x z) ∂Measure.count ∂uniformFin2Measure‖ ≤
        paramGammaNorm Measure.count uniformFin2Measure f *
          paramGammaNorm Measure.count uniformFin2Measure g := by
  let f : Fin 2 → Fin 2 → ℂ := fun x z ↦ if z = 0 then (if x = 0 then 2 else 0) else 1 / √2
  let g : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 1
  have hf_mem (z : Fin 2) : MemLp (fun x ↦ f x z) 2 Measure.count := MemLp.of_discrete
  have hg_mem (z : Fin 2) : MemLp (fun x ↦ g x z) 2 Measure.count := MemLp.of_discrete
  let fLp : Fin 2 → Lp ℂ 2 Measure.count := fun z ↦ (hf_mem z).toLp (fun x ↦ f x z)
  let gLp : Fin 2 → Lp ℂ 2 Measure.count := fun z ↦ (hg_mem z).toLp (fun x ↦ g x z)
  have hf_sq : paramGammaNormSq Measure.count uniformFin2Measure f = 5 / 2 := by
    rw [paramGammaNormSq_def, uniformFin2Measure_def, integral_smul_measure]
    dsimp only [f]
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Fin.isValue, integral_count,
      Fin.sum_univ_two, ↓reduceIte, one_ne_zero, norm_ofNat, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, norm_inv, norm_real,
      Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul]
    norm_num
  have heq : ∫ z, ⟪gLp z, fLp z⟫_ℂ ∂uniformFin2Measure =
      ∫ z, ∫ x, f x z * star (g x z) ∂Measure.count ∂uniformFin2Measure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hg_mem z).coeFn_toLp, (hf_mem z).coeFn_toLp] with x hgx hfx
    rw [hgx, hfx, RCLike.inner_apply, starRingEnd_apply]
  have hlp_sq : lpGammaNormSq Measure.count uniformFin2Measure fLp = 5 / 2 :=
    (lpGammaNormSq_toLp_eq_paramGammaNormSq Measure.count uniformFin2Measure hf_mem).trans hf_sq
  refine ⟨f, g, hf_sq, hlp_sq, ?_⟩
  rw [← heq, ← lpGammaNorm_toLp_eq_paramGammaNorm Measure.count uniformFin2Measure hf_mem,
    ← lpGammaNorm_toLp_eq_paramGammaNorm Measure.count uniformFin2Measure hg_mem]
  simpa [mul_comm] using norm_integral_inner_le_lpGammaNorm_mul Measure.count
    (μz := uniformFin2Measure) (MemLp.of_discrete (f := gLp)) (MemLp.of_discrete (f := fLp))

/-- **Negative witness 1 (`μz(Set.univ) > 1` breaks unweighted Jensen):** on `Fin 2` with
counting measure (`μz.real Set.univ = 2 > 1`), `¬ (|∫ z, 1 ∂μz| ≤ √(∫ z, 1 ^ 2 ∂μz))`. -/
theorem not_jensen_of_measure_gt_one :
    let μz : Measure (Fin 2) := Measure.count
    let φ : Fin 2 → ℝ := fun _ ↦ 1
    1 < μz.real Set.univ ∧ ¬ (|∫ z, φ z ∂μz| ≤ √(∫ z, φ z ^ 2 ∂μz)) := by
  intro μz φ
  have hμ : μz.real Set.univ = 2 := by simp [μz]
  have hint : ∫ z, φ z ∂μz = 2 := by simp [φ, μz]
  have hsq : ∫ z, φ z ^ 2 ∂μz = 2 := by simp [φ, μz]
  refine ⟨by linarith, ?_⟩
  rw [hint, hsq, abs_of_pos two_pos, not_le, Real.sqrt_lt' two_pos]; norm_num

/-- **Negative witness 2 (`0 < μz(Set.univ) < 1` breaks `√(μz.real Set.univ) * lpGammaNorm`):**
on `Fin 1` with `μz = (1 / 4) • Measure.count`, the factor `√(μz.real Set.univ) = 1 / 2` makes
`√(μz.real Set.univ) * lpGammaNorm * lpGammaNorm` strictly smaller than
`‖∫ z, ⟪f z, g z⟫_ℂ ∂μz‖`. -/
theorem not_sqrt_measure_cauchySchwarz_of_measure_lt_one :
    let μx : Measure (Fin 1) := Measure.count
    let μz : Measure (Fin 1) := (1 / 4 : ℝ≥0∞) • Measure.count
    let v : Lp ℂ 2 μx := indicatorConstLp 2 (MeasurableSet.singleton 0) (by simp [μx]) (1 : ℂ)
    let f : Fin 1 → Lp ℂ 2 μx := fun _ ↦ v
    IsFiniteMeasure μz ∧ μz.real Set.univ < 1 ∧
      ¬ (‖∫ z, ⟪f z, f z⟫_ℂ ∂μz‖ ≤
        √(μz.real Set.univ) * lpGammaNorm μx μz f * lpGammaNorm μx μz f) := by
  intro μx μz v f
  have hfin : IsFiniteMeasure μz := ⟨by simp [μz, Measure.count_univ]⟩
  have hμ : μz.real Set.univ = 1 / 4 := by simp [μz, measureReal_def, Measure.count_univ]
  have hv : ‖v‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]; simp [μx]
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgam : lpGammaNorm μx μz f = 1 / 2 := by
    rw [lpGammaNorm_def, lpGammaNormSq_def]
    have hnorm : (fun z : Fin 1 ↦ ‖f z‖ ^ 2) = fun _ ↦ (1 : ℝ) := by ext z; simp [f, hv]
    rw [hnorm, integral_const, smul_eq_mul, hμ, mul_one, Real.sqrt_div zero_le_one,
      Real.sqrt_one, hsqrt4]
  have hlhs : ‖∫ z, ⟪f z, f z⟫_ℂ ∂μz‖ = 1 / 4 := by
    have hin : (fun z : Fin 1 ↦ ⟪f z, f z⟫_ℂ) = fun _ ↦ (1 : ℂ) := by
      ext z; simp [f, inner_self_eq_norm_sq_to_K, hv]
    rw [hin, integral_const, hμ]
    simp only [Complex.real_smul, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
  refine ⟨hfin, by linarith, ?_⟩
  rw [hlhs, hμ, hgam, Real.sqrt_div zero_le_one, Real.sqrt_one, hsqrt4]; norm_num

/-- **Negative witness 3 (failure of the intermediate Jensen-to-Gamma step on a probability
space):** for `uniformFin2Measure` on `Fin 2`,
`√(∫ z, (∫ x, ‖f x z‖ * ‖g x z‖ ∂μx) ^ 2 ∂μz) ≤ paramGammaNorm μx μz f * paramGammaNorm μx μz g`
can fail even when `μz` is a probability measure. -/
theorem not_sqrt_integral_sq_spatial_le_paramGammaNorm_mul :
    let μx : Measure (Fin 1) := Measure.count
    let μz : Measure (Fin 2) := uniformFin2Measure
    let f : Fin 1 → Fin 2 → ℂ := fun _ z ↦ if z = 0 then 2 else 0
    ¬ (√(∫ z, (∫ x, ‖f x z‖ * ‖f x z‖ ∂μx) ^ 2 ∂μz) ≤
      paramGammaNorm μx μz f * paramGammaNorm μx μz f) := by
  intro μx μz f
  have hmid : √(∫ z, (∫ x, ‖f x z‖ * ‖f x z‖ ∂μx) ^ 2 ∂μz) = √8 := by
    congr 1; dsimp only [μz]
    rw [uniformFin2Measure_def, integral_smul_measure]
    have hsum : ∫ z : Fin 2, (∫ x : Fin 1, ‖f x z‖ * ‖f x z‖ ∂μx) ^ 2 ∂Measure.count = 16 := by
      simp [f, μx, Fin.sum_univ_two]; norm_num
    rw [hsum]; norm_num
  have hrhs : paramGammaNorm μx μz f * paramGammaNorm μx μz f = 2 := by
    dsimp only [μz]
    rw [← sq, paramGammaNorm_sq, paramGammaNormSq_def, uniformFin2Measure_def,
      integral_smul_measure]
    have hsum : ∫ z : Fin 2, ∫ x : Fin 1, ‖f x z‖ ^ 2 ∂μx ∂Measure.count = 4 := by
      simp [f, μx, Fin.sum_univ_two]; norm_num
    rw [hsum]; norm_num
  rw [hmid, hrhs, not_le, Real.lt_sqrt (by norm_num)]; norm_num

end Witnesses

end PDE
