module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Basic

/-!
# Unipotent Cuspidality and Measure-Theoretic Vanishing of Boundary Orbits

Measure-theoretic formalization of the unipotent constant-term unfolding mechanism in the doubling
method of Piatetski-Shapiro and Rallis (1987), J.-S. Li (1992, §3), and Lapid and Rallis
(2005, §2), by which every positive-defect ($r \ge 1$) Siegel parabolic boundary orbit in
$P(\Delta^+) \backslash \mathrm{U}(V \oplus (-V)) / (\mathrm{U}(V) \times \mathrm{U}(-V))$
annihilates cuspidal automorphic forms on $[\mathrm{U}(V)] \times [\mathrm{U}(V)]$.

All declarations below reside in `namespace UnitaryShimura.DoublingPullback.CuspidalVanishing`.

## Main declarations

1. **Parabolic unipotent constant terms and cuspidality**
   (`\label{def:us-cv-constant-term}`, `\label{lem:us-cv-constant-term-linear}`,
   `\label{prop:us-cv-cuspidal-producers}`):
   - `constantTerm`, `IsUnipotentCuspidal`
   - `constantTerm_zero`, `constantTerm_add`, `constantTerm_smul`, `constantTerm_conj`,
     `norm_constantTerm_le`
   - `isUnipotentCuspidal_zero`, `IsUnipotentCuspidal.add`, `IsUnipotentCuspidal.smul`,
     `IsUnipotentCuspidal.conj`, `isUnipotentCuspidal_sub_shift`,
     `isUnipotentCuspidal_sub_addShift`

2. **Radical-invariant boundary orbit kernels and Fubini–Tonelli cuspidal annihilation**
   (`\label{def:us-cv-radical-invariant}`, `\label{lem:us-cv-radical-producers}`,
   `\label{lem:us-cv-joint-integrable}`, `\label{thm:us-cv-boundary-vanishing}`):
   - `IsLeftRadicalInvariant`, `IsRightRadicalInvariant`, `orbitalPairingIntegrand`,
     `boundaryOrbitalIntegral`
   - `integrable_leftShiftOrbitalIntegrand`, `integrable_rightShiftOrbitalIntegrand`
   - `boundaryOrbitalIntegral_eq_zero_left_of_jointIntegrable`,
     `boundaryOrbitalIntegral_eq_zero_left`,
     `boundaryOrbitalIntegral_eq_zero_right_of_jointIntegrable`,
     `boundaryOrbitalIntegral_eq_zero_right`

3. **Orbital unfolding collapse to the open full-rank orbit**
   (`\label{def:us-cv-orbital-sum}`, `\label{thm:us-cv-orbital-collapse}`):
   - `doublingOrbitalSum`, `doublingOrbitalSum_eq_openOrbit`,
     `doublingOrbitalSum_eq_openOrbit_right`, `doublingOrbitalSum_eq_openOrbit_mixed`

4. **Continuous circle Haar witness and non-cuspidal sharpness**
   (`\label{ex:us-cv-circle-witness}`):
   - `unitCircleHaar`, `unitCircleFundamentalMode`, `isUnipotentCuspidal_fourier`,
     `isUnipotentCuspidal_unitCircleFundamentalMode`,
     `unitCircleFundamentalMode_l2NormSq_eq_one`,
     `unitCircle_boundaryOrbitalIntegral_eq_zero`,
     `exists_noncuspidal_boundaryOrbitalIntegral_ne_zero`

## Source correspondence

- Subsection `\label{subsec:us-cuspidal-vanishing}` in the companion blueprint
  `CuspidalOrbitalVanishing.tex`.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate ENNReal

namespace UnitaryShimura.DoublingPullback.CuspidalVanishing

/-! ### 1. Parabolic Unipotent Constant Terms and Cuspidality -/

/-- The parabolic unipotent constant term $f_U(x) = \int_U f(\alpha_u(x))\,d\mu_U(u)$ of a function
`f : X → ℂ` along a measure-equipped unipotent quotient `(U, μU)` acting on `X` via `act`.
Corresponds to `\label{def:us-cv-constant-term}`. -/
noncomputable def constantTerm {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (f : X → ℂ) (x : X) : ℂ :=
  ∫ u, f (act u x) ∂μU

/-- Unipotent cuspidality of `f : X → ℂ` along `(U, μU, act)`: the constant term
`constantTerm μU act f x` vanishes identically at every point `x : X`.
Corresponds to `\label{def:us-cv-constant-term}`. -/
def IsUnipotentCuspidal {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (f : X → ℂ) : Prop :=
  ∀ x : X, constantTerm μU act f x = 0

/-- Explicit integral unfolding of `constantTerm`.
Corresponds to `\label{def:us-cv-constant-term}`. -/
theorem constantTerm_def {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (f : X → ℂ) (x : X) :
    constantTerm μU act f x = ∫ u, f (act u x) ∂μU :=
  rfl

/-- Pointwise characterization of `IsUnipotentCuspidal` (`\label{def:us-cv-constant-term}`). -/
theorem isUnipotentCuspidal_iff {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (f : X → ℂ) :
    IsUnipotentCuspidal μU act f ↔ ∀ x : X, constantTerm μU act f x = 0 :=
  Iff.rfl

/-- Constant term of `0 : X → ℂ` vanishes (`\label{lem:us-cv-constant-term-linear}`). -/
@[scoped simp] theorem constantTerm_zero {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (x : X) : constantTerm μU act (0 : X → ℂ) x = 0 := by
  unfold constantTerm
  simp

/-- Constant term of `fun _ ↦ 0` vanishes (`\label{lem:us-cv-constant-term-linear}`). -/
@[scoped simp] theorem constantTerm_fun_zero {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (x : X) : constantTerm μU act (fun _ : X ↦ (0 : ℂ)) x = 0 := by
  unfold constantTerm
  simp

/-- Constant term of a constant function `fun _ ↦ c` (`\label{lem:us-cv-constant-term-linear}`). -/
@[scoped simp] theorem constantTerm_const {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (c : ℂ) (x : X) :
    constantTerm μU act (fun _ : X ↦ c) x = μU.real Set.univ • c :=
  integral_const c

/-- On a probability unipotent quotient `(U, μU)`, `constantTerm` fixes constants
(`\label{lem:us-cv-constant-term-linear}`). -/
theorem constantTerm_const_of_isProbabilityMeasure {U X : Type*} [MeasurableSpace U]
    (μU : Measure U) [IsProbabilityMeasure μU] (act : U → X → X) (c : ℂ) (x : X) :
    constantTerm μU act (fun _ : X ↦ c) x = c := by
  rw [constantTerm_const]
  simp

/-- Additivity of `constantTerm` on fiberwise `μU`-integrable functions
(`\label{lem:us-cv-constant-term-linear}`). -/
theorem constantTerm_add {U X : Type*} [MeasurableSpace U] (μU : Measure U) (act : U → X → X)
    {f g : X → ℂ} {x : X} (hf : Integrable (fun u ↦ f (act u x)) μU)
    (hg : Integrable (fun u ↦ g (act u x)) μU) :
    constantTerm μU act (f + g) x = constantTerm μU act f x + constantTerm μU act g x :=
  integral_add hf hg

/-- Negation commutes with `constantTerm` (`\label{lem:us-cv-constant-term-linear}`). -/
@[scoped simp] theorem constantTerm_neg {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (f : X → ℂ) (x : X) :
    constantTerm μU act (-f) x = -constantTerm μU act f x :=
  integral_neg (fun u ↦ f (act u x))

/-- Subtraction of `constantTerm` on fiberwise `μU`-integrable functions
(`\label{lem:us-cv-constant-term-linear}`). -/
theorem constantTerm_sub {U X : Type*} [MeasurableSpace U] (μU : Measure U) (act : U → X → X)
    {f g : X → ℂ} {x : X} (hf : Integrable (fun u ↦ f (act u x)) μU)
    (hg : Integrable (fun u ↦ g (act u x)) μU) :
    constantTerm μU act (f - g) x = constantTerm μU act f x - constantTerm μU act g x :=
  integral_sub hf hg

/-- Complex scalar multiplication commutes with `constantTerm`
(`\label{lem:us-cv-constant-term-linear}`). -/
@[scoped simp] theorem constantTerm_smul {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (c : ℂ) (f : X → ℂ) (x : X) :
    constantTerm μU act (c • f) x = c * constantTerm μU act f x := by
  unfold constantTerm
  simpa [Pi.smul_apply, smul_eq_mul] using integral_const_mul c (fun u ↦ f (act u x))

/-- Pointwise left constant multiplication commutes with `constantTerm`
(`\label{lem:us-cv-constant-term-linear}`). -/
theorem constantTerm_const_mul {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (c : ℂ) (f : X → ℂ) (x : X) :
    constantTerm μU act (fun y ↦ c * f y) x = c * constantTerm μU act f x :=
  integral_const_mul c (fun u ↦ f (act u x))

/-- Complex conjugation commutes with `constantTerm` (`\label{lem:us-cv-constant-term-linear}`). -/
@[scoped simp] theorem constantTerm_conj {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (f : X → ℂ) (x : X) :
    constantTerm μU act (fun y ↦ conj (f y)) x = conj (constantTerm μU act f x) :=
  integral_conj

/-- Bochner triangle inequality for `constantTerm` (`\label{lem:us-cv-constant-term-linear}`). -/
theorem norm_constantTerm_le {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) (f : X → ℂ) (x : X) :
    ‖constantTerm μU act f x‖ ≤ ∫ u, ‖f (act u x)‖ ∂μU :=
  norm_integral_le_integral_norm (fun u ↦ f (act u x))

/-- Direct-head unconditional producer: `0 : X → ℂ` is unipotent cuspidal
(`\label{prop:us-cv-cuspidal-producers}`). -/
theorem isUnipotentCuspidal_zero {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) : IsUnipotentCuspidal μU act (0 : X → ℂ) :=
  constantTerm_zero μU act

/-- Direct-head unconditional producer: `fun _ ↦ 0` is unipotent cuspidal
(`\label{prop:us-cv-cuspidal-producers}`). -/
theorem isUnipotentCuspidal_fun_zero {U X : Type*} [MeasurableSpace U] (μU : Measure U)
    (act : U → X → X) : IsUnipotentCuspidal μU act (fun _ : X ↦ (0 : ℂ)) :=
  constantTerm_fun_zero μU act

/-- Direct-head unconditional producer: every function is cuspidal for the zero measure
(`\label{prop:us-cv-cuspidal-producers}`). -/
theorem isUnipotentCuspidal_of_measure_zero {U X : Type*} [MeasurableSpace U]
    (act : U → X → X) (f : X → ℂ) : IsUnipotentCuspidal (0 : Measure U) act f := by
  intro x
  exact integral_zero_measure (fun u ↦ f (act u x))

/-- Extracting constant-term vanishing at `x` (`\label{prop:us-cv-cuspidal-producers}`). -/
theorem IsUnipotentCuspidal.constantTerm_eq_zero {U X : Type*} [MeasurableSpace U]
    {μU : Measure U} {act : U → X → X} {f : X → ℂ}
    (hf : IsUnipotentCuspidal μU act f) (x : X) : constantTerm μU act f x = 0 :=
  hf x

/-- Sum closure of `IsUnipotentCuspidal` (`\label{prop:us-cv-cuspidal-producers}`). -/
theorem IsUnipotentCuspidal.add {U X : Type*} [MeasurableSpace U] {μU : Measure U}
    {act : U → X → X} {f g : X → ℂ} (hf : IsUnipotentCuspidal μU act f)
    (hg : IsUnipotentCuspidal μU act g) (hf_int : ∀ x : X, Integrable (fun u ↦ f (act u x)) μU)
    (hg_int : ∀ x : X, Integrable (fun u ↦ g (act u x)) μU) :
    IsUnipotentCuspidal μU act (f + g) := by
  intro x
  rw [constantTerm_add μU act (hf_int x) (hg_int x), hf x, hg x, add_zero]

/-- Negation closure of `IsUnipotentCuspidal` (`\label{prop:us-cv-cuspidal-producers}`). -/
theorem IsUnipotentCuspidal.neg {U X : Type*} [MeasurableSpace U] {μU : Measure U}
    {act : U → X → X} {f : X → ℂ} (hf : IsUnipotentCuspidal μU act f) :
    IsUnipotentCuspidal μU act (-f) := by
  intro x
  rw [constantTerm_neg, hf x, neg_zero]

/-- Difference closure of `IsUnipotentCuspidal` (`\label{prop:us-cv-cuspidal-producers}`). -/
theorem IsUnipotentCuspidal.sub {U X : Type*} [MeasurableSpace U] {μU : Measure U}
    {act : U → X → X} {f g : X → ℂ} (hf : IsUnipotentCuspidal μU act f)
    (hg : IsUnipotentCuspidal μU act g) (hf_int : ∀ x : X, Integrable (fun u ↦ f (act u x)) μU)
    (hg_int : ∀ x : X, Integrable (fun u ↦ g (act u x)) μU) :
    IsUnipotentCuspidal μU act (f - g) := by
  intro x
  rw [constantTerm_sub μU act (hf_int x) (hg_int x), hf x, hg x, sub_self]

/-- Complex scalar-multiple closure of `IsUnipotentCuspidal`
(`\label{prop:us-cv-cuspidal-producers}`). -/
theorem IsUnipotentCuspidal.smul {U X : Type*} [MeasurableSpace U] {μU : Measure U}
    {act : U → X → X} {f : X → ℂ} (hf : IsUnipotentCuspidal μU act f) (c : ℂ) :
    IsUnipotentCuspidal μU act (c • f) := by
  intro x
  rw [constantTerm_smul, hf x, mul_zero]

/-- Complex conjugation closure of `IsUnipotentCuspidal`
(`\label{prop:us-cv-cuspidal-producers}`). -/
theorem IsUnipotentCuspidal.conj {U X : Type*} [MeasurableSpace U] {μU : Measure U}
    {act : U → X → X} {f : X → ℂ} (hf : IsUnipotentCuspidal μU act f) :
    IsUnipotentCuspidal μU act (fun x ↦ conj (f x)) := by
  intro x
  rw [constantTerm_conj, hf x, map_zero]

/-- Direct-head unconditional producer (multiplicative group unipotent radical): for a measurable
group `U` with left-invariant measure `μU` acting on `X` via the associative action law
`act u₀ (act u x) = act (u₀ * u) x`, every translation difference `x ↦ f (act u₀ x) - f x` with
`μU`-integrable fibers is automatically unipotent cuspidal.
Corresponds to `\label{prop:us-cv-cuspidal-producers}`. -/
theorem isUnipotentCuspidal_sub_shift {U X : Type*} [MeasurableSpace U] [Group U]
    [MeasurableMul U] (μU : Measure U) [IsMulLeftInvariant μU]
    (act : U → X → X)
    (hact : ∀ (u₀ u : U) (x : X), act u₀ (act u x) = act (u₀ * u) x)
    (f : X → ℂ)
    (hf_int : ∀ x : X, Integrable (fun u ↦ f (act u x)) μU)
    (u₀ : U) :
    IsUnipotentCuspidal μU act (fun x ↦ f (act u₀ x) - f x) := by
  intro x
  unfold constantTerm
  have hshift_eq : (fun u ↦ f (act u₀ (act u x))) = fun u ↦ f (act (u₀ * u) x) := by
    funext u
    rw [hact u₀ u x]
  have hshift_int : Integrable (fun u ↦ f (act u₀ (act u x))) μU := by
    rw [hshift_eq]
    exact (hf_int x).comp_mul_left u₀
  dsimp only
  rw [integral_sub hshift_int (hf_int x)]
  rw [hshift_eq]
  rw [integral_mul_left_eq_self (fun u ↦ f (act u x)) u₀]
  exact sub_self _

/-- Direct-head unconditional producer (additive group unipotent radical): for an additive
measurable group `U` with left-invariant measure `μU` satisfying
`act u₀ (act u x) = act (u₀ + u) x`, every translation difference `x ↦ f (act u₀ x) - f x` with
`μU`-integrable fibers is automatically unipotent cuspidal.
Corresponds to `\label{prop:us-cv-cuspidal-producers}`. -/
theorem isUnipotentCuspidal_sub_addShift {U X : Type*} [MeasurableSpace U] [AddGroup U]
    [MeasurableAdd U] (μU : Measure U) [IsAddLeftInvariant μU]
    (act : U → X → X)
    (hact : ∀ (u₀ u : U) (x : X), act u₀ (act u x) = act (u₀ + u) x)
    (f : X → ℂ)
    (hf_int : ∀ x : X, Integrable (fun u ↦ f (act u x)) μU)
    (u₀ : U) :
    IsUnipotentCuspidal μU act (fun x ↦ f (act u₀ x) - f x) := by
  intro x
  unfold constantTerm
  have hshift_eq : (fun u ↦ f (act u₀ (act u x))) = fun u ↦ f (act (u₀ + u) x) := by
    funext u
    rw [hact u₀ u x]
  have hshift_int : Integrable (fun u ↦ f (act u₀ (act u x))) μU := by
    rw [hshift_eq]
    exact (hf_int x).comp_add_left u₀
  dsimp only
  rw [integral_sub hshift_int (hf_int x)]
  rw [hshift_eq]
  rw [integral_add_left_eq_self (fun u ↦ f (act u x)) u₀]
  exact sub_self _

/-! ### 2. Radical-Invariant Boundary Orbit Kernels and Single-Variable Cuspidal Annihilation -/

/-- Left parabolic unipotent radical invariance of a two-variable boundary orbital kernel
`K : X₁ × X₂ → ℂ` under `act₁ : U → X₁ → X₁`.
Corresponds to `\label{def:us-cv-radical-invariant}`. -/
def IsLeftRadicalInvariant {U X₁ X₂ : Type*} (act₁ : U → X₁ → X₁)
    (K : X₁ × X₂ → ℂ) : Prop :=
  ∀ (u : U) (x₁ : X₁) (x₂ : X₂), K (act₁ u x₁, x₂) = K (x₁, x₂)

/-- Right parabolic unipotent radical invariance of a two-variable boundary orbital kernel
`K : X₁ × X₂ → ℂ` under `act₂ : U → X₂ → X₂`.
Corresponds to `\label{def:us-cv-radical-invariant}`. -/
def IsRightRadicalInvariant {U X₁ X₂ : Type*} (act₂ : U → X₂ → X₂)
    (K : X₁ × X₂ → ℂ) : Prop :=
  ∀ (u : U) (x₁ : X₁) (x₂ : X₂), K (x₁, act₂ u x₂) = K (x₁, x₂)

/-- The pointwise seesaw pullback pairing integrand
$\mathcal{I}(K, f_1, f_2)(x_1, x_2) = K(x_1, x_2)\,f_1(x_1)\,\overline{f_2(x_2)}$.
Corresponds to `\label{def:us-cv-radical-invariant}`. -/
def orbitalPairingIntegrand {X₁ X₂ : Type*} (K : X₁ × X₂ → ℂ)
    (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) (p : X₁ × X₂) : ℂ :=
  K p * f₁ p.1 * conj (f₂ p.2)

/-- The product Bochner integral
$\mathcal{J}_{\mu_1, \mu_2}(K, f_1, f_2) =
\int_{X_1 \times X_2} K(x_1, x_2)\,f_1(x_1)\,\overline{f_2(x_2)}\,d(\mu_1 \times \mu_2)$.
Corresponds to `\label{def:us-cv-radical-invariant}`. -/
noncomputable def boundaryOrbitalIntegral {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) (K : X₁ × X₂ → ℂ) (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) : ℂ :=
  ∫ p, K p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂)

/-- Explicit unfolding of `orbitalPairingIntegrand`.
Corresponds to `\label{def:us-cv-radical-invariant}`. -/
@[scoped simp]
theorem orbitalPairingIntegrand_apply {X₁ X₂ : Type*} (K : X₁ × X₂ → ℂ)
    (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) (p : X₁ × X₂) :
    orbitalPairingIntegrand K f₁ f₂ p = K p * f₁ p.1 * conj (f₂ p.2) :=
  rfl

/-- Explicit integral formula for `boundaryOrbitalIntegral`.
Corresponds to `\label{def:us-cv-radical-invariant}`. -/
theorem boundaryOrbitalIntegral_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) (K : X₁ × X₂ → ℂ) (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) :
    boundaryOrbitalIntegral μ₁ μ₂ K f₁ f₂ = ∫ p, K p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) :=
  rfl

/-- Vanishing of `boundaryOrbitalIntegral` when the kernel `K` is zero.
Corresponds to `\label{def:us-cv-radical-invariant}`. -/
@[scoped simp]
theorem boundaryOrbitalIntegral_zero_kernel {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] (μ₁ : Measure X₁) (μ₂ : Measure X₂) (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) :
    boundaryOrbitalIntegral μ₁ μ₂ (0 : X₁ × X₂ → ℂ) f₁ f₂ = 0 := by
  unfold boundaryOrbitalIntegral
  simp

/-- Vanishing of `boundaryOrbitalIntegral` when `f₁ = 0`.
Corresponds to `\label{def:us-cv-radical-invariant}`. -/
@[scoped simp]
theorem boundaryOrbitalIntegral_zero_left {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] (μ₁ : Measure X₁) (μ₂ : Measure X₂) (K : X₁ × X₂ → ℂ) (f₂ : X₂ → ℂ) :
    boundaryOrbitalIntegral μ₁ μ₂ K (0 : X₁ → ℂ) f₂ = 0 := by
  unfold boundaryOrbitalIntegral
  simp

/-- Vanishing of `boundaryOrbitalIntegral` when `f₂ = 0`.
Corresponds to `\label{def:us-cv-radical-invariant}`. -/
@[scoped simp]
theorem boundaryOrbitalIntegral_zero_right {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] (μ₁ : Measure X₁) (μ₂ : Measure X₂) (K : X₁ × X₂ → ℂ) (f₁ : X₁ → ℂ) :
    boundaryOrbitalIntegral μ₁ μ₂ K f₁ (0 : X₂ → ℂ) = 0 := by
  unfold boundaryOrbitalIntegral
  simp

/-- Direct-head unconditional producer: the zero kernel is left-radical-invariant
(`\label{lem:us-cv-radical-producers}`). -/
theorem isLeftRadicalInvariant_zero {U X₁ X₂ : Type*} (act₁ : U → X₁ → X₁) :
    IsLeftRadicalInvariant act₁ (0 : X₁ × X₂ → ℂ) :=
  fun _ _ _ ↦ rfl

/-- Direct-head unconditional producer: every constant kernel is left-radical-invariant
(`\label{lem:us-cv-radical-producers}`). -/
theorem isLeftRadicalInvariant_const {U X₁ X₂ : Type*} (act₁ : U → X₁ → X₁) (c : ℂ) :
    IsLeftRadicalInvariant act₁ (fun _ : X₁ × X₂ ↦ c) :=
  fun _ _ _ ↦ rfl

/-- Direct-head unconditional producer: any kernel factoring through `Prod.snd` is
left-radical-invariant (`\label{lem:us-cv-radical-producers}`). -/
theorem isLeftRadicalInvariant_sndProj {U X₁ X₂ : Type*} (act₁ : U → X₁ → X₁) (g₂ : X₂ → ℂ) :
    IsLeftRadicalInvariant act₁ (fun p : X₁ × X₂ ↦ g₂ p.2) :=
  fun _ _ _ ↦ rfl

/-- Sum closure of `IsLeftRadicalInvariant` (`\label{lem:us-cv-radical-producers}`). -/
theorem IsLeftRadicalInvariant.add {U X₁ X₂ : Type*} {act₁ : U → X₁ → X₁} {K₁ K₂ : X₁ × X₂ → ℂ}
    (h₁ : IsLeftRadicalInvariant act₁ K₁) (h₂ : IsLeftRadicalInvariant act₁ K₂) :
    IsLeftRadicalInvariant act₁ (K₁ + K₂) := by
  intro u x₁ x₂
  change K₁ (act₁ u x₁, x₂) + K₂ (act₁ u x₁, x₂) = K₁ (x₁, x₂) + K₂ (x₁, x₂)
  rw [h₁ u x₁ x₂, h₂ u x₁ x₂]

/-- Scalar-multiple closure of `IsLeftRadicalInvariant` (`\label{lem:us-cv-radical-producers}`). -/
theorem IsLeftRadicalInvariant.smul {U X₁ X₂ : Type*} {act₁ : U → X₁ → X₁} {K : X₁ × X₂ → ℂ}
    (hK : IsLeftRadicalInvariant act₁ K) (c : ℂ) : IsLeftRadicalInvariant act₁ (c • K) := by
  intro u x₁ x₂
  change c * K (act₁ u x₁, x₂) = c * K (x₁, x₂)
  rw [hK u x₁ x₂]

/-- Direct-head unconditional producer: the zero kernel is right-radical-invariant
(`\label{lem:us-cv-radical-producers}`). -/
theorem isRightRadicalInvariant_zero {U X₁ X₂ : Type*} (act₂ : U → X₂ → X₂) :
    IsRightRadicalInvariant act₂ (0 : X₁ × X₂ → ℂ) :=
  fun _ _ _ ↦ rfl

/-- Direct-head unconditional producer: every constant kernel is right-radical-invariant
(`\label{lem:us-cv-radical-producers}`). -/
theorem isRightRadicalInvariant_const {U X₁ X₂ : Type*} (act₂ : U → X₂ → X₂) (c : ℂ) :
    IsRightRadicalInvariant act₂ (fun _ : X₁ × X₂ ↦ c) :=
  fun _ _ _ ↦ rfl

/-- Direct-head unconditional producer: any kernel factoring through `Prod.fst` is
right-radical-invariant (`\label{lem:us-cv-radical-producers}`). -/
theorem isRightRadicalInvariant_fstProj {U X₁ X₂ : Type*} (act₂ : U → X₂ → X₂) (g₁ : X₁ → ℂ) :
    IsRightRadicalInvariant act₂ (fun p : X₁ × X₂ ↦ g₁ p.1) :=
  fun _ _ _ ↦ rfl

/-- Sum closure of `IsRightRadicalInvariant` (`\label{lem:us-cv-radical-producers}`). -/
theorem IsRightRadicalInvariant.add {U X₁ X₂ : Type*} {act₂ : U → X₂ → X₂} {K₁ K₂ : X₁ × X₂ → ℂ}
    (h₁ : IsRightRadicalInvariant act₂ K₁) (h₂ : IsRightRadicalInvariant act₂ K₂) :
    IsRightRadicalInvariant act₂ (K₁ + K₂) := by
  intro u x₁ x₂
  change K₁ (x₁, act₂ u x₂) + K₂ (x₁, act₂ u x₂) = K₁ (x₁, x₂) + K₂ (x₁, x₂)
  rw [h₁ u x₁ x₂, h₂ u x₁ x₂]

/-- Scalar-multiple closure of `IsRightRadicalInvariant`
(`\label{lem:us-cv-radical-producers}`). -/
theorem IsRightRadicalInvariant.smul {U X₁ X₂ : Type*} {act₂ : U → X₂ → X₂} {K : X₁ × X₂ → ℂ}
    (hK : IsRightRadicalInvariant act₂ K) (c : ℂ) : IsRightRadicalInvariant act₂ (c • K) := by
  intro u x₁ x₂
  change c * K (x₁, act₂ u x₂) = c * K (x₁, x₂)
  rw [hK u x₁ x₂]

/-- Coordinate-swap duality between right-radical-invariance and left-radical-invariance.
Corresponds to `\label{lem:us-cv-radical-producers}`. -/
theorem isRightRadicalInvariant_iff_swap {U X₁ X₂ : Type*} (act₂ : U → X₂ → X₂)
    (K : X₁ × X₂ → ℂ) :
    IsRightRadicalInvariant act₂ K ↔ IsLeftRadicalInvariant act₂ (K ∘ Prod.swap) := by
  constructor
  · intro hK u x₂ x₁
    exact hK u x₁ x₂
  · intro hK u x₁ x₂
    exact hK u x₂ x₁

private lemma measurePreserving_leftSkew {U X₁ X₂ : Type*}
    [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂]
    {μU : Measure U} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SFinite μU] [SFinite μ₁] [SFinite μ₂]
    {act₁ : U → X₁ → X₁}
    (hact : Measurable (Function.uncurry act₁))
    (hmp : ∀ u : U, MeasurePreserving (act₁ u) μ₁ μ₁) :
    MeasurePreserving
      (fun q : U × (X₁ × X₂) ↦ (q.1, (act₁ q.1 q.2.1, q.2.2)))
      (μU.prod (μ₁.prod μ₂)) (μU.prod (μ₁.prod μ₂)) := by
  have hg_meas :
      Measurable (Function.uncurry fun (u : U) (p : X₁ × X₂) ↦ (act₁ u p.1, p.2)) := by
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_snd)
    exact hact.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  refine (MeasurePreserving.id μU).skew_product hg_meas ?_
  refine Filter.Eventually.of_forall ?_
  intro u
  exact ((hmp u).prod (MeasurePreserving.id μ₂)).map_eq

private lemma measurePreserving_rightSkew {U X₁ X₂ : Type*}
    [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂]
    {μU : Measure U} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SFinite μU] [SFinite μ₁] [SFinite μ₂]
    {act₂ : U → X₂ → X₂}
    (hact : Measurable (Function.uncurry act₂))
    (hmp : ∀ u : U, MeasurePreserving (act₂ u) μ₂ μ₂) :
    MeasurePreserving
      (fun q : U × (X₁ × X₂) ↦ (q.1, (q.2.1, act₂ q.1 q.2.2)))
      (μU.prod (μ₁.prod μ₂)) (μU.prod (μ₁.prod μ₂)) := by
  have hg_meas :
      Measurable (Function.uncurry fun (u : U) (p : X₁ × X₂) ↦ (p.1, act₂ u p.2)) := by
    refine Measurable.prodMk (measurable_fst.comp measurable_snd) ?_
    exact hact.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  refine (MeasurePreserving.id μU).skew_product hg_meas ?_
  refine Filter.Eventually.of_forall ?_
  intro u
  exact ((MeasurePreserving.id μ₁).prod (hmp u)).map_eq

/-- Sufficient condition for three-variable product integrability on `μU.prod (μ₁.prod μ₂)` of the
left-shifted orbital pairing integrand when `μU` is a finite measure (such as a probability
measure) and `act₁` is jointly measurable and fiberwise `μ₁`-preserving.
Corresponds to `\label{lem:us-cv-joint-integrable}`. -/
theorem integrable_leftShiftOrbitalIntegrand {U X₁ X₂ : Type*}
    [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μU : Measure U) (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [IsFiniteMeasure μU] [SFinite μ₁] [SFinite μ₂]
    {act₁ : U → X₁ → X₁}
    (hact : Measurable (Function.uncurry act₁))
    (hmp : ∀ u : U, MeasurePreserving (act₁ u) μ₁ μ₁)
    {K : X₁ × X₂ → ℂ} {f₁ : X₁ → ℂ} {f₂ : X₂ → ℂ}
    (hInt : Integrable (orbitalPairingIntegrand K f₁ f₂) (μ₁.prod μ₂)) :
    Integrable
      (fun q : U × (X₁ × X₂) ↦
        K (act₁ q.1 q.2.1, q.2.2) * f₁ (act₁ q.1 q.2.1) * conj (f₂ q.2.2))
      (μU.prod (μ₁.prod μ₂)) := by
  have hskew : MeasurePreserving
      (fun q : U × (X₁ × X₂) ↦ (q.1, (act₁ q.1 q.2.1, q.2.2)))
      (μU.prod (μ₁.prod μ₂)) (μU.prod (μ₁.prod μ₂)) :=
    measurePreserving_leftSkew hact hmp
  have hbase : Integrable
      (fun q : U × (X₁ × X₂) ↦ orbitalPairingIntegrand K f₁ f₂ q.2)
      (μU.prod (μ₁.prod μ₂)) :=
    hInt.comp_snd μU
  exact (hskew.integrable_comp hbase.aestronglyMeasurable).mpr hbase

/-- Sufficient condition for three-variable product integrability on `μU.prod (μ₁.prod μ₂)` of the
right-shifted orbital pairing integrand when `μU` is a finite measure and `act₂` is jointly
measurable and fiberwise `μ₂`-preserving.
Corresponds to `\label{lem:us-cv-joint-integrable}`. -/
theorem integrable_rightShiftOrbitalIntegrand {U X₁ X₂ : Type*}
    [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μU : Measure U) (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [IsFiniteMeasure μU] [SFinite μ₁] [SFinite μ₂]
    {act₂ : U → X₂ → X₂}
    (hact : Measurable (Function.uncurry act₂))
    (hmp : ∀ u : U, MeasurePreserving (act₂ u) μ₂ μ₂)
    {K : X₁ × X₂ → ℂ} {f₁ : X₁ → ℂ} {f₂ : X₂ → ℂ}
    (hInt : Integrable (orbitalPairingIntegrand K f₁ f₂) (μ₁.prod μ₂)) :
    Integrable
      (fun q : U × (X₁ × X₂) ↦
        K (q.2.1, act₂ q.1 q.2.2) * f₁ q.2.1 * conj (f₂ (act₂ q.1 q.2.2)))
      (μU.prod (μ₁.prod μ₂)) := by
  have hskew : MeasurePreserving
      (fun q : U × (X₁ × X₂) ↦ (q.1, (q.2.1, act₂ q.1 q.2.2)))
      (μU.prod (μ₁.prod μ₂)) (μU.prod (μ₁.prod μ₂)) :=
    measurePreserving_rightSkew hact hmp
  have hbase : Integrable
      (fun q : U × (X₁ × X₂) ↦ orbitalPairingIntegrand K f₁ f₂ q.2)
      (μU.prod (μ₁.prod μ₂)) :=
    hInt.comp_snd μU
  exact (hskew.integrable_comp hbase.aestronglyMeasurable).mpr hbase

private lemma integral_prod_map_leftShift {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} [SFinite μ₁] [SFinite μ₂]
    {φ : X₁ → X₁} (hφ : MeasurePreserving φ μ₁ μ₁)
    {g : X₁ × X₂ → ℂ} (hg : AEStronglyMeasurable g (μ₁.prod μ₂)) :
    ∫ p, g (φ p.1, p.2) ∂(μ₁.prod μ₂) = ∫ p, g p ∂(μ₁.prod μ₂) := by
  have hprod : MeasurePreserving (Prod.map φ id) (μ₁.prod μ₂) (μ₁.prod μ₂) :=
    hφ.prod (MeasurePreserving.id μ₂)
  have hg_map : AEStronglyMeasurable g (Measure.map (Prod.map φ id) (μ₁.prod μ₂)) := by
    rw [hprod.map_eq]
    exact hg
  have hmap_eq := integral_map hprod.aemeasurable hg_map
  rw [hprod.map_eq] at hmap_eq
  exact hmap_eq.symm

private lemma integral_prod_map_rightShift {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} [SFinite μ₁] [SFinite μ₂]
    {φ : X₂ → X₂} (hφ : MeasurePreserving φ μ₂ μ₂)
    {g : X₁ × X₂ → ℂ} (hg : AEStronglyMeasurable g (μ₁.prod μ₂)) :
    ∫ p, g (p.1, φ p.2) ∂(μ₁.prod μ₂) = ∫ p, g p ∂(μ₁.prod μ₂) := by
  have hprod : MeasurePreserving (Prod.map id φ) (μ₁.prod μ₂) (μ₁.prod μ₂) :=
    (MeasurePreserving.id μ₁).prod hφ
  have hg_map : AEStronglyMeasurable g (Measure.map (Prod.map id φ) (μ₁.prod μ₂)) := by
    rw [hprod.map_eq]
    exact hg
  have hmap_eq := integral_map hprod.aemeasurable hg_map
  rw [hprod.map_eq] at hmap_eq
  exact hmap_eq.symm

/-- **Measure-theoretic boundary vanishing (left-cuspidal, general $s$-finite form)**:
if `(μU Set.univ).toReal ≠ 0`, `act₁ u` preserves `μ₁` for every `u : U`, `K` is
left-radical-invariant under `act₁`, `f₁` is unipotent cuspidal with respect to `(μU, act₁)`, and
the shifted joint integrand is integrable on `μU.prod (μ₁.prod μ₂)`, then the product orbital
integral $\int_{X_1 \times X_2} K(x_1, x_2)\,f_1(x_1)\,\overline{f_2(x_2)}\,d(\mu_1 \times \mu_2)$
vanishes identically. Corresponds to `\label{thm:us-cv-boundary-vanishing}`. -/
theorem boundaryOrbitalIntegral_eq_zero_left_of_jointIntegrable {U X₁ X₂ : Type*}
    [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μU : Measure U) (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [SFinite μU] [SFinite μ₁] [SFinite μ₂]
    (hμU : (μU Set.univ).toReal ≠ 0)
    {act₁ : U → X₁ → X₁}
    (hmp : ∀ u : U, MeasurePreserving (act₁ u) μ₁ μ₁)
    {K : X₁ × X₂ → ℂ} (hK : IsLeftRadicalInvariant act₁ K)
    {f₁ : X₁ → ℂ} (hf₁ : IsUnipotentCuspidal μU act₁ f₁)
    (f₂ : X₂ → ℂ)
    (hJoint : Integrable
      (fun q : U × (X₁ × X₂) ↦
        K (act₁ q.1 q.2.1, q.2.2) * f₁ (act₁ q.1 q.2.1) * conj (f₂ q.2.2))
      (μU.prod (μ₁.prod μ₂))) :
    ∫ p, K p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) = 0 := by
  by_cases hg : Integrable (fun p : X₁ × X₂ ↦ K p * f₁ p.1 * conj (f₂ p.2)) (μ₁.prod μ₂)
  · let F : U × (X₁ × X₂) → ℂ := fun q ↦
      K (act₁ q.1 q.2.1, q.2.2) * f₁ (act₁ q.1 q.2.1) * conj (f₂ q.2.2)
    have hF_left :
        ∫ q, F q ∂(μU.prod (μ₁.prod μ₂)) =
          (μU Set.univ).toReal • ∫ p, K p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) := by
      rw [integral_prod F hJoint]
      have hslice : (fun u : U ↦ ∫ p, F (u, p) ∂(μ₁.prod μ₂)) =
          fun _ : U ↦ ∫ p, K p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) := by
        funext u
        exact integral_prod_map_leftShift (hmp u) hg.aestronglyMeasurable
      rw [hslice]
      exact integral_const _
    have hF_right : ∫ q, F q ∂(μU.prod (μ₁.prod μ₂)) = 0 := by
      rw [← integral_prod_swap F]
      rw [integral_prod (fun z : (X₁ × X₂) × U ↦ F z.swap) hJoint.swap]
      have hinner : ∀ p : X₁ × X₂, ∫ u, F (u, p) ∂μU = 0 := by
        intro p
        have hfactor : (fun u : U ↦ F (u, p)) =
            fun u : U ↦ (K p * conj (f₂ p.2)) * f₁ (act₁ u p.1) := by
          funext u
          dsimp [F]
          rw [hK u p.1 p.2]
          ring
        rw [hfactor]
        rw [integral_const_mul]
        change (K p * conj (f₂ p.2)) * constantTerm μU act₁ f₁ p.1 = 0
        rw [hf₁ p.1, mul_zero]
      simp_rw [Prod.swap_prod_mk, hinner, integral_zero]
    have hsmul :
        (μU Set.univ).toReal • ∫ p, K p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) = 0 := by
      rw [← hF_left]
      exact hF_right
    rcases smul_eq_zero.mp hsmul with hzero | hint_zero
    · exact False.elim (hμU hzero)
    · exact hint_zero
  · exact integral_undef hg

/-- **Measure-theoretic boundary vanishing (left-cuspidal, probability unipotent quotient)**:
for a probability measure `μU` (modeling normalized Haar measure on $[N_Q]$) with a jointly
measurable `μ₁`-preserving action `act₁`, left-radical-invariance of `K` and unipotent cuspidality
of `f₁` annihilate `boundaryOrbitalIntegral μ₁ μ₂ K f₁ f₂` whenever the two-variable pairing is
integrable on `μ₁.prod μ₂`. Corresponds to `\label{thm:us-cv-boundary-vanishing}`. -/
theorem boundaryOrbitalIntegral_eq_zero_left {U X₁ X₂ : Type*}
    [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μU : Measure U) (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [IsProbabilityMeasure μU] [SFinite μ₁] [SFinite μ₂]
    {act₁ : U → X₁ → X₁}
    (hact : Measurable (Function.uncurry act₁))
    (hmp : ∀ u : U, MeasurePreserving (act₁ u) μ₁ μ₁)
    {K : X₁ × X₂ → ℂ} (hK : IsLeftRadicalInvariant act₁ K)
    {f₁ : X₁ → ℂ} (hf₁ : IsUnipotentCuspidal μU act₁ f₁)
    {f₂ : X₂ → ℂ}
    (hInt : Integrable (orbitalPairingIntegrand K f₁ f₂) (μ₁.prod μ₂)) :
    boundaryOrbitalIntegral μ₁ μ₂ K f₁ f₂ = 0 := by
  have hμU : (μU Set.univ).toReal ≠ 0 := by
    rw [measure_univ, ENNReal.toReal_one]
    exact one_ne_zero
  have hJoint := integrable_leftShiftOrbitalIntegrand μU μ₁ μ₂ hact hmp hInt
  exact boundaryOrbitalIntegral_eq_zero_left_of_jointIntegrable μU μ₁ μ₂ hμU hmp hK hf₁ f₂ hJoint

/-- **Measure-theoretic boundary vanishing (right-cuspidal, general $s$-finite form)**:
symmetric Fubini–Tonelli vanishing when `K` is right-radical-invariant under `act₂` and `f₂` is
unipotent cuspidal with respect to `(μU, act₂)`.
Corresponds to `\label{thm:us-cv-boundary-vanishing}`. -/
theorem boundaryOrbitalIntegral_eq_zero_right_of_jointIntegrable {U X₁ X₂ : Type*}
    [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μU : Measure U) (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [SFinite μU] [SFinite μ₁] [SFinite μ₂]
    (hμU : (μU Set.univ).toReal ≠ 0)
    {act₂ : U → X₂ → X₂}
    (hmp : ∀ u : U, MeasurePreserving (act₂ u) μ₂ μ₂)
    {K : X₁ × X₂ → ℂ} (hK : IsRightRadicalInvariant act₂ K)
    (f₁ : X₁ → ℂ)
    {f₂ : X₂ → ℂ} (hf₂ : IsUnipotentCuspidal μU act₂ f₂)
    (hJoint : Integrable
      (fun q : U × (X₁ × X₂) ↦
        K (q.2.1, act₂ q.1 q.2.2) * f₁ q.2.1 * conj (f₂ (act₂ q.1 q.2.2)))
      (μU.prod (μ₁.prod μ₂))) :
    ∫ p, K p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) = 0 := by
  by_cases hg : Integrable (fun p : X₁ × X₂ ↦ K p * f₁ p.1 * conj (f₂ p.2)) (μ₁.prod μ₂)
  · let G : U × (X₁ × X₂) → ℂ := fun q ↦
      K (q.2.1, act₂ q.1 q.2.2) * f₁ q.2.1 * conj (f₂ (act₂ q.1 q.2.2))
    have hG_left :
        ∫ q, G q ∂(μU.prod (μ₁.prod μ₂)) =
          (μU Set.univ).toReal • ∫ p, K p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) := by
      rw [integral_prod G hJoint]
      have hslice : (fun u : U ↦ ∫ p, G (u, p) ∂(μ₁.prod μ₂)) =
          fun _ : U ↦ ∫ p, K p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) := by
        funext u
        exact integral_prod_map_rightShift (hmp u) hg.aestronglyMeasurable
      rw [hslice]
      exact integral_const _
    have hG_right : ∫ q, G q ∂(μU.prod (μ₁.prod μ₂)) = 0 := by
      rw [← integral_prod_swap G]
      rw [integral_prod (fun z : (X₁ × X₂) × U ↦ G z.swap) hJoint.swap]
      have hinner : ∀ p : X₁ × X₂, ∫ u, G (u, p) ∂μU = 0 := by
        intro p
        have hfactor : (fun u : U ↦ G (u, p)) =
            fun u : U ↦ (K p * f₁ p.1) * conj (f₂ (act₂ u p.2)) := by
          funext u
          dsimp [G]
          rw [hK u p.1 p.2]
        rw [hfactor]
        rw [integral_const_mul]
        rw [integral_conj]
        change (K p * f₁ p.1) * conj (constantTerm μU act₂ f₂ p.2) = 0
        rw [hf₂ p.2, map_zero, mul_zero]
      simp_rw [Prod.swap_prod_mk, hinner, integral_zero]
    have hsmul :
        (μU Set.univ).toReal • ∫ p, K p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) = 0 := by
      rw [← hG_left]
      exact hG_right
    rcases smul_eq_zero.mp hsmul with hzero | hint_zero
    · exact False.elim (hμU hzero)
    · exact hint_zero
  · exact integral_undef hg

/-- **Measure-theoretic boundary vanishing (right-cuspidal, probability unipotent quotient)**:
for a probability measure `μU` with a jointly measurable `μ₂`-preserving action `act₂`,
right-radical-invariance of `K` and unipotent cuspidality of `f₂` annihilate
`boundaryOrbitalIntegral μ₁ μ₂ K f₁ f₂`. Corresponds to `\label{thm:us-cv-boundary-vanishing}`. -/
theorem boundaryOrbitalIntegral_eq_zero_right {U X₁ X₂ : Type*}
    [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μU : Measure U) (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [IsProbabilityMeasure μU] [SFinite μ₁] [SFinite μ₂]
    {act₂ : U → X₂ → X₂}
    (hact : Measurable (Function.uncurry act₂))
    (hmp : ∀ u : U, MeasurePreserving (act₂ u) μ₂ μ₂)
    {K : X₁ × X₂ → ℂ} (hK : IsRightRadicalInvariant act₂ K)
    {f₁ : X₁ → ℂ} {f₂ : X₂ → ℂ}
    (hf₂ : IsUnipotentCuspidal μU act₂ f₂)
    (hInt : Integrable (orbitalPairingIntegrand K f₁ f₂) (μ₁.prod μ₂)) :
    boundaryOrbitalIntegral μ₁ μ₂ K f₁ f₂ = 0 := by
  have hμU : (μU Set.univ).toReal ≠ 0 := by
    rw [measure_univ, ENNReal.toReal_one]
    exact one_ne_zero
  have hJoint := integrable_rightShiftOrbitalIntegrand μU μ₁ μ₂ hact hmp hInt
  exact boundaryOrbitalIntegral_eq_zero_right_of_jointIntegrable μU μ₁ μ₂ hμU hmp hK f₁ hf₂ hJoint

/-! ### 3. Orbital Unfolding Collapse to the Open Full-Rank Orbit -/

/-- Decomposition of the Siegel Eisenstein pullback kernel into the open full-rank ($r = 0$)
orbital kernel `Kopen` plus a finite sum over `S : Finset ι` of positive-defect ($r \ge 1$)
boundary orbital kernels `Kbdry r`. Corresponds to `\label{def:us-cv-orbital-sum}`. -/
def doublingOrbitalSum {ι X₁ X₂ : Type*} (S : Finset ι)
    (Kopen : X₁ × X₂ → ℂ) (Kbdry : ι → X₁ × X₂ → ℂ) (p : X₁ × X₂) : ℂ :=
  Kopen p + ∑ r ∈ S, Kbdry r p

/-- Pointwise evaluation of `doublingOrbitalSum`.
Corresponds to `\label{def:us-cv-orbital-sum}`. -/
@[scoped simp]
theorem doublingOrbitalSum_apply {ι X₁ X₂ : Type*} (S : Finset ι)
    (Kopen : X₁ × X₂ → ℂ) (Kbdry : ι → X₁ × X₂ → ℂ) (p : X₁ × X₂) :
    doublingOrbitalSum S Kopen Kbdry p = Kopen p + ∑ r ∈ S, Kbdry r p :=
  rfl

/-- When the boundary orbit index set is empty (rank zero), `doublingOrbitalSum` reduces to
`Kopen`. Corresponds to `\label{def:us-cv-orbital-sum}`. -/
@[scoped simp]
theorem doublingOrbitalSum_empty {ι X₁ X₂ : Type*}
    (Kopen : X₁ × X₂ → ℂ) (Kbdry : ι → X₁ × X₂ → ℂ) :
    doublingOrbitalSum (∅ : Finset ι) Kopen Kbdry = Kopen := by
  funext p
  simp [doublingOrbitalSum]

/-- Singleton boundary-orbit specialization of `doublingOrbitalSum` (modeling rank $\dim_K V = 1$).
Corresponds to `\label{def:us-cv-orbital-sum}`. -/
theorem doublingOrbitalSum_singleton {ι X₁ X₂ : Type*} (r₀ : ι)
    (Kopen : X₁ × X₂ → ℂ) (Kbdry : ι → X₁ × X₂ → ℂ) (p : X₁ × X₂) :
    doublingOrbitalSum ({r₀} : Finset ι) Kopen Kbdry p = Kopen p + Kbdry r₀ p := by
  simp [doublingOrbitalSum]

/-- Kernel linearity of `boundaryOrbitalIntegral` across a binary sum.
Corresponds to `\label{thm:us-cv-orbital-collapse}`. -/
theorem boundaryOrbitalIntegral_add_kernel {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    {K₁ K₂ : X₁ × X₂ → ℂ} {f₁ : X₁ → ℂ} {f₂ : X₂ → ℂ}
    (h₁ : Integrable (orbitalPairingIntegrand K₁ f₁ f₂) (μ₁.prod μ₂))
    (h₂ : Integrable (orbitalPairingIntegrand K₂ f₁ f₂) (μ₁.prod μ₂)) :
    boundaryOrbitalIntegral μ₁ μ₂ (fun p ↦ K₁ p + K₂ p) f₁ f₂ =
      boundaryOrbitalIntegral μ₁ μ₂ K₁ f₁ f₂ +
        boundaryOrbitalIntegral μ₁ μ₂ K₂ f₁ f₂ := by
  unfold boundaryOrbitalIntegral
  have hexpand : (fun p : X₁ × X₂ ↦ (K₁ p + K₂ p) * f₁ p.1 * conj (f₂ p.2)) =
      fun p : X₁ × X₂ ↦
        orbitalPairingIntegrand K₁ f₁ f₂ p + orbitalPairingIntegrand K₂ f₁ f₂ p := by
    funext p
    simp only [orbitalPairingIntegrand_apply]
    ring
  rw [hexpand]
  exact integral_add h₁ h₂

/-- Kernel linearity of `boundaryOrbitalIntegral` across a `Finset` sum of boundary orbits.
Corresponds to `\label{thm:us-cv-orbital-collapse}`. -/
theorem boundaryOrbitalIntegral_finset_sum {ι X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    (S : Finset ι) (Kbdry : ι → X₁ × X₂ → ℂ)
    (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ)
    (hInt : ∀ r ∈ S, Integrable (orbitalPairingIntegrand (Kbdry r) f₁ f₂) (μ₁.prod μ₂)) :
    boundaryOrbitalIntegral μ₁ μ₂ (fun p ↦ ∑ r ∈ S, Kbdry r p) f₁ f₂ =
      ∑ r ∈ S, boundaryOrbitalIntegral μ₁ μ₂ (Kbdry r) f₁ f₂ := by
  unfold boundaryOrbitalIntegral
  have hexpand : (fun p : X₁ × X₂ ↦ (∑ r ∈ S, Kbdry r p) * f₁ p.1 * conj (f₂ p.2)) =
      fun p : X₁ × X₂ ↦ ∑ r ∈ S, orbitalPairingIntegrand (Kbdry r) f₁ f₂ p := by
    funext p
    simp only [orbitalPairingIntegrand_apply]
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hexpand]
  exact integral_finsetSum S hInt

/-- **Mixed-cuspidality orbital unfolding collapse (`doublingOrbitalSum_eq_openOrbit_mixed`)**:
for an Eisenstein pullback $E = K_{\mathrm{open}} + \sum_{r \in S} K_{\mathrm{bdry}, r}$
where each boundary orbit $r \in S$ is either left-radical-invariant under a `μ₁`-preserving
probability unipotent action annihilating `f₁` or right-radical-invariant under a `μ₂`-preserving
probability unipotent action annihilating `f₂`, the global pullback pairing collapses exclusively
to the open full-rank orbit. Corresponds to `\label{thm:us-cv-orbital-collapse}`. -/
theorem doublingOrbitalSum_eq_openOrbit_mixed {ι X₁ X₂ : Type*}
    {U₁ U₂ : ι → Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    [∀ r, MeasurableSpace (U₁ r)] [∀ r, MeasurableSpace (U₂ r)]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SFinite μ₁] [SFinite μ₂]
    (μU₁ : ∀ r, Measure (U₁ r)) [∀ r, IsProbabilityMeasure (μU₁ r)]
    (μU₂ : ∀ r, Measure (U₂ r)) [∀ r, IsProbabilityMeasure (μU₂ r)]
    (act₁ : ∀ r, U₁ r → X₁ → X₁) (act₂ : ∀ r, U₂ r → X₂ → X₂)
    (S : Finset ι) (E Kopen : X₁ × X₂ → ℂ) (Kbdry : ι → X₁ × X₂ → ℂ)
    (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ)
    (hE : ∀ p, E p = doublingOrbitalSum S Kopen Kbdry p)
    (hIntOpen : Integrable (orbitalPairingIntegrand Kopen f₁ f₂) (μ₁.prod μ₂))
    (hIntBdry : ∀ r ∈ S, Integrable (orbitalPairingIntegrand (Kbdry r) f₁ f₂) (μ₁.prod μ₂))
    (hVanish : ∀ r ∈ S,
      (Measurable (Function.uncurry (act₁ r)) ∧
        (∀ u, MeasurePreserving (act₁ r u) μ₁ μ₁) ∧
        IsLeftRadicalInvariant (act₁ r) (Kbdry r) ∧
        IsUnipotentCuspidal (μU₁ r) (act₁ r) f₁) ∨
      (Measurable (Function.uncurry (act₂ r)) ∧
        (∀ u, MeasurePreserving (act₂ r u) μ₂ μ₂) ∧
        IsRightRadicalInvariant (act₂ r) (Kbdry r) ∧
        IsUnipotentCuspidal (μU₂ r) (act₂ r) f₂)) :
    ∫ p, E p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) =
      ∫ p, Kopen p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) := by
  have hE_eq : E = fun p ↦ Kopen p + ∑ r ∈ S, Kbdry r p := by
    funext p
    exact hE p
  rw [hE_eq]
  change boundaryOrbitalIntegral μ₁ μ₂ (fun p ↦ Kopen p + ∑ r ∈ S, Kbdry r p) f₁ f₂ =
    boundaryOrbitalIntegral μ₁ μ₂ Kopen f₁ f₂
  have hIntSum :
      Integrable (orbitalPairingIntegrand (fun p ↦ ∑ r ∈ S, Kbdry r p) f₁ f₂) (μ₁.prod μ₂) := by
    have hsum_eq : orbitalPairingIntegrand (fun p ↦ ∑ r ∈ S, Kbdry r p) f₁ f₂ =
        fun p ↦ ∑ r ∈ S, orbitalPairingIntegrand (Kbdry r) f₁ f₂ p := by
      funext p
      simp only [orbitalPairingIntegrand_apply]
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hsum_eq]
    exact integrable_finsetSum S hIntBdry
  rw [boundaryOrbitalIntegral_add_kernel μ₁ μ₂ hIntOpen hIntSum]
  rw [boundaryOrbitalIntegral_finset_sum μ₁ μ₂ S Kbdry f₁ f₂ hIntBdry]
  have hsum_zero : ∑ r ∈ S, boundaryOrbitalIntegral μ₁ μ₂ (Kbdry r) f₁ f₂ = 0 := by
    refine Finset.sum_eq_zero ?_
    intro r hr
    rcases hVanish r hr with ⟨hact₁, hmp₁, hinv₁, hcusp₁⟩ | ⟨hact₂, hmp₂, hinv₂, hcusp₂⟩
    · exact boundaryOrbitalIntegral_eq_zero_left (μU₁ r) μ₁ μ₂ hact₁ hmp₁ hinv₁ hcusp₁
        (hIntBdry r hr)
    · exact boundaryOrbitalIntegral_eq_zero_right (μU₂ r) μ₁ μ₂ hact₂ hmp₂ hinv₂ hcusp₂
        (hIntBdry r hr)
  rw [hsum_zero, add_zero]

/-- **Left-cuspidal orbital unfolding collapse (`doublingOrbitalSum_eq_openOrbit`)**:
when `f₁` is unipotent cuspidal along every parabolic unipotent radical `(μU r, act₁ r)` for
`r ∈ S` and each positive-defect boundary orbital kernel `Kbdry r` is left-radical-invariant under
`act₁ r`, the pairing of $E = K_{\mathrm{open}} + \sum_{r \in S} K_{\mathrm{bdry}, r}$
collapses to the open full-rank orbit $K_{\mathrm{open}}$.
Corresponds to `\label{thm:us-cv-orbital-collapse}`. -/
theorem doublingOrbitalSum_eq_openOrbit {ι X₁ X₂ : Type*}
    {U : ι → Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [∀ r, MeasurableSpace (U r)]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SFinite μ₁] [SFinite μ₂]
    (μU : ∀ r, Measure (U r)) [∀ r, IsProbabilityMeasure (μU r)]
    (act₁ : ∀ r, U r → X₁ → X₁)
    (S : Finset ι) (E Kopen : X₁ × X₂ → ℂ) (Kbdry : ι → X₁ × X₂ → ℂ)
    (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ)
    (hE : ∀ p, E p = doublingOrbitalSum S Kopen Kbdry p)
    (hact : ∀ r ∈ S, Measurable (Function.uncurry (act₁ r)))
    (hmp : ∀ r ∈ S, ∀ u, MeasurePreserving (act₁ r u) μ₁ μ₁)
    (hinv : ∀ r ∈ S, IsLeftRadicalInvariant (act₁ r) (Kbdry r))
    (hcusp : ∀ r ∈ S, IsUnipotentCuspidal (μU r) (act₁ r) f₁)
    (hIntOpen : Integrable (orbitalPairingIntegrand Kopen f₁ f₂) (μ₁.prod μ₂))
    (hIntBdry : ∀ r ∈ S, Integrable (orbitalPairingIntegrand (Kbdry r) f₁ f₂) (μ₁.prod μ₂)) :
    ∫ p, E p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) =
      ∫ p, Kopen p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) := by
  refine doublingOrbitalSum_eq_openOrbit_mixed μ₁ μ₂ μU μU act₁
    (fun r _ x₂ ↦ x₂) S E Kopen Kbdry f₁ f₂ hE hIntOpen hIntBdry ?_
  intro r hr
  exact Or.inl ⟨hact r hr, hmp r hr, hinv r hr, hcusp r hr⟩

/-- **Right-cuspidal orbital unfolding collapse (`doublingOrbitalSum_eq_openOrbit_right`)**:
symmetric collapse to `Kopen` when `f₂` is unipotent cuspidal along `(μU r, act₂ r)` and each
`Kbdry r` (`r ∈ S`) is right-radical-invariant under `act₂ r`.
Corresponds to `\label{thm:us-cv-orbital-collapse}`. -/
theorem doublingOrbitalSum_eq_openOrbit_right {ι X₁ X₂ : Type*}
    {U : ι → Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [∀ r, MeasurableSpace (U r)]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SFinite μ₁] [SFinite μ₂]
    (μU : ∀ r, Measure (U r)) [∀ r, IsProbabilityMeasure (μU r)]
    (act₂ : ∀ r, U r → X₂ → X₂)
    (S : Finset ι) (E Kopen : X₁ × X₂ → ℂ) (Kbdry : ι → X₁ × X₂ → ℂ)
    (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ)
    (hE : ∀ p, E p = doublingOrbitalSum S Kopen Kbdry p)
    (hact : ∀ r ∈ S, Measurable (Function.uncurry (act₂ r)))
    (hmp : ∀ r ∈ S, ∀ u, MeasurePreserving (act₂ r u) μ₂ μ₂)
    (hinv : ∀ r ∈ S, IsRightRadicalInvariant (act₂ r) (Kbdry r))
    (hcusp : ∀ r ∈ S, IsUnipotentCuspidal (μU r) (act₂ r) f₂)
    (hIntOpen : Integrable (orbitalPairingIntegrand Kopen f₁ f₂) (μ₁.prod μ₂))
    (hIntBdry : ∀ r ∈ S, Integrable (orbitalPairingIntegrand (Kbdry r) f₁ f₂) (μ₁.prod μ₂)) :
    ∫ p, E p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) =
      ∫ p, Kopen p * f₁ p.1 * conj (f₂ p.2) ∂(μ₁.prod μ₂) := by
  refine doublingOrbitalSum_eq_openOrbit_mixed μ₁ μ₂ μU μU
    (fun r _ x₁ ↦ x₁) act₂ S E Kopen Kbdry f₁ f₂ hE hIntOpen hIntBdry ?_
  intro r hr
  exact Or.inr ⟨hact r hr, hmp r hr, hinv r hr, hcusp r hr⟩

/-! ### 4. Concrete Continuous Circle Haar Witness and Sharpness Counterexample -/

/-- Normalized Haar probability measure on the compact additive unit circle
`UnitAddCircle = AddCircle (1 : ℝ)`, modeling the compact adelic unipotent quotient
$[N_Q] \simeq F \backslash \mathbb{A}_F$ at an archimedean/1-dimensional model.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
noncomputable def unitCircleHaar : Measure UnitAddCircle :=
  @AddCircle.haarAddCircle (1 : ℝ) ⟨zero_lt_one⟩

/-- The continuous fundamental Fourier character $x \mapsto \exp(2\pi i x)$ on `UnitAddCircle`,
modeling a nonzero cuspidal automorphic eigenmode.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
noncomputable def unitCircleFundamentalMode (x : UnitAddCircle) : ℂ :=
  @fourier (1 : ℝ) 1 x

/-- `unitCircleHaar` is a probability measure on `UnitAddCircle`.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem isProbabilityMeasure_unitCircleHaar : IsProbabilityMeasure unitCircleHaar := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  change IsProbabilityMeasure (@AddCircle.haarAddCircle (1 : ℝ) _)
  infer_instance

/-- `unitCircleHaar` is left-translation-invariant under circle addition.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem isAddLeftInvariant_unitCircleHaar : IsAddLeftInvariant unitCircleHaar := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  change IsAddLeftInvariant (@AddCircle.haarAddCircle (1 : ℝ) _)
  infer_instance

/-- Left translation `y ↦ u + y` on `UnitAddCircle` preserves `unitCircleHaar` for every
`u : UnitAddCircle`. Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem measurePreserving_add_unitCircleHaar (u : UnitAddCircle) :
    MeasurePreserving (fun y : UnitAddCircle ↦ u + y) unitCircleHaar unitCircleHaar := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact measurePreserving_add_left (@AddCircle.haarAddCircle (1 : ℝ) _) u

/-- Continuity of `unitCircleFundamentalMode` on `UnitAddCircle`.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem continuous_unitCircleFundamentalMode : Continuous unitCircleFundamentalMode :=
  (@fourier (1 : ℝ) 1).continuous

/-- Evaluation of `unitCircleFundamentalMode` at `0 : UnitAddCircle` equals `1`.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
@[scoped simp]
theorem unitCircleFundamentalMode_zero : unitCircleFundamentalMode 0 = 1 :=
  fourier_eval_zero 1

/-- Nonvanishing witness: `unitCircleFundamentalMode` is not the zero function.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem unitCircleFundamentalMode_ne_zero :
    unitCircleFundamentalMode ≠ (0 : UnitAddCircle → ℂ) := by
  intro hzero
  have h0 : unitCircleFundamentalMode 0 = 0 := congrFun hzero 0
  rw [unitCircleFundamentalMode_zero] at h0
  exact one_ne_zero h0

/-- Pointwise unit-modulus property `‖unitCircleFundamentalMode x‖ = 1` on `UnitAddCircle`.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
@[scoped simp]
theorem norm_unitCircleFundamentalMode (x : UnitAddCircle) :
    ‖unitCircleFundamentalMode x‖ = 1 :=
  Circle.norm_coe _

/-- Strictly positive $L^2$ norm witness:
$\int_{\mathbb{T}} \|\varphi_1(x)\|^2\,d\mu_{\mathbb{T}}(x) = 1$.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem unitCircleFundamentalMode_l2NormSq_eq_one :
    (∫ x : UnitAddCircle, ‖unitCircleFundamentalMode x‖ ^ 2 ∂unitCircleHaar) = 1 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hprob : IsProbabilityMeasure unitCircleHaar := isProbabilityMeasure_unitCircleHaar
  simp only [norm_unitCircleFundamentalMode, one_pow]
  rw [integral_const]
  rw [ @probReal_univ _ _ unitCircleHaar hprob ]
  simp

/-- Direct-head unconditional producer on `AddCircle T`: every nonzero Fourier character
`fourier n` (`n ≠ 0`) is unipotent cuspidal with respect to `AddCircle.haarAddCircle` and additive
translation `(· + ·)`. Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem isUnipotentCuspidal_fourier {T : ℝ} [hT : Fact (0 < T)] {n : ℤ} (hn : n ≠ 0) :
    IsUnipotentCuspidal (@AddCircle.haarAddCircle T hT) (· + ·)
      (fun x : AddCircle T ↦ @fourier T n x) := by
  intro x
  unfold constantTerm
  have hshift : ∫ u : AddCircle T, @fourier T n (u + x) ∂(@AddCircle.haarAddCircle T hT) =
      ∫ u : AddCircle T, @fourier T n u ∂(@AddCircle.haarAddCircle T hT) := by
    simpa [add_comm] using
      integral_add_right_eq_self (μ := @AddCircle.haarAddCircle T hT)
        (fun u : AddCircle T ↦ @fourier T n u) x
  rw [hshift]
  exact integral_eq_zero_of_add_right_eq_neg (μ := @AddCircle.haarAddCircle T hT)
    (fourier_add_half_inv_index hn hT.out)

/-- Direct-head unconditional concrete producer: `unitCircleFundamentalMode` is unipotent cuspidal
on `(UnitAddCircle, unitCircleHaar)` under circle translation `(· + ·)`.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem isUnipotentCuspidal_unitCircleFundamentalMode :
    IsUnipotentCuspidal unitCircleHaar (· + ·) unitCircleFundamentalMode := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact isUnipotentCuspidal_fourier (T := (1 : ℝ)) one_ne_zero

/-- Second concrete continuous cuspidal producer on `(UnitAddCircle, unitCircleHaar)`: the second
Fourier harmonic `x ↦ fourier 2 x` has vanishing unipotent constant term.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem isUnipotentCuspidal_unitCircleSecondMode :
    IsUnipotentCuspidal unitCircleHaar (· + ·)
      (fun x : UnitAddCircle ↦ @fourier (1 : ℝ) 2 x) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact isUnipotentCuspidal_fourier (T := (1 : ℝ)) two_ne_zero

/-- Concrete left-radical-invariant constant kernel `1` on `UnitAddCircle × UnitAddCircle`
(`\label{ex:us-cv-circle-witness}`). -/
theorem isLeftRadicalInvariant_unitCircle_constOne :
    IsLeftRadicalInvariant ((· + ·) : UnitAddCircle → UnitAddCircle → UnitAddCircle)
      (fun _ : UnitAddCircle × UnitAddCircle ↦ (1 : ℂ)) :=
  isLeftRadicalInvariant_const (· + ·) 1

/-- Concrete non-constant left-radical-invariant kernel `p ↦ unitCircleFundamentalMode p.2` on
`UnitAddCircle × UnitAddCircle` (`\label{ex:us-cv-circle-witness}`). -/
theorem isLeftRadicalInvariant_unitCircle_sndMode :
    IsLeftRadicalInvariant ((· + ·) : UnitAddCircle → UnitAddCircle → UnitAddCircle)
      (fun p : UnitAddCircle × UnitAddCircle ↦ unitCircleFundamentalMode p.2) :=
  isLeftRadicalInvariant_sndProj (· + ·) unitCircleFundamentalMode

/-- Concrete right-radical-invariant constant kernel `1` on `UnitAddCircle × UnitAddCircle`
(`\label{ex:us-cv-circle-witness}`). -/
theorem isRightRadicalInvariant_unitCircle_constOne :
    IsRightRadicalInvariant ((· + ·) : UnitAddCircle → UnitAddCircle → UnitAddCircle)
      (fun _ : UnitAddCircle × UnitAddCircle ↦ (1 : ℂ)) :=
  isRightRadicalInvariant_const (· + ·) 1

/-- Concrete non-constant right-radical-invariant kernel `p ↦ unitCircleFundamentalMode p.1` on
`UnitAddCircle × UnitAddCircle` (`\label{ex:us-cv-circle-witness}`). -/
theorem isRightRadicalInvariant_unitCircle_fstMode :
    IsRightRadicalInvariant ((· + ·) : UnitAddCircle → UnitAddCircle → UnitAddCircle)
      (fun p : UnitAddCircle × UnitAddCircle ↦ unitCircleFundamentalMode p.1) :=
  isRightRadicalInvariant_fstProj (· + ·) unitCircleFundamentalMode

/-- Concrete continuous instantiation of Theorem `\ref{thm:us-cv-boundary-vanishing}` on
`UnitAddCircle × UnitAddCircle`: for any continuous second-coordinate boundary kernel
`(x₁, x₂) ↦ g₂ x₂` and any continuous test form `f₂ : UnitAddCircle → ℂ`, the boundary orbital
integral against `unitCircleFundamentalMode` vanishes.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem unitCircle_boundaryOrbitalIntegral_eq_zero
    {g₂ f₂ : UnitAddCircle → ℂ} (hg₂ : Continuous g₂) (hf₂ : Continuous f₂) :
    boundaryOrbitalIntegral unitCircleHaar unitCircleHaar
      (fun p : UnitAddCircle × UnitAddCircle ↦ g₂ p.2)
      unitCircleFundamentalMode f₂ = 0 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  change boundaryOrbitalIntegral
    (@AddCircle.haarAddCircle (1 : ℝ) _) (@AddCircle.haarAddCircle (1 : ℝ) _)
    (fun p : UnitAddCircle × UnitAddCircle ↦ g₂ p.2)
    unitCircleFundamentalMode f₂ = 0
  have hact : Measurable (Function.uncurry ((· + ·) : UnitAddCircle → UnitAddCircle → _)) :=
    measurable_add
  have hmp : ∀ u : UnitAddCircle,
      MeasurePreserving (u + ·) (@AddCircle.haarAddCircle (1 : ℝ) _)
        (@AddCircle.haarAddCircle (1 : ℝ) _) :=
    fun u ↦ measurePreserving_add_left (@AddCircle.haarAddCircle (1 : ℝ) _) u
  have hinv : IsLeftRadicalInvariant ((· + ·) : UnitAddCircle → UnitAddCircle → _)
      (fun p : UnitAddCircle × UnitAddCircle ↦ g₂ p.2) :=
    isLeftRadicalInvariant_sndProj (· + ·) g₂
  have hcusp : IsUnipotentCuspidal (@AddCircle.haarAddCircle (1 : ℝ) _) (· + ·)
      unitCircleFundamentalMode :=
    isUnipotentCuspidal_unitCircleFundamentalMode
  have hcont : Continuous
      (orbitalPairingIntegrand (fun p : UnitAddCircle × UnitAddCircle ↦ g₂ p.2)
        unitCircleFundamentalMode f₂) := by
    unfold orbitalPairingIntegrand
    refine Continuous.mul ?_ (Complex.continuous_conj.comp (hf₂.comp continuous_snd))
    exact (hg₂.comp continuous_snd).mul (continuous_unitCircleFundamentalMode.comp continuous_fst)
  have hInt : Integrable
      (orbitalPairingIntegrand (fun p : UnitAddCircle × UnitAddCircle ↦ g₂ p.2)
        unitCircleFundamentalMode f₂)
      ((@AddCircle.haarAddCircle (1 : ℝ) _).prod (@AddCircle.haarAddCircle (1 : ℝ) _)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact boundaryOrbitalIntegral_eq_zero_left (@AddCircle.haarAddCircle (1 : ℝ) _)
    (@AddCircle.haarAddCircle (1 : ℝ) _) (@AddCircle.haarAddCircle (1 : ℝ) _)
    hact hmp hinv hcusp hInt

/-- **Hypothesis-sharpness witness (`exists_noncuspidal_boundaryOrbitalIntegral_ne_zero`)**:
on `(UnitAddCircle, unitCircleHaar)`, the constant function `f₁ = fun _ ↦ 1` (modeling an
Eisenstein/residual constant automorphic mode) is not unipotent cuspidal, while `K = fun _ ↦ 1` is
left-radical-invariant under `(· + ·)` with integrable pairing against `f₂ = fun _ ↦ 1`, yet the
boundary orbital integral equals `1 ≠ 0`. Thus unipotent cuspidality is indispensable in
Theorem `\ref{thm:us-cv-boundary-vanishing}`.
Corresponds to `\label{ex:us-cv-circle-witness}`. -/
theorem exists_noncuspidal_boundaryOrbitalIntegral_ne_zero :
    ∃ (K : UnitAddCircle × UnitAddCircle → ℂ) (f₁ f₂ : UnitAddCircle → ℂ),
      IsLeftRadicalInvariant ((· + ·) : UnitAddCircle → UnitAddCircle → _) K ∧
      ¬ IsUnipotentCuspidal unitCircleHaar (· + ·) f₁ ∧
      Integrable (orbitalPairingIntegrand K f₁ f₂) (unitCircleHaar.prod unitCircleHaar) ∧
      boundaryOrbitalIntegral unitCircleHaar unitCircleHaar K f₁ f₂ = 1 ∧
      boundaryOrbitalIntegral unitCircleHaar unitCircleHaar K f₁ f₂ ≠ 0 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact isLeftRadicalInvariant_const (· + ·) 1
  · intro hcusp
    have h0 : constantTerm (@AddCircle.haarAddCircle (1 : ℝ) _) (· + ·)
        (fun _ : UnitAddCircle ↦ (1 : ℂ)) 0 = 0 :=
      hcusp 0
    rw [constantTerm_const_of_isProbabilityMeasure] at h0
    exact one_ne_zero h0
  · change Integrable (fun _ : UnitAddCircle × UnitAddCircle ↦ (1 : ℂ) * 1 * conj (1 : ℂ))
      ((@AddCircle.haarAddCircle (1 : ℝ) _).prod (@AddCircle.haarAddCircle (1 : ℝ) _))
    exact integrable_const _
  · change (∫ _ : UnitAddCircle × UnitAddCircle, (1 : ℂ) * 1 * conj (1 : ℂ)
        ∂((@AddCircle.haarAddCircle (1 : ℝ) _).prod (@AddCircle.haarAddCircle (1 : ℝ) _))) = 1
    simp
  · change (∫ _ : UnitAddCircle × UnitAddCircle, (1 : ℂ) * 1 * conj (1 : ℂ)
        ∂((@AddCircle.haarAddCircle (1 : ℝ) _).prod (@AddCircle.haarAddCircle (1 : ℝ) _))) ≠ 0
    simp

end UnitaryShimura.DoublingPullback.CuspidalVanishing
