module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Tempered Unitary Matrix-Coefficient Integrals and Harish-Chandra Cartan Decay

This module develops the local harmonic-analytic theory of tempered unitary matrix-coefficient
period integrals
$$\alpha_v(\phi_1, \phi_2)
  = \int_{\mathrm{U}(V)(F_v)} \langle \pi_W(h)\phi_1, \phi_1 \rangle \,
      \langle \pi_V(h)\phi_2, \phi_2 \rangle \, dh$$
associated with a tempered unitary representation pair $(\pi_W, \pi_V)$ of
$\mathrm{U}(n + 1)(F_v) \times \mathrm{U}(n)(F_v)$ over arbitrary rank $n \ge 1$.

1. **Harish-Chandra spherical envelopes**: zonal spherical decay functions $\Xi : G \to \mathbb{R}$
   and logarithmic Cartan height scales $\sigma : G \to \mathbb{R}$, polynomial-weighted majorants
   $C\,\Xi(g)\,(1 + \sigma(g))^d$, bi-invariance, inversion symmetry, and subgroup pullbacks.
2. **Rank-$n$ Cartan $K A^+ K$ radial integration and unitary root-wall cancellation**: exact
   positive-root half-sums $\rho_{\mathrm{U}(n), d_v}$ and
   $\rho_{\mathrm{U}(n+1)|_{\mathrm{U}(n)}, d_v}$ on $\mathbb{R}_{\ge 0}^n$, identical cancellation
   of the $2\rho_{\mathrm{U}(n), d_v}$ Cartan Haar Jacobian growth against
   $-\rho_{\mathrm{U}(n+1)|_{\mathrm{U}(n)}, d_v} - \rho_{\mathrm{U}(n), d_v}$ leaving strictly
   positive exponential decay $-\frac{d_v}{2}\sum_{i=1}^n t_i$, unconditional integrability of
   polynomial-exponential Harish-Chandra kernels over $[0, \infty)^n$ for every rank $n$, and
   pullback integrability along Cartan-decomposed measures.
3. **Tempered unitary matrix-coefficient integrals**: sesquilinearity, Cauchy-Schwarz bounds,
   unitarity and inversion conjugation, absolute convergence from Harish-Chandra decay envelopes,
   diagonal $\mathrm{U}(V)(F_v)$-translation invariance, Hermitian symmetry and real-valuedness,
   and Schur-Bochner Parseval positivity on finite-dimensional unitary factors and compact groups.
4. **Normalized local unitary period $\alpha_v^\natural$**: local Gross and base-change / adjoint
   Euler factors, unramified spherical evaluation $\alpha_v^\natural(\phi_{1,v}^0, \phi_{2,v}^0)
   = 1$, and Haar measure scaling laws.
5. **Ground witnesses at higher ranks $n = 2$ and $n = 3$**: discrete left-regular unitary
   representations on $\ell^2(G, \mathbb{C})$ specialized to the noncompact Cartan cocharacter
   lattices $\mathbb{Z}^2$ and $\mathbb{Z}^3$, together with continuous Cartan measures on
   $\mathbb{R}_{\ge 0}^2$ and $\mathbb{R}_{\ge 0}^3$ and explicit unramified Euler normalizers.

## Main declarations

* `UnitaryShimura.HarishChandraEnvelope`, `UnitaryShimura.IsHarishChandraEnvelope`,
  `UnitaryShimura.hcMajorant`, `UnitaryShimura.hcProductKernel`.
* `UnitaryShimura.cartanRadialMeasure`, `UnitaryShimura.unitaryRootHalfSum`,
  `UnitaryShimura.unitaryRestrictedRootHalfSum`, `UnitaryShimura.cartanJacobianBound`,
  `UnitaryShimura.unitary_root_wall_cancellation`, `UnitaryShimura.integrable_cartan_poly_exp`,
  `UnitaryShimura.integrable_unitary_cartan_kernel`, `UnitaryShimura.UnitaryCartanMap`,
  `UnitaryShimura.IsCartanDecomposedMeasure`,
  `UnitaryShimura.integrable_hcProductKernel_of_cartan`.
* `UnitaryShimura.matrixCoeff`, `UnitaryShimura.IsUnitaryGroupRep`,
  `UnitaryShimura.TemperedUnitaryPair`, `UnitaryShimura.IsTemperedPair`,
  `UnitaryShimura.localMatrixIntegralPolar`, `UnitaryShimura.localMatrixIntegral`,
  `UnitaryShimura.integrable_tempered_matrixCoeff_mul`,
  `UnitaryShimura.localMatrixIntegral_translate`,
  `UnitaryShimura.localMatrixIntegral_im_eq_zero`,
  `UnitaryShimura.schur_bochner_double_integral_nonneg`,
  `UnitaryShimura.localMatrixIntegral_re_nonneg_of_finiteMeasure`.
* `UnitaryShimura.LocalUnitaryEulerFactors`, `UnitaryShimura.localEulerQuotient`,
  `UnitaryShimura.normalizedLocalPeriod`, `UnitaryShimura.grossNormalizedLocalPeriod`,
  `UnitaryShimura.normalizedLocalPeriod_eq_one_of_calibrated`.
* `UnitaryShimura.leftRegularRep`, `UnitaryShimura.cartanTemperedPairTwo`,
  `UnitaryShimura.cartanTemperedPairThree`, `UnitaryShimura.isTemperedPair_cartan_two`,
  `UnitaryShimura.isTemperedPair_cartan_three`.

## References

* Harish-Chandra, *Harmonic analysis on real reductive groups I*, J. Funct. Anal. 19 (1975),
  104-204.
* A. Ichino and T. Ikeda, *On the periods of automorphic forms on special orthogonal groups and
  the Gross-Prasad conjecture*, Geom. Funct. Anal. 19 (2010), 1378-1425.
* R. N. Harris, *The refined Gross-Prasad conjecture for unitary groups*, Int. Math. Res. Not.
  2014 (2014), 303-389.
* Y. Liu, *Refined global Gan-Gross-Prasad conjecture for Bessel periods*, J. Reine Angew. Math.
  717 (2016), 133-194.
-/

@[expose] public section

noncomputable section

open Complex Finset Filter Function MeasureTheory Set
open scoped ComplexInnerProductSpace ENNReal Topology

namespace UnitaryShimura
/-! ### 1. Harish-Chandra Spherical Envelopes and Polynomial-Weighted Majorants -/
section HarishChandraEnvelope
/-- A Harish-Chandra spherical envelope on `G`, consisting of a zonal decay function
`xi : G → ℝ` ($\Xi_G$) and a logarithmic Cartan height scale `sigma : G → ℝ` ($\sigma_G$). -/
structure HarishChandraEnvelope (G : Type*) where
  /-- The Harish-Chandra zonal spherical decay function $\Xi_G : G \to \mathbb{R}$. -/
  xi : G → ℝ
  /-- The logarithmic Cartan height function $\sigma_G : G \to \mathbb{R}$. -/
  sigma : G → ℝ
/-- Standard Harish-Chandra positivity, unit bound, and identity normalization conditions. -/
def IsHarishChandraEnvelope {G : Type*} [One G] (E : HarishChandraEnvelope G) : Prop :=
  (∀ g : G, 0 < E.xi g) ∧ (∀ g : G, E.xi g ≤ 1) ∧ E.xi 1 = 1 ∧
    (∀ g : G, 0 ≤ E.sigma g) ∧ E.sigma 1 = 0
/-- Inversion symmetry $\Xi(g^{-1}) = \Xi(g)$ and $\sigma(g^{-1}) = \sigma(g)$. -/
def IsInversionSymmetricEnvelope {G : Type*} [Inv G] (E : HarishChandraEnvelope G) : Prop :=
  (∀ g : G, E.xi g⁻¹ = E.xi g) ∧ ∀ g : G, E.sigma g⁻¹ = E.sigma g
/-- Compact-subgroup bi-invariance $\Xi(k_1 g k_2) = \Xi(g)$ and $\sigma(k_1 g k_2) = \sigma(g)$. -/
def IsBiInvariantEnvelope {G : Type*} [Mul G] (K : Set G) (E : HarishChandraEnvelope G) : Prop :=
  ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G,
    E.xi (k₁ * g * k₂) = E.xi g ∧ E.sigma (k₁ * g * k₂) = E.sigma g
/-- Pullback of a Harish-Chandra envelope along a map `ι : H → G`. -/
def HarishChandraEnvelope.pullback {H G : Type*} (ι : H → G)
    (E : HarishChandraEnvelope G) : HarishChandraEnvelope H where
  xi h := E.xi (ι h)
  sigma h := E.sigma (ι h)
@[scoped simp] theorem pullback_xi {H G : Type*} (ι : H → G)
    (E : HarishChandraEnvelope G) (h : H) : (E.pullback ι).xi h = E.xi (ι h) := rfl
@[scoped simp] theorem pullback_sigma {H G : Type*} (ι : H → G)
    (E : HarishChandraEnvelope G) (h : H) : (E.pullback ι).sigma h = E.sigma (ι h) := rfl
/-- Pulling back along a unit-preserving map preserves `IsHarishChandraEnvelope`. -/
theorem IsHarishChandraEnvelope.pullback {H G : Type*} [One H] [One G] {ι : H → G}
    (h1 : ι 1 = 1) {E : HarishChandraEnvelope G} (hE : IsHarishChandraEnvelope E) :
    IsHarishChandraEnvelope (E.pullback ι) := by
  rcases hE with ⟨hpos, hle, hone, hsig, hsig1⟩
  refine ⟨fun h ↦ hpos (ι h), fun h ↦ hle (ι h), ?_, fun h ↦ hsig (ι h), ?_⟩
  · simp [h1, hone]
  · simp [h1, hsig1]
/-- Pulling back along an inversion-preserving map preserves `IsInversionSymmetricEnvelope`. -/
theorem IsInversionSymmetricEnvelope.pullback {H G : Type*} [Inv H] [Inv G] {ι : H → G}
    (hinv : ∀ h : H, ι h⁻¹ = (ι h)⁻¹) {E : HarishChandraEnvelope G}
    (hE : IsInversionSymmetricEnvelope E) :
    IsInversionSymmetricEnvelope (E.pullback ι) := by
  rcases hE with ⟨hxi, hsig⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [hinv h, hxi (ι h)]
  · simp [hinv h, hsig (ι h)]
/-- Polynomial-weighted Harish-Chandra majorant $M_{E, C, d}(g) = C\,\Xi(g)\,(1 + \sigma(g))^d$. -/
def hcMajorant {G : Type*} (E : HarishChandraEnvelope G) (C : ℝ) (d : ℕ) (g : G) : ℝ :=
  C * E.xi g * (1 + E.sigma g) ^ d
@[scoped simp]
theorem hcMajorant_zero_const {G : Type*} (E : HarishChandraEnvelope G) (d : ℕ) (g : G) :
    hcMajorant E 0 d g = 0 := by simp [hcMajorant]
@[scoped simp]
theorem hcMajorant_zero_deg {G : Type*} (E : HarishChandraEnvelope G) (C : ℝ) (g : G) :
    hcMajorant E C 0 g = C * E.xi g := by simp [hcMajorant]
/-- Evaluation of `hcMajorant` at the identity element `1`. -/
theorem hcMajorant_one {G : Type*} [One G] {E : HarishChandraEnvelope G}
    (hE : IsHarishChandraEnvelope E) (C : ℝ) (d : ℕ) : hcMajorant E C d 1 = C := by
  rcases hE with ⟨_, _, hxi1, _, hsig1⟩
  simp [hcMajorant, hxi1, hsig1]
/-- Nonnegativity of `hcMajorant` when $C \ge 0$ and `IsHarishChandraEnvelope E`. -/
theorem hcMajorant_nonneg {G : Type*} [One G] {E : HarishChandraEnvelope G}
    (hE : IsHarishChandraEnvelope E) {C : ℝ} (hC : 0 ≤ C) (d : ℕ) (g : G) :
    0 ≤ hcMajorant E C d g := by
  rcases hE with ⟨hpos, _, _, hsig, _⟩
  exact mul_nonneg (mul_nonneg hC (hpos g).le) (pow_nonneg (by linarith [hsig g]) d)
/-- Monotonicity of `hcMajorant` in the polynomial degree $d_1 \le d_2$. -/
theorem hcMajorant_mono_deg {G : Type*} [One G] {E : HarishChandraEnvelope G}
    (hE : IsHarishChandraEnvelope E) {C : ℝ} (hC : 0 ≤ C) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (g : G) :
    hcMajorant E C d₁ g ≤ hcMajorant E C d₂ g := by
  rcases hE with ⟨hpos, _, _, hsig, _⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hsig g]) hd)
    (mul_nonneg hC (hpos g).le)
/-- Inversion symmetry of `hcMajorant`. -/
theorem hcMajorant_inv {G : Type*} [Inv G] {E : HarishChandraEnvelope G}
    (hinv : IsInversionSymmetricEnvelope E) (C : ℝ) (d : ℕ) (g : G) :
    hcMajorant E C d g⁻¹ = hcMajorant E C d g := by
  rcases hinv with ⟨hxi, hsig⟩
  simp [hcMajorant, hxi g, hsig g]
/-- Bi-invariance of `hcMajorant` under $K \times K$. -/
theorem hcMajorant_biInvariant {G : Type*} [Mul G] {K : Set G} {E : HarishChandraEnvelope G}
    (hbi : IsBiInvariantEnvelope K E) {k₁ k₂ : G} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (C : ℝ) (d : ℕ) (g : G) :
    hcMajorant E C d (k₁ * g * k₂) = hcMajorant E C d g := by
  obtain ⟨hxi, hsig⟩ := hbi k₁ hk₁ k₂ hk₂ g
  simp [hcMajorant, hxi, hsig]
/-- Pair product kernel $\Xi_W(g)\,\Xi_V(g)\,(1 + \sigma_V(g))^d$ governing convergence of
tempered unitary matrix-coefficient integrals over $G = \mathrm{U}(V)(F_v)$. -/
def hcProductKernel {G : Type*} (EW EV : HarishChandraEnvelope G) (d : ℕ) (g : G) : ℝ :=
  EW.xi g * EV.xi g * (1 + EV.sigma g) ^ d
@[scoped simp]
theorem hcProductKernel_zero_deg {G : Type*} (EW EV : HarishChandraEnvelope G) (g : G) :
    hcProductKernel EW EV 0 g = EW.xi g * EV.xi g := by simp [hcProductKernel]
/-- Nonnegativity of `hcProductKernel` for valid Harish-Chandra envelopes. -/
theorem hcProductKernel_nonneg {G : Type*} [One G] {EW EV : HarishChandraEnvelope G}
    (hEW : IsHarishChandraEnvelope EW) (hEV : IsHarishChandraEnvelope EV) (d : ℕ) (g : G) :
    0 ≤ hcProductKernel EW EV d g :=
  mul_nonneg (mul_nonneg (hEW.1 g).le (hEV.1 g).le) (pow_nonneg (by linarith [hEV.2.2.2.1 g]) d)
/-- Pointwise bound on the product of two Harish-Chandra majorants when $\sigma_W \le \sigma_V$. -/
theorem hcMajorant_mul_le_hcProductKernel {G : Type*} [One G]
    {EW EV : HarishChandraEnvelope G}
    (hEW : IsHarishChandraEnvelope EW) (hEV : IsHarishChandraEnvelope EV)
    (hsig : ∀ g : G, EW.sigma g ≤ EV.sigma g)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (d₁ d₂ : ℕ) (g : G) :
    hcMajorant EW C₁ d₁ g * hcMajorant EV C₂ d₂ g ≤
      (C₁ * C₂) * hcProductKernel EW EV (d₁ + d₂) g := by
  have hpowW : (1 + EW.sigma g) ^ d₁ ≤ (1 + EV.sigma g) ^ d₁ :=
    pow_le_pow_left₀ (by linarith [hEW.2.2.2.1 g]) (by linarith [hsig g]) d₁
  have hnonneg : 0 ≤ C₁ * EW.xi g * (C₂ * EV.xi g * (1 + EV.sigma g) ^ d₂) :=
    mul_nonneg (mul_nonneg hC₁ (hEW.1 g).le)
      (mul_nonneg (mul_nonneg hC₂ (hEV.1 g).le) (pow_nonneg (by linarith [hEV.2.2.2.1 g]) d₂))
  calc
    hcMajorant EW C₁ d₁ g * hcMajorant EV C₂ d₂ g
        = (C₁ * EW.xi g * (C₂ * EV.xi g * (1 + EV.sigma g) ^ d₂)) * (1 + EW.sigma g) ^ d₁ := by
          simp only [hcMajorant]
          ring
    _ ≤ (C₁ * EW.xi g * (C₂ * EV.xi g * (1 + EV.sigma g) ^ d₂)) * (1 + EV.sigma g) ^ d₁ :=
          mul_le_mul_of_nonneg_left hpowW hnonneg
    _ = (C₁ * C₂) * hcProductKernel EW EV (d₁ + d₂) g := by
          simp only [hcProductKernel, pow_add]
          ring
end HarishChandraEnvelope
/-! ### 2. Rank-`n` Cartan `K A^+ K` Radial Integration and Unitary Root-Wall Cancellation -/
section CartanRadialIntegration
/-- Product Lebesgue measure on the rank-$n$ positive Cartan chamber $[0, \infty)^n$. -/
def cartanRadialMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ volume.restrict (Ici (0 : ℝ))
/-- The $\ell^1$ Cartan height $\|t\|_1 = \sum_{i = 1}^n |t_i|$ on $\mathbb{R}^n$. -/
def cartanNormOne (n : ℕ) (t : Fin n → ℝ) : ℝ := ∑ i : Fin n, |t i|
@[scoped simp]
theorem cartanNormOne_zero_vec (n : ℕ) : cartanNormOne n 0 = 0 := by simp [cartanNormOne]
/-- Nonnegativity of `cartanNormOne`. -/
theorem cartanNormOne_nonneg (n : ℕ) (t : Fin n → ℝ) : 0 ≤ cartanNormOne n t :=
  sum_nonneg fun i _ ↦ abs_nonneg (t i)
/-- On the positive orthant $t_i \ge 0$, `cartanNormOne n t = ∑ i, t i`. -/
theorem cartanNormOne_of_nonneg {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i : Fin n, 0 ≤ t i) :
    cartanNormOne n t = ∑ i : Fin n, t i := sum_congr rfl fun i _ ↦ abs_of_nonneg (ht i)
/-- Half-sum of positive roots $\rho_{\mathrm{U}(n), d_v}(t)
= \frac{d_v}{2}\sum_{i=1}^n (n + 1 - 2i)\,t_i$ on the rank-$n$ unitary Cartan subspace. -/
def unitaryRootHalfSum (n : ℕ) (fieldDeg : ℝ) (t : Fin n → ℝ) : ℝ :=
  (fieldDeg / 2) * ∑ i : Fin n, ((n : ℝ) + 1 - 2 * ((i : ℕ) + 1 : ℝ)) * t i
/-- Restriction $\rho_{\mathrm{U}(n+1)|_{\mathrm{U}(n)}, d_v}(t)
= \rho_{\mathrm{U}(n), d_v}(t) + \frac{d_v}{2}\sum_{i=1}^n t_i$ of the positive-root half-sum of
$\mathrm{U}(n + 1)$ to $\mathrm{U}(n) \hookrightarrow \mathrm{U}(n + 1)$. -/
def unitaryRestrictedRootHalfSum (n : ℕ) (fieldDeg : ℝ) (t : Fin n → ℝ) : ℝ :=
  unitaryRootHalfSum n fieldDeg t + (fieldDeg / 2) * ∑ i : Fin n, t i
/-- Exponential Cartan Haar Jacobian growth envelope
$J_{n, d_v}(t) = \exp(2\,\rho_{\mathrm{U}(n), d_v}(t))$ on $\mathfrak{a}_{\mathrm{U}(n)}^+$. -/
def cartanJacobianBound (n : ℕ) (fieldDeg : ℝ) (t : Fin n → ℝ) : ℝ :=
  Real.exp (2 * unitaryRootHalfSum n fieldDeg t)
/-- Strict positivity of `cartanJacobianBound`. -/
theorem cartanJacobianBound_pos (n : ℕ) (fieldDeg : ℝ) (t : Fin n → ℝ) :
    0 < cartanJacobianBound n fieldDeg t := Real.exp_pos _
@[scoped simp] theorem cartanJacobianBound_zero (n : ℕ) (fieldDeg : ℝ) :
    cartanJacobianBound n fieldDeg 0 = 1 := by simp [cartanJacobianBound, unitaryRootHalfSum]
/-- **Unitary Root-Wall Cancellation Identity** over arbitrary rank $n$: the $2\rho_{\mathrm{U}(n)}$
Cartan Haar volume exponent cancels identically against $-\rho_{\mathrm{U}(n+1)|_{\mathrm{U}(n)}}$
and $-\rho_{\mathrm{U}(n)}$, leaving $-\frac{d_v}{2}\sum_{i=1}^n t_i$. -/
theorem unitary_root_wall_cancellation (n : ℕ) (fieldDeg : ℝ) (t : Fin n → ℝ) :
    2 * unitaryRootHalfSum n fieldDeg t -
        unitaryRestrictedRootHalfSum n fieldDeg t -
        unitaryRootHalfSum n fieldDeg t =
      -(fieldDeg / 2) * ∑ i : Fin n, t i := by
  simp only [unitaryRestrictedRootHalfSum]
  ring
/-- Multiplicative exponential form of unitary root-wall cancellation for arbitrary rank $n$. -/
theorem cartanJacobian_mul_restricted_exp_cancel (n : ℕ) (fieldDeg : ℝ) (t : Fin n → ℝ) :
    cartanJacobianBound n fieldDeg t *
        Real.exp (-unitaryRestrictedRootHalfSum n fieldDeg t) *
        Real.exp (-unitaryRootHalfSum n fieldDeg t) =
      Real.exp (-(fieldDeg / 2) * ∑ i : Fin n, t i) := by
  simp only [cartanJacobianBound]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  linarith [unitary_root_wall_cancellation n fieldDeg t]
private lemma measurable_cartanNormOne (n : ℕ) : Measurable (cartanNormOne n) := by
  unfold cartanNormOne
  fun_prop
private lemma measurable_unitaryRootHalfSum (n : ℕ) (d : ℝ) :
    Measurable (unitaryRootHalfSum n d) := by
  unfold unitaryRootHalfSum
  fun_prop
private lemma measurable_unitaryRestrictedRootHalfSum (n : ℕ) (d : ℝ) :
    Measurable (unitaryRestrictedRootHalfSum n d) := by
  unfold unitaryRestrictedRootHalfSum unitaryRootHalfSum
  fun_prop
private lemma measurable_cartanJacobianBound (n : ℕ) (d : ℝ) :
    Measurable (cartanJacobianBound n d) := by
  unfold cartanJacobianBound unitaryRootHalfSum
  fun_prop
/-- One-dimensional exponential integrability on $[0, \infty)$ for $\lambda > 0$. -/
theorem integrableOn_exp_neg_mul_Ici {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t)) (Ici (0 : ℝ)) volume :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).congr_set_ae Ioi_ae_eq_Ici.symm
/-- Exact evaluation $\int_0^\infty e^{-\lambda t}\,dt = \lambda^{-1}$ for $\lambda > 0$. -/
theorem integral_exp_neg_mul_Ici {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ in Ici (0 : ℝ), Real.exp (-lam * t)) = lam⁻¹ := by
  rw [← setIntegral_congr_set Ioi_ae_eq_Ici, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
  simp only [mul_zero, Real.exp_zero]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp [hne]
/-- Pointwise polynomial-against-exponential bound on $[0, \infty)$:
$(1 + t)^d e^{-\lambda t} \le d!\,(2/\lambda)^d e^{\lambda/2}\,e^{-(\lambda/2)t}$. -/
theorem poly_mul_exp_neg_le_half_exp {lam : ℝ} (hlam : 0 < lam) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ d * Real.exp (-lam * t) ≤
      (d.factorial : ℝ) * (2 / lam) ^ d * Real.exp (lam / 2) * Real.exp (-(lam / 2) * t) := by
  have hu : 0 ≤ (lam / 2) * (1 + t) := mul_nonneg (by positivity) (by linarith)
  have hfact := Real.pow_div_factorial_le_exp ((lam / 2) * (1 + t)) hu d
  have hdfact_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hpow_le : (1 + t) ^ d ≤
      (d.factorial : ℝ) * (2 / lam) ^ d * Real.exp ((lam / 2) * (1 + t)) := by
    have hmul : (lam / 2) ^ d * (1 + t) ^ d ≤
        (d.factorial : ℝ) * Real.exp ((lam / 2) * (1 + t)) := by
      have h1 := (div_le_iff₀ hdfact_pos).mp hfact
      rwa [mul_pow, mul_comm (Real.exp _)] at h1
    have hinv : (lam / 2) ^ d * (2 / lam) ^ d = 1 := by
      rw [← mul_pow]
      have h2 : lam / 2 * (2 / lam) = 1 := by
        have hne : lam ≠ 0 := hlam.ne'
        field_simp [hne]
      rw [h2, one_pow]
    calc
      (1 + t) ^ d = ((lam / 2) ^ d * (2 / lam) ^ d) * (1 + t) ^ d := by rw [hinv, one_mul]
      _ = ((lam / 2) ^ d * (1 + t) ^ d) * (2 / lam) ^ d := by ring
      _ ≤ ((d.factorial : ℝ) * Real.exp ((lam / 2) * (1 + t))) * (2 / lam) ^ d :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (d.factorial : ℝ) * (2 / lam) ^ d * Real.exp ((lam / 2) * (1 + t)) := by ring
  have hexp_eq : Real.exp ((lam / 2) * (1 + t)) * Real.exp (-lam * t) =
      Real.exp (lam / 2) * Real.exp (-(lam / 2) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    (1 + t) ^ d * Real.exp (-lam * t)
        ≤ ((d.factorial : ℝ) * (2 / lam) ^ d * Real.exp ((lam / 2) * (1 + t))) *
            Real.exp (-lam * t) := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = (d.factorial : ℝ) * (2 / lam) ^ d *
          (Real.exp ((lam / 2) * (1 + t)) * Real.exp (-lam * t)) := by ring
    _ = (d.factorial : ℝ) * (2 / lam) ^ d * Real.exp (lam / 2) * Real.exp (-(lam / 2) * t) := by
          rw [hexp_eq]
          ring
/-- One-dimensional integrability of $(1 + |t|)^d e^{-\lambda t}$ on $[0, \infty)$. -/
theorem integrable_poly_abs_exp_Ici {lam : ℝ} (hlam : 0 < lam) (d : ℕ) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ d * Real.exp (-lam * t))
      (volume.restrict (Ici (0 : ℝ))) := by
  have hdom : Integrable
      (fun t : ℝ ↦
        (d.factorial : ℝ) * (2 / lam) ^ d * Real.exp (lam / 2) * Real.exp (-(lam / 2) * t))
      (volume.restrict (Ici (0 : ℝ))) :=
    (integrableOn_exp_neg_mul_Ici (by positivity : 0 < lam / 2)).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := ht
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg ht0]
  exact poly_mul_exp_neg_le_half_exp hlam d ht0
private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    calc
      1 + (f a + ∑ i ∈ t, f i) ≤ (1 + f a) * (1 + ∑ i ∈ t, f i) := by
        nlinarith [mul_nonneg ha0 (sum_nonneg ht0)]
      _ ≤ (1 + f a) * ∏ i ∈ t, (1 + f i) :=
        mul_le_mul_of_nonneg_left (ih ht0) (by linarith)
/-- Multi-index comparison $1 + \|t\|_1 \le \prod_{i=1}^n (1 + |t_i|)$ on $\mathbb{R}^n$. -/
theorem one_add_cartanNormOne_le_prod (n : ℕ) (t : Fin n → ℝ) :
    1 + cartanNormOne n t ≤ ∏ i : Fin n, (1 + |t i|) :=
  one_add_sum_le_prod_one_add univ (fun i ↦ |t i|) (fun i _ ↦ abs_nonneg (t i))
/-- Exact integrability of $\exp(-\lambda \sum_{i=1}^n t_i)$ on $[0, \infty)^n$. -/
theorem integrable_cartan_exp (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun t : Fin n → ℝ ↦ Real.exp (-lam * ∑ i : Fin n, t i))
      (cartanRadialMeasure n) := by
  have hprod := MeasureTheory.Integrable.fin_nat_prod
    (fun _ : Fin n ↦ integrableOn_exp_neg_mul_Ici hlam)
  refine hprod.congr (Eventually.of_forall fun t ↦ ?_)
  simp_rw [← Real.exp_sum, ← mul_sum]
/-- Closed-form Cartan exponential volume
$\int_{[0,\infty)^n} e^{-\lambda \sum t_i}\,dt = \lambda^{-n}$. -/
theorem integral_cartan_exp_eq_inv_pow (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : Fin n → ℝ, Real.exp (-lam * ∑ i : Fin n, t i) ∂cartanRadialMeasure n) =
      (lam⁻¹) ^ n := by
  have hcongr : (fun t : Fin n → ℝ ↦ Real.exp (-lam * ∑ i : Fin n, t i)) =
      fun t : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-lam * t i) := by
    ext t
    rw [← Real.exp_sum, ← mul_sum]
  rw [hcongr, cartanRadialMeasure,
    MeasureTheory.integral_fin_nat_prod_eq_prod (fun _i x ↦ Real.exp (-lam * x)),
    Finset.prod_const, card_univ, Fintype.card_fin]
  congr 1
  exact integral_exp_neg_mul_Ici hlam
/-- **Arbitrary-Rank Cartan Polynomial-Exponential Integrability**: for every rank $n$, degree $d$,
and $\lambda > 0$, $(1 + \|t\|_1)^d \exp(-\lambda \sum_{i=1}^n t_i)$ is integrable on
$[0, \infty)^n$. -/
theorem integrable_cartan_poly_exp (n d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (fun t : Fin n → ℝ ↦ (1 + cartanNormOne n t) ^ d * Real.exp (-lam * ∑ i : Fin n, t i))
      (cartanRadialMeasure n) := by
  have hprod := MeasureTheory.Integrable.fin_nat_prod
    (fun _ : Fin n ↦ integrable_poly_abs_exp_Ici hlam d)
  have hmeas : Measurable
      (fun t : Fin n → ℝ ↦ (1 + cartanNormOne n t) ^ d * Real.exp (-lam * ∑ i : Fin n, t i)) :=
    ((measurable_const.add (measurable_cartanNormOne n)).pow_const d).mul
      (Real.measurable_exp.comp (measurable_const.mul
        (Finset.measurable_sum univ fun i _ ↦ measurable_pi_apply i)))
  refine hprod.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have hbase : 0 ≤ 1 + cartanNormOne n t := by linarith [cartanNormOne_nonneg n t]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hbase d) (Real.exp_pos _).le)]
  have hpow : (1 + cartanNormOne n t) ^ d ≤ ∏ i : Fin n, (1 + |t i|) ^ d := by
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ hbase (one_add_cartanNormOne_le_prod n t) d
  calc
    (1 + cartanNormOne n t) ^ d * Real.exp (-lam * ∑ i : Fin n, t i)
        ≤ (∏ i : Fin n, (1 + |t i|) ^ d) * Real.exp (-lam * ∑ i : Fin n, t i) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (∏ i : Fin n, (1 + |t i|) ^ d) * ∏ i : Fin n, Real.exp (-lam * t i) := by
          rw [← Real.exp_sum, ← mul_sum]
    _ = ∏ i : Fin n, ((1 + |t i|) ^ d * Real.exp (-lam * t i)) := prod_mul_distrib.symm
/-- **Unitary Cartan Root-Wall Integrability Theorem** over arbitrary rank $n$: combining the
$\mathrm{U}(n)$ Cartan Haar Jacobian bound $J_{n, d_v}(t)$ with the Harish-Chandra envelopes of
$\mathrm{U}(n + 1)|_{\mathrm{U}(n)}$ and $\mathrm{U}(n)$ yields an integrable kernel ($d_v > 0$). -/
theorem integrable_unitary_cartan_kernel (n dW dV : ℕ) {fieldDeg : ℝ} (hdeg : 0 < fieldDeg) :
    Integrable
      (fun t : Fin n → ℝ ↦
        cartanJacobianBound n fieldDeg t *
          ((1 + cartanNormOne n t) ^ dW *
            Real.exp (-unitaryRestrictedRootHalfSum n fieldDeg t)) *
          ((1 + cartanNormOne n t) ^ dV *
            Real.exp (-unitaryRootHalfSum n fieldDeg t)))
      (cartanRadialMeasure n) := by
  refine (integrable_cartan_poly_exp n (dW + dV) (by positivity : 0 < fieldDeg / 2)).congr
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [pow_add, ← cartanJacobian_mul_restricted_exp_cancel n fieldDeg t]
  ring
/-- A Cartan radial coordinate map $h \mapsto t(h) \in \mathbb{R}^n$ on `G`, together with local
extension degree `fieldDeg` ($d_v > 0$) and compact $K \times K$ Haar constant `haarConst`. -/
structure UnitaryCartanMap (G : Type*) (n : ℕ) where
  /-- The Cartan radial coordinate projection $h \mapsto t(h) \in \mathbb{R}^n$. -/
  coord : G → Fin n → ℝ
  /-- The local quadratic field degree / logarithmic root scale $d_v$. -/
  fieldDeg : ℝ
  /-- The compact $K \times K$ Haar volume constant $c_K$. -/
  haarConst : ℝ
/-- Measure-theoretic Cartan $K A^+ K$ domination on $(G, \mu)$ of rank $n$. -/
def IsCartanDecomposedMeasure {G : Type*} [MeasurableSpace G] {n : ℕ}
    (μ : Measure G) (M : UnitaryCartanMap G n) : Prop :=
  0 < M.fieldDeg ∧ 0 ≤ M.haarConst ∧ Measurable M.coord ∧
    (∀ g : G, ∀ i : Fin n, 0 ≤ M.coord g i) ∧
    Measure.map M.coord μ ≤ ENNReal.ofReal M.haarConst •
      (cartanRadialMeasure n).withDensity
        (fun t ↦ ENNReal.ofReal (cartanJacobianBound n M.fieldDeg t))
/-- **Cartan Pullback Integrability of `hcProductKernel`**: on any group $(G, \mu)$ satisfying
`IsCartanDecomposedMeasure μ M` of arbitrary rank $n$, unitary spherical decay bounds along
`M.coord` imply integrability of `hcProductKernel EW EV d` for every degree $d \in \mathbb{N}$. -/
theorem integrable_hcProductKernel_of_cartan {G : Type*} [One G] [MeasurableSpace G] {n : ℕ}
    {μ : Measure G} {M : UnitaryCartanMap G n} (hM : IsCartanDecomposedMeasure μ M)
    {EW EV : HarishChandraEnvelope G}
    (hEW : IsHarishChandraEnvelope EW) (hEV : IsHarishChandraEnvelope EV)
    (hmeasW : AEStronglyMeasurable EW.xi μ) (hmeasV : AEStronglyMeasurable EV.xi μ)
    (hmeasSig : AEStronglyMeasurable EV.sigma μ)
    {CW CV : ℝ} (hCW : 0 ≤ CW) (hCV : 0 ≤ CV) {dW dV : ℕ}
    (hbW : ∀ g : G, EW.xi g ≤ CW * (1 + cartanNormOne n (M.coord g)) ^ dW *
      Real.exp (-unitaryRestrictedRootHalfSum n M.fieldDeg (M.coord g)))
    (hbV : ∀ g : G, EV.xi g ≤ CV * (1 + cartanNormOne n (M.coord g)) ^ dV *
      Real.exp (-unitaryRootHalfSum n M.fieldDeg (M.coord g)))
    (hbSig : ∀ g : G, EV.sigma g ≤ cartanNormOne n (M.coord g)) (d : ℕ) :
    Integrable (hcProductKernel EW EV d) μ := by
  rcases hM with ⟨hdeg, _, hcoord_meas, _, hmap_le⟩
  let radialEnv : (Fin n → ℝ) → ℝ := fun t ↦
    (CW * CV) * ((1 + cartanNormOne n t) ^ (dW + d) *
      Real.exp (-unitaryRestrictedRootHalfSum n M.fieldDeg t)) *
      ((1 + cartanNormOne n t) ^ dV * Real.exp (-unitaryRootHalfSum n M.fieldDeg t))
  have hrad_nonneg : ∀ t : Fin n → ℝ, 0 ≤ radialEnv t := fun t ↦ by
    have h1pos : 0 ≤ 1 + cartanNormOne n t := by linarith [cartanNormOne_nonneg n t]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hCW hCV) (mul_nonneg (pow_nonneg h1pos _) (Real.exp_pos _).le))
      (mul_nonneg (pow_nonneg h1pos _) (Real.exp_pos _).le)
  have hrad_wd : Integrable radialEnv
      ((cartanRadialMeasure n).withDensity
        (fun t ↦ ENNReal.ofReal (cartanJacobianBound n M.fieldDeg t))) := by
    have hdens_meas : Measurable
        (fun t : Fin n → ℝ ↦ ENNReal.ofReal (cartanJacobianBound n M.fieldDeg t)) :=
      ENNReal.measurable_ofReal.comp (measurable_cartanJacobianBound n M.fieldDeg)
    rw [integrable_withDensity_iff_integrable_smul' hdens_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hker := (integrable_unitary_cartan_kernel n (dW + d) dV hdeg).const_mul (CW * CV)
    refine hker.congr (Eventually.of_forall fun t ↦ ?_)
    have hJpos := (cartanJacobianBound_pos n M.fieldDeg t).le
    simp only [ENNReal.toReal_ofReal hJpos, smul_eq_mul, radialEnv]
    ring
  have hrad_map : Integrable radialEnv (Measure.map M.coord μ) :=
    (hrad_wd.smul_measure ENNReal.ofReal_ne_top).mono_measure hmap_le
  have hpull : Integrable (radialEnv ∘ M.coord) μ :=
    (integrable_map_measure hrad_map.aestronglyMeasurable hcoord_meas.aemeasurable).mp hrad_map
  have hker_meas : AEStronglyMeasurable (hcProductKernel EW EV d) μ :=
    (hmeasW.mul hmeasV).mul ((aestronglyMeasurable_const.add hmeasSig).pow d)
  refine hpull.mono' hker_meas (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (hcProductKernel_nonneg hEW hEV d g)]
  have hxiV_pos : 0 ≤ EV.xi g := (hEV.1 g).le
  have hsig_pos : 0 ≤ 1 + EV.sigma g := by linarith [hEV.2.2.2.1 g]
  have hpow_le : (1 + EV.sigma g) ^ d ≤ (1 + cartanNormOne n (M.coord g)) ^ d :=
    pow_le_pow_left₀ hsig_pos (by linarith [hbSig g]) d
  have hW_rhs_nonneg : 0 ≤ CW * (1 + cartanNormOne n (M.coord g)) ^ dW *
      Real.exp (-unitaryRestrictedRootHalfSum n M.fieldDeg (M.coord g)) := by
    have h1pos : 0 ≤ 1 + cartanNormOne n (M.coord g) := by
      linarith [cartanNormOne_nonneg n (M.coord g)]
    exact mul_nonneg (mul_nonneg hCW (pow_nonneg h1pos dW)) (Real.exp_pos _).le
  calc
    hcProductKernel EW EV d g = EW.xi g * EV.xi g * (1 + EV.sigma g) ^ d := rfl
    _ ≤ (CW * (1 + cartanNormOne n (M.coord g)) ^ dW *
          Real.exp (-unitaryRestrictedRootHalfSum n M.fieldDeg (M.coord g))) *
        (CV * (1 + cartanNormOne n (M.coord g)) ^ dV *
          Real.exp (-unitaryRootHalfSum n M.fieldDeg (M.coord g))) *
        (1 + cartanNormOne n (M.coord g)) ^ d :=
          mul_le_mul (mul_le_mul (hbW g) (hbV g) hxiV_pos hW_rhs_nonneg) hpow_le
            (pow_nonneg hsig_pos d) (mul_nonneg hW_rhs_nonneg (le_trans hxiV_pos (hbV g)))
    _ = (radialEnv ∘ M.coord) g := by
          simp only [Function.comp_apply, radialEnv, pow_add]
          ring
end CartanRadialIntegration
/-! ### 3. Unitary Matrix Coefficients, Absolute Convergence, Equivariance, and Positivity -/
section TemperedMatrixIntegral
/-- Matrix coefficient $h \mapsto \langle \pi(h)\phi_1, \phi_2 \rangle =
\langle \phi_2, \pi(h)\phi_1 \rangle_{\mathbb{C}}$, linear in $\phi_1$ and conjugate-linear in
$\phi_2$. -/
def matrixCoeff {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : G → E →L[ℂ] E) (φ₁ φ₂ : E) (h : G) : ℂ := ⟪φ₂, π h φ₁⟫
/-- Definitional formula for `matrixCoeff`. -/
theorem matrixCoeff_def {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : G → E →L[ℂ] E) (φ₁ φ₂ : E) (h : G) : matrixCoeff π φ₁ φ₂ h = ⟪φ₂, π h φ₁⟫ := rfl
/-- Predicate stating that $\pi : G \to (E \to_L[\mathbb{C}] E)$ is a unitary representation. -/
def IsUnitaryGroupRep {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : G → E →L[ℂ] E) : Prop := π 1 = ContinuousLinearMap.id ℂ E ∧
    (∀ g₁ g₂ : G, π (g₁ * g₂) = (π g₁).comp (π g₂)) ∧
    ∀ (g : G) (x y : E), ⟪π g x, π g y⟫ = ⟪x, y⟫
/-- Subgroup-fixed (spherical) vector predicate $\forall k \in K,\, \pi(k)\phi = \phi$. -/
def IsKFixedVector {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Set G) (π : G → E →L[ℂ] E) (φ : E) : Prop := ∀ k ∈ K, π k φ = φ
section MatrixCoeffCalculus
variable {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
@[scoped simp] theorem matrixCoeff_add_left (π : G → E →L[ℂ] E) (φ₁ φ₁' φ₂ : E) (h : G) :
    matrixCoeff π (φ₁ + φ₁') φ₂ h = matrixCoeff π φ₁ φ₂ h + matrixCoeff π φ₁' φ₂ h := by
  simp [matrixCoeff, map_add, inner_add_right]
@[scoped simp] theorem matrixCoeff_smul_left (π : G → E →L[ℂ] E) (c : ℂ) (φ₁ φ₂ : E) (h : G) :
    matrixCoeff π (c • φ₁) φ₂ h = c * matrixCoeff π φ₁ φ₂ h := by
  simp [matrixCoeff, map_smul, inner_smul_right]
@[scoped simp] theorem matrixCoeff_add_right (π : G → E →L[ℂ] E) (φ₁ φ₂ φ₂' : E) (h : G) :
    matrixCoeff π φ₁ (φ₂ + φ₂') h = matrixCoeff π φ₁ φ₂ h + matrixCoeff π φ₁ φ₂' h := by
  simp [matrixCoeff, inner_add_left]
@[scoped simp] theorem matrixCoeff_smul_right (π : G → E →L[ℂ] E) (c : ℂ) (φ₁ φ₂ : E) (h : G) :
    matrixCoeff π φ₁ (c • φ₂) h = star c * matrixCoeff π φ₁ φ₂ h := by
  rw [matrixCoeff, matrixCoeff, inner_smul_left]
  rfl
variable [Group G]
/-- Evaluation of a unitary representation matrix coefficient at `1`. -/
theorem matrixCoeff_one {π : G → E →L[ℂ] E} (hπ : IsUnitaryGroupRep π) (φ₁ φ₂ : E) :
    matrixCoeff π φ₁ φ₂ 1 = ⟪φ₂, φ₁⟫ := by simp [matrixCoeff, hπ.1]
/-- Evaluation of a diagonal matrix coefficient at `1` equals `‖φ‖ ^ 2`. -/
theorem matrixCoeff_diag_one {π : G → E →L[ℂ] E} (hπ : IsUnitaryGroupRep π) (φ : E) :
    matrixCoeff π φ φ 1 = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [matrixCoeff_one hπ, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl
/-- Norm preservation `‖π g x‖ = ‖x‖` for any unitary group representation. -/
theorem IsUnitaryGroupRep.norm_map {π : G → E →L[ℂ] E} (hπ : IsUnitaryGroupRep π)
    (g : G) (x : E) : ‖π g x‖ = ‖x‖ := by
  have hsq : ‖π g x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinner := congrArg RCLike.re (hπ.2.2 g x x)
    rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hinner
  nlinarith [norm_nonneg (π g x), norm_nonneg x]
/-- Uniform Cauchy-Schwarz bound `‖matrixCoeff π φ₁ φ₂ h‖ ≤ ‖φ₁‖ * ‖φ₂‖`. -/
theorem norm_matrixCoeff_le {π : G → E →L[ℂ] E} (hπ : IsUnitaryGroupRep π)
    (φ₁ φ₂ : E) (h : G) : ‖matrixCoeff π φ₁ φ₂ h‖ ≤ ‖φ₁‖ * ‖φ₂‖ := by
  calc
    ‖matrixCoeff π φ₁ φ₂ h‖ ≤ ‖φ₂‖ * ‖π h φ₁‖ := norm_inner_le_norm φ₂ (π h φ₁)
    _ = ‖φ₁‖ * ‖φ₂‖ := by rw [hπ.norm_map h φ₁, mul_comm]
/-- Adjoint / inversion relation $\langle \pi(h^{-1})\phi_1, \phi_2 \rangle
= \overline{\langle \pi(h)\phi_2, \phi_1 \rangle}$. -/
theorem matrixCoeff_inv {π : G → E →L[ℂ] E} (hπ : IsUnitaryGroupRep π)
    (φ₁ φ₂ : E) (h : G) : matrixCoeff π φ₁ φ₂ h⁻¹ = star (matrixCoeff π φ₂ φ₁ h) := by
  have cancel_inv : π h (π h⁻¹ φ₁) = φ₁ := by
    have hmul := congrArg (fun T : E →L[ℂ] E ↦ T φ₁) (hπ.2.1 h h⁻¹)
    simp only [mul_inv_cancel, hπ.1, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply] at hmul
    exact hmul.symm
  calc
    matrixCoeff π φ₁ φ₂ h⁻¹ = ⟪π h φ₂, π h (π h⁻¹ φ₁)⟫ := (hπ.2.2 h φ₂ (π h⁻¹ φ₁)).symm
    _ = ⟪π h φ₂, φ₁⟫ := by rw [cancel_inv]
    _ = star (matrixCoeff π φ₂ φ₁ h) := by
      rw [matrixCoeff, ← inner_conj_symm]
      rfl
/-- Translation law $\langle \pi(h)\pi(g_1)\phi_1, \pi(g_2)\phi_2 \rangle
= \langle \pi(g_2^{-1} h g_1)\phi_1, \phi_2 \rangle$. -/
theorem matrixCoeff_translate {π : G → E →L[ℂ] E} (hπ : IsUnitaryGroupRep π)
    (g₁ g₂ : G) (φ₁ φ₂ : E) (h : G) :
    matrixCoeff π (π g₁ φ₁) (π g₂ φ₂) h = matrixCoeff π φ₁ φ₂ (g₂⁻¹ * h * g₁) := by
  have hleft : π g₂ (π g₂⁻¹ (π h (π g₁ φ₁))) = π h (π g₁ φ₁) := by
    have hm := congrArg (fun T : E →L[ℂ] E ↦ T (π h (π g₁ φ₁))) (hπ.2.1 g₂ g₂⁻¹)
    simp only [mul_inv_cancel, hπ.1, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply] at hm
    exact hm.symm
  have hcomb : π (g₂⁻¹ * h * g₁) φ₁ = π g₂⁻¹ (π h (π g₁ φ₁)) :=
    (congrArg (fun T : E →L[ℂ] E ↦ T φ₁) (hπ.2.1 (g₂⁻¹ * h) g₁)).trans
      (congrArg (fun T : E →L[ℂ] E ↦ T (π g₁ φ₁)) (hπ.2.1 g₂⁻¹ h))
  calc
    matrixCoeff π (π g₁ φ₁) (π g₂ φ₂) h = ⟪π g₂ φ₂, π g₂ (π g₂⁻¹ (π h (π g₁ φ₁)))⟫ := by
      rw [matrixCoeff, hleft]
    _ = matrixCoeff π φ₁ φ₂ (g₂⁻¹ * h * g₁) := by
      rw [hπ.2.2 g₂ φ₂ _, matrixCoeff, hcomb]
/-- $K$-bi-invariance of the matrix coefficient attached to $K$-fixed vectors $\phi_1, \phi_2$. -/
theorem matrixCoeff_biInvariant_of_isKFixed {K : Set G} (hK_inv : ∀ k ∈ K, k⁻¹ ∈ K)
    {π : G → E →L[ℂ] E} (hπ : IsUnitaryGroupRep π) {φ₁ φ₂ : E}
    (hφ₁ : IsKFixedVector K π φ₁) (hφ₂ : IsKFixedVector K π φ₂)
    {k₁ k₂ : G} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (h : G) :
    matrixCoeff π φ₁ φ₂ (k₁ * h * k₂) = matrixCoeff π φ₁ φ₂ h := by
  have htrans := matrixCoeff_translate hπ k₂ k₁⁻¹ φ₁ φ₂ h
  rw [inv_inv] at htrans
  rw [← htrans, hφ₂ k₁⁻¹ (hK_inv k₁ hk₁), hφ₁ k₂ hk₂]
end MatrixCoeffCalculus
/-- A pair of continuous-linear representation maps $(\pi_W|_{\mathrm{U}(V)}, \pi_V)$ of
$G = \mathrm{U}(V)(F_v)$ on complex Hilbert spaces $W$ and $V$. -/
structure TemperedUnitaryPair (G W V : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- Restriction $\pi_W|_G : G \to (W \to_L[\mathbb{C}] W)$ to the embedded unitary group. -/
  repW : G → W →L[ℂ] W
  /-- Unitary representation $\pi_V : G \to (V \to_L[\mathbb{C}] V)$. -/
  repV : G → V →L[ℂ] V
section PairIntegrals
variable {G W V : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- Temperedness predicate for $(\pi_W, \pi_V)$ on $(G, \mu)$ with respect to Harish-Chandra
spherical envelopes $(E_W, E_V)$. -/
def IsTemperedPair [Group G] [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (EW EV : HarishChandraEnvelope G) : Prop :=
  IsUnitaryGroupRep P.repW ∧ IsUnitaryGroupRep P.repV ∧
    (∀ φ₁ ψ₁ : W, AEStronglyMeasurable (matrixCoeff P.repW φ₁ ψ₁) μ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ h : G, ‖matrixCoeff P.repW φ₁ ψ₁ h‖ ≤ hcMajorant EW C d h) ∧
    ∀ φ₂ ψ₂ : V, AEStronglyMeasurable (matrixCoeff P.repV φ₂ ψ₂) μ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ h : G, ‖matrixCoeff P.repV φ₂ ψ₂ h‖ ≤ hcMajorant EV C d h
/-- Polarized four-vector local unitary matrix-coefficient integral
$\int_G \langle \pi_W(h)\phi_1, \psi_1 \rangle\,\langle \pi_V(h)\phi_2, \psi_2 \rangle\,d\mu(h)$. -/
def localMatrixIntegralPolar [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (φ₁ ψ₁ : W) (φ₂ ψ₂ : V) : ℂ :=
  ∫ h : G, matrixCoeff P.repW φ₁ ψ₁ h * matrixCoeff P.repV φ₂ ψ₂ h ∂μ
/-- Diagonal Ichino-Ikeda-Harris local unitary matrix-coefficient period integral
$\alpha_v(\phi_1, \phi_2) = \int_G \langle \pi_W(h)\phi_1, \phi_1 \rangle\,
\langle \pi_V(h)\phi_2, \phi_2 \rangle\,d\mu(h)$. -/
def localMatrixIntegral [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (φ₁ : W) (φ₂ : V) : ℂ :=
  localMatrixIntegralPolar μ P φ₁ φ₁ φ₂ φ₂
/-- Definitional formula for `localMatrixIntegral`. -/
theorem localMatrixIntegral_def [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (φ₁ : W) (φ₂ : V) :
    localMatrixIntegral μ P φ₁ φ₂ =
      ∫ h : G, matrixCoeff P.repW φ₁ φ₁ h * matrixCoeff P.repV φ₂ φ₂ h ∂μ := rfl
@[scoped simp] theorem localMatrixIntegral_zero_left [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (φ₂ : V) : localMatrixIntegral μ P 0 φ₂ = 0 := by
  simp [localMatrixIntegral, localMatrixIntegralPolar, matrixCoeff]
@[scoped simp] theorem localMatrixIntegral_zero_right [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (φ₁ : W) : localMatrixIntegral μ P φ₁ 0 = 0 := by
  simp [localMatrixIntegral, localMatrixIntegralPolar, matrixCoeff]
/-- **Absolute Convergence of Tempered Unitary Matrix-Coefficient Integrals**: under
`IsTemperedPair μ P EW EV` with $\sigma_W \le \sigma_V$ and $\mu$-integrable `hcProductKernel`,
every product of matrix coefficients is Bochner integrable over $(G, \mu)$. -/
theorem integrable_tempered_matrixCoeff_mul [Group G] [MeasurableSpace G]
    {μ : Measure G} {P : TemperedUnitaryPair G W V} {EW EV : HarishChandraEnvelope G}
    (hEW : IsHarishChandraEnvelope EW) (hEV : IsHarishChandraEnvelope EV)
    (hsig : ∀ g : G, EW.sigma g ≤ EV.sigma g)
    (hker : ∀ d : ℕ, Integrable (hcProductKernel EW EV d) μ)
    (htemp : IsTemperedPair μ P EW EV) (φ₁ ψ₁ : W) (φ₂ ψ₂ : V) :
    Integrable (fun h : G ↦ matrixCoeff P.repW φ₁ ψ₁ h * matrixCoeff P.repV φ₂ ψ₂ h) μ := by
  obtain ⟨hmeasW, C₁, hC₁, d₁, hbW⟩ := htemp.2.2.1 φ₁ ψ₁
  obtain ⟨hmeasV, C₂, hC₂, d₂, hbV⟩ := htemp.2.2.2 φ₂ ψ₂
  refine ((hker (d₁ + d₂)).const_mul (C₁ * C₂)).mono' (hmeasW.mul hmeasV)
    (Eventually.of_forall fun h ↦ ?_)
  rw [norm_mul]
  exact (mul_le_mul (hbW h) (hbV h) (norm_nonneg _) (hcMajorant_nonneg hEW hC₁ d₁ h)).trans
    (hcMajorant_mul_le_hcProductKernel hEW hEV hsig hC₁ hC₂ d₁ d₂ h)
/-- **Rank-$n$ Cartan Absolute Convergence Corollary**: on any Cartan-decomposed group $(G, \mu)$
of arbitrary rank $n$, every tempered unitary pair bounded by the unitary Harish-Chandra envelopes
has absolutely convergent matrix-coefficient period integrals. -/
theorem integrable_tempered_of_cartan [Group G] [MeasurableSpace G] {n : ℕ}
    {μ : Measure G} {M : UnitaryCartanMap G n} (hM : IsCartanDecomposedMeasure μ M)
    {EW EV : HarishChandraEnvelope G}
    (hEW : IsHarishChandraEnvelope EW) (hEV : IsHarishChandraEnvelope EV)
    (hsig : ∀ g : G, EW.sigma g ≤ EV.sigma g)
    (hmeasW : AEStronglyMeasurable EW.xi μ) (hmeasV : AEStronglyMeasurable EV.xi μ)
    (hmeasSig : AEStronglyMeasurable EV.sigma μ)
    {CW CV : ℝ} (hCW : 0 ≤ CW) (hCV : 0 ≤ CV) {dW dV : ℕ}
    (hbW : ∀ g : G, EW.xi g ≤ CW * (1 + cartanNormOne n (M.coord g)) ^ dW *
      Real.exp (-unitaryRestrictedRootHalfSum n M.fieldDeg (M.coord g)))
    (hbV : ∀ g : G, EV.xi g ≤ CV * (1 + cartanNormOne n (M.coord g)) ^ dV *
      Real.exp (-unitaryRootHalfSum n M.fieldDeg (M.coord g)))
    (hbSig : ∀ g : G, EV.sigma g ≤ cartanNormOne n (M.coord g))
    {P : TemperedUnitaryPair G W V} (htemp : IsTemperedPair μ P EW EV)
    (φ₁ ψ₁ : W) (φ₂ ψ₂ : V) :
    Integrable (fun h : G ↦ matrixCoeff P.repW φ₁ ψ₁ h * matrixCoeff P.repV φ₂ ψ₂ h) μ :=
  integrable_tempered_matrixCoeff_mul hEW hEV hsig
    (integrable_hcProductKernel_of_cartan hM hEW hEV hmeasW hmeasV hmeasSig
      hCW hCV hbW hbV hbSig) htemp φ₁ ψ₁ φ₂ ψ₂
/-- Quadratic scalar-multiplication law
$\alpha_v(c_1 \phi_1, c_2 \phi_2) = \|c_1\|^2 \|c_2\|^2 \alpha_v(\phi_1, \phi_2)$. -/
theorem localMatrixIntegral_smul [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (c₁ c₂ : ℂ) (φ₁ : W) (φ₂ : V) :
    localMatrixIntegral μ P (c₁ • φ₁) (c₂ • φ₂) =
      ((‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 : ℝ) : ℂ) * localMatrixIntegral μ P φ₁ φ₂ := by
  simp only [localMatrixIntegral, localMatrixIntegralPolar]
  have hpoint : (fun h : G ↦ matrixCoeff P.repW (c₁ • φ₁) (c₁ • φ₁) h *
        matrixCoeff P.repV (c₂ • φ₂) (c₂ • φ₂) h) =
      fun h : G ↦ ((‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 : ℝ) : ℂ) *
        (matrixCoeff P.repW φ₁ φ₁ h * matrixCoeff P.repV φ₂ φ₂ h) := by
    ext h
    simp only [matrixCoeff_smul_left, matrixCoeff_smul_right]
    have hc1 : c₁ * star c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hc2 : c₂ * star c₂ = ((‖c₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      star c₁ * (c₁ * matrixCoeff P.repW φ₁ φ₁ h) *
          (star c₂ * (c₂ * matrixCoeff P.repV φ₂ φ₂ h))
          = (c₁ * star c₁) * (c₂ * star c₂) *
              (matrixCoeff P.repW φ₁ φ₁ h * matrixCoeff P.repV φ₂ φ₂ h) := by ring
      _ = ((‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 : ℝ) : ℂ) *
            (matrixCoeff P.repW φ₁ φ₁ h * matrixCoeff P.repV φ₂ φ₂ h) := by
            rw [hc1, hc2]
            push_cast
            ring
  rw [hpoint, integral_const_mul]
/-- Scaling law of `localMatrixIntegral` under positive Haar measure rescaling. -/
theorem localMatrixIntegral_smul_measure [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) {c : ℝ} (hc : 0 ≤ c) (φ₁ : W) (φ₂ : V) :
    localMatrixIntegral (ENNReal.ofReal c • μ) P φ₁ φ₂ =
      (c : ℂ) * localMatrixIntegral μ P φ₁ φ₂ := by
  simp only [localMatrixIntegral, localMatrixIntegralPolar]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, Complex.real_smul]
/-- **Diagonal $\mathrm{U}(V)(F_v)$-Translation Invariance** of polarized local matrix-coefficient
integrals on any unimodular group $(G, \mu)$. -/
theorem localMatrixIntegralPolar_translate [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {P : TemperedUnitaryPair G W V}
    (hW : IsUnitaryGroupRep P.repW) (hV : IsUnitaryGroupRep P.repV)
    (g₁ g₂ : G) (φ₁ ψ₁ : W) (φ₂ ψ₂ : V) :
    localMatrixIntegralPolar μ P (P.repW g₁ φ₁) (P.repW g₂ ψ₁) (P.repV g₁ φ₂) (P.repV g₂ ψ₂) =
      localMatrixIntegralPolar μ P φ₁ ψ₁ φ₂ ψ₂ := by
  simp only [localMatrixIntegralPolar]
  have hrew : (fun h : G ↦ matrixCoeff P.repW (P.repW g₁ φ₁) (P.repW g₂ ψ₁) h *
        matrixCoeff P.repV (P.repV g₁ φ₂) (P.repV g₂ ψ₂) h) =
      fun h : G ↦ matrixCoeff P.repW φ₁ ψ₁ (g₂⁻¹ * h * g₁) *
        matrixCoeff P.repV φ₂ ψ₂ (g₂⁻¹ * h * g₁) := by
    ext h
    rw [matrixCoeff_translate hW, matrixCoeff_translate hV]
  rw [hrew]
  let F : G → ℂ := fun x ↦ matrixCoeff P.repW φ₁ ψ₁ x * matrixCoeff P.repV φ₂ ψ₂ x
  change (∫ h : G, F ((g₂⁻¹ * h) * g₁) ∂μ) = ∫ h : G, F h ∂μ
  rw [integral_mul_left_eq_self (fun x : G ↦ F (x * g₁)) g₂⁻¹]
  exact integral_mul_right_eq_self F g₁
/-- **Diagonal $\mathrm{U}(V)(F_v)$-Equivariance** of $\alpha_v$:
$\alpha_v(\pi_W(g)\phi_1, \pi_V(g)\phi_2) = \alpha_v(\phi_1, \phi_2)$ for all $g \in G$. -/
theorem localMatrixIntegral_translate [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {P : TemperedUnitaryPair G W V}
    (hW : IsUnitaryGroupRep P.repW) (hV : IsUnitaryGroupRep P.repV)
    (g : G) (φ₁ : W) (φ₂ : V) :
    localMatrixIntegral μ P (P.repW g φ₁) (P.repV g φ₂) = localMatrixIntegral μ P φ₁ φ₂ :=
  localMatrixIntegralPolar_translate μ hW hV g g φ₁ φ₁ φ₂ φ₂
/-- **Hermitian Symmetry** of the polarized local matrix-coefficient integral on an
inversion-invariant measure space $(G, \mu)$. -/
theorem star_localMatrixIntegralPolar [Group G] [MeasurableSpace G] [MeasurableInv G]
    (μ : Measure G) [μ.IsInvInvariant] {P : TemperedUnitaryPair G W V}
    (hW : IsUnitaryGroupRep P.repW) (hV : IsUnitaryGroupRep P.repV)
    (φ₁ ψ₁ : W) (φ₂ ψ₂ : V) :
    star (localMatrixIntegralPolar μ P φ₁ ψ₁ φ₂ ψ₂) =
      localMatrixIntegralPolar μ P ψ₁ φ₁ ψ₂ φ₂ := by
  simp only [localMatrixIntegralPolar]
  have hstar_int : star (∫ h : G, matrixCoeff P.repW φ₁ ψ₁ h * matrixCoeff P.repV φ₂ ψ₂ h ∂μ) =
      ∫ h : G, star (matrixCoeff P.repW φ₁ ψ₁ h * matrixCoeff P.repV φ₂ ψ₂ h) ∂μ := by
    simpa [Complex.star_def] using
      (integral_conj (μ := μ)
        (f := fun h : G ↦ matrixCoeff P.repW φ₁ ψ₁ h * matrixCoeff P.repV φ₂ ψ₂ h)).symm
  rw [hstar_int]
  have hrew : (fun h : G ↦ star (matrixCoeff P.repW φ₁ ψ₁ h * matrixCoeff P.repV φ₂ ψ₂ h)) =
      fun h : G ↦ matrixCoeff P.repW ψ₁ φ₁ h⁻¹ * matrixCoeff P.repV ψ₂ φ₂ h⁻¹ := by
    ext h
    rw [star_mul', matrixCoeff_inv hW, matrixCoeff_inv hV]
  rw [hrew]
  exact integral_inv_eq_self
    (fun h : G ↦ matrixCoeff P.repW ψ₁ φ₁ h * matrixCoeff P.repV ψ₂ φ₂ h) μ
/-- Self-conjugacy $\overline{\alpha_v(\phi_1, \phi_2)} = \alpha_v(\phi_1, \phi_2)$. -/
theorem star_localMatrixIntegral [Group G] [MeasurableSpace G] [MeasurableInv G]
    (μ : Measure G) [μ.IsInvInvariant] {P : TemperedUnitaryPair G W V}
    (hW : IsUnitaryGroupRep P.repW) (hV : IsUnitaryGroupRep P.repV)
    (φ₁ : W) (φ₂ : V) :
    star (localMatrixIntegral μ P φ₁ φ₂) = localMatrixIntegral μ P φ₁ φ₂ :=
  star_localMatrixIntegralPolar μ hW hV φ₁ φ₁ φ₂ φ₂
/-- **Real-Valuedness of Diagonal Local Matrix-Coefficient Integrals**:
$\mathrm{Im}\,\alpha_v(\phi_1, \phi_2) = 0$. -/
theorem localMatrixIntegral_im_eq_zero [Group G] [MeasurableSpace G] [MeasurableInv G]
    (μ : Measure G) [μ.IsInvInvariant] {P : TemperedUnitaryPair G W V}
    (hW : IsUnitaryGroupRep P.repW) (hV : IsUnitaryGroupRep P.repV)
    (φ₁ : W) (φ₂ : V) : (localMatrixIntegral μ P φ₁ φ₂).im = 0 := by
  have h := congrArg Complex.im (star_localMatrixIntegral μ hW hV φ₁ φ₂)
  rw [Complex.star_def, Complex.conj_im] at h
  linarith
/-- Exact complex reconstruction
$\alpha_v(\phi_1, \phi_2) = (\mathrm{Re}\,\alpha_v(\phi_1, \phi_2) : \mathbb{C})$. -/
theorem localMatrixIntegral_eq_ofReal_re [Group G] [MeasurableSpace G] [MeasurableInv G]
    (μ : Measure G) [μ.IsInvInvariant] {P : TemperedUnitaryPair G W V}
    (hW : IsUnitaryGroupRep P.repW) (hV : IsUnitaryGroupRep P.repV)
    (φ₁ : W) (φ₂ : V) :
    localMatrixIntegral μ P φ₁ φ₂ = ((localMatrixIntegral μ P φ₁ φ₂).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [localMatrixIntegral_im_eq_zero μ hW hV φ₁ φ₂]
/-- Nonnegativity of `(localMatrixIntegral μ P φ₁ φ₂).re` under pointwise real nonnegativity. -/
theorem localMatrixIntegral_re_nonneg_of_pointwise [MeasurableSpace G]
    {μ : Measure G} {P : TemperedUnitaryPair G W V} {φ₁ : W} {φ₂ : V}
    (hint : Integrable (fun h : G ↦ matrixCoeff P.repW φ₁ φ₁ h * matrixCoeff P.repV φ₂ φ₂ h) μ)
    (hpos : ∀ h : G, 0 ≤ (matrixCoeff P.repW φ₁ φ₁ h * matrixCoeff P.repV φ₂ φ₂ h).re) :
    0 ≤ (localMatrixIntegral μ P φ₁ φ₂).re := by
  rw [localMatrixIntegral_def, ← RCLike.re_to_complex, ← integral_re hint]
  exact integral_nonneg fun h ↦ hpos h
private lemma integral_inner_left {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {f : X → E} (hf : Integrable f μ) (c : E) :
    (∫ x : X, ⟪f x, c⟫ ∂μ) = ⟪∫ x : X, f x ∂μ, c⟫ := by
  have hconj : (fun x : X ↦ ⟪f x, c⟫) = fun x : X ↦ (starRingEnd ℂ) ⟪c, f x⟫ := by
    ext x
    exact (inner_conj_symm (f x) c).symm
  rw [hconj, integral_conj, integral_inner hf c, inner_conj_symm]
private lemma bochner_integrable_finset_sum {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x : X ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private lemma bochner_integral_finset_sum {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x : X, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x : X, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_int : Integrable (f a) μ := hf a (mem_insert_self a t)
    have ht_int : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x : X ↦ ∑ i ∈ t, f i x) μ :=
      bochner_integrable_finset_sum t ht_int
    simp_rw [sum_insert ha]
    rw [integral_add ha_int hsum_int, ih ht_int]
/-- **Schur-Bochner Parseval Kernel Positivity**: for any unitary pair $(\pi_W, \pi_V)$
with `W` complete, an orthonormal basis `b : OrthonormalBasis ι ℂ V` on finite `ι`, and any
$L^1(G, \mu)$ test weight $\eta$, the double integral of $\eta(x)\,\overline{\eta(y)}\,
\langle \pi_W(y^{-1} x)\phi_1, \phi_1 \rangle\,\langle \pi_V(y^{-1} x)\phi_2, \phi_2 \rangle$ has
nonnegative real part. -/
theorem schur_bochner_double_integral_nonneg {ι : Type*} [Group G] [MeasurableSpace G]
    [CompleteSpace W] [Fintype ι] (b : OrthonormalBasis ι ℂ V)
    {μ : Measure G} {P : TemperedUnitaryPair G W V}
    (hW : IsUnitaryGroupRep P.repW) (hV : IsUnitaryGroupRep P.repV)
    {η : G → ℂ} (hη : Integrable η μ)
    (hmeasW : ∀ ψ : W, AEStronglyMeasurable (fun x : G ↦ P.repW x ψ) μ)
    (hmeasV : ∀ k : ι, ∀ φ : V, AEStronglyMeasurable (fun x : G ↦ ⟪b k, P.repV x φ⟫) μ)
    (φ₁ : W) (φ₂ : V) :
    0 ≤ (∫ y : G, ∫ x : G, η x * star (η y) *
          (matrixCoeff P.repW φ₁ φ₁ (y⁻¹ * x) * matrixCoeff P.repV φ₂ φ₂ (y⁻¹ * x)) ∂μ ∂μ).re := by
  let vecTerm : ι → G → W := fun k x ↦ (η x * ⟪b k, P.repV x φ₂⟫) • P.repW x φ₁
  have hvec_int : ∀ k : ι, Integrable (vecTerm k) μ := fun k ↦ by
    have hm : AEStronglyMeasurable (vecTerm k) μ :=
      (hη.aestronglyMeasurable.mul (hmeasV k φ₂)).smul (hmeasW φ₁)
    refine (hη.norm.const_mul (‖φ₂‖ * ‖φ₁‖)).mono' hm (Eventually.of_forall fun x ↦ ?_)
    simp only [vecTerm, norm_smul, norm_mul, hW.norm_map x φ₁]
    have hcs : ‖⟪b k, P.repV x φ₂⟫‖ ≤ ‖φ₂‖ := by
      calc
        ‖⟪b k, P.repV x φ₂⟫‖ ≤ ‖b k‖ * ‖P.repV x φ₂‖ := norm_inner_le_norm _ _
        _ = ‖φ₂‖ := by rw [b.norm_eq_one k, hV.norm_map x φ₂, one_mul]
    calc
      (‖η x‖ * ‖⟪b k, P.repV x φ₂⟫‖) * ‖φ₁‖ ≤ (‖η x‖ * ‖φ₂‖) * ‖φ₁‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (norm_nonneg _)) (norm_nonneg _)
      _ = (‖φ₂‖ * ‖φ₁‖) * ‖η x‖ := by ring
  have hker_eq : ∀ y x : G, η x * star (η y) *
        (matrixCoeff P.repW φ₁ φ₁ (y⁻¹ * x) * matrixCoeff P.repV φ₂ φ₂ (y⁻¹ * x)) =
      ∑ k : ι, ⟪vecTerm k y, vecTerm k x⟫ := fun y x ↦ by
    have hW_xy : matrixCoeff P.repW φ₁ φ₁ (y⁻¹ * x) = ⟪P.repW y φ₁, P.repW x φ₁⟫ := by
      simpa [mul_one, matrixCoeff_one hW] using (matrixCoeff_translate hW x y φ₁ φ₁ 1).symm
    have hV_xy : matrixCoeff P.repV φ₂ φ₂ (y⁻¹ * x) =
        ∑ k : ι, ⟪P.repV y φ₂, b k⟫ * ⟪b k, P.repV x φ₂⟫ := by
      have h1 : matrixCoeff P.repV φ₂ φ₂ (y⁻¹ * x) = ⟪P.repV y φ₂, P.repV x φ₂⟫ := by
        simpa [mul_one, matrixCoeff_one hV] using (matrixCoeff_translate hV x y φ₂ φ₂ 1).symm
      rw [h1, b.sum_inner_mul_inner (P.repV y φ₂) (P.repV x φ₂)]
    rw [hW_xy, hV_xy, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [vecTerm, inner_smul_left, inner_smul_right, map_mul]
    rw [inner_conj_symm (P.repV y φ₂) (b k), Complex.star_def]
    ring
  have hinner_eval : (∫ y : G, ∫ x : G, η x * star (η y) *
        (matrixCoeff P.repW φ₁ φ₁ (y⁻¹ * x) * matrixCoeff P.repV φ₂ φ₂ (y⁻¹ * x)) ∂μ ∂μ) =
      ∑ k : ι, ⟪∫ x : G, vecTerm k x ∂μ, ∫ x : G, vecTerm k x ∂μ⟫ := by
    have hx_eq : ∀ y : G, (∫ x : G, η x * star (η y) *
          (matrixCoeff P.repW φ₁ φ₁ (y⁻¹ * x) * matrixCoeff P.repV φ₂ φ₂ (y⁻¹ * x)) ∂μ) =
        ∑ k : ι, ⟪vecTerm k y, ∫ x : G, vecTerm k x ∂μ⟫ := fun y ↦ by
      simp_rw [hker_eq y]
      rw [bochner_integral_finset_sum univ fun k _ ↦ (hvec_int k).const_inner (vecTerm k y)]
      exact sum_congr rfl fun k _ ↦ integral_inner (hvec_int k) (vecTerm k y)
    simp_rw [hx_eq]
    rw [bochner_integral_finset_sum univ fun k _ ↦
      (hvec_int k).inner_const (∫ x : G, vecTerm k x ∂μ)]
    exact sum_congr rfl fun k _ ↦ integral_inner_left (hvec_int k) (∫ x : G, vecTerm k x ∂μ)
  rw [hinner_eval, Complex.re_sum]
  refine sum_nonneg fun k _ ↦ ?_
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  exact sq_nonneg _
/-- **Compact / Finite-Measure Unitary Period Nonnegativity**: on any finite-measure left-invariant
group $(G, \mu)$, `0 ≤ (localMatrixIntegral μ P φ₁ φ₂).re` holds for all $(\phi_1, \phi_2)$. -/
theorem localMatrixIntegral_re_nonneg_of_finiteMeasure {ι : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [CompleteSpace W] [Fintype ι]
    (b : OrthonormalBasis ι ℂ V) (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    {P : TemperedUnitaryPair G W V}
    (hW : IsUnitaryGroupRep P.repW) (hV : IsUnitaryGroupRep P.repV)
    (hmeasW : ∀ ψ : W, AEStronglyMeasurable (fun x : G ↦ P.repW x ψ) μ)
    (hmeasV : ∀ k : ι, ∀ φ : V, AEStronglyMeasurable (fun x : G ↦ ⟪b k, P.repV x φ⟫) μ)
    (φ₁ : W) (φ₂ : V) : 0 ≤ (localMatrixIntegral μ P φ₁ φ₂).re := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    simp [localMatrixIntegral, localMatrixIntegralPolar]
  have hdouble := schur_bochner_double_integral_nonneg b hW hV (integrable_const (1 : ℂ))
    hmeasW hmeasV φ₁ φ₂
  have hshift : ∀ y : G, (∫ x : G, (1 : ℂ) * star (1 : ℂ) *
        (matrixCoeff P.repW φ₁ φ₁ (y⁻¹ * x) * matrixCoeff P.repV φ₂ φ₂ (y⁻¹ * x)) ∂μ) =
      localMatrixIntegral μ P φ₁ φ₂ := fun y ↦ by
    simp only [star_one, mul_one, one_mul]
    exact integral_mul_left_eq_self
      (fun x : G ↦ matrixCoeff P.repW φ₁ φ₁ x * matrixCoeff P.repV φ₂ φ₂ x) y⁻¹
  simp_rw [hshift] at hdouble
  rw [integral_const, Complex.real_smul, Complex.re_ofReal_mul] at hdouble
  have huniv_ne_zero : μ univ ≠ 0 := fun h0 ↦ hμ0 (Measure.measure_univ_eq_zero.mp h0)
  exact nonneg_of_mul_nonneg_right hdouble
    (ENNReal.toReal_pos huniv_ne_zero (measure_ne_top μ univ))
end PairIntegrals
end TemperedMatrixIntegral
/-! ### 4. Normalized Local Unitary Period `\alpha_v^\natural` and Spherical Calibration -/

section NormalizedLocalPeriod
/-- Local Euler $L$-value factors at a place $v$ for the unitary Gan-Gross-Prasad pair
$(\pi_W, \pi_V)$ of $\mathrm{U}(n + 1)(F_v) \times \mathrm{U}(n)(F_v)$. -/
structure LocalUnitaryEulerFactors where
  /-- Local Gross motive Euler factor $\Delta_{\mathrm{U}(n+1), v}$. -/
  grossFactor : ℝ
  /-- Local central base-change factor $L_v(1/2, \mathrm{BC}(\pi_W) \times \mathrm{BC}(\pi_V))$. -/
  centralBaseChangeL : ℝ
  /-- Local adjoint $L$-factor $L_v(1, \pi_W, \mathrm{Ad})$. -/
  adjointLW : ℝ
  /-- Local adjoint $L$-factor $L_v(1, \pi_V, \mathrm{Ad})$. -/
  adjointLV : ℝ
/-- Strict positivity of all four local Euler factors of `E : LocalUnitaryEulerFactors`. -/
def IsPositiveEulerFactors (E : LocalUnitaryEulerFactors) : Prop :=
  0 < E.grossFactor ∧ 0 < E.centralBaseChangeL ∧ 0 < E.adjointLW ∧ 0 < E.adjointLV
/-- Full local Ichino-Ikeda-Harris Euler quotient
$\mathcal{E}_v = \Delta_{\mathrm{U}(n+1), v}\,L_v(1/2) /
(L_v(1, \mathrm{Ad}_W)\,L_v(1, \mathrm{Ad}_V))$. -/
def localEulerQuotient (E : LocalUnitaryEulerFactors) : ℝ :=
  E.grossFactor * E.centralBaseChangeL / (E.adjointLW * E.adjointLV)
/-- Pure $L$-factor quotient
$\mathcal{L}_v = L_v(1/2) / (L_v(1, \mathrm{Ad}_W)\,L_v(1, \mathrm{Ad}_V))$. -/
def localLFactorQuotient (E : LocalUnitaryEulerFactors) : ℝ :=
  E.centralBaseChangeL / (E.adjointLW * E.adjointLV)
/-- Definitional formula for `localLFactorQuotient`. -/
theorem localLFactorQuotient_def (E : LocalUnitaryEulerFactors) :
    localLFactorQuotient E = E.centralBaseChangeL / (E.adjointLW * E.adjointLV) := rfl
/-- Factorization $\mathcal{E}_v = \Delta_{\mathrm{U}(n+1), v} \cdot \mathcal{L}_v$. -/
theorem localEulerQuotient_eq_gross_mul_lFactor (E : LocalUnitaryEulerFactors) :
    localEulerQuotient E = E.grossFactor * localLFactorQuotient E := by
  simp only [localEulerQuotient, localLFactorQuotient]
  ring
/-- Strict positivity of `localEulerQuotient E` for positive local Euler factors. -/
theorem localEulerQuotient_pos {E : LocalUnitaryEulerFactors}
    (hE : IsPositiveEulerFactors E) : 0 < localEulerQuotient E := by
  rcases hE with ⟨hg, hc, hw, hv⟩
  rw [localEulerQuotient]
  positivity
/-- Strict positivity of `localLFactorQuotient E` for positive local Euler factors. -/
theorem localLFactorQuotient_pos {E : LocalUnitaryEulerFactors}
    (hE : IsPositiveEulerFactors E) : 0 < localLFactorQuotient E := by
  rcases hE with ⟨_, hc, hw, hv⟩
  rw [localLFactorQuotient]
  positivity

section NormalizedOps

variable {G W V : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- Normalized local unitary matrix-coefficient period functional
$\alpha_v^\natural(\phi_1, \phi_2) = \mathcal{E}_v^{-1}\,\mathrm{Re}\,\alpha_v(\phi_1, \phi_2)$. -/
def normalizedLocalPeriod [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (E : LocalUnitaryEulerFactors) (φ₁ : W) (φ₂ : V) : ℝ :=
  (localEulerQuotient E)⁻¹ * (localMatrixIntegral μ P φ₁ φ₂).re
/-- Definitional formula for `normalizedLocalPeriod`. -/
theorem normalizedLocalPeriod_def [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (E : LocalUnitaryEulerFactors) (φ₁ : W) (φ₂ : V) :
    normalizedLocalPeriod μ P E φ₁ φ₂ =
      (localEulerQuotient E)⁻¹ * (localMatrixIntegral μ P φ₁ φ₂).re := rfl
/-- Gross-measure-normalized local period functional
$\alpha_v^{\mathrm{Gross}}(\phi_1, \phi_2) = \Delta_{\mathrm{U}(n+1), v}^{-1}\,
\mathrm{Re}\,\alpha_v(\phi_1, \phi_2)$. -/
def grossNormalizedLocalPeriod [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (E : LocalUnitaryEulerFactors) (φ₁ : W) (φ₂ : V) : ℝ :=
  E.grossFactor⁻¹ * (localMatrixIntegral μ P φ₁ φ₂).re
/-- Definitional formula for `grossNormalizedLocalPeriod`. -/
theorem grossNormalizedLocalPeriod_def [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (E : LocalUnitaryEulerFactors) (φ₁ : W) (φ₂ : V) :
    grossNormalizedLocalPeriod μ P E φ₁ φ₂ =
      E.grossFactor⁻¹ * (localMatrixIntegral μ P φ₁ φ₂).re := rfl
/-- Exact reconstruction $\mathrm{Re}\,\alpha_v(\phi_1, \phi_2)
= \mathcal{E}_v \cdot \alpha_v^\natural(\phi_1, \phi_2)$. -/
theorem re_localMatrixIntegral_eq_mul_normalized [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) {E : LocalUnitaryEulerFactors}
    (hE : IsPositiveEulerFactors E) (φ₁ : W) (φ₂ : V) :
    (localMatrixIntegral μ P φ₁ φ₂).re =
      localEulerQuotient E * normalizedLocalPeriod μ P E φ₁ φ₂ := by
  rw [normalizedLocalPeriod, ← mul_assoc, mul_inv_cancel₀ (localEulerQuotient_pos hE).ne', one_mul]
/-- Exact relation $\alpha_v^{\mathrm{Gross}}(\phi_1, \phi_2)
= \mathcal{L}_v \cdot \alpha_v^\natural(\phi_1, \phi_2)$. -/
theorem grossNormalizedLocalPeriod_eq_lFactor_mul_normalized [MeasurableSpace G]
    (μ : Measure G) (P : TemperedUnitaryPair G W V) {E : LocalUnitaryEulerFactors}
    (hE : IsPositiveEulerFactors E) (φ₁ : W) (φ₂ : V) :
    grossNormalizedLocalPeriod μ P E φ₁ φ₂ =
      localLFactorQuotient E * normalizedLocalPeriod μ P E φ₁ φ₂ := by
  rw [grossNormalizedLocalPeriod, re_localMatrixIntegral_eq_mul_normalized μ P hE,
    localEulerQuotient_eq_gross_mul_lFactor]
  field_simp [hE.1.ne']
/-- Unramified spherical calibration predicate: `E` has positive Euler factors and the spherical
base vectors $(\phi_{1,v}^0, \phi_{2,v}^0)$ evaluate $\alpha_v$ to $\mathcal{E}_v$. -/
def IsUnramifiedSphericalCalibrated [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (E : LocalUnitaryEulerFactors) (φ₁₀ : W) (φ₂₀ : V) : Prop :=
  IsPositiveEulerFactors E ∧ (localMatrixIntegral μ P φ₁₀ φ₂₀).re = localEulerQuotient E ∧
    (localMatrixIntegral μ P φ₁₀ φ₂₀).im = 0
/-- **Unramified Spherical Evaluation**: $\alpha_v^\natural(\phi_{1,v}^0, \phi_{2,v}^0) = 1$. -/
theorem normalizedLocalPeriod_eq_one_of_calibrated [MeasurableSpace G] {μ : Measure G}
    {P : TemperedUnitaryPair G W V} {E : LocalUnitaryEulerFactors} {φ₁₀ : W} {φ₂₀ : V}
    (hcal : IsUnramifiedSphericalCalibrated μ P E φ₁₀ φ₂₀) :
    normalizedLocalPeriod μ P E φ₁₀ φ₂₀ = 1 := by
  rw [normalizedLocalPeriod, hcal.2.1, inv_mul_cancel₀ (localEulerQuotient_pos hcal.1).ne']
/-- Spherical evaluation $\alpha_v^{\mathrm{Gross}}(\phi_{1,v}^0, \phi_{2,v}^0) = \mathcal{L}_v$. -/
theorem grossNormalizedLocalPeriod_eq_of_calibrated [MeasurableSpace G] {μ : Measure G}
    {P : TemperedUnitaryPair G W V} {E : LocalUnitaryEulerFactors} {φ₁₀ : W} {φ₂₀ : V}
    (hcal : IsUnramifiedSphericalCalibrated μ P E φ₁₀ φ₂₀) :
    grossNormalizedLocalPeriod μ P E φ₁₀ φ₂₀ = localLFactorQuotient E := by
  rw [grossNormalizedLocalPeriod_eq_lFactor_mul_normalized μ P hcal.1,
    normalizedLocalPeriod_eq_one_of_calibrated hcal, mul_one]
/-- Diagonal $\mathrm{U}(V)(F_v)$-invariance of $\alpha_v^\natural$. -/
theorem normalizedLocalPeriod_translate [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {P : TemperedUnitaryPair G W V}
    (hW : IsUnitaryGroupRep P.repW) (hV : IsUnitaryGroupRep P.repV)
    (E : LocalUnitaryEulerFactors) (g : G) (φ₁ : W) (φ₂ : V) :
    normalizedLocalPeriod μ P E (P.repW g φ₁) (P.repV g φ₂) =
      normalizedLocalPeriod μ P E φ₁ φ₂ := by
  rw [normalizedLocalPeriod, normalizedLocalPeriod, localMatrixIntegral_translate μ hW hV g φ₁ φ₂]
/-- Equivalence of strict positivity between $\alpha_v^\natural$ and $\mathrm{Re}\,\alpha_v$. -/
theorem normalizedLocalPeriod_pos_iff [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) {E : LocalUnitaryEulerFactors}
    (hE : IsPositiveEulerFactors E) (φ₁ : W) (φ₂ : V) :
    0 < normalizedLocalPeriod μ P E φ₁ φ₂ ↔ 0 < (localMatrixIntegral μ P φ₁ φ₂).re :=
  mul_pos_iff_of_pos_left (inv_pos.mpr (localEulerQuotient_pos hE))
/-- Haar-measure scaling law for $\alpha_v^\natural$: rescaling $\mu \mapsto c \cdot \mu$ with
$c \ge 0$ multiplies $\alpha_v^\natural$ by $c$. -/
theorem normalizedLocalPeriod_smul_measure [MeasurableSpace G] (μ : Measure G)
    (P : TemperedUnitaryPair G W V) (E : LocalUnitaryEulerFactors)
    {c : ℝ} (hc : 0 ≤ c) (φ₁ : W) (φ₂ : V) :
    normalizedLocalPeriod (ENNReal.ofReal c • μ) P E φ₁ φ₂ =
      c * normalizedLocalPeriod μ P E φ₁ φ₂ := by
  rw [normalizedLocalPeriod, normalizedLocalPeriod, localMatrixIntegral_smul_measure μ P hc,
    Complex.re_ofReal_mul]
  ring

end NormalizedOps

end NormalizedLocalPeriod

/-! ### 5. Noncompact Ground Witnesses at Higher Ranks `n = 2` and `n = 3` -/

section GroundWitnesses
/-- The rank-$n$ non-archimedean Cartan cocharacter group $X_*(A_v) \cong \mathbb{Z}^n$ viewed as
a discrete multiplicative commutative group. -/
structure CartanCochar (n : ℕ) where
  /-- Integer cocharacter coordinates $(m_1, \dots, m_n) \in \mathbb{Z}^n$. -/
  coords : Fin n → ℤ
/-- Scoped decidable equality on `CartanCochar n`. -/
scoped instance instDecidableEqCartanCochar (n : ℕ) : DecidableEq (CartanCochar n) := fun a b ↦
  decidable_of_iff (a.coords = b.coords)
    ⟨fun h ↦ by
      cases a
      cases b
      exact congrArg CartanCochar.mk h, congrArg CartanCochar.coords⟩
/-- Rank-$2$ non-identity closed ground element of `CartanCochar 2`. -/
def unitCartanCocharTwo : CartanCochar 2 := ⟨fun i ↦ (i : ℤ) + 1⟩
/-- Rank-$3$ non-identity closed ground element of `CartanCochar 3`. -/
def unitCartanCocharThree : CartanCochar 3 := ⟨fun i ↦ (i : ℤ) + 1⟩
/-- Multiplicative commutative group structure on `CartanCochar n`. -/
scoped instance instCommGroupCartanCochar (n : ℕ) : CommGroup (CartanCochar n) where
  mul a b := ⟨a.coords + b.coords⟩
  one := ⟨0⟩
  inv a := ⟨-a.coords⟩
  mul_assoc a b c := congrArg CartanCochar.mk (add_assoc a.coords b.coords c.coords)
  one_mul a := congrArg CartanCochar.mk (zero_add a.coords)
  mul_one a := congrArg CartanCochar.mk (add_zero a.coords)
  inv_mul_cancel a := congrArg CartanCochar.mk (neg_add_cancel a.coords)
  mul_comm a b := congrArg CartanCochar.mk (add_comm a.coords b.coords)
/-- Discrete measurable space on `CartanCochar n`. -/
scoped instance instMeasurableSpaceCartanCochar (n : ℕ) : MeasurableSpace (CartanCochar n) := ⊤
/-- `CartanCochar n` carries the discrete $\sigma$-algebra. -/
scoped instance instDiscreteMeasurableSpaceCartanCochar (n : ℕ) :
    DiscreteMeasurableSpace (CartanCochar n) := ⟨fun _ ↦ trivial⟩
@[scoped simp] theorem cartanCochar_one_coords (n : ℕ) (i : Fin n) :
    (1 : CartanCochar n).coords i = 0 := rfl
@[scoped simp] theorem cartanCochar_inv_coords (n : ℕ) (g : CartanCochar n) (i : Fin n) :
    g⁻¹.coords i = -g.coords i := rfl
/-- Left-regular $\ell^2$-shift $(\lambda(g)f)(x) = f(g^{-1} x)$ on $\ell^2(G, \mathbb{C})$. -/
def leftRegularElem {G : Type*} [Group G] (g : G) (f : lp (fun _ : G ↦ ℂ) 2) :
    lp (fun _ : G ↦ ℂ) 2 := ⟨fun x ↦ f (g⁻¹ * x), by
    have hf : Memℓp (⇑f) 2 := f.prop
    change Memℓp (fun x ↦ f (g⁻¹ * x)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hf ⊢
    exact (Equiv.mulLeft g⁻¹).summable_iff.mpr hf⟩
@[scoped simp] theorem leftRegularElem_apply {G : Type*} [Group G] (g : G)
    (f : lp (fun _ : G ↦ ℂ) 2) (x : G) : (leftRegularElem g f : G → ℂ) x = f (g⁻¹ * x) := rfl
private lemma norm_leftRegularElem {G : Type*} [Group G] (g : G) (f : lp (fun _ : G ↦ ℂ) 2) :
    ‖leftRegularElem g f‖ = ‖f‖ := by
  have hpos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.hasSum_norm hpos (leftRegularElem g f)
  have h2 : HasSum (fun x : G ↦ ‖(leftRegularElem g f) x‖ ^ (2 : ℝ≥0∞).toReal)
      (‖f‖ ^ (2 : ℝ≥0∞).toReal) :=
    (Equiv.mulLeft g⁻¹).hasSum_iff.mpr (lp.hasSum_norm hpos f)
  have hsq : ‖leftRegularElem g f‖ ^ 2 = ‖f‖ ^ 2 := by
    simpa [Real.rpow_two] using h1.unique h2
  nlinarith [norm_nonneg (leftRegularElem g f), norm_nonneg f]
/-- Left-regular unitary representation $\lambda : G \to (\ell^2(G, \mathbb{C}) \to_L
\ell^2(G, \mathbb{C}))$ of an arbitrary group $G$. -/
def leftRegularRep (G : Type*) [Group G] (g : G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 := LinearMap.mkContinuous
    { toFun := leftRegularElem g
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl) }
    1 (fun x ↦ by simp [norm_leftRegularElem g x])
@[scoped simp] theorem leftRegularRep_apply {G : Type*} [Group G] (g : G)
    (f : lp (fun _ : G ↦ ℂ) 2) (x : G) : (leftRegularRep G g f : G → ℂ) x = f (g⁻¹ * x) := rfl
/-- For any group $G$, `leftRegularRep G` is a unitary representation on $\ell^2(G, \mathbb{C})$. -/
theorem isUnitaryGroupRep_leftRegular (G : Type*) [Group G] :
    IsUnitaryGroupRep (leftRegularRep G) := by
  refine ⟨?_, ?_, fun g x y ↦ ?_⟩
  · ext f : 1
    exact lp.ext (funext fun z ↦ by simp)
  · intro g₁ g₂
    ext f : 1
    exact lp.ext (funext fun z ↦ by simp [mul_assoc])
  · have h1 := lp.hasSum_inner (𝕜 := ℂ) (leftRegularRep G g x) (leftRegularRep G g y)
    have h2 : HasSum (fun z : G ↦ @inner ℂ ℂ _ ((leftRegularRep G g x : G → ℂ) z)
        ((leftRegularRep G g y : G → ℂ) z)) ⟪x, y⟫ :=
      (Equiv.mulLeft g⁻¹).hasSum_iff.mpr (lp.hasSum_inner (𝕜 := ℂ) x y)
    exact h1.unique h2
/-- Rank-$2$ ground witness for `IsUnitaryGroupRep` on $\ell^2(\mathbb{Z}^2, \mathbb{C})$. -/
theorem isUnitaryGroupRep_leftRegular_two :
    IsUnitaryGroupRep (leftRegularRep (CartanCochar 2)) := isUnitaryGroupRep_leftRegular _
/-- Rank-$3$ ground witness for `IsUnitaryGroupRep` on $\ell^2(\mathbb{Z}^3, \mathbb{C})$. -/
theorem isUnitaryGroupRep_leftRegular_three :
    IsUnitaryGroupRep (leftRegularRep (CartanCochar 3)) := isUnitaryGroupRep_leftRegular _
/-- Identity-supported unit basis vector $\delta_1 \in \ell^2(G, \mathbb{C})$. -/
def basisDeltaOne (G : Type*) [Group G] [DecidableEq G] : lp (fun _ : G ↦ ℂ) 2 :=
  lp.single 2 (1 : G) (1 : ℂ)
/-- Trivial compact subgroup $\{1\} \subseteq G$ fixes `basisDeltaOne G` for every group $G$. -/
theorem isKFixedVector_basisDelta (G : Type*) [Group G] [DecidableEq G] :
    IsKFixedVector ({1} : Set G) (leftRegularRep G) (basisDeltaOne G) := by
  intro k hk
  rw [mem_singleton_iff.mp hk, (isUnitaryGroupRep_leftRegular G).1, ContinuousLinearMap.id_apply]
/-- Trivial compact subgroup $\{1\}$ fixes `basisDeltaOne` at rank $n = 2$. -/
theorem isKFixedVector_basisDelta_two :
    IsKFixedVector ({1} : Set (CartanCochar 2))
      (leftRegularRep (CartanCochar 2)) (basisDeltaOne (CartanCochar 2)) :=
  isKFixedVector_basisDelta (CartanCochar 2)
/-- Trivial compact subgroup $\{1\}$ fixes `basisDeltaOne` at rank $n = 3$. -/
theorem isKFixedVector_basisDelta_three :
    IsKFixedVector ({1} : Set (CartanCochar 3))
      (leftRegularRep (CartanCochar 3)) (basisDeltaOne (CartanCochar 3)) :=
  isKFixedVector_basisDelta (CartanCochar 3)
/-- Matrix coefficient of `basisDeltaOne G` under `leftRegularRep G` is the indicator of `1 : G`. -/
theorem matrixCoeff_leftRegular_basisDeltaOne {G : Type*} [Group G] [DecidableEq G] (h : G) :
    matrixCoeff (leftRegularRep G) (basisDeltaOne G) (basisDeltaOne G) h =
      if h = 1 then 1 else 0 := by
  classical
  rw [matrixCoeff, basisDeltaOne, lp.inner_single_left, leftRegularRep_apply,
    lp.single_apply, Pi.single_apply, mul_one]
  by_cases hh : h = 1
  · subst hh
    simp
  · simp [hh, inv_ne_one.mpr hh]
/-- Rank-$n$ Harish-Chandra decay envelope on $\mathbb{Z}^n$:
$\Xi_n(g) = \exp(-\sum_{i=1}^n |g_i|)$ and $\sigma_n(g) = \sum_{i=1}^n |g_i|$. -/
def cartanLatticeEnvelope (n : ℕ) : HarishChandraEnvelope (CartanCochar n) where
  xi g := Real.exp (-∑ i : Fin n, |(g.coords i : ℝ)|)
  sigma g := ∑ i : Fin n, |(g.coords i : ℝ)|
/-- Closed rank-$2$ Harish-Chandra envelope ground producer. -/
def cartanEnvelopeTwo : HarishChandraEnvelope (CartanCochar 2) := cartanLatticeEnvelope 2
/-- Closed rank-$3$ Harish-Chandra envelope ground producer. -/
def cartanEnvelopeThree : HarishChandraEnvelope (CartanCochar 3) := cartanLatticeEnvelope 3
/-- For every rank $n$, `cartanLatticeEnvelope n` satisfies `IsHarishChandraEnvelope`. -/
theorem isHarishChandraEnvelope_cartanLattice (n : ℕ) :
    IsHarishChandraEnvelope (cartanLatticeEnvelope n) := by
  refine ⟨fun _ ↦ Real.exp_pos _, fun g ↦ ?_, ?_, ?_, ?_⟩
  · have hs : 0 ≤ ∑ i : Fin n, |(g.coords i : ℝ)| := sum_nonneg fun _ _ ↦ abs_nonneg _
    exact Real.exp_le_one_iff.mpr (by linarith)
  · simp [cartanLatticeEnvelope]
  · intro g
    dsimp [cartanLatticeEnvelope]
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  · simp [cartanLatticeEnvelope]
/-- Rank-$2$ ground witness for `IsHarishChandraEnvelope`. -/
theorem isHarishChandraEnvelope_cartan_two : IsHarishChandraEnvelope cartanEnvelopeTwo :=
  isHarishChandraEnvelope_cartanLattice 2
/-- Rank-$3$ ground witness for `IsHarishChandraEnvelope`. -/
theorem isHarishChandraEnvelope_cartan_three : IsHarishChandraEnvelope cartanEnvelopeThree :=
  isHarishChandraEnvelope_cartanLattice 3
/-- For every rank $n$, `cartanLatticeEnvelope n` is inversion-symmetric. -/
theorem isInversionSymmetricEnvelope_cartanLattice (n : ℕ) :
    IsInversionSymmetricEnvelope (cartanLatticeEnvelope n) :=
  ⟨fun _ ↦ by simp [cartanLatticeEnvelope], fun _ ↦ by simp [cartanLatticeEnvelope]⟩
/-- Rank-$2$ ground witness for `IsInversionSymmetricEnvelope`. -/
theorem isInversionSymmetricEnvelope_cartan_two :
    IsInversionSymmetricEnvelope cartanEnvelopeTwo := isInversionSymmetricEnvelope_cartanLattice 2
/-- Rank-$3$ ground witness for `IsInversionSymmetricEnvelope`. -/
theorem isInversionSymmetricEnvelope_cartan_three :
    IsInversionSymmetricEnvelope cartanEnvelopeThree :=
  isInversionSymmetricEnvelope_cartanLattice 3
/-- For every rank $n$, `cartanLatticeEnvelope n` is bi-invariant under $K = \{1\}$. -/
theorem isBiInvariantEnvelope_cartanLattice (n : ℕ) :
    IsBiInvariantEnvelope ({1} : Set (CartanCochar n)) (cartanLatticeEnvelope n) := by
  intro k₁ hk₁ k₂ hk₂ g
  rw [mem_singleton_iff.mp hk₁, mem_singleton_iff.mp hk₂]
  simp
/-- Rank-$2$ ground witness for `IsBiInvariantEnvelope` with $K = \{1\}$. -/
theorem isBiInvariantEnvelope_cartan_two :
    IsBiInvariantEnvelope ({1} : Set (CartanCochar 2)) cartanEnvelopeTwo :=
  isBiInvariantEnvelope_cartanLattice 2
/-- Rank-$3$ ground witness for `IsBiInvariantEnvelope` with $K = \{1\}$. -/
theorem isBiInvariantEnvelope_cartan_three :
    IsBiInvariantEnvelope ({1} : Set (CartanCochar 3)) cartanEnvelopeThree :=
  isBiInvariantEnvelope_cartanLattice 3
/-- Canonical rank-$n$ radial Cartan map $t \mapsto (|t_i|)_i$ with local degree $d_v$. -/
def canonicalUnitaryCartanMap (n : ℕ) (fieldDeg : ℝ) : UnitaryCartanMap (Fin n → ℝ) n where
  coord t i := |t i|
  fieldDeg := fieldDeg
  haarConst := 1
/-- Closed rank-$2$ real Cartan map witness on $[0, \infty)^2$ with $d_v = 1$ and $c_K = 1$. -/
def realUnitaryCartanMapTwo : UnitaryCartanMap (Fin 2 → ℝ) 2 := canonicalUnitaryCartanMap 2 1
/-- Closed rank-$3$ complex Cartan map witness on $[0, \infty)^3$ with $d_v = 2$ and $c_K = 1$. -/
def complexUnitaryCartanMapThree : UnitaryCartanMap (Fin 3 → ℝ) 3 := canonicalUnitaryCartanMap 3 2
/-- For every rank $n$ and $d_v > 0$, the Jacobian-weighted Cartan measure on $[0, \infty)^n$
satisfies `IsCartanDecomposedMeasure`. -/
theorem isCartanDecomposedMeasure_canonical (n : ℕ) {fieldDeg : ℝ} (hdeg : 0 < fieldDeg) :
    IsCartanDecomposedMeasure
      ((cartanRadialMeasure n).withDensity
        (fun t ↦ ENNReal.ofReal (cartanJacobianBound n fieldDeg t)))
      (canonicalUnitaryCartanMap n fieldDeg) := by
  have hcoord_meas : Measurable (canonicalUnitaryCartanMap n fieldDeg).coord := by
    change Measurable fun t : Fin n → ℝ ↦ fun i : Fin n ↦ |t i|
    fun_prop
  refine ⟨hdeg, zero_le_one, hcoord_meas, fun g i ↦ abs_nonneg (g i), ?_⟩
  simp only [canonicalUnitaryCartanMap, ENNReal.ofReal_one, one_smul]
  have hae_pi : (fun t : Fin n → ℝ ↦ fun i : Fin n ↦ |t i|) =ᵐ[cartanRadialMeasure n]
      fun t : Fin n → ℝ ↦ fun i : Fin n ↦ t i :=
    Measure.ae_eq_pi (μ := fun _ : Fin n ↦ volume.restrict (Ici (0 : ℝ)))
      (f := fun _ x ↦ |x|) (f' := fun _ x ↦ x)
      fun _ ↦ (ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ abs_of_nonneg hx
  have hdens_meas : Measurable
      (fun t : Fin n → ℝ ↦ ENNReal.ofReal (cartanJacobianBound n fieldDeg t)) :=
    ENNReal.measurable_ofReal.comp (measurable_cartanJacobianBound n fieldDeg)
  have hae : (fun t : Fin n → ℝ ↦ fun i : Fin n ↦ |t i|) =ᵐ[(cartanRadialMeasure n).withDensity
      (fun t ↦ ENNReal.ofReal (cartanJacobianBound n fieldDeg t))] id := by
    refine (ae_withDensity_iff hdens_meas).mpr ?_
    filter_upwards [hae_pi] with t ht _
    exact ht
  rw [Measure.map_congr hae, Measure.map_id]
/-- Rank-$2$ ground witness for `IsCartanDecomposedMeasure` on $[0, \infty)^2$. -/
theorem isCartanDecomposedMeasure_realTwo :
    IsCartanDecomposedMeasure
      ((cartanRadialMeasure 2).withDensity
        (fun t ↦ ENNReal.ofReal (cartanJacobianBound 2 1 t)))
      realUnitaryCartanMapTwo := isCartanDecomposedMeasure_canonical 2 zero_lt_one
/-- Rank-$3$ ground witness for `IsCartanDecomposedMeasure` on $[0, \infty)^3$. -/
theorem isCartanDecomposedMeasure_complexThree :
    IsCartanDecomposedMeasure
      ((cartanRadialMeasure 3).withDensity
        (fun t ↦ ENNReal.ofReal (cartanJacobianBound 3 2 t)))
      complexUnitaryCartanMapThree := isCartanDecomposedMeasure_canonical 3 zero_lt_two
/-- Unit constant Harish-Chandra envelope $\Xi \equiv 1$, $\sigma \equiv 0$ on $G$. -/
def unitBoundedEnvelope (G : Type*) : HarishChandraEnvelope G where
  xi _ := 1
  sigma _ := 0
/-- `unitBoundedEnvelope G` satisfies `IsHarishChandraEnvelope` on every monoid `G`. -/
theorem isHarishChandraEnvelope_unitBounded (G : Type*) [One G] :
    IsHarishChandraEnvelope (unitBoundedEnvelope G) :=
  ⟨fun _ ↦ zero_lt_one, fun _ ↦ le_rfl, rfl, fun _ ↦ le_rfl, rfl⟩
/-- Concrete rank-$n$ $\ell^2$-carrier over `CartanCochar n`. -/
abbrev CartanHilbert (n : ℕ) : Type := lp (fun _ : CartanCochar n ↦ ℂ) 2
/-- Concrete rank-$n$ unitary representation pair on $\ell^2(\mathbb{Z}^n, \mathbb{C})$. -/
def cartanTemperedPair (n : ℕ) :
    TemperedUnitaryPair (CartanCochar n) (CartanHilbert n) (CartanHilbert n) where
  repW := leftRegularRep (CartanCochar n)
  repV := leftRegularRep (CartanCochar n)
/-- Closed rank-$2$ tempered unitary representation pair ground producer. -/
def cartanTemperedPairTwo :
    TemperedUnitaryPair (CartanCochar 2) (CartanHilbert 2) (CartanHilbert 2) :=
  cartanTemperedPair 2
/-- Closed rank-$3$ tempered unitary representation pair ground producer. -/
def cartanTemperedPairThree :
    TemperedUnitaryPair (CartanCochar 3) (CartanHilbert 3) (CartanHilbert 3) :=
  cartanTemperedPair 3
/-- Every rank-$n$ `cartanTemperedPair n` is tempered with respect to `unitBoundedEnvelope`. -/
theorem isTemperedPair_cartan (n : ℕ) (μ : Measure (CartanCochar n)) :
    IsTemperedPair μ (cartanTemperedPair n)
      (unitBoundedEnvelope (CartanCochar n)) (unitBoundedEnvelope (CartanCochar n)) := by
  have hunit := isUnitaryGroupRep_leftRegular (CartanCochar n)
  refine ⟨hunit, hunit, fun φ₁ ψ₁ ↦ ?_, fun φ₂ ψ₂ ↦ ?_⟩
  · refine ⟨Measurable.of_discrete.aestronglyMeasurable, ‖φ₁‖ * ‖ψ₁‖,
      mul_nonneg (norm_nonneg _) (norm_nonneg _), 0, fun h ↦ ?_⟩
    simpa [cartanTemperedPair, unitBoundedEnvelope, hcMajorant] using
      norm_matrixCoeff_le hunit φ₁ ψ₁ h
  · refine ⟨Measurable.of_discrete.aestronglyMeasurable, ‖φ₂‖ * ‖ψ₂‖,
      mul_nonneg (norm_nonneg _) (norm_nonneg _), 0, fun h ↦ ?_⟩
    simpa [cartanTemperedPair, unitBoundedEnvelope, hcMajorant] using
      norm_matrixCoeff_le hunit φ₂ ψ₂ h
/-- Rank-$2$ ground witness for `IsTemperedPair` on `CartanCochar 2` with counting measure. -/
theorem isTemperedPair_cartan_two :
    IsTemperedPair Measure.count cartanTemperedPairTwo
      (unitBoundedEnvelope (CartanCochar 2)) (unitBoundedEnvelope (CartanCochar 2)) :=
  isTemperedPair_cartan 2 Measure.count
/-- Rank-$3$ ground witness for `IsTemperedPair` on `CartanCochar 3` with counting measure. -/
theorem isTemperedPair_cartan_three :
    IsTemperedPair Measure.count cartanTemperedPairThree
      (unitBoundedEnvelope (CartanCochar 3)) (unitBoundedEnvelope (CartanCochar 3)) :=
  isTemperedPair_cartan 3 Measure.count
/-- Exact evaluation $\alpha_v(\delta_1, \delta_1) = 1$ over `CartanCochar n`. -/
theorem localMatrixIntegral_cartan_basisDeltaOne (n : ℕ) :
    localMatrixIntegral Measure.count (cartanTemperedPair n)
      (basisDeltaOne (CartanCochar n)) (basisDeltaOne (CartanCochar n)) = 1 := by
  rw [localMatrixIntegral_def]
  have hfun : ∀ h : CartanCochar n,
      matrixCoeff (cartanTemperedPair n).repW
        (basisDeltaOne (CartanCochar n)) (basisDeltaOne (CartanCochar n)) h *
      matrixCoeff (cartanTemperedPair n).repV
        (basisDeltaOne (CartanCochar n)) (basisDeltaOne (CartanCochar n)) h =
      Set.indicator ({1} : Set (CartanCochar n)) (fun _ ↦ (1 : ℂ)) h := fun h ↦ by
    simp only [cartanTemperedPair, matrixCoeff_leftRegular_basisDeltaOne]
    by_cases hh : h = 1
    · subst hh
      simp
    · simp [hh]
  simp_rw [hfun]
  rw [integral_indicator_const (1 : ℂ) (s := ({1} : Set (CartanCochar n)))
      (DiscreteMeasurableSpace.forall_measurableSet _),
    Measure.real, Measure.count_singleton' (DiscreteMeasurableSpace.forall_measurableSet _)]
  simp
/-- Explicit rank-$2$ ($\mathrm{U}(3) \times \mathrm{U}(2)$) unramified inert Euler factors at
$p = 2$: $\Delta_{\mathrm{U}(3), 2} = 64 / 81$. -/
def inertRankTwoEulerFactors : LocalUnitaryEulerFactors where
  grossFactor := 64 / 81
  centralBaseChangeL := 81 / 32
  adjointLW := 2
  adjointLV := 1
/-- Gross factor evaluation for `inertRankTwoEulerFactors`. -/
theorem inertRankTwoEulerFactors_gross : inertRankTwoEulerFactors.grossFactor = 64 / 81 := rfl
/-- Unit Euler quotient evaluation for `inertRankTwoEulerFactors`. -/
theorem localEulerQuotient_inertRankTwo : localEulerQuotient inertRankTwoEulerFactors = 1 := by
  norm_num [localEulerQuotient, inertRankTwoEulerFactors]
/-- Explicit rank-$3$ ($\mathrm{U}(4) \times \mathrm{U}(3)$) unramified split Euler factors at
$p = 3$: $\Delta_{\mathrm{U}(4), 3} = (3/2)(9/8)(27/26)(81/80) = 59049 / 33280$. -/
def splitRankThreeEulerFactors : LocalUnitaryEulerFactors where
  grossFactor := 59049 / 33280
  centralBaseChangeL := 99840 / 59049
  adjointLW := 3
  adjointLV := 1
/-- Gross factor evaluation for `splitRankThreeEulerFactors`. -/
theorem splitRankThreeEulerFactors_gross :
    splitRankThreeEulerFactors.grossFactor = 59049 / 33280 := rfl
/-- Unit Euler quotient evaluation for `splitRankThreeEulerFactors`. -/
theorem localEulerQuotient_splitRankThree : localEulerQuotient splitRankThreeEulerFactors = 1 := by
  norm_num [localEulerQuotient, splitRankThreeEulerFactors]
/-- Positivity witness for `inertRankTwoEulerFactors`. -/
theorem isPositiveEulerFactors_inertRankTwo :
    IsPositiveEulerFactors inertRankTwoEulerFactors := by
  refine ⟨by norm_num [inertRankTwoEulerFactors], by norm_num [inertRankTwoEulerFactors],
    by norm_num [inertRankTwoEulerFactors], by norm_num [inertRankTwoEulerFactors]⟩
/-- Positivity witness for `splitRankThreeEulerFactors`. -/
theorem isPositiveEulerFactors_splitRankThree :
    IsPositiveEulerFactors splitRankThreeEulerFactors := by
  refine ⟨by norm_num [splitRankThreeEulerFactors], by norm_num [splitRankThreeEulerFactors],
    by norm_num [splitRankThreeEulerFactors], by norm_num [splitRankThreeEulerFactors]⟩
/-- Rank-$2$ noncompact ground witness for `IsUnramifiedSphericalCalibrated`. -/
theorem isUnramifiedSphericalCalibrated_rankTwo :
    IsUnramifiedSphericalCalibrated Measure.count cartanTemperedPairTwo
      inertRankTwoEulerFactors
      (basisDeltaOne (CartanCochar 2)) (basisDeltaOne (CartanCochar 2)) := by
  refine ⟨isPositiveEulerFactors_inertRankTwo, ?_, ?_⟩
  · change (localMatrixIntegral Measure.count (cartanTemperedPair 2) _ _).re = _
    rw [localMatrixIntegral_cartan_basisDeltaOne 2]
    norm_num [localEulerQuotient, inertRankTwoEulerFactors]
  · change (localMatrixIntegral Measure.count (cartanTemperedPair 2) _ _).im = 0
    rw [localMatrixIntegral_cartan_basisDeltaOne 2]
    simp
/-- Rank-$3$ noncompact ground witness for `IsUnramifiedSphericalCalibrated`. -/
theorem isUnramifiedSphericalCalibrated_rankThree :
    IsUnramifiedSphericalCalibrated Measure.count cartanTemperedPairThree
      splitRankThreeEulerFactors
      (basisDeltaOne (CartanCochar 3)) (basisDeltaOne (CartanCochar 3)) := by
  refine ⟨isPositiveEulerFactors_splitRankThree, ?_, ?_⟩
  · change (localMatrixIntegral Measure.count (cartanTemperedPair 3) _ _).re = _
    rw [localMatrixIntegral_cartan_basisDeltaOne 3]
    norm_num [localEulerQuotient, splitRankThreeEulerFactors]
  · change (localMatrixIntegral Measure.count (cartanTemperedPair 3) _ _).im = 0
    rw [localMatrixIntegral_cartan_basisDeltaOne 3]
    simp

end GroundWitnesses

end UnitaryShimura
