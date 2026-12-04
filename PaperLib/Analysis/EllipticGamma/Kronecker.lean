module

public import PaperLib.Analysis.EllipticGamma.OddTheta
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Algebra.Ring.Periodic

/-!
# The Elliptic Kronecker Function, Weierstrass ℘ Product Identity, and Half-Period Basis

This module develops the elliptic Kronecker function
$\phi(u, z) = \frac{[u + z]\,[0]'}{[u]\,[z]}$ attached to the additive odd Jacobi theta
function `EllipticGamma.oddTheta`, together with its scaling, antisymmetry, symmetry,
quasi-periodicity, simple pole residue $1$ at $z = 0$, Fay's trisecant addition identity, its
product identity $\phi(u, z)\phi(-u, z) = \wp(z) - \wp(u)$ with Mathlib's Weierstrass $\wp$
function `PeriodPair.weierstrassP`, and the odd half-period basis
$(\varphi_1, \varphi_2, \varphi_3)$ used in elliptic Lax operators.

## Main declarations

* `EllipticGamma.kroneckerPhi`: the elliptic Kronecker function
  $\phi_{r,\tau}(u, z) = [u + z] [0]' / ([u] [z])$, with defining formula `kroneckerPhi_def`,
  symmetry `kroneckerPhi_comm`, scaling reduction `kroneckerPhi_scale`, joint negation
  `kroneckerPhi_neg`, quasi-periodicity in both arguments (`kroneckerPhi_add_period_snd`,
  `kroneckerPhi_add_quasiPeriod_snd`, `kroneckerPhi_add_period_fst`,
  `kroneckerPhi_add_quasiPeriod_fst`), zero locus `kroneckerPhi_eq_zero_iff`, holomorphy away from
  the period lattice (`analyticAt_kroneckerPhi`, `differentiableAt_kroneckerPhi`), simple pole
  residue `tendsto_mul_kroneckerPhi_zero`, and Fay's addition identity `kroneckerPhi_fay_addition`.
* `EllipticGamma.kroneckerPhi_one_mul_kroneckerPhi_neg`,
  `EllipticGamma.kroneckerPhi_mul_kroneckerPhi_neg`,
  `EllipticGamma.kroneckerPhi_mul_kroneckerPhi_neg_smul`: the Weierstrass $\wp$ product identity
  $\phi(u, z)\phi(-u, z) = \wp(z) - \wp(u)$ for unit and scaled period lattices.
* `EllipticGamma.kroneckerHalf₁`, `EllipticGamma.kroneckerHalf₂`, `EllipticGamma.kroneckerHalf₃`:
  the three half-period basis functions $\varphi_1(z) = \phi(r/2, z)$,
  $\varphi_2(z) = e^{\pi i z / r} \phi(r(1+\tau)/2, z)$, and
  $\varphi_3(z) = e^{\pi i z / r} \phi(r\tau/2, z)$, with non-lattice half-period lemmas, scale
  reductions, oddness (`kroneckerHalf₁_neg`, `kroneckerHalf₂_neg`, `kroneckerHalf₃_neg`),
  exact quasi-periodicity signs `(+, -, -)` and `(-, -, +)`, unit residues at $z = 0$, and
  Weierstrass $\wp$ square identities.
* `EllipticGamma.exists_kroneckerPhi_ne_zero_and_eq_zero`,
  `EllipticGamma.exists_kroneckerHalf_ne_zero_and_eq_zero`,
  `EllipticGamma.kroneckerPhi_fay_addition_witness`,
  `EllipticGamma.kroneckerPhi_weierstrassP_witness`: non-vacuity and non-tautology witnesses at
  $(r, \tau) = (1, i)$.
-/

public section

open Complex Filter Topology
open scoped PeriodPair Real

namespace EllipticGamma

/-! ### Elliptic Kronecker function -/

section KroneckerPhi

/-- The elliptic Kronecker function
$\phi_{r,\tau}(u, z) = \frac{[u + z]\,[0]'}{[u]\,[z]}$ associated with the additive odd
Jacobi theta function `oddTheta r τ`. -/
noncomputable def kroneckerPhi (r τ u z : ℂ) : ℂ :=
  oddTheta r τ (u + z) * deriv (oddTheta r τ) 0 / (oddTheta r τ u * oddTheta r τ z)

/-- Defining formula for `kroneckerPhi`. -/
theorem kroneckerPhi_def (r τ u z : ℂ) :
    kroneckerPhi r τ u z =
      oddTheta r τ (u + z) * deriv (oddTheta r τ) 0 / (oddTheta r τ u * oddTheta r τ z) := by
  rfl

/-- Symmetry of the elliptic Kronecker function in its two arguments:
$\phi_{r,\tau}(u, z) = \phi_{r,\tau}(z, u)$. -/
theorem kroneckerPhi_comm (r τ u z : ℂ) :
    kroneckerPhi r τ u z = kroneckerPhi r τ z u := by
  rw [kroneckerPhi_def, kroneckerPhi_def, add_comm u z, mul_comm (oddTheta r τ u)]

/-- Scale reduction $\phi_{r,\tau}(u, z) = r^{-1} \phi_{1,\tau}(u / r, z / r)$ for $r \ne 0$
and $\mathrm{Im}\,\tau > 0$. -/
theorem kroneckerPhi_scale {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u z : ℂ) :
    kroneckerPhi r τ u z = r⁻¹ * kroneckerPhi 1 τ (u / r) (z / r) := by
  have hderiv : deriv (oddTheta r τ) 0 = r⁻¹ * deriv (oddTheta 1 τ) 0 := by
    rw [(hasDerivAt_oddTheta_zero hr hτ).deriv, (hasDerivAt_oddTheta_zero one_ne_zero hτ).deriv]
    field_simp [hr]
  rw [kroneckerPhi_def, kroneckerPhi_def, oddTheta_scale hr, oddTheta_scale hr,
    oddTheta_scale hr, hderiv, add_div]
  simp only [div_eq_mul_inv]
  ring

/-- Joint negation antisymmetry $\phi_{r,\tau}(-u, -z) = -\phi_{r,\tau}(u, z)$ for all
$r, \tau, u, z \in \mathbb{C}$. -/
@[simp, grind =]
theorem kroneckerPhi_neg (r τ u z : ℂ) :
    kroneckerPhi r τ (-u) (-z) = -kroneckerPhi r τ u z := by
  rw [kroneckerPhi_def, kroneckerPhi_def, show -u + -z = -(u + z) by ring, oddTheta_neg,
    oddTheta_neg, oddTheta_neg]
  simp only [neg_mul, mul_neg, neg_neg, neg_div]

/-- Periodicity in the second variable: $\phi_{r,\tau}(u, z + r) = \phi_{r,\tau}(u, z)$ for
$r \ne 0$ and $\mathrm{Im}\,\tau > 0$. -/
theorem kroneckerPhi_add_period_snd {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u z : ℂ) :
    kroneckerPhi r τ u (z + r) = kroneckerPhi r τ u z := by
  rw [kroneckerPhi_def, kroneckerPhi_def, show u + (z + r) = (u + z) + r by ring,
    oddTheta_add_period hr hτ (u + z), oddTheta_add_period hr hτ z]
  simp only [neg_mul, mul_neg, neg_div_neg_eq]

/-- Quasi-periodicity in the second variable:
$\phi_{r,\tau}(u, z + r\tau) = e^{-2\pi i u / r} \phi_{r,\tau}(u, z)$ for $r \ne 0$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem kroneckerPhi_add_quasiPeriod_snd {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u z : ℂ) :
    kroneckerPhi r τ u (z + r * τ) = cexp (-2 * π * I * u / r) * kroneckerPhi r τ u z := by
  rw [kroneckerPhi_def, kroneckerPhi_def, show u + (z + r * τ) = (u + z) + r * τ by ring,
    oddTheta_add_quasiPeriod hr hτ (u + z), oddTheta_add_quasiPeriod hr hτ z]
  have hexp : cexp (-2 * π * I * (u + z) / r) =
      cexp (-2 * π * I * u / r) * cexp (-2 * π * I * z / r) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp [hr]
    ring
  have hfac : -cexp (-π * I * τ) * cexp (-2 * π * I * z / r) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (exp_ne_zero _)) (exp_ne_zero _)
  rw [hexp]
  calc (-cexp (-π * I * τ) * (cexp (-2 * π * I * u / r) * cexp (-2 * π * I * z / r)) *
          oddTheta r τ (u + z)) * deriv (oddTheta r τ) 0 /
        (oddTheta r τ u * (-cexp (-π * I * τ) * cexp (-2 * π * I * z / r) * oddTheta r τ z))
      = ((-cexp (-π * I * τ) * cexp (-2 * π * I * z / r)) *
          (cexp (-2 * π * I * u / r) * (oddTheta r τ (u + z) * deriv (oddTheta r τ) 0))) /
        ((-cexp (-π * I * τ) * cexp (-2 * π * I * z / r)) * (oddTheta r τ u * oddTheta r τ z)) := by
          ring
    _ = cexp (-2 * π * I * u / r) * (oddTheta r τ (u + z) * deriv (oddTheta r τ) 0) /
        (oddTheta r τ u * oddTheta r τ z) := mul_div_mul_left _ _ hfac
    _ = cexp (-2 * π * I * u / r) *
        (oddTheta r τ (u + z) * deriv (oddTheta r τ) 0 / (oddTheta r τ u * oddTheta r τ z)) := by
          ring

/-- Periodicity in the first variable: $\phi_{r,\tau}(u + r, z) = \phi_{r,\tau}(u, z)$ for
$r \ne 0$ and $\mathrm{Im}\,\tau > 0$. -/
theorem kroneckerPhi_add_period_fst {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u z : ℂ) :
    kroneckerPhi r τ (u + r) z = kroneckerPhi r τ u z := by
  rw [kroneckerPhi_comm, kroneckerPhi_add_period_snd hr hτ z u, kroneckerPhi_comm]

/-- Quasi-periodicity in the first variable:
$\phi_{r,\tau}(u + r\tau, z) = e^{-2\pi i z / r} \phi_{r,\tau}(u, z)$ for $r \ne 0$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem kroneckerPhi_add_quasiPeriod_fst {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u z : ℂ) :
    kroneckerPhi r τ (u + r * τ) z = cexp (-2 * π * I * z / r) * kroneckerPhi r τ u z := by
  rw [kroneckerPhi_comm, kroneckerPhi_add_quasiPeriod_snd hr hτ z u, kroneckerPhi_comm]

/-- Away from the poles $[u] = 0$ and $[z] = 0$, the Kronecker function vanishes if and only if
$[u + z] = 0$. -/
theorem kroneckerPhi_eq_zero_iff {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {u z : ℂ}
    (hu : oddTheta r τ u ≠ 0) (hz : oddTheta r τ z ≠ 0) :
    kroneckerPhi r τ u z = 0 ↔ oddTheta r τ (u + z) = 0 := by
  rw [kroneckerPhi_def, div_eq_zero_iff, mul_eq_zero]
  simp [deriv_oddTheta_zero_ne_zero hr hτ, mul_ne_zero hu hz]

/-- Nonvanishing criterion for `kroneckerPhi` away from its zeros and poles. -/
theorem kroneckerPhi_ne_zero {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {u z : ℂ}
    (huz : oddTheta r τ (u + z) ≠ 0) (hu : oddTheta r τ u ≠ 0) (hz : oddTheta r τ z ≠ 0) :
    kroneckerPhi r τ u z ≠ 0 :=
  (kroneckerPhi_eq_zero_iff hr hτ hu hz).not.mpr huz

/-- Analyticity of $z \mapsto \phi_{r,\tau}(u, z)$ wherever $[z] \ne 0$. -/
theorem analyticAt_kroneckerPhi {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {u z : ℂ}
    (hz : oddTheta r τ z ≠ 0) : AnalyticAt ℂ (kroneckerPhi r τ u) z := by
  have hθ := differentiable_oddTheta hr hτ
  have hfun : kroneckerPhi r τ u = fun w ↦
      oddTheta r τ (u + w) * deriv (oddTheta r τ) 0 / (oddTheta r τ u * oddTheta r τ w) :=
    funext (kroneckerPhi_def r τ u)
  rw [hfun]
  by_cases hu : oddTheta r τ u = 0
  · simp only [hu, zero_mul, div_zero]
    exact analyticAt_const
  · have hnum : AnalyticAt ℂ (fun w ↦ oddTheta r τ (u + w) * deriv (oddTheta r τ) 0) z :=
      ((hθ.comp (differentiable_const u |>.add differentiable_id)).analyticAt z).mul
        analyticAt_const
    have hden : AnalyticAt ℂ (fun w ↦ oddTheta r τ u * oddTheta r τ w) z :=
      analyticAt_const.mul (hθ.analyticAt z)
    exact hnum.div hden (mul_ne_zero hu hz)

/-- Differentiability of $z \mapsto \phi_{r,\tau}(u, z)$ wherever $[z] \ne 0$. -/
theorem differentiableAt_kroneckerPhi {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {u z : ℂ}
    (hz : oddTheta r τ z ≠ 0) : DifferentiableAt ℂ (kroneckerPhi r τ u) z :=
  (analyticAt_kroneckerPhi hr hτ hz).differentiableAt

/-- Simple pole residue at the origin: $z \phi_{r,\tau}(u, z) \to 1$ as $z \to 0$ along
$\mathcal{N}_{\ne}(0)$ whenever $r \ne 0$, $\mathrm{Im}\,\tau > 0$, and $[u] \ne 0$. -/
theorem tendsto_mul_kroneckerPhi_zero {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {u : ℂ}
    (hu : oddTheta r τ u ≠ 0) :
    Tendsto (fun z ↦ z * kroneckerPhi r τ u z) (𝓝[≠] 0) (𝓝 1) := by
  set θ := oddTheta r τ
  set g := dslope θ 0
  have hθdiff : Differentiable ℂ θ := differentiable_oddTheta hr hτ
  have hg_cont : ContinuousAt g 0 := continuousAt_dslope_same.mpr (hθdiff 0)
  have hg0 : g 0 = deriv θ 0 := dslope_same θ 0
  have hd0 : deriv θ 0 ≠ 0 := deriv_oddTheta_zero_ne_zero hr hτ
  have hq_cont : ContinuousAt (fun z ↦ θ (u + z) * deriv θ 0 / (θ u * g z)) 0 :=
    ((hθdiff.continuous.continuousAt.comp (continuousAt_const.add continuousAt_id)).mul
      continuousAt_const).div (continuousAt_const.mul hg_cont) (by
        rw [hg0]
        exact mul_ne_zero hu hd0)
  have hval : θ (u + 0) * deriv θ 0 / (θ u * g 0) = 1 := by
    rw [add_zero, hg0]
    exact div_self (mul_ne_zero hu hd0)
  have hlim : Tendsto (fun z ↦ θ (u + z) * deriv θ 0 / (θ u * g z)) (𝓝[≠] 0) (𝓝 1) :=
    hval ▸ hq_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  have hθz : oddTheta r τ z = z * g z := by
    simpa [g, θ, smul_eq_mul, sub_zero] using (sub_smul_dslope_of_zero (oddTheta_zero r τ) z).symm
  rw [kroneckerPhi_def, hθz]
  calc θ (u + z) * deriv θ 0 / (θ u * g z)
      = (z * (θ (u + z) * deriv θ 0)) / (z * (θ u * g z)) := (mul_div_mul_left _ _ hz).symm
    _ = z * (oddTheta r τ (u + z) * deriv (oddTheta r τ) 0 / (oddTheta r τ u * (z * g z))) := by
        dsimp only [θ]
        ring

/-- **Fay's trisecant addition identity** for the elliptic Kronecker function: for $r \ne 0$,
$\mathrm{Im}\,\tau > 0$, and $u_1, u_2, z_1, z_2 \in \mathbb{C}$ such that
$[u_1], [u_2], [u_1 + u_2], [z_1], [z_2], [z_1 - z_2]$ are all nonzero,
$\phi(u_1, z_1) \phi(u_2, z_2) = \phi(u_1 + u_2, z_1) \phi(u_2, z_2 - z_1) +
\phi(u_1 + u_2, z_2) \phi(u_1, z_1 - z_2)$. -/
theorem kroneckerPhi_fay_addition {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {u₁ u₂ z₁ z₂ : ℂ}
    (hu₁ : oddTheta r τ u₁ ≠ 0) (hu₂ : oddTheta r τ u₂ ≠ 0)
    (hu₁₂ : oddTheta r τ (u₁ + u₂) ≠ 0) (hz₁ : oddTheta r τ z₁ ≠ 0)
    (hz₂ : oddTheta r τ z₂ ≠ 0) (hz₁₂ : oddTheta r τ (z₁ - z₂) ≠ 0) :
    kroneckerPhi r τ u₁ z₁ * kroneckerPhi r τ u₂ z₂ =
      kroneckerPhi r τ (u₁ + u₂) z₁ * kroneckerPhi r τ u₂ (z₂ - z₁) +
        kroneckerPhi r τ (u₁ + u₂) z₂ * kroneckerPhi r τ u₁ (z₁ - z₂) := by
  have hriem := oddTheta_riemann_addition hr hτ
    ((u₁ + u₂ + z₁ + z₂) / 2) ((u₁ - u₂ + z₁ - z₂) / 2)
    ((u₁ + u₂ + z₁ - z₂) / 2) ((u₁ + u₂ - z₁ + z₂) / 2)
  have h1 : (u₁ + u₂ + z₁ + z₂) / 2 + (u₁ - u₂ + z₁ - z₂) / 2 = u₁ + z₁ := by ring
  have h2 : (u₁ + u₂ + z₁ + z₂) / 2 - (u₁ - u₂ + z₁ - z₂) / 2 = u₂ + z₂ := by ring
  have h3 : (u₁ + u₂ + z₁ - z₂) / 2 + (u₁ + u₂ - z₁ + z₂) / 2 = u₁ + u₂ := by ring
  have h4 : (u₁ + u₂ + z₁ - z₂) / 2 - (u₁ + u₂ - z₁ + z₂) / 2 = z₁ - z₂ := by ring
  have h5 : (u₁ + u₂ + z₁ + z₂) / 2 + (u₁ + u₂ + z₁ - z₂) / 2 = u₁ + u₂ + z₁ := by ring
  have h6 : (u₁ + u₂ + z₁ + z₂) / 2 - (u₁ + u₂ + z₁ - z₂) / 2 = z₂ := by ring
  have h7 : (u₁ - u₂ + z₁ - z₂) / 2 + (u₁ + u₂ - z₁ + z₂) / 2 = u₁ := by ring
  have h8 : (u₁ - u₂ + z₁ - z₂) / 2 - (u₁ + u₂ - z₁ + z₂) / 2 = -(u₂ + (z₂ - z₁)) := by ring
  have h9 : (u₁ + u₂ + z₁ + z₂) / 2 + (u₁ + u₂ - z₁ + z₂) / 2 = u₁ + u₂ + z₂ := by ring
  have h10 : (u₁ + u₂ + z₁ + z₂) / 2 - (u₁ + u₂ - z₁ + z₂) / 2 = z₁ := by ring
  have h11 : (u₁ - u₂ + z₁ - z₂) / 2 + (u₁ + u₂ + z₁ - z₂) / 2 = u₁ + (z₁ - z₂) := by ring
  have h12 : (u₁ - u₂ + z₁ - z₂) / 2 - (u₁ + u₂ + z₁ - z₂) / 2 = -u₂ := by ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    oddTheta_neg r τ (u₂ + (z₂ - z₁)), oddTheta_neg r τ u₂] at hriem
  have hneg : oddTheta r τ (z₂ - z₁) = -oddTheta r τ (z₁ - z₂) := by
    rw [show z₂ - z₁ = -(z₁ - z₂) by ring, oddTheta_neg]
  rw [kroneckerPhi_def, kroneckerPhi_def, kroneckerPhi_def, kroneckerPhi_def, kroneckerPhi_def,
    kroneckerPhi_def, hneg]
  field_simp [hu₁, hu₂, hu₁₂, hz₁, hz₂, hz₁₂]
  linear_combination (deriv (oddTheta r τ) 0) ^ 2 * hriem

end KroneckerPhi

/-! ### Weierstrass ℘ product identity -/

section WeierstrassP

/-- Vanishing of `oddTheta 1 τ` coincides with membership in the period lattice
`(UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice`. -/
theorem oddTheta_one_eq_zero_iff_mem_lattice {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    oddTheta 1 τ u = 0 ↔ u ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [oddTheta_eq_zero_iff one_ne_zero hτ u, PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  exact ⟨fun ⟨m, n, h⟩ ↦ ⟨n, m, by linear_combination -h⟩,
    fun ⟨n, m, h⟩ ↦ ⟨m, n, by linear_combination -h⟩⟩

/-- Vanishing of `oddTheta r τ` coincides with membership in the rescaled period lattice
`r • (ℤ τ + ℤ)` for $r \ne 0$ and $\mathrm{Im}\,\tau > 0$. -/
theorem oddTheta_eq_zero_iff_mem_smul_lattice {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (u : ℂ) :
    oddTheta r τ u = 0 ↔
      u ∈ (Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  rw [oddTheta_scale hr, oddTheta_one_eq_zero_iff_mem_lattice hτ]
  have hu : u = ((Units.mk0 r hr : ℂˣ) : ℂ) * (u / r) := by
    simp [mul_div_cancel₀ _ hr]
  conv_rhs => rw [hu, PeriodPair.mul_mem_lattice_smul_iff]

/-- **Weierstrass $\wp$ product identity** at scale $r = 1$: for $\mathrm{Im}\,\tau > 0$ and
$u, z \notin \Lambda = \mathbb{Z}\tau + \mathbb{Z}$,
$\phi_{1,\tau}(u, z)\,\phi_{1,\tau}(-u, z) = \wp(z; \Lambda) - \wp(u; \Lambda)$. -/
theorem kroneckerPhi_one_mul_kroneckerPhi_neg {τ : ℂ} (hτ : 0 < τ.im) {u z : ℂ}
    (hu : u ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz : z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerPhi 1 τ u z * kroneckerPhi 1 τ (-u) z =
      ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] z - ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] u := by
  set L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  set θ := oddTheta 1 τ
  set d := deriv θ 0
  set g := dslope θ 0
  have hθdiff : Differentiable ℂ θ := differentiable_oddTheta one_ne_zero hτ
  have hd0 : d ≠ 0 := deriv_oddTheta_zero_ne_zero one_ne_zero hτ
  have hθ_iff : ∀ x, θ x = 0 ↔ x ∈ L.lattice := oddTheta_one_eq_zero_iff_mem_lattice hτ
  have hθ_neg : ∀ w, θ (-w) = -θ w := oddTheta_neg 1 τ
  have hθ_zero : θ 0 = 0 := oddTheta_zero 1 τ
  have hθu : θ u ≠ 0 := fun h ↦ hu ((hθ_iff u).mp h)
  have hθnegu : θ (-u) ≠ 0 := by
    rw [hθ_neg]
    exact neg_ne_zero.mpr hθu
  have hg_neg : ∀ x : ℂ, g (-x) = g x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simp only [g, dslope_of_ne _ hx, dslope_of_ne _ (neg_ne_zero.mpr hx), slope_def_field,
        sub_zero]
      rw [hθ_neg, hθ_zero]
      ring
  have hθ_eq_mul_g : ∀ x : ℂ, θ x = x * g x := fun x ↦ by
    simpa [g, smul_eq_mul, sub_zero] using (sub_smul_dslope_of_zero (oddTheta_zero 1 τ) x).symm
  have hg_an : AnalyticAt ℂ g 0 := (hθdiff.analyticAt 0).dslope 0
  have hg0 : g 0 = d := dslope_same θ 0
  let t : ℂ → ℂ := fun x ↦
    θ (u + x) * θ (-u + x) * d ^ 2 / (θ u * θ (-u) * g x ^ 2)
  have ht_an : AnalyticAt ℂ t 0 := by
    have hnum : AnalyticAt ℂ (fun x ↦ θ (u + x) * θ (-u + x) * d ^ 2) 0 :=
      (((hθdiff.comp (differentiable_const u |>.add differentiable_id)).analyticAt 0).mul
        ((hθdiff.comp (differentiable_const (-u) |>.add differentiable_id)).analyticAt 0)).mul
        analyticAt_const
    have hden : AnalyticAt ℂ (fun x ↦ θ u * θ (-u) * g x ^ 2) 0 :=
      analyticAt_const.mul (hg_an.pow 2)
    have hden0 : θ u * θ (-u) * g 0 ^ 2 ≠ 0 := by
      rw [hg0]
      exact mul_ne_zero (mul_ne_zero hθu hθnegu) (pow_ne_zero 2 hd0)
    exact hnum.div hden hden0
  have ht0 : t 0 = 1 := by
    simp only [t, add_zero, hg0]
    exact div_self (mul_ne_zero (mul_ne_zero hθu hθnegu) (pow_ne_zero 2 hd0))
  have ht_neg : ∀ x : ℂ, t (-x) = t x := fun x ↦ by
    simp only [t, hg_neg]
    have hprod : θ (u + -x) * θ (-u + -x) = θ (u + x) * θ (-u + x) := by
      rw [show u + -x = -(-u + x) by ring, show -u + -x = -(u + x) by ring, hθ_neg, hθ_neg]
      ring
    rw [hprod]
  have hdt0 : deriv t 0 = 0 := by
    have ht0' : HasDerivAt t (deriv t 0) (-(0 : ℂ)) := by
      simpa only [neg_zero] using ht_an.differentiableAt.hasDerivAt
    have hd1 : HasDerivAt (fun x ↦ t (-x)) (deriv t 0 * (-1)) 0 :=
      ht0'.comp (0 : ℂ) (hasDerivAt_neg 0)
    have hd2 : HasDerivAt (fun x ↦ t (-x)) (deriv t 0) 0 := by
      simpa [funext ht_neg] using ht_an.differentiableAt.hasDerivAt
    have heq := hd1.unique hd2
    linear_combination -heq / 2
  set q₁ : ℂ → ℂ := dslope t 0
  set q₂ : ℂ → ℂ := dslope q₁ 0
  have hq₁0 : q₁ 0 = 0 := by
    dsimp only [q₁]
    rw [dslope_same, hdt0]
  have hq₂_an : AnalyticAt ℂ q₂ 0 := (ht_an.dslope 0).dslope 0
  have ht_sub_one : ∀ x : ℂ, x ^ 2 * q₂ x = t x - 1 := fun x ↦ by
    have h₂ : x * q₂ x = q₁ x := by
      simpa [q₂, hq₁0, smul_eq_mul, sub_zero] using sub_smul_dslope q₁ 0 x
    have h₁ : x * q₁ x = t x - 1 := by
      simpa [q₁, ht0, smul_eq_mul, sub_zero] using sub_smul_dslope t 0 x
    calc x ^ 2 * q₂ x = x * (x * q₂ x) := by ring
      _ = x * q₁ x := by rw [h₂]
      _ = t x - 1 := h₁
  have hprod_off : ∀ x ∉ L.lattice,
      kroneckerPhi 1 τ u x * kroneckerPhi 1 τ (-u) x = 1 / x ^ 2 + q₂ x := fun x hx ↦ by
    have hθx : θ x ≠ 0 := fun h ↦ hx ((hθ_iff x).mp h)
    have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ L.lattice.zero_mem)
    have hgx : g x ≠ 0 := fun h ↦ by
      have h0 := hθ_eq_mul_g x
      rw [h, mul_zero] at h0
      exact hθx h0
    have hkr : kroneckerPhi 1 τ u x * kroneckerPhi 1 τ (-u) x = t x / x ^ 2 := by
      rw [kroneckerPhi_def, kroneckerPhi_def]
      dsimp only [t]
      rw [show oddTheta 1 τ = θ from rfl, show deriv θ 0 = d from rfl, hθ_eq_mul_g x]
      field_simp [hθu, hθnegu, hx0, hgx]
    rw [hkr, show t x = 1 + x ^ 2 * q₂ x by linear_combination (ht_sub_one x).symm]
    field_simp [hx0]
  classical
  let H : ℂ → ℂ := fun x ↦
    if x ∈ L.lattice then q₂ 0 else kroneckerPhi 1 τ u x * kroneckerPhi 1 τ (-u) x - ℘[L] x
  have hper₁ : Function.Periodic H 1 := fun x ↦ by
    have h1L : (1 : ℂ) ∈ L.lattice := by
      simpa [L, UpperHalfPlane.periodPair_ω₂] using L.ω₂_mem_lattice
    simp only [H, L.lattice.add_mem_iff_left h1L, kroneckerPhi_add_period_snd one_ne_zero hτ,
      L.weierstrassP_add_coe _ ⟨1, h1L⟩]
  have hperτ : Function.Periodic H τ := fun x ↦ by
    have hτL : τ ∈ L.lattice := by
      simpa [L, UpperHalfPlane.periodPair_ω₁] using L.ω₁_mem_lattice
    have hmul : cexp (-2 * π * I * u / 1) * cexp (-2 * π * I * (-u) / 1) = 1 := by
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring
    simp only [H, L.lattice.add_mem_iff_left hτL]
    split_ifs with hx
    · rfl
    · rw [show x + τ = x + 1 * τ by ring, kroneckerPhi_add_quasiPeriod_snd one_ne_zero hτ u x,
        kroneckerPhi_add_quasiPeriod_snd one_ne_zero hτ (-u) x,
        show x + 1 * τ = x + τ by ring, L.weierstrassP_add_coe x ⟨τ, hτL⟩]
      calc (cexp (-2 * π * I * u / 1) * kroneckerPhi 1 τ u x) *
              (cexp (-2 * π * I * (-u) / 1) * kroneckerPhi 1 τ (-u) x) - ℘[L] x
          = (cexp (-2 * π * I * u / 1) * cexp (-2 * π * I * (-u) / 1)) *
              (kroneckerPhi 1 τ u x * kroneckerPhi 1 τ (-u) x) - ℘[L] x := by ring
        _ = kroneckerPhi 1 τ u x * kroneckerPhi 1 τ (-u) x - ℘[L] x := by rw [hmul, one_mul]
  have hperL : ∀ w ∈ L.lattice, Function.Periodic H w := fun w hw ↦ by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    simpa [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] using
      hperτ.int_mul_add_int_mul hper₁ m n
  have hH0 : DifferentiableAt ℂ H 0 := by
    have hdiff : DifferentiableAt ℂ (fun x ↦ q₂ x - ℘[L - (0 : ℂ)] x) 0 :=
      (hq₂_an.sub (L.analyticAt_weierstrassPExcept 0)).differentiableAt
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with x hx
    simp only [Set.mem_compl_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, not_and,
      Decidable.not_not] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [H, L.lattice.zero_mem]
    · have hxnL : x ∉ L.lattice := fun h ↦ hx0 (hx h)
      have h℘ : ℘[L] x = ℘[L - (0 : ℂ)] x + 1 / x ^ 2 := by
        have hadd := L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩ x
        simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          div_zero] at hadd
        exact hadd.symm
      simp only [H, hxnL, ↓reduceIte, hprod_off x hxnL, h℘]
      ring
  have hHoff : ∀ x ∉ L.lattice, DifferentiableAt ℂ H x := fun x hx ↦ by
    have hθx : θ x ≠ 0 := fun h ↦ hx ((hθ_iff x).mp h)
    have hdiff_k : DifferentiableAt ℂ (fun y ↦ kroneckerPhi 1 τ u y * kroneckerPhi 1 τ (-u) y) x :=
      (differentiableAt_kroneckerPhi one_ne_zero hτ hθx).mul
        (differentiableAt_kroneckerPhi one_ne_zero hτ hθx)
    have hdiff_p : DifferentiableAt ℂ ℘[L] x :=
      L.differentiableOn_weierstrassP.differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hx)
    refine (hdiff_k.sub hdiff_p).congr_of_eventuallyEq ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with y hy
    simp only [H, Pi.sub_apply]
    exact ite_eq_right fun h ↦ (hy h).elim
  have hHdiff : Differentiable ℂ H := L.differentiable_of_periodic hperL hH0 hHoff
  have hconst : H z = H u := hHdiff.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice H hHdiff.continuous
      (fun w l hl ↦ hperL l hl w)).isBounded z u
  have hHu : H u = -℘[L] u := by
    have h0 : kroneckerPhi 1 τ (-u) u = 0 := by
      rw [kroneckerPhi_def, neg_add_cancel, oddTheta_zero, zero_mul, zero_div]
    simp [H, hu, h0]
  have hHz : H z = kroneckerPhi 1 τ u z * kroneckerPhi 1 τ (-u) z - ℘[L] z := by
    simp [H, hz]
  rw [hHz, hHu] at hconst
  linear_combination hconst

/-- **Weierstrass $\wp$ product identity** for scale $r \ne 0$ and $\mathrm{Im}\,\tau > 0$: for
$u / r, z / r \notin \Lambda = \mathbb{Z}\tau + \mathbb{Z}$,
$\phi_{r,\tau}(u, z)\,\phi_{r,\tau}(-u, z) = r^{-2} (\wp(z/r; \Lambda) - \wp(u/r; \Lambda))$. -/
theorem kroneckerPhi_mul_kroneckerPhi_neg {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {u z : ℂ}
    (hu : u / r ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz : z / r ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerPhi r τ u z * kroneckerPhi r τ (-u) z =
      (r ^ 2)⁻¹ * (℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (z / r) -
        ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (u / r)) := by
  rw [kroneckerPhi_scale hr hτ u z, kroneckerPhi_scale hr hτ (-u) z, neg_div]
  have h1 := kroneckerPhi_one_mul_kroneckerPhi_neg hτ hu hz
  calc (r⁻¹ * kroneckerPhi 1 τ (u / r) (z / r)) * (r⁻¹ * kroneckerPhi 1 τ (-(u / r)) (z / r))
      = (r⁻¹ * r⁻¹) * (kroneckerPhi 1 τ (u / r) (z / r) * kroneckerPhi 1 τ (-(u / r)) (z / r)) := by
          ring
    _ = (r ^ 2)⁻¹ * (℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (z / r) -
          ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (u / r)) := by
          rw [h1]
          ring

private theorem div_notMem_of_notMem_smul {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    z / r ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  set L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  set c : ℂˣ := Units.mk0 r hr
  intro h
  apply hz
  simpa [c, mul_div_cancel₀ _ hr] using (L.mul_mem_lattice_smul_iff c (x := z / r)).mpr h

/-- **Weierstrass $\wp$ product identity** in terms of the rescaled period pair
$r \cdot (\mathbb{Z}\tau + \mathbb{Z})$ for $r \ne 0$ and $\mathrm{Im}\,\tau > 0$. -/
theorem kroneckerPhi_mul_kroneckerPhi_neg_smul {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {u z : ℂ}
    (hu : u ∉ (Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz : z ∉ (Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerPhi r τ u z * kroneckerPhi r τ (-u) z =
      ℘[Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩] z -
        ℘[Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩] u := by
  set L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  set c : ℂˣ := Units.mk0 r hr
  have hu' : u / r ∉ L.lattice := div_notMem_of_notMem_smul hr hτ hu
  have hz' : z / r ∉ L.lattice := div_notMem_of_notMem_smul hr hτ hz
  have hpz : ℘[c • L] z = ℘[L] (z / r) / r ^ 2 := by
    simpa [c, mul_div_cancel₀ _ hr] using (L.weierstrassP_smul c (z / r))
  have hpu : ℘[c • L] u = ℘[L] (u / r) / r ^ 2 := by
    simpa [c, mul_div_cancel₀ _ hr] using (L.weierstrassP_smul c (u / r))
  rw [kroneckerPhi_mul_kroneckerPhi_neg hr hτ hu' hz', hpz, hpu]
  ring

end WeierstrassP

/-! ### Half-period Kronecker basis -/

section HalfPeriodBasis

/-- The first half-period $1 / 2$ does not belong to $\mathbb{Z}\tau + \mathbb{Z}$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem one_div_two_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  simpa [UpperHalfPlane.periodPair_ω₂] using
    (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₂_div_two_notMem_lattice

/-- The diagonal half-period $(1 + \tau) / 2$ does not belong to $\mathbb{Z}\tau + \mathbb{Z}$
for $\mathrm{Im}\,\tau > 0$. -/
theorem one_add_div_two_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) :
    ((1 + τ) / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  set L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)
  rw [show ((1 + τ) / 2 : ℂ) = ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ by
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    push_cast
    ring]
  exact h

/-- The modular half-period $\tau / 2$ does not belong to $\mathbb{Z}\tau + \mathbb{Z}$ for
$\mathrm{Im}\,\tau > 0$. -/
theorem div_two_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) :
    (τ / 2 : ℂ) ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  simpa [UpperHalfPlane.periodPair_ω₁] using
    (UpperHalfPlane.periodPair ⟨τ, hτ⟩).ω₁_div_two_notMem_lattice

/-- Nonvanishing of `oddTheta r τ` at the diagonal half-period $r (1 + \tau) / 2$ for $r \ne 0$
and $\mathrm{Im}\,\tau > 0$. -/
theorem oddTheta_ne_zero_half_sum_period {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    oddTheta r τ (r * (1 + τ) / 2) ≠ 0 := by
  rw [oddTheta_scale hr, ne_eq, oddTheta_one_eq_zero_iff_mem_lattice hτ,
    show r * (1 + τ) / 2 / r = (1 + τ) / 2 by field_simp [hr]]
  exact one_add_div_two_notMem_lattice hτ

/-- Nonvanishing of `oddTheta r τ` at the modular half-period $r \tau / 2$ for $r \ne 0$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem oddTheta_ne_zero_half_quasiPeriod {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    oddTheta r τ (r * τ / 2) ≠ 0 := by
  rw [oddTheta_scale hr, ne_eq, oddTheta_one_eq_zero_iff_mem_lattice hτ,
    show r * τ / 2 / r = τ / 2 by field_simp [hr]]
  exact div_two_notMem_lattice hτ

/-- First half-period Kronecker basis function
$\varphi_1(z) = \phi_{r,\tau}(r / 2, z)$. -/
noncomputable def kroneckerHalf₁ (r τ z : ℂ) : ℂ :=
  kroneckerPhi r τ (r / 2) z

/-- Defining formula for `kroneckerHalf₁`. -/
theorem kroneckerHalf₁_def (r τ z : ℂ) :
    kroneckerHalf₁ r τ z = kroneckerPhi r τ (r / 2) z := by
  rfl

/-- Second half-period Kronecker basis function
$\varphi_2(z) = e^{\pi i z / r} \phi_{r,\tau}(r (1 + \tau) / 2, z)$. -/
noncomputable def kroneckerHalf₂ (r τ z : ℂ) : ℂ :=
  cexp (π * I * z / r) * kroneckerPhi r τ (r * (1 + τ) / 2) z

/-- Defining formula for `kroneckerHalf₂`. -/
theorem kroneckerHalf₂_def (r τ z : ℂ) :
    kroneckerHalf₂ r τ z = cexp (π * I * z / r) * kroneckerPhi r τ (r * (1 + τ) / 2) z := by
  rfl

/-- Third half-period Kronecker basis function
$\varphi_3(z) = e^{\pi i z / r} \phi_{r,\tau}(r \tau / 2, z)$. -/
noncomputable def kroneckerHalf₃ (r τ z : ℂ) : ℂ :=
  cexp (π * I * z / r) * kroneckerPhi r τ (r * τ / 2) z

/-- Defining formula for `kroneckerHalf₃`. -/
theorem kroneckerHalf₃_def (r τ z : ℂ) :
    kroneckerHalf₃ r τ z = cexp (π * I * z / r) * kroneckerPhi r τ (r * τ / 2) z := by
  rfl

/-- Scale reduction for `kroneckerHalf₁`:
$\varphi_1(z; r, \tau) = r^{-1} \varphi_1(z / r; 1, \tau)$. -/
theorem kroneckerHalf₁_scale {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₁ r τ z = r⁻¹ * kroneckerHalf₁ 1 τ (z / r) := by
  rw [kroneckerHalf₁_def, kroneckerHalf₁_def, kroneckerPhi_scale hr hτ,
    show (r / 2) / r = 1 / 2 by field_simp [hr]]

/-- Scale reduction for `kroneckerHalf₂`:
$\varphi_2(z; r, \tau) = r^{-1} \varphi_2(z / r; 1, \tau)$. -/
theorem kroneckerHalf₂_scale {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₂ r τ z = r⁻¹ * kroneckerHalf₂ 1 τ (z / r) := by
  rw [kroneckerHalf₂_def, kroneckerHalf₂_def, kroneckerPhi_scale hr hτ,
    show r * (1 + τ) / 2 / r = 1 * (1 + τ) / 2 by field_simp [hr],
    show π * I * (z / r) / 1 = π * I * z / r by ring]
  ring

/-- Scale reduction for `kroneckerHalf₃`:
$\varphi_3(z; r, \tau) = r^{-1} \varphi_3(z / r; 1, \tau)$. -/
theorem kroneckerHalf₃_scale {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₃ r τ z = r⁻¹ * kroneckerHalf₃ 1 τ (z / r) := by
  rw [kroneckerHalf₃_def, kroneckerHalf₃_def, kroneckerPhi_scale hr hτ,
    show r * τ / 2 / r = 1 * τ / 2 by field_simp [hr],
    show π * I * (z / r) / 1 = π * I * z / r by ring]
  ring

/-- Oddness of `kroneckerHalf₁`: $\varphi_1(-z) = -\varphi_1(z)$ for $r \ne 0$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem kroneckerHalf₁_neg {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₁ r τ (-z) = -kroneckerHalf₁ r τ z := by
  rw [kroneckerHalf₁_def, kroneckerHalf₁_def]
  have hneg : kroneckerPhi r τ (r / 2) (-z) = -kroneckerPhi r τ (-(r / 2)) z := by
    simpa only [neg_neg] using kroneckerPhi_neg r τ (-(r / 2)) z
  have hshift : kroneckerPhi r τ (r / 2) z = kroneckerPhi r τ (-(r / 2)) z := by
    conv_lhs => rw [show r / 2 = -(r / 2) + r by ring]
    exact kroneckerPhi_add_period_fst hr hτ _ _
  rw [hneg, hshift]

/-- Oddness of `kroneckerHalf₂`: $\varphi_2(-z) = -\varphi_2(z)$ for $r \ne 0$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem kroneckerHalf₂_neg {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₂ r τ (-z) = -kroneckerHalf₂ r τ z := by
  rw [kroneckerHalf₂_def, kroneckerHalf₂_def]
  have hshift : kroneckerPhi r τ (r * (1 + τ) / 2) z =
      cexp (-2 * π * I * z / r) * kroneckerPhi r τ (-(r * (1 + τ) / 2)) z := by
    conv_lhs => rw [show r * (1 + τ) / 2 = (-(r * (1 + τ) / 2) + r) + r * τ by ring]
    rw [kroneckerPhi_add_quasiPeriod_fst hr hτ, kroneckerPhi_add_period_fst hr hτ]
  have hneg : kroneckerPhi r τ (r * (1 + τ) / 2) (-z) =
      -kroneckerPhi r τ (-(r * (1 + τ) / 2)) z := by
    simpa only [neg_neg] using kroneckerPhi_neg r τ (-(r * (1 + τ) / 2)) z
  have hexp : cexp (π * I * (-z) / r) =
      cexp (π * I * z / r) * cexp (-2 * π * I * z / r) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hneg, hexp, hshift]
  ring

/-- Oddness of `kroneckerHalf₃`: $\varphi_3(-z) = -\varphi_3(z)$ for $r \ne 0$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem kroneckerHalf₃_neg {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₃ r τ (-z) = -kroneckerHalf₃ r τ z := by
  rw [kroneckerHalf₃_def, kroneckerHalf₃_def]
  have hshift : kroneckerPhi r τ (r * τ / 2) z =
      cexp (-2 * π * I * z / r) * kroneckerPhi r τ (-(r * τ / 2)) z := by
    conv_lhs => rw [show r * τ / 2 = -(r * τ / 2) + r * τ by ring]
    exact kroneckerPhi_add_quasiPeriod_fst hr hτ _ _
  have hneg : kroneckerPhi r τ (r * τ / 2) (-z) = -kroneckerPhi r τ (-(r * τ / 2)) z := by
    simpa only [neg_neg] using kroneckerPhi_neg r τ (-(r * τ / 2)) z
  have hexp : cexp (π * I * (-z) / r) =
      cexp (π * I * z / r) * cexp (-2 * π * I * z / r) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hneg, hexp, hshift]
  ring

private theorem exp_pi_I_add_period_div {r : ℂ} (hr : r ≠ 0) (z : ℂ) :
    cexp (π * I * (z + r) / r) = -cexp (π * I * z / r) := by
  rw [show π * I * (z + r) / r = π * I * z / r + π * I by field_simp [hr],
    Complex.exp_add, exp_pi_mul_I]
  ring

/-- Periodicity of `kroneckerHalf₁` under $z \mapsto z + r$: $\varphi_1(z + r) = +\varphi_1(z)$. -/
theorem kroneckerHalf₁_add_period {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₁ r τ (z + r) = kroneckerHalf₁ r τ z :=
  kroneckerPhi_add_period_snd hr hτ (r / 2) z

/-- Anti-periodicity of `kroneckerHalf₂` under $z \mapsto z + r$:
$\varphi_2(z + r) = -\varphi_2(z)$. -/
theorem kroneckerHalf₂_add_period {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₂ r τ (z + r) = -kroneckerHalf₂ r τ z := by
  rw [kroneckerHalf₂_def, kroneckerHalf₂_def, exp_pi_I_add_period_div hr,
    kroneckerPhi_add_period_snd hr hτ]
  ring

/-- Anti-periodicity of `kroneckerHalf₃` under $z \mapsto z + r$:
$\varphi_3(z + r) = -\varphi_3(z)$. -/
theorem kroneckerHalf₃_add_period {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₃ r τ (z + r) = -kroneckerHalf₃ r τ z := by
  rw [kroneckerHalf₃_def, kroneckerHalf₃_def, exp_pi_I_add_period_div hr,
    kroneckerPhi_add_period_snd hr hτ]
  ring

/-- Anti-periodicity of `kroneckerHalf₁` under $z \mapsto z + r\tau$:
$\varphi_1(z + r\tau) = -\varphi_1(z)$. -/
theorem kroneckerHalf₁_add_quasiPeriod {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₁ r τ (z + r * τ) = -kroneckerHalf₁ r τ z := by
  rw [kroneckerHalf₁_def, kroneckerHalf₁_def, kroneckerPhi_add_quasiPeriod_snd hr hτ,
    show -2 * π * I * (r / 2) / r = -(π * I) by field_simp [hr],
    Complex.exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  ring

/-- Anti-periodicity of `kroneckerHalf₂` under $z \mapsto z + r\tau$:
$\varphi_2(z + r\tau) = -\varphi_2(z)$. -/
theorem kroneckerHalf₂_add_quasiPeriod {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₂ r τ (z + r * τ) = -kroneckerHalf₂ r τ z := by
  rw [kroneckerHalf₂_def, kroneckerHalf₂_def, kroneckerPhi_add_quasiPeriod_snd hr hτ]
  have hexp : cexp (π * I * (z + r * τ) / r) * cexp (-2 * π * I * (r * (1 + τ) / 2) / r) =
      -cexp (π * I * z / r) := by
    rw [← Complex.exp_add,
      show π * I * (z + r * τ) / r + -2 * π * I * (r * (1 + τ) / 2) / r =
        π * I * z / r + -(π * I) by field_simp [hr]; ring,
      Complex.exp_add, Complex.exp_neg, exp_pi_mul_I]
    ring
  rw [← mul_assoc, hexp]
  ring

/-- Periodicity of `kroneckerHalf₃` under $z \mapsto z + r\tau$:
$\varphi_3(z + r\tau) = +\varphi_3(z)$. -/
theorem kroneckerHalf₃_add_quasiPeriod {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    kroneckerHalf₃ r τ (z + r * τ) = kroneckerHalf₃ r τ z := by
  rw [kroneckerHalf₃_def, kroneckerHalf₃_def, kroneckerPhi_add_quasiPeriod_snd hr hτ]
  have hexp : cexp (π * I * (z + r * τ) / r) * cexp (-2 * π * I * (r * τ / 2) / r) =
      cexp (π * I * z / r) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp [hr]
    ring
  rw [← mul_assoc, hexp]

/-- Simple pole residue $1$ at the origin for `kroneckerHalf₁`:
$z \varphi_1(z) \to 1$ as $z \to 0$ along $\mathcal{N}_{\ne}(0)$. -/
theorem tendsto_mul_kroneckerHalf₁_zero {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    Tendsto (fun z ↦ z * kroneckerHalf₁ r τ z) (𝓝[≠] 0) (𝓝 1) :=
  tendsto_mul_kroneckerPhi_zero hr hτ (oddTheta_ne_zero_half_period hr hτ)

private theorem tendsto_exp_mul_kroneckerPhi_zero {r τ u : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im)
    (hu : oddTheta r τ u ≠ 0) :
    Tendsto (fun z ↦ z * (cexp (π * I * z / r) * kroneckerPhi r τ u z)) (𝓝[≠] 0) (𝓝 1) := by
  have hexp : Tendsto (fun z : ℂ ↦ cexp (π * I * z / r)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun z : ℂ ↦ cexp (π * I * z / r)) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [one_mul, mul_left_comm] using
    hexp.mul (tendsto_mul_kroneckerPhi_zero hr hτ hu)

/-- Simple pole residue $1$ at the origin for `kroneckerHalf₂`:
$z \varphi_2(z) \to 1$ as $z \to 0$ along $\mathcal{N}_{\ne}(0)$. -/
theorem tendsto_mul_kroneckerHalf₂_zero {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    Tendsto (fun z ↦ z * kroneckerHalf₂ r τ z) (𝓝[≠] 0) (𝓝 1) :=
  tendsto_exp_mul_kroneckerPhi_zero hr hτ (oddTheta_ne_zero_half_sum_period hr hτ)

/-- Simple pole residue $1$ at the origin for `kroneckerHalf₃`:
$z \varphi_3(z) \to 1$ as $z \to 0$ along $\mathcal{N}_{\ne}(0)$. -/
theorem tendsto_mul_kroneckerHalf₃_zero {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    Tendsto (fun z ↦ z * kroneckerHalf₃ r τ z) (𝓝[≠] 0) (𝓝 1) :=
  tendsto_exp_mul_kroneckerPhi_zero hr hτ (oddTheta_ne_zero_half_quasiPeriod hr hτ)

/-- Differentiability of `kroneckerHalf₁ r τ` away from the period lattice. -/
theorem differentiableAt_kroneckerHalf₁ {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {z : ℂ}
    (hz : oddTheta r τ z ≠ 0) : DifferentiableAt ℂ (kroneckerHalf₁ r τ) z :=
  differentiableAt_kroneckerPhi hr hτ hz

/-- Differentiability of `kroneckerHalf₂ r τ` away from the period lattice. -/
theorem differentiableAt_kroneckerHalf₂ {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {z : ℂ}
    (hz : oddTheta r τ z ≠ 0) : DifferentiableAt ℂ (kroneckerHalf₂ r τ) z := by
  have hfun : kroneckerHalf₂ r τ =
      fun w ↦ cexp (π * I * w / r) * kroneckerPhi r τ (r * (1 + τ) / 2) w :=
    funext (kroneckerHalf₂_def r τ)
  rw [hfun]
  exact (by fun_prop : DifferentiableAt ℂ (fun w ↦ cexp (π * I * w / r)) z).mul
    (differentiableAt_kroneckerPhi hr hτ hz)

/-- Differentiability of `kroneckerHalf₃ r τ` away from the period lattice. -/
theorem differentiableAt_kroneckerHalf₃ {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {z : ℂ}
    (hz : oddTheta r τ z ≠ 0) : DifferentiableAt ℂ (kroneckerHalf₃ r τ) z := by
  have hfun : kroneckerHalf₃ r τ =
      fun w ↦ cexp (π * I * w / r) * kroneckerPhi r τ (r * τ / 2) w :=
    funext (kroneckerHalf₃_def r τ)
  rw [hfun]
  exact (by fun_prop : DifferentiableAt ℂ (fun w ↦ cexp (π * I * w / r)) z).mul
    (differentiableAt_kroneckerPhi hr hτ hz)

/-- Square identity at scale $r = 1$ for `kroneckerHalf₁`:
$\varphi_1(z)^2 = \wp(z) - \wp(1 / 2)$. -/
theorem kroneckerHalf₁_one_sq {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerHalf₁ 1 τ z ^ 2 =
      ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] z - ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (1 / 2) := by
  rw [kroneckerHalf₁_def, sq]
  have hshift : kroneckerPhi 1 τ (1 / 2) z = kroneckerPhi 1 τ (-(1 / 2)) z := by
    conv_lhs => rw [show (1 / 2 : ℂ) = -(1 / 2) + 1 by ring]
    exact kroneckerPhi_add_period_fst one_ne_zero hτ _ _
  conv_lhs => rhs; rw [hshift]
  exact kroneckerPhi_one_mul_kroneckerPhi_neg hτ (one_div_two_notMem_lattice hτ) hz

/-- Square identity at scale $r = 1$ for `kroneckerHalf₂`:
$\varphi_2(z)^2 = \wp(z) - \wp((1 + \tau) / 2)$. -/
theorem kroneckerHalf₂_one_sq {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerHalf₂ 1 τ z ^ 2 =
      ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] z -
        ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] ((1 + τ) / 2) := by
  rw [kroneckerHalf₂_def, mul_pow, sq (kroneckerPhi 1 τ (1 * (1 + τ) / 2) z)]
  have hshift : kroneckerPhi 1 τ (1 * (1 + τ) / 2) z =
      cexp (-2 * π * I * z) * kroneckerPhi 1 τ (-((1 + τ) / 2)) z := by
    rw [show 1 * (1 + τ) / 2 = (-((1 + τ) / 2) + 1) + 1 * τ by ring,
      kroneckerPhi_add_quasiPeriod_fst one_ne_zero hτ,
      kroneckerPhi_add_period_fst one_ne_zero hτ]
    simp
  have hexp : cexp (π * I * z / 1) ^ 2 * cexp (-2 * π * I * z) = 1 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  calc cexp (π * I * z / 1) ^ 2 *
        (kroneckerPhi 1 τ (1 * (1 + τ) / 2) z * kroneckerPhi 1 τ (1 * (1 + τ) / 2) z)
      = (cexp (π * I * z / 1) ^ 2 * cexp (-2 * π * I * z)) *
          (kroneckerPhi 1 τ ((1 + τ) / 2) z * kroneckerPhi 1 τ (-((1 + τ) / 2)) z) := by
          conv_lhs => rhs; rhs; rw [hshift]
          simp only [one_mul]
          ring
    _ = ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] z -
          ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] ((1 + τ) / 2) := by
          rw [hexp, one_mul]
          exact kroneckerPhi_one_mul_kroneckerPhi_neg hτ (one_add_div_two_notMem_lattice hτ) hz

/-- Square identity at scale $r = 1$ for `kroneckerHalf₃`:
$\varphi_3(z)^2 = \wp(z) - \wp(\tau / 2)$. -/
theorem kroneckerHalf₃_one_sq {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerHalf₃ 1 τ z ^ 2 =
      ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] z -
        ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (τ / 2) := by
  rw [kroneckerHalf₃_def, mul_pow, sq (kroneckerPhi 1 τ (1 * τ / 2) z)]
  have hshift : kroneckerPhi 1 τ (1 * τ / 2) z =
      cexp (-2 * π * I * z) * kroneckerPhi 1 τ (-(τ / 2)) z := by
    rw [show 1 * τ / 2 = -(τ / 2) + 1 * τ by ring,
      kroneckerPhi_add_quasiPeriod_fst one_ne_zero hτ]
    simp
  have hexp : cexp (π * I * z / 1) ^ 2 * cexp (-2 * π * I * z) = 1 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  calc cexp (π * I * z / 1) ^ 2 *
        (kroneckerPhi 1 τ (1 * τ / 2) z * kroneckerPhi 1 τ (1 * τ / 2) z)
      = (cexp (π * I * z / 1) ^ 2 * cexp (-2 * π * I * z)) *
          (kroneckerPhi 1 τ (τ / 2) z * kroneckerPhi 1 τ (-(τ / 2)) z) := by
          conv_lhs => rhs; rhs; rw [hshift]
          simp only [one_mul]
          ring
    _ = ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] z -
          ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (τ / 2) := by
          rw [hexp, one_mul]
          exact kroneckerPhi_one_mul_kroneckerPhi_neg hτ (div_two_notMem_lattice hτ) hz

/-- Square identity at arbitrary scale $r \ne 0$ for `kroneckerHalf₁`:
$\varphi_1(z; r, \tau)^2 = r^{-2}(\wp(z / r) - \wp(1 / 2))$. -/
theorem kroneckerHalf₁_sq {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {z : ℂ}
    (hz : z / r ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerHalf₁ r τ z ^ 2 =
      (r ^ 2)⁻¹ * (℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (z / r) -
        ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (1 / 2)) := by
  rw [kroneckerHalf₁_scale hr hτ, mul_pow, kroneckerHalf₁_one_sq hτ hz, inv_pow]

/-- Square identity at arbitrary scale $r \ne 0$ for `kroneckerHalf₂`:
$\varphi_2(z; r, \tau)^2 = r^{-2}(\wp(z / r) - \wp((1 + \tau) / 2))$. -/
theorem kroneckerHalf₂_sq {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {z : ℂ}
    (hz : z / r ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerHalf₂ r τ z ^ 2 =
      (r ^ 2)⁻¹ * (℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (z / r) -
        ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] ((1 + τ) / 2)) := by
  rw [kroneckerHalf₂_scale hr hτ, mul_pow, kroneckerHalf₂_one_sq hτ hz, inv_pow]

/-- Square identity at arbitrary scale $r \ne 0$ for `kroneckerHalf₃`:
$\varphi_3(z; r, \tau)^2 = r^{-2}(\wp(z / r) - \wp(\tau / 2))$. -/
theorem kroneckerHalf₃_sq {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {z : ℂ}
    (hz : z / r ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerHalf₃ r τ z ^ 2 =
      (r ^ 2)⁻¹ * (℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (z / r) -
        ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (τ / 2)) := by
  rw [kroneckerHalf₃_scale hr hτ, mul_pow, kroneckerHalf₃_one_sq hτ hz, inv_pow]

private theorem smul_wp_sub_half {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) (a z : ℂ) :
    (r ^ 2)⁻¹ * (℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] (z / r) -
        ℘[UpperHalfPlane.periodPair ⟨τ, hτ⟩] a) =
      ℘[Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩] z -
        ℘[Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩] (r * a) := by
  set L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  set c : ℂˣ := Units.mk0 r hr
  have hz : ℘[c • L] z = ℘[L] (z / r) / r ^ 2 := by
    simpa [c, mul_div_cancel₀ _ hr] using (L.weierstrassP_smul c (z / r))
  have ha : ℘[c • L] (r * a) = ℘[L] a / r ^ 2 := by
    simpa [c] using (L.weierstrassP_smul c a)
  rw [hz, ha]
  ring

/-- Square identity in terms of the rescaled period pair for `kroneckerHalf₁`:
$\varphi_1(z; r, \tau)^2 = \wp(z; r\Lambda) - \wp(r / 2; r\Lambda)$. -/
theorem kroneckerHalf₁_sq_smul {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerHalf₁ r τ z ^ 2 =
      ℘[Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩] z -
        ℘[Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩] (r / 2) := by
  rw [kroneckerHalf₁_sq hr hτ (div_notMem_of_notMem_smul hr hτ hz),
    smul_wp_sub_half hr hτ (1 / 2) z, show r * (1 / 2) = r / 2 by ring]

/-- Square identity in terms of the rescaled period pair for `kroneckerHalf₂`:
$\varphi_2(z; r, \tau)^2 = \wp(z; r\Lambda) - \wp(r(1 + \tau) / 2; r\Lambda)$. -/
theorem kroneckerHalf₂_sq_smul {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerHalf₂ r τ z ^ 2 =
      ℘[Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩] z -
        ℘[Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩] (r * (1 + τ) / 2) := by
  rw [kroneckerHalf₂_sq hr hτ (div_notMem_of_notMem_smul hr hτ hz),
    smul_wp_sub_half hr hτ ((1 + τ) / 2) z, show r * ((1 + τ) / 2) = r * (1 + τ) / 2 by ring]

/-- Square identity in terms of the rescaled period pair for `kroneckerHalf₃`:
$\varphi_3(z; r, \tau)^2 = \wp(z; r\Lambda) - \wp(r\tau / 2; r\Lambda)$. -/
theorem kroneckerHalf₃_sq_smul {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ (Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    kroneckerHalf₃ r τ z ^ 2 =
      ℘[Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩] z -
        ℘[Units.mk0 r hr • UpperHalfPlane.periodPair ⟨τ, hτ⟩] (r * τ / 2) := by
  rw [kroneckerHalf₃_sq hr hτ (div_notMem_of_notMem_smul hr hτ hz),
    smul_wp_sub_half hr hτ (τ / 2) z, show r * (τ / 2) = r * τ / 2 by ring]

end HalfPeriodBasis

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private theorem notMem_lattice_I_of_four_mul_re {x : ℂ} {k : ℤ} (hk : ¬ (4 : ℤ) ∣ k)
    (hx : 4 * x.re = k) : x ∉ (UpperHalfPlane.periodPair ⟨I, zero_lt_one⟩).lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  have hr := congrArg Complex.re hmn
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_zero] at hr
  have h4 : (4 * n : ℤ) = k := by
    exact_mod_cast (show (4 : ℝ) * (n : ℝ) = (k : ℝ) by linarith)
  exact hk ⟨n, h4.symm⟩

private theorem notMem_lattice_I_of_four_mul_im {x : ℂ} {k : ℤ} (hk : ¬ (4 : ℤ) ∣ k)
    (hx : 4 * x.im = k) : x ∉ (UpperHalfPlane.periodPair ⟨I, zero_lt_one⟩).lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  have hi := congrArg Complex.im hmn
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at hi
  have h4 : (4 * m : ℤ) = k := by
    exact_mod_cast (show (4 : ℝ) * (m : ℝ) = (k : ℝ) by linarith)
  exact hk ⟨m, h4.symm⟩

private theorem oddTheta_one_I_ne_zero_of_re {x : ℂ} {k : ℤ} (hk : ¬ (4 : ℤ) ∣ k)
    (hx : 4 * x.re = k) : oddTheta 1 I x ≠ 0 := by
  rw [ne_eq, oddTheta_one_eq_zero_iff_mem_lattice zero_lt_one]
  exact notMem_lattice_I_of_four_mul_re hk hx

private theorem oddTheta_one_I_ne_zero_of_im {x : ℂ} {k : ℤ} (hk : ¬ (4 : ℤ) ∣ k)
    (hx : 4 * x.im = k) : oddTheta 1 I x ≠ 0 := by
  rw [ne_eq, oddTheta_one_eq_zero_iff_mem_lattice zero_lt_one]
  exact notMem_lattice_I_of_four_mul_im hk hx

/-- Non-vacuity and non-tautology witness showing that `kroneckerPhi 1 I` takes both nonzero
values and genuine (non-pole) zero values. -/
theorem exists_kroneckerPhi_ne_zero_and_eq_zero :
    (∃ u z : ℂ, kroneckerPhi 1 I u z ≠ 0) ∧
      (∃ u z : ℂ, oddTheta 1 I u ≠ 0 ∧ oddTheta 1 I z ≠ 0 ∧ kroneckerPhi 1 I u z = 0) := by
  have hhalf : oddTheta 1 I (1 / 2) ≠ 0 := oddTheta_ne_zero_half_period one_ne_zero zero_lt_one
  have hquarter : oddTheta 1 I ((1 + I) / 4) ≠ 0 :=
    oddTheta_one_I_ne_zero_of_re (k := 1) (by decide) (by simp)
  have hsum : oddTheta 1 I (1 / 2 + (1 + I) / 4) ≠ 0 :=
    oddTheta_one_I_ne_zero_of_re (k := 3) (by decide)
      (by simp only [add_re, div_ofNat_re, one_re, I_re, add_zero, Int.cast_ofNat]; ring)
  refine ⟨⟨1 / 2, (1 + I) / 4, kroneckerPhi_ne_zero one_ne_zero zero_lt_one hsum hhalf hquarter⟩,
    ⟨1 / 2, 1 / 2, hhalf, hhalf, ?_⟩⟩
  rw [kroneckerPhi_eq_zero_iff one_ne_zero zero_lt_one hhalf hhalf,
    oddTheta_one_eq_zero_iff_mem_lattice zero_lt_one,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num]
  simpa [UpperHalfPlane.periodPair_ω₂] using
    (UpperHalfPlane.periodPair ⟨I, zero_lt_one⟩).ω₂_mem_lattice

/-- Non-vacuity and non-tautology witness for the half-period basis `(φ₁, φ₂, φ₃)` at
`(r, τ) = (1, i)`: each basis function is nonzero at `(1 + i) / 4` and vanishes at its
opposite half-period. -/
theorem exists_kroneckerHalf_ne_zero_and_eq_zero :
    (kroneckerHalf₁ 1 I ((1 + I) / 4) ≠ 0 ∧ kroneckerHalf₁ 1 I (1 / 2) = 0) ∧
      (kroneckerHalf₂ 1 I ((1 + I) / 4) ≠ 0 ∧ kroneckerHalf₂ 1 I ((1 + I) / 2) = 0) ∧
      (kroneckerHalf₃ 1 I ((1 + I) / 4) ≠ 0 ∧ kroneckerHalf₃ 1 I (I / 2) = 0) := by
  have hq : oddTheta 1 I ((1 + I) / 4) ≠ 0 :=
    oddTheta_one_I_ne_zero_of_re (k := 1) (by decide) (by simp)
  have h1 : oddTheta 1 I (1 / 2) ≠ 0 := oddTheta_ne_zero_half_period one_ne_zero zero_lt_one
  have h2 : oddTheta 1 I (1 * (1 + I) / 2) ≠ 0 :=
    oddTheta_ne_zero_half_sum_period one_ne_zero zero_lt_one
  have h3 : oddTheta 1 I (1 * I / 2) ≠ 0 :=
    oddTheta_ne_zero_half_quasiPeriod one_ne_zero zero_lt_one
  have hs1 : oddTheta 1 I (1 / 2 + (1 + I) / 4) ≠ 0 :=
    oddTheta_one_I_ne_zero_of_re (k := 3) (by decide)
      (by simp only [add_re, div_ofNat_re, one_re, I_re, add_zero, Int.cast_ofNat]; ring)
  have hs2 : oddTheta 1 I (1 * (1 + I) / 2 + (1 + I) / 4) ≠ 0 :=
    oddTheta_one_I_ne_zero_of_re (k := 3) (by decide)
      (by simp only [one_mul, add_re, div_ofNat_re, one_re, I_re, add_zero, Int.cast_ofNat]; ring)
  have hs3 : oddTheta 1 I (1 * I / 2 + (1 + I) / 4) ≠ 0 :=
    oddTheta_one_I_ne_zero_of_re (k := 1) (by decide) (by simp)
  set L := UpperHalfPlane.periodPair ⟨I, zero_lt_one⟩
  have h1z : kroneckerHalf₁ 1 I (1 / 2) = 0 := by
    rw [kroneckerHalf₁_def, kroneckerPhi_eq_zero_iff one_ne_zero zero_lt_one h1 h1,
      oddTheta_one_eq_zero_iff_mem_lattice zero_lt_one,
      show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num]
    simpa [L, UpperHalfPlane.periodPair_ω₂] using L.ω₂_mem_lattice
  have h2z : kroneckerHalf₂ 1 I ((1 + I) / 2) = 0 := by
    rw [kroneckerHalf₂_def, mul_eq_zero]
    right
    rw [kroneckerPhi_eq_zero_iff one_ne_zero zero_lt_one h2 (by simpa using h2),
      oddTheta_one_eq_zero_iff_mem_lattice zero_lt_one,
      show 1 * (1 + I) / 2 + (1 + I) / 2 = 1 + I by ring]
    simpa [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] using
      L.lattice.add_mem L.ω₂_mem_lattice L.ω₁_mem_lattice
  have h3z : kroneckerHalf₃ 1 I (I / 2) = 0 := by
    rw [kroneckerHalf₃_def, mul_eq_zero]
    right
    rw [kroneckerPhi_eq_zero_iff one_ne_zero zero_lt_one h3 (by simpa using h3),
      oddTheta_one_eq_zero_iff_mem_lattice zero_lt_one,
      show 1 * I / 2 + I / 2 = I by ring]
    simpa [L, UpperHalfPlane.periodPair_ω₁] using L.ω₁_mem_lattice
  refine ⟨⟨?_, h1z⟩, ⟨?_, h2z⟩, ⟨?_, h3z⟩⟩
  · rw [kroneckerHalf₁_def]
    exact kroneckerPhi_ne_zero one_ne_zero zero_lt_one hs1 h1 hq
  · rw [kroneckerHalf₂_def]
    exact mul_ne_zero (exp_ne_zero _) (kroneckerPhi_ne_zero one_ne_zero zero_lt_one hs2 h2 hq)
  · rw [kroneckerHalf₃_def]
    exact mul_ne_zero (exp_ne_zero _) (kroneckerPhi_ne_zero one_ne_zero zero_lt_one hs3 h3 hq)

/-- Joint non-vacuity witness for `kroneckerPhi_fay_addition` at `(r, τ) = (1, i)`. -/
theorem kroneckerPhi_fay_addition_witness :
    kroneckerPhi 1 I (1 / 2) ((1 + I) / 4) * kroneckerPhi 1 I (I / 2) ((1 - I) / 4) =
      kroneckerPhi 1 I (1 / 2 + I / 2) ((1 + I) / 4) *
          kroneckerPhi 1 I (I / 2) ((1 - I) / 4 - (1 + I) / 4) +
        kroneckerPhi 1 I (1 / 2 + I / 2) ((1 - I) / 4) *
          kroneckerPhi 1 I (1 / 2) ((1 + I) / 4 - (1 - I) / 4) := by
  have hu₁ : oddTheta 1 I (1 / 2) ≠ 0 := oddTheta_ne_zero_half_period one_ne_zero zero_lt_one
  have hu₂ : oddTheta 1 I (I / 2) ≠ 0 := by
    simpa using oddTheta_ne_zero_half_quasiPeriod one_ne_zero zero_lt_one
  have hu₁₂ : oddTheta 1 I (1 / 2 + I / 2) ≠ 0 := by
    simpa [add_div] using oddTheta_ne_zero_half_sum_period one_ne_zero zero_lt_one
  have hz₁ : oddTheta 1 I ((1 + I) / 4) ≠ 0 :=
    oddTheta_one_I_ne_zero_of_re (k := 1) (by decide) (by simp)
  have hz₂ : oddTheta 1 I ((1 - I) / 4) ≠ 0 :=
    oddTheta_one_I_ne_zero_of_re (k := 1) (by decide) (by simp)
  have hz₁₂ : oddTheta 1 I ((1 + I) / 4 - (1 - I) / 4) ≠ 0 :=
    oddTheta_one_I_ne_zero_of_im (k := 2) (by decide)
      (by simp only [sub_im, div_ofNat_im, add_im, one_im, I_im, zero_add, zero_sub,
        Int.cast_ofNat]; ring)
  exact kroneckerPhi_fay_addition one_ne_zero zero_lt_one hu₁ hu₂ hu₁₂ hz₁ hz₂ hz₁₂

/-- Joint non-vacuity witness for `kroneckerPhi_one_mul_kroneckerPhi_neg` at `(r, τ) = (1, i)`. -/
theorem kroneckerPhi_weierstrassP_witness :
    kroneckerPhi 1 I (1 / 2) ((1 + I) / 4) * kroneckerPhi 1 I (-(1 / 2)) ((1 + I) / 4) =
      ℘[UpperHalfPlane.periodPair ⟨I, zero_lt_one⟩] ((1 + I) / 4) -
        ℘[UpperHalfPlane.periodPair ⟨I, zero_lt_one⟩] (1 / 2) :=
  kroneckerPhi_one_mul_kroneckerPhi_neg zero_lt_one (one_div_two_notMem_lattice zero_lt_one)
    (notMem_lattice_I_of_four_mul_re (k := 1) (by decide) (by simp))

end Witnesses

end EllipticGamma
