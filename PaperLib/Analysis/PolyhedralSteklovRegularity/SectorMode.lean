module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar Corner Sectors, Harmonic Jet Norms, and Singular Regularity Thresholds

Symmetric planar sectors $S_\omega$ ($\omega \in (0, 2\pi)$) in the slit plane
$\mathbb{R}^2 \setminus ((-\infty, 0] \times \{0\})$, polar harmonic power modes $u_{\mu, \alpha}$
and logarithmic-power modes $w_{\mu, \alpha}$, exact pointwise gradient and Frobenius Hessian jet
norms, zero normal flux on the sector boundary rays for symmetric corner Neumann eigenmodes
$U_{m, \omega}$, and sharp $H^1$, $W^{2, p}$, convex versus re-entrant $H^2$, Kondratiev weighted
$L^2$, and L-shaped ($\omega = 3\pi / 2$) regularity thresholds.

## Main declarations

- `MeasureTheory.planarRadius`, `MeasureTheory.planarAngle`, `MeasureTheory.planarSlitSet`,
  `MeasureTheory.planarSector`, `MeasureTheory.planarTruncatedSector`,
  `MeasureTheory.sectorUpperRay`, `MeasureTheory.sectorLowerRay`,
  `MeasureTheory.sectorUpperNormal`, `MeasureTheory.sectorLowerNormal`: polar coordinates, slit
  plane, symmetric and truncated sectors, boundary rays, and outward unit normals
- `MeasureTheory.planarDx`, `MeasureTheory.planarDy`, `MeasureTheory.planarLaplacian`,
  `MeasureTheory.planarGradSq`, `MeasureTheory.planarHessianFrobSq`,
  `MeasureTheory.planarNormalDeriv`: partial derivatives, Laplacian, gradient and Frobenius
  Hessian norms, and directional normal derivative
- `MeasureTheory.cornerNeumannExponent`, `MeasureTheory.polarHarmonicMode`,
  `MeasureTheory.logPolarHarmonicMode`, `MeasureTheory.cornerNeumannMode`: corner Neumann
  exponents $\lambda_m(\omega) = m\pi / \omega$, harmonic power and logarithmic-power modes, and
  symmetric corner Neumann eigenmodes
- `MeasureTheory.closure_planarSector_diff_zero_subset_planarSlitSet`,
  `MeasureTheory.planarLaplacian_polarHarmonicMode`,
  `MeasureTheory.planarLaplacian_logPolarHarmonicMode`,
  `MeasureTheory.planarGradSq_polarHarmonicMode`,
  `MeasureTheory.planarHessianFrobSq_polarHarmonicMode`,
  `MeasureTheory.planarNormalDeriv_cornerNeumannMode_upperRay`,
  `MeasureTheory.planarNormalDeriv_cornerNeumannMode_lowerRay`: slit-plane smoothness, harmonicity,
  exact jet norms, and zero boundary-ray fluxes
- `MeasureTheory.setIntegral_planarGradSq_polarHarmonicMode`,
  `MeasureTheory.integrableOn_rpow_hessianFrob_polarHarmonicMode_iff`,
  `MeasureTheory.integrableOn_planarHessianFrobSq_cornerNeumannMode_one_iff`,
  `MeasureTheory.integrableOn_kondratiev_hessianFrobSq_cornerNeumannMode_one_iff`,
  `MeasureTheory.lShaped_cornerNeumannMode_obstruction`: sharp $H^1$, $W^{2, p}$, convex versus
  re-entrant $H^2$, Kondratiev weighted $L^2$, and L-shaped ($\omega = 3\pi / 2$) thresholds
-/

@[expose] public section

namespace MeasureTheory

section PlanarSectorDefs

open Set Filter
open scoped Topology

/-- Euclidean radial coordinate $r(x, y) = \sqrt{x^2 + y^2}$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarRadius (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- Definitional formula for `planarRadius` as a function on $\mathbb{R} \times \mathbb{R}$. -/
lemma planarRadius_def : planarRadius = fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := rfl

/-- Pointwise evaluation of `planarRadius`. -/
@[simp, grind =] lemma planarRadius_apply (p : ℝ × ℝ) :
    planarRadius p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := (rfl)

/-- The Euclidean radial coordinate vanishes at the origin. -/
lemma planarRadius_zero : planarRadius 0 = 0 := by simp [planarRadius_apply]

/-- Nonnegativity of `planarRadius`. -/
lemma planarRadius_nonneg (p : ℝ × ℝ) : 0 ≤ planarRadius p := Real.sqrt_nonneg _

/-- Continuity of `planarRadius` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop] lemma continuous_planarRadius : Continuous planarRadius := by
  rw [planarRadius_def]; fun_prop

/-- Identification of `planarRadius (x, y)` with the complex modulus $|x + i y|$. -/
lemma planarRadius_eq_norm_complex (p : ℝ × ℝ) :
    planarRadius p = ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ := by
  rw [planarRadius_apply, Complex.norm_def, Complex.normSq_add_mul_I]

/-- `planarRadius p = 0` if and only if `p = 0`. -/
lemma planarRadius_eq_zero_iff {p : ℝ × ℝ} : planarRadius p = 0 ↔ p = 0 := by
  rw [planarRadius_eq_norm_complex, norm_eq_zero]
  exact ⟨fun hz ↦ Prod.ext (by simpa using congrArg Complex.re hz)
    (by simpa using congrArg Complex.im hz), fun h ↦ by subst h; simp⟩

/-- `0 < planarRadius p` if and only if `p ≠ 0`. -/
lemma planarRadius_pos_iff {p : ℝ × ℝ} : 0 < planarRadius p ↔ p ≠ 0 :=
  ⟨fun hp h0 ↦ by subst h0; simp at hp, fun hp ↦
    lt_of_le_of_ne (planarRadius_nonneg p) (Ne.symm (planarRadius_eq_zero_iff.not.mpr hp))⟩

/-- Polar evaluation $r(r\cos\theta, r\sin\theta) = r$ for $r \ge 0$ and $\theta \in \mathbb{R}$. -/
theorem planarRadius_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    planarRadius (r * Real.cos θ, r * Real.sin θ) = r := by
  rw [planarRadius_apply, (by linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ :
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2), Real.sqrt_sq hr]

/-- Homogeneous scaling $r(c x, c y) = |c|\,r(x, y)$. -/
theorem planarRadius_scale (c : ℝ) (p : ℝ × ℝ) :
    planarRadius (c * p.1, c * p.2) = |c| * planarRadius p := by
  rw [planarRadius_apply, planarRadius_apply,
    (by ring : (c * p.1) ^ 2 + (c * p.2) ^ 2 = c ^ 2 * (p.1 ^ 2 + p.2 ^ 2)),
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Principal polar angle $\theta(x, y) = \mathrm{arg}(x + i y) \in (-\pi, \pi]$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarAngle (p : ℝ × ℝ) : ℝ := Complex.arg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

/-- Definitional formula for `planarAngle` as a function on $\mathbb{R} \times \mathbb{R}$. -/
lemma planarAngle_def :
    planarAngle = fun p : ℝ × ℝ ↦ Complex.arg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := rfl

/-- Pointwise evaluation of `planarAngle`. -/
@[simp, grind =] lemma planarAngle_apply (p : ℝ × ℝ) :
    planarAngle p = Complex.arg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := (rfl)

/-- The principal polar angle evaluates to `0` at the origin. -/
lemma planarAngle_zero : planarAngle 0 = 0 := by simp [planarAngle_apply]

/-- Polar evaluation $\theta(r\cos\theta, r\sin\theta) = \theta$ for $r > 0$ and
$\theta \in (-\pi, \pi]$. -/
theorem planarAngle_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    planarAngle (r * Real.cos θ, r * Real.sin θ) = θ := by
  rw [planarAngle_apply, (by push_cast; ring :
    ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I =
      (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I))]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

/-- Planar slit domain $\mathcal{S}_{\mathrm{slit}} = \{(x, y) : x > 0 \text{ or } y \ne 0\}$. -/
def planarSlitSet : Set (ℝ × ℝ) := {p | 0 < p.1 ∨ p.2 ≠ 0}

/-- Definitional set formula for `planarSlitSet`. -/
lemma planarSlitSet_def : planarSlitSet = {p : ℝ × ℝ | 0 < p.1 ∨ p.2 ≠ 0} := rfl

/-- Membership characterization of `planarSlitSet`. -/
@[simp, grind =] lemma mem_planarSlitSet_iff {p : ℝ × ℝ} :
    p ∈ planarSlitSet ↔ 0 < p.1 ∨ p.2 ≠ 0 := Iff.rfl

/-- Complement identity $\mathcal{S}_{\mathrm{slit}} = \mathbb{R}^2 \setminus
((-\infty, 0] \times \{0\})$. -/
theorem planarSlitSet_eq_compl : planarSlitSet = (Iic (0 : ℝ) ×ˢ {(0 : ℝ)})ᶜ := by
  ext ⟨x, y⟩
  simp only [mem_planarSlitSet_iff, mem_compl_iff, mem_prod, mem_Iic, mem_singleton_iff, not_and_or,
    not_le]

/-- `planarSlitSet` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_planarSlitSet : IsOpen planarSlitSet := polarCoord.open_source

/-- Membership in `planarSlitSet` coincides with membership of $x + i y$ in `Complex.slitPlane`. -/
theorem mem_planarSlitSet_iff_slitPlane {p : ℝ × ℝ} :
    p ∈ planarSlitSet ↔ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; simp [mem_planarSlitSet_iff]

/-- Every point of `planarSlitSet` has strictly positive Euclidean radius. -/
lemma planarRadius_pos_of_mem_planarSlitSet {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    0 < planarRadius p :=
  planarRadius_pos_iff.mpr fun h ↦ by subst h; simp [mem_planarSlitSet_iff] at hp

/-- Polar reconstruction $(r(p)\cos\theta(p), r(p)\sin\theta(p)) = p$ on `planarSlitSet`. -/
theorem polar_reconstruct_of_mem_planarSlitSet {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    (planarRadius p * Real.cos (planarAngle p), planarRadius p * Real.sin (planarAngle p)) = p := by
  simpa [polarCoord_apply, planarRadius_apply, planarAngle_apply, Complex.equivRealProd_symm_apply]
    using polarCoord.left_inv hp

/-- Polar point $(r\cos\theta, r\sin\theta)$ belongs to `planarSlitSet` for $r > 0$ and
$\theta \in (-\pi, \pi)$. -/
theorem polar_mem_planarSlitSet {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (r * Real.cos θ, r * Real.sin θ) ∈ planarSlitSet :=
  polarCoord.map_target (x := (r, θ)) ⟨mem_Ioi.mpr hr, hθ⟩

/-- Symmetric open planar sector
$S_\omega = \{(x, y) : r(x, y) > 0 \text{ and } -\omega/2 < \theta(x, y) < \omega/2\}$. -/
def planarSector (ω : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < planarRadius p ∧ -ω / 2 < planarAngle p ∧ planarAngle p < ω / 2}

/-- Definitional set formula for `planarSector`. -/
lemma planarSector_def (ω : ℝ) : planarSector ω =
    {p : ℝ × ℝ | 0 < planarRadius p ∧ -ω / 2 < planarAngle p ∧ planarAngle p < ω / 2} := rfl

/-- Membership characterization of `planarSector`. -/
@[simp, grind =] lemma mem_planarSector_iff {ω : ℝ} {p : ℝ × ℝ} :
    p ∈ planarSector ω ↔ 0 < planarRadius p ∧ -ω / 2 < planarAngle p ∧ planarAngle p < ω / 2 :=
  Iff.rfl

/-- Radius-$R$ truncated planar sector $S_{\omega, R} = \{(x, y) \in S_\omega : r(x, y) < R\}$. -/
def planarTruncatedSector (ω R : ℝ) : Set (ℝ × ℝ) := {p ∈ planarSector ω | planarRadius p < R}

/-- Definitional set formula for `planarTruncatedSector`. -/
lemma planarTruncatedSector_def (ω R : ℝ) :
    planarTruncatedSector ω R = {p ∈ planarSector ω | planarRadius p < R} := rfl

/-- Membership characterization of `planarTruncatedSector`. -/
@[simp, grind =] lemma mem_planarTruncatedSector_iff {ω R : ℝ} {p : ℝ × ℝ} :
    p ∈ planarTruncatedSector ω R ↔ p ∈ planarSector ω ∧ planarRadius p < R := Iff.rfl

/-- Upper boundary ray $\Gamma_+(\omega) = \{(r\cos(\omega/2), r\sin(\omega/2)) : r > 0\}$. -/
def sectorUpperRay (ω : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ r > 0, p = (r * Real.cos (ω / 2), r * Real.sin (ω / 2))}

/-- Definitional set formula for `sectorUpperRay`. -/
lemma sectorUpperRay_def (ω : ℝ) :
    sectorUpperRay ω = {p | ∃ r > 0, p = (r * Real.cos (ω / 2), r * Real.sin (ω / 2))} := rfl

/-- Membership characterization of `sectorUpperRay`. -/
@[simp, grind =] lemma mem_sectorUpperRay_iff {ω : ℝ} {p : ℝ × ℝ} :
    p ∈ sectorUpperRay ω ↔ ∃ r > 0, p = (r * Real.cos (ω / 2), r * Real.sin (ω / 2)) := Iff.rfl

/-- Lower boundary ray $\Gamma_-(\omega) = \{(r\cos(-\omega/2), r\sin(-\omega/2)) : r > 0\}$. -/
def sectorLowerRay (ω : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ r > 0, p = (r * Real.cos (-ω / 2), r * Real.sin (-ω / 2))}

/-- Definitional set formula for `sectorLowerRay`. -/
lemma sectorLowerRay_def (ω : ℝ) :
    sectorLowerRay ω = {p | ∃ r > 0, p = (r * Real.cos (-ω / 2), r * Real.sin (-ω / 2))} := rfl

/-- Membership characterization of `sectorLowerRay`. -/
@[simp, grind =] lemma mem_sectorLowerRay_iff {ω : ℝ} {p : ℝ × ℝ} :
    p ∈ sectorLowerRay ω ↔ ∃ r > 0, p = (r * Real.cos (-ω / 2), r * Real.sin (-ω / 2)) := Iff.rfl

/-- Outward unit normal $\nu_+(\omega) = (-\sin(\omega/2), \cos(\omega/2))$ on
$\Gamma_+(\omega)$. -/
noncomputable def sectorUpperNormal (ω : ℝ) : ℝ × ℝ := (-Real.sin (ω / 2), Real.cos (ω / 2))

/-- Definitional formula for `sectorUpperNormal`. -/
lemma sectorUpperNormal_def (ω : ℝ) :
    sectorUpperNormal ω = (-Real.sin (ω / 2), Real.cos (ω / 2)) := rfl

/-- First coordinate of `sectorUpperNormal`. -/
@[simp, grind =] lemma sectorUpperNormal_fst (ω : ℝ) :
    (sectorUpperNormal ω).1 = -Real.sin (ω / 2) := rfl

/-- Second coordinate of `sectorUpperNormal`. -/
@[simp, grind =] lemma sectorUpperNormal_snd (ω : ℝ) :
    (sectorUpperNormal ω).2 = Real.cos (ω / 2) := rfl

/-- Outward unit normal $\nu_-(\omega) = (-\sin(\omega/2), -\cos(\omega/2))$ on
$\Gamma_-(\omega)$. -/
noncomputable def sectorLowerNormal (ω : ℝ) : ℝ × ℝ := (-Real.sin (ω / 2), -Real.cos (ω / 2))

/-- Definitional formula for `sectorLowerNormal`. -/
lemma sectorLowerNormal_def (ω : ℝ) :
    sectorLowerNormal ω = (-Real.sin (ω / 2), -Real.cos (ω / 2)) := rfl

/-- First coordinate of `sectorLowerNormal`. -/
@[simp, grind =] lemma sectorLowerNormal_fst (ω : ℝ) :
    (sectorLowerNormal ω).1 = -Real.sin (ω / 2) := rfl

/-- Second coordinate of `sectorLowerNormal`. -/
@[simp, grind =] lemma sectorLowerNormal_snd (ω : ℝ) :
    (sectorLowerNormal ω).2 = -Real.cos (ω / 2) := rfl

/-- First partial derivative $\partial_x u(x, y)$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarDx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ u (x, p.2)) p.1

/-- Definitional formula for `planarDx` as a function on $\mathbb{R} \times \mathbb{R}$. -/
lemma planarDx_def (u : ℝ × ℝ → ℝ) : planarDx u = fun p ↦ deriv (fun x ↦ u (x, p.2)) p.1 := rfl

/-- Pointwise evaluation of `planarDx`. -/
@[simp, grind =] lemma planarDx_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarDx u p = deriv (fun x ↦ u (x, p.2)) p.1 := (rfl)

/-- Second partial derivative $\partial_y u(x, y)$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarDy (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ u (p.1, y)) p.2

/-- Definitional formula for `planarDy` as a function on $\mathbb{R} \times \mathbb{R}$. -/
lemma planarDy_def (u : ℝ × ℝ → ℝ) : planarDy u = fun p ↦ deriv (fun y ↦ u (p.1, y)) p.2 := rfl

/-- Pointwise evaluation of `planarDy`. -/
@[simp, grind =] lemma planarDy_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarDy u p = deriv (fun y ↦ u (p.1, y)) p.2 := (rfl)

/-- Classical planar Laplacian $\Delta u(x, y) = \partial_x^2 u(x, y) + \partial_y^2 u(x, y)$. -/
noncomputable def planarLaplacian (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  planarDx (planarDx u) p + planarDy (planarDy u) p

/-- Definitional formula for `planarLaplacian` as a function on $\mathbb{R} \times \mathbb{R}$. -/
lemma planarLaplacian_def (u : ℝ × ℝ → ℝ) :
    planarLaplacian u = fun p ↦ planarDx (planarDx u) p + planarDy (planarDy u) p := rfl

/-- Pointwise evaluation of `planarLaplacian`. -/
@[simp, grind =] lemma planarLaplacian_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarLaplacian u p = planarDx (planarDx u) p + planarDy (planarDy u) p := (rfl)

/-- Squared Euclidean gradient norm $|\nabla u(x, y)|^2 = (\partial_x u)^2 + (\partial_y u)^2$. -/
noncomputable def planarGradSq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  planarDx u p ^ 2 + planarDy u p ^ 2

/-- Definitional formula for `planarGradSq` as a function on $\mathbb{R} \times \mathbb{R}$. -/
lemma planarGradSq_def (u : ℝ × ℝ → ℝ) :
    planarGradSq u = fun p ↦ planarDx u p ^ 2 + planarDy u p ^ 2 := rfl

/-- Pointwise evaluation of `planarGradSq`. -/
@[simp, grind =] lemma planarGradSq_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarGradSq u p = planarDx u p ^ 2 + planarDy u p ^ 2 := (rfl)

/-- Squared Frobenius Hessian norm $|D^2 u|_{\mathrm{F}}^2$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarHessianFrobSq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  planarDx (planarDx u) p ^ 2 + 2 * planarDx (planarDy u) p ^ 2 + planarDy (planarDy u) p ^ 2

/-- Definitional formula for `planarHessianFrobSq` as a function on
$\mathbb{R} \times \mathbb{R}$. -/
lemma planarHessianFrobSq_def (u : ℝ × ℝ → ℝ) : planarHessianFrobSq u = fun p ↦
    planarDx (planarDx u) p ^ 2 + 2 * planarDx (planarDy u) p ^ 2 + planarDy (planarDy u) p ^ 2 :=
  rfl

/-- Pointwise evaluation of `planarHessianFrobSq`. -/
@[simp, grind =] lemma planarHessianFrobSq_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarHessianFrobSq u p = planarDx (planarDx u) p ^ 2 + 2 * planarDx (planarDy u) p ^ 2 +
      planarDy (planarDy u) p ^ 2 := (rfl)

/-- Nonnegativity of `planarHessianFrobSq`. -/
lemma planarHessianFrobSq_nonneg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ planarHessianFrobSq u p := by
  rw [planarHessianFrobSq_apply]; positivity

/-- Directional normal derivative $\langle \nabla u(p), \nu \rangle$. -/
noncomputable def planarNormalDeriv (u : ℝ × ℝ → ℝ) (ν p : ℝ × ℝ) : ℝ :=
  planarDx u p * ν.1 + planarDy u p * ν.2

/-- Definitional formula for `planarNormalDeriv` as a function on $\mathbb{R} \times \mathbb{R}$. -/
lemma planarNormalDeriv_def (u : ℝ × ℝ → ℝ) (ν : ℝ × ℝ) :
    planarNormalDeriv u ν = fun p ↦ planarDx u p * ν.1 + planarDy u p * ν.2 := rfl

/-- Pointwise evaluation of `planarNormalDeriv`. -/
@[simp, grind =] lemma planarNormalDeriv_apply (u : ℝ × ℝ → ℝ) (ν p : ℝ × ℝ) :
    planarNormalDeriv u ν p = planarDx u p * ν.1 + planarDy u p * ν.2 := (rfl)

/-- The $m$-th corner Neumann exponent $\lambda_m(\omega) = m\pi / \omega$. -/
noncomputable def cornerNeumannExponent (m : ℕ) (ω : ℝ) : ℝ := (m : ℝ) * Real.pi / ω

/-- Pointwise evaluation of `cornerNeumannExponent`. -/
@[simp, grind =] lemma cornerNeumannExponent_apply (m : ℕ) (ω : ℝ) :
    cornerNeumannExponent m ω = (m : ℝ) * Real.pi / ω := (rfl)

/-- The zeroth corner Neumann exponent vanishes. -/
lemma cornerNeumannExponent_zero (ω : ℝ) : cornerNeumannExponent 0 ω = 0 := by
  simp [cornerNeumannExponent_apply]

/-- Positivity of `cornerNeumannExponent m ω` for $m \ge 1$ and $\omega > 0$. -/
lemma cornerNeumannExponent_pos {m : ℕ} {ω : ℝ} (hm : 1 ≤ m) (hω : 0 < ω) :
    0 < cornerNeumannExponent m ω :=
  div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hω

/-- Polar harmonic power profile
$u_{\mu, \alpha}(x, y) = r(x, y)^\mu \cos(\mu \theta(x, y) + \alpha)$ on $\mathbb{R}^2$. -/
noncomputable def polarHarmonicMode (μ α : ℝ) (p : ℝ × ℝ) : ℝ :=
  planarRadius p ^ μ * Real.cos (μ * planarAngle p + α)

/-- Definitional formula for `polarHarmonicMode` as a function on $\mathbb{R} \times \mathbb{R}$. -/
lemma polarHarmonicMode_def (μ α : ℝ) :
    polarHarmonicMode μ α = fun p ↦ planarRadius p ^ μ * Real.cos (μ * planarAngle p + α) := rfl

/-- Pointwise evaluation of `polarHarmonicMode`. -/
@[simp, grind =] lemma polarHarmonicMode_apply (μ α : ℝ) (p : ℝ × ℝ) :
    polarHarmonicMode μ α p = planarRadius p ^ μ * Real.cos (μ * planarAngle p + α) := (rfl)

/-- `polarHarmonicMode μ α` vanishes at the origin whenever $\mu \ne 0$. -/
lemma polarHarmonicMode_zero_of_ne {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) : polarHarmonicMode μ α 0 = 0 := by
  simp [polarHarmonicMode_apply, Real.zero_rpow hμ]

/-- At exponent $\mu = 0$, `polarHarmonicMode 0 α` is constantly $\cos \alpha$. -/
lemma polarHarmonicMode_zero_exponent (α : ℝ) (p : ℝ × ℝ) :
    polarHarmonicMode 0 α p = Real.cos α := by simp [polarHarmonicMode_apply]

/-- Polar evaluation $u_{\mu, \alpha}(r\cos\theta, r\sin\theta) = r^\mu \cos(\mu\theta + \alpha)$
for $r > 0$ and $\theta \in (-\pi, \pi]$. -/
theorem polarHarmonicMode_polar (μ α : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    polarHarmonicMode μ α (r * Real.cos θ, r * Real.sin θ) = r ^ μ * Real.cos (μ * θ + α) := by
  rw [polarHarmonicMode_apply, planarRadius_polar hr.le θ, planarAngle_polar hr hθ]

/-- Logarithmic-power harmonic profile $w_{\mu, \alpha}$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def logPolarHarmonicMode (μ α : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0
  else planarRadius p ^ μ * ((Complex.log (planarRadius p)).re *
      Real.cos (μ * planarAngle p + α) -
    planarAngle p * Real.sin (μ * planarAngle p + α))

/-- Definitional formula for `logPolarHarmonicMode` as a function on
$\mathbb{R} \times \mathbb{R}$. -/
lemma logPolarHarmonicMode_def (μ α : ℝ) : logPolarHarmonicMode μ α = fun p ↦
    if p = 0 then 0
    else planarRadius p ^ μ * ((Complex.log (planarRadius p)).re *
        Real.cos (μ * planarAngle p + α) -
      planarAngle p * Real.sin (μ * planarAngle p + α)) := rfl

/-- Evaluation of `logPolarHarmonicMode` at the origin. -/
@[simp, grind =] lemma logPolarHarmonicMode_zero (μ α : ℝ) : logPolarHarmonicMode μ α 0 = 0 := by
  simp [logPolarHarmonicMode_def]

/-- Pointwise evaluation of `logPolarHarmonicMode` away from the origin. -/
lemma logPolarHarmonicMode_apply_of_pos (μ α : ℝ) {p : ℝ × ℝ} (hp : 0 < planarRadius p) :
    logPolarHarmonicMode μ α p = planarRadius p ^ μ *
      ((Complex.log (planarRadius p)).re * Real.cos (μ * planarAngle p + α) -
        planarAngle p * Real.sin (μ * planarAngle p + α)) := by
  rw [logPolarHarmonicMode_def]; dsimp only; split_ifs with h
  · exact absurd h (planarRadius_pos_iff.mp hp)
  · rfl

/-- Polar evaluation of `logPolarHarmonicMode` for $r > 0$ and $\theta \in (-\pi, \pi]$. -/
theorem logPolarHarmonicMode_polar (μ α : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    logPolarHarmonicMode μ α (r * Real.cos θ, r * Real.sin θ) =
      r ^ μ * ((Complex.log r).re * Real.cos (μ * θ + α) - θ * Real.sin (μ * θ + α)) := by
  have hrad := planarRadius_polar hr.le θ
  rw [logPolarHarmonicMode_apply_of_pos μ α (by rwa [hrad]), hrad, planarAngle_polar hr hθ]

/-- Exponential-radius polar evaluation of `logPolarHarmonicMode` at $r = e^t$. -/
theorem logPolarHarmonicMode_polar_exp (μ α t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    logPolarHarmonicMode μ α (Real.exp t * Real.cos θ, Real.exp t * Real.sin θ) =
      Real.exp t ^ μ * (t * Real.cos (μ * θ + α) - θ * Real.sin (μ * θ + α)) := by
  rw [logPolarHarmonicMode_polar μ α (Real.exp_pos t) hθ, Complex.log_re, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos t).le, Real.log_exp]

/-- The $m$-th symmetric corner Neumann eigenmode
$U_{m, \omega} = u_{\lambda_m(\omega),\, m\pi/2}$. -/
noncomputable def cornerNeumannMode (m : ℕ) (ω : ℝ) : ℝ × ℝ → ℝ :=
  polarHarmonicMode (cornerNeumannExponent m ω) ((m : ℝ) * Real.pi / 2)

/-- Definitional formula for `cornerNeumannMode` as a function on $\mathbb{R} \times \mathbb{R}$. -/
lemma cornerNeumannMode_def (m : ℕ) (ω : ℝ) :
    cornerNeumannMode m ω =
      polarHarmonicMode (cornerNeumannExponent m ω) ((m : ℝ) * Real.pi / 2) := rfl

/-- Pointwise evaluation of `cornerNeumannMode`. -/
@[simp, grind =] lemma cornerNeumannMode_apply (m : ℕ) (ω : ℝ) (p : ℝ × ℝ) :
    cornerNeumannMode m ω p =
      polarHarmonicMode (cornerNeumannExponent m ω) ((m : ℝ) * Real.pi / 2) p := (rfl)

/-- Polar evaluation of `cornerNeumannMode` for $r > 0$ and $\theta \in (-\pi, \pi]$. -/
theorem cornerNeumannMode_polar (m : ℕ) (ω : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    cornerNeumannMode m ω (r * Real.cos θ, r * Real.sin θ) = r ^ cornerNeumannExponent m ω *
      Real.cos (cornerNeumannExponent m ω * θ + (m : ℝ) * Real.pi / 2) :=
  polarHarmonicMode_polar _ _ hr hθ

end PlanarSectorDefs

section SectorSlitAndHolomorphicJet

open Set Filter
open scoped Topology

/-- Every symmetric sector $S_\omega$ with $\omega \le 2\pi$ is contained in `planarSlitSet`. -/
theorem planarSector_subset_planarSlitSet {ω : ℝ} (hω : ω ≤ 2 * Real.pi) :
    planarSector ω ⊆ planarSlitSet := by
  intro p ⟨hr, _, hθ₂⟩; by_contra hnot
  rw [planarSlitSet_eq_compl, mem_compl_iff, not_not] at hnot
  rcases hnot with ⟨hx_le, hy_eq⟩; rw [mem_singleton_iff] at hy_eq
  have hx_lt : p.1 < 0 :=
    lt_of_le_of_ne hx_le fun hx0 ↦ (planarRadius_pos_iff.mp hr) (Prod.ext hx0 hy_eq)
  have harg : planarAngle p = Real.pi := by
    rw [planarAngle_apply, hy_eq, Complex.ofReal_zero, zero_mul, add_zero]
    exact Complex.arg_ofReal_of_neg hx_lt
  linarith

/-- For $\omega \le 2\pi$, `planarSector ω` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_planarSector {ω : ℝ} (hω : ω ≤ 2 * Real.pi) : IsOpen (planarSector ω) := by
  rw [isOpen_iff_mem_nhds]; intro p hp
  have hang_cont : ContinuousAt planarAngle p := by
    rw [(by ext q; simp [planarAngle_apply, polarCoord_apply, Complex.equivRealProd_symm_apply] :
      planarAngle = Prod.snd ∘ polarCoord)]
    exact (continuous_snd.comp_continuousOn polarCoord.continuousOn).continuousAt
      (isOpen_planarSlitSet.mem_nhds (planarSector_subset_planarSlitSet hω hp))
  filter_upwards [(isOpen_lt continuous_const continuous_planarRadius).mem_nhds hp.1,
    hang_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hp.2.1, hp.2.2⟩)] with q hq1 hq2
  exact ⟨hq1, hq2.1, hq2.2⟩

/-- Measurability of the truncated sector `planarTruncatedSector ω R` for $\omega \le 2\pi$. -/
lemma measurableSet_planarTruncatedSector {ω : ℝ} (hω : ω ≤ 2 * Real.pi) (R : ℝ) :
    MeasurableSet (planarTruncatedSector ω R) :=
  ((isOpen_planarSector hω).inter
    (isOpen_lt continuous_planarRadius continuous_const)).measurableSet

/-- Polar coordinate parameterization of `planarTruncatedSector ω R` for $\omega \le 2\pi$. -/
theorem polarCoord_symm_image_truncatedSector {ω : ℝ} (hω : ω ≤ 2 * Real.pi) (R : ℝ) :
    polarCoord.symm '' (Ioo (0 : ℝ) R ×ˢ Ioo (-ω / 2) (ω / 2)) = planarTruncatedSector ω R := by
  ext p; refine ⟨?_, fun ⟨hp, hrR⟩ ↦ ⟨(planarRadius p, planarAngle p),
    ⟨⟨hp.1, hrR⟩, hp.2.1, hp.2.2⟩, by
      simpa [polarCoord_symm_apply] using
        polar_reconstruct_of_mem_planarSlitSet (planarSector_subset_planarSlitSet hω hp)⟩⟩
  rintro ⟨⟨r, θ⟩, ⟨⟨hr, hrR⟩, hθ₁, hθ₂⟩, rfl⟩
  rw [polarCoord_symm_apply, mem_planarTruncatedSector_iff, mem_planarSector_iff,
    planarRadius_polar hr.le θ, planarAngle_polar hr ⟨by linarith, by linarith⟩]
  exact ⟨⟨hr, hθ₁, hθ₂⟩, hrR⟩

/-- For $\omega \in (0, 2\pi)$, the punctured sector closure $\overline{S_\omega} \setminus \{0\}$
is contained in `planarSlitSet`. -/
theorem closure_planarSector_diff_zero_subset_planarSlitSet {ω : ℝ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) : closure (planarSector ω) \ {0} ⊆ planarSlitSet := by
  have hcl_sub := closure_minimal (s := planarSector ω)
    (t := {q : ℝ × ℝ | Real.cos (ω / 2) * planarRadius q ≤ q.1})
    (fun q hq ↦ by
      have hrec :=
        polar_reconstruct_of_mem_planarSlitSet (planarSector_subset_planarSlitSet hω.2.le hq)
      have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (planarAngle q))
        (by linarith [hω.2]) (abs_lt.mpr ⟨by linarith [hq.2.1], hq.2.2⟩)
      rw [Real.cos_abs] at hcos
      rw [Set.mem_ofPred_eq, ← congrArg Prod.fst hrec, mul_comm (Real.cos (ω / 2))]
      exact mul_le_mul_of_nonneg_left hcos.le hq.1.le)
    (isClosed_le (continuous_const.mul continuous_planarRadius) continuous_fst)
  intro p ⟨hp_cl, hp_ne⟩; rw [mem_singleton_iff] at hp_ne
  have hp_ineq : Real.cos (ω / 2) * planarRadius p ≤ p.1 := hcl_sub hp_cl
  by_contra hnot
  rw [planarSlitSet_eq_compl, mem_compl_iff, not_not] at hnot
  rcases hnot with ⟨hx_le, hy_eq⟩; rw [mem_singleton_iff] at hy_eq
  have hx_lt : p.1 < 0 := lt_of_le_of_ne hx_le fun hx0 ↦ hp_ne (Prod.ext hx0 hy_eq)
  have hrad : planarRadius p = -p.1 := by
    rw [planarRadius_apply, hy_eq]; simp [Real.sqrt_sq_eq_abs, abs_of_neg hx_lt]
  have hcos_gt : -1 < Real.cos (ω / 2) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hω.1]) le_rfl (by linarith [hω.2])
  rw [hrad] at hp_ineq; nlinarith

private noncomputable def toComplexCLM : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap

private lemma toComplexCLM_apply (p : ℝ × ℝ) :
    toComplexCLM p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  simp [toComplexCLM, Complex.equivRealProdCLM_symm_apply]

private lemma planarDx_re_of_eventuallyEq {F F' : ℂ → ℂ}
    (hF : ∀ z ∈ Complex.slitPlane, HasDerivAt F (F' z) z) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : toComplexCLM p ∈ Complex.slitPlane)
    (hu : u =ᶠ[𝓝 p] fun q ↦ (F (toComplexCLM q)).re) :
    planarDx u p = (F' (toComplexCLM p)).re := by
  have hev : (fun x : ℝ ↦ u (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦ (F (toComplexCLM (x, p.2))).re :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hu
  have hz_d : HasDerivAt (fun x : ℝ ↦ toComplexCLM (x, p.2)) 1 p.1 :=
    ((hasDerivAt_id p.1).ofReal_comp.add_const ((p.2 : ℂ) * Complex.I)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [toComplexCLM_apply]) |>.congr_deriv (by simp)
  have hF_d : HasDerivAt (fun x : ℝ ↦ F (toComplexCLM (x, p.2))) (F' (toComplexCLM p)) p.1 :=
    (((hF (toComplexCLM p) hp).scomp p.1 hz_d).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_smul ℝ _)
  rw [planarDx_apply, hev.deriv_eq]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1 hF_d).deriv

private lemma planarDy_re_of_eventuallyEq {F F' : ℂ → ℂ}
    (hF : ∀ z ∈ Complex.slitPlane, HasDerivAt F (F' z) z) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : toComplexCLM p ∈ Complex.slitPlane)
    (hu : u =ᶠ[𝓝 p] fun q ↦ (F (toComplexCLM q)).re) :
    planarDy u p = -(F' (toComplexCLM p)).im := by
  have hev : (fun y : ℝ ↦ u (p.1, y)) =ᶠ[𝓝 p.2] fun y ↦ (F (toComplexCLM (p.1, y))).re :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hu
  have hz_d : HasDerivAt (fun y : ℝ ↦ toComplexCLM (p.1, y)) Complex.I p.2 :=
    (((hasDerivAt_id p.2).ofReal_comp.mul_const Complex.I).const_add
      (p.1 : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [toComplexCLM_apply]) |>.congr_deriv (by simp)
  have hF_d : HasDerivAt (fun y : ℝ ↦ F (toComplexCLM (p.1, y)))
      (Complex.I * F' (toComplexCLM p)) p.2 :=
    (((hF (toComplexCLM p) hp).scomp p.2 hz_d).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (smul_eq_mul _ _)
  rw [planarDy_apply, hev.deriv_eq]
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2 hF_d).deriv).trans (Complex.I_mul_re _)

private lemma holomorphic_re_jet {F F' F'' : ℂ → ℂ}
    (hF : ∀ z ∈ Complex.slitPlane, HasDerivAt F (F' z) z)
    (hF' : ∀ z ∈ Complex.slitPlane, HasDerivAt F' (F'' z) z)
    (u : ℝ × ℝ → ℝ) (ν : ℝ × ℝ) {p : ℝ × ℝ} (hp : toComplexCLM p ∈ Complex.slitPlane)
    (hu : ∀ q, toComplexCLM q ∈ Complex.slitPlane → u q = (F (toComplexCLM q)).re) :
    planarNormalDeriv u ν p = (F' (toComplexCLM p) * toComplexCLM ν).re ∧
      planarGradSq u p = ‖F' (toComplexCLM p)‖ ^ 2 ∧
      planarLaplacian u p = 0 ∧
      planarHessianFrobSq u p = 2 * ‖F'' (toComplexCLM p)‖ ^ 2 := by
  have hpre : IsOpen (toComplexCLM ⁻¹' Complex.slitPlane) :=
    Complex.isOpen_slitPlane.preimage toComplexCLM.continuous
  have hmem := hpre.mem_nhds hp
  have hu_ev : u =ᶠ[𝓝 p] fun q ↦ (F (toComplexCLM q)).re := by
    filter_upwards [hmem] with q hq using hu q hq
  have hdx := planarDx_re_of_eventuallyEq hF hp hu_ev
  have hdy := planarDy_re_of_eventuallyEq hF hp hu_ev
  have hdx_ev : planarDx u =ᶠ[𝓝 p] fun q ↦ (F' (toComplexCLM q)).re := by
    filter_upwards [hmem] with q hq
    exact planarDx_re_of_eventuallyEq hF hq
      (by filter_upwards [hpre.mem_nhds hq] with q' hq' using hu q' hq')
  have hdy_ev : planarDy u =ᶠ[𝓝 p] fun q ↦ (Complex.I * F' (toComplexCLM q)).re := by
    filter_upwards [hmem] with q hq
    rw [planarDy_re_of_eventuallyEq hF hq
      (by filter_upwards [hpre.mem_nhds hq] with q' hq' using hu q' hq'), Complex.I_mul_re]
  have hIF' : ∀ z ∈ Complex.slitPlane, HasDerivAt (fun w ↦ Complex.I * F' w)
      (Complex.I * F'' z) z := fun z hz ↦ (hF' z hz).const_mul Complex.I
  have hdxx := planarDx_re_of_eventuallyEq hF' hp hdx_ev
  have hdxy : planarDx (planarDy u) p = -(F'' (toComplexCLM p)).im := by
    rw [planarDx_re_of_eventuallyEq hIF' hp hdy_ev, Complex.I_mul_re]
  have hdyy : planarDy (planarDy u) p = -(F'' (toComplexCLM p)).re := by
    rw [planarDy_re_of_eventuallyEq hIF' hp hdy_ev, Complex.I_mul_im]
  refine ⟨?_, by rw [planarGradSq_apply, hdx, hdy, Complex.sq_norm, Complex.normSq_apply]; ring,
    by rw [planarLaplacian_apply, hdxx, hdyy, add_neg_cancel], ?_⟩
  · rw [planarNormalDeriv_apply, hdx, hdy, Complex.mul_re, toComplexCLM_apply ν]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero, Complex.add_im, Complex.mul_I_im, zero_add]; ring
  · rw [planarHessianFrobSq_apply, hdxx, hdxy, hdyy, Complex.sq_norm, Complex.normSq_apply]; ring

private noncomputable def slitHolomorphicPow (μ α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((μ : ℂ) * Complex.log z)

private noncomputable def slitHolomorphicLogPow (μ α β : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * Complex.I) * (Complex.log z + (β : ℂ) * Complex.I) *
    Complex.exp ((μ : ℂ) * Complex.log z)

private lemma log_toComplexCLM_add (β : ℝ) {p : ℝ × ℝ} :
    Complex.log (toComplexCLM p) + (β : ℂ) * Complex.I =
      ((Complex.log (planarRadius p)).re : ℂ) + ((planarAngle p + β : ℝ) : ℂ) * Complex.I := by
  have hnorm : ‖toComplexCLM p‖ = planarRadius p := by
    simpa [toComplexCLM_apply] using (planarRadius_eq_norm_complex p).symm
  have harg : Complex.arg (toComplexCLM p) = planarAngle p := by
    simp [toComplexCLM_apply, planarAngle_apply]
  have hcre : (Complex.log (planarRadius p)).re = Real.log (planarRadius p) := by
    rw [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg (planarRadius_nonneg p)]
  rw [← Complex.re_add_im (Complex.log (toComplexCLM p)), Complex.log_re, Complex.log_im, hnorm,
    harg, hcre]; push_cast; ring

private lemma slitHolomorphicPow_eq_polar_exp (μ α : ℝ) {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    slitHolomorphicPow μ α (toComplexCLM p) = ((planarRadius p ^ μ : ℝ) : ℂ) *
      Complex.exp (((μ * planarAngle p + α : ℝ) : ℂ) * Complex.I) := by
  have hr_pos := planarRadius_pos_of_mem_planarSlitSet hp
  have hlog : Complex.log (toComplexCLM p) =
      (Real.log (planarRadius p) : ℂ) + (planarAngle p : ℂ) * Complex.I := by
    simpa [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      using log_toComplexCLM_add (p := p) 0
  rw [slitHolomorphicPow, hlog, ← Complex.exp_add, (by push_cast; ring :
    ((α : ℂ) * Complex.I) + (μ : ℂ) * ((Real.log (planarRadius p) : ℂ) +
      (planarAngle p : ℂ) * Complex.I) =
      ((Real.log (planarRadius p) * μ : ℝ) : ℂ) + ((μ * planarAngle p + α : ℝ) : ℂ) * Complex.I),
    Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr_pos]

private lemma slitHolomorphicPow_re_eq (μ α : ℝ) {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    polarHarmonicMode μ α p = (slitHolomorphicPow μ α (toComplexCLM p)).re := by
  rw [slitHolomorphicPow_eq_polar_exp μ α hp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    polarHarmonicMode_apply]

private lemma slitHolomorphicLogPow_re_eq (μ α β : ℝ) {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    planarRadius p ^ μ * ((Complex.log (planarRadius p)).re * Real.cos (μ * planarAngle p + α) -
      (planarAngle p + β) * Real.sin (μ * planarAngle p + α)) =
      (slitHolomorphicLogPow μ α β (toComplexCLM p)).re := by
  rw [(by simp only [slitHolomorphicLogPow, slitHolomorphicPow]; ring :
    slitHolomorphicLogPow μ α β (toComplexCLM p) =
      (Complex.log (toComplexCLM p) + (β : ℂ) * Complex.I) *
        slitHolomorphicPow μ α (toComplexCLM p)),
    log_toComplexCLM_add, slitHolomorphicPow_eq_polar_exp μ α hp, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero, Complex.add_im, Complex.mul_I_im, zero_add, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring

private lemma z_inv_mul_slitHolomorphicPow (μ α : ℝ) {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ * slitHolomorphicPow μ α z = slitHolomorphicPow (μ - 1) α z := by
  have hz_inv : z⁻¹ = Complex.exp (-Complex.log z) := by rw [Complex.exp_neg, Complex.exp_log hz]
  simp only [slitHolomorphicPow, hz_inv]
  calc Complex.exp (-Complex.log z) *
        (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((μ : ℂ) * Complex.log z))
      = Complex.exp ((α : ℂ) * Complex.I) *
          (Complex.exp (-Complex.log z) * Complex.exp ((μ : ℂ) * Complex.log z)) := by ring
    _ = Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((μ - 1 : ℝ) : ℂ) * Complex.log z) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

private lemma hasDerivAt_slitHolomorphicPow (μ α : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (slitHolomorphicPow μ α) ((μ : ℂ) * slitHolomorphicPow (μ - 1) α z) z := by
  have hd : HasDerivAt (fun w ↦ Complex.exp ((μ : ℂ) * Complex.log w))
      (Complex.exp ((μ : ℂ) * Complex.log z) * ((μ : ℂ) * z⁻¹)) z :=
    (((Complex.hasDerivAt_exp ((μ : ℂ) * Complex.log z)).comp z
      ((Complex.hasDerivAt_log hz).const_mul (μ : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  refine (hd.const_mul (Complex.exp ((α : ℂ) * Complex.I))).congr_deriv ?_
  calc Complex.exp ((α : ℂ) * Complex.I) * (Complex.exp ((μ : ℂ) * Complex.log z) * ((μ : ℂ) * z⁻¹))
      = (μ : ℂ) * (z⁻¹ * slitHolomorphicPow μ α z) := by simp only [slitHolomorphicPow]; ring
    _ = (μ : ℂ) * slitHolomorphicPow (μ - 1) α z := by
        rw [z_inv_mul_slitHolomorphicPow μ α (Complex.slitPlane_ne_zero hz)]

private lemma hasDerivAt_slitHolomorphicLogPow (μ α β : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (slitHolomorphicLogPow μ α β)
      (slitHolomorphicPow (μ - 1) α z + (μ : ℂ) * slitHolomorphicLogPow (μ - 1) α β z) z := by
  rw [(by ext w; simp only [slitHolomorphicLogPow, slitHolomorphicPow]; ring :
    slitHolomorphicLogPow μ α β =
      fun w ↦ (Complex.log w + (β : ℂ) * Complex.I) * slitHolomorphicPow μ α w)]
  have hd_log : HasDerivAt (fun w ↦ Complex.log w + (β : ℂ) * Complex.I) z⁻¹ z := by
    simpa using (Complex.hasDerivAt_log hz).add_const ((β : ℂ) * Complex.I)
  refine (hd_log.mul (hasDerivAt_slitHolomorphicPow μ α hz)).congr_deriv ?_
  rw [z_inv_mul_slitHolomorphicPow μ α (Complex.slitPlane_ne_zero hz)]
  simp only [slitHolomorphicLogPow, slitHolomorphicPow]; ring

private lemma contDiffAt_slitHolomorphicLogPow_re (μ α β : ℝ) {p : ℝ × ℝ} (hp : p ∈ planarSlitSet)
    (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun q ↦ (slitHolomorphicLogPow μ α β (toComplexCLM q)).re) p := by
  have hz : toComplexCLM p ∈ Complex.slitPlane := by
    simpa [toComplexCLM_apply] using mem_planarSlitSet_iff_slitPlane.mp hp
  have hlog : ContDiffAt ℂ n Complex.log (toComplexCLM p) := Complex.contDiffAt_log hz
  have hc : ContDiffAt ℂ n (slitHolomorphicLogPow μ α β) (toComplexCLM p) :=
    (contDiffAt_const.mul (hlog.add contDiffAt_const)).mul
      (Complex.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul hlog))
  exact Complex.reCLM.contDiff.contDiffAt.comp p
    ((hc.restrict_scalars ℝ).comp p toComplexCLM.contDiff.contDiffAt)

private lemma polarHarmonicMode_jet (μ α : ℝ) (ν : ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    planarNormalDeriv (polarHarmonicMode μ α) ν p =
        ((μ : ℂ) * slitHolomorphicPow (μ - 1) α (toComplexCLM p) * toComplexCLM ν).re ∧
      planarGradSq (polarHarmonicMode μ α) p =
        ‖(μ : ℂ) * slitHolomorphicPow (μ - 1) α (toComplexCLM p)‖ ^ 2 ∧
      planarLaplacian (polarHarmonicMode μ α) p = 0 ∧
      planarHessianFrobSq (polarHarmonicMode μ α) p =
        2 * ‖(μ : ℂ) * (((μ - 1 : ℝ) : ℂ) *
          slitHolomorphicPow (μ - 1 - 1) α (toComplexCLM p))‖ ^ 2 :=
  holomorphic_re_jet
    (fun _ hz' ↦ hasDerivAt_slitHolomorphicPow μ α hz')
    (fun _ hz' ↦ (hasDerivAt_slitHolomorphicPow (μ - 1) α hz').const_mul (μ : ℂ))
    (polarHarmonicMode μ α) ν (by simpa [toComplexCLM_apply] using
      mem_planarSlitSet_iff_slitPlane.mp hp)
    (fun _ hq ↦ slitHolomorphicPow_re_eq μ α
      (mem_planarSlitSet_iff_slitPlane.mpr (by simpa [toComplexCLM_apply] using hq)))

private lemma toComplexCLM_unitAngular (θ : ℝ) :
    toComplexCLM (-Real.sin θ, Real.cos θ) = Complex.I * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [toComplexCLM_apply, Complex.exp_mul_I]
  push_cast; linear_combination -Complex.sin (θ : ℂ) * Complex.I_sq

/-- Smoothness, harmonicity, and polar angular directional derivative of any function agreeing on
`planarSlitSet` with $r^\mu (\log r \cos(\mu\theta + \alpha) - (\theta + \beta)\sin(\mu\theta +
\alpha))$. -/
lemma shiftedLogPolar_smooth_harmonic_normalDeriv (μ α β : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : ∀ q ∈ planarSlitSet, u q = planarRadius q ^ μ *
      ((Complex.log (planarRadius q)).re * Real.cos (μ * planarAngle q + α) -
        (planarAngle q + β) * Real.sin (μ * planarAngle q + α))) :
    (∀ n : WithTop ℕ∞, ContDiffOn ℝ n u planarSlitSet) ∧
      (∀ p ∈ planarSlitSet, planarLaplacian u p = 0) ∧
      (∀ {r θ : ℝ}, 0 < r → θ ∈ Ioo (-Real.pi) Real.pi →
        planarNormalDeriv u (-Real.sin θ, Real.cos θ) (r * Real.cos θ, r * Real.sin θ) =
          r ^ (μ - 1) * (-μ * (Complex.log r).re * Real.sin (μ * θ + α) -
            Real.sin (μ * θ + α) - μ * (θ + β) * Real.cos (μ * θ + α))) := by
  have hu_re : ∀ q ∈ planarSlitSet, u q = (slitHolomorphicLogPow μ α β (toComplexCLM q)).re :=
    fun q hq ↦ (hu q hq).trans (slitHolomorphicLogPow_re_eq μ α β hq)
  have hjet : ∀ (ν : ℝ × ℝ) {p : ℝ × ℝ}, p ∈ planarSlitSet →
      planarNormalDeriv u ν p =
          ((slitHolomorphicPow (μ - 1) α (toComplexCLM p) +
            (μ : ℂ) * slitHolomorphicLogPow (μ - 1) α β (toComplexCLM p)) * toComplexCLM ν).re ∧
        planarLaplacian u p = 0 := fun ν {p} hp ↦ by
    have hj := holomorphic_re_jet
      (fun _ hz' ↦ hasDerivAt_slitHolomorphicLogPow μ α β hz')
      (fun _ hz' ↦ (hasDerivAt_slitHolomorphicPow (μ - 1) α hz').add
        ((hasDerivAt_slitHolomorphicLogPow (μ - 1) α β hz').const_mul (μ : ℂ)))
      u ν (by simpa [toComplexCLM_apply] using mem_planarSlitSet_iff_slitPlane.mp hp)
      (fun q hq ↦ hu_re q
        (mem_planarSlitSet_iff_slitPlane.mpr (by simpa [toComplexCLM_apply] using hq)))
    exact ⟨hj.1, hj.2.2.1⟩
  refine ⟨fun n p hp ↦ ((contDiffAt_slitHolomorphicLogPow_re μ α β hp n).congr_of_eventuallyEq
      (by filter_upwards [isOpen_planarSlitSet.mem_nhds hp] with q hq
          exact hu_re q hq)).contDiffWithinAt,
    fun p hp ↦ (hjet 0 hp).2, fun {r θ} hr hθ ↦ ?_⟩
  set p : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
  have hp : p ∈ planarSlitSet := polar_mem_planarSlitSet hr hθ
  rw [(hjet (-Real.sin θ, Real.cos θ) hp).1,
    (by simp only [slitHolomorphicLogPow, slitHolomorphicPow]; ring :
      slitHolomorphicLogPow (μ - 1) α β (toComplexCLM p) =
        (Complex.log (toComplexCLM p) + (β : ℂ) * Complex.I) *
          slitHolomorphicPow (μ - 1) α (toComplexCLM p)),
    log_toComplexCLM_add, slitHolomorphicPow_eq_polar_exp (μ - 1) α hp,
    planarRadius_polar hr.le θ, planarAngle_polar hr ⟨hθ.1, hθ.2.le⟩, toComplexCLM_unitAngular]
  have hexp_mul : Complex.exp ((((μ - 1) * θ + α : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((μ * θ + α : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [(by rw [← hexp_mul]; push_cast; ring :
      ((((r ^ (μ - 1) : ℝ) : ℂ) *
          Complex.exp ((((μ - 1) * θ + α : ℝ) : ℂ) * Complex.I) +
          (μ : ℂ) * ((((Complex.log r).re : ℂ) + ((θ + β : ℝ) : ℂ) * Complex.I) *
            (((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp ((((μ - 1) * θ + α : ℝ) : ℂ) * Complex.I)))) *
          (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) =
        Complex.I * (((r ^ (μ - 1) : ℝ) : ℂ) *
          ((1 + ((μ * (Complex.log r).re : ℝ) : ℂ) + ((μ * (θ + β) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((μ * θ + α : ℝ) : ℂ) * Complex.I)))),
    Complex.I_mul_re, Complex.im_ofReal_mul, Complex.mul_im]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero, Complex.add_im, Complex.one_im, zero_add, Complex.mul_I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring

/-- Linear combination rule for `planarNormalDeriv` of $C^1$ functions. -/
lemma planarNormalDeriv_linear_comb (a b : ℝ) {u v : ℝ × ℝ → ℝ} (ν : ℝ × ℝ) {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p) :
    planarNormalDeriv (fun q ↦ a * u q + b * v q) ν p =
      a * planarNormalDeriv u ν p + b * planarNormalDeriv v ν p := by
  have hdx : planarDx (fun q ↦ a * u q + b * v q) p = a * planarDx u p + b * planarDx v p :=
    (((((hu.comp p.1 (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt
      one_ne_zero).hasDerivAt.const_mul a).add
      (((hv.comp p.1 (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt
      one_ne_zero).hasDerivAt.const_mul b)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  have hdy : planarDy (fun q ↦ a * u q + b * v q) p = a * planarDy u p + b * planarDy v p :=
    (((((hu.comp p.2 (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt
      one_ne_zero).hasDerivAt.const_mul a).add
      (((hv.comp p.2 (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt
      one_ne_zero).hasDerivAt.const_mul b)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  rw [planarNormalDeriv_apply, hdx, hdy, planarNormalDeriv_apply, planarNormalDeriv_apply]; ring

/-- Harmonicity of any linear combination on `planarSlitSet` of `polarHarmonicMode μ α₁` and a
shifted logarithmic-power profile of exponent `μ`. -/
lemma planarLaplacian_pow_add_shiftedLogPolar (a b μ α₁ α₂ β : ℝ) {u v : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ∈ planarSlitSet)
    (hv : ∀ q ∈ planarSlitSet, v q = planarRadius q ^ μ *
      ((Complex.log (planarRadius q)).re * Real.cos (μ * planarAngle q + α₂) -
        (planarAngle q + β) * Real.sin (μ * planarAngle q + α₂)))
    (hu : ∀ q ∈ planarSlitSet, u q = a * polarHarmonicMode μ α₁ q + b * v q) :
    planarLaplacian u p = 0 :=
  (holomorphic_re_jet
    (F := fun z ↦ (a : ℂ) * slitHolomorphicPow μ α₁ z +
      (b : ℂ) * slitHolomorphicLogPow μ α₂ β z)
    (fun _ hz ↦ ((hasDerivAt_slitHolomorphicPow μ α₁ hz).const_mul (a : ℂ)).add
      ((hasDerivAt_slitHolomorphicLogPow μ α₂ β hz).const_mul (b : ℂ)))
    (fun _ hz ↦
      (((hasDerivAt_slitHolomorphicPow (μ - 1) α₁ hz).const_mul (μ : ℂ)).const_mul (a : ℂ)).add
        (((hasDerivAt_slitHolomorphicPow (μ - 1) α₂ hz).add
          ((hasDerivAt_slitHolomorphicLogPow (μ - 1) α₂ β hz).const_mul
            (μ : ℂ))).const_mul (b : ℂ)))
    u 0 (by simpa [toComplexCLM_apply] using mem_planarSlitSet_iff_slitPlane.mp hp)
    (fun q hq ↦ by
      have hqs := mem_planarSlitSet_iff_slitPlane.mpr (by simpa [toComplexCLM_apply] using hq)
      rw [hu q hqs, hv q hqs, slitHolomorphicPow_re_eq μ α₁ hqs,
        slitHolomorphicLogPow_re_eq μ α₂ β hqs]
      simp [Complex.add_re])).2.2.1

/-- Smoothness $u_{\mu, \alpha} \in C^n(\mathcal{S}_{\mathrm{slit}})$ on the slit plane. -/
theorem contDiffOn_polarHarmonicMode_planarSlitSet (μ α : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (polarHarmonicMode μ α) planarSlitSet := fun p hp ↦ by
  have hz : toComplexCLM p ∈ Complex.slitPlane := by
    simpa [toComplexCLM_apply] using mem_planarSlitSet_iff_slitPlane.mp hp
  have hc : ContDiffAt ℂ n (slitHolomorphicPow μ α) (toComplexCLM p) :=
    contDiffAt_const.mul
      (Complex.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul (Complex.contDiffAt_log hz)))
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p
    ((hc.restrict_scalars ℝ).comp p toComplexCLM.contDiff.contDiffAt)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_planarSlitSet.mem_nhds hp] with q hq
          exact slitHolomorphicPow_re_eq μ α hq)).contDiffWithinAt

/-- Smoothness $w_{\mu, \alpha} \in C^n(\mathcal{S}_{\mathrm{slit}})$ on the slit plane. -/
theorem contDiffOn_logPolarHarmonicMode_planarSlitSet (μ α : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (logPolarHarmonicMode μ α) planarSlitSet :=
  (shiftedLogPolar_smooth_harmonic_normalDeriv μ α 0 fun q hq ↦ by
    simpa using logPolarHarmonicMode_apply_of_pos μ α (planarRadius_pos_of_mem_planarSlitSet hq)).1
      n

/-- Classical pointwise harmonicity $\Delta u_{\mu, \alpha}(p) = 0$ on
$\mathcal{S}_{\mathrm{slit}}$. -/
theorem planarLaplacian_polarHarmonicMode (μ α : ℝ) {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    planarLaplacian (polarHarmonicMode μ α) p = 0 := (polarHarmonicMode_jet μ α 0 hp).2.2.1

/-- Classical pointwise harmonicity $\Delta w_{\mu, \alpha}(p) = 0$ on
$\mathcal{S}_{\mathrm{slit}}$. -/
theorem planarLaplacian_logPolarHarmonicMode (μ α : ℝ) {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    planarLaplacian (logPolarHarmonicMode μ α) p = 0 :=
  (shiftedLogPolar_smooth_harmonic_normalDeriv μ α 0 fun q hq ↦ by
    simpa using
      logPolarHarmonicMode_apply_of_pos μ α (planarRadius_pos_of_mem_planarSlitSet hq)).2.1
      p hp

private lemma norm_slitHolomorphicPow (s α : ℝ) {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    ‖slitHolomorphicPow s α (toComplexCLM p)‖ = planarRadius p ^ s := by
  rw [slitHolomorphicPow_eq_polar_exp s α hp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (planarRadius_nonneg p) s)]

/-- Angle-independent squared gradient norm
$|\nabla u_{\mu, \alpha}(p)|^2 = \mu^2 r(p)^{2\mu - 2}$ on $\mathcal{S}_{\mathrm{slit}}$. -/
theorem planarGradSq_polarHarmonicMode (μ α : ℝ) {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    planarGradSq (polarHarmonicMode μ α) p = μ ^ 2 * planarRadius p ^ (2 * μ - 2) := by
  have hr_pos := planarRadius_pos_of_mem_planarSlitSet hp
  rw [(polarHarmonicMode_jet μ α 0 hp).2.1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_slitHolomorphicPow (μ - 1) α hp, mul_pow, sq_abs,
    ← Real.rpow_natCast (planarRadius p ^ (μ - 1)), ← Real.rpow_mul hr_pos.le]
  congr 2; norm_num; ring

/-- Angle-independent squared Frobenius Hessian norm
$|D^2 u_{\mu, \alpha}(p)|_{\mathrm{F}}^2 = 2\mu^2(\mu - 1)^2 r(p)^{2\mu - 4}$ on
$\mathcal{S}_{\mathrm{slit}}$. -/
theorem planarHessianFrobSq_polarHarmonicMode (μ α : ℝ) {p : ℝ × ℝ} (hp : p ∈ planarSlitSet) :
    planarHessianFrobSq (polarHarmonicMode μ α) p =
      2 * μ ^ 2 * (μ - 1) ^ 2 * planarRadius p ^ (2 * μ - 4) := by
  have hr_pos := planarRadius_pos_of_mem_planarSlitSet hp
  rw [(polarHarmonicMode_jet μ α 0 hp).2.2.2, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, norm_slitHolomorphicPow (μ - 1 - 1) α hp,
    mul_pow, mul_pow, sq_abs, sq_abs, ← Real.rpow_natCast (planarRadius p ^ (μ - 1 - 1)),
    ← Real.rpow_mul hr_pos.le, (by norm_num; ring : (μ - 1 - 1) * ((2 : ℕ) : ℝ) = 2 * μ - 4)]
  ring

/-- Angular directional derivative of `polarHarmonicMode` at $(r\cos\theta, r\sin\theta)$ ($r > 0$,
$\theta \in (-\pi, \pi)$) along $(-\sin\theta, \cos\theta)$. -/
theorem planarNormalDeriv_polarHarmonicMode_polar (μ α : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    planarNormalDeriv (polarHarmonicMode μ α) (-Real.sin θ, Real.cos θ)
        (r * Real.cos θ, r * Real.sin θ) =
      -μ * r ^ (μ - 1) * Real.sin (μ * θ + α) := by
  have hp := polar_mem_planarSlitSet hr hθ
  rw [(polarHarmonicMode_jet μ α (-Real.sin θ, Real.cos θ) hp).1,
    slitHolomorphicPow_eq_polar_exp (μ - 1) α hp, planarRadius_polar hr.le θ,
    planarAngle_polar hr ⟨hθ.1, hθ.2.le⟩, toComplexCLM_unitAngular]
  have hexp_mul : Complex.exp ((((μ - 1) * θ + α : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((μ * θ + α : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [(by rw [← hexp_mul]; push_cast; ring :
    (μ : ℂ) * (((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp ((((μ - 1) * θ + α : ℝ) : ℂ) * Complex.I)) *
      (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.I * (((μ * r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (((μ * θ + α : ℝ) : ℂ) * Complex.I))),
    Complex.I_mul_re, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]; ring

/-- Expresses the outward normal derivative on the lower boundary ray $\Gamma_-(\omega)$ as the
negated angular unit-vector directional derivative at angle $-\omega / 2$. -/
lemma planarNormalDeriv_lowerRay_eq (u : ℝ × ℝ → ℝ) (ω r : ℝ) :
    planarNormalDeriv u (sectorLowerNormal ω) (r * Real.cos (-ω / 2), r * Real.sin (-ω / 2)) =
      -planarNormalDeriv u (-Real.sin (-ω / 2), Real.cos (-ω / 2))
        (r * Real.cos (-ω / 2), r * Real.sin (-ω / 2)) := by
  rw [(by ext <;> simp [sectorLowerNormal_def, (by ring : -ω / 2 = -(ω / 2))] :
    sectorLowerNormal ω = -(-Real.sin (-ω / 2), Real.cos (-ω / 2)))]
  simp only [planarNormalDeriv_apply, Prod.fst_neg, Prod.snd_neg]; ring

/-- Exact upper-ray outward normal derivative of `polarHarmonicMode` for $\omega \in (0, 2\pi)$. -/
theorem planarNormalDeriv_polarHarmonicMode_upperRay {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    (μ α : ℝ) {p : ℝ × ℝ} (hp : p ∈ sectorUpperRay ω) :
    planarNormalDeriv (polarHarmonicMode μ α) (sectorUpperNormal ω) p =
      -μ * planarRadius p ^ (μ - 1) * Real.sin (μ * (ω / 2) + α) := by
  rcases hp with ⟨r, hr, rfl⟩
  rw [planarRadius_polar hr.le (ω / 2), sectorUpperNormal_def]
  exact planarNormalDeriv_polarHarmonicMode_polar μ α hr
    ⟨by linarith [hω.1, Real.pi_pos], by linarith [hω.2]⟩

/-- Exact lower-ray outward normal derivative of `polarHarmonicMode` for $\omega \in (0, 2\pi)$. -/
theorem planarNormalDeriv_polarHarmonicMode_lowerRay {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    (μ α : ℝ) {p : ℝ × ℝ} (hp : p ∈ sectorLowerRay ω) :
    planarNormalDeriv (polarHarmonicMode μ α) (sectorLowerNormal ω) p =
      μ * planarRadius p ^ (μ - 1) * Real.sin (-μ * (ω / 2) + α) := by
  rcases hp with ⟨r, hr, rfl⟩
  rw [planarNormalDeriv_lowerRay_eq, planarNormalDeriv_polarHarmonicMode_polar μ α hr
      ⟨by linarith [hω.2], by linarith [hω.1, Real.pi_pos]⟩,
    planarRadius_polar hr.le (-ω / 2)]; ring_nf

/-- Every symmetric corner Neumann eigenmode $U_{m, \omega}$ ($m \in \mathbb{N}$,
$\omega \in (0, 2\pi)$) has zero outward normal flux along $\Gamma_+(\omega)$. -/
theorem planarNormalDeriv_cornerNeumannMode_upperRay {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ sectorUpperRay ω) :
    planarNormalDeriv (cornerNeumannMode m ω) (sectorUpperNormal ω) p = 0 := by
  rw [cornerNeumannMode_def, planarNormalDeriv_polarHarmonicMode_upperRay hω _ _ hp]
  have hω_ne : ω ≠ 0 := hω.1.ne'
  rw [(by rw [cornerNeumannExponent_apply]; field_simp; ring :
    cornerNeumannExponent m ω * (ω / 2) + (m : ℝ) * Real.pi / 2 = (m : ℝ) * Real.pi),
    Real.sin_nat_mul_pi, mul_zero]

/-- Every symmetric corner Neumann eigenmode $U_{m, \omega}$ ($m \in \mathbb{N}$,
$\omega \in (0, 2\pi)$) has zero outward normal flux along $\Gamma_-(\omega)$. -/
theorem planarNormalDeriv_cornerNeumannMode_lowerRay {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ sectorLowerRay ω) :
    planarNormalDeriv (cornerNeumannMode m ω) (sectorLowerNormal ω) p = 0 := by
  rw [cornerNeumannMode_def, planarNormalDeriv_polarHarmonicMode_lowerRay hω _ _ hp]
  have hω_ne : ω ≠ 0 := hω.1.ne'
  rw [(by rw [cornerNeumannExponent_apply]; field_simp; ring :
    -cornerNeumannExponent m ω * (ω / 2) + (m : ℝ) * Real.pi / 2 = 0), Real.sin_zero, mul_zero]

end SectorSlitAndHolomorphicJet

section SectorSobolevThresholds

open Set Filter
open scoped ENNReal Topology

private lemma polar_truncatedSector_props {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi)) (R c s : ℝ) :
    MeasurableSet (Ioo (0 : ℝ) R ×ˢ Ioo (-ω / 2) (ω / 2)) ∧
      polarCoord.symm '' (Ioo (0 : ℝ) R ×ˢ Ioo (-ω / 2) (ω / 2)) = planarTruncatedSector ω R ∧
      InjOn polarCoord.symm (Ioo (0 : ℝ) R ×ˢ Ioo (-ω / 2) (ω / 2)) ∧
      (∀ q ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-ω / 2) (ω / 2),
        HasFDerivWithinAt polarCoord.symm (fderivPolarCoordSymm q)
          (Ioo (0 : ℝ) R ×ˢ Ioo (-ω / 2) (ω / 2)) q) ∧
      (∀ q ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-ω / 2) (ω / 2),
        |(fderivPolarCoordSymm q).det| • (c * planarRadius (polarCoord.symm q) ^ s) =
          c * q.1 ^ (s + 1)) := by
  have hsub : Ioo (0 : ℝ) R ×ˢ Ioo (-ω / 2) (ω / 2) ⊆ polarCoord.target := fun q hq ↦
    ⟨mem_Ioi.mpr hq.1.1, by linarith [hq.2.1, hω.2], by linarith [hq.2.2, hω.2]⟩
  refine ⟨measurableSet_Ioo.prod measurableSet_Ioo,
    polarCoord_symm_image_truncatedSector hω.2.le R, polarCoord.symm.injOn.mono hsub,
    fun q _ ↦ (hasFDerivAt_polarCoord_symm q).hasFDerivWithinAt, fun q hq ↦ ?_⟩
  rw [det_fderivPolarCoordSymm, abs_of_pos hq.1.1, polarCoord_symm_apply,
    planarRadius_polar hq.1.1.le q.2, smul_eq_mul]
  calc q.1 * (c * q.1 ^ s) = c * (q.1 ^ (1 : ℝ) * q.1 ^ s) := by rw [Real.rpow_one]; ring
    _ = c * q.1 ^ (s + 1) := by rw [← Real.rpow_add hq.1.1, add_comm]

private lemma integrableOn_planarRadius_rpow_truncatedSector_iff {ω R c s : ℝ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (hR : 0 < R) (hc : c ≠ 0) :
    IntegrableOn (fun x ↦ c * planarRadius x ^ s) (planarTruncatedSector ω R) volume ↔
      -2 < s := by
  obtain ⟨hT_meas, hT_img, hT_inj, hT_deriv, hT_val⟩ := polar_truncatedSector_props hω R c s
  rw [← hT_img,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hT_meas hT_deriv hT_inj,
    integrableOn_congr_fun hT_val hT_meas, IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  let ν : Measure ℝ := volume.restrict (Ioo (-ω / 2) (ω / 2))
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  have hν_ne : ν ≠ 0 := fun h0 ↦ by
    have hpos : (0 : ℝ≥0∞) < ν univ := by
      simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith [hω.1]
    simp [h0] at hpos
  rw [Integrable.comp_fst_iff (f := fun r : ℝ ↦ c * r ^ (s + 1)) hν_ne]
  have hmul : Integrable (fun r : ℝ ↦ c * r ^ (s + 1)) (volume.restrict (Ioo 0 R)) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (s + 1)) (Ioo 0 R) volume :=
    ⟨fun h ↦ by simpa [IntegrableOn, inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹,
      fun h ↦ h.const_mul c⟩
  rw [hmul, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma setIntegral_planarRadius_rpow_truncatedSector {ω R s : ℝ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (hR : 0 < R) (c : ℝ) (hs : -2 < s) :
    ∫ x in planarTruncatedSector ω R, c * planarRadius x ^ s = ω * c * R ^ (s + 2) / (s + 2) := by
  obtain ⟨hT_meas, hT_img, hT_inj, hT_deriv, hT_val⟩ := polar_truncatedSector_props hω R c s
  rw [← hT_img,
    integral_image_eq_integral_abs_det_fderiv_smul volume hT_meas hT_deriv hT_inj,
    setIntegral_congr_fun hT_meas hT_val, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_fun_fst (fun r : ℝ ↦ c * r ^ (s + 1))]
  have hν_val : (volume.restrict (Ioo (-ω / 2) (ω / 2))).real univ = ω := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [hω.1])]; ring
  have hr_int : (∫ r in Ioo (0 : ℝ) R, c * r ^ (s + 1)) = c * (R ^ (s + 2) / (s + 2)) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by linarith : -1 < s + 1)),
      Real.zero_rpow (by linarith : s + 1 + 1 ≠ 0), sub_zero, (by ring : s + 1 + 1 = s + 2)]
  rw [hν_val, hr_int, smul_eq_mul]; ring

/-- Universal $H^1$ admissibility: for $\omega \in (0, 2\pi)$, $R > 0$, and $\mu > 0$, the squared
gradient $|\nabla u_{\mu, \alpha}|^2$ is integrable on $S_{\omega, R}$. -/
theorem integrableOn_planarGradSq_polarHarmonicMode {ω R μ : ℝ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (hR : 0 < R) (hμ : 0 < μ) (α : ℝ) :
    IntegrableOn (planarGradSq (polarHarmonicMode μ α)) (planarTruncatedSector ω R) volume :=
  ((integrableOn_planarRadius_rpow_truncatedSector_iff (s := 2 * μ - 2) hω hR
    (pow_ne_zero 2 hμ.ne')).mpr (by linarith)).congr_fun
    (fun x hx ↦ (planarGradSq_polarHarmonicMode μ α
      (planarSector_subset_planarSlitSet hω.2.le hx.1)).symm)
    (measurableSet_planarTruncatedSector hω.2.le R)

/-- Exact Dirichlet energy integral
$\int_{S_{\omega, R}} |\nabla u_{\mu, \alpha}|^2 = \frac{\omega\mu}{2} R^{2\mu}$ for
$\omega \in (0, 2\pi)$, $R > 0$, and $\mu > 0$. -/
theorem setIntegral_planarGradSq_polarHarmonicMode {ω R μ : ℝ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (hR : 0 < R) (hμ : 0 < μ) (α : ℝ) :
    ∫ x in planarTruncatedSector ω R, planarGradSq (polarHarmonicMode μ α) x =
      (ω * μ / 2) * R ^ (2 * μ) := by
  rw [setIntegral_congr_fun (measurableSet_planarTruncatedSector hω.2.le R) fun x hx ↦
    planarGradSq_polarHarmonicMode μ α (planarSector_subset_planarSlitSet hω.2.le hx.1),
    setIntegral_planarRadius_rpow_truncatedSector hω hR (μ ^ 2) (by linarith),
    (by ring : 2 * μ - 2 + 2 = 2 * μ)]
  have hμ_ne : μ ≠ 0 := hμ.ne'; field_simp

/-- Every nonconstant corner Neumann eigenmode $U_{m, \omega}$ ($m \ge 1$, $\omega \in (0, 2\pi)$)
has finite Dirichlet energy on $S_{\omega, R}$ ($R > 0$). -/
theorem integrableOn_planarGradSq_cornerNeumannMode {ω R : ℝ} {m : ℕ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (hR : 0 < R) (hm : 1 ≤ m) :
    IntegrableOn (planarGradSq (cornerNeumannMode m ω)) (planarTruncatedSector ω R) volume :=
  integrableOn_planarGradSq_polarHarmonicMode hω hR (cornerNeumannExponent_pos hm hω.1) _

/-- Sharp unweighted $W^{2, p}$ threshold: for $\omega \in (0, 2\pi)$, $R > 0$, $1 \le p$, and
$\mu \notin \{0, 1\}$, $|D^2 u_{\mu, \alpha}|_{\mathrm{F}}^p$ is integrable on $S_{\omega, R}$ if
and only if $\mu > 2 - 2 / p$. -/
theorem integrableOn_rpow_hessianFrob_polarHarmonicMode_iff {ω R p μ : ℝ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (hR : 0 < R) (hp : 1 ≤ p) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (α : ℝ) :
    IntegrableOn (fun x ↦ Real.sqrt (planarHessianFrobSq (polarHarmonicMode μ α) x) ^ p)
        (planarTruncatedSector ω R) volume ↔
      2 - 2 / p < μ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set c := (Real.sqrt 2 * |μ * (μ - 1)|) ^ p
  have hc_pos : 0 < c := Real.rpow_pos_of_pos
    (mul_pos (Real.sqrt_pos.mpr two_pos) (abs_pos.mpr (mul_ne_zero hμ0 (sub_ne_zero.mpr hμ1)))) p
  have hcongr : IntegrableOn
      (fun x ↦ Real.sqrt (planarHessianFrobSq (polarHarmonicMode μ α) x) ^ p)
      (planarTruncatedSector ω R) volume ↔
      IntegrableOn (fun x ↦ c * planarRadius x ^ ((μ - 2) * p))
        (planarTruncatedSector ω R) volume := by
    refine integrableOn_congr_fun (fun x hx ↦ ?_) (measurableSet_planarTruncatedSector hω.2.le R)
    have hr_pos : 0 < planarRadius x := hx.1.1
    rw [planarHessianFrobSq_polarHarmonicMode μ α (planarSector_subset_planarSlitSet hω.2.le hx.1)]
    have hr2 : (planarRadius x ^ (μ - 2)) ^ 2 = planarRadius x ^ (2 * μ - 4) := by
      rw [← Real.rpow_natCast (planarRadius x ^ (μ - 2)), ← Real.rpow_mul hr_pos.le]
      congr 1; norm_num; ring
    have hrad_sq : 2 * μ ^ 2 * (μ - 1) ^ 2 * planarRadius x ^ (2 * μ - 4) =
        (Real.sqrt 2 * |μ * (μ - 1)| * planarRadius x ^ (μ - 2)) ^ 2 := by
      calc 2 * μ ^ 2 * (μ - 1) ^ 2 * planarRadius x ^ (2 * μ - 4)
          = Real.sqrt 2 ^ 2 * |μ * (μ - 1)| ^ 2 * (planarRadius x ^ (μ - 2)) ^ 2 := by
            rw [Real.sq_sqrt two_pos.le, sq_abs, hr2]; ring
        _ = (Real.sqrt 2 * |μ * (μ - 1)| * planarRadius x ^ (μ - 2)) ^ 2 := by ring
    have hbase_nn : 0 ≤ Real.sqrt 2 * |μ * (μ - 1)| := by positivity
    rw [hrad_sq, Real.sqrt_sq (mul_nonneg hbase_nn (Real.rpow_nonneg hr_pos.le _)),
      Real.mul_rpow hbase_nn (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_mul hr_pos.le]
  rw [hcongr, integrableOn_planarRadius_rpow_truncatedSector_iff hω hR hc_pos.ne']
  have hneg : -2 / p = -(2 / p) := by ring
  exact ⟨fun h ↦ by linarith [hneg ▸ (div_lt_iff₀ hp_pos).mpr h],
    fun h ↦ (div_lt_iff₀ hp_pos).mp (by rw [hneg]; linarith)⟩

/-- Convex versus re-entrant $H^2$ dichotomy for the principal mode $U_{1, \omega}$: for
$\omega \in (0, 2\pi)$ and $R > 0$, $|D^2 U_{1, \omega}|_{\mathrm{F}}^2$ is integrable on
$S_{\omega, R}$ if and only if $\omega \le \pi$. -/
theorem integrableOn_planarHessianFrobSq_cornerNeumannMode_one_iff {ω R : ℝ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (hR : 0 < R) :
    IntegrableOn (planarHessianFrobSq (cornerNeumannMode 1 ω))
        (planarTruncatedSector ω R) volume ↔
      ω ≤ Real.pi := by
  by_cases hpi : ω = Real.pi
  · subst hpi; refine ⟨fun _ ↦ le_rfl, fun _ ↦ ?_⟩
    refine integrableOn_zero.congr_fun (fun x hx ↦ ?_)
      (measurableSet_planarTruncatedSector hω.2.le R)
    rw [cornerNeumannMode_def,
      planarHessianFrobSq_polarHarmonicMode _ _ (planarSector_subset_planarSlitSet hω.2.le hx.1),
      cornerNeumannExponent_apply, Nat.cast_one, one_mul, div_self Real.pi_ne_zero]; ring
  · have hμ0 := (cornerNeumannExponent_pos (m := 1) le_rfl hω.1).ne'
    have hμ1 : cornerNeumannExponent 1 ω ≠ 1 := by
      rw [cornerNeumannExponent_apply, Nat.cast_one, one_mul, ne_eq, div_eq_one_iff_eq hω.1.ne']
      exact Ne.symm hpi
    have hsq : IntegrableOn (planarHessianFrobSq (cornerNeumannMode 1 ω))
        (planarTruncatedSector ω R) volume ↔
        IntegrableOn (fun x ↦ Real.sqrt (planarHessianFrobSq (cornerNeumannMode 1 ω) x) ^ (2 : ℝ))
          (planarTruncatedSector ω R) volume :=
      integrableOn_congr_fun
        (fun x _ ↦ by rw [Real.rpow_two, Real.sq_sqrt (planarHessianFrobSq_nonneg _ x)])
        (measurableSet_planarTruncatedSector hω.2.le R)
    rw [hsq, cornerNeumannMode_def,
      integrableOn_rpow_hessianFrob_polarHarmonicMode_iff hω hR (by norm_num) hμ0 hμ1,
      cornerNeumannExponent_apply, Nat.cast_one, one_mul, (by norm_num : (2 : ℝ) - 2 / 2 = 1),
      one_lt_div hω.1]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hpi⟩

/-- Every re-entrant corner $\omega \in (\pi, 2\pi)$ has $\frac{1}{2} < \lambda_1(\omega) < 1$. -/
theorem reentrant_cornerNeumannExponent_one_mem_Ioo {ω : ℝ}
    (hω : ω ∈ Ioo Real.pi (2 * Real.pi)) : cornerNeumannExponent 1 ω ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hω_pos : 0 < ω := lt_trans Real.pi_pos hω.1
  rw [cornerNeumannExponent_apply, Nat.cast_one, one_mul, mem_Ioo, div_lt_iff₀ hω_pos,
    lt_div_iff₀ hω_pos]
  exact ⟨by linarith [hω.2], by linarith [hω.1]⟩

/-- For a re-entrant corner $\omega \in (\pi, 2\pi)$, $R > 0$, and $1 \le p$,
$|D^2 U_{1, \omega}|_{\mathrm{F}} \in L^p(S_{\omega, R})$ holds if and only if
$p < \frac{2}{2 - \pi / \omega}$. -/
theorem integrableOn_rpow_hessianFrob_cornerNeumannMode_one_reentrant_iff {ω R p : ℝ}
    (hω : ω ∈ Ioo Real.pi (2 * Real.pi)) (hR : 0 < R) (hp : 1 ≤ p) :
    IntegrableOn (fun x ↦ Real.sqrt (planarHessianFrobSq (cornerNeumannMode 1 ω) x) ^ p)
        (planarTruncatedSector ω R) volume ↔
      p < 2 / (2 - Real.pi / ω) := by
  have hω0 : ω ∈ Ioo 0 (2 * Real.pi) := ⟨lt_trans Real.pi_pos hω.1, hω.2⟩
  have hμ_mem := reentrant_cornerNeumannExponent_one_mem_Ioo hω
  rw [cornerNeumannMode_def,
    integrableOn_rpow_hessianFrob_polarHarmonicMode_iff hω0 hR hp
      (by linarith [hμ_mem.1]) (ne_of_lt hμ_mem.2),
    cornerNeumannExponent_apply, Nat.cast_one, one_mul]
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [lt_div_iff₀ (by linarith [(div_lt_one hω0.1).mpr hω.1] : 0 < 2 - Real.pi / ω)]
  exact ⟨fun h ↦ by linarith [(lt_div_iff₀ hp_pos).mp (by linarith : 2 - Real.pi / ω < 2 / p)],
    fun h ↦ by linarith [(lt_div_iff₀ hp_pos).mpr (by linarith : (2 - Real.pi / ω) * p < 2)]⟩

/-- Sharp Kondratiev radial weight threshold: for $\omega \in (0, 2\pi) \setminus \{\pi\}$,
$R > 0$, and $\gamma \in \mathbb{R}$, $r^{2\gamma} |D^2 U_{1, \omega}|_{\mathrm{F}}^2$ is
integrable on $S_{\omega, R}$ if and only if $\gamma > 1 - \pi / \omega$. -/
theorem integrableOn_kondratiev_hessianFrobSq_cornerNeumannMode_one_iff {ω R γ : ℝ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (hpi : ω ≠ Real.pi) (hR : 0 < R) :
    IntegrableOn
        (fun x ↦ planarRadius x ^ (2 * γ) * planarHessianFrobSq (cornerNeumannMode 1 ω) x)
        (planarTruncatedSector ω R) volume ↔
      1 - Real.pi / ω < γ := by
  set μ := cornerNeumannExponent 1 ω
  have hμ0 := (cornerNeumannExponent_pos (m := 1) le_rfl hω.1).ne'
  have hμ1 : μ ≠ 1 := by
    simp only [μ, cornerNeumannExponent_apply, Nat.cast_one, one_mul, ne_eq,
      div_eq_one_iff_eq hω.1.ne']; exact Ne.symm hpi
  set c := 2 * μ ^ 2 * (μ - 1) ^ 2
  have hc_ne :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hμ0)) (pow_ne_zero 2 (sub_ne_zero.mpr hμ1))
  rw [integrableOn_congr_fun (g := fun x ↦ c * planarRadius x ^ (2 * γ + 2 * μ - 4))
      (fun x hx ↦ by
        have hxs := planarSector_subset_planarSlitSet hω.2.le hx.1
        rw [cornerNeumannMode_def, planarHessianFrobSq_polarHarmonicMode μ _ hxs]
        calc planarRadius x ^ (2 * γ) * (c * planarRadius x ^ (2 * μ - 4))
            = c * (planarRadius x ^ (2 * γ) * planarRadius x ^ (2 * μ - 4)) := by ring
          _ = c * planarRadius x ^ (2 * γ + 2 * μ - 4) := by
            rw [← Real.rpow_add hx.1.1]; congr 2; ring)
      (measurableSet_planarTruncatedSector hω.2.le R),
    integrableOn_planarRadius_rpow_truncatedSector_iff hω hR hc_ne,
    (by simp [μ, cornerNeumannExponent_apply] : μ = Real.pi / ω)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Principal corner Neumann exponent $\lambda_1(3\pi / 2) = 2 / 3$ at $\omega = 3\pi / 2$. -/
theorem cornerNeumannExponent_one_lShaped : cornerNeumannExponent 1 (3 * Real.pi / 2) = 2 / 3 := by
  rw [cornerNeumannExponent_apply, Nat.cast_one, one_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- L-shaped corner obstruction at opening angle $\omega = 3\pi / 2$: for every $R > 0$,
$|\nabla U_{1, 3\pi/2}|^2 \in L^1(S_{3\pi/2, R})$, $|D^2 U_{1, 3\pi/2}|_{\mathrm{F}} \in
L^p(S_{3\pi/2, R})$ ($1 \le p$) iff $p < 3 / 2$, and $r^\gamma |D^2 U_{1, 3\pi/2}|_{\mathrm{F}}
\in L^2(S_{3\pi/2, R})$ iff $\gamma > 1 / 3$. -/
theorem lShaped_cornerNeumannMode_obstruction {R : ℝ} (hR : 0 < R) :
    IntegrableOn (planarGradSq (cornerNeumannMode 1 (3 * Real.pi / 2)))
        (planarTruncatedSector (3 * Real.pi / 2) R) volume ∧
      (∀ {p : ℝ}, 1 ≤ p →
        (IntegrableOn
          (fun x ↦ Real.sqrt (planarHessianFrobSq (cornerNeumannMode 1 (3 * Real.pi / 2)) x) ^ p)
          (planarTruncatedSector (3 * Real.pi / 2) R) volume ↔ p < 3 / 2)) ∧
      (∀ γ : ℝ,
        IntegrableOn
          (fun x ↦ planarRadius x ^ (2 * γ) *
            planarHessianFrobSq (cornerNeumannMode 1 (3 * Real.pi / 2)) x)
          (planarTruncatedSector (3 * Real.pi / 2) R) volume ↔ 1 / 3 < γ) := by
  have hω_re : 3 * Real.pi / 2 ∈ Ioo Real.pi (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hω0 : 3 * Real.pi / 2 ∈ Ioo 0 (2 * Real.pi) := ⟨lt_trans Real.pi_pos hω_re.1, hω_re.2⟩
  have hdiv : Real.pi / (3 * Real.pi / 2) = 2 / 3 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
  refine ⟨integrableOn_planarGradSq_cornerNeumannMode hω0 hR le_rfl, fun hp ↦ ?_, fun γ ↦ ?_⟩
  · rw [integrableOn_rpow_hessianFrob_cornerNeumannMode_one_reentrant_iff hω_re hR hp, hdiv]
    norm_num
  · rw [integrableOn_kondratiev_hessianFrobSq_cornerNeumannMode_one_iff hω0 hω_re.1.ne' hR, hdiv]
    norm_num

/-- Active convex-corner witness: on the right-angle quadrant sector $\omega = \pi / 2$ of unit
radius $R = 1$, $|D^2 U_{1, \pi / 2}|_{\mathrm{F}}^2$ is Lebesgue integrable. -/
theorem convex_quadrant_hessianFrobSq_integrableOn :
    IntegrableOn (planarHessianFrobSq (cornerNeumannMode 1 (Real.pi / 2)))
      (planarTruncatedSector (Real.pi / 2) 1) volume :=
  (integrableOn_planarHessianFrobSq_cornerNeumannMode_one_iff
    ⟨by positivity, by linarith [Real.pi_pos]⟩ zero_lt_one).mpr (by linarith [Real.pi_pos])

/-- Active re-entrant obstruction witness: on the L-shaped sector $\omega = 3\pi / 2$ of unit
radius $R = 1$, $|D^2 U_{1, 3\pi / 2}|_{\mathrm{F}}^2$ is NOT Lebesgue integrable. -/
theorem lShaped_hessianFrobSq_not_integrableOn :
    ¬ IntegrableOn (planarHessianFrobSq (cornerNeumannMode 1 (3 * Real.pi / 2)))
        (planarTruncatedSector (3 * Real.pi / 2) 1) volume := by
  rw [integrableOn_planarHessianFrobSq_cornerNeumannMode_one_iff
    ⟨by positivity, by linarith [Real.pi_pos]⟩ zero_lt_one]
  linarith [Real.pi_pos]

end SectorSobolevThresholds

end MeasureTheory
