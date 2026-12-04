module

public import PaperLib.Analysis.Complex.Fuchsian.LengthSpectrum
public import PaperLib.Analysis.Complex.Fuchsian.NonElementary
public import PaperLib.Geometry.Hyperbolic.CollarHarmonic
public import PaperLib.NumberTheory.SelbergZeta.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Covolume
public import TauCeti.MeasureTheory.Group.DirichletDomain.Thick

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Fuchsian.Jorgensen
import TauCeti.Analysis.Complex.Fuchsian.Margulis
import TauCeti.Analysis.Complex.Fuchsian.Systole
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.MeasureTheory.Group.Action
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Fuchsian Translation Lengths, Halpern–Keen Collars, and Thick–Thin Decomposition

This module develops marked Fuchsian translation-length spectra, Halpern–Keen hyperbolic collar
geometry (including exact equivalence with `UpperHalfPlane.collarTransverseLength`), Jørgensen
collar disjointness along hyperbolic axes, the Margulis thick–thin decomposition at threshold
$\varepsilon \le 1 / 4$, hyperbolic systoles, and quantitative Mumford compactness bounds on the
upper half-plane $\mathbb{H}$ under standard Lean axioms:

1. **Marked Fuchsian Translation Lengths, Halpern–Keen Collar Geometry, and Jørgensen Disjointness**
   (`MarkedTranslationLength`, `CollarGeometry`, `JorgensenCollar`):
   - `markedTranslationLength` on representations $\rho : G \to \mathrm{PSL}(2, \mathbb{R})$ with
     conjugacy invariance in both $G$ and $\mathrm{PSL}(2, \mathbb{R})$, power homogeneity, and
     hyperbolic positivity characterization.
   - `collarHalfWidth` $w(\ell) = \mathrm{arsinh}((\sinh(\ell / 2))^{-1})$ and `collarArea`
     $2\ell \sinh(w(\ell)) = 2\ell / \sinh(\ell / 2)$, satisfying
     $\sinh w(\ell)\sinh(\ell / 2) = 1$, $\cosh w(\ell) = \cosh(\ell / 2) / \sinh(\ell / 2)$,
     canonical bridge `collarHalfWidth_eq_collarTransverseLength` identifying
     `Fuchsian.collarHalfWidth ℓ` with `UpperHalfPlane.collarTransverseLength ℓ` for $\ell > 0$,
     involutive duality $2 w(2 w(\ell)) = \ell$, strict antitonicity on $(0, \infty)$, boundary
     limits $+\infty$ at $0^+$ and $0$ at $+\infty$, Fermi collar area integral
     `integral_cosh_collarHalfWidth`, sharp bound `collarArea ℓ < 4`, pinching limit $4$ at $0^+$,
     and Gauss–Bonnet pants-collar area bound `sum_collarArea_lt_gaussBonnet`.
   - Concrete Jørgensen collar disjointness `jorgensen_collar_disjointness_dilation` on
     $\mathbb{H}$ around the axis of $\mathrm{dilation}(\ell)$ in any discrete subgroup of
     $\mathrm{PSL}(2, \mathbb{R})$.
2. **Thick–Thin Margulis Decomposition, Hyperbolic Systoles, and Quantitative Mumford Bounds**
   (`ThickThinAndMargulis`, `SystoleAndMumford`):
   - `thinPart` as the complement of `TauCeti.thickPart`, quotient thick-part compactness for
     cofinite Fuchsian groups (`isCompact_quotient_thickPart`), non-conjugacy of parabolics to
     their inverses (`not_isConj_inv_of_isParabolic`), pairwise commutativity of short-displacement
     elements (`commute_of_dist_smul_le_quarter`), and cyclicity of the local Margulis thin
     subgroup `margulisSubgroup` at radius $\varepsilon \le 1 / 4$ in torsion-free Fuchsian groups
     (`isCyclic_margulisSubgroup`).
   - `hyperbolicSystole` with positivity `hyperbolicSystole_pos_of_isCofinite` for every cofinite
     Fuchsian group, thick-universe equivalence on cocompact torsion-free groups, geodesic
     star-shapedness of `TauCeti.dirichletDomain`, and explicit quantitative Mumford diameter bound
     `dist_le_mumfordBound_of_mem_dirichletDomain`.
3. **Concrete Surface-Group, Parabolic Cusp, and Dilation Witnesses** (`Witnesses`):
   - Positive and sharpness witnesses on closed surface groups
     (`hyperbolicSurfaceGroup_systole_and_mumford_witness`), parabolic cusps
     (`parabolic_zpowers_thinPart_and_systole_witness`), and hyperbolic dilations
     (`dilation_zpowers_systole_and_thinPart_witness`).

## Main declarations

- `Fuchsian.markedTranslationLength`, `Fuchsian.collarHalfWidth`, `Fuchsian.collarArea`,
  `Fuchsian.sinh_collarHalfWidth_mul_sinh_half`, `Fuchsian.collarHalfWidth_eq_log_coth_quarter`,
  `Fuchsian.collarHalfWidth_eq_collarTransverseLength`, `Fuchsian.strictAntiOn_collarHalfWidth`,
  `Fuchsian.integral_cosh_collarHalfWidth`, `Fuchsian.collarArea_lt_four`,
  `Fuchsian.tendsto_collarArea_nhdsWithin_zero`, `Fuchsian.sum_collarArea_lt_gaussBonnet`,
  `Fuchsian.jorgensen_collar_disjointness_dilation`
- `Fuchsian.thinPart`, `Fuchsian.margulisSubgroup`, `Fuchsian.commute_of_dist_smul_le_quarter`,
  `Fuchsian.isCyclic_margulisSubgroup`, `Fuchsian.hyperbolicSystole`,
  `Fuchsian.hyperbolicSystole_pos_of_isCofinite`,
  `Fuchsian.thickPart_eq_univ_iff_le_hyperbolicSystole`,
  `Fuchsian.dist_le_mumfordBound_of_mem_dirichletDomain`
- `Fuchsian.hyperbolicSurfaceGroup_systole_and_mumford_witness`,
  `Fuchsian.parabolic_zpowers_thinPart_and_systole_witness`,
  `Fuchsian.dilation_zpowers_systole_and_thinPart_witness`
-/

public section

noncomputable section

open Filter MeasureTheory Metric MulAction Real Set UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Topology

namespace Fuchsian

open Matrix.ProjectiveSpecialLinearGroup (IsElliptic IsHyperbolic IsParabolic
  isElliptic_conj_iff isElliptic_mk_iff_abs_trace_lt_two isHyperbolic_mk_iff_two_lt_abs_trace
  isParabolic_iff_exists_conj_upperRightHom isParabolic_upperRightHom_iff
  mk_mul_upperRightHom_mul_inv mk_smul_infty_eq_infty_iff mk_smul_zero_eq_infty_iff
  translationLength translationLength_conj translationLength_dilation translationLength_inv
  translationLength_le_dist_smul translationLength_nonneg translationLength_one
  translationLength_pos_iff_isHyperbolic translationLength_pow translationLength_zpow
  upperRightHom upperRightHom_injective)
open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Marked Translation Lengths, Halpern–Keen Collars, and Jørgensen Collar Disjointness -/

section MarkedTranslationLength

variable {G : Type*} [Group G]

/-- Marked hyperbolic translation length $\ell_\rho(\gamma) = \ell_{\mathbb{H}}(\rho(\gamma))$ of a
group element $\gamma \in G$ under a representation $\rho : G \to \mathrm{PSL}(2, \mathbb{R})$. -/
def markedTranslationLength (ρ : G →* PSL(2, ℝ)) (γ : G) : ℝ :=
  translationLength (ρ γ)

/-- Definitional unfolding of `Fuchsian.markedTranslationLength`. -/
theorem markedTranslationLength_def (ρ : G →* PSL(2, ℝ)) (γ : G) :
    markedTranslationLength ρ γ = translationLength (ρ γ) := by
  rfl

/-- Marked translation lengths are nonnegative. -/
theorem markedTranslationLength_nonneg (ρ : G →* PSL(2, ℝ)) (γ : G) :
    0 ≤ markedTranslationLength ρ γ :=
  translationLength_nonneg (ρ γ)

/-- The identity element has marked translation length $0$. -/
@[simp, grind =]
theorem markedTranslationLength_one (ρ : G →* PSL(2, ℝ)) :
    markedTranslationLength ρ 1 = 0 := by
  rw [markedTranslationLength_def, map_one, translationLength_one]

/-- Inversion in $G$ preserves `markedTranslationLength`. -/
@[simp, grind =]
theorem markedTranslationLength_inv (ρ : G →* PSL(2, ℝ)) (γ : G) :
    markedTranslationLength ρ γ⁻¹ = markedTranslationLength ρ γ := by
  rw [markedTranslationLength_def, map_inv, translationLength_inv, markedTranslationLength_def]

/-- Conjugation in $G$ preserves `markedTranslationLength`, so $\ell_\rho$ depends only on the
conjugacy class (free homotopy loop class) of $\gamma$. -/
@[simp, grind =]
theorem markedTranslationLength_conj_elem (ρ : G →* PSL(2, ℝ)) (α γ : G) :
    markedTranslationLength ρ (α * γ * α⁻¹) = markedTranslationLength ρ γ := by
  rw [markedTranslationLength_def, map_mul, map_mul, map_inv, translationLength_conj,
    markedTranslationLength_def]

/-- Conjugating a representation $\rho$ by an ambient isometry
$\sigma \in \mathrm{PSL}(2, \mathbb{R})$ preserves all marked translation lengths. -/
@[simp, grind =]
theorem markedTranslationLength_conj_rep (σ : PSL(2, ℝ)) (ρ : G →* PSL(2, ℝ)) (γ : G) :
    markedTranslationLength ((↑(MulAut.conj σ) : PSL(2, ℝ) →* PSL(2, ℝ)).comp ρ) γ =
      markedTranslationLength ρ γ := by
  simp [markedTranslationLength_def]

/-- Natural-power homogeneity $\ell_\rho(\gamma^n) = n\,\ell_\rho(\gamma)$ for all
$n \in \mathbb{N}$. -/
theorem markedTranslationLength_pow (ρ : G →* PSL(2, ℝ)) (γ : G) (n : ℕ) :
    markedTranslationLength ρ (γ ^ n) = (n : ℝ) * markedTranslationLength ρ γ := by
  rw [markedTranslationLength_def, map_pow, translationLength_pow, markedTranslationLength_def]

/-- Integer-power homogeneity $\ell_\rho(\gamma^n) = |n|\,\ell_\rho(\gamma)$ for all
$n \in \mathbb{Z}$. -/
theorem markedTranslationLength_zpow (ρ : G →* PSL(2, ℝ)) (γ : G) (n : ℤ) :
    markedTranslationLength ρ (γ ^ n) = |(n : ℝ)| * markedTranslationLength ρ γ := by
  rw [markedTranslationLength_def, map_zpow, translationLength_zpow, markedTranslationLength_def]

/-- $\ell_\rho(\gamma) > 0$ if and only if $\rho(\gamma)$ is hyperbolic in
$\mathrm{PSL}(2, \mathbb{R})$. -/
theorem markedTranslationLength_pos_iff (ρ : G →* PSL(2, ℝ)) (γ : G) :
    0 < markedTranslationLength ρ γ ↔ IsHyperbolic (ρ γ) := by
  rw [markedTranslationLength_def, translationLength_pos_iff_isHyperbolic]

end MarkedTranslationLength

/-! #### Halpern–Keen collar half-width and collar area -/

section CollarGeometry

/-- **Halpern–Keen hyperbolic half-collar width**
$w(\ell) = \mathrm{arsinh}((\sinh(\ell / 2))^{-1})$ around a simple closed geodesic of length
$\ell > 0$ on a hyperbolic surface. -/
def collarHalfWidth (ℓ : ℝ) : ℝ :=
  Real.arsinh (Real.sinh (ℓ / 2))⁻¹

/-- Definitional unfolding of `Fuchsian.collarHalfWidth`. -/
theorem collarHalfWidth_def (ℓ : ℝ) :
    collarHalfWidth ℓ = Real.arsinh (Real.sinh (ℓ / 2))⁻¹ := by
  rfl

/-- Hyperbolic area $2\ell \sinh(w(\ell)) = 2\ell / \sinh(\ell / 2)$ of the two-sided Fermi collar
cylinder $[-w(\ell), w(\ell)] \times (\mathbb{R} / \ell\mathbb{Z})$ with metric
$dr^2 + \cosh^2 r\,ds^2$. -/
def collarArea (ℓ : ℝ) : ℝ :=
  2 * ℓ * Real.sinh (collarHalfWidth ℓ)

/-- Definitional unfolding of `Fuchsian.collarArea`. -/
theorem collarArea_def (ℓ : ℝ) :
    collarArea ℓ = 2 * ℓ * Real.sinh (collarHalfWidth ℓ) := by
  rfl

/-- At $\ell = 0$, the totalized `collarHalfWidth 0` equals $0$. -/
@[simp, grind =]
theorem collarHalfWidth_zero : collarHalfWidth 0 = 0 := by
  simp [collarHalfWidth_def]

/-- Hyperbolic sine of `collarHalfWidth ℓ` is $(\sinh(\ell / 2))^{-1}$. -/
@[simp, grind =]
theorem sinh_collarHalfWidth (ℓ : ℝ) :
    Real.sinh (collarHalfWidth ℓ) = (Real.sinh (ℓ / 2))⁻¹ := by
  rw [collarHalfWidth_def, Real.sinh_arsinh]

/-- Rational quotient form `collarArea ℓ = 2 * ℓ / Real.sinh (ℓ / 2)`. -/
theorem collarArea_eq_div (ℓ : ℝ) :
    collarArea ℓ = 2 * ℓ / Real.sinh (ℓ / 2) := by
  rw [collarArea_def, sinh_collarHalfWidth, ← div_eq_mul_inv]

/-- Strict positivity of `collarHalfWidth ℓ` for $\ell > 0$. -/
theorem collarHalfWidth_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < collarHalfWidth ℓ := by
  rw [collarHalfWidth_def, Real.arsinh_pos_iff, inv_pos, Real.sinh_pos_iff]
  exact half_pos hℓ

/-- **Halpern–Keen Collar Trigonometric Identity**: for every $\ell > 0$,
$\sinh(w(\ell)) \cdot \sinh(\ell / 2) = 1$. -/
theorem sinh_collarHalfWidth_mul_sinh_half {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Real.sinh (collarHalfWidth ℓ) * Real.sinh (ℓ / 2) = 1 := by
  have hsinh : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hℓ)).ne'
  rw [sinh_collarHalfWidth, inv_mul_cancel₀ hsinh]

/-- Hyperbolic cosine identity $\cosh(w(\ell)) = \cosh(\ell / 2) / \sinh(\ell / 2)$ for $\ell > 0$.
-/
theorem cosh_collarHalfWidth {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Real.cosh (collarHalfWidth ℓ) = Real.cosh (ℓ / 2) / Real.sinh (ℓ / 2) := by
  have hs_pos : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  have hsq : Real.cosh (collarHalfWidth ℓ) ^ 2 = (Real.cosh (ℓ / 2) / Real.sinh (ℓ / 2)) ^ 2 := by
    rw [Real.cosh_sq', sinh_collarHalfWidth, div_pow, inv_pow]
    field_simp [hs_pos.ne']
    linarith [Real.cosh_sq' (ℓ / 2)]
  exact (sq_eq_sq₀ (Real.cosh_pos _).le (div_pos (Real.cosh_pos _) hs_pos).le).mp hsq

/-- Logarithmic quarter-length formula
$w(\ell) = \log(\coth(\ell / 4)) = \log(\cosh(\ell / 4) / \sinh(\ell / 4))$ for $\ell > 0$. -/
theorem collarHalfWidth_eq_log_coth_quarter {ℓ : ℝ} (hℓ : 0 < ℓ) :
    collarHalfWidth ℓ = Real.log (Real.cosh (ℓ / 4) / Real.sinh (ℓ / 4)) := by
  have hs4_pos : 0 < Real.sinh (ℓ / 4) := Real.sinh_pos_iff.mpr (by linarith)
  have hc4_pos : 0 < Real.cosh (ℓ / 4) := Real.cosh_pos (ℓ / 4)
  have hexp : Real.exp (collarHalfWidth ℓ) = Real.cosh (ℓ / 4) / Real.sinh (ℓ / 4) := by
    have hew : Real.exp (collarHalfWidth ℓ) =
        Real.cosh (collarHalfWidth ℓ) + Real.sinh (collarHalfWidth ℓ) :=
      (Real.cosh_add_sinh (collarHalfWidth ℓ)).symm
    rw [hew, cosh_collarHalfWidth hℓ, sinh_collarHalfWidth]
    have hhalf : ℓ / 2 = 2 * (ℓ / 4) := by ring
    have hc2 : Real.cosh (ℓ / 2) + 1 = 2 * Real.cosh (ℓ / 4) ^ 2 := by
      rw [hhalf]
      linarith [Real.cosh_two_mul (ℓ / 4), Real.cosh_sq' (ℓ / 4)]
    have hs2 : Real.sinh (ℓ / 2) = 2 * Real.sinh (ℓ / 4) * Real.cosh (ℓ / 4) := by
      rw [hhalf, Real.sinh_two_mul]
    calc Real.cosh (ℓ / 2) / Real.sinh (ℓ / 2) + (Real.sinh (ℓ / 2))⁻¹
        = (Real.cosh (ℓ / 2) + 1) / Real.sinh (ℓ / 2) := by rw [← one_div, add_div]
      _ = (2 * Real.cosh (ℓ / 4) ^ 2) / (2 * Real.sinh (ℓ / 4) * Real.cosh (ℓ / 4)) := by
          rw [hc2, hs2]
      _ = Real.cosh (ℓ / 4) / Real.sinh (ℓ / 4) := by field_simp [hs4_pos.ne', hc4_pos.ne']
  rw [← hexp, Real.log_exp]

/-- Agreement of the Halpern–Keen half-collar width `Fuchsian.collarHalfWidth ℓ` with the
canonical hyperbolic collar transverse length `UpperHalfPlane.collarTransverseLength ℓ` for
`ℓ > 0`. -/
theorem collarHalfWidth_eq_collarTransverseLength {ℓ : ℝ} (hℓ : 0 < ℓ) :
    collarHalfWidth ℓ = UpperHalfPlane.collarTransverseLength ℓ := by
  rw [collarHalfWidth_eq_log_coth_quarter hℓ, UpperHalfPlane.collarTransverseLength_def]
  congr 1
  have hs4 : Real.sinh (ℓ / 4) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have hexp2 : Real.exp (ℓ / 2) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hℓ))).ne'
  have hexp4 : Real.exp (ℓ / 4) ≠ 0 := (Real.exp_pos (ℓ / 4)).ne'
  have hmul : Real.exp (ℓ / 4) * Real.exp (ℓ / 4) = Real.exp (ℓ / 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [div_eq_div_iff hs4 hexp2, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, ← hmul]
  field_simp [hexp4]

/-- Involutive duality of collar double-width: $2\,w(2\,w(\ell)) = \ell$. -/
@[simp, grind =]
theorem two_mul_collarHalfWidth_two_mul (ℓ : ℝ) :
    2 * collarHalfWidth (2 * collarHalfWidth ℓ) = ℓ := by
  rw [collarHalfWidth_def, mul_div_cancel_left₀ _ two_ne_zero, sinh_collarHalfWidth, inv_inv,
    Real.arsinh_sinh]
  ring

/-- `collarHalfWidth` is strictly decreasing on $(0, \infty)$: shorter closed geodesics carry
strictly wider collars. -/
theorem strictAntiOn_collarHalfWidth : StrictAntiOn collarHalfWidth (Set.Ioi 0) := by
  intro x hx y _ hxy
  rw [collarHalfWidth_def, collarHalfWidth_def, Real.arsinh_lt_arsinh]
  exact inv_strictAnti₀ (Real.sinh_pos_iff.mpr (half_pos hx))
    (Real.sinh_strictMono (by linarith : x / 2 < y / 2))

/-- As a closed geodesic pinches ($\ell \to 0^+$), its Halpern–Keen half-collar width diverges to
$+\infty$. -/
theorem tendsto_collarHalfWidth_nhdsWithin_zero_atTop :
    Tendsto collarHalfWidth (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hc : Continuous (fun ℓ : ℝ ↦ Real.sinh (ℓ / 2)) := by fun_prop
  have hsin_cont : Tendsto (fun ℓ : ℝ ↦ Real.sinh (ℓ / 2)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)
  let M : ℝ := max (Real.sinh B) 1
  have hM_pos : 0 < M := lt_max_of_lt_right one_pos
  have hev_lt : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), Real.sinh (ℓ / 2) < M⁻¹ :=
    hsin_cont.eventually (gt_mem_nhds (inv_pos.mpr hM_pos))
  filter_upwards [hev_lt, self_mem_nhdsWithin] with ℓ hlt hℓ_pos
  have hs_pos : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ_pos)
  have hM_le : M ≤ (Real.sinh (ℓ / 2))⁻¹ := (le_inv_comm₀ hM_pos hs_pos).mpr hlt.le
  calc B = Real.arsinh (Real.sinh B) := (Real.arsinh_sinh B).symm
    _ ≤ Real.arsinh M := Real.arsinh_le_arsinh.mpr (le_max_left _ _)
    _ ≤ collarHalfWidth ℓ := by rw [collarHalfWidth_def]; exact Real.arsinh_le_arsinh.mpr hM_le

/-- As $\ell \to +\infty$, the Halpern–Keen half-collar width decays to $0$. -/
theorem tendsto_collarHalfWidth_atTop_nhds_zero :
    Tendsto collarHalfWidth atTop (𝓝 0) := by
  have hsinh_top : Tendsto (fun ℓ : ℝ ↦ Real.sinh (ℓ / 2)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    refine Filter.eventually_atTop.mpr ⟨2 * max B 0, fun ℓ hℓ ↦ ?_⟩
    have hnonneg : 0 ≤ ℓ / 2 := by linarith [le_max_right B 0]
    have hself : ℓ / 2 ≤ Real.sinh (ℓ / 2) := Real.self_le_sinh_iff.mpr hnonneg
    linarith [le_max_left B 0]
  have hinv : Tendsto (fun ℓ : ℝ ↦ (Real.sinh (ℓ / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsinh_top
  have harsinh : Tendsto (fun ℓ : ℝ ↦ Real.arsinh (Real.sinh (ℓ / 2))⁻¹) atTop (𝓝 0) := by
    simpa using hinv.arsinh
  exact harsinh.congr fun ℓ ↦ (collarHalfWidth_def ℓ).symm

/-- **Fermi Collar Area Integral**: integrating the equidistant circumference $\ell \cosh r$ across
$r \in [-w(\ell), w(\ell)]$ yields `collarArea ℓ`. -/
theorem integral_cosh_collarHalfWidth (ℓ : ℝ) :
    (∫ r in -collarHalfWidth ℓ..collarHalfWidth ℓ, ℓ * Real.cosh r) = collarArea ℓ := by
  have hderiv : ∀ r ∈ Set.uIcc (-collarHalfWidth ℓ) (collarHalfWidth ℓ),
      HasDerivAt (fun x ↦ ℓ * Real.sinh x) (ℓ * Real.cosh r) r :=
    fun r _ ↦ (Real.hasDerivAt_sinh r).const_mul ℓ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul Real.continuous_cosh).intervalIntegrable _ _),
    Real.sinh_neg, collarArea_def]
  ring

/-- Strict positivity of `collarArea ℓ` for $\ell > 0$. -/
theorem collarArea_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < collarArea ℓ := by
  rw [collarArea_eq_div]
  exact div_pos (mul_pos two_pos hℓ) (Real.sinh_pos_iff.mpr (half_pos hℓ))

private lemma self_lt_sinh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
    Real.continuous_sinh.continuousOn fun t _ ↦ Real.hasDerivAt_sinh t
  have hc_gt : 1 < Real.cosh c := Real.one_lt_cosh.mpr hc_mem.1.ne'
  rw [Real.sinh_zero, sub_zero, sub_zero] at hc_eq
  have hdiv : 1 < Real.sinh x / x := hc_eq ▸ hc_gt
  exact (one_lt_div hx).mp hdiv

/-- **Sharp Upper Bound on Collar Area**: for every $\ell > 0$, `collarArea ℓ < 4`. -/
theorem collarArea_lt_four {ℓ : ℝ} (hℓ : 0 < ℓ) : collarArea ℓ < 4 := by
  have hlt : ℓ / 2 < Real.sinh (ℓ / 2) := self_lt_sinh_of_pos (half_pos hℓ)
  have hs_pos : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  rw [collarArea_eq_div, div_lt_iff₀ hs_pos]
  linarith

/-- **Pinching Limit of Collar Area**: as $\ell \to 0^+$, `collarArea ℓ` converges to $4$ (the sum
of the areas $2 + 2$ of two standard Margulis rank-one cusps). -/
theorem tendsto_collarArea_nhdsWithin_zero :
    Tendsto collarArea (𝓝[>] 0) (𝓝 4) := by
  have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ * Real.sinh x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.sinh_zero, Real.cosh_zero] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  have hhalf : Tendsto (fun ℓ : ℝ ↦ ℓ / 2) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (continuous_id'.div_const (2 : ℝ)).tendsto (0 : ℝ)),
       eventually_nhdsWithin_of_forall fun ℓ (hℓ : 0 < ℓ) ↦ (half_pos hℓ).ne'⟩
  have hcomp : Tendsto (fun ℓ : ℝ ↦ 4 * ((ℓ / 2)⁻¹ * Real.sinh (ℓ / 2))⁻¹) (𝓝[>] 0)
      (𝓝 (4 * (1 : ℝ)⁻¹)) :=
    tendsto_const_nhds.mul ((hslope.comp hhalf).inv₀ one_ne_zero)
  have heq : (fun ℓ : ℝ ↦ 4 * ((ℓ / 2)⁻¹ * Real.sinh (ℓ / 2))⁻¹) =ᶠ[𝓝[>] 0] collarArea := by
    filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
    have hs : Real.sinh (ℓ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hℓ)).ne'
    rw [collarArea_eq_div]
    field_simp [hℓ.ne', hs]
    ring
  simpa using hcomp.congr' heq

/-- **Gauss–Bonnet Disjoint Collar Area Bound**: for any closed hyperbolic surface genus $g \ge 2$
and any family of $3g - 3$ positive geodesic lengths $\ell_i > 0$ (such as the cuffs of a maximal
pants decomposition), the sum of their Halpern–Keen collar areas is strictly bounded by the total
Gauss–Bonnet surface area $4\pi(g - 1)$. -/
theorem sum_collarArea_lt_gaussBonnet {g : ℕ} (hg : 2 ≤ g) {ℓ : Fin (3 * g - 3) → ℝ}
    (hℓ : ∀ i, 0 < ℓ i) :
    (∑ i, collarArea (ℓ i)) < 4 * Real.pi * ((g : ℝ) - 1) := by
  have hcard : 0 < 3 * g - 3 := by omega
  have hsum : (∑ i : Fin (3 * g - 3), collarArea (ℓ i)) < ∑ _i : Fin (3 * g - 3), (4 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hcard))
      fun i _ ↦ collarArea_lt_four (hℓ i)
  have hcast : ((3 * g - 3 : ℕ) : ℝ) = 3 * ((g : ℝ) - 1) := by
    have hge : 3 ≤ 3 * g := by omega
    rw [Nat.cast_sub hge]
    push_cast
    ring
  have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := Nat.ofNat_le_cast.mpr hg
    linarith
  calc (∑ i, collarArea (ℓ i)) < ∑ _i : Fin (3 * g - 3), (4 : ℝ) := hsum
    _ = 12 * ((g : ℝ) - 1) := by simp [hcast]; ring
    _ < 4 * Real.pi * ((g : ℝ) - 1) := by nlinarith [Real.pi_gt_three]

end CollarGeometry

/-! #### Concrete Jørgensen collar disjointness along a hyperbolic axis in `ℍ` -/

section JorgensenCollar

/-- Hyperbolic tubular collar wedge $\{z \in \mathbb{H} \mid 1 + (\mathrm{Re}\,z / \mathrm{Im}\,z)^2
\le C\}$ around the upward imaginary axis `geodesicLine 1`. -/
def axisCollarTube (C : ℝ) : Set ℍ :=
  {z : ℍ | 1 + (z.re / z.im) ^ 2 ≤ C}

/-- Definitional unfolding of `Fuchsian.axisCollarTube`. -/
theorem axisCollarTube_def (C : ℝ) :
    axisCollarTube C = {z : ℍ | 1 + (z.re / z.im) ^ 2 ≤ C} := by
  rfl

/-- Pointwise membership characterization of `Fuchsian.axisCollarTube`. -/
@[simp, grind =]
theorem mem_axisCollarTube_iff {C : ℝ} {z : ℍ} :
    z ∈ axisCollarTube C ↔ 1 + (z.re / z.im) ^ 2 ≤ C := by
  exact Iff.rfl

/-- Every dilation preserves `axisCollarTube C`. -/
theorem dilation_smul_mem_axisCollarTube {C : ℝ} (s : ℝ) {z : ℍ} (hz : z ∈ axisCollarTube C) :
    ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • z ∈ axisCollarTube C := by
  rw [mem_axisCollarTube_iff] at hz ⊢
  rw [UpperHalfPlane.pslMk_smul]
  have hre : (dilation s • z).re = Real.exp s * z.re := by
    rw [← UpperHalfPlane.coe_re, TauCeti.UpperHalfPlane.coe_dilation_smul, Complex.re_ofReal_mul,
      UpperHalfPlane.coe_re]
  have him : (dilation s • z).im = Real.exp s * z.im := by
    rw [← UpperHalfPlane.coe_im, TauCeti.UpperHalfPlane.coe_dilation_smul, Complex.im_ofReal_mul,
      UpperHalfPlane.coe_im]
  rw [hre, him, mul_div_mul_left _ _ (Real.exp_pos s).ne']
  exact hz

private lemma not_antidiag_of_isHyperbolic {X : SL(2, ℝ)}
    (hhyp : IsHyperbolic (X : PSL(2, ℝ))) (h00 : X 0 0 = 0) (h11 : X 1 1 = 0) : False := by
  have htr : 2 < |(X : Matrix (Fin 2) (Fin 2) ℝ).trace| :=
    (isHyperbolic_mk_iff_two_lt_abs_trace X).mp hhyp
  rw [Matrix.trace_fin_two, h00, h11, add_zero, abs_zero] at htr
  linarith

/-- **Jørgensen Quantitative Collar Disjointness Theorem on $\mathbb{H}$**: let
$\Gamma \le \mathrm{PSL}(2, \mathbb{R})$ be discrete and contain $g_0 = \mathrm{dilation}(\ell)$
($\ell > 0$). Whenever
$4 \sinh^2(\ell / 2) + 16 \sinh^2(\ell / 2) C + 16 \sinh^4(\ell / 2) C^2 < 1$, any
$\gamma \in \Gamma$ whose translate of `axisCollarTube C` meets `axisCollarTube C` preserves the
geodesic axis $\{0, \infty\}$ of $g_0$ ($\gamma g_0 \gamma^{-1} \in \{g_0, g_0^{-1}\}$). -/
theorem jorgensen_collar_disjointness_dilation {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {ℓ C : ℝ} (hℓ : 0 < ℓ)
    (hg₀ : ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ Γ)
    (hsmall : 4 * Real.sinh (ℓ / 2) ^ 2 + 16 * Real.sinh (ℓ / 2) ^ 2 * C +
      16 * Real.sinh (ℓ / 2) ^ 4 * C ^ 2 < 1)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ)
    (hinter : (γ • axisCollarTube C ∩ axisCollarTube C).Nonempty) :
    γ * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * γ⁻¹ = ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) ∨
      γ * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * γ⁻¹ =
        ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ := by
  rcases hinter with ⟨w, ⟨z, hzC, rfl⟩, hwC⟩
  rw [mem_axisCollarTube_iff] at hzC hwC
  set D : SL(2, ℝ) := dilation ℓ
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective γ
  set D' : SL(2, ℝ) := B⁻¹ * D * B
  have hD'_mem : (D' : PSL(2, ℝ)) ∈ Γ := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hg₀) hγ
  have hcosh_half : Real.cosh ℓ - 1 = 2 * Real.sinh (ℓ / 2) ^ 2 := by
    have h1 := Real.cosh_two_mul (ℓ / 2)
    have h2 := Real.cosh_sq' (ℓ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h1
    linarith
  have htrD : |(D : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4| = 4 * Real.sinh (ℓ / 2) ^ 2 := by
    have htr : (D : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh (ℓ / 2) := by
      rw [Matrix.SpecialLinearGroup.trace_dilation, Real.cosh_eq]
      ring
    rw [htr, show (2 * Real.cosh (ℓ / 2)) ^ 2 - 4 = 4 * Real.sinh (ℓ / 2) ^ 2 by
      linarith [Real.cosh_sq' (ℓ / 2)], abs_of_nonneg (by positivity)]
  have hcosh_z : Real.cosh (dist (D • z) z) ≤ 1 + 2 * Real.sinh (ℓ / 2) ^ 2 * C := by
    rw [Matrix.SpecialLinearGroup.cosh_dist_dilation_smul, hcosh_half]
    nlinarith [sq_nonneg (Real.sinh (ℓ / 2))]
  have hcosh_Bz : Real.cosh (dist (D' • z) z) ≤ 1 + 2 * Real.sinh (ℓ / 2) ^ 2 * C := by
    have hdist : dist (D' • z) z =
        dist (D • (((B : PSL(2, ℝ)) • z))) ((B : PSL(2, ℝ)) • z) := by
      rw [← UpperHalfPlane.pslMk_smul D' z, ← UpperHalfPlane.pslMk_smul D ((B : PSL(2, ℝ)) • z),
        show (D' : PSL(2, ℝ)) = (B : PSL(2, ℝ))⁻¹ * D * B by
          simp [D', QuotientGroup.mk_mul, QuotientGroup.mk_inv],
        ← dist_smul (B : PSL(2, ℝ)), mul_smul, mul_smul, smul_inv_smul]
    rw [hdist, Matrix.SpecialLinearGroup.cosh_dist_dilation_smul, hcosh_half]
    nlinarith [sq_nonneg (Real.sinh (ℓ / 2))]
  have hm_lt : |(D : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4| +
      4 * (Real.cosh (dist (D • z) z) * Real.cosh (dist (D' • z) z) - 1) < 1 := by
    have hprod : Real.cosh (dist (D • z) z) * Real.cosh (dist (D' • z) z) ≤
        (1 + 2 * Real.sinh (ℓ / 2) ^ 2 * C) ^ 2 := by
      rw [sq]
      exact mul_le_mul hcosh_z hcosh_Bz (Real.cosh_pos _).le ((Real.cosh_pos _).le.trans hcosh_z)
    rw [htrD]
    nlinarith
  have hnorm := Subgroup.conj_eq_or_conj_eq_inv_of_cosh_dist (Γ := Γ) hg₀ hD'_mem z hm_lt
  have hhypD' : IsHyperbolic (D' : PSL(2, ℝ)) := by
    have hhypD : IsHyperbolic (D : PSL(2, ℝ)) := by
      rw [isHyperbolic_mk_iff_two_lt_abs_trace, Matrix.SpecialLinearGroup.trace_dilation]
      have h := Real.one_lt_cosh.mpr (half_pos hℓ).ne'
      rw [Real.cosh_eq] at h
      rw [abs_of_pos (by linarith)]
      linarith
    rw [show (D' : PSL(2, ℝ)) = (B : PSL(2, ℝ))⁻¹ * D * B by
      simp [D', QuotientGroup.mk_mul, QuotientGroup.mk_inv]]
    exact (Matrix.ProjectiveSpecialLinearGroup.isHyperbolic_conj_iff'
      (B : PSL(2, ℝ)) D).mpr hhypD
  rcases TauCeti.UpperHalfPlane.exists_eq_dilation_or_antidiag_of_conj_dilation hℓ.ne' hnorm with
    ⟨t, ht⟩ | ⟨X, hX, h00, h11⟩
  · have hconjB : (B : PSL(2, ℝ)) * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * (B : PSL(2, ℝ))⁻¹ =
        (D : PSL(2, ℝ)) := by
      have hD'_eq : (D' : PSL(2, ℝ)) = (B : PSL(2, ℝ))⁻¹ * D * B := by
        simp [D', QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [← ht, hD'_eq]
      group
    have hfix0 : ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) •
        ((B : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ)) =
        (B : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) := by
      change (D : PSL(2, ℝ)) • ((B : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ)) = _
      rw [← hconjB, mul_smul, mul_smul, inv_smul_smul, TauCeti.UpperHalfPlane.dilation_smul_zero]
    have hfixInf : ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) •
        ((B : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) =
        (B : PSL(2, ℝ)) • (∞ : OnePoint ℝ) := by
      change (D : PSL(2, ℝ)) • ((B : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) = _
      rw [← hconjB, mul_smul, mul_smul, inv_smul_smul, TauCeti.UpperHalfPlane.dilation_smul_infty]
    have hmem_pair : ∀ ξ : OnePoint ℝ,
        ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • ξ = ξ →
          ξ = ((0 : ℝ) : OnePoint ℝ) ∨ ξ = (∞ : OnePoint ℝ) := by
      intro ξ hξ
      rcases ξ with ⟨⟩ | x
      · exact Or.inr rfl
      · change ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) • (x : OnePoint ℝ) = (x : OnePoint ℝ) at hξ
        rw [TauCeti.UpperHalfPlane.dilation_smul_coe, OnePoint.coe_eq_coe] at hξ
        have hexp : Real.exp ℓ ≠ 1 := (Real.one_lt_exp_iff.mpr hℓ).ne'
        have hx0 : x = 0 := by
          have : (Real.exp ℓ - 1) * x = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hexp)
        exact Or.inl (congrArg _ hx0)
    have hne0Inf : (B : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) ≠
        (B : PSL(2, ℝ)) • (∞ : OnePoint ℝ) :=
      fun heq ↦ OnePoint.coe_ne_infty 0 (MulAction.injective (B : PSL(2, ℝ)) heq)
    rcases hmem_pair _ hfix0 with hB0 | hB0 <;> rcases hmem_pair _ hfixInf with hBInf | hBInf
    · exact False.elim (hne0Inf (hB0.trans hBInf.symm))
    · obtain ⟨u, hu⟩ := TauCeti.UpperHalfPlane.exists_eq_dilation_of_smul_zero_of_smul_infty
        hB0 hBInf
      left
      change (B : PSL(2, ℝ)) * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * (B : PSL(2, ℝ))⁻¹ =
        ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ))
      rw [hu, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv,
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add, ← Matrix.SpecialLinearGroup.dilation_add,
        show u + ℓ + -u = ℓ by ring]
    · right
      have hB11 : B 1 1 = 0 := (mk_smul_zero_eq_infty_iff B).mp hB0
      have hB00 : B 0 0 = 0 := by
        obtain ⟨_, h00_eq⟩ :=
          Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff.mp hBInf
        simpa using h00_eq
      change (B : PSL(2, ℝ)) * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * (B : PSL(2, ℝ))⁻¹ =
        ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        Matrix.SpecialLinearGroup.conj_dilation_eq_dilation_neg ℓ hB00 hB11,
        ← Matrix.SpecialLinearGroup.dilation_inv, QuotientGroup.mk_inv]
    · exact False.elim (hne0Inf (hB0.trans hBInf.symm))
  · exact False.elim (not_antidiag_of_isHyperbolic (hX ▸ hhypD') h00 h11)

end JorgensenCollar

/-! ### 2. Thick–Thin Margulis Decomposition, Systoles, and Quantitative Mumford Bounds -/

section ThickThinAndMargulis

/-- The $\varepsilon$-thin part $\mathrm{Thin}_\varepsilon(\Gamma) =
\mathbb{H} \setminus \mathrm{Thick}_\varepsilon(\Gamma)$ of a subgroup
$\Gamma \le \mathrm{PSL}(2, \mathbb{R})$, consisting of all points $z \in \mathbb{H}$ moved strictly
less than $\varepsilon$ by some nonidentity element of $\Gamma$. -/
def thinPart (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) : Set ℍ :=
  (TauCeti.thickPart Γ ε)ᶜ

/-- Definitional unfolding of `Fuchsian.thinPart`. -/
theorem thinPart_def (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) :
    thinPart Γ ε = (TauCeti.thickPart Γ ε)ᶜ := by
  rfl

/-- Pointwise membership characterization of `Fuchsian.thinPart`. -/
@[grind =]
theorem mem_thinPart_iff {Γ : Subgroup PSL(2, ℝ)} {ε : ℝ} {z : ℍ} :
    z ∈ thinPart Γ ε ↔ ∃ γ : Γ, γ ≠ 1 ∧ dist (γ • z) z < ε := by
  rw [thinPart_def, Set.mem_compl_iff, TauCeti.mem_thickPart]
  push Not
  rfl

/-- `thinPart Γ ε` is an open subset of $\mathbb{H}$. -/
theorem isOpen_thinPart (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) :
    IsOpen (thinPart Γ ε) :=
  (TauCeti.isClosed_thickPart Γ ε).isOpen_compl

/-- $\Gamma$-invariance of `thinPart Γ ε`. -/
@[simp, grind =]
theorem smul_mem_thinPart_iff {Γ : Subgroup PSL(2, ℝ)} {ε : ℝ} (γ : Γ) {z : ℍ} :
    γ • z ∈ thinPart Γ ε ↔ z ∈ thinPart Γ ε := by
  rw [thinPart_def, Set.mem_compl_iff, Set.mem_compl_iff, TauCeti.smul_mem_thickPart_iff]

/-- Monotonicity of `thinPart` in the threshold $\varepsilon$. -/
theorem thinPart_mono (Γ : Subgroup PSL(2, ℝ)) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    thinPart Γ ε₁ ⊆ thinPart Γ ε₂ := by
  intro z hz
  obtain ⟨γ, hne, hd⟩ := mem_thinPart_iff.mp hz
  exact mem_thinPart_iff.mpr ⟨γ, hne, hd.trans_le hε⟩

/-- For $\varepsilon \le 0$, `thinPart Γ ε` is empty. -/
@[simp, grind =]
theorem thinPart_eq_empty_of_nonpos (Γ : Subgroup PSL(2, ℝ)) {ε : ℝ} (hε : ε ≤ 0) :
    thinPart Γ ε = ∅ := by
  ext z
  simp only [mem_thinPart_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨γ, _, hd⟩
  linarith [dist_nonneg (x := (γ • z : ℍ)) (y := z)]

/-- The thin part of the trivial subgroup $\bot$ is empty for every $\varepsilon$. -/
@[simp, grind =]
theorem thinPart_bot (ε : ℝ) : thinPart ⊥ ε = ∅ := by
  ext z
  simp [mem_thinPart_iff, Subsingleton.elim _ (1 : (⊥ : Subgroup PSL(2, ℝ)))]

/-- Disjointness of the thick and thin parts of $\mathbb{H}$. -/
theorem disjoint_thickPart_thinPart (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) :
    Disjoint (TauCeti.thickPart Γ ε) (thinPart Γ ε) := by
  rw [thinPart_def]
  exact disjoint_compl_right

/-- Thick–thin partition $\mathrm{Thick}_\varepsilon(\Gamma) \cup \mathrm{Thin}_\varepsilon(\Gamma)
= \mathbb{H}$. -/
@[simp, grind =]
theorem thickPart_union_thinPart (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) :
    TauCeti.thickPart Γ ε ∪ thinPart Γ ε = Set.univ := by
  rw [thinPart_def]
  exact Set.union_compl_self _

/-- Disjointness of the projected thick and thin parts in the quotient Riemann surface/orbifold
$\Gamma \backslash \mathbb{H}$. -/
theorem disjoint_quotient_thickPart_thinPart (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) :
    Disjoint (Quotient.mk (orbitRel Γ ℍ) '' TauCeti.thickPart Γ ε)
      (Quotient.mk (orbitRel Γ ℍ) '' thinPart Γ ε) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨γ, hγ⟩ := Quotient.exact hxy
  change γ • x = y at hγ
  rw [thinPart_def, Set.mem_compl_iff] at hy
  exact hy (hγ ▸ (TauCeti.smul_mem_thickPart_iff γ).mpr hx)

/-- **Compactness of the Quotient Thick Part**: for every cofinite Fuchsian group $\Gamma$ and
$\varepsilon > 0$, the image of $\mathrm{Thick}_\varepsilon(\Gamma)$ in
$\Gamma \backslash \mathbb{H}$ is compact. -/
theorem isCompact_quotient_thickPart {Γ : Subgroup PSL(2, ℝ)} (hΓ : Γ.IsCofinite)
    {ε : ℝ} (hε : 0 < ε) :
    IsCompact (Quotient.mk (orbitRel Γ ℍ) '' TauCeti.thickPart Γ ε) := by
  have := hΓ.discreteTopology
  obtain ⟨F, _, _, hF⟩ := Subgroup.exists_isFundamentalDomain Γ
  have hball_pos : (volume : Measure ℍ) (Metric.ball UpperHalfPlane.I (ε / 2)) ≠ 0 :=
    (Metric.measure_ball_pos volume UpperHalfPlane.I (half_pos hε)).ne'
  exact TauCeti.isCompact_image_thickPart hF (hΓ.volume_ne_top hF) hball_pos
    fun x ↦ (MeasureTheory.measure_ball_eq_measure_ball (G := PSL(2, ℝ)) volume x
      UpperHalfPlane.I (ε / 2)).ge

/-- Local Margulis thin subgroup generated by elements of $\Gamma$ displacing $z \in \mathbb{H}$ by
at most $\varepsilon$. -/
def margulisSubgroup (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) (z : ℍ) : Subgroup PSL(2, ℝ) :=
  Subgroup.closure {g : PSL(2, ℝ) | g ∈ Γ ∧ dist (g • z) z ≤ ε}

/-- Definitional unfolding of `Fuchsian.margulisSubgroup`. -/
theorem margulisSubgroup_def (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) (z : ℍ) :
    margulisSubgroup Γ ε z = Subgroup.closure {g : PSL(2, ℝ) | g ∈ Γ ∧ dist (g • z) z ≤ ε} := by
  rfl

/-- `margulisSubgroup Γ ε z` is a subgroup of $\Gamma$. -/
theorem margulisSubgroup_le (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) (z : ℍ) :
    margulisSubgroup Γ ε z ≤ Γ := by
  rw [margulisSubgroup_def]
  exact (Subgroup.closure_le Γ).mpr fun _ h ↦ h.1

/-- No parabolic element of $\mathrm{PSL}(2, \mathbb{R})$ is conjugate in
$\mathrm{PSL}(2, \mathbb{R})$ to its inverse. -/
theorem not_isConj_inv_of_isParabolic {g : PSL(2, ℝ)} (hg : IsParabolic g) (h : PSL(2, ℝ)) :
    h * g * h⁻¹ ≠ g⁻¹ := by
  obtain ⟨σ, w, hw, rfl⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hg
  intro hconj
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (σ⁻¹ * h * σ)
  have hk_conj : (M : PSL(2, ℝ)) * upperRightHom w * (M : PSL(2, ℝ))⁻¹ = (upperRightHom w)⁻¹ := by
    rw [hM]
    have h1 := congrArg (fun u ↦ σ⁻¹ * u * σ) hconj
    calc (σ⁻¹ * h * σ) * upperRightHom w * (σ⁻¹ * h * σ)⁻¹
        = σ⁻¹ * (h * (σ * upperRightHom w * σ⁻¹) * h⁻¹) * σ := by group
      _ = σ⁻¹ * (σ * upperRightHom w * σ⁻¹)⁻¹ * σ := h1
      _ = (upperRightHom w)⁻¹ := by group
  have hk_fix : (M : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
    have hpar_inv : IsParabolic ((upperRightHom w)⁻¹) :=
      (Matrix.ProjectiveSpecialLinearGroup.isParabolic_inv_iff).mpr
        (isParabolic_upperRightHom_iff.mpr hw)
    have hfix_w : upperRightHom w • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) :=
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty w
    have hfix_k :
        (upperRightHom w)⁻¹ • ((M : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) =
          (M : PSL(2, ℝ)) • (∞ : OnePoint ℝ) := by
      rw [← hk_conj, mul_smul, mul_smul, inv_smul_smul, hfix_w]
    have hfix_inf : (upperRightHom w)⁻¹ • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
      rw [inv_smul_eq_iff, hfix_w]
    exact (hpar_inv.smul_eq_self_iff.mp hfix_k).trans (hpar_inv.smul_eq_self_iff.mp hfix_inf).symm
  have h10 : M 1 0 = 0 := (mk_smul_infty_eq_infty_iff M).mp hk_fix
  rw [mk_mul_upperRightHom_mul_inv M h10 w, ← AddChar.map_neg_eq_inv] at hk_conj
  have hweq : M 0 0 ^ 2 * w = -w := upperRightHom_injective hk_conj
  have : (M 0 0 ^ 2 + 1) * w = 0 := by linarith
  exact hw ((mul_eq_zero.mp this).resolve_left (by positivity))

private lemma no_fixed_point_of_isCancelSMul {Γ : Subgroup PSL(2, ℝ)} [IsCancelSMul Γ ℍ]
    {g : PSL(2, ℝ)} (hg : g ∈ Γ) (hne : g ≠ 1) (w : ℍ) : g • w ≠ w := by
  intro hfix
  have h1 : (⟨g, hg⟩ : Γ) • w = w := hfix
  exact hne (congrArg Subtype.val (IsCancelSMul.eq_one_of_smul h1))

/-- **Margulis Short-Displacement Commutativity Theorem**: in a discrete torsion-free Fuchsian group
$\Gamma \le \mathrm{PSL}(2, \mathbb{R})$ (`[DiscreteTopology Γ] [IsCancelSMul Γ ℍ]`), any two
elements $g, h \in \Gamma$ moving a common point $z \in \mathbb{H}$ by at most $1 / 4$ commute. -/
theorem commute_of_dist_smul_le_quarter {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] {z : ℍ} {g h : PSL(2, ℝ)} (hg : g ∈ Γ) (hh : h ∈ Γ)
    (hgz : dist (g • z) z ≤ 1 / 4) (hhz : dist (h • z) z ≤ 1 / 4) :
    Commute h g := by
  rcases eq_or_ne g 1 with rfl | hg1
  · exact Commute.one_right h
  have hnofix : ∀ w : ℍ, g • w ≠ w := no_fixed_point_of_isCancelSMul hg hg1
  have hnorm := Subgroup.conj_eq_or_conj_eq_inv_of_dist_le hg hh hnofix hgz hhz
  rcases Matrix.ProjectiveSpecialLinearGroup.classification_trichotomy g with
    rfl | hell | hpar | hhyp
  · exact Commute.one_right h
  · obtain ⟨w, hw⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_smul_eq_self_of_isElliptic hell
    exact False.elim (hnofix w hw)
  · rcases hnorm with hconj | hconj_inv
    · exact mul_inv_eq_iff_eq_mul.mp hconj
    · exact False.elim (not_isConj_inv_of_isParabolic hpar h hconj_inv)
  · rcases hnorm with hconj | hconj_inv
    · exact mul_inv_eq_iff_eq_mul.mp hconj
    · exfalso
      obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
      have htr : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| :=
        (isHyperbolic_mk_iff_two_lt_abs_trace A).mp hhyp
      obtain ⟨σ, s, hs0, hAσ⟩ :=
        TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace htr
      have hconj' : (σ⁻¹ * h * σ) * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * (σ⁻¹ * h * σ)⁻¹ =
          ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ := by
        calc (σ⁻¹ * h * σ) * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * (σ⁻¹ * h * σ)⁻¹
            = σ⁻¹ * (h * (σ * dilation s * σ⁻¹) * h⁻¹) * σ := by group
          _ = σ⁻¹ * (h * A * h⁻¹) * σ := by rw [← hAσ]
          _ = σ⁻¹ * (A : PSL(2, ℝ))⁻¹ * σ := by rw [hconj_inv]
          _ = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ := by rw [hAσ]; group
      rcases TauCeti.UpperHalfPlane.exists_eq_dilation_or_antidiag_of_conj_dilation hs0
          (Or.inr hconj') with ⟨t, ht⟩ | ⟨X, hX, h00, h11⟩
      · have hdil_eq : ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) =
            ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
          rw [ht, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv,
            ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
            ← Matrix.SpecialLinearGroup.dilation_add, ← Matrix.SpecialLinearGroup.dilation_add,
            show t + s + -t = s by ring, ← QuotientGroup.mk_inv,
            Matrix.SpecialLinearGroup.dilation_inv] at hconj'
          exact hconj'
        rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hdil_eq with hpos | hneg
        · have h00_eq := congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hpos
          simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply,
            Matrix.cons_val_zero] at h00_eq
          exact hs0 (by linarith [Real.exp_injective h00_eq])
        · have h00_eq := congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hneg
          simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
            Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply,
            Matrix.cons_val_zero] at h00_eq
          linarith [Real.exp_pos (s / 2), Real.exp_pos (-s / 2)]
      · have hX_ell : IsElliptic (X : PSL(2, ℝ)) := by
          rw [isElliptic_mk_iff_abs_trace_lt_two, Matrix.trace_fin_two, h00, h11]
          norm_num
        have hh_ell : IsElliptic h := by
          have : h = σ * (X : PSL(2, ℝ)) * σ⁻¹ := by rw [hX]; group
          rw [this]
          exact (isElliptic_conj_iff σ (X : PSL(2, ℝ))).mpr hX_ell
        obtain ⟨w, hw⟩ :=
          Matrix.ProjectiveSpecialLinearGroup.exists_smul_eq_self_of_isElliptic hh_ell
        exact no_fixed_point_of_isCancelSMul hh hh_ell.ne_one w hw

/-- **Margulis Thin-Part Cyclic Stabilizer Theorem**: in a discrete torsion-free Fuchsian group
$\Gamma \le \mathrm{PSL}(2, \mathbb{R})$, for every $\varepsilon \le 1 / 4$ and $z \in \mathbb{H}$,
the local short-displacement subgroup `margulisSubgroup Γ ε z` is cyclic (hence commutative and
elementary). -/
theorem isCyclic_margulisSubgroup {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] {ε : ℝ} (hε : ε ≤ 1 / 4) (z : ℍ) :
    IsCyclic (margulisSubgroup Γ ε z) := by
  have hdisc : DiscreteTopology (margulisSubgroup Γ ε z) :=
    DiscreteTopology.of_subset ‹DiscreteTopology Γ› (margulisSubgroup_le Γ ε z)
  let S : Set PSL(2, ℝ) := {g : PSL(2, ℝ) | g ∈ Γ ∧ dist (g • z) z ≤ ε}
  have hgen_comm : ∀ a ∈ S, ∀ b ∈ S, Commute a b := fun a ha b hb ↦
    commute_of_dist_smul_le_quarter hb.1 ha.1 (hb.2.trans hε) (ha.2.trans hε)
  have hpair : ∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure S, Commute a b := by
    intro a ha
    refine Subgroup.closure_induction
      (fun x hx b hb ↦ Subgroup.closure_induction
        (fun y hy ↦ hgen_comm x hx y hy)
        (Commute.one_right x)
        (fun _ _ _ _ h₁ h₂ ↦ Commute.mul_right h₁ h₂)
        (fun _ _ hy ↦ Commute.inv_right hy) hb)
      (fun b _ ↦ Commute.one_left b)
      (fun _ _ _ _ h₁ h₂ b hb ↦ Commute.mul_left (h₁ b hb) (h₂ b hb))
      (fun _ _ hx b hb ↦ Commute.inv_left (hx b hb)) ha
  have hcomm : IsMulCommutative (margulisSubgroup Γ ε z) :=
    ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
      rw [margulisSubgroup_def] at ha hb
      exact (hpair a ha b hb).eq⟩⟩
  exact isCyclic_of_discrete_isMulCommutative (margulisSubgroup Γ ε z)

end ThickThinAndMargulis

/-! #### Hyperbolic systole and quantitative Mumford compactness diameter bound -/

section SystoleAndMumford

/-- **Hyperbolic Systole** $\mathrm{sys}(\Gamma) = \inf \mathcal{L}(\Gamma)$ of a subgroup
$\Gamma \le \mathrm{PSL}(2, \mathbb{R})$, defined as the infimum of its positive hyperbolic length
spectrum `lengthSpectrum Γ`. -/
def hyperbolicSystole (Γ : Subgroup PSL(2, ℝ)) : ℝ :=
  sInf (lengthSpectrum Γ)

/-- Definitional unfolding of `Fuchsian.hyperbolicSystole`. -/
theorem hyperbolicSystole_def (Γ : Subgroup PSL(2, ℝ)) :
    hyperbolicSystole Γ = sInf (lengthSpectrum Γ) := by
  rfl

/-- `lengthSpectrum Γ` is bounded below by $0$. -/
theorem bddBelow_lengthSpectrum (Γ : Subgroup PSL(2, ℝ)) :
    BddBelow (lengthSpectrum Γ) :=
  ⟨0, fun _ h ↦ (pos_of_mem_lengthSpectrum h).le⟩

/-- `hyperbolicSystole Γ` is always nonnegative. -/
theorem hyperbolicSystole_nonneg (Γ : Subgroup PSL(2, ℝ)) :
    0 ≤ hyperbolicSystole Γ :=
  Real.sInf_nonneg fun _ h ↦ (pos_of_mem_lengthSpectrum h).le

/-- Every hyperbolic element $g \in \Gamma$ has translation length at least `hyperbolicSystole Γ`.
-/
theorem hyperbolicSystole_le_translationLength {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)}
    (hgΓ : g ∈ Γ) (hg : IsHyperbolic g) :
    hyperbolicSystole Γ ≤ translationLength g :=
  csInf_le (bddBelow_lengthSpectrum Γ) ⟨g, hgΓ, hg, rfl⟩

/-- Conjugating $\Gamma$ in $\mathrm{PSL}(2, \mathbb{R})$ preserves `hyperbolicSystole`. -/
@[simp, grind =]
theorem hyperbolicSystole_conjAct_smul (σ : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    hyperbolicSystole (ConjAct.toConjAct σ • Γ) = hyperbolicSystole Γ := by
  rw [hyperbolicSystole_def, lengthSpectrum_conjAct_smul, hyperbolicSystole_def]

/-- **Strict Positivity of the Hyperbolic Systole for Cofinite Fuchsian Groups**: every cofinite
Fuchsian group $\Gamma \le \mathrm{PSL}(2, \mathbb{R})$ (cocompact or cusped, with or without
elliptic torsion) has strictly positive hyperbolic systole $\mathrm{sys}(\Gamma) > 0$. -/
theorem hyperbolicSystole_pos_of_isCofinite {Γ : Subgroup PSL(2, ℝ)} (hΓ : Γ.IsCofinite) :
    0 < hyperbolicSystole Γ := by
  have hne : (lengthSpectrum Γ).Nonempty :=
    nonempty_lengthSpectrum_of_isNonElementary (isNonElementary_of_isCofinite hΓ)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hΓ.exists_pos_le_dist_smul_of_two_lt_abs_trace
  refine lt_of_lt_of_le hδ_pos (le_csInf hne ?_)
  rintro _ ⟨g, hgΓ, hghyp, rfl⟩
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have htr : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| :=
    (isHyperbolic_mk_iff_two_lt_abs_trace A).mp hghyp
  rw [Matrix.ProjectiveSpecialLinearGroup.translationLength_def]
  exact le_ciInf fun z ↦ by
    rw [UpperHalfPlane.pslMk_smul]
    exact hδ_le A hgΓ htr z

/-- On a cocompact torsion-free Fuchsian group $\Gamma$, $\mathrm{Thick}_\varepsilon(\Gamma) =
\mathbb{H}$ if and only if $\varepsilon \le \mathrm{sys}(\Gamma)$. -/
theorem thickPart_eq_univ_iff_le_hyperbolicSystole {Γ : Subgroup PSL(2, ℝ)}
    [TauCeti.Fuchsian.IsCocompactTorsionFree Γ] {ε : ℝ} :
    TauCeti.thickPart Γ ε = (Set.univ : Set ℍ) ↔ ε ≤ hyperbolicSystole Γ := by
  have hΓ_cof : Γ.IsCofinite := TauCeti.Fuchsian.IsCocompactTorsionFree.isCofinite Γ
  have hne : (lengthSpectrum Γ).Nonempty :=
    nonempty_lengthSpectrum_of_isNonElementary (isNonElementary_of_isCofinite hΓ_cof)
  constructor
  · intro huniv
    refine le_csInf hne ?_
    rintro _ ⟨g, hgΓ, hghyp, rfl⟩
    rw [Matrix.ProjectiveSpecialLinearGroup.translationLength_def]
    refine le_ciInf fun z ↦ ?_
    have hz : z ∈ TauCeti.thickPart Γ ε := huniv ▸ Set.mem_univ z
    exact TauCeti.mem_thickPart.mp hz ⟨g, hgΓ⟩ (fun h1 ↦ hghyp.ne_one (congrArg Subtype.val h1))
  · intro hle
    ext z
    simp only [Set.mem_univ, iff_true, TauCeti.mem_thickPart]
    rintro ⟨g, hgΓ⟩ hg1
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective g
    have htr : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| :=
      TauCeti.Fuchsian.IsCocompactTorsionFree.two_lt_abs_trace_of_ne_one hg1 hA
    have hhyp : IsHyperbolic g := by
      rw [← hA]
      exact (isHyperbolic_mk_iff_two_lt_abs_trace A).mpr htr
    exact hle.trans ((hyperbolicSystole_le_translationLength hgΓ hhyp).trans
      (translationLength_le_dist_smul _ z))

/-- Every Dirichlet domain $\mathrm{Dir}(\Gamma, p)$ in $\mathbb{H}$ is geodesically star-shaped
about its center $p$: along a unit-speed geodesic from $p$ to $x \in \mathrm{Dir}(\Gamma, p)$, all
intermediate points remain in $\mathrm{Dir}(\Gamma, p)$. -/
theorem geodesicLine_mem_dirichletDomain_of_mem {Γ : Subgroup PSL(2, ℝ)} {p x : ℍ}
    (hx : x ∈ TauCeti.dirichletDomain Γ p) {g₀ : PSL(2, ℝ)}
    (hp : TauCeti.UpperHalfPlane.geodesicLine g₀ 0 = p)
    (hx_geo : TauCeti.UpperHalfPlane.geodesicLine g₀ (dist p x) = x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ dist p x) :
    TauCeti.UpperHalfPlane.geodesicLine g₀ t ∈ TauCeti.dirichletDomain Γ p := by
  set y := TauCeti.UpperHalfPlane.geodesicLine g₀ t
  have hpy : dist p y = t := by
    rw [← hp, TauCeti.UpperHalfPlane.dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht0]
  have hyx : dist y x = dist p x - t := by
    conv_lhs => rw [← hx_geo]
    rw [TauCeti.UpperHalfPlane.dist_geodesicLine, abs_of_nonpos (by linarith), neg_sub]
  rw [TauCeti.mem_dirichletDomain]
  intro γ
  have hxp : dist x p ≤ dist (γ⁻¹ • x) p :=
    TauCeti.dist_le_dist_smul_of_mem_dirichletDomain hx γ⁻¹
  have htri : dist (γ⁻¹ • x) p ≤ dist (γ⁻¹ • y) p + dist (γ⁻¹ • x) (γ⁻¹ • y) := by
    linarith [dist_triangle (γ⁻¹ • x) (γ⁻¹ • y) p, dist_comm (γ⁻¹ • x) (γ⁻¹ • y)]
  have hγy : dist (γ⁻¹ • y) p = dist y (γ • p) := by
    rw [← dist_smul γ, smul_inv_smul]
  rw [dist_smul, dist_comm x y, hyx, hγy] at htri
  linarith [dist_comm x p, dist_comm y p]

/-- Explicit Mumford diameter upper bound for a cocompact torsion-free Fuchsian group of systole
at least $\varepsilon > 0$. -/
def mumfordRadiusBound (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) : ℝ :=
  ((MeasureTheory.covolume Γ ℍ).toReal /
    ((volume : Measure ℍ) (Metric.ball UpperHalfPlane.I (ε / 2))).toReal) * ε

/-- Definitional unfolding of `Fuchsian.mumfordRadiusBound`. -/
theorem mumfordRadiusBound_def (Γ : Subgroup PSL(2, ℝ)) (ε : ℝ) :
    mumfordRadiusBound Γ ε =
      ((MeasureTheory.covolume Γ ℍ).toReal /
        ((volume : Measure ℍ) (Metric.ball UpperHalfPlane.I (ε / 2))).toReal) * ε := by
  rfl

/-- **Quantitative Mumford Compactness Radius Bound**: let $\Gamma \le \mathrm{PSL}(2, \mathbb{R})$
be cocompact and torsion-free (`[TauCeti.Fuchsian.IsCocompactTorsionFree Γ]`), and let
$0 < \varepsilon \le \mathrm{sys}(\Gamma)$. Then every point $x$ in the Dirichlet domain
$\mathrm{Dir}(\Gamma, p)$ lies at hyperbolic distance strictly less than `mumfordRadiusBound Γ ε`
from the basepoint $p$. -/
theorem dist_le_mumfordBound_of_mem_dirichletDomain {Γ : Subgroup PSL(2, ℝ)}
    [TauCeti.Fuchsian.IsCocompactTorsionFree Γ] {ε : ℝ} (hε_pos : 0 < ε)
    (hε_sys : ε ≤ hyperbolicSystole Γ) {p x : ℍ} (hx : x ∈ TauCeti.dirichletDomain Γ p) :
    dist x p < mumfordRadiusBound Γ ε := by
  have hΓ_cof : Γ.IsCofinite := TauCeti.Fuchsian.IsCocompactTorsionFree.isCofinite Γ
  have := hΓ_cof.discreteTopology
  have hthick_univ : TauCeti.thickPart Γ ε = (Set.univ : Set ℍ) :=
    thickPart_eq_univ_iff_le_hyperbolicSystole.mpr hε_sys
  obtain ⟨g₀, hp_geo, hx_geo⟩ :=
    TauCeti.UpperHalfPlane.exists_geodesicLine_zero_eq_and_dist_eq p x
  let k : ℕ := ⌊dist x p / ε⌋₊
  have hk_le : (k : ℝ) * ε ≤ dist p x := by
    rw [dist_comm p x]
    exact (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg dist_nonneg hε_pos.le))
  have hk_gt : dist x p < ((k : ℝ) + 1) * ε :=
    (div_lt_iff₀ hε_pos).mp (Nat.lt_floor_add_one (dist x p / ε))
  let y : Fin (k + 1) → ℍ := fun i ↦ TauCeti.UpperHalfPlane.geodesicLine g₀ ((i : ℝ) * ε)
  have hy_dir : ∀ i : Fin (k + 1), y i ∈ TauCeti.dirichletDomain Γ p := fun i ↦ by
    have hi_le : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
    exact geodesicLine_mem_dirichletDomain_of_mem hx hp_geo hx_geo (by positivity)
      ((mul_le_mul_of_nonneg_right hi_le hε_pos.le).trans hk_le)
  have hy_dist : ∀ i : Fin (k + 1), dist (y i) p = (i : ℝ) * ε := fun i ↦ by
    dsimp only [y]
    rw [← hp_geo, TauCeti.UpperHalfPlane.dist_geodesicLine, sub_zero,
      abs_of_nonneg (by positivity)]
  have hpack := Subgroup.card_mul_volume_ball_le_covolume (Γ := Γ)
    (Finset.univ : Finset (Fin (k + 1))) (y := y) (r := ε / 2)
    fun γ hγ i _ j _ z hzi hzj ↦ by
      have hd_lt : dist (γ • y i) (y j) < ε := by
        calc dist (γ • y i) (y j) ≤ dist (γ • y i) z + dist z (y j) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := by rw [dist_comm (γ • y i) z]; exact add_lt_add hzi hzj
          _ = ε := add_halves ε
      have hij : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij_lt | hji_lt
        · have hstep : dist (y i) p + ε ≤ dist (y j) p := by
            rw [hy_dist i, hy_dist j]
            have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij_lt
            nlinarith
          have hge2 : ε ≤ dist ((⟨γ⁻¹, Γ.inv_mem hγ⟩ : Γ) • y j) (y i) := by
            linarith [TauCeti.dist_le_dist_smul_of_mem_dirichletDomain (hy_dir j)
              ⟨γ⁻¹, Γ.inv_mem hγ⟩, dist_triangle ((⟨γ⁻¹, Γ.inv_mem hγ⟩ : Γ) • y j) (y i) p]
          rw [Subgroup.smul_def, ← dist_smul γ, smul_inv_smul, dist_comm] at hge2
          linarith
        · have hstep : dist (y j) p + ε ≤ dist (y i) p := by
            rw [hy_dist j, hy_dist i]
            have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hji_lt
            nlinarith
          have hge : ε ≤ dist ((⟨γ, hγ⟩ : Γ) • y i) (y j) := by
            linarith [TauCeti.dist_le_dist_smul_of_mem_dirichletDomain (hy_dir i) ⟨γ, hγ⟩,
              dist_triangle ((⟨γ, hγ⟩ : Γ) • y i) (y j) p]
          rw [Subgroup.smul_def] at hge
          linarith
      subst hij
      refine ⟨?_, rfl⟩
      by_contra hγ1
      have hthick_i : y i ∈ TauCeti.thickPart Γ ε := hthick_univ ▸ Set.mem_univ (y i)
      have hge := TauCeti.mem_thickPart.mp hthick_i ⟨γ, hγ⟩
        (fun h ↦ hγ1 (congrArg Subtype.val h))
      rw [Subgroup.smul_def] at hge
      linarith
  simp only [Finset.card_univ, Fintype.card_fin] at hpack
  have hball_pos : 0 < ((volume : Measure ℍ) (Metric.ball UpperHalfPlane.I (ε / 2))).toReal :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume UpperHalfPlane.I (half_pos hε_pos)).ne'
      measure_ball_lt_top.ne
  have hreal_le : ((k + 1 : ℕ) : ℝ) *
      ((volume : Measure ℍ) (Metric.ball UpperHalfPlane.I (ε / 2))).toReal ≤
      (MeasureTheory.covolume Γ ℍ).toReal := by
    have hto := ENNReal.toReal_mono hΓ_cof.covolume_ne_top hpack
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
  have hk1_le : ((k : ℝ) + 1) ≤ (MeasureTheory.covolume Γ ℍ).toReal /
      ((volume : Measure ℍ) (Metric.ball UpperHalfPlane.I (ε / 2))).toReal := by
    rw [le_div_iff₀ hball_pos]
    exact_mod_cast hreal_le
  rw [mumfordRadiusBound_def]
  exact lt_of_lt_of_le hk_gt (mul_le_mul_of_nonneg_right hk1_le hε_pos.le)

end SystoleAndMumford

/-! ### 3. Concrete Surface-Group, Parabolic Cusp, and Dilation Witnesses -/

section Witnesses

/-- **Closed Hyperbolic Surface Group Witness**: for every genus $g \ge 2$, the canonical surface
group `hyperbolicSurfaceGroup hg` is cofinite, cocompact, and torsion-free, has strictly positive
hyperbolic systole $\mathrm{sys}(\Gamma_g) > 0$, and every orbit in $\mathbb{H}$ meets the open ball
around `UpperHalfPlane.I` of radius `mumfordRadiusBound (hyperbolicSurfaceGroup hg)
(hyperbolicSystole (hyperbolicSurfaceGroup hg))`. -/
theorem hyperbolicSurfaceGroup_systole_and_mumford_witness {g : ℕ} (hg : 2 ≤ g) :
    let Γ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg
    0 < hyperbolicSystole Γ ∧
      TauCeti.thickPart Γ (hyperbolicSystole Γ) = (Set.univ : Set ℍ) ∧
      thinPart Γ (hyperbolicSystole Γ) = ∅ ∧
      ∀ z : ℍ, ∃ γ : Γ, dist (γ • z) UpperHalfPlane.I <
        mumfordRadiusBound Γ (hyperbolicSystole Γ) := by
  intro Γ
  have hcof : Γ.IsCofinite := TauCeti.Fuchsian.IsCocompactTorsionFree.isCofinite Γ
  have : DiscreteTopology Γ := hcof.discreteTopology
  have hsys : 0 < hyperbolicSystole Γ := hyperbolicSystole_pos_of_isCofinite hcof
  have hthick : TauCeti.thickPart Γ (hyperbolicSystole Γ) = (Set.univ : Set ℍ) :=
    thickPart_eq_univ_iff_le_hyperbolicSystole.mpr le_rfl
  have hthin : thinPart Γ (hyperbolicSystole Γ) = ∅ := by
    rw [thinPart_def, hthick, Set.compl_univ]
  refine ⟨hsys, hthick, hthin, fun z ↦ ?_⟩
  obtain ⟨γ, hγ⟩ :=
    TauCeti.exists_smul_mem_dirichletDomain (G := Γ) (X := ℍ) UpperHalfPlane.I z
  exact ⟨γ, dist_le_mumfordBound_of_mem_dirichletDomain hsys le_rfl hγ⟩

/-- **Parabolic Cusp Sharpness Witness**: the discrete torsion-free cyclic parabolic group
$\langle z \mapsto z + 1 \rangle \le \mathrm{PSL}(2, \mathbb{R})$ has empty hyperbolic length
spectrum and `hyperbolicSystole = 0` (showing `IsCofinite` is sharp in
`hyperbolicSystole_pos_of_isCofinite`), while for every $\varepsilon > 0$ its $\varepsilon$-thin
part is nonempty (witnessing the parabolic cusp branch of `isCyclic_margulisSubgroup`). -/
theorem parabolic_zpowers_thinPart_and_systole_witness {ε : ℝ} (hε : 0 < ε) :
    let Γ := Subgroup.zpowers (upperRightHom 1)
    lengthSpectrum Γ = ∅ ∧ hyperbolicSystole Γ = 0 ∧ (thinPart Γ ε).Nonempty := by
  intro Γ
  have hempty : lengthSpectrum Γ = ∅ := by
    ext ℓ
    simp only [mem_lengthSpectrum_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨g, hgΓ, hghyp, _⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgΓ
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_one] at hghyp
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hghyp
    · have hpar : IsParabolic (upperRightHom (n : ℝ)) :=
        isParabolic_upperRightHom_iff.mpr (Int.cast_ne_zero.mpr hn0)
      exact hpar.not_isHyperbolic hghyp
  refine ⟨hempty, by simp [hyperbolicSystole_def, hempty], ?_⟩
  let y : ℝ := 2 / Real.sinh (ε / 2) + 1
  have hy_pos : 0 < y := by positivity [Real.sinh_pos_iff.mpr (half_pos hε)]
  let z : ℍ := ⟨⟨0, y⟩, hy_pos⟩
  refine ⟨z, mem_thinPart_iff.mpr ⟨⟨upperRightHom 1, Subgroup.mem_zpowers _⟩, ?_, ?_⟩⟩
  · intro h1
    have h0 := congrArg (fun g : PSL(2, ℝ) ↦ (g • UpperHalfPlane.I).re)
      (congrArg Subtype.val h1)
    simp [TauCeti.UpperHalfPlane.upperRightHom_smul] at h0
  · rw [Subgroup.smul_def, TauCeti.UpperHalfPlane.upperRightHom_smul]
    have hcosh : Real.cosh (dist ((1 : ℝ) +ᵥ z) z) < Real.cosh ε := by
      rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im,
        show z.re = 0 from rfl, show z.im = y from rfl]
      have hval : ((1 + 0 - 0) ^ 2 + y ^ 2 + y ^ 2) / (2 * y * y) = 1 + 1 / (2 * y ^ 2) := by
        field_simp [hy_pos.ne']
        ring
      rw [hval]
      have hsinh_pos : 0 < Real.sinh (ε / 2) := Real.sinh_pos_iff.mpr (half_pos hε)
      have hy_gt : 2 / Real.sinh (ε / 2) < y := by dsimp [y]; linarith
      have hsq : 1 / (2 * y ^ 2) < 2 * Real.sinh (ε / 2) ^ 2 := by
        have h1 : 4 / Real.sinh (ε / 2) ^ 2 < y ^ 2 := by
          have := mul_lt_mul'' hy_gt hy_gt (by positivity) (by positivity)
          ring_nf at this ⊢
          exact this
        have hs2_pos : 0 < Real.sinh (ε / 2) ^ 2 := sq_pos_of_pos hsinh_pos
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ hs2_pos).mp h1
        nlinarith
      have hcosh_eps : Real.cosh ε = 1 + 2 * Real.sinh (ε / 2) ^ 2 := by
        have hc2 := Real.cosh_two_mul (ε / 2)
        have hcs := Real.cosh_sq' (ε / 2)
        rw [mul_div_cancel₀ _ two_ne_zero] at hc2
        linarith
      linarith
    have habs := Real.cosh_lt_cosh.mp hcosh
    rwa [abs_of_nonneg dist_nonneg, abs_of_pos hε] at habs

/-- **Hyperbolic Collar Witness**: for every $0 < \ell < \varepsilon$, the cyclic hyperbolic group
$\langle \mathrm{dilation}(\ell) \rangle$ has exact hyperbolic systole $\ell > 0$ (though infinite
covolume) and nonempty $\varepsilon$-thin part containing `UpperHalfPlane.I`. -/
theorem dilation_zpowers_systole_and_thinPart_witness {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hℓε : ℓ < ε) :
    let Γ := Subgroup.zpowers ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ))
    hyperbolicSystole Γ = ℓ ∧ UpperHalfPlane.I ∈ thinPart Γ ε := by
  intro Γ
  have hhyp : IsHyperbolic ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [isHyperbolic_mk_iff_two_lt_abs_trace, Matrix.SpecialLinearGroup.trace_dilation]
    have h := Real.one_lt_cosh.mpr (half_pos hℓ).ne'
    rw [Real.cosh_eq] at h
    rw [abs_of_pos (by linarith)]
    linarith
  have hsys : hyperbolicSystole Γ = ℓ := by
    refine le_antisymm ?_ ?_
    · simpa [abs_of_pos hℓ] using
        hyperbolicSystole_le_translationLength (Subgroup.mem_zpowers _) hhyp
    · rw [hyperbolicSystole_def]
      refine le_csInf ⟨ℓ, (mem_lengthSpectrum_iff Γ ℓ).mpr
        ⟨((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)), Subgroup.mem_zpowers _,
        hhyp, by simp [abs_of_pos hℓ]⟩⟩ ?_
      intro x hx
      obtain ⟨g, hgΓ, hghyp, rfl⟩ := (mem_lengthSpectrum_iff Γ x).mp hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgΓ
      have hn0 : n ≠ 0 := by rintro rfl; simp at hghyp
      rw [translationLength_zpow, translationLength_dilation, abs_of_pos hℓ]
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith
  refine ⟨hsys, ?_⟩
  rw [mem_thinPart_iff]
  refine ⟨⟨((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)), Subgroup.mem_zpowers _⟩,
    fun h1 ↦ hhyp.ne_one (congrArg Subtype.val h1), ?_⟩
  rw [Subgroup.smul_def, UpperHalfPlane.pslMk_smul,
    Matrix.SpecialLinearGroup.dist_dilation_smul_I, abs_of_pos hℓ]
  exact hℓε

end Witnesses

end Fuchsian
