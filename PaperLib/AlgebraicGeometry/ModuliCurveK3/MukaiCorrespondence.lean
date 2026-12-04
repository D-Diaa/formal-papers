module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.LazarsfeldMukai
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.PolarizedLattice.K3Lattice
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Projectivization.Independence

/-!
# Mukai's Curve–K3 Moduli Dichotomy, Beauville–Mérindol Obstructions, and Spherical Bundles

Let $(X, H)$ be a primitively polarized K3 surface of genus $g \ge 2$ with $(H, H) = 2g - 2$, so
that smooth curves $C \in |H|$ are canonical curves of genus $g$. Passing from $(X, C)$ to the
isomorphism class $[C] \in \mathcal{M}_g$ defines the rational forgetful map
$\phi_g \colon \mathcal{P}_g \dashrightarrow \mathcal{M}_g$ from the $(19 + g)$-dimensional
universal K3 curve space to the $(3g - 3)$-dimensional Deligne–Mumford moduli space, with virtual
fiber dimension $\delta_{\mathrm{K3}}(g) = 22 - 2g$. Infinitesimally, Beauville–Mérindol and Wahl
showed that first-order K3 ribbon extensions of $C \subset \mathbb{P}^{g-1}$ correspond to the
projectivization $\mathbb{P}_k(\mathrm{im}(\Phi_{\omega_C})^\perp)$ of the dual annihilator of
the canonical Gaussian (Wronskian) map
$\Phi_{\omega_C} \colon \bigwedge^2 H^0(C, \omega_C) \to H^0(C, \omega_C^{\otimes 3})$, while
globally in genera $2 \le g \le 10$ Mukai realized general polarized K3 surfaces as linear
sections of homogeneous Fano varieties via rigid simple vector bundles of Mukai norm $-2$.

Working over commutative rings, fields, and $\mathbb{Z}$-modules with bilinear intersection forms,
this module establishes: (1) curve–K3 moduli dimensions, Hilbert parabolic reduction, and the
three-regime genus dichotomy at $g = 11$; (2) the Wahl Gaussian index factorization
$2\,\chi_{\mathrm{Wahl}}(g) = (10 - g)(g - 1)$ and exterior-square rank–nullity regimes; (3) the
Beauville–Mérindol dual-annihilator isomorphism
$(W / \mathrm{im}\,\Phi)^\vee \xrightarrow{\sim} \mathrm{im}(\Phi)^\perp$ and projective K3 ribbon
uniqueness; and (4) Mukai's Diophantine classification $r s - m^2(g - 1) = 1$ of collinear rigid
bundles and homogeneous Fano linear-section moduli deficits in genera $7 \le g \le 10$.

## Main declarations

* `AlgebraicGeometry.deligneMumfordDim`, `AlgebraicGeometry.pointedDeligneMumfordDim`,
  `AlgebraicGeometry.polarizedK3ModuliDim`, `AlgebraicGeometry.k3CurvePairDim`,
  `AlgebraicGeometry.expectedK3FiberDim`, `AlgebraicGeometry.k3HilbertDim`,
  `AlgebraicGeometry.canonicalCurveHilbertDim`, `AlgebraicGeometry.hyperplaneStabilizerCodim`.
* `AlgebraicGeometry.polarizedK3ModuliDim_eq_finrank_k3Lattice_sub_three`,
  `AlgebraicGeometry.expectedK3FiberDim_eq_pair_sub_deligneMumford`,
  `AlgebraicGeometry.expectedK3FiberDim_eq_finrank_k3Lattice_sub`,
  `AlgebraicGeometry.expectedK3FiberDim_eq_hilbert_sub`,
  `AlgebraicGeometry.expectedK3FiberDim_pos_iff`,
  `AlgebraicGeometry.expectedK3FiberDim_eq_zero_iff`,
  `AlgebraicGeometry.expectedK3FiberDim_neg_iff`,
  `AlgebraicGeometry.deligneMumfordDim_sub_pos_of_twelve_le`.
* `AlgebraicGeometry.wahlGaussianIndex`, `AlgebraicGeometry.two_mul_wahlGaussianIndex`,
  `AlgebraicGeometry.finrank_exteriorSquare_eq_choose_two`,
  `AlgebraicGeometry.finrank_quotient_sub_finrank_ker_eq_wahlGaussianIndex`,
  `AlgebraicGeometry.not_surjective_of_wahlGaussianIndex_regime`,
  `AlgebraicGeometry.surjective_iff_injective_of_finrank_ten`,
  `AlgebraicGeometry.finrank_ker_eq_six_of_finrank_eleven_of_corank_one`.
* `LinearMap.extensionAnnihilator`, `LinearMap.cokerDualEquivExtensionAnnihilator`,
  `LinearMap.finrank_extensionAnnihilator`,
  `LinearMap.exists_ne_zero_comp_eq_zero_iff`,
  `LinearMap.nonempty_projectivization_extensionAnnihilator_iff`,
  `LinearMap.nonempty_unique_projectivization_extensionAnnihilator_iff`.
* `AlgebraicGeometry.mukaiQuadNorm_collinear`,
  `AlgebraicGeometry.isRigidMukaiVector_collinear_iff`,
  `AlgebraicGeometry.isSphericalMukaiVector_collinear_iff`,
  `AlgebraicGeometry.isCoprime_of_isRigidMukaiVector_collinear`,
  `AlgebraicGeometry.mukaiEulerPairing_structureSheaf_collinear`,
  `AlgebraicGeometry.isRigidMukaiVector_primitive_iff`,
  `AlgebraicGeometry.mukaiFanoK3Dim`, `AlgebraicGeometry.mukaiFanoCurveDim`,
  `AlgebraicGeometry.deligneMumfordDim_sub_mukaiFanoCurveDim`.
-/

@[expose] public section

open scoped ExteriorAlgebra LinearAlgebra.Projectivization

/-! ### 1. Curve–K3 moduli dimensions, Hilbert parabolic reduction, and the three-regime genus
dichotomy -/

namespace AlgebraicGeometry

section ModuliDimensions

/-- The **Deligne–Mumford moduli dimension** $\dim_{\mathrm{DM}}(g) := 3g - 3 \in \mathbb{Z}$,
governing the moduli space $\mathcal{M}_g$ of smooth curves of genus $g \ge 2$. -/
def deligneMumfordDim (g : ℤ) : ℤ := 3 * g - 3

/-- Definitional unfolding of `deligneMumfordDim g` as `3 * g - 3`. -/
theorem deligneMumfordDim_def (g : ℤ) : deligneMumfordDim g = 3 * g - 3 := rfl

/-- The **pointed Deligne–Mumford moduli dimension**
$\dim_{\mathrm{DM}}(g, n) := 3g - 3 + n \in \mathbb{Z}$ of $n$-pointed genus-$g$ curves
$\mathcal{M}_{g, n}$. -/
def pointedDeligneMumfordDim (g n : ℤ) : ℤ := 3 * g - 3 + n

/-- Definitional unfolding of `pointedDeligneMumfordDim g n` as `3 * g - 3 + n`. -/
theorem pointedDeligneMumfordDim_def (g n : ℤ) :
    pointedDeligneMumfordDim g n = 3 * g - 3 + n := rfl

/-- With `0` marked points, `pointedDeligneMumfordDim g 0` equals `deligneMumfordDim g`. -/
@[simp, grind =]
theorem pointedDeligneMumfordDim_zero (g : ℤ) :
    pointedDeligneMumfordDim g 0 = deligneMumfordDim g := by
  rw [pointedDeligneMumfordDim_def, deligneMumfordDim_def, add_zero]

/-- Decomposition of `pointedDeligneMumfordDim` into `deligneMumfordDim g + n`. -/
theorem pointedDeligneMumfordDim_eq_add (g n : ℤ) :
    pointedDeligneMumfordDim g n = deligneMumfordDim g + n := rfl

/-- Evaluation of `deligneMumfordDim` at genus `2`: `deligneMumfordDim 2 = 3`. -/
@[simp, grind =]
theorem deligneMumfordDim_two : deligneMumfordDim 2 = 3 := by rw [deligneMumfordDim_def]; decide

/-- Evaluation of `pointedDeligneMumfordDim` at genus `2`:
`pointedDeligneMumfordDim 2 n = 3 + n`. -/
@[simp, grind =]
theorem pointedDeligneMumfordDim_two (n : ℤ) : pointedDeligneMumfordDim 2 n = 3 + n := by
  rw [pointedDeligneMumfordDim_def]; ring

/-- `deligneMumfordDim` is strictly increasing on `ℤ`. -/
theorem strictMono_deligneMumfordDim : StrictMono deligneMumfordDim := fun _ _ h ↦ by
  rw [deligneMumfordDim_def, deligneMumfordDim_def]; omega

/-- For fixed `n`, `pointedDeligneMumfordDim · n` is strictly increasing in the genus `g`. -/
theorem strictMono_pointedDeligneMumfordDim_left (n : ℤ) :
    StrictMono (fun g ↦ pointedDeligneMumfordDim g n) := fun g₁ g₂ h ↦ by
  change pointedDeligneMumfordDim g₁ n < pointedDeligneMumfordDim g₂ n
  rw [pointedDeligneMumfordDim_def, pointedDeligneMumfordDim_def]; omega

/-- For fixed `g`, `pointedDeligneMumfordDim g` is strictly increasing in `n`. -/
theorem strictMono_pointedDeligneMumfordDim_right (g : ℤ) :
    StrictMono (pointedDeligneMumfordDim g) := fun _ _ h ↦ by
  rw [pointedDeligneMumfordDim_def, pointedDeligneMumfordDim_def]; omega

/-- The **polarized K3 moduli dimension** $\dim_{\mathrm{K3}} := 19 \in \mathbb{Z}$ of the coarse
moduli space $\mathcal{F}_g$ of primitively polarized genus-$g$ K3 surfaces. -/
def polarizedK3ModuliDim : ℤ := 19

/-- Definitional unfolding of `polarizedK3ModuliDim` as `19`. -/
theorem polarizedK3ModuliDim_def : polarizedK3ModuliDim = 19 := rfl

/-- The **universal K3–curve pair dimension** $\dim_{\mathrm{pair}}(g) := 19 + g \in \mathbb{Z}$
of $\mathcal{P}_g = \{(X, C) : C \in |H_X|\}$, combining `19` moduli of $(X, H)$ with the
$g$-dimensional linear system $|H|$. -/
def k3CurvePairDim (g : ℤ) : ℤ := 19 + g

/-- Definitional unfolding of `k3CurvePairDim g` as `19 + g`. -/
theorem k3CurvePairDim_def (g : ℤ) : k3CurvePairDim g = 19 + g := rfl

/-- `k3CurvePairDim g` decomposes as `polarizedK3ModuliDim + g`. -/
theorem k3CurvePairDim_eq_polarizedK3ModuliDim_add (g : ℤ) :
    k3CurvePairDim g = polarizedK3ModuliDim + g := rfl

/-- `k3CurvePairDim` is strictly increasing in the genus `g`. -/
theorem strictMono_k3CurvePairDim : StrictMono k3CurvePairDim := fun _ _ h ↦ by
  rw [k3CurvePairDim_def, k3CurvePairDim_def]; omega

/-- The **expected K3 forgetful fiber dimension**
$\delta_{\mathrm{K3}}(g) := 22 - 2g \in \mathbb{Z}$ of the rational forgetful morphism
$\phi_g \colon \mathcal{P}_g \dashrightarrow \mathcal{M}_g$. -/
def expectedK3FiberDim (g : ℤ) : ℤ := 22 - 2 * g

/-- Definitional unfolding of `expectedK3FiberDim g` as `22 - 2 * g`. -/
theorem expectedK3FiberDim_def (g : ℤ) : expectedK3FiberDim g = 22 - 2 * g := rfl

/-- Factored form $\delta_{\mathrm{K3}}(g) = 2(11 - g)$ around Mukai's genus-$11$ threshold. -/
theorem expectedK3FiberDim_eq_two_mul_sub (g : ℤ) : expectedK3FiberDim g = 2 * (11 - g) := by
  rw [expectedK3FiberDim_def]; ring

/-- `expectedK3FiberDim` is strictly decreasing in the genus `g`. -/
theorem strictAnti_expectedK3FiberDim : StrictAnti expectedK3FiberDim := fun _ _ h ↦ by
  rw [expectedK3FiberDim_def, expectedK3FiberDim_def]; omega

/-- The **polarized K3 Hilbert dimension**
$\dim_{\mathrm{Hilb, K3}}(g) := g^2 + 2g + 19 \in \mathbb{Z}$ of smooth genus-$g$ K3 surfaces in
$\mathbb{P}^g$, equal to $19 + \dim \mathrm{PGL}_{g+1}$. -/
def k3HilbertDim (g : ℤ) : ℤ := g ^ 2 + 2 * g + 19

/-- Definitional unfolding of `k3HilbertDim g` as `g ^ 2 + 2 * g + 19`. -/
theorem k3HilbertDim_def (g : ℤ) : k3HilbertDim g = g ^ 2 + 2 * g + 19 := rfl

/-- The **canonical curve Hilbert dimension**
$\dim_{\mathrm{Hilb, can}}(g) := g^2 + 3g - 4 \in \mathbb{Z}$ of canonical genus-$g$ curves in
$\mathbb{P}^{g-1}$, equal to $(3g - 3) + \dim \mathrm{PGL}_g$. -/
def canonicalCurveHilbertDim (g : ℤ) : ℤ := g ^ 2 + 3 * g - 4

/-- Definitional unfolding of `canonicalCurveHilbertDim g` as `g ^ 2 + 3 * g - 4`. -/
theorem canonicalCurveHilbertDim_def (g : ℤ) : canonicalCurveHilbertDim g = g ^ 2 + 3 * g - 4 := rfl

/-- The **hyperplane stabilizer codimension** $g + 1 \in \mathbb{Z}$, measuring the difference
$(\dim \mathrm{PGL}_{g+1} - \dim \mathrm{PGL}_g) - g = (2g + 1) - g = g + 1$ in the parabolic
reduction from K3 surfaces in $\mathbb{P}^g$ to hyperplane canonical curves in
$\mathbb{P}^{g-1}$. -/
def hyperplaneStabilizerCodim (g : ℤ) : ℤ := g + 1

/-- Definitional unfolding of `hyperplaneStabilizerCodim g` as `g + 1`. -/
theorem hyperplaneStabilizerCodim_def (g : ℤ) : hyperplaneStabilizerCodim g = g + 1 := rfl
/-- Parabolic $\mathrm{PGL}$-step identity:
`pglDim g - pglDim (g - 1) - g = hyperplaneStabilizerCodim g`. -/
theorem pglDim_sub_pglDim_sub_eq_hyperplaneStabilizerCodim (g : ℤ) :
    pglDim g - pglDim (g - 1) - g = hyperplaneStabilizerCodim g := by
  rw [pglDim_def, pglDim_def, hyperplaneStabilizerCodim_def]; ring
/-- **K3 lattice rank bridge for `polarizedK3ModuliDim`**: the `19`-dimensional polarized K3 moduli
count equals $\mathrm{rank}_{\mathbb{Z}}(\Lambda_{\mathrm{K3}}) - 3 = 22 - 3$. -/
theorem polarizedK3ModuliDim_eq_finrank_k3Lattice_sub_three :
    polarizedK3ModuliDim = (Module.finrank ℤ k3Lattice : ℤ) - 3 := by
  rw [polarizedK3ModuliDim_def, finrank_k3Lattice]; decide
/-- **Primitive polarized K3 lattice rank bridge**: for every integer `d : ℤ`,
`polarizedK3ModuliDim` equals $\mathrm{rank}_{\mathbb{Z}}(\Lambda_{2d}) - 2 = 21 - 2 = 19$. -/
theorem polarizedK3ModuliDim_eq_finrank_polarizedK3Lattice_sub_two (d : ℤ) :
    polarizedK3ModuliDim = (Module.finrank ℤ (polarizedK3Lattice d) : ℤ) - 2 := by
  rw [polarizedK3ModuliDim_def, finrank_polarizedK3Lattice]; decide
/-- **Virtual fiber dimension identity**:
$\delta_{\mathrm{K3}}(g) = \dim_{\mathrm{pair}}(g) - \dim_{\mathrm{DM}}(g)$. -/
theorem expectedK3FiberDim_eq_pair_sub_deligneMumford (g : ℤ) :
    expectedK3FiberDim g = k3CurvePairDim g - deligneMumfordDim g := by
  rw [expectedK3FiberDim_def, k3CurvePairDim_def, deligneMumfordDim_def]; ring
/-- **K3 lattice rank bridge for `expectedK3FiberDim`**:
$\delta_{\mathrm{K3}}(g) = \mathrm{rank}_{\mathbb{Z}}(\Lambda_{\mathrm{K3}}) - 2g$. -/
theorem expectedK3FiberDim_eq_finrank_k3Lattice_sub (g : ℤ) :
    expectedK3FiberDim g = (Module.finrank ℤ k3Lattice : ℤ) - 2 * g := by
  rw [expectedK3FiberDim_def, finrank_k3Lattice]; ring
/-- **Hilbert-scheme parabolic reduction identity**:
$\delta_{\mathrm{K3}}(g) = \dim_{\mathrm{Hilb, K3}}(g) - \dim_{\mathrm{Hilb, can}}(g) - (g + 1)$.
-/
theorem expectedK3FiberDim_eq_hilbert_sub (g : ℤ) :
    expectedK3FiberDim g = k3HilbertDim g - canonicalCurveHilbertDim g - (g + 1) := by
  rw [expectedK3FiberDim_def, k3HilbertDim_def, canonicalCurveHilbertDim_def]; ring
/-- Hilbert-scheme reduction written in terms of `hyperplaneStabilizerCodim g`. -/
theorem expectedK3FiberDim_eq_hilbert_sub_hyperplaneStabilizerCodim (g : ℤ) :
    expectedK3FiberDim g =
      k3HilbertDim g - canonicalCurveHilbertDim g - hyperplaneStabilizerCodim g :=
  expectedK3FiberDim_eq_hilbert_sub g

/-- Over `ℤ`, the polarized K3 Hilbert dimension equals `polarizedK3ModuliDim + pglDim g`. -/
theorem k3HilbertDim_eq_polarizedK3ModuliDim_add_pglDim (g : ℤ) :
    k3HilbertDim g = polarizedK3ModuliDim + pglDim g := by
  rw [k3HilbertDim_def, polarizedK3ModuliDim_def, pglDim_def]; ring
/-- Over `ℤ`, the canonical curve Hilbert dimension equals `deligneMumfordDim g + pglDim (g - 1)`.
-/
theorem canonicalCurveHilbertDim_eq_deligneMumfordDim_add_pglDim_int (g : ℤ) :
    canonicalCurveHilbertDim g = deligneMumfordDim g + pglDim (g - 1) := by
  rw [canonicalCurveHilbertDim_def, deligneMumfordDim_def, pglDim_def]; ring
/-- For any natural genus `g : ℕ`, the polarized K3 Hilbert dimension in $\mathbb{P}^g$ decomposes
as `polarizedK3ModuliDim + pglDim g`. -/
theorem k3HilbertDim_natCast_eq_polarizedK3ModuliDim_add_pglDim (g : ℕ) :
    k3HilbertDim g = polarizedK3ModuliDim + pglDim g :=
  k3HilbertDim_eq_polarizedK3ModuliDim_add_pglDim g

/-- For any natural genus `g : ℕ` with `1 ≤ g` (guarding truncated `ℕ` subtraction `g - 1`), the
canonical curve Hilbert dimension in $\mathbb{P}^{g-1}$ decomposes as
`deligneMumfordDim g + pglDim ↑(g - 1)`. -/
theorem canonicalCurveHilbertDim_eq_deligneMumfordDim_add_pglDim {g : ℕ} (hg : 1 ≤ g) :
    canonicalCurveHilbertDim g = deligneMumfordDim g + pglDim (g - 1 : ℕ) := by
  rw [Nat.cast_sub hg, Nat.cast_one]
  exact canonicalCurveHilbertDim_eq_deligneMumfordDim_add_pglDim_int g

/-- **Three-regime genus dichotomy (positive fiber regime)**:
$\delta_{\mathrm{K3}}(g) > 0 \iff g \le 10$. -/
theorem expectedK3FiberDim_pos_iff (g : ℤ) : 0 < expectedK3FiberDim g ↔ g ≤ 10 := by
  rw [expectedK3FiberDim_def]; omega
/-- **Three-regime genus dichotomy (Mukai's birational genus-$11$ threshold)**:
$\delta_{\mathrm{K3}}(g) = 0 \iff g = 11$. -/
theorem expectedK3FiberDim_eq_zero_iff (g : ℤ) : expectedK3FiberDim g = 0 ↔ g = 11 := by
  rw [expectedK3FiberDim_def]; omega
/-- At Mukai's birational threshold $g = 11$, both $\mathcal{P}_{11}$ and $\mathcal{M}_{11}$ have
dimension $30$. -/
theorem k3CurvePairDim_eleven_eq_deligneMumfordDim_eleven :
    k3CurvePairDim 11 = 30 ∧ deligneMumfordDim 11 = 30 := by
  rw [k3CurvePairDim_def, deligneMumfordDim_def]; decide
/-- Equality of moduli dimensions $\dim_{\mathrm{pair}}(g) = \dim_{\mathrm{DM}}(g)$ holds if and
only if $g = 11$. -/
theorem k3CurvePairDim_eq_deligneMumfordDim_iff (g : ℤ) :
    k3CurvePairDim g = deligneMumfordDim g ↔ g = 11 := by
  rw [k3CurvePairDim_def, deligneMumfordDim_def]; omega
/-- **Three-regime genus dichotomy (negative virtual fiber / high-genus regime)**:
$\delta_{\mathrm{K3}}(g) < 0 \iff 12 \le g$. -/
theorem expectedK3FiberDim_neg_iff (g : ℤ) : expectedK3FiberDim g < 0 ↔ 12 ≤ g := by
  rw [expectedK3FiberDim_def]; omega
/-- **Dimension-addition codimension identity**: whenever image and general-fiber dimensions
$d_{\mathrm{im}}, d_{\mathrm{fib}} \in \mathbb{Z}$ satisfy
$d_{\mathrm{im}} + d_{\mathrm{fib}} = \dim_{\mathrm{pair}}(g)$, the image codimension in
$\mathcal{M}_g$ equals $d_{\mathrm{fib}} - \delta_{\mathrm{K3}}(g)$. -/
theorem deligneMumfordDim_sub_eq_sub_expectedK3FiberDim {g d_im d_fib : ℤ}
    (hadd : d_im + d_fib = k3CurvePairDim g) :
    deligneMumfordDim g - d_im = d_fib - expectedK3FiberDim g := by
  rw [deligneMumfordDim_def, expectedK3FiberDim_def]
  rw [k3CurvePairDim_def] at hadd
  omega
/-- **Dimension-addition lower bound on K3 locus codimension**: whenever
$d_{\mathrm{im}} + d_{\mathrm{fib}} = \dim_{\mathrm{pair}}(g)$ with $0 \le d_{\mathrm{fib}}$,
$\dim_{\mathrm{DM}}(g) - d_{\mathrm{im}} \ge 2g - 22$. -/
theorem two_mul_sub_twenty_two_le_deligneMumfordDim_sub {g d_im d_fib : ℤ}
    (hadd : d_im + d_fib = k3CurvePairDim g) (hfib : 0 ≤ d_fib) :
    2 * g - 22 ≤ deligneMumfordDim g - d_im := by
  have heq := deligneMumfordDim_sub_eq_sub_expectedK3FiberDim hadd
  rw [expectedK3FiberDim_def] at heq
  omega
/-- **High-genus non-dominance bound ($g \ge 12$)**: whenever
$d_{\mathrm{im}} + d_{\mathrm{fib}} = \dim_{\mathrm{pair}}(g)$ with $0 \le d_{\mathrm{fib}}$ and
$12 \le g$, the codimension $\dim_{\mathrm{DM}}(g) - d_{\mathrm{im}}$ is strictly positive
(in particular $d_{\mathrm{im}} < \dim_{\mathrm{DM}}(g)$, preventing dominance of $\phi_g$). -/
theorem deligneMumfordDim_sub_pos_of_twelve_le {g d_im d_fib : ℤ} (hg : 12 ≤ g)
    (hadd : d_im + d_fib = k3CurvePairDim g) (hfib : 0 ≤ d_fib) :
    0 < deligneMumfordDim g - d_im := by
  have hle := two_mul_sub_twenty_two_le_deligneMumfordDim_sub hadd hfib
  omega
/-- Strict image dimension inequality $d_{\mathrm{im}} < \dim_{\mathrm{DM}}(g)$ for $g \ge 12$
under the dimension-addition law. -/
theorem lt_deligneMumfordDim_of_twelve_le {g d_im d_fib : ℤ} (hg : 12 ≤ g)
    (hadd : d_im + d_fib = k3CurvePairDim g) (hfib : 0 ≤ d_fib) :
    d_im < deligneMumfordDim g := by
  have hpos := deligneMumfordDim_sub_pos_of_twelve_le hg hadd hfib
  omega

end ModuliDimensions

/-! ### 2. Wahl Gaussian index factorization and exterior-square rank–nullity regimes -/

section WahlGaussianIndex

/-- The **Wahl Gaussian index**
$\chi_{\mathrm{Wahl}}(g) := (5g - 5) - \binom{g}{2} \in \mathbb{Z}$ for $g \in \mathbb{N}$,
measuring the virtual cokernel-minus-kernel balance
$\dim H^0(C, \omega_C^{\otimes 3}) - \dim \bigwedge^2 H^0(C, \omega_C)$ of the canonical
Gaussian map on a curve of genus $g \ge 2$. -/
def wahlGaussianIndex (g : ℕ) : ℤ := 5 * (g : ℤ) - 5 - (g.choose 2 : ℤ)

/-- Definitional unfolding of `wahlGaussianIndex g` as
`5 * (g : ℤ) - 5 - (g.choose 2 : ℤ)`. -/
theorem wahlGaussianIndex_def (g : ℕ) :
    wahlGaussianIndex g = 5 * (g : ℤ) - 5 - (g.choose 2 : ℤ) := rfl

/-- Evaluation of `wahlGaussianIndex` at genus `2`: `wahlGaussianIndex 2 = 4`. -/
@[simp, grind =]
theorem wahlGaussianIndex_two : wahlGaussianIndex 2 = 4 := by rw [wahlGaussianIndex_def]; decide

/-- Evaluation of `wahlGaussianIndex` at genus `3`: `wahlGaussianIndex 3 = 7`. -/
@[simp, grind =]
theorem wahlGaussianIndex_three : wahlGaussianIndex 3 = 7 := by rw [wahlGaussianIndex_def]; decide

/-- Evaluation of `wahlGaussianIndex` at genus `10`: `wahlGaussianIndex 10 = 0`. -/
@[simp, grind =]
theorem wahlGaussianIndex_ten : wahlGaussianIndex 10 = 0 := by rw [wahlGaussianIndex_def]; decide

/-- Evaluation of `wahlGaussianIndex` at genus `11`: `wahlGaussianIndex 11 = -5`. -/
@[simp, grind =]
theorem wahlGaussianIndex_eleven : wahlGaussianIndex 11 = -5 := by
  rw [wahlGaussianIndex_def]; decide

/-- Evaluation of `wahlGaussianIndex` at genus `12`: `wahlGaussianIndex 12 = -11`. -/
@[simp, grind =]
theorem wahlGaussianIndex_twelve : wahlGaussianIndex 12 = -11 := by
  rw [wahlGaussianIndex_def]; decide

/-- **Quadratic factorization of `wahlGaussianIndex`**: for every `g : ℕ` with `1 ≤ g`,
$2\,\chi_{\mathrm{Wahl}}(g) = (10 - g)(g - 1)$. -/
theorem two_mul_wahlGaussianIndex {g : ℕ} (hg : 1 ≤ g) :
    2 * wahlGaussianIndex g = (10 - (g : ℤ)) * ((g : ℤ) - 1) := by
  rw [wahlGaussianIndex_def]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, g = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hdiv : (r + r + 1) * (r + r) / 2 = (2 * r + 1) * r := by
      have hmul : (r + r + 1) * (r + r) = 2 * ((2 * r + 1) * r) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    rw [hdiv]; push_cast; ring
  · have hdiv : (2 * r + 1 + 1) * (2 * r + 1) / 2 = (r + 1) * (2 * r + 1) := by
      have hmul : (2 * r + 1 + 1) * (2 * r + 1) = 2 * ((r + 1) * (2 * r + 1)) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    rw [hdiv]; push_cast; ring
/-- **Wahl sign trichotomy (positive index regime)**: for `2 ≤ g`,
`0 < wahlGaussianIndex g ↔ g ≤ 9`. -/
theorem wahlGaussianIndex_pos_iff {g : ℕ} (hg : 2 ≤ g) :
    0 < wahlGaussianIndex g ↔ g ≤ 9 := by
  have hfac := two_mul_wahlGaussianIndex (by omega : 1 ≤ g)
  have hg1 : (0 : ℤ) < (g : ℤ) - 1 := by omega
  refine ⟨fun hpos ↦ ?_, fun hle ↦ ?_⟩
  · have h10 : (0 : ℤ) < 10 - (g : ℤ) := by nlinarith
    omega
  · have h10 : (0 : ℤ) < 10 - (g : ℤ) := by omega
    nlinarith

/-- **Wahl sign trichotomy (zero index threshold)**: for `2 ≤ g`,
`wahlGaussianIndex g = 0 ↔ g = 10`. -/
theorem wahlGaussianIndex_eq_zero_iff {g : ℕ} (hg : 2 ≤ g) :
    wahlGaussianIndex g = 0 ↔ g = 10 := by
  have hfac := two_mul_wahlGaussianIndex (by omega : 1 ≤ g)
  have hg1 : ((g : ℤ) - 1) ≠ 0 := by omega
  refine ⟨fun h0 ↦ ?_, fun h10 ↦ h10 ▸ wahlGaussianIndex_ten⟩
  have hmul : (10 - (g : ℤ)) * ((g : ℤ) - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h10 | h1
  · omega
  · exact False.elim (hg1 h1)

/-- **Wahl sign trichotomy (negative index regime)**: for `2 ≤ g`,
`wahlGaussianIndex g < 0 ↔ 11 ≤ g`. -/
theorem wahlGaussianIndex_neg_iff {g : ℕ} (hg : 2 ≤ g) :
    wahlGaussianIndex g < 0 ↔ 11 ≤ g := by
  have hfac := two_mul_wahlGaussianIndex (by omega : 1 ≤ g)
  have hg1 : (0 : ℤ) < (g : ℤ) - 1 := by omega
  refine ⟨fun hneg ↦ ?_, fun hge ↦ ?_⟩
  · have h10 : 10 - (g : ℤ) < 0 := by nlinarith
    omega
  · have h10 : 10 - (g : ℤ) < 0 := by omega
    nlinarith

/-- For any finite-dimensional vector space `V` over a field `k`, the exterior square `⋀[k]^2 V`
has dimension `(Module.finrank k V).choose 2`. -/
theorem finrank_exteriorSquare_eq_choose_two {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] :
    Module.finrank k (⋀[k]^2 V) = (Module.finrank k V).choose 2 :=
  exteriorPower.finrank_eq k V 2

/-- **Exterior-square Wahl rank–nullity balance.** Let `V` and `W` be finite-dimensional `k`-vector
spaces with `Module.finrank k V = g`, `1 ≤ g`, and `Module.finrank k W = 5 * g - 5`. Then for every
`k`-linear map `Φ : (⋀[k]^2 V) →ₗ[k] W`,
$\dim_k(W / \mathrm{im}\,\Phi) - \dim_k(\ker \Phi) = \chi_{\mathrm{Wahl}}(g)$. -/
theorem finrank_quotient_sub_finrank_ker_eq_wahlGaussianIndex {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {g : ℕ} (hg : 1 ≤ g) (hV : Module.finrank k V = g)
    (hW : Module.finrank k W = 5 * g - 5) (Φ : (⋀[k]^2 V) →ₗ[k] W) :
    (Module.finrank k (W ⧸ LinearMap.range Φ) : ℤ) -
        (Module.finrank k (LinearMap.ker Φ) : ℤ) =
      wahlGaussianIndex g := by
  rw [wahlGaussianIndex_def]
  have hdom :
      Module.finrank k (LinearMap.range Φ) + Module.finrank k (LinearMap.ker Φ) = g.choose 2 := by
    rw [LinearMap.finrank_range_add_finrank_ker, finrank_exteriorSquare_eq_choose_two, hV]
  have hcod :
      Module.finrank k (W ⧸ LinearMap.range Φ) + Module.finrank k (LinearMap.range Φ) =
        5 * g - 5 := by
    rw [Submodule.finrank_quotient_add_finrank, hW]
  omega
/-- **Wahl cokernel lower bound**: for any `1 ≤ g`, every `k`-linear map
`Φ : (⋀[k]^2 V) →ₗ[k] W` from the exterior square of a `g`-dimensional space into a
`(5g - 5)`-dimensional space has cokernel dimension at least `wahlGaussianIndex g`. -/
theorem wahlGaussianIndex_le_finrank_quotient {k V W : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {g : ℕ} (hg : 1 ≤ g) (hV : Module.finrank k V = g) (hW : Module.finrank k W = 5 * g - 5)
    (Φ : (⋀[k]^2 V) →ₗ[k] W) :
    wahlGaussianIndex g ≤ (Module.finrank k (W ⧸ LinearMap.range Φ) : ℤ) := by
  have hrn := finrank_quotient_sub_finrank_ker_eq_wahlGaussianIndex hg hV hW Φ
  omega
/-- **First Wahl regime ($2 \le g \le 9$, positive cokernel dimension)**: when `2 ≤ g ≤ 9`,
`0 < Module.finrank k (W ⧸ LinearMap.range Φ)`. -/
theorem finrank_quotient_pos_of_wahlGaussianIndex_regime {k V W : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {g : ℕ} (hg2 : 2 ≤ g) (hg9 : g ≤ 9) (hV : Module.finrank k V = g)
    (hW : Module.finrank k W = 5 * g - 5) (Φ : (⋀[k]^2 V) →ₗ[k] W) :
    0 < Module.finrank k (W ⧸ LinearMap.range Φ) := by
  have hpos : 0 < wahlGaussianIndex g := (wahlGaussianIndex_pos_iff hg2).mpr hg9
  have hle := wahlGaussianIndex_le_finrank_quotient (by omega) hV hW Φ
  omega
/-- **First Wahl regime ($2 \le g \le 9$, universal non-surjectivity)**: when `2 ≤ g ≤ 9`, no
`k`-linear map `Φ : (⋀[k]^2 V) →ₗ[k] W` with `finrank V = g` and `finrank W = 5 * g - 5` is
surjective. -/
theorem not_surjective_of_wahlGaussianIndex_regime {k V W : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {g : ℕ} (hg2 : 2 ≤ g) (hg9 : g ≤ 9) (hV : Module.finrank k V = g)
    (hW : Module.finrank k W = 5 * g - 5) (Φ : (⋀[k]^2 V) →ₗ[k] W) :
    ¬ Function.Surjective Φ := by
  intro hsurj
  have hpos := finrank_quotient_pos_of_wahlGaussianIndex_regime hg2 hg9 hV hW Φ
  rw [LinearMap.range_eq_top.mpr hsurj] at hpos
  exact hpos.ne' Module.finrank_zero_of_subsingleton

/-- **Second Wahl regime ($g = 10$, exterior-square dimension $45$)**: if `Module.finrank k V = 10`,
then `Module.finrank k (⋀[k]^2 V) = 45`. -/
theorem finrank_exteriorSquare_eq_forty_five {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (hV : Module.finrank k V = 10) :
    Module.finrank k (⋀[k]^2 V) = 45 := by
  rw [finrank_exteriorSquare_eq_choose_two, hV]; decide
/-- **Second Wahl regime ($g = 10$, equidimensional bijectivity criterion)**: when
`Module.finrank k V = 10` and `Module.finrank k W = 45` (`= 5 * 10 - 5`), a `k`-linear map
`Φ : (⋀[k]^2 V) →ₗ[k] W` is surjective if and only if it is injective. -/
theorem surjective_iff_injective_of_finrank_ten {k V W : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (hV : Module.finrank k V = 10) (hW : Module.finrank k W = 45)
    (Φ : (⋀[k]^2 V) →ₗ[k] W) :
    Function.Surjective Φ ↔ Function.Injective Φ := by
  have hex : Module.finrank k (⋀[k]^2 V) = Module.finrank k W :=
    (finrank_exteriorSquare_eq_forty_five hV).trans hW.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hex).symm

/-- **Third Wahl regime ($g \ge 11$, exact kernel dimension formula)**: when `11 ≤ g`,
`Module.finrank k V = g`, and `Module.finrank k W = 5 * g - 5`,
$\dim_k(\ker \Phi) = \dim_k(W / \mathrm{im}\,\Phi) + (g - 10)(g - 1) / 2$. -/
theorem finrank_ker_eq_add_of_eleven_le {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W] {g : ℕ}
    (hg : 11 ≤ g) (hV : Module.finrank k V = g) (hW : Module.finrank k W = 5 * g - 5)
    (Φ : (⋀[k]^2 V) →ₗ[k] W) :
    Module.finrank k (LinearMap.ker Φ) =
      Module.finrank k (W ⧸ LinearMap.range Φ) + (g - 10) * (g - 1) / 2 := by
  have hrn := finrank_quotient_sub_finrank_ker_eq_wahlGaussianIndex (by omega : 1 ≤ g) hV hW Φ
  have hfac := two_mul_wahlGaussianIndex (by omega : 1 ≤ g)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, g = m + 10 := Nat.exists_eq_add_of_le' (by omega : 10 ≤ g)
  have hdiv : (m + 10 - 10) * (m + 10 - 1) / 2 * 2 = m * (m + 9) := by
    rw [Nat.add_sub_cancel]
    have hsub : m + 10 - 1 = m + 9 := by omega
    rw [hsub]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hmul : (r + r) * (r + r + 9) = 2 * (r * (2 * r + 9)) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
      ring
    · have hmul : (2 * r + 1) * (2 * r + 1 + 9) = 2 * ((2 * r + 1) * (r + 5)) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
      ring
  have hdivZ : (((m + 10 - 10) * (m + 10 - 1) / 2 : ℕ) : ℤ) * 2 = (m : ℤ) * ((m : ℤ) + 9) := by
    exact_mod_cast hdiv
  have hker2 :
      2 * (Module.finrank k (LinearMap.ker Φ) : ℤ) =
        2 * (Module.finrank k (W ⧸ LinearMap.range Φ) : ℤ) + (m : ℤ) * ((m : ℤ) + 9) := by
    push_cast at hfac
    linarith
  omega
/-- **Third Wahl regime ($g \ge 11$, kernel lower bound)**: when `11 ≤ g`, `Module.finrank k V = g`,
and `Module.finrank k W = 5 * g - 5`, every `Φ : (⋀[k]^2 V) →ₗ[k] W` satisfies
`(g - 10) * (g - 1) / 2 ≤ Module.finrank k (LinearMap.ker Φ)`. -/
theorem le_finrank_ker_of_eleven_le {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W] {g : ℕ}
    (hg : 11 ≤ g) (hV : Module.finrank k V = g) (hW : Module.finrank k W = 5 * g - 5)
    (Φ : (⋀[k]^2 V) →ₗ[k] W) :
    (g - 10) * (g - 1) / 2 ≤ Module.finrank k (LinearMap.ker Φ) := by
  rw [finrank_ker_eq_add_of_eleven_le hg hV hW Φ]; omega
/-- **Third Wahl regime ($g \ge 11$, nontrivial kernel)**: when `11 ≤ g`, `Module.finrank k V = g`,
and `Module.finrank k W = 5 * g - 5`, `0 < Module.finrank k (LinearMap.ker Φ)`. -/
theorem finrank_ker_pos_of_eleven_le {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W] {g : ℕ}
    (hg : 11 ≤ g) (hV : Module.finrank k V = g) (hW : Module.finrank k W = 5 * g - 5)
    (Φ : (⋀[k]^2 V) →ₗ[k] W) :
    0 < Module.finrank k (LinearMap.ker Φ) := by
  have hle := le_finrank_ker_of_eleven_le hg hV hW Φ
  have hprod : 10 ≤ (g - 10) * (g - 1) := by
    have h1 : 1 ≤ g - 10 := by omega
    have h2 : 10 ≤ g - 1 := by omega
    nlinarith
  omega
/-- **Ciliberto–Lopez–Miranda genus-$11$ corank-$1$ specialization**: when
`Module.finrank k V = 11`, `Module.finrank k W = 50` (`= 5 * 11 - 5`), and `Φ : (⋀[k]^2 V) →ₗ[k] W`
has corank `1` (`Module.finrank k (W ⧸ LinearMap.range Φ) = 1`), the kernel has exact dimension `6`.
-/
theorem finrank_ker_eq_six_of_finrank_eleven_of_corank_one {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (hV : Module.finrank k V = 11) (hW : Module.finrank k W = 50)
    (Φ : (⋀[k]^2 V) →ₗ[k] W) (hcorank : Module.finrank k (W ⧸ LinearMap.range Φ) = 1) :
    Module.finrank k (LinearMap.ker Φ) = 6 := by
  rw [finrank_ker_eq_add_of_eleven_le (le_refl 11) hV hW Φ, hcorank]

end WahlGaussianIndex

end AlgebraicGeometry

/-! ### 3. Beauville–Mérindol extension–annihilator correspondence and projective ribbon duality -/

namespace LinearMap

section ExtensionAnnihilatorSemiring

variable {R E W : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid W] [Module R W]

/-- The **extension annihilator** $\mathrm{im}(\Phi)^\perp \subseteq W^\vee$ of an `R`-linear map
`Φ : E →ₗ[R] W`, consisting of all linear functionals `η : Module.Dual R W` vanishing on the image
`LinearMap.range Φ` (`η.comp Φ = 0`), modeling Beauville–Mérindol first-order K3 extension classes.
-/
def extensionAnnihilator (Φ : E →ₗ[R] W) : Submodule R (Module.Dual R W) :=
  (LinearMap.range Φ).dualAnnihilator

/-- Definitional unfolding of `Φ.extensionAnnihilator` as
`(LinearMap.range Φ).dualAnnihilator`. -/
theorem extensionAnnihilator_def (Φ : E →ₗ[R] W) :
    Φ.extensionAnnihilator = (LinearMap.range Φ).dualAnnihilator := rfl

/-- A dual functional `η : Module.Dual R W` lies in `Φ.extensionAnnihilator` if and only if
`η.comp Φ = 0`. -/
@[simp, grind =]
theorem mem_extensionAnnihilator_iff (Φ : E →ₗ[R] W) (η : Module.Dual R W) :
    η ∈ Φ.extensionAnnihilator ↔ η.comp Φ = 0 := by
  rw [extensionAnnihilator_def, Submodule.mem_dualAnnihilator, LinearMap.ext_iff]
  simp [LinearMap.mem_range]

/-- `Φ.extensionAnnihilator` coincides with the kernel of the dual transpose map `Φ.dualMap`. -/
theorem extensionAnnihilator_eq_ker_dualMap (Φ : E →ₗ[R] W) :
    Φ.extensionAnnihilator = LinearMap.ker Φ.dualMap :=
  (LinearMap.ker_dualMap_eq_dualAnnihilator_range Φ).symm

/-- The extension annihilator of the zero `R`-linear map is the full dual module `⊤`. -/
@[simp, grind =]
theorem extensionAnnihilator_zero : (0 : E →ₗ[R] W).extensionAnnihilator = ⊤ := by
  rw [extensionAnnihilator_def, LinearMap.range_zero, Submodule.dualAnnihilator_bot]

/-- Whenever `Φ` is surjective, `Φ.extensionAnnihilator = ⊥`. -/
theorem extensionAnnihilator_eq_bot_of_surjective {Φ : E →ₗ[R] W} (hΦ : Function.Surjective Φ) :
    Φ.extensionAnnihilator = ⊥ := by
  rw [extensionAnnihilator_def, LinearMap.range_eq_top.mpr hΦ, Submodule.dualAnnihilator_top]

end ExtensionAnnihilatorSemiring

section ExtensionAnnihilatorRing

variable {R E W : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup W] [Module R W]

/-- **Beauville–Mérindol cokernel-dual isomorphism**: pullback along the quotient projection
`W →ₗ[R] W ⧸ LinearMap.range Φ` defines a canonical `R`-linear equivalence
`Module.Dual R (W ⧸ LinearMap.range Φ) ≃ₗ[R] Φ.extensionAnnihilator`. -/
def cokerDualEquivExtensionAnnihilator (Φ : E →ₗ[R] W) :
    Module.Dual R (W ⧸ LinearMap.range Φ) ≃ₗ[R] Φ.extensionAnnihilator :=
  Submodule.dualQuotEquivDualAnnihilator (LinearMap.range Φ)

/-- Definitional unfolding of `Φ.cokerDualEquivExtensionAnnihilator` as
`Submodule.dualQuotEquivDualAnnihilator (LinearMap.range Φ)`. -/
theorem cokerDualEquivExtensionAnnihilator_def (Φ : E →ₗ[R] W) :
    Φ.cokerDualEquivExtensionAnnihilator =
      Submodule.dualQuotEquivDualAnnihilator (LinearMap.range Φ) := rfl

/-- Forward evaluation of `Φ.cokerDualEquivExtensionAnnihilator`: pullback of a cokernel dual
functional `φ` evaluates at `w : W` as `φ (Submodule.Quotient.mk w)`. -/
@[simp, grind =]
theorem cokerDualEquivExtensionAnnihilator_apply (Φ : E →ₗ[R] W)
    (φ : Module.Dual R (W ⧸ LinearMap.range Φ)) (w : W) :
    (Φ.cokerDualEquivExtensionAnnihilator φ : Module.Dual R W) w =
      φ (Submodule.Quotient.mk w) := rfl

/-- Inverse evaluation of `Φ.cokerDualEquivExtensionAnnihilator`: the induced cokernel functional
on `Submodule.Quotient.mk w` equals `(η : Module.Dual R W) w`. -/
@[simp, grind =]
theorem cokerDualEquivExtensionAnnihilator_symm_apply_mk (Φ : E →ₗ[R] W)
    (η : Φ.extensionAnnihilator) (w : W) :
    Φ.cokerDualEquivExtensionAnnihilator.symm η (Submodule.Quotient.mk w) =
      (η : Module.Dual R W) w := rfl

end ExtensionAnnihilatorRing

section ExtensionAnnihilatorField

variable {k E W : Type*} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup W] [Module k W]

/-- Over a field `k`, `Φ.extensionAnnihilator` is nontrivial if and only if `Φ` is not surjective.
-/
theorem nontrivial_extensionAnnihilator_iff (Φ : E →ₗ[k] W) :
    Nontrivial Φ.extensionAnnihilator ↔ ¬ Function.Surjective Φ := by
  rw [← (cokerDualEquivExtensionAnnihilator Φ).toEquiv.nontrivial_congr,
    Module.nontrivial_dual_iff, Submodule.Quotient.nontrivial_iff, ne_eq, LinearMap.range_eq_top]

/-- Over a field `k`, there exists a nonzero extension functional `η ∈ W^*` satisfying
`η.comp Φ = 0` if and only if `Φ` is not surjective. -/
theorem exists_ne_zero_comp_eq_zero_iff (Φ : E →ₗ[k] W) :
    (∃ η : Module.Dual k W, η ≠ 0 ∧ η.comp Φ = 0) ↔ ¬ Function.Surjective Φ := by
  rw [← nontrivial_extensionAnnihilator_iff]
  refine ⟨?_, fun _ ↦ ?_⟩
  · rintro ⟨η, hne, hcomp⟩
    exact ⟨⟨η, (mem_extensionAnnihilator_iff Φ η).mpr hcomp⟩, 0,
      fun h0 ↦ hne (congrArg Subtype.val h0)⟩
  · obtain ⟨⟨η, hη⟩, hne⟩ := exists_ne (0 : Φ.extensionAnnihilator)
    exact ⟨η, fun h0 ↦ hne (Subtype.ext h0), (mem_extensionAnnihilator_iff Φ η).mp hη⟩

/-- **Projective K3 ribbon existence criterion**: the projectivization
`ℙ k Φ.extensionAnnihilator` is nonempty if and only if `Φ` is not surjective. -/
theorem nonempty_projectivization_extensionAnnihilator_iff (Φ : E →ₗ[k] W) :
    Nonempty (ℙ k Φ.extensionAnnihilator) ↔ ¬ Function.Surjective Φ := by
  rw [← nontrivial_extensionAnnihilator_iff]
  exact ⟨fun ⟨p⟩ ↦ ⟨⟨p.rep, 0, p.rep_ne_zero⟩⟩, fun _ ↦ inferInstance⟩

/-- Over a field `k`, the `k`-dimension of `Φ.extensionAnnihilator` equals the cokernel dimension
`Module.finrank k (W ⧸ LinearMap.range Φ)`. -/
theorem finrank_extensionAnnihilator (Φ : E →ₗ[k] W) :
    Module.finrank k Φ.extensionAnnihilator = Module.finrank k (W ⧸ LinearMap.range Φ) := by
  rw [← (cokerDualEquivExtensionAnnihilator Φ).finrank_eq, Subspace.dual_finrank_eq]

private lemma nonempty_unique_projectivization_iff_finrank_eq_one {U : Type*} [AddCommGroup U]
    [Module k U] [FiniteDimensional k U] :
    Nonempty (Unique (ℙ k U)) ↔ Module.finrank k U = 1 := by
  constructor
  · rintro ⟨hU⟩
    have hpos : 0 < Module.finrank k U :=
      Module.finrank_pos_iff.mpr ⟨⟨(default : ℙ k U).rep, 0, (default : ℙ k U).rep_ne_zero⟩⟩
    by_contra hne1
    have hge2 : 2 ≤ Module.finrank k U := by omega
    let b := Module.Free.chooseBasis k U
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex k U) = Module.finrank k U :=
      (Module.finrank_eq_card_basis b).symm
    have hnt_idx : Nontrivial (Module.Free.ChooseBasisIndex k U) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i, j, hij⟩ := exists_pair_ne (Module.Free.ChooseBasisIndex k U)
    have hbi : b i ≠ 0 := b.ne_zero i
    have hbj : b j ≠ 0 := b.ne_zero j
    have hcomp : (b ∘ ![i, j] : Fin 2 → U) = ![b i, b j] := by ext x; fin_cases x <;> rfl
    have hind : LinearIndependent k ![b i, b j] :=
      hcomp ▸ b.linearIndependent.comp ![i, j] (by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all)
    have hpne : Projectivization.mk k (b i) hbi ≠ Projectivization.mk k (b j) hbj :=
      (Projectivization.independent_pair_iff_ne _ _).mp
        ((Projectivization.independent_mk_iff_LinearIndependent hbi hbj).mpr hind)
    exact hpne (Subsingleton.elim _ _)
  · intro h1
    have : Nontrivial U := Module.nontrivial_of_finrank_eq_succ h1
    obtain ⟨p₀⟩ := (inferInstance : Nonempty (ℙ k U))
    refine ⟨{ default := p₀, uniq := fun p ↦ ?_ }⟩
    apply Projectivization.submodule_injective
    rw [Submodule.eq_top_of_finrank_eq (p.finrank_submodule.trans h1.symm),
      Submodule.eq_top_of_finrank_eq (p₀.finrank_submodule.trans h1.symm)]

/-- **Beauville–Mérindol unique projective K3 ribbon criterion**: for finite-dimensional `W`, the
projective space `ℙ k Φ.extensionAnnihilator` consists of a unique point if and only if `Φ` has
corank `1` (`Module.finrank k (W ⧸ LinearMap.range Φ) = 1`). -/
theorem nonempty_unique_projectivization_extensionAnnihilator_iff [FiniteDimensional k W]
    (Φ : E →ₗ[k] W) :
    Nonempty (Unique (ℙ k Φ.extensionAnnihilator)) ↔
      Module.finrank k (W ⧸ LinearMap.range Φ) = 1 := by
  have : FiniteDimensional k Φ.extensionAnnihilator :=
    LinearEquiv.finiteDimensional (cokerDualEquivExtensionAnnihilator Φ)
  rw [nonempty_unique_projectivization_iff_finrank_eq_one, finrank_extensionAnnihilator]

end ExtensionAnnihilatorField

section ExtensionAnnihilatorWitnesses

/-- Surjective `[Nontrivial]` witness over `ℚ`: for `LinearMap.id` on `ℚ × ℚ`, the map is
surjective and its projective ribbon space `ℙ ℚ id.extensionAnnihilator` is empty. -/
theorem surjective_and_isEmpty_projectivization_id_rat :
    Function.Surjective (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) ∧
      IsEmpty (ℙ ℚ (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)).extensionAnnihilator) := by
  refine ⟨Function.surjective_id, ⟨fun p ↦ ?_⟩⟩
  exact (nonempty_projectivization_extensionAnnihilator_iff
    (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ))).mp ⟨p⟩ Function.surjective_id

/-- Corank-`1` `[Nontrivial]` witness over `ℚ`: the first-factor inclusion
`LinearMap.inl ℚ ℚ ℚ : ℚ →ₗ[ℚ] ℚ × ℚ` has cokernel dimension `1` and a unique projective ribbon
point `Nonempty (Unique (ℙ ℚ (LinearMap.inl ℚ ℚ ℚ).extensionAnnihilator))`. -/
theorem corank_one_and_unique_projectivization_inl_rat :
    Module.finrank ℚ ((ℚ × ℚ) ⧸ LinearMap.range (LinearMap.inl ℚ ℚ ℚ)) = 1 ∧
      Nonempty (Unique (ℙ ℚ (LinearMap.inl ℚ ℚ ℚ).extensionAnnihilator)) := by
  have hcorank : Module.finrank ℚ ((ℚ × ℚ) ⧸ LinearMap.range (LinearMap.inl ℚ ℚ ℚ)) = 1 := by
    have hcod := Submodule.finrank_quotient_add_finrank (LinearMap.range (LinearMap.inl ℚ ℚ ℚ))
    have hran : Module.finrank ℚ (LinearMap.range (LinearMap.inl ℚ ℚ ℚ)) = 1 := by
      rw [LinearMap.finrank_range_of_inj (LinearMap.inl_injective (R := ℚ) (M := ℚ) (M₂ := ℚ)),
        Module.finrank_self]
    have hprod : Module.finrank ℚ (ℚ × ℚ) = 2 := by simp
    omega
  exact ⟨hcorank,
    (nonempty_unique_projectivization_extensionAnnihilator_iff (LinearMap.inl ℚ ℚ ℚ)).mpr hcorank⟩

/-- Corank-`2` `[Nontrivial]` witness over `ℚ`: the zero map `0 : ℚ →ₗ[ℚ] ℚ × ℚ` has cokernel
dimension `2` and a genuinely nontrivial projective ribbon space
`Nontrivial (ℙ ℚ (0 : ℚ →ₗ[ℚ] ℚ × ℚ).extensionAnnihilator)` (`ℙ¹(ℚ)`). -/
theorem corank_two_and_nontrivial_projectivization_zero_rat :
    Module.finrank ℚ ((ℚ × ℚ) ⧸ LinearMap.range (0 : ℚ →ₗ[ℚ] ℚ × ℚ)) = 2 ∧
      Nontrivial (ℙ ℚ (0 : ℚ →ₗ[ℚ] (ℚ × ℚ)).extensionAnnihilator) := by
  have hcorank : Module.finrank ℚ ((ℚ × ℚ) ⧸ LinearMap.range (0 : ℚ →ₗ[ℚ] ℚ × ℚ)) = 2 := by
    have hcod := Submodule.finrank_quotient_add_finrank (LinearMap.range (0 : ℚ →ₗ[ℚ] ℚ × ℚ))
    have hran : Module.finrank ℚ (LinearMap.range (0 : ℚ →ₗ[ℚ] ℚ × ℚ)) = 0 := by simp
    have hprod : Module.finrank ℚ (ℚ × ℚ) = 2 := by simp
    omega
  refine ⟨hcorank, ?_⟩
  let η₁ : Module.Dual ℚ (ℚ × ℚ) := LinearMap.fst ℚ ℚ ℚ
  let η₂ : Module.Dual ℚ (ℚ × ℚ) := LinearMap.snd ℚ ℚ ℚ
  let v₁ : (0 : ℚ →ₗ[ℚ] (ℚ × ℚ)).extensionAnnihilator := ⟨η₁, by simp⟩
  let v₂ : (0 : ℚ →ₗ[ℚ] (ℚ × ℚ)).extensionAnnihilator := ⟨η₂, by simp⟩
  have hv₁ : v₁ ≠ 0 := fun h ↦ by
    have hval : v₁.1 (1, 0) = 0 := by rw [h]; rfl
    norm_num [v₁, η₁] at hval
  have hv₂ : v₂ ≠ 0 := fun h ↦ by
    have hval : v₂.1 (0, 1) = 0 := by rw [h]; rfl
    norm_num [v₂, η₂] at hval
  refine ⟨Projectivization.mk ℚ v₁ hv₁, Projectivization.mk ℚ v₂ hv₂, fun heq ↦ ?_⟩
  rw [Projectivization.mk_eq_mk_iff'] at heq
  obtain ⟨a, ha⟩ := heq
  have h10 := congrArg (fun u : (0 : ℚ →ₗ[ℚ] (ℚ × ℚ)).extensionAnnihilator ↦ u.1 (1, 0)) ha
  simp [v₁, v₂, η₁, η₂] at h10

end ExtensionAnnihilatorWitnesses

end LinearMap

/-! ### 4. Mukai's rigid/spherical bundle Diophantine classification and low-genus Fano excess -/

namespace AlgebraicGeometry

section CollinearMukaiBundles

variable {L : Type*} [AddCommGroup L]

/-- **Collinear Mukai quadratic norm formula**: for any bilinear form `B : LinearMap.BilinForm ℤ L`,
genus `g : ℤ`, polarization class `h : L` with `B h h = 2 * g - 2`, and `r, m, s : ℤ`,
$\langle (r, m h, s), (r, m h, s) \rangle_{\mathrm{Muk}, B} = -2\bigl(r s - m^2 (g - 1)\bigr)$.
-/
theorem mukaiQuadNorm_collinear (B : LinearMap.BilinForm ℤ L) {g : ℤ} {h : L}
    (hh : B h h = 2 * g - 2) (r m s : ℤ) :
    mukaiQuadNorm B (r, m • h, s) = -2 * (r * s - m ^ 2 * (g - 1)) := by
  rw [mukaiQuadNorm_apply]
  simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, hh]
  ring
/-- **Mukai's Diophantine classification of collinear rigid `(-2)` bundles**: under
`B h h = 2 * g - 2`, the collinear Mukai vector `(r, m • h, s)` satisfies `IsRigidMukaiVector B`
($\langle v, v \rangle_{\mathrm{Muk}, B} = -2$, i.e. $\chi(E, E) = 2$) if and only if
$r s - m^2 (g - 1) = 1$. -/
theorem isRigidMukaiVector_collinear_iff (B : LinearMap.BilinForm ℤ L) {g : ℤ} {h : L}
    (hh : B h h = 2 * g - 2) (r m s : ℤ) :
    IsRigidMukaiVector B (r, m • h, s) ↔ r * s - m ^ 2 * (g - 1) = 1 := by
  rw [isRigidMukaiVector_iff, mukaiQuadNorm_collinear B hh r m s]; omega
/-- Companion Diophantine characterization for `+2`-spherical Mukai vectors (`mukaiQuadNorm = 2`):
under `B h h = 2 * g - 2`, `IsSphericalMukaiVector B (r, m • h, s) ↔ m ^ 2 * (g - 1) - r * s = 1`.
-/
theorem isSphericalMukaiVector_collinear_iff (B : LinearMap.BilinForm ℤ L) {g : ℤ} {h : L}
    (hh : B h h = 2 * g - 2) (r m s : ℤ) :
    IsSphericalMukaiVector B (r, m • h, s) ↔ m ^ 2 * (g - 1) - r * s = 1 := by
  rw [isSphericalMukaiVector_iff, mukaiQuadNorm_collinear B hh r m s]; omega
/-- **Bézout coprimality of rank, Euler constant, and slope numerator**: whenever `(r, m • h, s)` is
a rigid `(-2)` Mukai vector under `B h h = 2 * g - 2`, both `(r, m)` and `(s, m)` are coprime in
`ℤ`. -/
theorem isCoprime_of_isRigidMukaiVector_collinear {B : LinearMap.BilinForm ℤ L} {g : ℤ} {h : L}
    (hh : B h h = 2 * g - 2) {r m s : ℤ} (hv : IsRigidMukaiVector B (r, m • h, s)) :
    IsCoprime r m ∧ IsCoprime s m := by
  have hdioph := (isRigidMukaiVector_collinear_iff B hh r m s).mp hv
  exact ⟨⟨s, -m * (g - 1), by linear_combination hdioph⟩,
    ⟨r, -m * (g - 1), by linear_combination hdioph⟩⟩

/-- Whenever `(r, m • h, s)` is a rigid `(-2)` Mukai vector under `B h h = 2 * g - 2`, either
`IsCoprime r (g - 1)` holds (in fact unconditionally) or `m = 0`. -/
theorem isCoprime_sub_one_or_eq_zero_of_isRigidMukaiVector_collinear
    {B : LinearMap.BilinForm ℤ L} {g : ℤ} {h : L} (hh : B h h = 2 * g - 2) {r m s : ℤ}
    (hv : IsRigidMukaiVector B (r, m • h, s)) :
    IsCoprime r (g - 1) ∨ m = 0 := by
  have hdioph := (isRigidMukaiVector_collinear_iff B hh r m s).mp hv
  exact Or.inl ⟨s, -(m ^ 2), by linear_combination hdioph⟩

/-- **Mukai–Riemann–Roch Euler pairing against the structure sheaf $v(\mathcal{O}_X) = (1, 0, 1)$**:
`mukaiEulerPairing B (1, 0, 1) (r, m • h, s) = r + s`. -/
@[grind =]
theorem mukaiEulerPairing_structureSheaf_collinear (B : LinearMap.BilinForm ℤ L) (h : L)
    (r m s : ℤ) :
    mukaiEulerPairing B (1, 0, 1) (r, m • h, s) = r + s := by
  rw [mukaiEulerPairing_apply]
  simp only [map_zero, LinearMap.zero_apply]
  ring
/-- Negative Mukai bilinear pairing form of the Euler characteristic against `(1, 0, 1)`:
`-mukaiBilinForm B (1, 0, 1) (r, m • h, s) = r + s`. -/
theorem neg_mukaiBilinForm_structureSheaf_collinear (B : LinearMap.BilinForm ℤ L) (h : L)
    (r m s : ℤ) :
    -mukaiBilinForm B (1, 0, 1) (r, m • h, s) = r + s := by
  rw [← mukaiEulerPairing_def, mukaiEulerPairing_structureSheaf_collinear]

/-- **Primitive determinant case ($m = 1$)**: under `B h h = 2 * g - 2`, `(r, h, s)` is a rigid
`(-2)` Mukai vector if and only if $r s = g$. -/
theorem isRigidMukaiVector_primitive_iff (B : LinearMap.BilinForm ℤ L) {g : ℤ} {h : L}
    (hh : B h h = 2 * g - 2) (r s : ℤ) :
    IsRigidMukaiVector B (r, h, s) ↔ r * s = g := by
  have h1 := isRigidMukaiVector_collinear_iff B hh r 1 s
  rw [one_smul] at h1
  rw [h1]; omega
/-- Euler pairing against `(1, 0, 1)` for primitive-determinant vectors `(r, h, s)` (`m = 1`). -/
theorem mukaiEulerPairing_structureSheaf_primitive (B : LinearMap.BilinForm ℤ L) (h : L)
    (r s : ℤ) :
    mukaiEulerPairing B (1, 0, 1) (r, h, s) = r + s := by
  simpa only [one_smul] using mukaiEulerPairing_structureSheaf_collinear B h r 1 s

/-- **Polarization line-bundle model `(1, h, g)`**: for every `g : ℤ` and `B h h = 2 * g - 2`,
`(1, h, g)` is a rigid `(-2)` Mukai vector with Euler characteristic `g + 1`. -/
theorem isRigidMukaiVector_lineBundle_model (B : LinearMap.BilinForm ℤ L) {g : ℤ} {h : L}
    (hh : B h h = 2 * g - 2) :
    IsRigidMukaiVector B (1, h, g) ∧ mukaiEulerPairing B (1, 0, 1) (1, h, g) = g + 1 := by
  refine ⟨(isRigidMukaiVector_primitive_iff B hh 1 g).mpr (one_mul g), ?_⟩
  rw [mukaiEulerPairing_structureSheaf_primitive, add_comm]

/-- **Mukai's genus-$6$ $\mathrm{Gr}(2, 5)$ bundle `(2, h, 3)`**: under `B h h = 10` (`g = 6`),
`(2, h, 3)` is a rigid `(-2)` Mukai vector with Euler rank `5`. -/
theorem isRigidMukaiVector_mukaiGenusSix (B : LinearMap.BilinForm ℤ L) {h : L} (hh : B h h = 10) :
    IsRigidMukaiVector B (2, h, 3) ∧ mukaiEulerPairing B (1, 0, 1) (2, h, 3) = 5 := by
  have hh6 : B h h = 2 * 6 - 2 := by omega
  refine ⟨(isRigidMukaiVector_primitive_iff B hh6 2 3).mpr (by decide), ?_⟩
  rw [mukaiEulerPairing_structureSheaf_primitive]; decide
/-- **Mukai's genus-$7$ $\mathrm{OG}(5, 10)$ spinor bundle `(5, 2 • h, 5)`**: under `B h h = 12`
(`g = 7`), `(5, 2 • h, 5)` is a rigid `(-2)` Mukai vector with Euler rank `10`. -/
theorem isRigidMukaiVector_mukaiGenusSeven (B : LinearMap.BilinForm ℤ L) {h : L}
    (hh : B h h = 12) :
    IsRigidMukaiVector B (5, (2 : ℤ) • h, 5) ∧
      mukaiEulerPairing B (1, 0, 1) (5, (2 : ℤ) • h, 5) = 10 := by
  have hh7 : B h h = 2 * 7 - 2 := by omega
  refine ⟨(isRigidMukaiVector_collinear_iff B hh7 5 2 5).mpr (by decide), ?_⟩
  rw [mukaiEulerPairing_structureSheaf_collinear]; decide
/-- **Mukai's genus-$8$ $\mathrm{Gr}(2, 6)$ bundle `(2, h, 4)`**: under `B h h = 14` (`g = 8`),
`(2, h, 4)` is a rigid `(-2)` Mukai vector with Euler rank `6`. -/
theorem isRigidMukaiVector_mukaiGenusEight (B : LinearMap.BilinForm ℤ L) {h : L}
    (hh : B h h = 14) :
    IsRigidMukaiVector B (2, h, 4) ∧ mukaiEulerPairing B (1, 0, 1) (2, h, 4) = 6 := by
  have hh8 : B h h = 2 * 8 - 2 := by omega
  refine ⟨(isRigidMukaiVector_primitive_iff B hh8 2 4).mpr (by decide), ?_⟩
  rw [mukaiEulerPairing_structureSheaf_primitive]; decide
/-- **Mukai's genus-$9$ $\mathrm{LG}(3, 6)$ symplectic bundle `(3, h, 3)`**: under `B h h = 16`
(`g = 9`), `(3, h, 3)` is a rigid `(-2)` Mukai vector with Euler rank `6`. -/
theorem isRigidMukaiVector_mukaiGenusNine (B : LinearMap.BilinForm ℤ L) {h : L} (hh : B h h = 16) :
    IsRigidMukaiVector B (3, h, 3) ∧ mukaiEulerPairing B (1, 0, 1) (3, h, 3) = 6 := by
  have hh9 : B h h = 2 * 9 - 2 := by omega
  refine ⟨(isRigidMukaiVector_primitive_iff B hh9 3 3).mpr (by decide), ?_⟩
  rw [mukaiEulerPairing_structureSheaf_primitive]; decide
/-- **Mukai's genus-$10$ $G_2 / P$ homogeneous bundle `(2, h, 5)`**: under `B h h = 18` (`g = 10`),
`(2, h, 5)` is a rigid `(-2)` Mukai vector with Euler rank `7`. -/
theorem isRigidMukaiVector_mukaiGenusTen (B : LinearMap.BilinForm ℤ L) {h : L} (hh : B h h = 18) :
    IsRigidMukaiVector B (2, h, 5) ∧ mukaiEulerPairing B (1, 0, 1) (2, h, 5) = 7 := by
  have hh10 : B h h = 2 * 10 - 2 := by omega
  refine ⟨(isRigidMukaiVector_primitive_iff B hh10 2 5).mpr (by decide), ?_⟩
  rw [mukaiEulerPairing_structureSheaf_primitive]; decide

end CollinearMukaiBundles

section HomogeneousFanoExcess

/-- The **Mukai homogeneous Fano K3 section moduli dimension**
$(g + 1)(M - 2) - A \in \mathbb{Z}$ of codimension-$(M - 2)$ linear sections of an $M$-dimensional
index-$(M - 2)$ homogeneous Fano variety in $\mathbb{P}^{g + M - 2}$ modulo an automorphism group
of dimension $A$ (comparing $\dim \mathrm{Gr}(M - 2, g + M - 1) - A$). -/
def mukaiFanoK3Dim (g M A : ℤ) : ℤ := (g + 1) * (M - 2) - A

/-- Definitional unfolding of `mukaiFanoK3Dim g M A` as `(g + 1) * (M - 2) - A`. -/
theorem mukaiFanoK3Dim_def (g M A : ℤ) : mukaiFanoK3Dim g M A = (g + 1) * (M - 2) - A := rfl

/-- The **Mukai homogeneous Fano curve section moduli dimension**
$g(M - 1) - A \in \mathbb{Z}$ of codimension-$(M - 1)$ curve linear sections in
$\mathbb{P}^{g + M - 2}$ modulo an automorphism group of dimension $A$
(comparing $\dim \mathrm{Gr}(M - 1, g + M - 1) - A$). -/
def mukaiFanoCurveDim (g M A : ℤ) : ℤ := g * (M - 1) - A

/-- Definitional unfolding of `mukaiFanoCurveDim g M A` as `g * (M - 1) - A`. -/
theorem mukaiFanoCurveDim_def (g M A : ℤ) : mukaiFanoCurveDim g M A = g * (M - 1) - A := rfl
/-- **Mukai's homogeneous Fano linear-section excess identity**: whenever `(g, M, A)` satisfies the
K3 moduli balance `mukaiFanoK3Dim g M A = polarizedK3ModuliDim` (`= 19`), the curve linear-section
moduli deficit in $\mathcal{M}_g$ equals `(M - 2) - expectedK3FiberDim g`. -/
theorem deligneMumfordDim_sub_mukaiFanoCurveDim {g M A : ℤ}
    (hK3 : mukaiFanoK3Dim g M A = polarizedK3ModuliDim) :
    deligneMumfordDim g - mukaiFanoCurveDim g M A = (M - 2) - expectedK3FiberDim g := by
  rw [mukaiFanoK3Dim_def, polarizedK3ModuliDim_def] at hK3
  rw [deligneMumfordDim_def, mukaiFanoCurveDim_def, expectedK3FiberDim_def]
  linear_combination -hK3

/-- **Genus-$7$ $\mathrm{OG}(5, 10)$ Fano model `(g, M, A) = (7, 10, 45)`**: satisfies the
`19`-moduli K3 balance and has curve moduli deficit `0`
(`mukaiFanoCurveDim 7 10 45 = 18 = deligneMumfordDim 7`). -/
theorem mukaiFanoDeficit_genusSeven :
    mukaiFanoK3Dim 7 10 45 = polarizedK3ModuliDim ∧
      deligneMumfordDim 7 - mukaiFanoCurveDim 7 10 45 = 0 := by
  have hK3 : mukaiFanoK3Dim 7 10 45 = polarizedK3ModuliDim := by
    rw [mukaiFanoK3Dim_def, polarizedK3ModuliDim_def]; decide
  refine ⟨hK3, ?_⟩
  rw [deligneMumfordDim_sub_mukaiFanoCurveDim hK3, expectedK3FiberDim_def]; decide
/-- **Genus-$8$ $\mathrm{Gr}(2, 6)$ Fano model `(g, M, A) = (8, 8, 35)`**: satisfies the `19`-moduli
K3 balance and has curve moduli deficit `0`
(`mukaiFanoCurveDim 8 8 35 = 21 = deligneMumfordDim 8`). -/
theorem mukaiFanoDeficit_genusEight :
    mukaiFanoK3Dim 8 8 35 = polarizedK3ModuliDim ∧
      deligneMumfordDim 8 - mukaiFanoCurveDim 8 8 35 = 0 := by
  have hK3 : mukaiFanoK3Dim 8 8 35 = polarizedK3ModuliDim := by
    rw [mukaiFanoK3Dim_def, polarizedK3ModuliDim_def]; decide
  refine ⟨hK3, ?_⟩
  rw [deligneMumfordDim_sub_mukaiFanoCurveDim hK3, expectedK3FiberDim_def]; decide
/-- **Genus-$9$ $\mathrm{LG}(3, 6)$ Fano model `(g, M, A) = (9, 6, 21)`**: satisfies the `19`-moduli
K3 balance and has curve moduli deficit `0`
(`mukaiFanoCurveDim 9 6 21 = 24 = deligneMumfordDim 9`). -/
theorem mukaiFanoDeficit_genusNine :
    mukaiFanoK3Dim 9 6 21 = polarizedK3ModuliDim ∧
      deligneMumfordDim 9 - mukaiFanoCurveDim 9 6 21 = 0 := by
  have hK3 : mukaiFanoK3Dim 9 6 21 = polarizedK3ModuliDim := by
    rw [mukaiFanoK3Dim_def, polarizedK3ModuliDim_def]; decide
  refine ⟨hK3, ?_⟩
  rw [deligneMumfordDim_sub_mukaiFanoCurveDim hK3, expectedK3FiberDim_def]; decide
/-- **Mori–Mukai genus-$10$ $G_2 / P$ divisor excess `(g, M, A) = (10, 5, 14)`**: satisfies the
`19`-moduli K3 balance (`11 * 3 - 14 = 19`), whereas `mukaiFanoCurveDim 10 5 14 = 26` against
`deligneMumfordDim 10 = 27`, yielding exact divisor deficit `1` in $\mathcal{M}_{10}$ despite
`expectedK3FiberDim 10 = 2 > 0`. -/
theorem mukaiFanoDeficit_genusTen_moriMukai :
    mukaiFanoK3Dim 10 5 14 = polarizedK3ModuliDim ∧
      mukaiFanoCurveDim 10 5 14 = 26 ∧
      deligneMumfordDim 10 = 27 ∧
      deligneMumfordDim 10 - mukaiFanoCurveDim 10 5 14 = 1 := by
  have hK3 : mukaiFanoK3Dim 10 5 14 = polarizedK3ModuliDim := by
    rw [mukaiFanoK3Dim_def, polarizedK3ModuliDim_def]; decide
  refine ⟨hK3, by rw [mukaiFanoCurveDim_def]; decide, by rw [deligneMumfordDim_def]; decide, ?_⟩
  rw [deligneMumfordDim_sub_mukaiFanoCurveDim hK3, expectedK3FiberDim_def]; decide

end HomogeneousFanoExcess

end AlgebraicGeometry
