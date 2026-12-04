module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Normalized Local Matrix-Coefficient Periods and Restricted Pure Tensor Stabilization

This module establishes the local and restricted-tensor foundations of the refined Gross-Prasad
and Ichino-Ikeda period formalism (Ichino-Ikeda, *Geom. Funct. Anal.* 19, 2010, Section 1, and
N. Harris, *Int. Math. Res. Not.* 2014, Section 2.5).

Over an arbitrary place index type `Place` and local representation spaces `E : Place → Type v`,
we package raw local periods $I_v : E_v \to \mathbb{C}$, unramified local Euler factor ratios
$\mathcal{L}_v^\sharp \in \mathbb{C}$, and spherical reference vectors $x_{v,0} \in E_v$ into
`PlacePeriodFamily`, define the normalized local period
$$\alpha_v^\sharp(x_v) = (\mathcal{L}_v^\sharp)^{-1} \cdot I_v(x_v),$$
and prove that for every restricted pure tensor $x = \bigotimes'_v x_v$ unramified outside a
finite set $S_0$, the global Euler product $\prod'_v \alpha_v^\sharp(x_v)$ stabilizes on finite
supersets of $S_0$ and converges unconditionally in $\mathbb{C}$.

## Main declarations

* `PlacePeriodFamily`, `PlacePeriodFamily.ofSesquilinear`, `PlacePeriodFamily.alphaSharp`:
  place-indexed local period bundles and normalized local matrix-coefficient periods.
* `PlacePeriodFamily.alphaSharp_spherical_eq_one`, `PlacePeriodFamily.alphaSharp_smul`,
  `PlacePeriodFamily.alphaSharp_re_nonneg`, `PlacePeriodFamily.alphaSharp_re_pos_iff`:
  spherical calibration, quadratic scaling, and real positivity inheritance.
* `PlacePeriodFamily.RestrictedTensor`, `PlacePeriodFamily.nonSphericalFinset`,
  `PlacePeriodFamily.sphericalTensor`, `PlacePeriodFamily.singlePlaceUpdate`,
  `PlacePeriodFamily.finsetOverrideTensor`: almost-everywhere spherical pure tensors and their
  canonical finite non-spherical locus.
* `PlacePeriodFamily.prod_alphaSharp_eq_of_subset`,
  `PlacePeriodFamily.hasProd_alphaSharp_of_unramified_outside`,
  `PlacePeriodFamily.globalNormalizedPeriod_eq_prod_of_unramified_outside`: exact finite-superset
  stabilization and unconditional `HasProd` convergence of $\prod'_v \alpha_v^\sharp(x_v)$.
* `dyadicPlaceFamily`, `triadicPlaceFamily`, `uncalibratedPlaceFamily`, and
  `not_multipliable_alphaSharp_without_calibration`: concrete infinite-place witnesses over
  $\mathbb{N}$ and sharpness of almost-everywhere spherical calibration.
-/

@[expose] public section

namespace UnitaryShimura.FactorizableBesselSquare.NormalizedPeriod

open Filter Finset
open scoped Topology

universe u v

/-! ### Local place systems and normalized matrix-coefficient periods -/

/-- A place-indexed local period bundle over local representation spaces `E : Place → Type v`,
assigning to each place `v : Place` a raw local diagonal period `rawPeriod v : E v → ℂ`, an
unramified local Euler factor ratio `eulerFactorRatio v : ℂ` ($\mathcal{L}_v^\sharp$), and a
distinguished local spherical reference vector `sphericalVec v : E v` ($x_{v,0}$). -/
structure PlacePeriodFamily (Place : Type u) (E : Place → Type v) where
  /-- Raw local matrix-coefficient period $I_v : E_v \to \mathbb{C}$. -/
  rawPeriod : ∀ v : Place, E v → ℂ
  /-- Local unramified $L$-factor ratio $\mathcal{L}_v^\sharp \in \mathbb{C}$. -/
  eulerFactorRatio : Place → ℂ
  /-- Distinguished local spherical reference vector $x_{v,0} \in E_v$. -/
  sphericalVec : ∀ v : Place, E v

namespace PlacePeriodFamily

section LocalTheory

variable {Place : Type u} {E : Place → Type v}

/-- Extensionality for `PlacePeriodFamily`. -/
@[ext]
theorem ext {P Q : PlacePeriodFamily Place E}
    (hraw : ∀ v x, P.rawPeriod v x = Q.rawPeriod v x)
    (heuler : ∀ v, P.eulerFactorRatio v = Q.eulerFactorRatio v)
    (hsph : ∀ v, P.sphericalVec v = Q.sphericalVec v) :
    P = Q := by
  cases P
  cases Q
  simp only [mk.injEq]
  exact ⟨funext fun v ↦ funext (hraw v), funext heuler, funext hsph⟩

/-- Constructs a `PlacePeriodFamily` by restricting a family of binary or sesquilinear local
matrix-coefficient pairings `B v : E v → E v → ℂ` to the diagonal `x ↦ B v x x`. -/
def ofSesquilinear
    (B : ∀ v : Place, E v → E v → ℂ)
    (eulerFactorRatio : Place → ℂ)
    (sphericalVec : ∀ v : Place, E v) :
    PlacePeriodFamily Place E where
  rawPeriod v x := B v x x
  eulerFactorRatio := eulerFactorRatio
  sphericalVec := sphericalVec

/-- Raw local period of `ofSesquilinear` evaluates `B v` on the diagonal. -/
@[simp]
theorem ofSesquilinear_rawPeriod
    (B : ∀ v : Place, E v → E v → ℂ)
    (eulerFactorRatio : Place → ℂ) (sphericalVec : ∀ v : Place, E v)
    (v : Place) (x : E v) :
    (ofSesquilinear B eulerFactorRatio sphericalVec).rawPeriod v x = B v x x :=
  rfl

/-- Local Euler ratio projection of `ofSesquilinear`. -/
@[simp]
theorem ofSesquilinear_eulerFactorRatio
    (B : ∀ v : Place, E v → E v → ℂ)
    (eulerFactorRatio : Place → ℂ) (sphericalVec : ∀ v : Place, E v) (v : Place) :
    (ofSesquilinear B eulerFactorRatio sphericalVec).eulerFactorRatio v = eulerFactorRatio v :=
  rfl

/-- Distinguished spherical vector projection of `ofSesquilinear`. -/
@[simp]
theorem ofSesquilinear_sphericalVec
    (B : ∀ v : Place, E v → E v → ℂ)
    (eulerFactorRatio : Place → ℂ) (sphericalVec : ∀ v : Place, E v) (v : Place) :
    (ofSesquilinear B eulerFactorRatio sphericalVec).sphericalVec v = sphericalVec v :=
  rfl

/-- Any sesquilinear local pairing `B v` that is conjugate-linear in its first argument and
complex-linear in its second argument induces quadratic norm-square scaling on `rawPeriod`. -/
theorem ofSesquilinear_rawPeriod_smul
    (B : ∀ v : Place, E v → E v → ℂ)
    (eulerFactorRatio : Place → ℂ) (sphericalVec : ∀ v : Place, E v)
    (v : Place) [SMul ℂ (E v)] (c : ℂ) (x : E v)
    (hleft : ∀ y : E v, B v (c • x) y = starRingEnd ℂ c * B v x y)
    (hright : B v x (c • x) = c * B v x x) :
    (ofSesquilinear B eulerFactorRatio sphericalVec).rawPeriod v (c • x) =
      (‖c‖ : ℂ) ^ 2 * (ofSesquilinear B eulerFactorRatio sphericalVec).rawPeriod v x := by
  simp only [ofSesquilinear_rawPeriod]
  rw [hleft (c • x), hright, ← mul_assoc, mul_comm (starRingEnd ℂ c) c, Complex.mul_conj']

/-- The normalized local Ichino-Ikeda period
$\alpha_v^\sharp(x_v) = (\mathcal{L}_v^\sharp)^{-1} \cdot I_v(x_v) \in \mathbb{C}$. -/
noncomputable def alphaSharp (P : PlacePeriodFamily Place E) (v : Place) (x : E v) : ℂ :=
  (P.eulerFactorRatio v)⁻¹ * P.rawPeriod v x

/-- Definitional formula for `PlacePeriodFamily.alphaSharp`. -/
theorem alphaSharp_def (P : PlacePeriodFamily Place E) (v : Place) (x : E v) :
    P.alphaSharp v x = (P.eulerFactorRatio v)⁻¹ * P.rawPeriod v x :=
  rfl

/-- Evaluation of `alphaSharp` on an explicit `PlacePeriodFamily.mk` family. -/
@[simp]
theorem alphaSharp_mk
    (rawPeriod : ∀ v : Place, E v → ℂ)
    (eulerFactorRatio : Place → ℂ) (sphericalVec : ∀ v : Place, E v)
    (v : Place) (x : E v) :
    (PlacePeriodFamily.mk rawPeriod eulerFactorRatio sphericalVec).alphaSharp v x =
      (eulerFactorRatio v)⁻¹ * rawPeriod v x :=
  rfl

/-- Division representation $\alpha_v^\sharp(x_v) = I_v(x_v) / \mathcal{L}_v^\sharp$. -/
theorem alphaSharp_eq_div (P : PlacePeriodFamily Place E) (v : Place) (x : E v) :
    P.alphaSharp v x = P.rawPeriod v x / P.eulerFactorRatio v := by
  rw [alphaSharp_def, div_eq_inv_mul]

/-- Clearing the local Euler denominator on the left when $\mathcal{L}_v^\sharp \neq 0$. -/
@[scoped simp]
theorem eulerFactorRatio_mul_alphaSharp
    (P : PlacePeriodFamily Place E) {v : Place}
    (hne : P.eulerFactorRatio v ≠ 0) (x : E v) :
    P.eulerFactorRatio v * P.alphaSharp v x = P.rawPeriod v x := by
  rw [alphaSharp_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Clearing the local Euler denominator on the right when $\mathcal{L}_v^\sharp \neq 0$. -/
@[scoped simp]
theorem alphaSharp_mul_eulerFactorRatio
    (P : PlacePeriodFamily Place E) {v : Place}
    (hne : P.eulerFactorRatio v ≠ 0) (x : E v) :
    P.alphaSharp v x * P.eulerFactorRatio v = P.rawPeriod v x := by
  rw [mul_comm, P.eulerFactorRatio_mul_alphaSharp hne]

/-- Vanishing of the raw local period implies vanishing of `alphaSharp`. -/
@[simp]
theorem alphaSharp_eq_zero_of_rawPeriod_eq_zero
    (P : PlacePeriodFamily Place E) {v : Place} {x : E v}
    (hx : P.rawPeriod v x = 0) :
    P.alphaSharp v x = 0 := by
  rw [alphaSharp_def, hx, mul_zero]

/-- When $\mathcal{L}_v^\sharp \neq 0$, `alphaSharp v x = 0` iff `rawPeriod v x = 0`. -/
theorem alphaSharp_eq_zero_iff
    (P : PlacePeriodFamily Place E) {v : Place}
    (hne : P.eulerFactorRatio v ≠ 0) (x : E v) :
    P.alphaSharp v x = 0 ↔ P.rawPeriod v x = 0 := by
  rw [alphaSharp_def, mul_eq_zero, inv_eq_zero]
  exact or_iff_right hne

/-- When $\mathcal{L}_v^\sharp \neq 0$, `alphaSharp v x ≠ 0` iff `rawPeriod v x ≠ 0`. -/
theorem alphaSharp_ne_zero_iff
    (P : PlacePeriodFamily Place E) {v : Place}
    (hne : P.eulerFactorRatio v ≠ 0) (x : E v) :
    P.alphaSharp v x ≠ 0 ↔ P.rawPeriod v x ≠ 0 :=
  not_congr (P.alphaSharp_eq_zero_iff hne x)

/-- **Unramified Spherical Calibration**: when $I_v(x_{v,0}) = \mathcal{L}_v^\sharp$ and
$\mathcal{L}_v^\sharp \neq 0$, `P.alphaSharp v (P.sphericalVec v) = 1`. -/
theorem alphaSharp_spherical_eq_one
    (P : PlacePeriodFamily Place E) {v : Place}
    (hunr : P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : P.eulerFactorRatio v ≠ 0) :
    P.alphaSharp v (P.sphericalVec v) = 1 := by
  rw [alphaSharp_def, hunr, inv_mul_cancel₀ hne]

/-- Converse calibration equivalence: when $\mathcal{L}_v^\sharp \neq 0$,
`P.alphaSharp v (P.sphericalVec v) = 1` iff $I_v(x_{v,0}) = \mathcal{L}_v^\sharp$. -/
theorem alphaSharp_spherical_eq_one_iff
    (P : PlacePeriodFamily Place E) {v : Place}
    (hne : P.eulerFactorRatio v ≠ 0) :
    P.alphaSharp v (P.sphericalVec v) = 1 ↔
      P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v := by
  constructor
  · intro h1
    have hmul :
        P.eulerFactorRatio v * P.alphaSharp v (P.sphericalVec v) = P.eulerFactorRatio v * 1 :=
      congrArg (P.eulerFactorRatio v * ·) h1
    rw [P.eulerFactorRatio_mul_alphaSharp hne, mul_one] at hmul
    exact hmul
  · intro hunr
    exact P.alphaSharp_spherical_eq_one hunr hne

/-- General scalar covariance of `alphaSharp` under scaling of `rawPeriod`. -/
theorem alphaSharp_map_scale
    (P : PlacePeriodFamily Place E) {v : Place} {x y : E v} {κ : ℂ}
    (hscale : P.rawPeriod v y = κ * P.rawPeriod v x) :
    P.alphaSharp v y = κ * P.alphaSharp v x := by
  rw [alphaSharp_def, alphaSharp_def, hscale]
  ring

/-- **Quadratic Scaling of Normalized Periods**: if $I_v(c \cdot x_v) = \|c\|^2 I_v(x_v)$, then
$\alpha_v^\sharp(c \cdot x_v) = \|c\|^2 \alpha_v^\sharp(x_v)$. -/
theorem alphaSharp_smul
    (P : PlacePeriodFamily Place E) {v : Place} [SMul ℂ (E v)]
    (c : ℂ) (x : E v)
    (hsmul : P.rawPeriod v (c • x) = (‖c‖ : ℂ) ^ 2 * P.rawPeriod v x) :
    P.alphaSharp v (c • x) = (‖c‖ : ℂ) ^ 2 * P.alphaSharp v x :=
  P.alphaSharp_map_scale hsmul

/-- `Complex.normSq` formulation of quadratic scaling for `alphaSharp`. -/
theorem alphaSharp_smul_normSq
    (P : PlacePeriodFamily Place E) {v : Place} [SMul ℂ (E v)]
    (c : ℂ) (x : E v)
    (hsmul : P.rawPeriod v (c • x) = (‖c‖ : ℂ) ^ 2 * P.rawPeriod v x) :
    P.alphaSharp v (c • x) = (Complex.normSq c : ℂ) * P.alphaSharp v x := by
  rw [P.alphaSharp_smul c x hsmul, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Real-quotient representation of `alphaSharp` when both $I_v(x_v)$ and $\mathcal{L}_v^\sharp$
have zero imaginary part. -/
theorem alphaSharp_eq_ofReal_div
    (P : PlacePeriodFamily Place E) {v : Place} {x : E v}
    (hraw_im : (P.rawPeriod v x).im = 0)
    (heuler_im : (P.eulerFactorRatio v).im = 0) :
    P.alphaSharp v x = Complex.ofReal ((P.rawPeriod v x).re / (P.eulerFactorRatio v).re) := by
  let a : ℝ := (P.rawPeriod v x).re
  let b : ℝ := (P.eulerFactorRatio v).re
  have hraw_eq : P.rawPeriod v x = Complex.ofReal a := by
    apply Complex.ext
    · rfl
    · simpa using hraw_im
  have heuler_eq : P.eulerFactorRatio v = Complex.ofReal b := by
    apply Complex.ext
    · rfl
    · simpa using heuler_im
  change P.alphaSharp v x = Complex.ofReal (a / b)
  rw [alphaSharp_eq_div, hraw_eq, heuler_eq, ← Complex.ofReal_div]

/-- Real-valuedness inheritance: if both $I_v(x_v)$ and $\mathcal{L}_v^\sharp$ have zero
imaginary part, then $\alpha_v^\sharp(x_v)$ has zero imaginary part. -/
theorem alphaSharp_im_eq_zero
    (P : PlacePeriodFamily Place E) {v : Place} {x : E v}
    (hraw_im : (P.rawPeriod v x).im = 0)
    (heuler_im : (P.eulerFactorRatio v).im = 0) :
    (P.alphaSharp v x).im = 0 := by
  rw [P.alphaSharp_eq_ofReal_div hraw_im heuler_im, Complex.ofReal_im]

/-- Exact real-part quotient formula when both $I_v(x_v)$ and $\mathcal{L}_v^\sharp$ are real. -/
theorem alphaSharp_re_eq_div
    (P : PlacePeriodFamily Place E) {v : Place} {x : E v}
    (hraw_im : (P.rawPeriod v x).im = 0)
    (heuler_im : (P.eulerFactorRatio v).im = 0) :
    (P.alphaSharp v x).re = (P.rawPeriod v x).re / (P.eulerFactorRatio v).re := by
  rw [P.alphaSharp_eq_ofReal_div hraw_im heuler_im, Complex.ofReal_re]

/-- Complex coercion identity $\alpha_v^\sharp(x_v) = \mathrm{Re}(\alpha_v^\sharp(x_v))$ when
both $I_v(x_v)$ and $\mathcal{L}_v^\sharp$ lie on the real line. -/
theorem alphaSharp_eq_ofReal_re
    (P : PlacePeriodFamily Place E) {v : Place} {x : E v}
    (hraw_im : (P.rawPeriod v x).im = 0)
    (heuler_im : (P.eulerFactorRatio v).im = 0) :
    P.alphaSharp v x = Complex.ofReal (P.alphaSharp v x).re := by
  rw [P.alphaSharp_re_eq_div hraw_im heuler_im]
  exact P.alphaSharp_eq_ofReal_div hraw_im heuler_im

/-- **Real Nonnegativity Inheritance**: if $I_v(x_v)$ is real nonnegative and
$\mathcal{L}_v^\sharp$ is real strictly positive, then $\mathrm{Re}(\alpha_v^\sharp(x_v)) \ge 0$. -/
theorem alphaSharp_re_nonneg
    (P : PlacePeriodFamily Place E) {v : Place} {x : E v}
    (hraw_im : (P.rawPeriod v x).im = 0)
    (hraw_nonneg : 0 ≤ (P.rawPeriod v x).re)
    (heuler_im : (P.eulerFactorRatio v).im = 0)
    (heuler_pos : 0 < (P.eulerFactorRatio v).re) :
    0 ≤ (P.alphaSharp v x).re := by
  rw [P.alphaSharp_re_eq_div hraw_im heuler_im]
  exact div_nonneg hraw_nonneg (le_of_lt heuler_pos)

/-- **Strict Positivity Characterization**: when $I_v(x_v)$ is real nonnegative and
$\mathcal{L}_v^\sharp$ is real strictly positive, $\mathrm{Re}(\alpha_v^\sharp(x_v)) > 0$ iff
$I_v(x_v) \neq 0$. -/
theorem alphaSharp_re_pos_iff
    (P : PlacePeriodFamily Place E) {v : Place} {x : E v}
    (hraw_im : (P.rawPeriod v x).im = 0)
    (hraw_nonneg : 0 ≤ (P.rawPeriod v x).re)
    (heuler_im : (P.eulerFactorRatio v).im = 0)
    (heuler_pos : 0 < (P.eulerFactorRatio v).re) :
    0 < (P.alphaSharp v x).re ↔ P.rawPeriod v x ≠ 0 := by
  rw [P.alphaSharp_re_eq_div hraw_im heuler_im, div_pos_iff_of_pos_right heuler_pos]
  constructor
  · intro hpos hzero
    rw [hzero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    have hre_ne : (P.rawPeriod v x).re ≠ 0 := by
      intro hre0
      apply hne
      apply Complex.ext
      · exact hre0
      · exact hraw_im
    exact lt_of_le_of_ne hraw_nonneg hre_ne.symm

end LocalTheory

/-! ### Restricted pure tensors and finite non-spherical loci -/

section RestrictedTensors

variable {Place : Type u} {E : Place → Type v}

/-- The space of restricted pure tensors $\bigotimes'_{v : \mathrm{Place}} E_v$ attached to `P`:
factorizable global test vectors `x : ∀ v : Place, E v` equal to `P.sphericalVec v` outside a
finite set of places. -/
def RestrictedTensor (P : PlacePeriodFamily Place E) : Type (max u v) :=
  { x : ∀ v : Place, E v // { v : Place | x v ≠ P.sphericalVec v }.Finite }

/-- Coordinatewise extensionality for restricted pure tensors. -/
@[ext]
theorem RestrictedTensor.ext {P : PlacePeriodFamily Place E}
    {x y : P.RestrictedTensor} (h : ∀ v : Place, x.val v = y.val v) :
    x = y :=
  Subtype.ext (funext h)

/-- The global unramified spherical reference tensor $x_0 = \bigotimes_v x_{v,0}$. -/
def sphericalTensor (P : PlacePeriodFamily Place E) : P.RestrictedTensor :=
  ⟨P.sphericalVec, by simp⟩

/-- Coordinate evaluation of `sphericalTensor` at any place `v`. -/
@[scoped simp]
theorem sphericalTensor_val (P : PlacePeriodFamily Place E) (v : Place) :
    P.sphericalTensor.val v = P.sphericalVec v :=
  rfl

/-- Modifies a restricted pure tensor `x` at a single place `v₀` by substituting a local test
vector `u : E v₀`, preserving almost-everywhere sphericality. -/
def singlePlaceUpdate [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor) (v₀ : Place) (u : E v₀) :
    P.RestrictedTensor :=
  ⟨Function.update x.val v₀ u, by
    refine (x.property.insert v₀).subset ?_
    intro v hv
    by_cases hv0 : v = v₀
    · exact Set.mem_insert_iff.mpr (Or.inl hv0)
    · refine Set.mem_insert_iff.mpr (Or.inr ?_)
      simpa [Function.update_of_ne hv0] using hv⟩

/-- Underlying family of `singlePlaceUpdate`. -/
@[scoped simp]
theorem singlePlaceUpdate_val [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor) (v₀ : Place) (u : E v₀) :
    (P.singlePlaceUpdate x v₀ u).val = Function.update x.val v₀ u :=
  rfl

/-- Evaluation of `singlePlaceUpdate` at the updated place `v₀`. -/
@[scoped simp]
theorem singlePlaceUpdate_same [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor) (v₀ : Place) (u : E v₀) :
    (P.singlePlaceUpdate x v₀ u).val v₀ = u := by
  simp [singlePlaceUpdate]

/-- Evaluation of `singlePlaceUpdate` away from `v₀`. -/
@[scoped simp]
theorem singlePlaceUpdate_of_ne [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor) {v v₀ : Place} (u : E v₀)
    (hne : v ≠ v₀) :
    (P.singlePlaceUpdate x v₀ u).val v = x.val v := by
  simp [singlePlaceUpdate, Function.update_of_ne hne]

/-- Constructs a restricted pure tensor by prescribing local test vectors `f v` on a finite set
`S : Finset Place` and keeping `P.sphericalVec v` at all places `v ∉ S`. -/
def finsetOverrideTensor [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (S : Finset Place) (f : ∀ v : Place, E v) :
    P.RestrictedTensor :=
  ⟨fun v ↦ if v ∈ S then f v else P.sphericalVec v, by
    refine S.finite_toSet.subset ?_
    intro v hv
    by_contra hvS
    exact hv (ite_eq_right hvS)⟩

/-- Evaluation of `finsetOverrideTensor` inside `S`. -/
@[scoped simp]
theorem finsetOverrideTensor_val_of_mem [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (S : Finset Place) (f : ∀ v : Place, E v)
    {v : Place} (hv : v ∈ S) :
    (P.finsetOverrideTensor S f).val v = f v :=
  ite_eq_left hv

/-- Evaluation of `finsetOverrideTensor` outside `S`. -/
@[scoped simp]
theorem finsetOverrideTensor_val_of_notMem [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (S : Finset Place) (f : ∀ v : Place, E v)
    {v : Place} (hv : v ∉ S) :
    (P.finsetOverrideTensor S f).val v = P.sphericalVec v :=
  ite_eq_right hv

/-- Overriding on the empty finset yields `sphericalTensor`. -/
@[simp]
theorem finsetOverrideTensor_empty [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (f : ∀ v : Place, E v) :
    P.finsetOverrideTensor ∅ f = P.sphericalTensor := by
  ext v
  simp

/-- The exact finite locus of places where a restricted pure tensor `x` differs from
`P.sphericalVec`. -/
noncomputable def nonSphericalFinset
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor) : Finset Place :=
  x.property.toFinset

/-- Membership characterization for `PlacePeriodFamily.nonSphericalFinset`. -/
@[scoped simp]
theorem mem_nonSphericalFinset_iff
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor) (v : Place) :
    v ∈ P.nonSphericalFinset x ↔ x.val v ≠ P.sphericalVec v := by
  simp [nonSphericalFinset]

/-- Outside `nonSphericalFinset x`, a restricted pure tensor agrees with `sphericalVec`. -/
theorem eq_sphericalVec_of_notMem_nonSphericalFinset
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {v : Place}
    (hv : v ∉ P.nonSphericalFinset x) :
    x.val v = P.sphericalVec v := by
  by_contra hne
  exact hv ((P.mem_nonSphericalFinset_iff x v).mpr hne)

/-- The non-spherical locus of `sphericalTensor` is empty. -/
@[simp]
theorem nonSphericalFinset_sphericalTensor (P : PlacePeriodFamily Place E) :
    P.nonSphericalFinset P.sphericalTensor = ∅ := by
  ext v
  simp

/-- `nonSphericalFinset x = ∅` if and only if `x = sphericalTensor`. -/
theorem nonSphericalFinset_eq_empty_iff
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor) :
    P.nonSphericalFinset x = ∅ ↔ x = P.sphericalTensor := by
  constructor
  · intro hemp
    ext v
    have hv : v ∉ P.nonSphericalFinset x := by
      rw [hemp]
      exact Finset.notMem_empty v
    exact P.eq_sphericalVec_of_notMem_nonSphericalFinset hv
  · intro hx
    rw [hx, P.nonSphericalFinset_sphericalTensor]

/-- The non-spherical locus of `finsetOverrideTensor S f` is contained in `S`. -/
theorem nonSphericalFinset_finsetOverrideTensor_subset [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (S : Finset Place) (f : ∀ v : Place, E v) :
    P.nonSphericalFinset (P.finsetOverrideTensor S f) ⊆ S := by
  intro v hv
  rw [P.mem_nonSphericalFinset_iff] at hv
  by_contra hvS
  rw [P.finsetOverrideTensor_val_of_notMem S f hvS] at hv
  exact hv rfl

/-- When `f v ≠ P.sphericalVec v` on `S`, `nonSphericalFinset (finsetOverrideTensor S f) = S`. -/
theorem nonSphericalFinset_finsetOverrideTensor_eq [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (S : Finset Place) (f : ∀ v : Place, E v)
    (hf : ∀ v ∈ S, f v ≠ P.sphericalVec v) :
    P.nonSphericalFinset (P.finsetOverrideTensor S f) = S := by
  apply Finset.Subset.antisymm (P.nonSphericalFinset_finsetOverrideTensor_subset S f)
  intro v hvS
  rw [P.mem_nonSphericalFinset_iff, P.finsetOverrideTensor_val_of_mem S f hvS]
  exact hf v hvS

/-- Updating `x` at `v₀` enlarges `nonSphericalFinset x` by at most `v₀`. -/
theorem nonSphericalFinset_singlePlaceUpdate_subset [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor) (v₀ : Place) (u : E v₀) :
    P.nonSphericalFinset (P.singlePlaceUpdate x v₀ u) ⊆
      insert v₀ (P.nonSphericalFinset x) := by
  intro v hv
  rw [P.mem_nonSphericalFinset_iff] at hv
  by_cases hv0 : v = v₀
  · exact Finset.mem_insert.mpr (Or.inl hv0)
  · rw [P.singlePlaceUpdate_of_ne x u hv0] at hv
    exact Finset.mem_insert.mpr (Or.inr ((P.mem_nonSphericalFinset_iff x v).mpr hv))

/-- Updating `sphericalTensor` at `v₀` with `u ≠ sphericalVec v₀` gives locus `{v₀}`. -/
@[simp]
theorem nonSphericalFinset_singlePlaceUpdate_sphericalTensor [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (v₀ : Place) {u : E v₀}
    (hu : u ≠ P.sphericalVec v₀) :
    P.nonSphericalFinset (P.singlePlaceUpdate P.sphericalTensor v₀ u) = {v₀} := by
  ext v
  rw [P.mem_nonSphericalFinset_iff, Finset.mem_singleton]
  by_cases hv0 : v = v₀
  · subst hv0
    simp [hu]
  · simp [hv0]

/-- Canonical adelization reconstruction: overriding `sphericalVec` on `nonSphericalFinset x`
with `x.val` recovers `x`. -/
theorem finsetOverrideTensor_nonSphericalFinset_eq_self [DecidableEq Place]
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor) :
    P.finsetOverrideTensor (P.nonSphericalFinset x) x.val = x := by
  ext v
  by_cases hv : v ∈ P.nonSphericalFinset x
  · exact P.finsetOverrideTensor_val_of_mem (P.nonSphericalFinset x) x.val hv
  · rw [P.finsetOverrideTensor_val_of_notMem (P.nonSphericalFinset x) x.val hv]
    exact (P.eq_sphericalVec_of_notMem_nonSphericalFinset hv).symm

end RestrictedTensors

/-! ### Finite-set stabilization and unconditional convergence of global normalized periods -/

section GlobalNormalizedConvergence

variable {Place : Type u} {E : Place → Type v}

/-- The global normalized Ichino-Ikeda period
$\prod'_{v : \mathrm{Place}} \alpha_v^\sharp(x_v) \in \mathbb{C}$. -/
noncomputable def globalNormalizedPeriod
    (P : PlacePeriodFamily Place E) (x : ∀ v : Place, E v) : ℂ :=
  ∏' v : Place, P.alphaSharp v (x v)

/-- Definitional formula for `PlacePeriodFamily.globalNormalizedPeriod`. -/
theorem globalNormalizedPeriod_def
    (P : PlacePeriodFamily Place E) (x : ∀ v : Place, E v) :
    P.globalNormalizedPeriod x = ∏' v : Place, P.alphaSharp v (x v) :=
  rfl

/-- Outside any finite set `S₀` containing `nonSphericalFinset x` and all ramified places,
`P.alphaSharp v (x.val v) = 1`. -/
theorem alphaSharp_eq_one_outside_of_unramified
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S₀)
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0) :
    ∀ v ∉ S₀, P.alphaSharp v (x.val v) = 1 := by
  intro v hvS₀
  have hv_ns : v ∉ P.nonSphericalFinset x := fun hmem ↦ hvS₀ (hsub hmem)
  rw [P.eq_sphericalVec_of_notMem_nonSphericalFinset hv_ns]
  exact P.alphaSharp_spherical_eq_one (hunr v hvS₀) (hne v hvS₀)

/-- **Exact Finite-Set Stabilization**: for any finite superset `S ⊇ S₀` where `S₀` contains
`nonSphericalFinset x` and `P` is unramified on `S \ S₀`,
$\prod_{v \in S} \alpha_v^\sharp(x_v) = \prod_{v \in S_0} \alpha_v^\sharp(x_v)$. -/
theorem prod_alphaSharp_eq_of_subset [DecidableEq Place]
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ S : Finset Place}
    (hns : P.nonSphericalFinset x ⊆ S₀) (hsub : S₀ ⊆ S)
    (hunr : ∀ v ∈ S \ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∈ S \ S₀, P.eulerFactorRatio v ≠ 0) :
    ∏ v ∈ S, P.alphaSharp v (x.val v) = ∏ v ∈ S₀, P.alphaSharp v (x.val v) := by
  have hunion : S = S \ S₀ ∪ S₀ := (Finset.sdiff_union_of_subset hsub).symm
  have hone : ∏ v ∈ S \ S₀, P.alphaSharp v (x.val v) = 1 := by
    refine Finset.prod_eq_one ?_
    intro v hv
    have hvS₀ : v ∉ S₀ := (Finset.mem_sdiff.mp hv).2
    have hv_ns : v ∉ P.nonSphericalFinset x := fun hmem ↦ hvS₀ (hns hmem)
    rw [P.eq_sphericalVec_of_notMem_nonSphericalFinset hv_ns]
    exact P.alphaSharp_spherical_eq_one (hunr v hv) (hne v hv)
  calc
    ∏ v ∈ S, P.alphaSharp v (x.val v) =
        ∏ v ∈ S \ S₀ ∪ S₀, P.alphaSharp v (x.val v) := by
          rw [← hunion]
    _ = (∏ v ∈ S \ S₀, P.alphaSharp v (x.val v)) *
          ∏ v ∈ S₀, P.alphaSharp v (x.val v) :=
        Finset.prod_union Finset.sdiff_disjoint
    _ = ∏ v ∈ S₀, P.alphaSharp v (x.val v) := by
          rw [hone, one_mul]

/-- Superset-independence across arbitrary incomparable finite supersets `S₁, S₂ ⊇ S₀`. -/
theorem prod_alphaSharp_eq_of_common_unramified_outside
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ S₁ S₂ : Finset Place}
    (hns : P.nonSphericalFinset x ⊆ S₀) (hS₁ : S₀ ⊆ S₁) (hS₂ : S₀ ⊆ S₂)
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0) :
    ∏ v ∈ S₁, P.alphaSharp v (x.val v) = ∏ v ∈ S₂, P.alphaSharp v (x.val v) := by
  classical
  have h₁ : ∏ v ∈ S₁, P.alphaSharp v (x.val v) = ∏ v ∈ S₀, P.alphaSharp v (x.val v) :=
    P.prod_alphaSharp_eq_of_subset hns hS₁
      (fun v hv ↦ hunr v (Finset.mem_sdiff.mp hv).2)
      (fun v hv ↦ hne v (Finset.mem_sdiff.mp hv).2)
  have h₂ : ∏ v ∈ S₂, P.alphaSharp v (x.val v) = ∏ v ∈ S₀, P.alphaSharp v (x.val v) :=
    P.prod_alphaSharp_eq_of_subset hns hS₂
      (fun v hv ↦ hunr v (Finset.mem_sdiff.mp hv).2)
      (fun v hv ↦ hne v (Finset.mem_sdiff.mp hv).2)
  exact h₁.trans h₂.symm

/-- **Unconditional Infinite-Product Convergence of Normalized Local Periods**: for any
restricted pure tensor `x` and finite set `S₀ ⊇ nonSphericalFinset x` outside which
$I_v(x_{v,0}) = \mathcal{L}_v^\sharp \neq 0$, the Euler product
$\prod'_{v : \mathrm{Place}} \alpha_v^\sharp(x_v)$ converges unconditionally (`HasProd`) in
$\mathbb{C}$ to $\prod_{v \in S_0} \alpha_v^\sharp(x_v)$. -/
theorem hasProd_alphaSharp_of_unramified_outside
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S₀)
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0) :
    HasProd (fun v : Place ↦ P.alphaSharp v (x.val v))
      (∏ v ∈ S₀, P.alphaSharp v (x.val v)) :=
  hasProd_prod_of_ne_finset_one (P.alphaSharp_eq_one_outside_of_unramified hsub hunr hne)

/-- Unconditional `Multipliable` convergence of `alphaSharp` on any restricted pure tensor. -/
theorem multipliable_alphaSharp_of_unramified_outside
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S₀)
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0) :
    Multipliable (fun v : Place ↦ P.alphaSharp v (x.val v)) :=
  (P.hasProd_alphaSharp_of_unramified_outside hsub hunr hne).multipliable

/-- Evaluation of `globalNormalizedPeriod` as the finite product over `S₀`. -/
theorem globalNormalizedPeriod_eq_prod_of_unramified_outside
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S₀)
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0) :
    P.globalNormalizedPeriod x.val = ∏ v ∈ S₀, P.alphaSharp v (x.val v) :=
  (P.hasProd_alphaSharp_of_unramified_outside hsub hunr hne).tprod_eq

/-- Everywhere-unramified `HasProd` reduction directly to `P.nonSphericalFinset x`. -/
theorem hasProd_alphaSharp_nonSphericalFinset
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor)
    (hunr : ∀ v : Place, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v : Place, P.eulerFactorRatio v ≠ 0) :
    HasProd (fun v : Place ↦ P.alphaSharp v (x.val v))
      (∏ v ∈ P.nonSphericalFinset x, P.alphaSharp v (x.val v)) :=
  P.hasProd_alphaSharp_of_unramified_outside Finset.Subset.rfl
    (fun v _ ↦ hunr v) (fun v _ ↦ hne v)

/-- Everywhere-unramified reduction of `globalNormalizedPeriod` to `nonSphericalFinset x`. -/
theorem globalNormalizedPeriod_eq_prod_nonSphericalFinset
    (P : PlacePeriodFamily Place E) (x : P.RestrictedTensor)
    (hunr : ∀ v : Place, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v : Place, P.eulerFactorRatio v ≠ 0) :
    P.globalNormalizedPeriod x.val =
      ∏ v ∈ P.nonSphericalFinset x, P.alphaSharp v (x.val v) :=
  (P.hasProd_alphaSharp_nonSphericalFinset x hunr hne).tprod_eq

/-- When `P` is unramified at every place, `sphericalTensor` has `HasProd` equal to `1`. -/
theorem hasProd_alphaSharp_sphericalTensor
    (P : PlacePeriodFamily Place E)
    (hunr : ∀ v : Place, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v : Place, P.eulerFactorRatio v ≠ 0) :
    HasProd (fun v : Place ↦ P.alphaSharp v (P.sphericalTensor.val v)) 1 := by
  have h := P.hasProd_alphaSharp_nonSphericalFinset P.sphericalTensor hunr hne
  simpa using h

/-- Global spherical calibration: when `P` is everywhere unramified, the global normalized
period of `sphericalTensor` equals `1`. -/
theorem globalNormalizedPeriod_sphericalTensor_eq_one
    (P : PlacePeriodFamily Place E)
    (hunr : ∀ v : Place, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v : Place, P.eulerFactorRatio v ≠ 0) :
    P.globalNormalizedPeriod P.sphericalTensor.val = 1 :=
  (P.hasProd_alphaSharp_sphericalTensor hunr hne).tprod_eq

/-- **Local Test-Vector Variation Identity**: updating a restricted pure tensor `x` at a single
place `v₀` intertwines `globalNormalizedPeriod` with the local normalized factors at `v₀`. -/
theorem globalNormalizedPeriod_singlePlaceUpdate_mul [DecidableEq Place]
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ : Finset Place}
    (v₀ : Place) (u : E v₀)
    (hsub : P.nonSphericalFinset x ⊆ S₀)
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0) :
    P.alphaSharp v₀ (x.val v₀) *
        P.globalNormalizedPeriod (P.singlePlaceUpdate x v₀ u).val =
      P.alphaSharp v₀ u * P.globalNormalizedPeriod x.val := by
  let S₁ : Finset Place := insert v₀ S₀
  have hsub_x : P.nonSphericalFinset x ⊆ S₁ :=
    Finset.Subset.trans hsub (Finset.subset_insert v₀ S₀)
  have hsub_upd : P.nonSphericalFinset (P.singlePlaceUpdate x v₀ u) ⊆ S₁ :=
    Finset.Subset.trans (P.nonSphericalFinset_singlePlaceUpdate_subset x v₀ u)
      (Finset.insert_subset_insert v₀ hsub)
  have hunr₁ : ∀ v ∉ S₁, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v :=
    fun v hv ↦ hunr v (fun hS₀ ↦ hv (Finset.mem_insert_of_mem hS₀))
  have hne₁ : ∀ v ∉ S₁, P.eulerFactorRatio v ≠ 0 :=
    fun v hv ↦ hne v (fun hS₀ ↦ hv (Finset.mem_insert_of_mem hS₀))
  rw [P.globalNormalizedPeriod_eq_prod_of_unramified_outside hsub_x hunr₁ hne₁]
  rw [P.globalNormalizedPeriod_eq_prod_of_unramified_outside hsub_upd hunr₁ hne₁]
  have hv₀S₁ : v₀ ∈ S₁ := Finset.mem_insert_self v₀ S₀
  rw [← Finset.mul_prod_erase S₁ (fun v ↦ P.alphaSharp v (x.val v)) hv₀S₁]
  rw [← Finset.mul_prod_erase S₁
    (fun v ↦ P.alphaSharp v ((P.singlePlaceUpdate x v₀ u).val v)) hv₀S₁]
  rw [P.singlePlaceUpdate_same]
  have herase :
      ∏ v ∈ S₁.erase v₀, P.alphaSharp v ((P.singlePlaceUpdate x v₀ u).val v) =
        ∏ v ∈ S₁.erase v₀, P.alphaSharp v (x.val v) := by
    refine Finset.prod_congr rfl ?_
    intro v hv
    rw [P.singlePlaceUpdate_of_ne x u (Finset.mem_erase.mp hv).1]
  rw [herase]
  ring

private lemma globalNormalizedPeriod_eq_ofReal_prod_re
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S₀)
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0)
    (hraw_im : ∀ v ∈ S₀, (P.rawPeriod v (x.val v)).im = 0)
    (heuler_im : ∀ v ∈ S₀, (P.eulerFactorRatio v).im = 0) :
    P.globalNormalizedPeriod x.val =
      Complex.ofReal (∏ v ∈ S₀, (P.alphaSharp v (x.val v)).re) := by
  rw [P.globalNormalizedPeriod_eq_prod_of_unramified_outside hsub hunr hne, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun v hv ↦
    P.alphaSharp_eq_ofReal_re (hraw_im v hv) (heuler_im v hv)

/-- Global real-valuedness inheritance on `globalNormalizedPeriod`. -/
theorem globalNormalizedPeriod_im_eq_zero
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S₀)
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0)
    (hraw_im : ∀ v ∈ S₀, (P.rawPeriod v (x.val v)).im = 0)
    (heuler_im : ∀ v ∈ S₀, (P.eulerFactorRatio v).im = 0) :
    (P.globalNormalizedPeriod x.val).im = 0 := by
  rw [P.globalNormalizedPeriod_eq_ofReal_prod_re hsub hunr hne hraw_im heuler_im,
    Complex.ofReal_im]

/-- **Global Central Nonnegativity Inheritance**: local nonnegativity of $I_v(x_v)$ and strict
positivity of $\mathcal{L}_v^\sharp$ on `S₀` imply
$\mathrm{Re}(\prod'_v \alpha_v^\sharp(x_v)) \ge 0$. -/
theorem globalNormalizedPeriod_re_nonneg
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S₀)
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0)
    (hraw_im : ∀ v ∈ S₀, (P.rawPeriod v (x.val v)).im = 0)
    (hraw_nonneg : ∀ v ∈ S₀, 0 ≤ (P.rawPeriod v (x.val v)).re)
    (heuler_im : ∀ v ∈ S₀, (P.eulerFactorRatio v).im = 0)
    (heuler_pos : ∀ v ∈ S₀, 0 < (P.eulerFactorRatio v).re) :
    0 ≤ (P.globalNormalizedPeriod x.val).re := by
  rw [P.globalNormalizedPeriod_eq_ofReal_prod_re hsub hunr hne hraw_im heuler_im,
    Complex.ofReal_re]
  exact Finset.prod_nonneg fun v hv ↦
    P.alphaSharp_re_nonneg (hraw_im v hv) (hraw_nonneg v hv) (heuler_im v hv) (heuler_pos v hv)

/-- **Global Strict Positivity Criterion**: under local nonnegativity on `S₀`, the global
normalized period is strictly positive iff $I_v(x_v) \neq 0$ for every $v \in S_0$. -/
theorem globalNormalizedPeriod_re_pos_iff
    (P : PlacePeriodFamily Place E) {x : P.RestrictedTensor} {S₀ : Finset Place}
    (hsub : P.nonSphericalFinset x ⊆ S₀)
    (hunr : ∀ v ∉ S₀, P.rawPeriod v (P.sphericalVec v) = P.eulerFactorRatio v)
    (hne : ∀ v ∉ S₀, P.eulerFactorRatio v ≠ 0)
    (hraw_im : ∀ v ∈ S₀, (P.rawPeriod v (x.val v)).im = 0)
    (hraw_nonneg : ∀ v ∈ S₀, 0 ≤ (P.rawPeriod v (x.val v)).re)
    (heuler_im : ∀ v ∈ S₀, (P.eulerFactorRatio v).im = 0)
    (heuler_pos : ∀ v ∈ S₀, 0 < (P.eulerFactorRatio v).re) :
    0 < (P.globalNormalizedPeriod x.val).re ↔
      ∀ v ∈ S₀, P.rawPeriod v (x.val v) ≠ 0 := by
  rw [P.globalNormalizedPeriod_eq_ofReal_prod_re hsub hunr hne hraw_im heuler_im,
    Complex.ofReal_re]
  constructor
  · intro hpos v hv hzero
    have hfac0 : (P.alphaSharp v (x.val v)).re = 0 := by
      rw [P.alphaSharp_eq_zero_of_rawPeriod_eq_zero hzero, Complex.zero_re]
    rw [Finset.prod_eq_zero hv hfac0] at hpos
    exact lt_irrefl 0 hpos
  · intro hall
    exact Finset.prod_pos fun v hv ↦
      (P.alphaSharp_re_pos_iff (hraw_im v hv) (hraw_nonneg v hv)
        (heuler_im v hv) (heuler_pos v hv)).mpr (hall v hv)

end GlobalNormalizedConvergence

end PlacePeriodFamily

open scoped PlacePeriodFamily

/-! ### Concrete infinite-place prime-power systems and calibration sharpness -/

section CoreWitnessesAndSharpness

/-- Parametric prime-power local Euler ratio
$\mathcal{L}_n^\sharp = (1 - q^{-(n + \mathrm{shift})})^{-1}$ over `ℕ`. -/
noncomputable def primePowerEulerFactorRatio (q shift n : ℕ) : ℂ :=
  (1 - ((q : ℂ) ^ (n + shift))⁻¹)⁻¹

/-- Unfold lemma for `primePowerEulerFactorRatio`. -/
@[simp]
theorem primePowerEulerFactorRatio_def (q shift n : ℕ) :
    primePowerEulerFactorRatio q shift n = (1 - ((q : ℂ) ^ (n + shift))⁻¹)⁻¹ :=
  rfl

/-- Real-coercion form of `primePowerEulerFactorRatio`. -/
theorem primePowerEulerFactorRatio_eq_ofReal (q shift n : ℕ) :
    primePowerEulerFactorRatio q shift n =
      Complex.ofReal ((1 - ((q : ℝ) ^ (n + shift))⁻¹)⁻¹) := by
  simp [primePowerEulerFactorRatio]

/-- Every `primePowerEulerFactorRatio q shift n` has zero imaginary part. -/
theorem primePowerEulerFactorRatio_im_eq_zero (q shift n : ℕ) :
    (primePowerEulerFactorRatio q shift n).im = 0 := by
  rw [primePowerEulerFactorRatio_eq_ofReal, Complex.ofReal_im]

/-- Strict inequality `1 < Re(primePowerEulerFactorRatio q shift n)` for `2 ≤ q` and `1 ≤ shift`. -/
theorem primePowerEulerFactorRatio_re_gt_one
    {q shift : ℕ} (hq : 2 ≤ q) (hsh : 1 ≤ shift) (n : ℕ) :
    1 < (primePowerEulerFactorRatio q shift n).re := by
  rw [primePowerEulerFactorRatio_eq_ofReal, Complex.ofReal_re]
  have hpow_nat : 2 ≤ q ^ (n + shift) := by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ q ^ 1 := Nat.pow_le_pow_left hq 1
      _ ≤ q ^ (n + shift) :=
        Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) hq)
          (le_trans hsh (Nat.le_add_left shift n))
  have hpow_gt : (1 : ℝ) < (q : ℝ) ^ (n + shift) := by
    have h2r : (2 : ℝ) ≤ (q : ℝ) ^ (n + shift) := by exact_mod_cast hpow_nat
    linarith
  have hinv_pos : (0 : ℝ) < ((q : ℝ) ^ (n + shift))⁻¹ :=
    inv_pos.mpr (lt_trans zero_lt_one hpow_gt)
  have hinv_lt : ((q : ℝ) ^ (n + shift))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
  exact one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩

/-- Pointwise nonvanishing of `primePowerEulerFactorRatio` when `2 ≤ q` and `1 ≤ shift`. -/
theorem primePowerEulerFactorRatio_ne_zero
    {q shift : ℕ} (hq : 2 ≤ q) (hsh : 1 ≤ shift) (n : ℕ) :
    primePowerEulerFactorRatio q shift n ≠ 0 := by
  intro h0
  have hre : (primePowerEulerFactorRatio q shift n).re = 0 := by rw [h0, Complex.zero_re]
  have hgt := primePowerEulerFactorRatio_re_gt_one hq hsh n
  linarith

/-- Dyadic local Euler ratio $\mathcal{L}_n^\sharp = (1 - 2^{-(n+2)})^{-1}$ ($q_n = 2^{n+2}$). -/
noncomputable def dyadicEulerFactorRatio : ℕ → ℂ :=
  primePowerEulerFactorRatio 2 2

/-- Unfold lemma for `dyadicEulerFactorRatio`. -/
@[simp]
theorem dyadicEulerFactorRatio_apply (n : ℕ) :
    dyadicEulerFactorRatio n = (1 - ((2 : ℂ) ^ (n + 2))⁻¹)⁻¹ := by
  simp [dyadicEulerFactorRatio]

/-- Pointwise nonvanishing of `dyadicEulerFactorRatio`. -/
theorem dyadicEulerFactorRatio_ne_zero (n : ℕ) :
    dyadicEulerFactorRatio n ≠ 0 :=
  primePowerEulerFactorRatio_ne_zero (le_refl 2) (by decide : 1 ≤ 2) n

/-- Sesquilinear local pairing
$(z, w) \mapsto \mathcal{L}_{n,\mathrm{dy}}^\sharp \overline{z} w$. -/
noncomputable def dyadicSesquilinear (n : ℕ) (z w : ℂ) : ℂ :=
  dyadicEulerFactorRatio n * (starRingEnd ℂ z * w)

/-- Unfold lemma for `dyadicSesquilinear`. -/
@[simp]
theorem dyadicSesquilinear_apply (n : ℕ) (z w : ℂ) :
    dyadicSesquilinear n z w = dyadicEulerFactorRatio n * (starRingEnd ℂ z * w) :=
  rfl

/-- Concrete infinite-place `PlacePeriodFamily` over `ℕ` with $q_n = 2^{n+2}$. -/
noncomputable def dyadicPlaceFamily : PlacePeriodFamily ℕ (fun _ ↦ ℂ) :=
  PlacePeriodFamily.ofSesquilinear dyadicSesquilinear dyadicEulerFactorRatio (fun _ ↦ 1)

/-- Explicit raw period formula for `dyadicPlaceFamily`. -/
@[simp]
theorem dyadicPlaceFamily_rawPeriod (n : ℕ) (z : ℂ) :
    dyadicPlaceFamily.rawPeriod n z = dyadicEulerFactorRatio n * (‖z‖ : ℂ) ^ 2 := by
  simp only [dyadicPlaceFamily, PlacePeriodFamily.ofSesquilinear_rawPeriod,
    dyadicSesquilinear_apply]
  rw [mul_comm (starRingEnd ℂ z) z, Complex.mul_conj']

/-- Euler ratio projection of `dyadicPlaceFamily`. -/
@[simp]
theorem dyadicPlaceFamily_eulerFactorRatio (n : ℕ) :
    dyadicPlaceFamily.eulerFactorRatio n = dyadicEulerFactorRatio n :=
  rfl

/-- Spherical vector projection of `dyadicPlaceFamily`. -/
@[simp]
theorem dyadicPlaceFamily_sphericalVec (n : ℕ) :
    dyadicPlaceFamily.sphericalVec n = 1 :=
  rfl

/-- Normalized local period of `dyadicPlaceFamily` equals `(‖z‖ : ℂ) ^ 2`. -/
@[simp]
theorem dyadicPlaceFamily_alphaSharp (n : ℕ) (z : ℂ) :
    dyadicPlaceFamily.alphaSharp n z = (‖z‖ : ℂ) ^ 2 := by
  rw [PlacePeriodFamily.alphaSharp_def, dyadicPlaceFamily_eulerFactorRatio,
    dyadicPlaceFamily_rawPeriod]
  rw [← mul_assoc, inv_mul_cancel₀ (dyadicEulerFactorRatio_ne_zero n), one_mul]

/-- Concrete single-place ramified restricted tensor on `dyadicPlaceFamily` (`3` at place `0`). -/
noncomputable def dyadicRamifiedTensor : dyadicPlaceFamily.RestrictedTensor :=
  dyadicPlaceFamily.singlePlaceUpdate dyadicPlaceFamily.sphericalTensor 0 (3 : ℂ)

/-- The non-spherical locus of `dyadicRamifiedTensor` is `{0}`. -/
@[simp]
theorem nonSphericalFinset_dyadicRamifiedTensor :
    dyadicPlaceFamily.nonSphericalFinset dyadicRamifiedTensor = {0} := by
  refine dyadicPlaceFamily.nonSphericalFinset_singlePlaceUpdate_sphericalTensor 0 ?_
  norm_num

/-- Exact evaluation of `globalNormalizedPeriod` on `dyadicRamifiedTensor`. -/
@[simp]
theorem globalNormalizedPeriod_dyadicRamifiedTensor :
    dyadicPlaceFamily.globalNormalizedPeriod dyadicRamifiedTensor.val = 9 := by
  have hunr : ∀ n : ℕ,
      dyadicPlaceFamily.rawPeriod n (dyadicPlaceFamily.sphericalVec n) =
        dyadicPlaceFamily.eulerFactorRatio n := fun n ↦ by simp
  rw [dyadicPlaceFamily.globalNormalizedPeriod_eq_prod_nonSphericalFinset
    dyadicRamifiedTensor hunr dyadicEulerFactorRatio_ne_zero]
  rw [nonSphericalFinset_dyadicRamifiedTensor, Finset.prod_singleton]
  simp [dyadicRamifiedTensor]
  norm_num

/-- Concrete finite-set override witness on `dyadicPlaceFamily` (`Complex.I` at place `2`). -/
noncomputable def dyadicOverrideTensor : dyadicPlaceFamily.RestrictedTensor :=
  dyadicPlaceFamily.finsetOverrideTensor {2} (fun _ ↦ Complex.I)

/-- The non-spherical locus of `dyadicOverrideTensor` is `{2}`. -/
@[simp]
theorem nonSphericalFinset_dyadicOverrideTensor :
    dyadicPlaceFamily.nonSphericalFinset dyadicOverrideTensor = {2} := by
  refine dyadicPlaceFamily.nonSphericalFinset_finsetOverrideTensor_eq {2} (fun _ ↦ Complex.I) ?_
  intro _ _ hI
  have him : Complex.I.im = (1 : ℂ).im := congrArg Complex.im hI
  simp at him

/-- Triadic local Euler ratio $\mathcal{L}_n^\sharp = (1 - 3^{-(n+1)})^{-1}$ ($q_n = 3^{n+1}$). -/
noncomputable def triadicEulerFactorRatio : ℕ → ℂ :=
  primePowerEulerFactorRatio 3 1

/-- Unfold lemma for `triadicEulerFactorRatio`. -/
@[simp]
theorem triadicEulerFactorRatio_apply (n : ℕ) :
    triadicEulerFactorRatio n = (1 - ((3 : ℂ) ^ (n + 1))⁻¹)⁻¹ := by
  simp [triadicEulerFactorRatio]

/-- Pointwise nonvanishing of `triadicEulerFactorRatio`. -/
theorem triadicEulerFactorRatio_ne_zero (n : ℕ) :
    triadicEulerFactorRatio n ≠ 0 :=
  primePowerEulerFactorRatio_ne_zero (by decide : 2 ≤ 3) (le_refl 1) n

/-- Sesquilinear local pairing
$(z, w) \mapsto \mathcal{L}_{n,\mathrm{tr}}^\sharp \overline{z} w$. -/
noncomputable def triadicSesquilinear (n : ℕ) (z w : ℂ) : ℂ :=
  triadicEulerFactorRatio n * (starRingEnd ℂ z * w)

/-- Unfold lemma for `triadicSesquilinear`. -/
@[simp]
theorem triadicSesquilinear_apply (n : ℕ) (z w : ℂ) :
    triadicSesquilinear n z w = triadicEulerFactorRatio n * (starRingEnd ℂ z * w) :=
  rfl

/-- Second concrete infinite-place `PlacePeriodFamily` over `ℕ` with $q_n = 3^{n+1}$. -/
noncomputable def triadicPlaceFamily : PlacePeriodFamily ℕ (fun _ ↦ ℂ) :=
  PlacePeriodFamily.ofSesquilinear triadicSesquilinear triadicEulerFactorRatio (fun _ ↦ 1)

/-- Explicit raw period formula for `triadicPlaceFamily`. -/
@[simp]
theorem triadicPlaceFamily_rawPeriod (n : ℕ) (z : ℂ) :
    triadicPlaceFamily.rawPeriod n z = triadicEulerFactorRatio n * (‖z‖ : ℂ) ^ 2 := by
  simp only [triadicPlaceFamily, PlacePeriodFamily.ofSesquilinear_rawPeriod,
    triadicSesquilinear_apply]
  rw [mul_comm (starRingEnd ℂ z) z, Complex.mul_conj']

/-- Euler ratio projection of `triadicPlaceFamily`. -/
@[simp]
theorem triadicPlaceFamily_eulerFactorRatio (n : ℕ) :
    triadicPlaceFamily.eulerFactorRatio n = triadicEulerFactorRatio n :=
  rfl

/-- Spherical vector projection of `triadicPlaceFamily`. -/
@[simp]
theorem triadicPlaceFamily_sphericalVec (n : ℕ) :
    triadicPlaceFamily.sphericalVec n = 1 :=
  rfl

/-- Normalized local period of `triadicPlaceFamily` equals `(‖z‖ : ℂ) ^ 2`. -/
@[simp]
theorem triadicPlaceFamily_alphaSharp (n : ℕ) (z : ℂ) :
    triadicPlaceFamily.alphaSharp n z = (‖z‖ : ℂ) ^ 2 := by
  rw [PlacePeriodFamily.alphaSharp_def, triadicPlaceFamily_eulerFactorRatio,
    triadicPlaceFamily_rawPeriod]
  rw [← mul_assoc, inv_mul_cancel₀ (triadicEulerFactorRatio_ne_zero n), one_mul]

/-- Concrete two-place ramified tensor on `triadicPlaceFamily` (`2` at `0` and `2 * I` at `1`). -/
noncomputable def triadicOverrideTensor : triadicPlaceFamily.RestrictedTensor :=
  triadicPlaceFamily.finsetOverrideTensor {0, 1}
    (fun n ↦ if n = 0 then (2 : ℂ) else 2 * Complex.I)

/-- The non-spherical locus of `triadicOverrideTensor` is `{0, 1}`. -/
@[simp]
theorem nonSphericalFinset_triadicOverrideTensor :
    triadicPlaceFamily.nonSphericalFinset triadicOverrideTensor = {0, 1} := by
  refine triadicPlaceFamily.nonSphericalFinset_finsetOverrideTensor_eq {0, 1}
    (fun n ↦ if n = 0 then (2 : ℂ) else 2 * Complex.I) ?_
  intro n _
  rw [triadicPlaceFamily_sphericalVec]
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    intro hI
    have him : (2 * Complex.I).im = (1 : ℂ).im := congrArg Complex.im hI
    simp at him

/-- Exact evaluation of `globalNormalizedPeriod` on `triadicOverrideTensor` (`4 * 4 = 16`). -/
@[simp]
theorem globalNormalizedPeriod_triadicOverrideTensor :
    triadicPlaceFamily.globalNormalizedPeriod triadicOverrideTensor.val = 16 := by
  have hunr : ∀ n : ℕ,
      triadicPlaceFamily.rawPeriod n (triadicPlaceFamily.sphericalVec n) =
        triadicPlaceFamily.eulerFactorRatio n := fun n ↦ by simp
  rw [triadicPlaceFamily.globalNormalizedPeriod_eq_prod_nonSphericalFinset
    triadicOverrideTensor hunr triadicEulerFactorRatio_ne_zero]
  rw [nonSphericalFinset_triadicOverrideTensor, Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
  simp [triadicOverrideTensor]
  norm_num

/-- Second concrete single-place update witness on `triadicPlaceFamily`. -/
noncomputable def triadicSingleTensor : triadicPlaceFamily.RestrictedTensor :=
  triadicPlaceFamily.singlePlaceUpdate triadicPlaceFamily.sphericalTensor 1 (2 : ℂ)

/-- The non-spherical locus of `triadicSingleTensor` is `{1}`. -/
@[simp]
theorem nonSphericalFinset_triadicSingleTensor :
    triadicPlaceFamily.nonSphericalFinset triadicSingleTensor = {1} := by
  refine triadicPlaceFamily.nonSphericalFinset_singlePlaceUpdate_sphericalTensor 1 ?_
  norm_num

/-- Place system over `ℕ` with uncalibrated raw spherical periods
$I_n(x_{n,0}) = 2 \mathcal{L}_n^\sharp$. -/
noncomputable def uncalibratedPlaceFamily : PlacePeriodFamily ℕ (fun _ ↦ ℂ) where
  rawPeriod n z := 2 * dyadicEulerFactorRatio n * (‖z‖ : ℂ) ^ 2
  eulerFactorRatio n := dyadicEulerFactorRatio n
  sphericalVec _ := 1

/-- Normalized spherical period of `uncalibratedPlaceFamily` equals `2` at every place. -/
@[simp]
theorem uncalibratedPlaceFamily_alphaSharp_spherical (n : ℕ) :
    uncalibratedPlaceFamily.alphaSharp n (uncalibratedPlaceFamily.sphericalVec n) = 2 := by
  simp only [PlacePeriodFamily.alphaSharp_def, uncalibratedPlaceFamily,
    norm_one, Complex.ofReal_one, one_pow, mul_one]
  rw [mul_comm (2 : ℂ) (dyadicEulerFactorRatio n), ← mul_assoc,
    inv_mul_cancel₀ (dyadicEulerFactorRatio_ne_zero n), one_mul]

/-- **Calibration Sharpness Counterexample**: omitting the almost-everywhere spherical calibration
$I_n(x_{n,0}) = \mathcal{L}_n^\sharp$ destroys multipliability of
$\prod'_n \alpha_n^\sharp(x_{n,0})$ on `sphericalTensor`. -/
theorem not_multipliable_alphaSharp_without_calibration :
    ¬ Multipliable (fun n : ℕ ↦
      uncalibratedPlaceFamily.alphaSharp n (uncalibratedPlaceFamily.sphericalTensor.val n)) := by
  simp only [PlacePeriodFamily.sphericalTensor_val,
    uncalibratedPlaceFamily_alphaSharp_spherical]
  intro hmul
  have htend :
      Tendsto (fun N : ℕ ↦ ∏ _n ∈ Finset.range N, (2 : ℂ))
        atTop (nhds (∏' _n : ℕ, (2 : ℂ))) :=
    hmul.hasProd.tendsto_prod_nat
  simp only [Finset.prod_const, Finset.card_range] at htend
  have hre :
      Tendsto (fun N : ℕ ↦ (((2 : ℂ) ^ N).re))
        atTop (nhds ((∏' _n : ℕ, (2 : ℂ)).re)) :=
    (Complex.continuous_re.tendsto _).comp htend
  have hpow_re : (fun N : ℕ ↦ (((2 : ℂ) ^ N).re)) = (fun N : ℕ ↦ (2 : ℝ) ^ N) := by
    ext N
    have hcast : ((2 : ℂ) ^ N) = Complex.ofReal ((2 : ℝ) ^ N) := by simp
    rw [hcast, Complex.ofReal_re]
  rw [hpow_re] at hre
  have hlt : ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ N < (∏' _n : ℕ, (2 : ℂ)).re + 1 :=
    hre.eventually (gt_mem_nhds (lt_add_one _))
  rw [Filter.eventually_atTop] at hlt
  obtain ⟨N₀, hN₀⟩ := hlt
  let L : ℝ := (∏' _n : ℕ, (2 : ℂ)).re
  let M : ℕ := max N₀ (Nat.ceil L + 1)
  have hM_lt : (2 : ℝ) ^ M < L + 1 := hN₀ M (le_max_left _ _)
  have hM_lt_pow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
  have hceil : L + 1 ≤ (M : ℝ) := by
    have h1 : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have h2 : (Nat.ceil L : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast le_max_right N₀ (Nat.ceil L + 1)
    linarith
  linarith

end CoreWitnessesAndSharpness

end UnitaryShimura.FactorizableBesselSquare.NormalizedPeriod
