module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Tactic

/-!
# Aitchison Simplex Geometry, Log-Ratio Transformations, and Contrast Matrices

This module develops the Aitchison Hilbert-space geometry of the open $\kappa$-simplex of strictly
positive compositions over an arbitrary finite index set $\iota$, together with the centred
log-ratio ($\mathrm{clr}$) and isometric log-ratio ($\mathrm{ilr}$) coordinate transformations and
explicit Helmert contrast matrices:

1. **Closure operator and open $\kappa$-simplex (`closure`, `Simplex`, `mkOfClosure`)**:
   scale-invariant normalization $\mathcal{C}_\kappa(x)_i = \kappa x_i / \sum_j x_j$ built on
   `TauCeti.Probability.dirichletNormalize`, the bundled open $\kappa$-simplex
   $\mathcal{S}^\iota_\kappa$, and its specialization at $\kappa = 1$ to `StdSimplex ℝ ι`.
2. **Zero-sum hyperplane, geometric mean, and centred log-ratio (`zeroSumSubmodule`, `geomMean`,
   `clr`, `clrInv`)**: the closed zero-sum subspace
   $\{v \in \mathbb{R}^\iota \mid \sum_i v_i = 0\}$,
   the geometric mean $g(x) = \exp(\frac{1}{|\iota|}\sum_i \log x_i) = (\prod_i x_i)^{1/|\iota|}$,
   the centred log-ratio map $\mathrm{clr}(x)_i = \log(x_i / g(x))$, and mutual inversion between
   `clr` and exponential closure `clrInv`.
3. **Aitchison vector-space and Hilbert-space structure on `Simplex ι κ`**: perturbation (`+`),
   uniform neutral composition (`0`), inverse perturbation (`-`), real powering (`•`), the pairwise
   log-ratio Aitchison inner product `aitchisonInner`, its identity with the Euclidean inner product
   of $\mathrm{clr}$ images, complete `InnerProductSpace ℝ` instances, and the bundled linear
   isometric equivalence `clrLinearIsometryEquiv` onto `zeroSumSubmodule ι`.
4. **Contrast matrices, Helmert matrices, and isometric log-ratio (`IsContrastMatrix`,
   `helmertMatrix`, `ilr`, `ilrInv`, `simplexBasisElem`, `ilrLinearIsometryEquiv`)**: contrast
   identities $V V^\top = I_p$ and $V^\top V = I_\iota - |\iota|^{-1} J$, zero row sums and
   dimension relation $|\iota| = p + 1$, the explicit $p \times (p + 1)$ Helmert contrast matrix,
   orthonormal simplex basis expansions, the linear isometric equivalence onto
   `EuclideanSpace ℝ (Fin p)`, two-part logit alignment, and a concrete three-part benchmark.

## References

* J. Aitchison, *The Statistical Analysis of Compositional Data*, Chapman and Hall, 1986.
* J. Aitchison, *Simplicial inference*, in *Algebraic Methods in Statistics and Probability*,
  Contemporary Mathematics, vol. 287, American Mathematical Society, 2001, pp. 1–22.
* J. J. Egozcue, V. Pawlowsky-Glahn, G. Mateu-Figueras, and C. Barceló-Vidal, *Isometric logratio
  transformations for compositional data analysis*, Mathematical Geology 35 (2003), 279–300.

## Main declarations

* `Statistics.Compositional.closure`, `Statistics.Compositional.Simplex`,
  `Statistics.Compositional.mkOfClosure`, `Statistics.Compositional.Simplex.toStdSimplex`,
  `Statistics.Compositional.Simplex.ofStdSimplex`.
* `Statistics.Compositional.zeroSumSubmodule`, `Statistics.Compositional.geomMean`,
  `Statistics.Compositional.clr`, `Statistics.Compositional.clrMemZeroSum`,
  `Statistics.Compositional.clrInv`.
* `Statistics.Compositional.aitchisonInner`,
  `Statistics.Compositional.instAddCommGroupSimplex`,
  `Statistics.Compositional.instNormedAddCommGroupSimplex`,
  `Statistics.Compositional.instInnerProductSpaceSimplex`,
  `Statistics.Compositional.clrLinearIsometryEquiv`,
  `Statistics.Compositional.instCompleteSpaceSimplex`.
* `Statistics.Compositional.IsContrastMatrix`, `Statistics.Compositional.helmertMatrix`,
  `Statistics.Compositional.isContrastMatrix_helmertMatrix`, `Statistics.Compositional.ilr`,
  `Statistics.Compositional.ilrInv`, `Statistics.Compositional.simplexBasisElem`,
  `Statistics.Compositional.ilrLinearIsometryEquiv`,
  `Statistics.Compositional.ilr_helmertMatrix_one_apply`,
  `Statistics.Compositional.fin3BenchmarkComp`.
-/

public section

open Convexity
open scoped BigOperators Matrix

namespace Statistics.Compositional

/-! ### 1. Closure operator and open $\kappa$-simplex -/

section Closure

variable {ι : Type*} [Fintype ι]

/-- The compositional closure operator $\mathcal{C}_\kappa(x)_i = \kappa x_i / \sum_j x_j$, scaling
a vector `x : ι → ℝ` so that its coordinates sum to `κ` whenever the coordinate total is nonzero. -/
noncomputable def closure (κ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ κ * TauCeti.Probability.dirichletNormalize x i

theorem closure_def (κ : ℝ) (x : ι → ℝ) :
    closure κ x = fun i ↦ κ * TauCeti.Probability.dirichletNormalize x i := by rfl

@[simp]
theorem closure_apply (κ : ℝ) (x : ι → ℝ) (i : ι) :
    closure κ x i = κ * (x i / ∑ j, x j) := by
  simp [closure, TauCeti.Probability.dirichletNormalize_apply]

/-- At unit closure constant `κ = 1`, `closure 1 x` coincides coordinatewise with
`TauCeti.Probability.dirichletNormalize x`. -/
theorem closure_one_eq_dirichletNormalize (x : ι → ℝ) :
    closure 1 x = (TauCeti.Probability.dirichletNormalize x).ofLp := by
  ext i; simp [closure]

/-- Every coordinate of `closure κ x` is strictly positive when `0 < κ` and every coordinate of `x`
is strictly positive on a nonempty index type. -/
theorem closure_pos [Nonempty ι] {κ : ℝ} (hκ : 0 < κ) {x : ι → ℝ} (hx : ∀ i, 0 < x i) (i : ι) :
    0 < closure κ x i := by
  rw [closure_apply]
  exact mul_pos hκ (div_pos (hx i) (Finset.sum_pos (fun j _ ↦ hx j) Finset.univ_nonempty))

/-- Whenever `∑ j, x j ≠ 0`, the coordinates of `closure κ x` sum to `κ`. -/
theorem sum_closure {κ : ℝ} {x : ι → ℝ} (hx : ∑ j, x j ≠ 0) : ∑ i, closure κ x i = κ := by
  simp_rw [closure_def]
  rw [← Finset.mul_sum, TauCeti.Probability.sum_dirichletNormalize hx, mul_one]

/-- For a strictly positive vector on a nonempty index type, `∑ i, closure κ x i = κ`. -/
theorem sum_closure_of_pos [Nonempty ι] (κ : ℝ) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ∑ i, closure κ x i = κ :=
  sum_closure (Finset.sum_pos (fun j _ ↦ hx j) Finset.univ_nonempty).ne'

/-- Scale invariance of the closure operator under multiplication by any nonzero scalar `c`. -/
@[simp]
theorem closure_const_mul (κ : ℝ) {c : ℝ} (hc : c ≠ 0) (x : ι → ℝ) :
    closure κ (fun i ↦ c * x i) = closure κ x := by
  ext i; simp [closure, TauCeti.Probability.dirichletNormalize_const_mul hc]

end Closure

/-- The open $\kappa$-simplex $\mathcal{S}^\iota_\kappa$ of strictly positive compositions over `ι`
whose parts sum to `κ`. -/
@[ext]
structure Simplex (ι : Type*) [Fintype ι] (κ : ℝ) where
  /-- Underlying coordinate function of a composition in the open `κ`-simplex. -/
  val : ι → ℝ
  /-- Strict positivity of every part. -/
  pos : ∀ i, 0 < val i
  /-- Closure constraint that the parts sum to `κ`. -/
  sum_eq : ∑ i, val i = κ

attribute [coe] Simplex.val

/-- Function coercion evaluating a composition `x : Simplex ι κ` at part `i : ι`. -/
instance instCoeFunSimplex (ι : Type*) [Fintype ι] (κ : ℝ) :
    CoeFun (Simplex ι κ) (fun _ ↦ ι → ℝ) where
  coe := Simplex.val

section SimplexProps

variable {ι : Type*} [Fintype ι]

namespace Simplex

variable {κ : ℝ}

@[simp]
theorem val_mk (v : ι → ℝ) (hpos : ∀ i, 0 < v i) (hsum : ∑ i, v i = κ) :
    (Simplex.mk v hpos hsum : ι → ℝ) = v := by rfl

/-- Every coordinate `x i` of `x : Simplex ι κ` is strictly positive. -/
theorem pos_apply (x : Simplex ι κ) (i : ι) : 0 < x i := x.pos i

/-- Every coordinate `x i` of `x : Simplex ι κ` is nonnegative. -/
theorem nonneg_apply (x : Simplex ι κ) (i : ι) : 0 ≤ x i := (x.pos i).le

/-- Every coordinate `x i` of `x : Simplex ι κ` is nonzero. -/
theorem ne_zero_apply (x : Simplex ι κ) (i : ι) : x i ≠ 0 := (x.pos i).ne'

@[simp]
theorem sum_coe (x : Simplex ι κ) : ∑ i, x i = κ := x.sum_eq

/-- If `Simplex ι κ` is inhabited on a nonempty index type, then `0 < κ`. -/
theorem kappa_pos [Nonempty ι] (x : Simplex ι κ) : 0 < κ := by
  rw [← x.sum_coe]
  exact Finset.sum_pos (fun i _ ↦ x.pos_apply i) Finset.univ_nonempty

/-- Applying `closure κ` to any already-closed composition `x : Simplex ι κ` returns `x`. -/
@[simp]
theorem closure_coe (x : Simplex ι κ) : closure κ (x : ι → ℝ) = x := by
  ext i
  have : Nonempty ι := ⟨i⟩
  rw [closure_apply, x.sum_coe, mul_div_cancel₀ _ (x.kappa_pos).ne']

/-- Embedding of a unit-sum open composition `x : Simplex ι 1` into `StdSimplex ℝ ι`. -/
noncomputable def toStdSimplex (x : Simplex ι 1) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm (x : ι → ℝ)
  nonneg i := by simp [x.nonneg_apply i]
  total := by simp [Finsupp.sum_fintype, x.sum_coe]

@[simp]
theorem toStdSimplex_weights_apply (x : Simplex ι 1) (i : ι) :
    (x.toStdSimplex.weights : ι → ℝ) i = x i := by rfl

/-- Every element of `Simplex ι 1` lies in the weight image of `StdSimplex ℝ ι`. -/
theorem coe_mem_range_stdSimplex (x : Simplex ι 1) :
    (x : ι → ℝ) ∈ Set.range (fun p : StdSimplex ℝ ι ↦ (p.weights : ι → ℝ)) :=
  ⟨x.toStdSimplex, funext (toStdSimplex_weights_apply x)⟩

/-- Construct an element of `Simplex ι 1` from a strictly positive point of `StdSimplex ℝ ι`. -/
def ofStdSimplex (p : StdSimplex ℝ ι) (hpos : ∀ i, 0 < p.weights i) : Simplex ι 1 :=
  ⟨p.weights, hpos, p.total_of_fintype⟩

@[simp]
theorem ofStdSimplex_apply (p : StdSimplex ℝ ι) (hpos : ∀ i, 0 < p.weights i) (i : ι) :
    ofStdSimplex p hpos i = p.weights i := by rfl

end Simplex

/-- Construct a composition in `Simplex ι κ` by applying `closure κ` to a strictly positive vector
`x : ι → ℝ`. -/
noncomputable def mkOfClosure {κ : ℝ} (hκ : 0 < κ) [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    Simplex ι κ where
  val := closure κ x
  pos := closure_pos hκ hx
  sum_eq := sum_closure_of_pos κ hx

theorem mkOfClosure_def {κ : ℝ} (hκ : 0 < κ) [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    (mkOfClosure hκ x hx : ι → ℝ) = closure κ x := by rfl

@[simp]
theorem mkOfClosure_apply {κ : ℝ} (hκ : 0 < κ) [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    (i : ι) : mkOfClosure hκ x hx i = closure κ x i := by rfl

end SimplexProps

/-! ### 2. Centred log-ratio (`clr`) and zero-sum hyperplane -/

section ClrAndZeroSum

/-- The closed hyperplane `{v : EuclideanSpace ℝ ι | ∑ i, v i = 0}` defined as the kernel of the
coordinate-sum linear functional. -/
noncomputable def zeroSumSubmodule (ι : Type*) [Fintype ι] : Submodule ℝ (EuclideanSpace ℝ ι) :=
  LinearMap.ker (∑ i : ι, EuclideanSpace.projₗ i)

theorem zeroSumSubmodule_def (ι : Type*) [Fintype ι] :
    zeroSumSubmodule ι = LinearMap.ker (∑ i : ι, EuclideanSpace.projₗ i) := by rfl

@[simp]
theorem mem_zeroSumSubmodule {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι} :
    v ∈ zeroSumSubmodule ι ↔ ∑ i, v i = 0 := by
  simp [zeroSumSubmodule]

variable {ι : Type*} [Fintype ι] {κ : ℝ}

/-- The geometric mean $g(x) = \exp\!\left(\frac{1}{|\iota|} \sum_{i \in \iota} \log x_i\right)$ of
a composition `x : Simplex ι κ`. -/
noncomputable def geomMean (x : Simplex ι κ) : ℝ :=
  Real.exp ((∑ i, Real.log (x i)) / Fintype.card ι)

theorem geomMean_def (x : Simplex ι κ) :
    geomMean x = Real.exp ((∑ i, Real.log (x i)) / Fintype.card ι) := by rfl

/-- The geometric mean of any composition in `Simplex ι κ` is strictly positive. -/
theorem geomMean_pos (x : Simplex ι κ) : 0 < geomMean x := Real.exp_pos _

theorem geomMean_ne_zero (x : Simplex ι κ) : geomMean x ≠ 0 := (geomMean_pos x).ne'

theorem log_geomMean (x : Simplex ι κ) :
    Real.log (geomMean x) = (∑ i, Real.log (x i)) / Fintype.card ι := Real.log_exp _

/-- Identification of `geomMean x` with the $|\iota|$-th root of the coordinate product
$(\prod_i x_i)^{1 / |\iota|}$. -/
theorem geomMean_eq_rpow_prod (x : Simplex ι κ) :
    geomMean x = (∏ i, x i) ^ ((Fintype.card ι : ℝ)⁻¹) := by
  have hprod : 0 < ∏ i, x i := Finset.prod_pos fun i _ ↦ x.pos_apply i
  rw [Real.rpow_def_of_pos hprod, Real.log_prod fun i _ ↦ x.ne_zero_apply i, geomMean_def,
    div_eq_mul_inv]

/-- The centred log-ratio ($\mathrm{clr}$) transformation mapping `x : Simplex ι κ` into
`EuclideanSpace ℝ ι` via $\mathrm{clr}(x)_i = \log(x_i / g(x))$. -/
noncomputable def clr (x : Simplex ι κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ Real.log (x i / geomMean x))

theorem clr_def (x : Simplex ι κ) :
    clr x = WithLp.toLp 2 (fun i ↦ Real.log (x i / geomMean x)) := by rfl

@[simp]
theorem clr_apply (x : Simplex ι κ) (i : ι) :
    clr x i = Real.log (x i / geomMean x) := by rfl

/-- Additive centering representation
$\mathrm{clr}(x)_i = \log x_i - \frac{1}{|\iota|} \sum_j \log x_j$. -/
theorem clr_apply_eq_log_sub_mean (x : Simplex ι κ) (i : ι) :
    clr x i = Real.log (x i) - (∑ j, Real.log (x j)) / Fintype.card ι := by
  rw [clr_apply, Real.log_div (x.ne_zero_apply i) (geomMean_ne_zero x), log_geomMean]

/-- Scale-invariant formula for `clr (mkOfClosure hκ x hx)` directly in terms of the unnormalized
positive coordinates `x`. -/
theorem clr_mkOfClosure (hκ : 0 < κ) [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 < x i) (i : ι) :
    clr (mkOfClosure hκ x hx) i =
      Real.log (x i) - (∑ j, Real.log (x j)) / Fintype.card ι := by
  rw [clr_apply_eq_log_sub_mean]
  have hsum : 0 < ∑ k, x k := Finset.sum_pos (fun k _ ↦ hx k) Finset.univ_nonempty
  have hc : κ / ∑ k, x k ≠ 0 := (div_pos hκ hsum).ne'
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlog : ∀ j, Real.log (mkOfClosure hκ x hx j) =
      Real.log (κ / ∑ k, x k) + Real.log (x j) := by
    intro j
    have hmul : mkOfClosure hκ x hx j = (κ / ∑ k, x k) * x j := by
      rw [mkOfClosure_apply, closure_apply]; ring
    rw [hmul, Real.log_mul hc (hx j).ne']
  simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hcard]
  ring

/-- The coordinates of `clr x` always sum to zero. -/
theorem sum_clr [Nonempty ι] (x : Simplex ι κ) : ∑ i, clr x i = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [clr_apply_eq_log_sub_mean]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hcard, sub_self]

/-- `clr x` bundled as an element of the closed zero-sum hyperplane `zeroSumSubmodule ι`. -/
noncomputable def clrMemZeroSum [Nonempty ι] (x : Simplex ι κ) : zeroSumSubmodule ι :=
  ⟨clr x, mem_zeroSumSubmodule.mpr (sum_clr x)⟩

theorem clrMemZeroSum_def [Nonempty ι] (x : Simplex ι κ) :
    clrMemZeroSum x = ⟨clr x, mem_zeroSumSubmodule.mpr (sum_clr x)⟩ := by rfl

@[simp]
theorem coe_clrMemZeroSum [Nonempty ι] (x : Simplex ι κ) :
    (clrMemZeroSum x : EuclideanSpace ℝ ι) = clr x := by rfl

/-- Inverse centred log-ratio map $\mathrm{clr}^{-1}_\kappa(v) = \mathcal{C}_\kappa(\exp(v))$. -/
noncomputable def clrInv (hκ : 0 < κ) [Nonempty ι] (v : EuclideanSpace ℝ ι) : Simplex ι κ :=
  mkOfClosure hκ (fun i ↦ Real.exp (v i)) (fun i ↦ Real.exp_pos (v i))

theorem clrInv_def (hκ : 0 < κ) [Nonempty ι] (v : EuclideanSpace ℝ ι) :
    clrInv hκ v = mkOfClosure hκ (fun i ↦ Real.exp (v i)) (fun i ↦ Real.exp_pos (v i)) := by rfl

@[simp]
theorem clrInv_apply (hκ : 0 < κ) [Nonempty ι] (v : EuclideanSpace ℝ ι) (i : ι) :
    clrInv hκ v i = closure κ (fun j ↦ Real.exp (v j)) i := by rfl

/-- Left-inverse identity $\mathrm{clr}^{-1}_\kappa(\mathrm{clr}(x)) = x$ on `Simplex ι κ`. -/
@[simp]
theorem clrInv_clr (hκ : 0 < κ) [Nonempty ι] (x : Simplex ι κ) : clrInv hκ (clr x) = x := by
  ext i
  have hfun : (fun j ↦ Real.exp (clr x j)) = fun j ↦ (geomMean x)⁻¹ * x j := by
    ext j
    rw [clr_apply, Real.exp_log (div_pos (x.pos_apply j) (geomMean_pos x)), div_eq_inv_mul]
  rw [clrInv_apply, hfun, closure_const_mul κ (inv_ne_zero (geomMean_ne_zero x)), x.closure_coe]

/-- Right-inverse identity $\mathrm{clr}(\mathrm{clr}^{-1}_\kappa(v)) = v$ for every zero-sum
vector `v : EuclideanSpace ℝ ι`. -/
theorem clr_clrInv_of_sum_eq_zero (hκ : 0 < κ) [Nonempty ι] {v : EuclideanSpace ℝ ι}
    (hv : ∑ i, v i = 0) : clr (clrInv hκ v) = v := by
  ext i
  rw [clrInv_def, clr_mkOfClosure]
  simp_rw [Real.log_exp]
  rw [hv, zero_div, sub_zero]

/-- The centred log-ratio map `clr` is injective on `Simplex ι κ`. -/
theorem clr_injective [Nonempty ι] : Function.Injective (clr (ι := ι) (κ := κ)) := by
  intro x y hxy
  have hκ : 0 < κ := x.kappa_pos
  rw [← clrInv_clr hκ x, ← clrInv_clr hκ y, hxy]

end ClrAndZeroSum

/-! ### 3. Aitchison vector-space and Hilbert-space structure on `Simplex ι κ` -/

section AitchisonHilbert

variable {ι : Type*} [Fintype ι] {κ : ℝ}

/-- The Aitchison inner product on `Simplex ι κ`, defined directly via the pairwise log-ratio
double sum
$\langle x, y \rangle_A = \frac{1}{2|\iota|} \sum_{l, k} \log(x_l / x_k) \log(y_l / y_k)$. -/
noncomputable def aitchisonInner (x y : Simplex ι κ) : ℝ :=
  (1 / (2 * (Fintype.card ι : ℝ))) *
    ∑ l : ι, ∑ k : ι, Real.log (x l / x k) * Real.log (y l / y k)

theorem aitchisonInner_def (x y : Simplex ι κ) :
    aitchisonInner x y = (1 / (2 * (Fintype.card ι : ℝ))) *
      ∑ l : ι, ∑ k : ι, Real.log (x l / x k) * Real.log (y l / y k) := by rfl

/-- Fundamental identity equating the pairwise log-ratio double sum `aitchisonInner x y` with the
standard Euclidean inner product of `clr x` and `clr y`. -/
theorem aitchisonInner_eq_inner_clr [Nonempty ι] (x y : Simplex ι κ) :
    aitchisonInner x y = @inner ℝ (EuclideanSpace ℝ ι) _ (clr x) (clr y) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlog : ∀ (z : Simplex ι κ) (l k : ι), Real.log (z l / z k) = clr z l - clr z k := by
    intro z l k
    rw [clr_apply_eq_log_sub_mean, clr_apply_eq_log_sub_mean,
      Real.log_div (z.ne_zero_apply l) (z.ne_zero_apply k)]
    ring
  rw [aitchisonInner_def]
  simp_rw [hlog x, hlog y]
  have hsum : ∑ l : ι, ∑ k : ι, (clr x l - clr x k) * (clr y l - clr y k) =
      2 * (Fintype.card ι : ℝ) * ∑ i : ι, clr x i * clr y i := by
    have h1 : ∑ l : ι, ∑ k : ι, (clr x l - clr x k) * (clr y l - clr y k) =
        ∑ l : ι, ∑ k : ι, ((clr x l * clr y l + clr x k * clr y k) -
          (clr x l * clr y k + clr x k * clr y l)) := by
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h1]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hll : ∑ l : ι, ∑ _k : ι, clr x l * clr y l =
        (Fintype.card ι : ℝ) * ∑ i : ι, clr x i * clr y i := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hkk : ∑ _l : ι, ∑ k : ι, clr x k * clr y k =
        (Fintype.card ι : ℝ) * ∑ i : ι, clr x i * clr y i := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlk : ∑ l : ι, ∑ k : ι, clr x l * clr y k = 0 := by
      simp_rw [← Finset.mul_sum, sum_clr y, mul_zero, Finset.sum_const_zero]
    have hkl : ∑ l : ι, ∑ k : ι, clr x k * clr y l = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_clr y, mul_zero, Finset.sum_const_zero]
    rw [hll, hkk, hlk, hkl]; ring
  rw [hsum, one_div, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero hcard), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change clr x i * clr y i = clr y i * star (clr x i)
  rw [star_trivial, mul_comm]

theorem aitchisonInner_symm [Nonempty ι] (x y : Simplex ι κ) :
    aitchisonInner x y = aitchisonInner y x := by
  rw [aitchisonInner_eq_inner_clr, aitchisonInner_eq_inner_clr, real_inner_comm]

theorem aitchisonInner_self_nonneg [Nonempty ι] (x : Simplex ι κ) : 0 ≤ aitchisonInner x x := by
  rw [aitchisonInner_eq_inner_clr]; exact real_inner_self_nonneg

private lemma clr_mul_closure [Nonempty ι] (hκ : 0 < κ) (x y : Simplex ι κ) :
    clr (mkOfClosure hκ (fun i ↦ x i * y i)
      (fun i ↦ mul_pos (x.pos_apply i) (y.pos_apply i))) = clr x + clr y := by
  ext i
  rw [clr_mkOfClosure, PiLp.add_apply, clr_apply_eq_log_sub_mean, clr_apply_eq_log_sub_mean]
  simp_rw [fun j ↦ Real.log_mul (x.ne_zero_apply j) (y.ne_zero_apply j), Finset.sum_add_distrib,
    add_div]
  ring

private lemma clr_unif [Nonempty ι] (hκ : 0 < κ)
    (hsum : ∑ _i : ι, κ / Fintype.card ι = κ) :
    clr (⟨fun _ ↦ κ / Fintype.card ι,
      fun _ ↦ div_pos hκ (Nat.cast_pos.mpr Fintype.card_pos), hsum⟩ : Simplex ι κ) = 0 := by
  ext i
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [clr_apply_eq_log_sub_mean, PiLp.zero_apply]
  change Real.log (κ / Fintype.card ι) -
    (∑ _j : ι, Real.log (κ / Fintype.card ι)) / Fintype.card ι = 0
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard, sub_self]

private lemma clr_inv_closure [Nonempty ι] (hκ : 0 < κ) (x : Simplex ι κ) :
    clr (mkOfClosure hκ (fun i ↦ (x i)⁻¹) (fun i ↦ inv_pos.mpr (x.pos_apply i))) = -clr x := by
  ext i
  rw [clr_mkOfClosure, PiLp.neg_apply, clr_apply_eq_log_sub_mean]
  simp_rw [Real.log_inv, Finset.sum_neg_distrib, neg_div]
  ring

private lemma clr_div_closure [Nonempty ι] (hκ : 0 < κ) (x y : Simplex ι κ) :
    clr (mkOfClosure hκ (fun i ↦ x i / y i)
      (fun i ↦ div_pos (x.pos_apply i) (y.pos_apply i))) = clr x - clr y := by
  ext i
  rw [clr_mkOfClosure, PiLp.sub_apply, clr_apply_eq_log_sub_mean, clr_apply_eq_log_sub_mean]
  simp_rw [fun j ↦ Real.log_div (x.ne_zero_apply j) (y.ne_zero_apply j), Finset.sum_sub_distrib,
    sub_div]
  ring

private lemma clr_rpow_closure [Nonempty ι] (hκ : 0 < κ) (ξ : ℝ) (x : Simplex ι κ) :
    clr (mkOfClosure hκ (fun i ↦ (x i) ^ ξ)
      (fun i ↦ Real.rpow_pos_of_pos (x.pos_apply i) ξ)) = ξ • clr x := by
  ext i
  rw [clr_mkOfClosure, PiLp.smul_apply, smul_eq_mul, clr_apply_eq_log_sub_mean]
  simp_rw [fun j ↦ Real.log_rpow (x.pos_apply j) ξ, ← Finset.mul_sum, mul_div_assoc]
  ring

private lemma sqrt_aitchisonInner_eq_norm_clr [Nonempty ι] (x : Simplex ι κ) :
    Real.sqrt (aitchisonInner x x) = ‖clr x‖ := by
  rw [aitchisonInner_eq_inner_clr, ← norm_eq_sqrt_real_inner]

private lemma sum_nsmul_clr [Nonempty ι] (n : ℕ) (x : Simplex ι κ) :
    ∑ i, (n • clr x) i = 0 := by
  simp_rw [PiLp.smul_apply, ← Finset.smul_sum, sum_clr x, smul_zero]

private lemma sum_zsmul_clr [Nonempty ι] (z : ℤ) (x : Simplex ι κ) :
    ∑ i, (z • clr x) i = 0 := by
  simp_rw [PiLp.smul_apply, ← Finset.smul_sum, sum_clr x, smul_zero]

/-- Aitchison perturbation (`Add`) on `Simplex ι κ` via `x + y = closure κ (x * y)`. -/
noncomputable instance instAddSimplex [Nonempty ι] [Fact (0 < κ)] : Add (Simplex ι κ) where
  add x y := mkOfClosure (Fact.out : 0 < κ) (fun i ↦ x i * y i)
    (fun i ↦ mul_pos (x.pos_apply i) (y.pos_apply i))

/-- Uniform neutral composition (`Zero`) on `Simplex ι κ` with parts `κ / Fintype.card ι`. -/
noncomputable instance instZeroSimplex [Nonempty ι] [Fact (0 < κ)] : Zero (Simplex ι κ) where
  zero := ⟨fun _ ↦ κ / Fintype.card ι,
    fun _ ↦ div_pos (Fact.out : 0 < κ) (Nat.cast_pos.mpr Fintype.card_pos), by
      have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard]⟩

/-- Default inhabited element of `Simplex ι κ` given by the uniform composition `0`. -/
noncomputable instance instInhabitedSimplex [Nonempty ι] [Fact (0 < κ)] :
    Inhabited (Simplex ι κ) := ⟨0⟩

/-- Aitchison inverse perturbation (`Neg`) on `Simplex ι κ` via `-x = closure κ (x⁻¹)`. -/
noncomputable instance instNegSimplex [Nonempty ι] [Fact (0 < κ)] : Neg (Simplex ι κ) where
  neg x := mkOfClosure (Fact.out : 0 < κ) (fun i ↦ (x i)⁻¹)
    (fun i ↦ inv_pos.mpr (x.pos_apply i))

/-- Aitchison difference (`Sub`) on `Simplex ι κ` via `x - y = closure κ (x / y)`. -/
noncomputable instance instSubSimplex [Nonempty ι] [Fact (0 < κ)] : Sub (Simplex ι κ) where
  sub x y := mkOfClosure (Fact.out : 0 < κ) (fun i ↦ x i / y i)
    (fun i ↦ div_pos (x.pos_apply i) (y.pos_apply i))

/-- Natural-number scalar multiplication (`SMul ℕ`) on `Simplex ι κ`. -/
noncomputable instance instNSmulSimplex [Nonempty ι] [Fact (0 < κ)] : SMul ℕ (Simplex ι κ) where
  smul n x := clrInv (Fact.out : 0 < κ) (n • clr x)

/-- Integer scalar multiplication (`SMul ℤ`) on `Simplex ι κ`. -/
noncomputable instance instZSmulSimplex [Nonempty ι] [Fact (0 < κ)] : SMul ℤ (Simplex ι κ) where
  smul z x := clrInv (Fact.out : 0 < κ) (z • clr x)

/-- Real powering (`SMul ℝ`) on `Simplex ι κ` via `ξ • x = closure κ (x ^ ξ)`. -/
noncomputable instance instSMulSimplex [Nonempty ι] [Fact (0 < κ)] : SMul ℝ (Simplex ι κ) where
  smul ξ x := mkOfClosure (Fact.out : 0 < κ) (fun i ↦ (x i) ^ ξ)
    (fun i ↦ Real.rpow_pos_of_pos (x.pos_apply i) ξ)

/-- Inner product instance (`Inner ℝ`) on `Simplex ι κ` given by `aitchisonInner`. -/
noncomputable instance instInnerSimplex : Inner ℝ (Simplex ι κ) where
  inner := aitchisonInner

@[simp]
theorem add_apply [Nonempty ι] [Fact (0 < κ)] (x y : Simplex ι κ) (i : ι) :
    (x + y) i = closure κ (fun j ↦ x j * y j) i := by rfl

theorem coe_add [Nonempty ι] [Fact (0 < κ)] (x y : Simplex ι κ) :
    ((x + y : Simplex ι κ) : ι → ℝ) = closure κ (fun j ↦ x j * y j) := by rfl

@[simp]
theorem zero_apply [Nonempty ι] [Fact (0 < κ)] (i : ι) :
    (0 : Simplex ι κ) i = κ / Fintype.card ι := by rfl

theorem coe_zero [Nonempty ι] [Fact (0 < κ)] :
    ((0 : Simplex ι κ) : ι → ℝ) = fun _ ↦ κ / Fintype.card ι := by rfl

@[simp]
theorem neg_apply [Nonempty ι] [Fact (0 < κ)] (x : Simplex ι κ) (i : ι) :
    (-x) i = closure κ (fun j ↦ (x j)⁻¹) i := by rfl

theorem coe_neg [Nonempty ι] [Fact (0 < κ)] (x : Simplex ι κ) :
    ((-x : Simplex ι κ) : ι → ℝ) = closure κ (fun j ↦ (x j)⁻¹) := by rfl

@[simp]
theorem sub_apply [Nonempty ι] [Fact (0 < κ)] (x y : Simplex ι κ) (i : ι) :
    (x - y) i = closure κ (fun j ↦ x j / y j) i := by rfl

theorem coe_sub [Nonempty ι] [Fact (0 < κ)] (x y : Simplex ι κ) :
    ((x - y : Simplex ι κ) : ι → ℝ) = closure κ (fun j ↦ x j / y j) := by rfl

@[simp]
theorem smul_apply [Nonempty ι] [Fact (0 < κ)] (ξ : ℝ) (x : Simplex ι κ) (i : ι) :
    (ξ • x) i = closure κ (fun j ↦ (x j) ^ ξ) i := by rfl

theorem coe_smul [Nonempty ι] [Fact (0 < κ)] (ξ : ℝ) (x : Simplex ι κ) :
    ((ξ • x : Simplex ι κ) : ι → ℝ) = closure κ (fun j ↦ (x j) ^ ξ) := by rfl

@[simp]
theorem clr_add [Nonempty ι] [Fact (0 < κ)] (x y : Simplex ι κ) : clr (x + y) = clr x + clr y :=
  clr_mul_closure (Fact.out : 0 < κ) x y

@[simp]
theorem clr_zero [Nonempty ι] [Fact (0 < κ)] : clr (0 : Simplex ι κ) = 0 :=
  clr_unif (Fact.out : 0 < κ) _

@[simp]
theorem clr_neg [Nonempty ι] [Fact (0 < κ)] (x : Simplex ι κ) : clr (-x) = -clr x :=
  clr_inv_closure (Fact.out : 0 < κ) x

@[simp]
theorem clr_sub [Nonempty ι] [Fact (0 < κ)] (x y : Simplex ι κ) : clr (x - y) = clr x - clr y :=
  clr_div_closure (Fact.out : 0 < κ) x y

@[simp]
theorem clr_smul [Nonempty ι] [Fact (0 < κ)] (ξ : ℝ) (x : Simplex ι κ) :
    clr (ξ • x) = ξ • clr x :=
  clr_rpow_closure (Fact.out : 0 < κ) ξ x

private lemma clr_nsmul [Nonempty ι] [Fact (0 < κ)] (x : Simplex ι κ) (n : ℕ) :
    clr (n • x) = n • clr x :=
  clr_clrInv_of_sum_eq_zero (Fact.out : 0 < κ) (sum_nsmul_clr n x)

private lemma clr_zsmul [Nonempty ι] [Fact (0 < κ)] (x : Simplex ι κ) (z : ℤ) :
    clr (z • x) = z • clr x :=
  clr_clrInv_of_sum_eq_zero (Fact.out : 0 < κ) (sum_zsmul_clr z x)

/-- Additive commutative group structure on `Simplex ι κ` under Aitchison perturbation (`+`),
uniform neutral composition (`0`), and inverse perturbation (`-`). -/
noncomputable instance instAddCommGroupSimplex [Nonempty ι] [Fact (0 < κ)] :
    AddCommGroup (Simplex ι κ) :=
  clr_injective.addCommGroup clr clr_zero clr_add clr_neg clr_sub
    (by exact clr_nsmul) (by exact clr_zsmul)

/-- Normed additive commutative group structure on `Simplex ι κ` with Aitchison norm
`‖x‖ = √(aitchisonInner x x)` and metric `dist x y = ‖x - y‖`. -/
noncomputable instance instNormedAddCommGroupSimplex [Nonempty ι] [Fact (0 < κ)] :
    NormedAddCommGroup (Simplex ι κ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ Real.sqrt (aitchisonInner x x)
      map_zero' := by rw [sqrt_aitchisonInner_eq_norm_clr, clr_zero, norm_zero]
      neg' := fun x ↦ by
        rw [sqrt_aitchisonInner_eq_norm_clr, sqrt_aitchisonInner_eq_norm_clr, clr_neg, norm_neg]
      add_le' := fun x y ↦ by
        rw [sqrt_aitchisonInner_eq_norm_clr, sqrt_aitchisonInner_eq_norm_clr,
          sqrt_aitchisonInner_eq_norm_clr, clr_add]
        exact norm_add_le (clr x) (clr y)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        rw [sqrt_aitchisonInner_eq_norm_clr, norm_eq_zero] at hx
        exact clr_injective (hx.trans clr_zero.symm) }

@[simp]
theorem inner_eq_aitchisonInner (x y : Simplex ι κ) :
    @inner ℝ (Simplex ι κ) _ x y = aitchisonInner x y := by rfl

theorem inner_eq_inner_clr [Nonempty ι] (x y : Simplex ι κ) :
    @inner ℝ (Simplex ι κ) _ x y = @inner ℝ (EuclideanSpace ℝ ι) _ (clr x) (clr y) :=
  aitchisonInner_eq_inner_clr x y

/-- The Aitchison norm satisfies `‖x‖ = √(aitchisonInner x x)`. -/
theorem norm_eq_sqrt_aitchisonInner [Nonempty ι] [Fact (0 < κ)] (x : Simplex ι κ) :
    ‖x‖ = Real.sqrt (aitchisonInner x x) := by rfl

theorem norm_eq_norm_clr [Nonempty ι] [Fact (0 < κ)] (x : Simplex ι κ) : ‖x‖ = ‖clr x‖ :=
  sqrt_aitchisonInner_eq_norm_clr x

/-- The Aitchison metric satisfies `dist x y = ‖x - y‖`. -/
theorem dist_eq_norm_sub [Nonempty ι] [Fact (0 < κ)] (x y : Simplex ι κ) : dist x y = ‖x - y‖ :=
  dist_eq_norm x y

theorem dist_eq_dist_clr [Nonempty ι] [Fact (0 < κ)] (x y : Simplex ι κ) :
    dist x y = dist (clr x) (clr y) := by
  rw [dist_eq_norm, norm_eq_norm_clr, clr_sub, dist_eq_norm]

/-- Real inner-product space (and `Module ℝ` / `NormedSpace ℝ`) structure on `Simplex ι κ` with
powering `ξ • x = closure κ (x ^ ξ)` and Aitchison inner product `aitchisonInner`. -/
noncomputable instance instInnerProductSpaceSimplex [Nonempty ι] [Fact (0 < κ)] :
    InnerProductSpace ℝ (Simplex ι κ) where
  one_smul x := clr_injective <| by simp
  mul_smul a b x := clr_injective <| by simp [mul_smul]
  smul_zero a := clr_injective <| by simp
  smul_add a x y := clr_injective <| by simp [smul_add]
  add_smul a b x := clr_injective <| by simp [add_smul]
  zero_smul x := clr_injective <| by simp
  norm_smul_le a x := by rw [norm_eq_norm_clr, norm_eq_norm_clr, clr_smul, norm_smul]
  norm_sq_eq_re_inner x := by
    rw [norm_eq_sqrt_aitchisonInner, inner_eq_aitchisonInner]
    simp [Real.sq_sqrt (aitchisonInner_self_nonneg x)]
  conj_inner_symm x y := by simp [aitchisonInner_symm y x]
  add_left x y z := by simp only [inner_eq_inner_clr, clr_add, inner_add_left]
  smul_left x y r := by simp only [inner_eq_inner_clr, clr_smul, inner_smul_left]

/-- Powering a composition by `-1` coincides with Aitchison inverse perturbation `-x`. -/
theorem neg_one_smul_eq_neg [Nonempty ι] [Fact (0 < κ)] (x : Simplex ι κ) :
    (-1 : ℝ) • x = -x := neg_one_smul ℝ x

/-- Bundled linear isometric equivalence between `Simplex ι κ` (equipped with the Aitchison Hilbert
structure) and the zero-sum Euclidean subspace `zeroSumSubmodule ι` via `clr`. -/
noncomputable def clrLinearIsometryEquiv [Nonempty ι] [Fact (0 < κ)] :
    Simplex ι κ ≃ₗᵢ[ℝ] zeroSumSubmodule ι where
  toFun := clrMemZeroSum
  invFun v := clrInv (Fact.out : 0 < κ) (v : EuclideanSpace ℝ ι)
  map_add' x y := Subtype.ext (clr_add x y)
  map_smul' ξ x := Subtype.ext (clr_smul ξ x)
  left_inv x := clrInv_clr (Fact.out : 0 < κ) x
  right_inv v := Subtype.ext
    (clr_clrInv_of_sum_eq_zero (Fact.out : 0 < κ) (mem_zeroSumSubmodule.mp v.2))
  norm_map' x := (norm_eq_norm_clr x).symm

@[simp]
theorem clrLinearIsometryEquiv_apply [Nonempty ι] [Fact (0 < κ)] (x : Simplex ι κ) :
    (clrLinearIsometryEquiv x : EuclideanSpace ℝ ι) = clr x := by rfl

@[simp]
theorem clrLinearIsometryEquiv_symm_apply [Nonempty ι] [Fact (0 < κ)] (v : zeroSumSubmodule ι) :
    (clrLinearIsometryEquiv (κ := κ)).symm v =
      clrInv (Fact.out : 0 < κ) (v : EuclideanSpace ℝ ι) := by rfl

/-- Completeness of `Simplex ι κ` under the Aitchison metric, making `Simplex ι κ` a real Hilbert
space. -/
instance instCompleteSpaceSimplex [Nonempty ι] [Fact (0 < κ)] : CompleteSpace (Simplex ι κ) :=
  (clrLinearIsometryEquiv (ι := ι) (κ := κ)).toIsometryEquiv.completeSpace

end AitchisonHilbert

/-! ### 4. Contrast / Helmert matrices and isometric log-ratio (`ilr`) -/

section ContrastAndIlr

/-- A matrix `V : Matrix (Fin p) ι ℝ` is a contrast matrix if its rows are orthonormal
(`V * Vᵀ = 1`) and `Vᵀ * V` is the orthogonal projection `1 - (card ι)⁻¹ • J` onto the zero-sum
hyperplane in `ℝ^ι`. -/
def IsContrastMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (V : Matrix (Fin p) ι ℝ) :
    Prop :=
  V * Vᵀ = 1 ∧ Vᵀ * V = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))

theorem isContrastMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (V : Matrix (Fin p) ι ℝ) : IsContrastMatrix V ↔
      V * Vᵀ = 1 ∧ Vᵀ * V = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) :=
  Iff.rfl

theorem isContrastMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} : IsContrastMatrix V ↔
      V * Vᵀ = 1 ∧ Vᵀ * V = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) :=
  Iff.rfl

theorem IsContrastMatrix.mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) : V * Vᵀ = 1 := hV.1

theorem IsContrastMatrix.transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) :
    Vᵀ * V = 1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) := hV.2

/-- Every row of a contrast matrix sums to zero. -/
theorem IsContrastMatrix.row_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (j : Fin p) : ∑ i : ι, V j i = 0 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hones : (Vᵀ * V) *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0 := by
      rw [hV.2]
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard, sub_self, Pi.zero_apply]
    have hv : V *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0 := by
      calc
        V *ᵥ (fun _ : ι ↦ (1 : ℝ)) = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ (V *ᵥ fun _ ↦ 1) := by
          rw [Matrix.one_mulVec]
        _ = (V * Vᵀ) *ᵥ (V *ᵥ fun _ ↦ 1) := by rw [hV.1]
        _ = V *ᵥ ((Vᵀ * V) *ᵥ fun _ ↦ 1) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hones, Matrix.mulVec_zero]
    simpa [Matrix.mulVec, dotProduct] using congrFun hv j

/-- On any nonempty index type `ι`, the row dimension `p` of a contrast matrix satisfies
`Fintype.card ι = p + 1`. -/
theorem IsContrastMatrix.card_eq_add_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p : ℕ} {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) : Fintype.card ι = p + 1 := by
  have htr1 : Matrix.trace (V * Vᵀ) = (p : ℝ) := by rw [hV.1, Matrix.trace_one, Fintype.card_fin]
  have htr2 : Matrix.trace (Vᵀ * V) = (Fintype.card ι : ℝ) - 1 := by
    rw [hV.2, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul]
    simp [Matrix.trace, Matrix.diag, smul_eq_mul]
  have heq : (p : ℝ) = (Fintype.card ι : ℝ) - 1 := by rw [← htr1, Matrix.trace_mul_comm, htr2]
  exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)

/-- The explicit $p \times (p + 1)$ Helmert contrast matrix whose $j$-th row ($0 \le j < p$) has
first $j + 1$ entries $1 / \sqrt{(j + 1)(j + 2)}$, $(j + 1)$-st entry
$-(j + 1) / \sqrt{(j + 1)(j + 2)}$, and remaining entries $0$. -/
noncomputable def helmertMatrix (p : ℕ) : Matrix (Fin p) (Fin (p + 1)) ℝ :=
  Matrix.of fun (j : Fin p) (i : Fin (p + 1)) ↦
    if i.val ≤ j.val then 1 / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ)))
    else if i.val = j.val + 1 then
      -((j.val + 1 : ℝ) / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ))))
    else 0

theorem helmertMatrix_def (p : ℕ) :
    helmertMatrix p = Matrix.of fun (j : Fin p) (i : Fin (p + 1)) ↦
      if i.val ≤ j.val then 1 / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ)))
      else if i.val = j.val + 1 then
        -((j.val + 1 : ℝ) / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ))))
      else 0 := by rfl

@[simp]
theorem helmertMatrix_apply (p : ℕ) (j : Fin p) (i : Fin (p + 1)) :
    helmertMatrix p j i =
      if i.val ≤ j.val then 1 / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ)))
      else if i.val = j.val + 1 then
        -((j.val + 1 : ℝ) / Real.sqrt (((j.val + 1 : ℝ) * (j.val + 2 : ℝ))))
      else 0 := by rfl

private lemma helmertMatrix_succ_castSucc_castSucc {p : ℕ} (j : Fin p) (i : Fin (p + 1)) :
    helmertMatrix (p + 1) j.castSucc i.castSucc = helmertMatrix p j i := by
  simp [helmertMatrix_apply]

private lemma helmertMatrix_succ_castSucc_last {p : ℕ} (j : Fin p) :
    helmertMatrix (p + 1) j.castSucc (Fin.last (p + 1)) = 0 := by
  rw [helmertMatrix_apply, Fin.val_last, Fin.val_castSucc]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

private lemma helmertMatrix_succ_last_castSucc {p : ℕ} (i : Fin (p + 1)) :
    helmertMatrix (p + 1) (Fin.last p) i.castSucc =
      1 / Real.sqrt (((p + 1 : ℝ) * (p + 2 : ℝ))) := by
  rw [helmertMatrix_apply, Fin.val_last, Fin.val_castSucc]
  simp [Nat.le_of_lt_succ i.isLt]

private lemma helmertMatrix_succ_last_last (p : ℕ) :
    helmertMatrix (p + 1) (Fin.last p) (Fin.last (p + 1)) =
      -((p + 1 : ℝ) / Real.sqrt (((p + 1 : ℝ) * (p + 2 : ℝ)))) := by
  rw [helmertMatrix_apply, Fin.val_last, Fin.val_last]
  have h1 : ¬ p + 1 ≤ p := by omega
  simp [h1]

/-- For every `p : ℕ`, `helmertMatrix p` is a valid contrast matrix on `Fin (p + 1)`. -/
theorem isContrastMatrix_helmertMatrix (p : ℕ) : IsContrastMatrix (helmertMatrix p) := by
  induction p with
  | zero =>
    rw [isContrastMatrix_iff]
    refine ⟨by ext j k; exact Fin.elim0 j, ?_⟩
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
  | succ p ih =>
    have hrow : ∀ j : Fin p, ∑ i : Fin (p + 1), helmertMatrix p j i = 0 := ih.row_sum_eq_zero
    have hp1 : (0 : ℝ) < (p + 1 : ℝ) := by positivity
    have hp2 : (0 : ℝ) < (p + 2 : ℝ) := by positivity
    have hsq : Real.sqrt (((p + 1 : ℝ) * (p + 2 : ℝ))) *
        Real.sqrt (((p + 1 : ℝ) * (p + 2 : ℝ))) = (p + 1 : ℝ) * (p + 2 : ℝ) :=
      Real.mul_self_sqrt (mul_pos hp1 hp2).le
    rw [isContrastMatrix_iff]
    constructor
    · ext j k
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_last_castSucc,
            helmertMatrix_succ_last_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Matrix.one_apply_eq]
          rw [div_mul_div_comm, one_mul, neg_mul_neg, div_mul_div_comm, hsq]
          push_cast; field_simp [hp1.ne', hp2.ne']; ring
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_last_castSucc,
            helmertMatrix_succ_castSucc_castSucc, helmertMatrix_succ_castSucc_last, mul_zero,
            add_zero, Matrix.one_apply_ne (Fin.castSucc_ne_last k₀).symm]
          rw [← Finset.mul_sum, hrow k₀, mul_zero]
      · refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_castSucc,
            helmertMatrix_succ_last_castSucc, helmertMatrix_succ_castSucc_last, zero_mul,
            add_zero, Matrix.one_apply_ne (Fin.castSucc_ne_last j₀)]
          rw [← Finset.sum_mul, hrow j₀, zero_mul]
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_castSucc,
            helmertMatrix_succ_castSucc_last, zero_mul, add_zero]
          have hij := congrFun (congrFun ih.1 j₀) k₀
          simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hij
    · ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
      · refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_last, zero_mul,
            Finset.sum_const_zero, zero_add, helmertMatrix_succ_last_last, neg_mul_neg,
            div_mul_div_comm, hsq, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
            Matrix.of_apply, Fintype.card_fin, smul_eq_mul, mul_one]
          push_cast; field_simp [hp1.ne', hp2.ne']; ring
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_last, zero_mul,
            Finset.sum_const_zero, zero_add, helmertMatrix_succ_last_last,
            helmertMatrix_succ_last_castSucc, neg_mul, div_mul_div_comm, mul_one, hsq,
            Matrix.sub_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last b₀).symm,
            Matrix.smul_apply, Matrix.of_apply, Fintype.card_fin, smul_eq_mul]
          push_cast; field_simp [hp1.ne', hp2.ne']; ring
      · refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_last, mul_zero,
            Finset.sum_const_zero, zero_add, helmertMatrix_succ_last_castSucc,
            helmertMatrix_succ_last_last, mul_neg, div_mul_div_comm, one_mul, hsq,
            Matrix.sub_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last a₀), Matrix.smul_apply,
            Matrix.of_apply, Fintype.card_fin, smul_eq_mul, mul_one]
          push_cast; field_simp [hp1.ne', hp2.ne']; ring
        · simp only [Matrix.transpose_apply, helmertMatrix_succ_castSucc_castSucc,
            helmertMatrix_succ_last_castSucc, div_mul_div_comm, one_mul, hsq]
          have hab := congrFun (congrFun ih.2 a₀) b₀
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.of_apply, Fintype.card_fin, smul_eq_mul, mul_one] at hab
          rw [hab]
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Fintype.card_fin,
            smul_eq_mul, mul_one, Matrix.one_apply, Fin.castSucc_inj]
          push_cast
          by_cases h : a₀ = b₀ <;> simp [h] <;> field_simp [hp1.ne', hp2.ne'] <;> ring

variable {ι : Type*} [Fintype ι] {κ : ℝ}

/-- The isometric log-ratio ($\mathrm{ilr}$) transformation associated with a matrix
`V : Matrix (Fin p) ι ℝ`, mapping `x : Simplex ι κ` to `WithLp.toLp 2 (V *ᵥ (clr x).ofLp)`. -/
noncomputable def ilr {p : ℕ} (V : Matrix (Fin p) ι ℝ) (x : Simplex ι κ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (V *ᵥ (clr x).ofLp)

theorem ilr_def {p : ℕ} (V : Matrix (Fin p) ι ℝ) (x : Simplex ι κ) :
    ilr V x = WithLp.toLp 2 (V *ᵥ (clr x).ofLp) := by rfl

@[simp]
theorem ilr_apply {p : ℕ} (V : Matrix (Fin p) ι ℝ) (x : Simplex ι κ) (k : Fin p) :
    ilr V x k = (V *ᵥ (clr x).ofLp) k := by rfl

/-- Row-vector representation `(ilr V x).ofLp = (clr x).ofLp ᵥ* Vᵀ` matching
$\mathrm{clr}(x) V^\top$. -/
theorem ofLp_ilr_eq_vecMul_transpose {p : ℕ} (V : Matrix (Fin p) ι ℝ)
    (x : Simplex ι κ) : (ilr V x).ofLp = (clr x).ofLp ᵥ* Vᵀ := by
  ext k; simp [ilr_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]

@[simp]
theorem ilr_add [Nonempty ι] [Fact (0 < κ)] {p : ℕ} (V : Matrix (Fin p) ι ℝ) (x y : Simplex ι κ) :
    ilr V (x + y) = ilr V x + ilr V y := by
  ext k
  simp [ilr_apply, clr_add, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

@[simp]
theorem ilr_zero [Nonempty ι] [Fact (0 < κ)] {p : ℕ} (V : Matrix (Fin p) ι ℝ) :
    ilr V (0 : Simplex ι κ) = 0 := by ext k; simp [ilr_apply]

@[simp]
theorem ilr_neg [Nonempty ι] [Fact (0 < κ)] {p : ℕ} (V : Matrix (Fin p) ι ℝ) (x : Simplex ι κ) :
    ilr V (-x) = -ilr V x := by
  ext k
  simp [ilr_apply, clr_neg, Matrix.mulVec, dotProduct]

@[simp]
theorem ilr_sub [Nonempty ι] [Fact (0 < κ)] {p : ℕ} (V : Matrix (Fin p) ι ℝ) (x y : Simplex ι κ) :
    ilr V (x - y) = ilr V x - ilr V y := by
  ext k
  simp [ilr_apply, clr_sub, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem ilr_smul [Nonempty ι] [Fact (0 < κ)] {p : ℕ} (V : Matrix (Fin p) ι ℝ) (ξ : ℝ)
    (x : Simplex ι κ) : ilr V (ξ • x) = ξ • ilr V x := by
  ext k
  simp only [ilr_apply, clr_smul, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Inverse isometric log-ratio map
$\mathrm{ilr}^{-1}_V(y) = \mathrm{clr}^{-1}_\kappa(V^\top y)$. -/
noncomputable def ilrInv [Nonempty ι] [Fact (0 < κ)] {p : ℕ} (V : Matrix (Fin p) ι ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : Simplex ι κ :=
  clrInv (Fact.out : 0 < κ) (WithLp.toLp 2 (Vᵀ *ᵥ y.ofLp))

theorem ilrInv_def [Nonempty ι] [Fact (0 < κ)] {p : ℕ} (V : Matrix (Fin p) ι ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    ilrInv (κ := κ) V y = clrInv (Fact.out : 0 < κ) (WithLp.toLp 2 (Vᵀ *ᵥ y.ofLp)) := by rfl

private lemma transpose_mul_mulVec_clr [Nonempty ι] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (x : Simplex ι κ) :
    (Vᵀ * V) *ᵥ (clr x).ofLp = (clr x).ofLp := by
  rw [hV.2]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  change clr x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, clr x j = clr x i
  rw [sum_clr x, mul_zero, sub_zero]

/-- For a contrast matrix `V`, `clr (ilrInv V y)` equals `WithLp.toLp 2 (Vᵀ *ᵥ y.ofLp)`. -/
theorem clr_ilrInv [Nonempty ι] [Fact (0 < κ)] [DecidableEq ι] {p : ℕ} {V : Matrix (Fin p) ι ℝ}
    (hV : IsContrastMatrix V) (y : EuclideanSpace ℝ (Fin p)) :
    clr (ilrInv (κ := κ) V y) = WithLp.toLp 2 (Vᵀ *ᵥ y.ofLp) := by
  apply clr_clrInv_of_sum_eq_zero (Fact.out : 0 < κ)
  change ∑ i : ι, (Vᵀ *ᵥ y.ofLp) i = 0
  simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hV.row_sum_eq_zero, zero_mul, Finset.sum_const_zero]

/-- Right-inverse identity `ilr V (ilrInv V y) = y` for any contrast matrix `V`. -/
theorem ilr_ilrInv [Nonempty ι] [Fact (0 < κ)] [DecidableEq ι] {p : ℕ} {V : Matrix (Fin p) ι ℝ}
    (hV : IsContrastMatrix V) (y : EuclideanSpace ℝ (Fin p)) :
    ilr V (ilrInv (κ := κ) V y) = y := by
  ext k
  rw [ilr_apply, clr_ilrInv (κ := κ) hV, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hV.1,
    Matrix.one_mulVec]

/-- Left-inverse identity `ilrInv V (ilr V x) = x` for any contrast matrix `V`. -/
theorem ilrInv_ilr [Nonempty ι] [Fact (0 < κ)] [DecidableEq ι] {p : ℕ} {V : Matrix (Fin p) ι ℝ}
    (hV : IsContrastMatrix V) (x : Simplex ι κ) : ilrInv V (ilr V x) = x := by
  rw [ilrInv_def, ilr_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, transpose_mul_mulVec_clr hV]
  exact clrInv_clr (Fact.out : 0 < κ) x

/-- The $k$-th simplex basis composition $e_k = \mathrm{clr}^{-1}_\kappa(V_{k, \cdot})$ associated
with row `k` of `V`. -/
noncomputable def simplexBasisElem [Nonempty ι] [Fact (0 < κ)] {p : ℕ} (V : Matrix (Fin p) ι ℝ)
    (k : Fin p) : Simplex ι κ :=
  clrInv (Fact.out : 0 < κ) (WithLp.toLp 2 (V k))

theorem simplexBasisElem_def [Nonempty ι] [Fact (0 < κ)] {p : ℕ} (V : Matrix (Fin p) ι ℝ)
    (k : Fin p) :
    simplexBasisElem (κ := κ) V k = clrInv (Fact.out : 0 < κ) (WithLp.toLp 2 (V k)) := by rfl

/-- For a contrast matrix `V`, `clr (simplexBasisElem V k)` recovers the $k$-th row `V k`. -/
theorem clr_simplexBasisElem [Nonempty ι] [Fact (0 < κ)] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (k : Fin p) :
    clr (simplexBasisElem (κ := κ) V k) = WithLp.toLp 2 (V k) :=
  clr_clrInv_of_sum_eq_zero (Fact.out : 0 < κ) (hV.row_sum_eq_zero k)

/-- Coordinate characterization $\mathrm{ilr}_V(x)_k = \langle x, e_k \rangle_A$ with respect to
the simplex basis element `simplexBasisElem V k`. -/
theorem ilr_apply_eq_inner [Nonempty ι] [Fact (0 < κ)] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (x : Simplex ι κ) (k : Fin p) :
    ilr V x k = @inner ℝ (Simplex ι κ) _ x (simplexBasisElem V k) := by
  rw [inner_eq_inner_clr, clr_simplexBasisElem (κ := κ) hV, PiLp.inner_apply, ilr_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change V k i * clr x i = V k i * star (clr x i)
  rw [star_trivial]

/-- Orthonormality of the simplex basis elements `simplexBasisElem V k` under the Aitchison inner
product when `V` is a contrast matrix. -/
theorem inner_simplexBasisElem [Nonempty ι] [Fact (0 < κ)] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (j k : Fin p) :
    @inner ℝ (Simplex ι κ) _ (simplexBasisElem V j) (simplexBasisElem V k) =
      if j = k then 1 else 0 := by
  rw [inner_eq_inner_clr, clr_simplexBasisElem (κ := κ) hV, clr_simplexBasisElem (κ := κ) hV,
    PiLp.inner_apply]
  have hjk := congrFun (congrFun hV.1 j) k
  rw [Matrix.mul_apply, Matrix.one_apply] at hjk
  rw [← hjk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change V k i * star (V j i) = V j i * Vᵀ i k
  rw [star_trivial, Matrix.transpose_apply, mul_comm]

/-- Orthonormal basis expansion $x = \sum_{k=1}^p \mathrm{ilr}_V(x)_k \bullet e_k$ in
`Simplex ι κ`. -/
theorem eq_sum_ilr_smul_basis [Nonempty ι] [Fact (0 < κ)] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (x : Simplex ι κ) :
    x = ∑ k : Fin p, (ilr V x k) • simplexBasisElem V k := by
  apply clr_injective
  have hlin : ∀ (s : Finset (Fin p)) (i : ι),
      clr (∑ k ∈ s, (ilr V x k) • simplexBasisElem (κ := κ) V k) i =
        ∑ k ∈ s, ilr V x k * clr (simplexBasisElem (κ := κ) V k) i := by
    intro s i
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, clr_zero, PiLp.zero_apply]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, clr_add, PiLp.add_apply, clr_smul, PiLp.smul_apply,
        smul_eq_mul, ih]
  ext i
  rw [hlin Finset.univ i]
  simp_rw [clr_simplexBasisElem (κ := κ) hV]
  have hvt : ∑ k : Fin p, ilr V x k * V k i = ((Vᵀ * V) *ᵥ (clr x).ofLp) i := by
    rw [← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, mul_comm, ilr_apply]
  exact (transpose_mul_mulVec_clr hV x ▸ hvt).symm

/-- Bundled linear isometric equivalence `Simplex ι κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)` induced by
`ilr V` for any contrast matrix `V`. -/
noncomputable def ilrLinearIsometryEquiv [Nonempty ι] [Fact (0 < κ)] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) :
    Simplex ι κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun := ilr V
  invFun := ilrInv V
  map_add' := ilr_add V
  map_smul' := ilr_smul V
  left_inv := ilrInv_ilr hV
  right_inv := ilr_ilrInv hV
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_inner_clr,
      PiLp.inner_apply, PiLp.inner_apply]
    have hdot : (V *ᵥ (clr x).ofLp) ⬝ᵥ (V *ᵥ (clr x).ofLp) =
        (clr x).ofLp ⬝ᵥ (clr x).ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_mul, Matrix.transpose_transpose, transpose_mul_mulVec_clr hV]
    simpa [ilr_apply, dotProduct, sq] using hdot

@[simp]
theorem ilrLinearIsometryEquiv_apply [Nonempty ι] [Fact (0 < κ)] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (x : Simplex ι κ) :
    ilrLinearIsometryEquiv hV x = ilr V x := by rfl

@[simp]
theorem ilrLinearIsometryEquiv_symm_apply [Nonempty ι] [Fact (0 < κ)] [DecidableEq ι] {p : ℕ}
    {V : Matrix (Fin p) ι ℝ} (hV : IsContrastMatrix V) (y : EuclideanSpace ℝ (Fin p)) :
    (ilrLinearIsometryEquiv (κ := κ) hV).symm y = ilrInv (κ := κ) V y := by rfl

/-- Two-part logit alignment (`p = 1`, `Fin 2`): the single Helmert isometric log-ratio coordinate
equals $(1 / \sqrt{2}) \log(x_0 / x_1)$. -/
theorem ilr_helmertMatrix_one_apply (x : Simplex (Fin 2) κ) :
    ilr (helmertMatrix 1) x 0 = (1 / Real.sqrt 2) * Real.log (x 0 / x 1) := by
  rw [ilr_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, clr_apply_eq_log_sub_mean,
    clr_apply_eq_log_sub_mean, Real.log_div (x.ne_zero_apply 0) (x.ne_zero_apply 1)]
  norm_num [helmertMatrix_apply]
  ring

/-! ### 5. Nontriviality and concrete three-part (`Fin 3`, `p = 2`) benchmark -/

/-- Whenever `ι` has at least two distinct parts and `0 < κ`, the open simplex `Simplex ι κ` is
nontrivial. -/
instance instNontrivialSimplex [Nontrivial ι] [Fact (0 < κ)] : Nontrivial (Simplex ι κ) := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  have : Nonempty ι := ⟨i₀⟩
  let v : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else if i = i₁ then -1 else 0)
  have hv : ∑ i, v i = 0 := by
    change ∑ i : ι, (if i = i₀ then (1 : ℝ) else if i = i₁ then -1 else 0) = 0
    rw [Fintype.sum_eq_add i₀ i₁ hne (fun i hi ↦ by simp [hi.1, hi.2])]
    simp [hne.symm]
  refine ⟨0, clrInv (Fact.out : 0 < κ) v, fun h0 ↦ ?_⟩
  have hclr := congrArg (fun z : Simplex ι κ ↦ clr z i₀) h0
  rw [clr_zero, clr_clrInv_of_sum_eq_zero (Fact.out : 0 < κ) hv] at hclr
  simp [v] at hclr

private instance instFactOnePos : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Concrete non-uniform three-part benchmark composition $(1/6, 1/3, 1/2) \in \mathcal{S}^3_1$. -/
noncomputable def fin3BenchmarkComp : Simplex (Fin 3) 1 where
  val := ![1 / 6, 1 / 3, 1 / 2]
  pos i := by fin_cases i <;> norm_num
  sum_eq := by rw [Fin.sum_univ_three]; norm_num

/-- `fin3BenchmarkComp` is distinct from the uniform neutral composition `(1/3, 1/3, 1/3)`. -/
theorem fin3BenchmarkComp_ne_zero : fin3BenchmarkComp ≠ (0 : Simplex (Fin 3) 1) := by
  intro h
  have h0 := congrArg (fun z : Simplex (Fin 3) 1 ↦ z 0) h
  norm_num [fin3BenchmarkComp, zero_apply] at h0

/-- Explicit `clr` coordinates of the three-part benchmark composition `(1/6, 1/3, 1/2)`. -/
theorem clr_fin3BenchmarkComp :
    clr fin3BenchmarkComp 0 = -(Real.log 2 + Real.log 3) / 3 ∧
      clr fin3BenchmarkComp 1 = (2 * Real.log 2 - Real.log 3) / 3 ∧
      clr fin3BenchmarkComp 2 = (2 * Real.log 3 - Real.log 2) / 3 := by
  have h0 : Real.log (fin3BenchmarkComp 0) = -(Real.log 2 + Real.log 3) := by
    change Real.log (1 / 6 : ℝ) = _
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [one_div, Real.log_inv, h6, Real.log_mul (by norm_num) (by norm_num)]
  have h1 : Real.log (fin3BenchmarkComp 1) = -Real.log 3 := by
    change Real.log (1 / 3 : ℝ) = _; rw [one_div, Real.log_inv]
  have h2 : Real.log (fin3BenchmarkComp 2) = -Real.log 2 := by
    change Real.log (1 / 2 : ℝ) = _; rw [one_div, Real.log_inv]
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [clr_apply_eq_log_sub_mean, Fin.sum_univ_three, Fintype.card_fin, h0, h1, h2]
      push_cast; ring

/-- Explicit Helmert `ilr` coordinates of `(1/6, 1/3, 1/2)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem ilr_helmertMatrix_two_fin3BenchmarkComp :
    ilr (helmertMatrix 2) fin3BenchmarkComp 0 = -(Real.log 2 / Real.sqrt 2) ∧
      ilr (helmertMatrix 2) fin3BenchmarkComp 1 = (1 / Real.sqrt 6) * Real.log (2 / 9) := by
  obtain ⟨hc0, hc1, hc2⟩ := clr_fin3BenchmarkComp
  have hlog29 : Real.log (2 / 9 : ℝ) = Real.log 2 - 2 * Real.log 3 := by
    have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h9, Real.log_pow]
    push_cast; ring
  constructor
  · rw [ilr_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc0, hc1, hc2]
    norm_num [helmertMatrix_apply]; ring
  · rw [ilr_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc0, hc1, hc2, hlog29]
    norm_num [helmertMatrix_apply]; ring

end ContrastAndIlr

end Statistics.Compositional
