/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.KlibanovBasis
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Weighted Polynomial–Exponential Orthonormal Bases and Galerkin Derivative Matrices

On any nonempty bounded open interval $(a, b) \subset \mathbb{R}$, Gram–Schmidt orthonormalization
of the shifted polynomial–exponential sequence $\theta \mapsto (\theta - c)^n e^\theta$ ($c \in
\mathbb{R}$, $n \in \mathbb{N}$) in $L^2(a, b)$ produces a smooth orthonormal Hilbert basis
$\Psi_n(\theta) = P_n(\theta) e^\theta$ whose truncated $N \times N$ Galerkin differentiation
matrix $S^{(N)}_{m, n} = \int_a^b \Psi_n'(\theta)\,\Psi_m(\theta)\,d\theta$ is upper triangular
with unit diagonal and therefore satisfies $\det S^{(N)} = 1$ for every truncation order $N \ge 0$,
proved under standard Lean axioms. In contrast, any Galerkin family whose initial mode $\phi_0$ is
constant on $(a, b)$ (such as the standard Fourier cosine basis) produces a singular differentiation
matrix with identically zero first column and $\det T^{(N)} = 0$ for every $N \ge 1$.

## Main definitions

* `PaperLib.EllipticCarleman.polyExpInner`: the exponentially weighted polynomial pairing
  $\langle P, Q \rangle_{a, b, \mathrm{exp}} = \int_a^b P(\theta)\,Q(\theta)\,e^{2\theta}\,d\theta$
  over $(a, b)$.
* `PaperLib.EllipticCarleman.polyExpLpMap`, `PaperLib.EllipticCarleman.polyExpRangeEquiv`: the
  canonical linear embedding $P \mapsto P(\theta) e^\theta$ into $L^2(a, b)$ realizing
  `polyExpInner a b` as the $L^2(a, b)$ inner product.
* `PaperLib.EllipticCarleman.polyExpOrthPoly`: the Gram–Schmidt orthonormal polynomial sequence
  $(P_n)_{n \ge 0}$ on $(a, b)$ with respect to `polyExpInner a b`.
* `PaperLib.EllipticCarleman.polyExpBasis`, `PaperLib.EllipticCarleman.polyExpBasisLp`,
  `PaperLib.EllipticCarleman.polyExpHilbertBasis`: the smooth polynomial–exponential basis
  functions $\Psi_n(\theta) = P_n(\theta) e^\theta$, their $L^2(a, b)$ images, and the bundled
  `HilbertBasis` of $L^2(a, b)$.
* `PaperLib.EllipticCarleman.polyExpDerivMatrix`, `PaperLib.EllipticCarleman.polyExpBasisSign`,
  `PaperLib.EllipticCarleman.klibanovPolyExpBasis`,
  `PaperLib.EllipticCarleman.klibanovDerivMatrix`: the truncated Galerkin derivative matrix
  $S^{(N)}$, mode comparison signs relative to `Polynomial.klibanovBasisFun`, and canonical
  $(0, 2\pi)$ specializations (with `PaperLib.EllipticCarleman.klibanovDerivMatrix` factored onto
  `Polynomial.klibanovDerivMatrix`).

## Main results

* `PaperLib.EllipticCarleman.polyExpInner_self_pos`,
  `PaperLib.EllipticCarleman.polyExpInner_self_eq_zero_iff`,
  `PaperLib.EllipticCarleman.polyExpInner_one_one`: positive-definiteness of `polyExpInner a b` for
  $a < b$ and exact evaluation at $1$.
* `PaperLib.EllipticCarleman.linearIndependent_X_sub_C_pow`,
  `PaperLib.EllipticCarleman.span_X_sub_C_pow_Iic`: linear independence and degree-filtration spans
  of the shifted monomials $((X - c)^n)_{n \ge 0}$.
* `PaperLib.EllipticCarleman.polyExpOrthPoly_zero`,
  `PaperLib.EllipticCarleman.polyExpInner_polyExpOrthPoly`,
  `PaperLib.EllipticCarleman.degree_polyExpOrthPoly`,
  `PaperLib.EllipticCarleman.natDegree_polyExpOrthPoly`,
  `PaperLib.EllipticCarleman.span_polyExpOrthPoly_Iic`: $n = 0$ closed form, weighted
  orthonormality, exact degree $n$, and degree-$\le n$ span identity for $(P_n)_{n \ge 0}$.
* `PaperLib.EllipticCarleman.polyExpBasis_zero_apply`,
  `PaperLib.EllipticCarleman.contDiff_polyExpBasis`,
  `PaperLib.EllipticCarleman.deriv_polyExpBasis`,
  `PaperLib.EllipticCarleman.setIntegral_polyExpBasis_mul`,
  `PaperLib.EllipticCarleman.setIntegral_Icc_polyExpBasis_mul`,
  `PaperLib.EllipticCarleman.intervalIntegral_polyExpBasis_mul`: closed form at $n = 0$,
  smoothness, exact derivative $(P_n'(\theta) + P_n(\theta)) e^\theta$, and $L^2(a, b)$
  orthonormality of $(\Psi_n)_{n \ge 0}$.
* `PaperLib.EllipticCarleman.topologicalClosure_span_range_polyExpBasisLp`,
  `PaperLib.EllipticCarleman.polyExpHilbertBasis_apply`,
  `PaperLib.EllipticCarleman.coeFn_polyExpHilbertBasis`,
  `PaperLib.EllipticCarleman.polyExpHilbertBasis_repr_apply`: dense linear span in
  `Lp ℝ 2 (volume.restrict (Set.Ioo a b))` and Hilbert basis expansion coefficients.
* `PaperLib.EllipticCarleman.polyExpBasisSign_sq`,
  `PaperLib.EllipticCarleman.polyExpBasis_eq_sign_mul_klibanovBasisFun`,
  `PaperLib.EllipticCarleman.polyExpDerivMatrix_eq_diagonal_mul_klibanovDerivMatrix`,
  `PaperLib.EllipticCarleman.setIntegral_deriv_polyExpBasis_sq_pos`,
  `PaperLib.EllipticCarleman.exists_mem_Ioo_deriv_polyExpBasis_ne_zero`,
  `PaperLib.EllipticCarleman.exists_mem_Icc_deriv_polyExpBasis_ne_zero`,
  `PaperLib.EllipticCarleman.polyExpDerivMatrix_eq_zero_of_lt`,
  `PaperLib.EllipticCarleman.isUpperTriangular_polyExpDerivMatrix`,
  `PaperLib.EllipticCarleman.polyExpDerivMatrix_diag`,
  `PaperLib.EllipticCarleman.det_polyExpDerivMatrix`,
  `PaperLib.EllipticCarleman.isUnit_polyExpDerivMatrix`: sign-conjugation bridge to
  `Polynomial.klibanovDerivMatrix`, strictly positive derivative $L^2$ norms, upper-triangularity,
  unit diagonal, and unit determinant.
* `PaperLib.EllipticCarleman.galerkinDerivMatrix_col_zero_of_const_init`,
  `PaperLib.EllipticCarleman.det_galerkinDerivMatrix_eq_zero_of_const_init`,
  `PaperLib.EllipticCarleman.det_cosineGalerkinDerivMatrix_eq_zero`: contrast theorem showing that
  any family with a constant initial mode on $(a, b)$ yields a Galerkin derivative matrix with zero
  first column and vanishing determinant for $N \ge 1$, witnessed concretely by the cosine family.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in Mathematics,
  Springer, 2003, doi:10.1007/978-3-642-61497-2.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Classics in
  Mathematics, Springer, 2007 (orig. 1985), doi:10.1007/978-3-540-49938-1.
* D. Jerison and C. E. Kenig, "Unique continuation and absence of positive eigenvalues for
  Schrödinger operators", *Annals of Mathematics* 121 (1985), no. 3, 463–494,
  doi:10.2307/1971205.
* C. E. Kenig, A. Ruiz, and C. D. Sogge, "Uniform Sobolev inequalities and unique continuation for
  second order constant coefficient differential operators", *Duke Mathematical Journal* 55 (1987),
  no. 2, 329–347, doi:10.1215/s0012-7094-87-05518-9.
* J. Le Rousseau and G. Lebeau, "On Carleman estimates for elliptic and parabolic operators.
  Applications to unique continuation and control of parabolic equations", *ESAIM: Control,
  Optimisation and Calculus of Variations* 18 (2012), no. 3, 712–747,
  doi:10.1051/cocv/2011168.
-/

public section

noncomputable section

namespace PaperLib.EllipticCarleman

open Filter InnerProductSpace _root_.MeasureTheory Set
open scoped ENNReal NNReal Polynomial Real

/-! ### Exponentially weighted polynomial pairing and $L^2(a, b)$ embedding -/

/-- The exponentially weighted polynomial pairing
$\langle P, Q \rangle_{a, b, \mathrm{exp}} = \int_a^b P(\theta)\,Q(\theta)\,e^{2\theta}\,d\theta$
on real polynomials over the open interval $(a, b)$. -/
def polyExpInner (a b : ℝ) (P Q : Polynomial ℝ) : ℝ :=
  ∫ θ in Ioo a b, P.eval θ * Q.eval θ * Real.exp (2 * θ)

theorem polyExpInner_def (a b : ℝ) (P Q : Polynomial ℝ) :
    polyExpInner a b P Q = ∫ θ in Ioo a b, P.eval θ * Q.eval θ * Real.exp (2 * θ) := by
  rfl

/-- On any bounded interval, the exponentially weighted polynomial pairing over $(a, b)$ agrees
with the integral over the closed interval $[a, b]$. -/
theorem polyExpInner_eq_setIntegral_Icc (a b : ℝ) (P Q : Polynomial ℝ) :
    polyExpInner a b P Q = ∫ θ in Icc a b, P.eval θ * Q.eval θ * Real.exp (2 * θ) := by
  rw [polyExpInner_def, Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- For $a \le b$, the exponentially weighted polynomial pairing equals the oriented interval
integral $\int_a^b P(\theta)\,Q(\theta)\,e^{2\theta}\,d\theta$. -/
theorem polyExpInner_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (P Q : Polynomial ℝ) :
    polyExpInner a b P Q = ∫ θ in a..b, P.eval θ * Q.eval θ * Real.exp (2 * θ) := by
  rw [polyExpInner_def, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

private lemma isFiniteMeasure_restrict_Ioo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

/-- Every function of the form $\theta \mapsto P(\theta) e^\theta$ ($P \in \mathbb{R}[X]$) belongs
to $L^2(a, b)$. -/
theorem memLp_poly_mul_exp (a b : ℝ) (P : Polynomial ℝ) :
    MemLp (fun θ ↦ P.eval θ * Real.exp θ) 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
  have hcont : Continuous (fun θ : ℝ ↦ P.eval θ * Real.exp θ) :=
    P.continuous.mul Real.continuous_exp
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact hC θ (Ioo_subset_Icc_self hθ)

/-- The canonical $\mathbb{R}$-linear map $\mathbb{R}[X] \to L^2(a, b)$ sending a polynomial $P$
to the equivalence class of $\theta \mapsto P(\theta) e^\theta$ on $(a, b)$. -/
def polyExpLpMap (a b : ℝ) : Polynomial ℝ →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) where
  toFun P := (memLp_poly_mul_exp a b P).toLp (fun θ ↦ P.eval θ * Real.exp θ)
  map_add' P Q := by
    rw [← MemLp.toLp_add (memLp_poly_mul_exp a b P) (memLp_poly_mul_exp a b Q)]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun θ ↦ ?_)
    simp [Polynomial.eval_add, add_mul]
  map_smul' r P := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul r (memLp_poly_mul_exp a b P)]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun θ ↦ ?_)
    simp [Polynomial.eval_smul, smul_eq_mul, mul_assoc]

theorem polyExpLpMap_def (a b : ℝ) (P : Polynomial ℝ) :
    polyExpLpMap a b P = (memLp_poly_mul_exp a b P).toLp (fun θ ↦ P.eval θ * Real.exp θ) := by
  rfl

/-- Almost-everywhere evaluation of `polyExpLpMap a b P` on $(a, b)$. -/
theorem coeFn_polyExpLpMap (a b : ℝ) (P : Polynomial ℝ) :
    ⇑(polyExpLpMap a b P) =ᵐ[volume.restrict (Ioo a b)] fun θ ↦ P.eval θ * Real.exp θ :=
  (memLp_poly_mul_exp a b P).coeFn_toLp

@[simp, grind =]
theorem inner_polyExpLpMap (a b : ℝ) (P Q : Polynomial ℝ) :
    inner ℝ (polyExpLpMap a b P) (polyExpLpMap a b Q) = polyExpInner a b P Q := by
  rw [L2.inner_def, polyExpInner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyExpLpMap a b P, coeFn_polyExpLpMap a b Q] with θ hP hQ
  rw [RCLike.inner_apply, conj_trivial, hP, hQ, two_mul, Real.exp_add]
  ring

/-- Symmetry of the exponentially weighted polynomial pairing. -/
theorem polyExpInner_comm (a b : ℝ) (P Q : Polynomial ℝ) :
    polyExpInner a b P Q = polyExpInner a b Q P := by
  rw [← inner_polyExpLpMap, real_inner_comm, inner_polyExpLpMap]

@[simp, grind =]
theorem polyExpInner_zero_left (a b : ℝ) (Q : Polynomial ℝ) : polyExpInner a b 0 Q = 0 := by
  rw [← inner_polyExpLpMap, map_zero, inner_zero_left]

@[simp, grind =]
theorem polyExpInner_zero_right (a b : ℝ) (P : Polynomial ℝ) : polyExpInner a b P 0 = 0 := by
  rw [← inner_polyExpLpMap, map_zero, inner_zero_right]

/-- Left additivity of `polyExpInner a b`. -/
theorem polyExpInner_add_left (a b : ℝ) (P₁ P₂ Q : Polynomial ℝ) :
    polyExpInner a b (P₁ + P₂) Q = polyExpInner a b P₁ Q + polyExpInner a b P₂ Q := by
  rw [← inner_polyExpLpMap, map_add, inner_add_left, inner_polyExpLpMap, inner_polyExpLpMap]

/-- Right additivity of `polyExpInner a b`. -/
theorem polyExpInner_add_right (a b : ℝ) (P Q₁ Q₂ : Polynomial ℝ) :
    polyExpInner a b P (Q₁ + Q₂) = polyExpInner a b P Q₁ + polyExpInner a b P Q₂ := by
  rw [← inner_polyExpLpMap, map_add, inner_add_right, inner_polyExpLpMap, inner_polyExpLpMap]

@[simp, grind =]
theorem polyExpInner_smul_left (a b r : ℝ) (P Q : Polynomial ℝ) :
    polyExpInner a b (r • P) Q = r * polyExpInner a b P Q := by
  rw [← inner_polyExpLpMap, map_smul, real_inner_smul_left, inner_polyExpLpMap]

@[simp, grind =]
theorem polyExpInner_smul_right (a b r : ℝ) (P Q : Polynomial ℝ) :
    polyExpInner a b P (r • Q) = r * polyExpInner a b P Q := by
  rw [← inner_polyExpLpMap, map_smul, real_inner_smul_right, inner_polyExpLpMap]

@[simp, grind =]
theorem polyExpInner_neg_left (a b : ℝ) (P Q : Polynomial ℝ) :
    polyExpInner a b (-P) Q = -polyExpInner a b P Q := by
  rw [← inner_polyExpLpMap, map_neg, inner_neg_left, inner_polyExpLpMap]

@[simp, grind =]
theorem polyExpInner_neg_right (a b : ℝ) (P Q : Polynomial ℝ) :
    polyExpInner a b P (-Q) = -polyExpInner a b P Q := by
  rw [← inner_polyExpLpMap, map_neg, inner_neg_right, inner_polyExpLpMap]

/-- Left subtraction linearity of `polyExpInner a b`. -/
theorem polyExpInner_sub_left (a b : ℝ) (P₁ P₂ Q : Polynomial ℝ) :
    polyExpInner a b (P₁ - P₂) Q = polyExpInner a b P₁ Q - polyExpInner a b P₂ Q := by
  rw [sub_eq_add_neg, polyExpInner_add_left, polyExpInner_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `polyExpInner a b`. -/
theorem polyExpInner_sub_right (a b : ℝ) (P Q₁ Q₂ : Polynomial ℝ) :
    polyExpInner a b P (Q₁ - Q₂) = polyExpInner a b P Q₁ - polyExpInner a b P Q₂ := by
  rw [sub_eq_add_neg, polyExpInner_add_right, polyExpInner_neg_right, sub_eq_add_neg]

/-- Nonnegativity of $\langle P, P \rangle_{a, b, \mathrm{exp}}$. -/
theorem polyExpInner_self_nonneg (a b : ℝ) (P : Polynomial ℝ) : 0 ≤ polyExpInner a b P P := by
  rw [← inner_polyExpLpMap]
  exact real_inner_self_nonneg

/-- For $a < b$ and every nonzero polynomial $P \in \mathbb{R}[X]$, the exponentially weighted
self-pairing $\langle P, P \rangle_{a, b, \mathrm{exp}}$ is strictly positive. -/
theorem polyExpInner_self_pos {a b : ℝ} (hab : a < b) {P : Polynomial ℝ} (hP : P ≠ 0) :
    0 < polyExpInner a b P P := by
  obtain ⟨θ₀, hθ₀_mem, hθ₀_not⟩ := (Set.Ioo_infinite hab).exists_notMem_finset P.roots.toFinset
  have hPθ₀ : P.eval θ₀ ≠ 0 := fun h0 ↦
    hθ₀_not (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 h0))
  let f : ℝ → ℝ := fun θ ↦ P.eval θ * P.eval θ * Real.exp (2 * θ)
  have hf_cont : Continuous f :=
    (P.continuous.mul P.continuous).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hfθ₀ : 0 < f θ₀ := mul_pos (mul_self_pos.2 hPθ₀) (Real.exp_pos _)
  have hopen : IsOpen ({θ : ℝ | f θ₀ / 2 < f θ} ∩ Ioo a b) :=
    (isOpen_lt continuous_const hf_cont).inter isOpen_Ioo
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.1 hopen θ₀ ⟨half_lt_self hfθ₀, hθ₀_mem⟩
  rw [Real.ball_eq_Ioo] at hr_sub
  have hsub_Ioo : Ioo (θ₀ - r) (θ₀ + r) ⊆ Ioo a b := fun θ hθ ↦ (hr_sub hθ).2
  have hint : IntegrableOn f (Ioo a b) := by
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hf_cont.continuousOn
    refine Integrable.of_bound hf_cont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact hC θ (Ioo_subset_Icc_self hθ)
  have hle₁ : (∫ _ in Ioo (θ₀ - r) (θ₀ + r), f θ₀ / 2) ≤ ∫ θ in Ioo (θ₀ - r) (θ₀ + r), f θ :=
    setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (hint.mono_set hsub_Ioo) measurableSet_Ioo fun θ hθ ↦ (hr_sub hθ).1.le
  have hle₂ : (∫ θ in Ioo (θ₀ - r) (θ₀ + r), f θ) ≤ ∫ θ in Ioo a b, f θ :=
    setIntegral_mono_set hint
      (Eventually.of_forall fun θ ↦ mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
      (Eventually.of_forall hsub_Ioo)
  have hconst_pos : 0 < ∫ _ in Ioo (θ₀ - r) (θ₀ + r), f θ₀ / 2 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    have h2r : 0 < θ₀ + r - (θ₀ - r) := by linarith
    exact mul_pos h2r (half_pos hfθ₀)
  exact hconst_pos.trans_le (hle₁.trans hle₂)

/-- Positive-definiteness of `polyExpInner a b` on any nonempty interval $(a, b)$: the self-pairing
vanishes if and only if $P = 0$. -/
theorem polyExpInner_self_eq_zero_iff {a b : ℝ} (hab : a < b) (P : Polynomial ℝ) :
    polyExpInner a b P P = 0 ↔ P = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hP ↦ by rw [hP, polyExpInner_zero_left]⟩
  by_contra hP
  exact (polyExpInner_self_pos hab hP).ne' h0

/-- Exact value $\int_a^b e^{2\theta}\,d\theta = (e^{2b} - e^{2a}) / 2$ of the unit-polynomial
pairing for $a \le b$. -/
theorem polyExpInner_one_one {a b : ℝ} (hab : a ≤ b) :
    polyExpInner a b 1 1 = (Real.exp (2 * b) - Real.exp (2 * a)) / 2 := by
  rw [polyExpInner_eq_intervalIntegral hab]
  have hderiv : ∀ θ ∈ uIcc a b,
      HasDerivAt (fun t ↦ Real.exp (2 * t) / 2) (Real.exp (2 * θ)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) θ := (hasDerivAt_id θ).const_mul 2
    convert hlin.exp.div_const 2 using 1
    ring
  have hcongr : (∫ θ in a..b, (1 : Polynomial ℝ).eval θ * (1 : Polynomial ℝ).eval θ *
      Real.exp (2 * θ)) = ∫ θ in a..b, Real.exp (2 * θ) := by simp
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (2 * θ)) volume a b :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Injectivity of `polyExpLpMap a b` on $(a, b)$ when $a < b$. -/
theorem polyExpLpMap_injective {a b : ℝ} (hab : a < b) :
    Function.Injective (polyExpLpMap a b) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro P hP
  rw [LinearMap.mem_ker] at hP
  have h0 : polyExpInner a b P P = 0 := by
    rw [← inner_polyExpLpMap, hP, inner_zero_left]
  exact (polyExpInner_self_eq_zero_iff hab P).1 h0

/-- The canonical $\mathbb{R}$-linear isomorphism between `Polynomial ℝ` and the range of
`polyExpLpMap a b` inside $L^2(a, b)$ for $a < b$, transporting `polyExpInner a b` to the
Hilbert-space inner product. -/
def polyExpRangeEquiv (a b : ℝ) (hab : a < b) :
    Polynomial ℝ ≃ₗ[ℝ] LinearMap.range (polyExpLpMap a b) :=
  LinearEquiv.ofInjective (polyExpLpMap a b) (polyExpLpMap_injective hab)

theorem polyExpRangeEquiv_def (a b : ℝ) (hab : a < b) :
    polyExpRangeEquiv a b hab =
      LinearEquiv.ofInjective (polyExpLpMap a b) (polyExpLpMap_injective hab) := by
  rfl

@[simp, grind =]
theorem coe_polyExpRangeEquiv_apply (a b : ℝ) (hab : a < b) (P : Polynomial ℝ) :
    (polyExpRangeEquiv a b hab P : Lp ℝ 2 (volume.restrict (Ioo a b))) = polyExpLpMap a b P := by
  rfl

theorem inner_polyExpRangeEquiv (a b : ℝ) (hab : a < b) (P Q : Polynomial ℝ) :
    inner ℝ (polyExpRangeEquiv a b hab P) (polyExpRangeEquiv a b hab Q) = polyExpInner a b P Q :=
  inner_polyExpLpMap a b P Q

/-! ### Shifted monomials and Gram–Schmidt orthonormal polynomials -/

private def shiftAlgEquiv (c : ℝ) : Polynomial ℝ ≃ₐ[ℝ] Polynomial ℝ :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (Polynomial.X - Polynomial.C c))
    (Polynomial.aeval (Polynomial.X + Polynomial.C c))
    (Polynomial.algHom_ext <| by simp)
    (Polynomial.algHom_ext <| by simp)

/-- For every center $c \in \mathbb{R}$, the shifted monomials $((X - c)^n)_{n \ge 0}$ are
$\mathbb{R}$-linearly independent in `Polynomial ℝ`. -/
theorem linearIndependent_X_sub_C_pow (c : ℝ) :
    LinearIndependent ℝ (fun n : ℕ ↦ (Polynomial.X - Polynomial.C c) ^ n) := by
  have hmon : LinearIndependent ℝ (fun n : ℕ ↦ (Polynomial.X : Polynomial ℝ) ^ n) := by
    convert (Polynomial.basisMonomials ℝ).linearIndependent with n
    simp [Polynomial.monomial_one_right_eq_X_pow]
  convert hmon.map' (shiftAlgEquiv c).toLinearEquiv.toLinearMap
    (shiftAlgEquiv c).toLinearEquiv.ker with n
  simp [shiftAlgEquiv]

/-- For every $c \in \mathbb{R}$ and $n \in \mathbb{N}$, the $\mathbb{R}$-span of
$\{(X - c)^0, \dots, (X - c)^n\}$ equals `Polynomial.degreeLE ℝ n`. -/
theorem span_X_sub_C_pow_Iic (c : ℝ) (n : ℕ) :
    Submodule.span ℝ ((fun k : ℕ ↦ (Polynomial.X - Polynomial.C c) ^ k) '' Iic n) =
      Polynomial.degreeLE ℝ n := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, Polynomial.mem_degreeLE, Polynomial.degree_pow,
      Polynomial.degree_X_sub_C, nsmul_one]
    exact Nat.cast_le.2 hk
  · intro Q hQ
    rw [Polynomial.mem_degreeLE] at hQ
    let R : Polynomial ℝ := (shiftAlgEquiv c).symm Q
    have hRdeg : R.degree ≤ n := by
      have hQsum := Polynomial.as_sum_range_C_mul_X_pow' Q
        (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hQ))
      have hRsum : R = ∑ i ∈ Finset.range (n + 1),
          Q.coeff i • (Polynomial.X + Polynomial.C c) ^ i := by
        calc R = Polynomial.aeval (Polynomial.X + Polynomial.C c) Q := rfl
          _ = ∑ i ∈ Finset.range (n + 1),
                Polynomial.aeval (Polynomial.X + Polynomial.C c)
                  (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) := by
              conv_lhs => rw [hQsum]
              rw [map_sum]
          _ = ∑ i ∈ Finset.range (n + 1),
                Q.coeff i • (Polynomial.X + Polynomial.C c) ^ i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [Algebra.smul_def]
      rw [hRsum]
      refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
      refine (Polynomial.degree_smul_le _ _).trans ?_
      rw [Polynomial.degree_pow, Polynomial.degree_X_add_C, nsmul_one]
      exact Nat.cast_le.2 (Finset.mem_range_succ_iff.1 hi)
    have hQeq : Q = shiftAlgEquiv c R := ((shiftAlgEquiv c).apply_symm_apply Q).symm
    rw [hQeq, Polynomial.as_sum_range_C_mul_X_pow' R (Nat.lt_succ_of_le
      (Polynomial.natDegree_le_of_degree_le hRdeg)), map_sum]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hk_le : k ≤ n := Finset.mem_range_succ_iff.1 hk
    have hterm : shiftAlgEquiv c (Polynomial.C (R.coeff k) * Polynomial.X ^ k) =
        R.coeff k • (Polynomial.X - Polynomial.C c) ^ k := by
      simp [shiftAlgEquiv, Algebra.smul_def]
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk_le, rfl⟩)

/-- The sequence $(P_n)_{n \ge 0}$ of real polynomials obtained by Gram–Schmidt orthonormalization
of the shifted monomials $((X - c)^n)_{n \ge 0}$ with respect to `polyExpInner a b` on $(a, b)$. -/
def polyExpOrthPoly (a b c : ℝ) (hab : a < b) (n : ℕ) : Polynomial ℝ :=
  (polyExpRangeEquiv a b hab).symm
    (gramSchmidtNormed ℝ
      (fun k : ℕ ↦ polyExpRangeEquiv a b hab ((Polynomial.X - Polynomial.C c) ^ k)) n)

theorem polyExpOrthPoly_def (a b c : ℝ) (hab : a < b) (n : ℕ) :
    polyExpOrthPoly a b c hab n =
      (polyExpRangeEquiv a b hab).symm
        (gramSchmidtNormed ℝ
          (fun k : ℕ ↦ polyExpRangeEquiv a b hab ((Polynomial.X - Polynomial.C c) ^ k)) n) := by
  rfl

private lemma polyExpRangeEquiv_polyExpOrthPoly (a b c : ℝ) (hab : a < b) (n : ℕ) :
    polyExpRangeEquiv a b hab (polyExpOrthPoly a b c hab n) =
      gramSchmidtNormed ℝ
        (fun k : ℕ ↦ polyExpRangeEquiv a b hab ((Polynomial.X - Polynomial.C c) ^ k)) n :=
  (polyExpRangeEquiv a b hab).apply_symm_apply _

private lemma linearIndependent_shiftedRange (a b c : ℝ) (hab : a < b) :
    LinearIndependent ℝ
      (fun k : ℕ ↦ polyExpRangeEquiv a b hab ((Polynomial.X - Polynomial.C c) ^ k)) :=
  (linearIndependent_X_sub_C_pow c).map' (polyExpRangeEquiv a b hab).toLinearMap
    (polyExpRangeEquiv a b hab).ker

@[simp, grind =]
theorem polyExpOrthPoly_zero (a b c : ℝ) (hab : a < b) :
    polyExpOrthPoly a b c hab 0 =
      Polynomial.C (Real.sqrt (2 / (Real.exp (2 * b) - Real.exp (2 * a)))) := by
  rw [polyExpOrthPoly_def, gramSchmidtNormed]
  have hbot : gramSchmidt ℝ
      (fun k : ℕ ↦ polyExpRangeEquiv a b hab ((Polynomial.X - Polynomial.C c) ^ k)) 0 =
        polyExpRangeEquiv a b hab 1 := by
    change gramSchmidt ℝ
      (fun k : ℕ ↦ polyExpRangeEquiv a b hab ((Polynomial.X - Polynomial.C c) ^ k)) ⊥ = _
    rw [gramSchmidt_bot]
    simp
  rw [hbot, map_smul, LinearEquiv.symm_apply_apply]
  have hnorm : ‖polyExpRangeEquiv a b hab 1‖ =
      Real.sqrt ((Real.exp (2 * b) - Real.exp (2 * a)) / 2) := by
    rw [norm_eq_sqrt_real_inner, inner_polyExpRangeEquiv, polyExpInner_one_one hab.le]
  rw [hnorm]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ← Real.sqrt_inv, inv_div, Algebra.smul_def, mul_one,
    Polynomial.algebraMap_eq]

/-- Orthonormality of `polyExpOrthPoly a b c hab` with respect to `polyExpInner a b`. -/
@[simp, grind =]
theorem polyExpInner_polyExpOrthPoly (a b c : ℝ) (hab : a < b) (m n : ℕ) :
    polyExpInner a b (polyExpOrthPoly a b c hab m) (polyExpOrthPoly a b c hab n) =
      if m = n then 1 else 0 := by
  rw [← inner_polyExpRangeEquiv a b hab, polyExpRangeEquiv_polyExpOrthPoly,
    polyExpRangeEquiv_polyExpOrthPoly]
  exact orthonormal_iff_ite.1
    (gramSchmidtNormed_orthonormal (linearIndependent_shiftedRange a b c hab)) m n

/-- Linear independence of `polyExpOrthPoly a b c hab` over $\mathbb{R}$. -/
theorem linearIndependent_polyExpOrthPoly (a b c : ℝ) (hab : a < b) :
    LinearIndependent ℝ (polyExpOrthPoly a b c hab) :=
  (gramSchmidtNormed_linearIndependent (linearIndependent_shiftedRange a b c hab)).map'
    (polyExpRangeEquiv a b hab).symm.toLinearMap (polyExpRangeEquiv a b hab).symm.ker

/-- For every $n \in \mathbb{N}$, the linear span of $\{P_0, \dots, P_n\}$ equals the space
`Polynomial.degreeLE ℝ n` of polynomials of degree at most $n$. -/
theorem span_polyExpOrthPoly_Iic (a b c : ℝ) (hab : a < b) (n : ℕ) :
    Submodule.span ℝ (polyExpOrthPoly a b c hab '' Iic n) = Polynomial.degreeLE ℝ n := by
  let e := polyExpRangeEquiv a b hab
  let v : ℕ → LinearMap.range (polyExpLpMap a b) :=
    fun k ↦ e ((Polynomial.X - Polynomial.C c) ^ k)
  have himg : polyExpOrthPoly a b c hab '' Iic n =
      e.symm.toLinearMap '' (gramSchmidtNormed ℝ v '' Iic n) := by
    rw [← Set.image_comp]; rfl
  rw [himg, ← Submodule.map_span e.symm.toLinearMap, span_gramSchmidtNormed, span_gramSchmidt_Iic,
    Submodule.map_span, ← Set.image_comp]
  have hcomp : (e.symm.toLinearMap ∘ v) = fun k : ℕ ↦ (Polynomial.X - Polynomial.C c) ^ k := by
    funext k; exact e.symm_apply_apply _
  rw [hcomp, span_X_sub_C_pow_Iic]

/-- The linear span of the entire sequence $(P_n)_{n \ge 0}$ is all of `Polynomial ℝ`. -/
theorem span_range_polyExpOrthPoly (a b c : ℝ) (hab : a < b) :
    Submodule.span ℝ (range (polyExpOrthPoly a b c hab)) = ⊤ := by
  rw [eq_top_iff]
  intro Q _
  have hmem : Q ∈ Polynomial.degreeLE ℝ Q.natDegree :=
    Polynomial.mem_degreeLE.2 Polynomial.degree_le_natDegree
  rw [← span_polyExpOrthPoly_Iic a b c hab Q.natDegree] at hmem
  exact Submodule.span_mono (image_subset_range _ _) hmem

/-- Every polynomial $P_n$ in `polyExpOrthPoly a b c hab` is nonzero. -/
theorem polyExpOrthPoly_ne_zero (a b c : ℝ) (hab : a < b) (n : ℕ) :
    polyExpOrthPoly a b c hab n ≠ 0 :=
  (linearIndependent_polyExpOrthPoly a b c hab).ne_zero n

private lemma degree_le_of_degree_lt_succ {P : Polynomial ℝ} {m : ℕ}
    (h : P.degree < (m + 1 : ℕ)) : P.degree ≤ m := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [Polynomial.degree_eq_natDegree hP] at h ⊢
    exact Nat.cast_le.2 (Nat.le_of_lt_succ (Nat.cast_lt.1 h))

/-- Every polynomial $P_n$ in `polyExpOrthPoly a b c hab` has exact degree $n$. -/
@[simp, grind =]
theorem degree_polyExpOrthPoly (a b c : ℝ) (hab : a < b) (n : ℕ) :
    (polyExpOrthPoly a b c hab n).degree = n := by
  have hle : (polyExpOrthPoly a b c hab n).degree ≤ n := by
    have hmem : polyExpOrthPoly a b c hab n ∈
        Submodule.span ℝ (polyExpOrthPoly a b c hab '' Iic n) :=
      Submodule.subset_span ⟨n, mem_Iic.2 le_rfl, rfl⟩
    rw [span_polyExpOrthPoly_Iic] at hmem
    exact Polynomial.mem_degreeLE.1 hmem
  rcases n with _ | m
  · refine le_antisymm hle ?_
    exact Polynomial.zero_le_degree_iff.2 (polyExpOrthPoly_ne_zero a b c hab 0)
  · refine le_antisymm hle ?_
    by_contra! hlt
    have hmem : polyExpOrthPoly a b c hab (m + 1) ∈ Polynomial.degreeLE ℝ m :=
      Polynomial.mem_degreeLE.2 (degree_le_of_degree_lt_succ hlt)
    have hIic : (Iic m : Set ℕ) = Iio (m + 1) := by ext k; simp
    rw [← span_polyExpOrthPoly_Iic a b c hab m, hIic] at hmem
    exact (linearIndependent_polyExpOrthPoly a b c hab).notMem_span_image
      (by simp) hmem

/-- Every polynomial $P_n$ in `polyExpOrthPoly a b c hab` has `natDegree` equal to $n$. -/
@[simp, grind =]
theorem natDegree_polyExpOrthPoly (a b c : ℝ) (hab : a < b) (n : ℕ) :
    (polyExpOrthPoly a b c hab n).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_polyExpOrthPoly a b c hab n)

/-! ### Smooth polynomial–exponential basis functions and $L^2(a, b)$ orthonormality -/

/-- The smooth polynomial–exponential basis function $\Psi_n(\theta) = P_n(\theta)\,e^\theta$
associated to `polyExpOrthPoly a b c hab n`. -/
def polyExpBasis (a b c : ℝ) (hab : a < b) (n : ℕ) (θ : ℝ) : ℝ :=
  (polyExpOrthPoly a b c hab n).eval θ * Real.exp θ

theorem polyExpBasis_def (a b c : ℝ) (hab : a < b) (n : ℕ) :
    polyExpBasis a b c hab n = fun θ ↦ (polyExpOrthPoly a b c hab n).eval θ * Real.exp θ := by
  rfl

theorem polyExpBasis_apply (a b c : ℝ) (hab : a < b) (n : ℕ) (θ : ℝ) :
    polyExpBasis a b c hab n θ = (polyExpOrthPoly a b c hab n).eval θ * Real.exp θ := by
  rfl

/-- Closed form $\Psi_0(\theta) = \sqrt{2 / (e^{2b} - e^{2a})}\,e^\theta$ of the initial
polynomial–exponential basis mode. -/
@[simp, grind =]
theorem polyExpBasis_zero_apply (a b c : ℝ) (hab : a < b) (θ : ℝ) :
    polyExpBasis a b c hab 0 θ =
      Real.sqrt (2 / (Real.exp (2 * b) - Real.exp (2 * a))) * Real.exp θ := by
  rw [polyExpBasis_apply, polyExpOrthPoly_zero, Polynomial.eval_C]

/-- Every basis function $\Psi_n$ is real-analytic and smooth ($C^k$ for every $k \in
\mathbb{N}_\infty^\omega$, in particular $C^\infty(\mathbb{R})$ at $k = \top$). -/
theorem contDiff_polyExpBasis {k : WithTop ℕ∞} (a b c : ℝ) (hab : a < b) (n : ℕ) :
    ContDiff ℝ k (polyExpBasis a b c hab n) := by
  rw [polyExpBasis_def]
  have hpoly : ContDiff ℝ k (fun θ : ℝ ↦ (polyExpOrthPoly a b c hab n).eval θ) := by
    simpa using (polyExpOrthPoly a b c hab n).contDiff_aeval (𝕜 := ℝ) k
  exact hpoly.mul Real.contDiff_exp

/-- Continuity of `polyExpBasis a b c hab n` on $\mathbb{R}$. -/
theorem continuous_polyExpBasis (a b c : ℝ) (hab : a < b) (n : ℕ) :
    Continuous (polyExpBasis a b c hab n) :=
  (contDiff_polyExpBasis (k := ⊤) a b c hab n).continuous

/-- Global differentiability of `polyExpBasis a b c hab n` on $\mathbb{R}$. -/
theorem differentiable_polyExpBasis (a b c : ℝ) (hab : a < b) (n : ℕ) :
    Differentiable ℝ (polyExpBasis a b c hab n) :=
  (contDiff_polyExpBasis (k := ⊤) a b c hab n).differentiable (by simp)

/-- Pointwise `HasDerivAt` formula $\Psi_n'(\theta) = (P_n'(\theta) + P_n(\theta)) e^\theta$. -/
theorem hasDerivAt_polyExpBasis (a b c : ℝ) (hab : a < b) (n : ℕ) (θ : ℝ) :
    HasDerivAt (polyExpBasis a b c hab n)
      (((polyExpOrthPoly a b c hab n).derivative.eval θ +
          (polyExpOrthPoly a b c hab n).eval θ) * Real.exp θ) θ := by
  rw [polyExpBasis_def]
  convert ((polyExpOrthPoly a b c hab n).hasDerivAt θ).mul (Real.hasDerivAt_exp θ) using 1
  ring

/-- Exact derivative formula $\Psi_n'(\theta) = (P_n'(\theta) + P_n(\theta)) e^\theta$. -/
@[simp, grind =]
theorem deriv_polyExpBasis (a b c : ℝ) (hab : a < b) (n : ℕ) (θ : ℝ) :
    deriv (polyExpBasis a b c hab n) θ =
      ((polyExpOrthPoly a b c hab n).derivative.eval θ +
        (polyExpOrthPoly a b c hab n).eval θ) * Real.exp θ :=
  (hasDerivAt_polyExpBasis a b c hab n θ).deriv

/-- Orthonormality of $(\Psi_n)_{n \ge 0}$ on $(a, b)$:
$\int_a^b \Psi_m(\theta)\,\Psi_n(\theta)\,d\theta = \delta_{m, n}$. -/
@[simp]
theorem setIntegral_polyExpBasis_mul (a b c : ℝ) (hab : a < b) (m n : ℕ) :
    (∫ θ in Ioo a b, polyExpBasis a b c hab m θ * polyExpBasis a b c hab n θ) =
      if m = n then 1 else 0 := by
  have hcongr : (fun θ ↦ polyExpBasis a b c hab m θ * polyExpBasis a b c hab n θ) =
      fun θ ↦ (polyExpOrthPoly a b c hab m).eval θ *
        (polyExpOrthPoly a b c hab n).eval θ * Real.exp (2 * θ) := by
    ext θ
    rw [polyExpBasis_apply, polyExpBasis_apply, two_mul, Real.exp_add]
    ring
  rw [hcongr, ← polyExpInner_def, polyExpInner_polyExpOrthPoly]

/-- Orthonormality of $(\Psi_n)_{n \ge 0}$ integrated over $[a, b]$. -/
theorem setIntegral_Icc_polyExpBasis_mul (a b c : ℝ) (hab : a < b) (m n : ℕ) :
    (∫ θ in Icc a b, polyExpBasis a b c hab m θ * polyExpBasis a b c hab n θ) =
      if m = n then 1 else 0 := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, setIntegral_polyExpBasis_mul]

/-- Orthonormality of $(\Psi_n)_{n \ge 0}$ as an `intervalIntegral` over $a..b$. -/
theorem intervalIntegral_polyExpBasis_mul (a b c : ℝ) (hab : a < b) (m n : ℕ) :
    (∫ θ in a..b, polyExpBasis a b c hab m θ * polyExpBasis a b c hab n θ) =
      if m = n then 1 else 0 := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_polyExpBasis_mul]

/-! ### Completeness and `HilbertBasis` of $L^2(a, b)$ -/

/-- Every basis function `polyExpBasis a b c hab n` belongs to $L^2(a, b)$. -/
theorem memLp_polyExpBasis (a b c : ℝ) (hab : a < b) (n : ℕ) :
    MemLp (polyExpBasis a b c hab n) 2 (volume.restrict (Ioo a b)) :=
  memLp_poly_mul_exp a b (polyExpOrthPoly a b c hab n)

/-- The $n$-th polynomial–exponential basis element viewed in
`Lp ℝ 2 (volume.restrict (Set.Ioo a b))`. -/
def polyExpBasisLp (a b c : ℝ) (hab : a < b) (n : ℕ) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  polyExpLpMap a b (polyExpOrthPoly a b c hab n)

theorem polyExpBasisLp_def (a b c : ℝ) (hab : a < b) (n : ℕ) :
    polyExpBasisLp a b c hab n = polyExpLpMap a b (polyExpOrthPoly a b c hab n) := by
  rfl

/-- Almost-everywhere agreement of `polyExpBasisLp a b c hab n` with `polyExpBasis a b c hab n`
on $(a, b)$. -/
theorem coeFn_polyExpBasisLp (a b c : ℝ) (hab : a < b) (n : ℕ) :
    ⇑(polyExpBasisLp a b c hab n) =ᵐ[volume.restrict (Ioo a b)] polyExpBasis a b c hab n :=
  coeFn_polyExpLpMap a b (polyExpOrthPoly a b c hab n)

/-- Orthonormality of `polyExpBasisLp a b c hab` in `Lp ℝ 2 (volume.restrict (Set.Ioo a b))`. -/
theorem orthonormal_polyExpBasisLp (a b c : ℝ) (hab : a < b) :
    Orthonormal ℝ (polyExpBasisLp a b c hab) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [polyExpBasisLp_def, polyExpBasisLp_def, inner_polyExpLpMap, polyExpInner_polyExpOrthPoly]

/-- Completeness of the polynomial–exponential system in $L^2(a, b)$: the closed linear span of
`{polyExpBasisLp a b c hab n | n : ℕ}` equals the entire Hilbert space
`Lp ℝ 2 (volume.restrict (Set.Ioo a b))`. -/
theorem topologicalClosure_span_range_polyExpBasisLp (a b c : ℝ) (hab : a < b) :
    (Submodule.span ℝ (range (polyExpBasisLp a b c hab))).topologicalClosure = ⊤ := by
  let μ := volume.restrict (Ioo a b)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict_Ioo a b
  have hba : 0 < b - a := sub_pos.2 hab
  have hspan_eq : Submodule.span ℝ (range (polyExpBasisLp a b c hab)) =
      LinearMap.range (polyExpLpMap a b) := by
    have hrng : range (polyExpBasisLp a b c hab) =
        polyExpLpMap a b '' range (polyExpOrthPoly a b c hab) := by
      rw [← Set.range_comp]; rfl
    rw [hrng, ← Submodule.map_span, span_range_polyExpOrthPoly, Submodule.map_top]
  rw [eq_top_iff]
  intro f _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hdense := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (p := 2) (by simp)
  obtain ⟨_, ⟨g, rfl⟩, hfg⟩ :=
    Metric.mem_closure_iff.1 (hdense.closure_eq ▸ mem_univ f) (ε / 2) (half_pos hε)
  have hvol_sqrt :
      (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ = Real.sqrt (b - a) := by
    rw [ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
    congr 1
    change (μ univ).toReal = b - a
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal hba.le]
  let δ : ℝ := ε / (4 * Real.exp b * Real.sqrt (b - a))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hg_cont : ContinuousOn (fun θ : ℝ ↦ g θ * Real.exp (-θ)) (Icc a b) :=
    (g.continuous.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn a b
    (fun θ : ℝ ↦ g θ * Real.exp (-θ)) hg_cont δ hδ
  refine ⟨polyExpLpMap a b Q, ?_, ?_⟩
  · rw [SetLike.mem_coe, hspan_eq]
    exact ⟨Q, rfl⟩
  · have hbound_ae :
        ∀ᵐ θ ∂μ, ‖(polyExpLpMap a b Q - BoundedContinuousFunction.toLp 2 μ ℝ g) θ‖ ≤
          δ * Real.exp b := by
      filter_upwards [Lp.coeFn_sub (polyExpLpMap a b Q) (BoundedContinuousFunction.toLp 2 μ ℝ g),
        coeFn_polyExpLpMap a b Q, BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) g,
        ae_restrict_mem measurableSet_Ioo] with θ hsub hQfn hgfn hθ
      rw [hsub, Pi.sub_apply, hQfn, hgfn, Real.norm_eq_abs]
      have hrew : Q.eval θ * Real.exp θ - g θ =
          (Q.eval θ - g θ * Real.exp (-θ)) * Real.exp θ := by
        rw [sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [hrew, abs_mul, abs_of_pos (Real.exp_pos θ)]
      exact mul_le_mul (hQ θ (Ioo_subset_Icc_self hθ)).le
        (Real.exp_le_exp.2 hθ.2.le) (Real.exp_pos θ).le hδ.le
    have hnorm_le : ‖polyExpLpMap a b Q - BoundedContinuousFunction.toLp 2 μ ℝ g‖ ≤
        Real.sqrt (b - a) * (δ * Real.exp b) := by
      have hraw := Lp.norm_le_of_ae_bound (by positivity) hbound_ae
      rwa [hvol_sqrt] at hraw
    have hquarter : Real.sqrt (b - a) * (δ * Real.exp b) = ε / 4 := by
      have hsqrt_ne : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.2 hba).ne'
      have hexp_ne : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
      dsimp only [δ]
      field_simp [hsqrt_ne, hexp_ne]
    calc dist f (polyExpLpMap a b Q)
      _ ≤ dist f (BoundedContinuousFunction.toLp 2 μ ℝ g) +
            dist (BoundedContinuousFunction.toLp 2 μ ℝ g) (polyExpLpMap a b Q) :=
          dist_triangle _ _ _
      _ = dist f (BoundedContinuousFunction.toLp 2 μ ℝ g) +
            ‖polyExpLpMap a b Q - BoundedContinuousFunction.toLp 2 μ ℝ g‖ := by
          rw [dist_comm (BoundedContinuousFunction.toLp 2 μ ℝ g),
            dist_eq_norm (polyExpLpMap a b Q)]
      _ < ε / 2 + ε / 2 := by
          linarith [hnorm_le, hquarter]
      _ = ε := add_halves ε

/-- The bundled polynomial–exponential `HilbertBasis` of
`Lp ℝ 2 (volume.restrict (Set.Ioo a b))` for $a < b$ and center $c \in \mathbb{R}$. -/
def polyExpHilbertBasis (a b c : ℝ) (hab : a < b) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) :=
  HilbertBasis.mk (orthonormal_polyExpBasisLp a b c hab)
    (topologicalClosure_span_range_polyExpBasisLp a b c hab).ge

theorem polyExpHilbertBasis_def (a b c : ℝ) (hab : a < b) :
    polyExpHilbertBasis a b c hab =
      HilbertBasis.mk (orthonormal_polyExpBasisLp a b c hab)
        (topologicalClosure_span_range_polyExpBasisLp a b c hab).ge := by
  rfl

@[simp, grind =]
theorem polyExpHilbertBasis_apply (a b c : ℝ) (hab : a < b) (n : ℕ) :
    polyExpHilbertBasis a b c hab n = polyExpBasisLp a b c hab n :=
  congr_fun (HilbertBasis.coe_mk (orthonormal_polyExpBasisLp a b c hab)
    (topologicalClosure_span_range_polyExpBasisLp a b c hab).ge) n

/-- The $n$-th element of `polyExpHilbertBasis a b c hab` agrees almost everywhere on $(a, b)$
with the smooth function `polyExpBasis a b c hab n`. -/
theorem coeFn_polyExpHilbertBasis (a b c : ℝ) (hab : a < b) (n : ℕ) :
    ⇑(polyExpHilbertBasis a b c hab n) =ᵐ[volume.restrict (Ioo a b)] polyExpBasis a b c hab n := by
  rw [polyExpHilbertBasis_apply]
  exact coeFn_polyExpBasisLp a b c hab n

/-- Integral formula for the $n$-th expansion coefficient of $f \in L^2(a, b)$ with respect to
`polyExpHilbertBasis a b c hab`. -/
theorem polyExpHilbertBasis_repr_apply (a b c : ℝ) (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (n : ℕ) :
    (polyExpHilbertBasis a b c hab).repr f n =
      ∫ θ in Ioo a b, f θ * polyExpBasis a b c hab n θ := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyExpHilbertBasis a b c hab n] with θ hθ
  rw [RCLike.inner_apply, conj_trivial, hθ]

/-! ### Galerkin derivative matrix, Klibanov specialization, and contrast with constant modes -/

/-- The $N \times N$ Galerkin differentiation matrix
$S^{(N)}_{m, n} = \int_a^b \Psi_n'(\theta)\,\Psi_m(\theta)\,d\theta$ ($0 \le m, n < N$) on $(a, b)$.
-/
def polyExpDerivMatrix (a b c : ℝ) (hab : a < b) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦
    ∫ θ in Ioo a b, deriv (polyExpBasis a b c hab n.1) θ * polyExpBasis a b c hab m.1 θ

theorem polyExpDerivMatrix_def (a b c : ℝ) (hab : a < b) (N : ℕ) :
    polyExpDerivMatrix a b c hab N =
      Matrix.of fun m n ↦
        ∫ θ in Ioo a b, deriv (polyExpBasis a b c hab n.1) θ * polyExpBasis a b c hab m.1 θ := by
  rfl

theorem polyExpDerivMatrix_apply (a b c : ℝ) (hab : a < b) (N : ℕ) (m n : Fin N) :
    polyExpDerivMatrix a b c hab N m n =
      ∫ θ in Ioo a b, deriv (polyExpBasis a b c hab n.1) θ * polyExpBasis a b c hab m.1 θ := by
  rfl

/-- Sign factor $\varepsilon_n \in \{-1, 1\}$ comparing `polyExpBasis a b c hab n` with the
canonical basis `Polynomial.klibanovBasisFun a b n` on $(a, b)$. Because both constructions apply
Gram–Schmidt orthonormalization to degree-$n$ polynomials with respect to the same exponential
weight up to a positive constant factor, each mode agrees up to a sign $\pm 1$. -/
def polyExpBasisSign (a b c : ℝ) (hab : a < b) (n : ℕ) : ℝ :=
  ∫ θ in Ioo a b, polyExpBasis a b c hab n θ * Polynomial.klibanovBasisFun a b n θ

theorem polyExpBasisSign_def (a b c : ℝ) (hab : a < b) (n : ℕ) :
    polyExpBasisSign a b c hab n =
      ∫ θ in Ioo a b, polyExpBasis a b c hab n θ * Polynomial.klibanovBasisFun a b n θ := by
  rfl

private def scaledKlibanovPoly (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  Real.exp (-Polynomial.klibanovMidpoint a b) • Polynomial.klibanovBasisPoly a b n

private lemma degree_scaledKlibanovPoly {a b : ℝ} (hab : a < b) (n : ℕ) :
    (scaledKlibanovPoly a b n).degree = (n : WithBot ℕ) := by
  have hsc : Real.exp (-Polynomial.klibanovMidpoint a b) ≠ 0 := (Real.exp_pos _).ne'
  rw [scaledKlibanovPoly, Polynomial.degree_smul_of_smul_regular _ (smul_right_injective ℝ hsc),
    Polynomial.degree_klibanovBasisPoly hab n]

private lemma coeff_scaledKlibanovPoly_ne_zero {a b : ℝ} (hab : a < b) (n : ℕ) :
    (scaledKlibanovPoly a b n).coeff n ≠ 0 := by
  have hdeg := degree_scaledKlibanovPoly hab n
  have hne : scaledKlibanovPoly a b n ≠ 0 :=
    Polynomial.degree_ne_bot.1 (by rw [hdeg]; exact WithBot.coe_ne_bot)
  have hnat : (scaledKlibanovPoly a b n).natDegree = n :=
    Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hlc : (scaledKlibanovPoly a b n).coeff (scaledKlibanovPoly a b n).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.2 hne
  rwa [hnat] at hlc

private lemma polyExpInner_scaledKlibanovPoly {a b : ℝ} (hab : a < b) (m n : ℕ) :
    polyExpInner a b (scaledKlibanovPoly a b m) (scaledKlibanovPoly a b n) =
      if m = n then 1 else 0 := by
  rw [polyExpInner_eq_intervalIntegral hab.le,
    ← Polynomial.intervalIntegral_klibanovBasisPoly_mul_exp hab m n]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [scaledKlibanovPoly, Polynomial.eval_smul, smul_eq_mul]
  have hexp :
      Real.exp (-Polynomial.klibanovMidpoint a b) *
        Real.exp (-Polynomial.klibanovMidpoint a b) * Real.exp (2 * θ) =
      Real.exp (2 * (θ - Polynomial.klibanovMidpoint a b)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-Polynomial.klibanovMidpoint a b) *
          (Polynomial.klibanovBasisPoly a b m).eval θ *
          (Real.exp (-Polynomial.klibanovMidpoint a b) *
            (Polynomial.klibanovBasisPoly a b n).eval θ) * Real.exp (2 * θ)
      = (Polynomial.klibanovBasisPoly a b m).eval θ *
          (Polynomial.klibanovBasisPoly a b n).eval θ *
          (Real.exp (-Polynomial.klibanovMidpoint a b) *
            Real.exp (-Polynomial.klibanovMidpoint a b) * Real.exp (2 * θ)) := by ring
    _ = (Polynomial.klibanovBasisPoly a b m).eval θ *
          (Polynomial.klibanovBasisPoly a b n).eval θ *
          Real.exp (2 * (θ - Polynomial.klibanovMidpoint a b)) := by rw [hexp]

private lemma mem_span_scaledKlibanovPoly_Iic {a b : ℝ} (hab : a < b) :
    ∀ k : ℕ, ∀ P : Polynomial ℝ, P.degree ≤ (k : WithBot ℕ) →
      P ∈ Submodule.span ℝ (scaledKlibanovPoly a b '' Iic k) := by
  intro k
  induction k with
  | zero =>
    intro P hP
    let c0 := (scaledKlibanovPoly a b 0).coeff 0
    have hc0 : c0 ≠ 0 := coeff_scaledKlibanovPoly_ne_zero hab 0
    have hEq : P = (P.coeff 0 / c0) • scaledKlibanovPoly a b 0 := by
      ext j
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rcases j with _ | j
      · exact (div_mul_cancel₀ (P.coeff 0) hc0).symm
      · have hjP : P.degree < ((j + 1 : ℕ) : WithBot ℕ) :=
          lt_of_le_of_lt hP (WithBot.coe_lt_coe.2 (Nat.succ_pos j))
        have hjQ : (scaledKlibanovPoly a b 0).degree < ((j + 1 : ℕ) : WithBot ℕ) := by
          rw [degree_scaledKlibanovPoly hab 0]
          exact WithBot.coe_lt_coe.2 (Nat.succ_pos j)
        rw [Polynomial.coeff_eq_zero_of_degree_lt hjP,
          Polynomial.coeff_eq_zero_of_degree_lt hjQ, mul_zero]
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, mem_Iic.2 le_rfl, rfl⟩)
  | succ k ih =>
    intro P hP
    let ck := (scaledKlibanovPoly a b (k + 1)).coeff (k + 1)
    have hck : ck ≠ 0 := coeff_scaledKlibanovPoly_ne_zero hab (k + 1)
    let α := P.coeff (k + 1) / ck
    let P' := P - α • scaledKlibanovPoly a b (k + 1)
    have hP'deg : P'.degree ≤ (k : WithBot ℕ) := by
      rw [Polynomial.degree_le_iff_coeff_zero]
      intro j hj
      have hkj : k < j := WithBot.coe_lt_coe.1 hj
      simp only [P', Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with rfl | hlt
      · dsimp only [α]
        change P.coeff (k + 1) - P.coeff (k + 1) / ck * ck = 0
        rw [div_mul_cancel₀ _ hck, sub_self]
      · have hjP : P.degree < (j : WithBot ℕ) :=
          lt_of_le_of_lt hP (WithBot.coe_lt_coe.2 hlt)
        have hjQ : (scaledKlibanovPoly a b (k + 1)).degree < (j : WithBot ℕ) := by
          rw [degree_scaledKlibanovPoly hab (k + 1)]
          exact WithBot.coe_lt_coe.2 hlt
        rw [Polynomial.coeff_eq_zero_of_degree_lt hjP,
          Polynomial.coeff_eq_zero_of_degree_lt hjQ, mul_zero, sub_zero]
    have hP'mem : P' ∈ Submodule.span ℝ (scaledKlibanovPoly a b '' Iic (k + 1)) :=
      Submodule.span_mono (Set.image_mono (Iic_subset_Iic.2 (Nat.le_succ k))) (ih P' hP'deg)
    have hadd : P = P' + α • scaledKlibanovPoly a b (k + 1) := by simp [P']
    rw [hadd]
    exact Submodule.add_mem _ hP'mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + 1, mem_Iic.2 le_rfl, rfl⟩))

private lemma polyExpInner_scaledKlibanovPoly_eq_zero_of_degree_lt {a b : ℝ} (hab : a < b)
    {n : ℕ} {P : Polynomial ℝ} (hP : P.degree < (n : WithBot ℕ)) :
    polyExpInner a b (scaledKlibanovPoly a b n) P = 0 := by
  rcases n with _ | k
  · have hP0 : P = 0 := by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hP
      ext j
      exact hP j (Nat.zero_le j)
    rw [hP0, polyExpInner_zero_right]
  · have hmem : P ∈ Submodule.span ℝ (scaledKlibanovPoly a b '' Iic k) :=
      mem_span_scaledKlibanovPoly_Iic hab k P (degree_le_of_degree_lt_succ hP)
    refine Submodule.span_induction (p := fun Q _ ↦
        polyExpInner a b (scaledKlibanovPoly a b (k + 1)) Q = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, hj, rfl⟩
      have hne : k + 1 ≠ j := by
        have hjk : j ≤ k := mem_Iic.1 hj
        omega
      rw [polyExpInner_scaledKlibanovPoly hab (k + 1) j, ite_eq_right hne]
    · exact polyExpInner_zero_right a b _
    · intro Q₁ Q₂ _ _ h₁ h₂
      rw [polyExpInner_add_right, h₁, h₂, add_zero]
    · intro r Q _ hQ
      rw [polyExpInner_smul_right, hQ, mul_zero]

private lemma polyExpBasisSign_eq_polyExpInner (a b c : ℝ) (hab : a < b) (n : ℕ) :
    polyExpBasisSign a b c hab n =
      polyExpInner a b (polyExpOrthPoly a b c hab n) (scaledKlibanovPoly a b n) := by
  rw [polyExpBasisSign_def, polyExpInner_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [polyExpBasis_apply, Polynomial.klibanovBasisFun_def, scaledKlibanovPoly,
    Polynomial.eval_smul, smul_eq_mul]
  have hexp : Real.exp θ * Real.exp (θ - Polynomial.klibanovMidpoint a b) =
      Real.exp (-Polynomial.klibanovMidpoint a b) * Real.exp (2 * θ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (polyExpOrthPoly a b c hab n).eval θ * Real.exp θ *
          ((Polynomial.klibanovBasisPoly a b n).eval θ *
            Real.exp (θ - Polynomial.klibanovMidpoint a b))
      = (polyExpOrthPoly a b c hab n).eval θ *
          (Polynomial.klibanovBasisPoly a b n).eval θ *
          (Real.exp θ * Real.exp (θ - Polynomial.klibanovMidpoint a b)) := by ring
    _ = (polyExpOrthPoly a b c hab n).eval θ *
          (Real.exp (-Polynomial.klibanovMidpoint a b) *
            (Polynomial.klibanovBasisPoly a b n).eval θ) * Real.exp (2 * θ) := by
          rw [hexp]; ring

private lemma scaledKlibanovPoly_eq_sign_smul_polyExpOrthPoly (a b c : ℝ) (hab : a < b) (n : ℕ) :
    scaledKlibanovPoly a b n = polyExpBasisSign a b c hab n • polyExpOrthPoly a b c hab n := by
  let R := scaledKlibanovPoly a b n - polyExpBasisSign a b c hab n • polyExpOrthPoly a b c hab n
  have hRmem : R ∈ Submodule.span ℝ (polyExpOrthPoly a b c hab '' Iic n) := by
    rw [span_polyExpOrthPoly_Iic, Polynomial.mem_degreeLE]
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [degree_scaledKlibanovPoly hab n]
    · exact (Polynomial.degree_smul_le _ _).trans (by rw [degree_polyExpOrthPoly])
  have hRorth : ∀ k ∈ Iic n, polyExpInner a b R (polyExpOrthPoly a b c hab k) = 0 := by
    intro k hk
    have hkn : k ≤ n := mem_Iic.1 hk
    rw [polyExpInner_sub_left, polyExpInner_smul_left, polyExpInner_polyExpOrthPoly]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [ite_eq_left rfl, mul_one, polyExpInner_comm, ← polyExpBasisSign_eq_polyExpInner, sub_self]
    · have hdeg : (polyExpOrthPoly a b c hab k).degree < (n : WithBot ℕ) := by
        rw [degree_polyExpOrthPoly]
        exact WithBot.coe_lt_coe.2 hlt
      rw [ite_eq_right hlt.ne', mul_zero, sub_zero]
      exact polyExpInner_scaledKlibanovPoly_eq_zero_of_degree_lt hab hdeg
  have hRR : polyExpInner a b R R = 0 := by
    refine Submodule.span_induction (p := fun Q _ ↦ polyExpInner a b R Q = 0) ?_ ?_ ?_ ?_ hRmem
    · rintro _ ⟨k, hk, rfl⟩
      exact hRorth k hk
    · exact polyExpInner_zero_right a b R
    · intro Q₁ Q₂ _ _ h₁ h₂
      rw [polyExpInner_add_right, h₁, h₂, add_zero]
    · intro r Q _ hQ
      rw [polyExpInner_smul_right, hQ, mul_zero]
  exact sub_eq_zero.1 ((polyExpInner_self_eq_zero_iff hab R).1 hRR)

/-- The comparison sign `polyExpBasisSign a b c hab n` squares to `1`. -/
@[simp, grind =]
theorem polyExpBasisSign_sq (a b c : ℝ) (hab : a < b) (n : ℕ) :
    polyExpBasisSign a b c hab n ^ 2 = 1 := by
  have h := polyExpInner_scaledKlibanovPoly hab n n
  rw [ite_eq_left rfl, scaledKlibanovPoly_eq_sign_smul_polyExpOrthPoly a b c hab n,
    polyExpInner_smul_left, polyExpInner_smul_right, polyExpInner_polyExpOrthPoly, ite_eq_left rfl,
    mul_one, ← sq] at h
  exact h

/-- Each comparison sign `polyExpBasisSign a b c hab n` equals `1` or `-1`. -/
theorem polyExpBasisSign_eq_one_or_neg_one (a b c : ℝ) (hab : a < b) (n : ℕ) :
    polyExpBasisSign a b c hab n = 1 ∨ polyExpBasisSign a b c hab n = -1 :=
  sq_eq_one_iff.1 (polyExpBasisSign_sq a b c hab n)

/-- Pointwise comparison between the canonical `Polynomial.klibanovBasisFun a b n` and
`polyExpBasis a b c hab n` on $\mathbb{R}$. -/
theorem klibanovBasisFun_eq_sign_mul_polyExpBasis (a b c : ℝ) (hab : a < b) (n : ℕ) (θ : ℝ) :
    Polynomial.klibanovBasisFun a b n θ =
      polyExpBasisSign a b c hab n * polyExpBasis a b c hab n θ := by
  have heval := congrArg (fun P : Polynomial ℝ ↦ P.eval θ * Real.exp θ)
    (scaledKlibanovPoly_eq_sign_smul_polyExpOrthPoly a b c hab n)
  dsimp only [scaledKlibanovPoly] at heval
  rw [Polynomial.eval_smul, Polynomial.eval_smul, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc,
    ← polyExpBasis_apply] at heval
  rw [Polynomial.klibanovBasisFun_def, ← heval]
  have hexp : Real.exp (θ - Polynomial.klibanovMidpoint a b) =
      Real.exp (-Polynomial.klibanovMidpoint a b) * Real.exp θ := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Pointwise comparison between `polyExpBasis a b c hab n` and the canonical
`Polynomial.klibanovBasisFun a b n` on $\mathbb{R}$. -/
theorem polyExpBasis_eq_sign_mul_klibanovBasisFun (a b c : ℝ) (hab : a < b) (n : ℕ) (θ : ℝ) :
    polyExpBasis a b c hab n θ =
      polyExpBasisSign a b c hab n * Polynomial.klibanovBasisFun a b n θ := by
  rw [klibanovBasisFun_eq_sign_mul_polyExpBasis a b c hab n θ, ← mul_assoc, ← sq,
    polyExpBasisSign_sq, one_mul]

/-- Entrywise comparison between `polyExpDerivMatrix a b c hab N` and the canonical
`Polynomial.klibanovDerivMatrix a b N`: entries agree up to the product of row and column signs
`polyExpBasisSign a b c hab m * polyExpBasisSign a b c hab n`. -/
theorem polyExpDerivMatrix_apply_eq_sign_mul_klibanovDerivMatrix (a b c : ℝ) (hab : a < b)
    (N : ℕ) (m n : Fin N) :
    polyExpDerivMatrix a b c hab N m n =
      polyExpBasisSign a b c hab m.1 * polyExpBasisSign a b c hab n.1 *
        Polynomial.klibanovDerivMatrix a b N m n := by
  rw [polyExpDerivMatrix_apply, Polynomial.klibanovDerivMatrix_apply,
    Polynomial.klibanovDerivEntry_def, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  have hfun : polyExpBasis a b c hab n.1 =
      fun t ↦ polyExpBasisSign a b c hab n.1 * Polynomial.klibanovBasisFun a b n.1 t :=
    funext (polyExpBasis_eq_sign_mul_klibanovBasisFun a b c hab n.1)
  have hderiv : deriv (polyExpBasis a b c hab n.1) θ =
      polyExpBasisSign a b c hab n.1 * deriv (Polynomial.klibanovBasisFun a b n.1) θ := by
    rw [hfun]
    exact deriv_const_mul (polyExpBasisSign a b c hab n.1)
      (Polynomial.hasDerivAt_klibanovBasisFun a b n.1 θ).differentiableAt
  rw [hderiv, polyExpBasis_eq_sign_mul_klibanovBasisFun a b c hab m.1 θ]
  ring

/-- Matrix equivalence bridge: for every $a < b$, $c \in \mathbb{R}$, and $N \in \mathbb{N}$,
`polyExpDerivMatrix a b c hab N` is diagonally sign-conjugate to the canonical
`Polynomial.klibanovDerivMatrix a b N`. -/
theorem polyExpDerivMatrix_eq_diagonal_mul_klibanovDerivMatrix (a b c : ℝ) (hab : a < b)
    (N : ℕ) :
    polyExpDerivMatrix a b c hab N =
      Matrix.diagonal (fun i : Fin N ↦ polyExpBasisSign a b c hab i.1) *
        Polynomial.klibanovDerivMatrix a b N *
        Matrix.diagonal (fun i : Fin N ↦ polyExpBasisSign a b c hab i.1) := by
  ext m n
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
    polyExpDerivMatrix_apply_eq_sign_mul_klibanovDerivMatrix]
  ring

/-- Canonical $(0, 2\pi)$ specialization (Klibanov polynomial–exponential basis) of
`polyExpBasis`. -/
def klibanovPolyExpBasis (c : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  polyExpBasis 0 (2 * Real.pi) c Real.two_pi_pos n θ

theorem klibanovPolyExpBasis_def (c : ℝ) (n : ℕ) :
    klibanovPolyExpBasis c n = polyExpBasis 0 (2 * Real.pi) c Real.two_pi_pos n := by
  rfl

@[simp, grind =]
theorem klibanovPolyExpBasis_apply (c : ℝ) (n : ℕ) (θ : ℝ) :
    klibanovPolyExpBasis c n θ = polyExpBasis 0 (2 * Real.pi) c Real.two_pi_pos n θ := by
  rfl

/-- Canonical $(0, 2\pi)$ specialization of the $N \times N$ Galerkin derivative matrix,
factored onto `Polynomial.klibanovDerivMatrix 0 (2 * Real.pi) N` via diagonal sign conjugation
matching the orientation of `polyExpBasis`. -/
def klibanovDerivMatrix (c : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i : Fin N ↦ polyExpBasisSign 0 (2 * Real.pi) c Real.two_pi_pos i.1) *
    Polynomial.klibanovDerivMatrix 0 (2 * Real.pi) N *
    Matrix.diagonal (fun i : Fin N ↦ polyExpBasisSign 0 (2 * Real.pi) c Real.two_pi_pos i.1)

theorem klibanovDerivMatrix_def (c : ℝ) (N : ℕ) :
    klibanovDerivMatrix c N = polyExpDerivMatrix 0 (2 * Real.pi) c Real.two_pi_pos N :=
  (polyExpDerivMatrix_eq_diagonal_mul_klibanovDerivMatrix 0 (2 * Real.pi) c
    Real.two_pi_pos N).symm

@[simp, grind =]
theorem klibanovDerivMatrix_apply (c : ℝ) (N : ℕ) (m n : Fin N) :
    klibanovDerivMatrix c N m n = polyExpDerivMatrix 0 (2 * Real.pi) c Real.two_pi_pos N m n := by
  rw [klibanovDerivMatrix_def]

/-- For every $n \in \mathbb{N}$, the polynomial $P_n' + P_n$ has exact degree $n$. -/
@[simp, grind =]
theorem degree_derivative_add_polyExpOrthPoly (a b c : ℝ) (hab : a < b) (n : ℕ) :
    ((polyExpOrthPoly a b c hab n).derivative + polyExpOrthPoly a b c hab n).degree = n := by
  rw [Polynomial.degree_add_eq_right_of_degree_lt
    (Polynomial.degree_derivative_lt (polyExpOrthPoly_ne_zero a b c hab n)),
    degree_polyExpOrthPoly]

/-- For every $n \in \mathbb{N}$, the $L^2(a, b)$ norm squared of $\Psi_n'$ is strictly positive:
$\int_a^b \Psi_n'(\theta)^2\,d\theta > 0$. -/
theorem setIntegral_deriv_polyExpBasis_sq_pos (a b c : ℝ) (hab : a < b) (n : ℕ) :
    0 < ∫ θ in Ioo a b, (deriv (polyExpBasis a b c hab n) θ) ^ 2 := by
  let Q := (polyExpOrthPoly a b c hab n).derivative + polyExpOrthPoly a b c hab n
  have hQ : Q ≠ 0 := by
    intro h0
    have hdeg := degree_derivative_add_polyExpOrthPoly a b c hab n
    rw [show (polyExpOrthPoly a b c hab n).derivative + polyExpOrthPoly a b c hab n = Q from rfl,
      h0, Polynomial.degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  have hcongr : (fun θ ↦ (deriv (polyExpBasis a b c hab n) θ) ^ 2) =
      fun θ ↦ Q.eval θ * Q.eval θ * Real.exp (2 * θ) := by
    ext θ
    rw [deriv_polyExpBasis, sq, two_mul, Real.exp_add]
    simp only [Q, Polynomial.eval_add]
    ring
  rw [hcongr, ← polyExpInner_def]
  exact polyExpInner_self_pos hab hQ

/-- For every $n \in \mathbb{N}$, $\Psi_n'$ does not vanish identically on $(a, b)$. -/
theorem exists_mem_Ioo_deriv_polyExpBasis_ne_zero (a b c : ℝ) (hab : a < b) (n : ℕ) :
    ∃ θ ∈ Ioo a b, deriv (polyExpBasis a b c hab n) θ ≠ 0 := by
  by_contra! hzero
  have hint0 : (∫ θ in Ioo a b, (deriv (polyExpBasis a b c hab n) θ) ^ 2) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ by simp [hzero θ hθ]
  exact (setIntegral_deriv_polyExpBasis_sq_pos a b c hab n).ne' hint0

/-- For every $n \in \mathbb{N}$, $\Psi_n'$ is not identically zero on $[a, b]$. -/
theorem exists_mem_Icc_deriv_polyExpBasis_ne_zero (a b c : ℝ) (hab : a < b) (n : ℕ) :
    ∃ θ ∈ Icc a b, deriv (polyExpBasis a b c hab n) θ ≠ 0 := by
  obtain ⟨θ, hθ, hne⟩ := exists_mem_Ioo_deriv_polyExpBasis_ne_zero a b c hab n
  exact ⟨θ, Ioo_subset_Icc_self hθ, hne⟩

private lemma polyExpDerivMatrix_eq_polyExpInner (a b c : ℝ) (hab : a < b) (N : ℕ)
    (m n : Fin N) :
    polyExpDerivMatrix a b c hab N m n =
      polyExpInner a b (polyExpOrthPoly a b c hab n.1).derivative
          (polyExpOrthPoly a b c hab m.1) +
        polyExpInner a b (polyExpOrthPoly a b c hab n.1) (polyExpOrthPoly a b c hab m.1) := by
  rw [polyExpDerivMatrix_apply, ← polyExpInner_add_left, polyExpInner_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [deriv_polyExpBasis, polyExpBasis_apply, Polynomial.eval_add, two_mul, Real.exp_add]
  ring

private lemma polyExpInner_derivative_eq_zero_of_le (a b c : ℝ) (hab : a < b) {m n : ℕ}
    (hnm : n ≤ m) :
    polyExpInner a b (polyExpOrthPoly a b c hab n).derivative
      (polyExpOrthPoly a b c hab m) = 0 := by
  rcases n with _ | k
  · rw [polyExpOrthPoly_zero, Polynomial.derivative_C, polyExpInner_zero_left]
  · have hdeg_lt : (polyExpOrthPoly a b c hab (k + 1)).derivative.degree < (k + 1 : ℕ) := by
      calc (polyExpOrthPoly a b c hab (k + 1)).derivative.degree
        _ < (polyExpOrthPoly a b c hab (k + 1)).degree :=
          Polynomial.degree_derivative_lt (polyExpOrthPoly_ne_zero a b c hab (k + 1))
        _ = (k + 1 : ℕ) := degree_polyExpOrthPoly a b c hab (k + 1)
    have hmem : (polyExpOrthPoly a b c hab (k + 1)).derivative ∈
        Submodule.span ℝ (polyExpOrthPoly a b c hab '' Iic k) := by
      rw [span_polyExpOrthPoly_Iic]
      exact Polynomial.mem_degreeLE.2 (degree_le_of_degree_lt_succ hdeg_lt)
    refine Submodule.span_induction (p := fun Q _ ↦
        polyExpInner a b Q (polyExpOrthPoly a b c hab m) = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, hj, rfl⟩
      have hjm : j ≠ m := by
        have hjk : j ≤ k := mem_Iic.1 hj
        omega
      simp [polyExpInner_polyExpOrthPoly, hjm]
    · exact polyExpInner_zero_left a b _
    · intro Q₁ Q₂ _ _ h₁ h₂
      rw [polyExpInner_add_left, h₁, h₂, add_zero]
    · intro r Q _ hQ
      rw [polyExpInner_smul_left, hQ, mul_zero]

/-- Strict subdiagonal vanishing of the Galerkin differentiation matrix:
if $n < m$, then $S^{(N)}_{m, n} = 0$. -/
theorem polyExpDerivMatrix_eq_zero_of_lt (a b c : ℝ) (hab : a < b) {N : ℕ} {m n : Fin N}
    (hnm : n < m) :
    polyExpDerivMatrix a b c hab N m n = 0 := by
  have hne : n.1 ≠ m.1 := Fin.val_ne_of_ne hnm.ne
  rw [polyExpDerivMatrix_eq_polyExpInner,
    polyExpInner_derivative_eq_zero_of_le a b c hab hnm.le,
    polyExpInner_polyExpOrthPoly]
  simp [hne]

/-- The Galerkin differentiation matrix `polyExpDerivMatrix a b c hab N` is upper triangular. -/
theorem isUpperTriangular_polyExpDerivMatrix (a b c : ℝ) (hab : a < b) (N : ℕ) :
    (polyExpDerivMatrix a b c hab N).IsUpperTriangular :=
  fun _ _ hnm ↦ polyExpDerivMatrix_eq_zero_of_lt a b c hab hnm

/-- Unit diagonal of the Galerkin differentiation matrix: $S^{(N)}_{n, n} = 1$ for every
$0 \le n < N$. -/
@[simp, grind =]
theorem polyExpDerivMatrix_diag (a b c : ℝ) (hab : a < b) (N : ℕ) (n : Fin N) :
    polyExpDerivMatrix a b c hab N n n = 1 := by
  rw [polyExpDerivMatrix_eq_polyExpInner,
    polyExpInner_derivative_eq_zero_of_le a b c hab le_rfl,
    polyExpInner_polyExpOrthPoly]
  simp

/-- For every truncation order $N \in \mathbb{N}$, the Galerkin differentiation matrix satisfies
$\det S^{(N)} = 1$. -/
@[simp, grind =]
theorem det_polyExpDerivMatrix (a b c : ℝ) (hab : a < b) (N : ℕ) :
    (polyExpDerivMatrix a b c hab N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_polyExpDerivMatrix a b c hab N)]
  simp

/-- For every truncation order $N \in \mathbb{N}$, the Galerkin differentiation matrix
`polyExpDerivMatrix a b c hab N` is invertible in $M_N(\mathbb{R})$. -/
theorem isUnit_polyExpDerivMatrix (a b c : ℝ) (hab : a < b) (N : ℕ) :
    IsUnit (polyExpDerivMatrix a b c hab N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_polyExpDerivMatrix]
  exact isUnit_one

/-- Upper-triangularity of the Klibanov $(0, 2\pi)$ Galerkin derivative matrix, transported from
`Polynomial.klibanovDerivMatrix_eq_zero_of_lt`. -/
theorem isUpperTriangular_klibanovDerivMatrix (c : ℝ) (N : ℕ) :
    (klibanovDerivMatrix c N).IsUpperTriangular := by
  intro m n hnm
  have hlt : n < m := hnm
  rw [klibanovDerivMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Polynomial.klibanovDerivMatrix_eq_zero_of_lt Real.two_pi_pos N hlt, mul_zero, zero_mul]

@[simp, grind =]
theorem det_klibanovDerivMatrix (c : ℝ) (N : ℕ) : (klibanovDerivMatrix c N).det = 1 := by
  simp only [klibanovDerivMatrix, Matrix.det_mul, Matrix.det_diagonal,
    Polynomial.det_klibanovDerivMatrix_eq_one Real.two_pi_pos N, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simpa [sq] using polyExpBasisSign_sq 0 (2 * Real.pi) c Real.two_pi_pos i.1

/-- Invertibility of the Klibanov $(0, 2\pi)$ Galerkin derivative matrix for every $N \in
\mathbb{N}$, transported from `Polynomial.isUnit_det_klibanovDerivMatrix`. -/
theorem isUnit_klibanovDerivMatrix (c : ℝ) (N : ℕ) : IsUnit (klibanovDerivMatrix c N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_klibanovDerivMatrix]
  exact isUnit_one

/-- For any mode family $\varphi \colon \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ whose initial
mode $\varphi_0$ is constant on $(a, b)$ and any truncation order $N \ge 1$, the first column of
the Galerkin differentiation matrix $T^{(N)}_{m, n} = \int_a^b \varphi_n'(\theta)\,\varphi_m(\theta)
\,d\theta$ vanishes identically. -/
theorem galerkinDerivMatrix_col_zero_of_const_init (a b c₀ : ℝ) {φ : ℕ → ℝ → ℝ}
    (hφ₀ : ∀ θ ∈ Ioo a b, φ 0 θ = c₀) {N : ℕ} (hN : 1 ≤ N) (m : Fin N) :
    Matrix.of (fun m n : Fin N ↦ ∫ θ in Ioo a b, deriv (φ n.1) θ * φ m.1 θ) m ⟨0, hN⟩ = 0 := by
  rw [Matrix.of_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
  have hev : φ 0 =ᶠ[nhds θ] fun _ ↦ c₀ :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ) hφ₀
  rw [hev.deriv_eq, deriv_const, zero_mul]

/-- Contrast with constant-mode bases: for any family $\varphi \colon \mathbb{N} \to \mathbb{R} \to
\mathbb{R}$ whose initial mode $\varphi_0$ is constant on $(a, b)$ and any $N \ge 1$, the Galerkin
differentiation matrix $T^{(N)}_{m, n} = \int_a^b \varphi_n'(\theta)\,\varphi_m(\theta)\,d\theta$
is singular ($\det T^{(N)} = 0$). -/
theorem det_galerkinDerivMatrix_eq_zero_of_const_init (a b c₀ : ℝ) {φ : ℕ → ℝ → ℝ}
    (hφ₀ : ∀ θ ∈ Ioo a b, φ 0 θ = c₀) {N : ℕ} (hN : 1 ≤ N) :
    (Matrix.of fun m n : Fin N ↦ ∫ θ in Ioo a b, deriv (φ n.1) θ * φ m.1 θ).det = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero ⟨0, hN⟩
    (galerkinDerivMatrix_col_zero_of_const_init a b c₀ hφ₀ hN)

/-- Concrete Fourier cosine witness: for every interval $(a, b)$ and every truncation order
$N \ge 1$, the Galerkin differentiation matrix built from the cosine modes
$\theta \mapsto \cos(n \theta)$ ($n \ge 0$) has determinant zero. -/
theorem det_cosineGalerkinDerivMatrix_eq_zero (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (Matrix.of fun m n : Fin N ↦
      ∫ θ in Ioo a b,
        deriv (fun t ↦ Real.cos ((n.1 : ℝ) * t)) θ * Real.cos ((m.1 : ℝ) * θ)).det = 0 :=
  det_galerkinDerivMatrix_eq_zero_of_const_init a b 1 (φ := fun n t ↦ Real.cos ((n : ℝ) * t))
    (fun θ _ ↦ by simp) hN

end PaperLib.EllipticCarleman

end
