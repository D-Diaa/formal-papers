module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Error Functions: Integral Definition, Symmetries, Factorization, and Ray Asymptotics

This module develops the real and boosted generalized error functions $E_n(\mathcal{M}; u)$ and
$\Phi^E(s; v; x)$ introduced by Alexandrov, Banerjee, Manschot, and Pioline (2018) and Nazaroglu
(2018) to construct smooth kernels of indefinite theta series. All results are established under
standard Lean axioms.

## Main declarations

* `GeneralizedError.realSign`, `GeneralizedError.kroneckerZero`, `GeneralizedError.kroneckerSpace`:
  balanced real sign function ($\mathrm{sgn}(0) = 0$) and real/vector Kronecker zero indicators.
* `GeneralizedError.colVec`, `GeneralizedError.generalizedErf`: column vectors of an $n \times n$
  parameter matrix $\mathcal{M}$ and the $n$-tuple generalized error function $E_n(\mathcal{M}; u)$
  defined by Gaussian convolution on $\mathbb{R}^n$.
* `GeneralizedError.boostedErf`, `GeneralizedError.asymptoticSignSum`: basis-independent boosted
  generalized error function $\Phi^E(s; v; x)$ on a finite-dimensional real inner product space and
  its large-argument ray limit $\mathsf{S}(s; v; x)$.
* `GeneralizedError.generalizedErf_zero`, `GeneralizedError.generalizedErf_one`,
  `GeneralizedError.generalizedErf_one_of_pos`, `GeneralizedError.boostedErf_singleton`: rank-$0$
  and rank-$1$ evaluations in terms of `TauCeti.Real.erf`.
* `GeneralizedError.abs_boostedErf_le_one`, `GeneralizedError.boostedErf_neg`,
  `GeneralizedError.boostedErf_zero_of_odd`, `GeneralizedError.boostedErf_union_orthogonal`,
  `GeneralizedError.tendsto_boostedErf_smul_atTop`: boundedness, parity, orthogonal block
  factorization, and large-argument ray asymptotics.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace GeneralizedError

/-! ### Balanced real sign and Kronecker zero indicators -/

/-- Balanced real sign function taking $+1$ on $(0, \infty)$, $-1$ on $(-\infty, 0)$, and $0$ at
$0$. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by
  rfl

@[simp, grind =]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign]

/-- Evaluation of `realSign` on positive reals. -/
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign, hx]

/-- Evaluation of `realSign` on negative reals. -/
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  have hnp : ¬ 0 < x := not_lt.mpr hx.le
  simp [realSign, hnp, hx]

@[simp, grind =]
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_pos (neg_pos.mpr hx), neg_neg]
  · simp
  · rw [realSign_of_pos hx, realSign_of_neg (neg_lt_zero.mpr hx)]

/-- Multiplicativity $\mathrm{sgn}(x y) = \mathrm{sgn}(x)\,\mathrm{sgn}(y)$ of the balanced real
sign function. -/
theorem realSign_mul (x y : ℝ) : realSign (x * y) = realSign x * realSign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [realSign_of_neg hx, realSign_of_neg hy, realSign_of_pos (mul_pos_of_neg_of_neg hx hy)]
    ring
  · simp
  · rw [realSign_of_neg hx, realSign_of_pos hy, realSign_of_neg (mul_neg_of_neg_of_pos hx hy)]
    ring
  · simp
  · simp
  · simp
  · rw [realSign_of_pos hx, realSign_of_neg hy, realSign_of_neg (mul_neg_of_pos_of_neg hx hy)]
    ring
  · simp
  · rw [realSign_of_pos hx, realSign_of_pos hy, realSign_of_pos (mul_pos hx hy)]
    ring

/-- Positive left rescaling leaves `realSign` unchanged. -/
theorem realSign_mul_pos_left {c : ℝ} (hc : 0 < c) (x : ℝ) :
    realSign (c * x) = realSign x := by
  rw [realSign_mul, realSign_of_pos hc, one_mul]

/-- Uniform bound $|\mathrm{sgn}(x)| \le 1$. -/
theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSign_of_neg hx]
  · simp
  · simp [realSign_of_pos hx]

/-- Uniform bound $|\mathrm{sgn}(x) - \mathrm{sgn}(y)| \le 2$. -/
theorem abs_realSign_sub_le_two (x y : ℝ) : |realSign x - realSign y| ≤ 2 := by
  calc
    |realSign x - realSign y| ≤ |realSign x| + |realSign y| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_realSign_le_one x) (abs_realSign_le_one y)
    _ = 2 := by norm_num

/-- Whenever $\mathrm{sgn}(x) \ne \mathrm{sgn}(y)$, the product $x y$ is nonpositive. -/
theorem mul_nonpos_of_realSign_sub_ne_zero {x y : ℝ}
    (h : realSign x - realSign y ≠ 0) : x * y ≤ 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exfalso
      apply h
      simp [realSign_of_neg hx, realSign_of_neg hy]
    · simp
    · exact (mul_neg_of_neg_of_pos hx hy).le
  · simp
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact (mul_neg_of_pos_of_neg hx hy).le
    · simp
    · exfalso
      apply h
      simp [realSign_of_pos hx, realSign_of_pos hy]

/-- Real Kronecker indicator equal to $1$ at $0$ and $0$ elsewhere. -/
def kroneckerZero (x : ℝ) : ℝ :=
  if x = 0 then 1 else 0

theorem kroneckerZero_def (x : ℝ) : kroneckerZero x = if x = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem kroneckerZero_zero : kroneckerZero 0 = 1 := by
  simp [kroneckerZero]

/-- Evaluation of `kroneckerZero` away from zero. -/
theorem kroneckerZero_of_ne {x : ℝ} (hx : x ≠ 0) : kroneckerZero x = 0 := by
  simp [kroneckerZero, hx]

@[simp, grind =]
theorem kroneckerZero_neg (x : ℝ) : kroneckerZero (-x) = kroneckerZero x := by
  simp [kroneckerZero, neg_eq_zero]

/-- Nonzero left rescaling leaves `kroneckerZero` unchanged. -/
theorem kroneckerZero_mul_ne_zero {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    kroneckerZero (c * x) = kroneckerZero x := by
  simp [kroneckerZero, mul_eq_zero, hc]

/-- Vector Kronecker indicator equal to $1$ at the zero vector and $0$ elsewhere. -/
def kroneckerSpace {V : Type*} [Zero V] (v : V) : ℝ :=
  by classical exact if v = 0 then 1 else 0

theorem kroneckerSpace_def {V : Type*} [Zero V] [DecidableEq V] (v : V) :
    kroneckerSpace v = if v = 0 then 1 else 0 := by
  classical
  simp [kroneckerSpace]

@[simp, grind =]
theorem kroneckerSpace_zero {V : Type*} [Zero V] : kroneckerSpace (0 : V) = 1 := by
  simp [kroneckerSpace]

/-- Evaluation of `kroneckerSpace` on nonzero vectors. -/
theorem kroneckerSpace_of_ne {V : Type*} [Zero V] {v : V} (hv : v ≠ 0) :
    kroneckerSpace v = 0 := by
  simp [kroneckerSpace, hv]

@[simp, grind =]
theorem kroneckerSpace_neg {V : Type*} [AddGroup V] (v : V) :
    kroneckerSpace (-v) = kroneckerSpace v := by
  by_cases hv : v = 0 <;> simp [kroneckerSpace, hv]

/-- Nonzero scalar multiplication leaves `kroneckerSpace` unchanged. -/
theorem kroneckerSpace_smul_of_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ} (hc : c ≠ 0) (v : V) :
    kroneckerSpace (c • v) = kroneckerSpace v := by
  by_cases hv : v = 0 <;> simp [kroneckerSpace, hv, hc]

/-! ### Normalized Euclidean Gaussian integral -/

private lemma norm_sq_euclideanSpace {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma integrable_exp_neg_pi_sq :
    Integrable (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq Real.pi_pos

private lemma integral_exp_neg_pi_sq :
    (∫ t : ℝ, Real.exp (-Real.pi * t ^ 2)) = 1 := by
  rw [integral_gaussian Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one]

/-- Unit normalization $\int_{\mathbb{R}^\iota} e^{-\pi \|x\|^2}\,\mathrm{d}x = 1$ on any
finite-dimensional Euclidean space. -/
theorem integral_exp_neg_pi_norm_sq {ι : Type*} [Fintype ι] :
    (∫ x : EuclideanSpace ℝ ι, Real.exp (-Real.pi * ‖x‖ ^ 2)) = 1 := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  let g : (ι → ℝ) → ℝ := fun f ↦ ∏ i : ι, Real.exp (-Real.pi * (f i) ^ 2)
  have hcongr : (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)) =
      fun x ↦ g ((MeasurableEquiv.toLp 2 (ι → ℝ)).symm x) := by
    ext x
    have hsymm : (MeasurableEquiv.toLp 2 (ι → ℝ)).symm x = x.ofLp := rfl
    simp only [g, hsymm, norm_sq_euclideanSpace, Finset.mul_sum, ← Real.exp_sum]
  rw [hcongr, hmp.integral_comp' g]
  dsimp only [g]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow
    (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2)), integral_exp_neg_pi_sq, one_pow]

/-- Integrability of the unit Gaussian density $x \mapsto e^{-\pi \|x\|^2}$ on
`EuclideanSpace ℝ ι`. -/
theorem integrable_exp_neg_pi_norm_sq {ι : Type*} [Fintype ι] :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  let g : (ι → ℝ) → ℝ := fun f ↦ ∏ i : ι, Real.exp (-Real.pi * (f i) ^ 2)
  have hg : Integrable g := Integrable.fintype_prod fun _ ↦ integrable_exp_neg_pi_sq
  have hcomp : Integrable (g ∘ (MeasurableEquiv.toLp 2 (ι → ℝ)).symm) :=
    (hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding).mpr hg
  refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  have hsymm : (MeasurableEquiv.toLp 2 (ι → ℝ)).symm x = x.ofLp := rfl
  simp only [Function.comp_apply, g, hsymm, norm_sq_euclideanSpace, Finset.mul_sum,
    ← Real.exp_sum]

private lemma measurable_realSign : Measurable realSign := by
  unfold realSign
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-! ### Column vectors, matrix generalized error function, and boosted generalized error function -/

/-- The $i$-th column vector $\mathfrak{m}_i = \mathcal{M}_{\cdot i}$ of an $n \times n$ real
matrix $\mathcal{M}$, viewed in `EuclideanSpace ℝ (Fin n)`. -/
def colVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ M k i

theorem colVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    colVec M i = WithLp.toLp 2 fun k ↦ M k i := by
  rfl

@[simp, grind =]
theorem colVec_ofLp_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    (colVec M i).ofLp k = M k i := by
  rfl

/-- Inner product of the $i$-th column vector of $\mathcal{M}$ with $x$ equals
$(\mathcal{M}^T x)_i$. -/
theorem inner_colVec_eq_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪colVec M i, x⟫ = (M.transpose.mulVec x.ofLp) i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, mul_comm, colVec]

/-- The $n$-tuple generalized error function
$E_n(\mathcal{M}; u) = \int_{\mathbb{R}^n} e^{-\pi \|u - x\|^2}
\prod_{i=1}^n \mathrm{sgn}((\mathcal{M}^T x)_i)\,\mathrm{d}x$. -/
def generalizedErf (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n),
    Real.exp (-Real.pi * ‖u - x‖ ^ 2) * ∏ i : Fin n, realSign ⟪colVec M i, x⟫

theorem generalizedErf_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    generalizedErf n M u =
      ∫ x : EuclideanSpace ℝ (Fin n),
        Real.exp (-Real.pi * ‖u - x‖ ^ 2) * ∏ i : Fin n, realSign ⟪colVec M i, x⟫ := by
  rfl

/-- Translation change of variables $x = u + y$ in $E_n(\mathcal{M}; u)$. -/
theorem generalizedErf_eq_integral_shift (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    generalizedErf n M u =
      ∫ y : EuclideanSpace ℝ (Fin n),
        Real.exp (-Real.pi * ‖y‖ ^ 2) * ∏ i : Fin n, realSign ⟪colVec M i, u + y⟫ := by
  rw [generalizedErf_def, ← integral_add_left_eq_self _ u]
  congr 1
  ext y
  have hsub : u - (u + y) = -y := by abel
  rw [hsub, norm_neg]

/-- Boosted generalized error function $\Phi^E(s; v; x)$ associated to a finite family of vectors
$(v_i)_{i \in s}$ in a finite-dimensional real inner product space $V$. -/
def boostedErf {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Finset ι) (v : ι → V) (x : V) : ℝ :=
  let b := stdOrthonormalBasis ℝ V
  ∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
    Real.exp (-Real.pi * ‖y‖ ^ 2) * ∏ i ∈ s, realSign ⟪v i, x + b.repr.symm y⟫

theorem boostedErf_def {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Finset ι) (v : ι → V) (x : V) :
    boostedErf s v x =
      ∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
        Real.exp (-Real.pi * ‖y‖ ^ 2) *
          ∏ i ∈ s, realSign ⟪v i, x + (stdOrthonormalBasis ℝ V).repr.symm y⟫ := by
  rfl

/-- Orthonormal-basis independence of `boostedErf`: evaluating the Gaussian integral in any
orthonormal basis `b` of `V` gives the same value. -/
theorem boostedErf_eq_integral_orthonormalBasis {ι κ V : Type*} [Fintype κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (b : OrthonormalBasis κ ℝ V) (s : Finset ι) (v : ι → V) (x : V) :
    boostedErf s v x =
      ∫ y : EuclideanSpace ℝ κ,
        Real.exp (-Real.pi * ‖y‖ ^ 2) * ∏ i ∈ s, realSign ⟪v i, x + b.repr.symm y⟫ := by
  let b₀ := stdOrthonormalBasis ℝ V
  let e : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    b.repr.symm.trans b₀.repr
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  rw [boostedErf_def, ← hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  congr 1
  ext y
  simp [e, b₀]

/-- Unshifted coordinate integral representation of `boostedErf` in any orthonormal basis `b` of
`V`, matching $E_n(\mathcal{M}; \mathfrak{u})$ with $\mathcal{M}_{ij} = \langle b_i, v_j \rangle$
and $\mathfrak{u}_i = \langle b_i, x \rangle$. -/
theorem boostedErf_eq_integral_sub_orthonormalBasis {ι κ V : Type*} [Fintype κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (b : OrthonormalBasis κ ℝ V) (s : Finset ι) (v : ι → V) (x : V) :
    boostedErf s v x =
      ∫ z : EuclideanSpace ℝ κ,
        Real.exp (-Real.pi * ‖b.repr x - z‖ ^ 2) * ∏ i ∈ s, realSign ⟪v i, b.repr.symm z⟫ := by
  rw [boostedErf_eq_integral_orthonormalBasis b s v x]
  symm
  rw [← integral_add_left_eq_self _ (b.repr x)]
  congr 1
  ext y
  have hsub : b.repr x - (b.repr x + y) = -y := by abel
  have hlin : b.repr.symm (b.repr x + y) = x + b.repr.symm y := by
    rw [map_add, LinearIsometryEquiv.symm_apply_apply]
  rw [hsub, norm_neg, hlin]

/-- Compatibility between `boostedErf` on the columns of $\mathcal{M}$ and `generalizedErf`. -/
theorem boostedErf_univ_colVec (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    boostedErf Finset.univ (colVec M) u = generalizedErf n M u := by
  rw [boostedErf_eq_integral_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
    generalizedErf_eq_integral_shift]
  rfl

@[simp, grind =]
theorem boostedErf_empty {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (v : ι → V) (x : V) :
    boostedErf (∅ : Finset ι) v x = 1 := by
  rw [boostedErf_def]
  simpa using (integral_exp_neg_pi_norm_sq (ι := Fin (Module.finrank ℝ V)))

@[simp, grind =]
theorem generalizedErf_zero (M : Matrix (Fin 0) (Fin 0) ℝ) (u : EuclideanSpace ℝ (Fin 0)) :
    generalizedErf 0 M u = 1 := by
  rw [← boostedErf_univ_colVec, Finset.univ_eq_empty, boostedErf_empty]

/-! ### Symmetries, bounds, and invariance properties -/

private lemma abs_prod_realSign_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∏ i ∈ s, realSign (f i)| ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
      rw [Finset.prod_cons, abs_mul]
      calc
        |realSign (f a)| * |∏ i ∈ t, realSign (f i)| ≤ 1 * 1 :=
          mul_le_mul (abs_realSign_le_one (f a)) ih (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1

private lemma aestronglyMeasurable_prod_realSign {ι κ V : Type*} [Fintype κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : OrthonormalBasis κ ℝ V)
    (s : Finset ι) (v : ι → V) (x : V) :
    AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ κ ↦ ∏ i ∈ s, realSign ⟪v i, x + b.repr.symm y⟫) volume := by
  refine Measurable.aestronglyMeasurable ?_
  refine Finset.measurable_prod s fun i _ ↦ measurable_realSign.comp ?_
  exact Continuous.measurable (continuous_const.inner
    (continuous_const.add b.repr.symm.continuous))

/-- Uniform modulus bound $|\Phi^E(s; v; x)| \le 1$. -/
theorem abs_boostedErf_le_one {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Finset ι) (v : ι → V) (x : V) :
    |boostedErf s v x| ≤ 1 := by
  rw [boostedErf_def, ← Real.norm_eq_abs]
  calc
    ‖∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
        Real.exp (-Real.pi * ‖y‖ ^ 2) *
          ∏ i ∈ s, realSign ⟪v i, x + (stdOrthonormalBasis ℝ V).repr.symm y⟫‖
      ≤ ∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
          ‖Real.exp (-Real.pi * ‖y‖ ^ 2) *
            ∏ i ∈ s, realSign ⟪v i, x + (stdOrthonormalBasis ℝ V).repr.symm y⟫‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), Real.exp (-Real.pi * ‖y‖ ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          integrable_exp_neg_pi_norm_sq (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_prod_realSign_le_one _ _)
    _ = 1 := integral_exp_neg_pi_norm_sq

/-- Uniform modulus bound $|E_n(\mathcal{M}; u)| \le 1$. -/
theorem abs_generalizedErf_le_one (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    |generalizedErf n M u| ≤ 1 := by
  rw [← boostedErf_univ_colVec]
  exact abs_boostedErf_le_one _ _ _

/-- Parity of the boosted generalized error function under $x \mapsto -x$. -/
theorem boostedErf_neg {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Finset ι) (v : ι → V) (x : V) :
    boostedErf s v (-x) = (-1 : ℝ) ^ s.card * boostedErf s v x := by
  let b := stdOrthonormalBasis ℝ V
  rw [boostedErf_def, boostedErf_def, ← integral_neg_eq_self, ← integral_const_mul]
  congr 1
  ext y
  have hprod :
      (∏ i ∈ s, realSign ⟪v i, -x + b.repr.symm (-y)⟫) =
        (-1 : ℝ) ^ s.card * ∏ i ∈ s, realSign ⟪v i, x + b.repr.symm y⟫ := by
    have hstep : ∀ i ∈ s,
        realSign ⟪v i, -x + b.repr.symm (-y)⟫ = -realSign ⟪v i, x + b.repr.symm y⟫ := by
      intro i _
      have hv : -x + b.repr.symm (-y) = -(x + b.repr.symm y) := by
        rw [map_neg]
        abel
      rw [hv, inner_neg_right, realSign_neg]
    rw [Finset.prod_congr rfl hstep, Finset.prod_neg]
  rw [norm_neg, hprod]
  ring

/-- Parity $E_n(\mathcal{M}; -u) = (-1)^n E_n(\mathcal{M}; u)$. -/
theorem generalizedErf_neg (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    generalizedErf n M (-u) = (-1 : ℝ) ^ n * generalizedErf n M u := by
  rw [← boostedErf_univ_colVec, ← boostedErf_univ_colVec, boostedErf_neg, Finset.card_fin]

/-- Odd-cardinality boosted generalized error functions vanish at the origin. -/
theorem boostedErf_zero_of_odd {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Finset ι} (hs : Odd s.card) (v : ι → V) :
    boostedErf s v 0 = 0 := by
  have h := boostedErf_neg s v 0
  rw [neg_zero, hs.neg_one_pow, neg_one_mul] at h
  linarith

/-- Odd-rank generalized error functions vanish at the origin. -/
theorem generalizedErf_zero_of_odd {n : ℕ} (hn : Odd n) (M : Matrix (Fin n) (Fin n) ℝ) :
    generalizedErf n M 0 = 0 := by
  rw [← boostedErf_univ_colVec]
  exact boostedErf_zero_of_odd (by simpa using hn) (colVec M)

/-- Positive rescaling of the parameter vectors leaves `boostedErf` unchanged. -/
theorem boostedErf_congr_smul_pos {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Finset ι} {v w : ι → V} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 < c i) (hw : ∀ i ∈ s, w i = c i • v i) (x : V) :
    boostedErf s w x = boostedErf s v x := by
  rw [boostedErf_def, boostedErf_def]
  congr 1
  ext y
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hw i hi, inner_smul_left, RCLike.conj_to_real, realSign_mul_pos_left (hc i hi)]

/-- Reindexing invariance of `boostedErf` along an injective map on indices. -/
theorem boostedErf_map {ι ι' V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : ι ↪ ι') (s : Finset ι) (v : ι' → V) (x : V) :
    boostedErf (s.map f) v x = boostedErf s (v ∘ f) x := by
  simp [boostedErf_def, Finset.prod_map]

/-- `boostedErf` depends on `x` only through the inner products $\langle v_i, x \rangle$ for
$i \in s$; in particular replacing $x$ by its orthogonal projection onto $\mathrm{Span}(v(s))$
leaves $\Phi^E(s; v; x)$ unchanged. -/
theorem boostedErf_eq_of_inner_eq {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Finset ι} {v : ι → V} {x x' : V}
    (hx : ∀ i ∈ s, ⟪v i, x⟫ = ⟪v i, x'⟫) :
    boostedErf s v x = boostedErf s v x' := by
  rw [boostedErf_def, boostedErf_def]
  congr 1
  ext y
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [inner_add_right, inner_add_right, hx i hi]

/-! ### Orthogonal block factorization and isometric invariance -/

private lemma integral_prod_euclideanSpace {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (f₁ : EuclideanSpace ℝ κ₁ → ℝ) (f₂ : EuclideanSpace ℝ κ₂ → ℝ) :
    (∫ z : WithLp 2 (EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂),
        Real.exp (-Real.pi * ‖z‖ ^ 2) * (f₁ z.ofLp.1 * f₂ z.ofLp.2)) =
      (∫ y₁ : EuclideanSpace ℝ κ₁, Real.exp (-Real.pi * ‖y₁‖ ^ 2) * f₁ y₁) *
        (∫ y₂ : EuclideanSpace ℝ κ₂, Real.exp (-Real.pi * ‖y₂‖ ^ 2) * f₂ y₂) := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂)).symm volume volume :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
      (EuclideanSpace ℝ κ₁) (EuclideanSpace ℝ κ₂)
  let g : EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂ → ℝ := fun p ↦
    (Real.exp (-Real.pi * ‖p.1‖ ^ 2) * f₁ p.1) *
      (Real.exp (-Real.pi * ‖p.2‖ ^ 2) * f₂ p.2)
  have hcongr :
      (fun z : WithLp 2 (EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂) ↦
          Real.exp (-Real.pi * ‖z‖ ^ 2) * (f₁ z.ofLp.1 * f₂ z.ofLp.2)) =
        fun z ↦ g ((MeasurableEquiv.toLp 2
          (EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂)).symm z) := by
    ext z
    have hsymm : (MeasurableEquiv.toLp 2
        (EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂)).symm z = z.ofLp := rfl
    have hfst : z.fst = z.ofLp.1 := rfl
    have hsnd : z.snd = z.ofLp.2 := rfl
    rw [hsymm, WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd, mul_add, Real.exp_add]
    dsimp only [g]
    ring
  rw [hcongr, hmp.integral_comp' g,
    MeasureTheory.Measure.volume_eq_prod (EuclideanSpace ℝ κ₁) (EuclideanSpace ℝ κ₂)]
  dsimp only [g]
  exact MeasureTheory.integral_prod_mul (L := ℝ)
    (fun y₁ : EuclideanSpace ℝ κ₁ ↦ Real.exp (-Real.pi * ‖y₁‖ ^ 2) * f₁ y₁)
    (fun y₂ : EuclideanSpace ℝ κ₂ ↦ Real.exp (-Real.pi * ‖y₂‖ ^ 2) * f₂ y₂)

private lemma inner_orthogonalProjectionOnto_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Submodule ℝ V} (w : W) (x : V) :
    ⟪(w : V), x⟫ = ⟪w, W.orthogonalProjectionOnto x⟫ := by
  have h0 : ⟪(w : V), x - W.starProjection x⟫ = 0 :=
    (Submodule.sub_starProjection_mem_orthogonal x) w w.2
  rw [inner_sub_right, sub_eq_zero] at h0
  rw [h0, Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]

private noncomputable def orthogonalDirectSumBasis {κ₁ κ₂ V : Type*} [Fintype κ₁] [Fintype κ₂]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (b₁ : OrthonormalBasis κ₁ ℝ W) (b₂ : OrthonormalBasis κ₂ ℝ Wᗮ) :
    OrthonormalBasis (κ₁ ⊕ κ₂) ℝ V := by
  classical
  refine OrthonormalBasis.mk (v := Sum.elim (fun i ↦ (b₁ i : V)) (fun j ↦ (b₂ j : V))) ?_ ?_
  · rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b₁.orthonormal i i'
    · simp [(b₂ j').2 (b₁ i) (b₁ i).2]
    · have h0 : ⟪(b₁ i' : V), (b₂ j : V)⟫ = 0 := (b₂ j).2 (b₁ i') (b₁ i').2
      simp [real_inner_comm, h0]
    · simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b₂.orthonormal j j'
  · intro x _
    have hx : x = (W.orthogonalProjectionOnto x : V) + (Wᗮ.orthogonalProjectionOnto x : V) := by
      have h2 : (Wᗮ.orthogonalProjectionOnto x : V) = x - W.starProjection x :=
        congr_arg Subtype.val (W.orthogonalProjectionOnto_orthogonal x)
      rw [Submodule.coe_orthogonalProjectionOnto_apply, h2, add_sub_cancel]
    rw [hx]
    refine Submodule.add_mem _ ?_ ?_
    · have hsum : (W.orthogonalProjectionOnto x : V) =
          ∑ i : κ₁, (b₁.repr (W.orthogonalProjectionOnto x)).ofLp i • (b₁ i : V) := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using
          (congr_arg Subtype.val (b₁.sum_repr (W.orthogonalProjectionOnto x))).symm
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    · have hsum : (Wᗮ.orthogonalProjectionOnto x : V) =
          ∑ j : κ₂, (b₂.repr (Wᗮ.orthogonalProjectionOnto x)).ofLp j • (b₂ j : V) := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using
          (congr_arg Subtype.val (b₂.sum_repr (Wᗮ.orthogonalProjectionOnto x))).symm
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)

private noncomputable def sumEuclideanEquivProd (κ₁ κ₂ : Type*) [Fintype κ₁] [Fintype κ₂] :
    WithLp 2 (EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (κ₁ ⊕ κ₂) where
  toFun p := WithLp.toLp 2 (Sum.elim p.ofLp.1.ofLp p.ofLp.2.ofLp)
  invFun z := WithLp.toLp 2 (WithLp.toLp 2 (z.ofLp ∘ Sum.inl), WithLp.toLp 2 (z.ofLp ∘ Sum.inr))
  map_add' p q := by
    refine PiLp.ext fun k ↦ ?_
    cases k <;> rfl
  map_smul' c p := by
    refine PiLp.ext fun k ↦ ?_
    cases k <;> rfl
  left_inv p := by
    rcases p with ⟨p₁, p₂⟩
    rfl
  right_inv z := by
    refine PiLp.ext fun k ↦ ?_
    cases k <;> rfl
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSpace,
      Fintype.sum_sum_type]
    change (∑ i : κ₁, (p.ofLp.1.ofLp i) ^ 2) + (∑ j : κ₂, (p.ofLp.2.ofLp j) ^ 2) = ‖p‖ ^ 2
    rw [← norm_sq_euclideanSpace, ← norm_sq_euclideanSpace, WithLp.prod_norm_sq_eq_of_L2]
    rfl

private lemma orthogonalDirectSumBasis_repr_symm {κ₁ κ₂ V : Type*} [Fintype κ₁] [Fintype κ₂]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (b₁ : OrthonormalBasis κ₁ ℝ W) (b₂ : OrthonormalBasis κ₂ ℝ Wᗮ)
    (p : WithLp 2 (EuclideanSpace ℝ κ₁ × EuclideanSpace ℝ κ₂)) :
    (orthogonalDirectSumBasis W b₁ b₂).repr.symm (sumEuclideanEquivProd κ₁ κ₂ p) =
      (b₁.repr.symm p.ofLp.1 : V) + (b₂.repr.symm p.ofLp.2 : V) := by
  rw [← (orthogonalDirectSumBasis W b₁ b₂).sum_repr_symm, Fintype.sum_sum_type]
  have h1 : (∑ i : κ₁, ((sumEuclideanEquivProd κ₁ κ₂ p).ofLp (Sum.inl i)) •
        (orthogonalDirectSumBasis W b₁ b₂ (Sum.inl i))) =
      (b₁.repr.symm p.ofLp.1 : V) := by
    rw [← b₁.sum_repr_symm, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [orthogonalDirectSumBasis, sumEuclideanEquivProd]
  have h2 : (∑ j : κ₂, ((sumEuclideanEquivProd κ₁ κ₂ p).ofLp (Sum.inr j)) •
        (orthogonalDirectSumBasis W b₁ b₂ (Sum.inr j))) =
      (b₂.repr.symm p.ofLp.2 : V) := by
    rw [← b₂.sum_repr_symm, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [orthogonalDirectSumBasis, sumEuclideanEquivProd]
  rw [h1, h2]

/-- Orthogonal block factorization: if `s` and `t` are disjoint index sets and every vector in
`v(s)` is orthogonal to every vector in `v(t)`, then
$\Phi^E(s \cup t; v; x) = \Phi^E(s; v; x)\,\Phi^E(t; v; x)$. -/
theorem boostedErf_union_orthogonal {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {s t : Finset ι} (hd : Disjoint s t)
    {v : ι → V} (horth : ∀ i ∈ s, ∀ j ∈ t, ⟪v i, v j⟫ = 0) (x : V) :
    boostedErf (s ∪ t) v x = boostedErf s v x * boostedErf t v x := by
  let W : Submodule ℝ V := Submodule.span ℝ (v '' (s : Set ι))
  have hsW : ∀ i ∈ s, v i ∈ W := fun i hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩
  have htW : ∀ j ∈ t, v j ∈ Wᗮ := by
    intro j hj
    rw [Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, hi, rfl⟩
      exact horth i hi j hj
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]
  let b₁ := stdOrthonormalBasis ℝ W
  let b₂ := stdOrthonormalBasis ℝ Wᗮ
  let b := orthogonalDirectSumBasis W b₁ b₂
  let e := sumEuclideanEquivProd (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ Wᗮ))
  have hs_term : ∀ (p : WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ Wᗮ)))),
      (∏ i ∈ s, realSign ⟪v i, x + b.repr.symm (e p)⟫) =
        ∏ i ∈ s.attach, realSign ⟪(⟨v i.1, hsW i.1 i.2⟩ : W),
          W.orthogonalProjectionOnto x + b₁.repr.symm p.ofLp.1⟫ := by
    intro p
    rw [← Finset.prod_attach s]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    have hb_eq := orthogonalDirectSumBasis_repr_symm W b₁ b₂ p
    have h0 : ⟪v i.1, (b₂.repr.symm p.ofLp.2 : V)⟫ = 0 :=
      (b₂.repr.symm p.ofLp.2).2 (v i.1) (hsW i.1 i.2)
    have hx_proj : ⟪v i.1, x⟫ = ⟪(⟨v i.1, hsW i.1 i.2⟩ : W), W.orthogonalProjectionOnto x⟫ :=
      inner_orthogonalProjectionOnto_eq ⟨v i.1, hsW i.1 i.2⟩ x
    have hy_in : ⟪v i.1, (b₁.repr.symm p.ofLp.1 : V)⟫ =
        ⟪(⟨v i.1, hsW i.1 i.2⟩ : W), b₁.repr.symm p.ofLp.1⟫ :=
      (Submodule.coe_inner W ⟨v i.1, hsW i.1 i.2⟩ (b₁.repr.symm p.ofLp.1)).symm
    change ⟪v i.1, x + (orthogonalDirectSumBasis W b₁ b₂).repr.symm (e p)⟫ = _
    rw [hb_eq, inner_add_right, inner_add_right, h0, add_zero, hx_proj, hy_in, ← inner_add_right]
  have ht_term : ∀ (p : WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ Wᗮ)))),
      (∏ j ∈ t, realSign ⟪v j, x + b.repr.symm (e p)⟫) =
        ∏ j ∈ t.attach, realSign ⟪(⟨v j.1, htW j.1 j.2⟩ : Wᗮ),
          Wᗮ.orthogonalProjectionOnto x + b₂.repr.symm p.ofLp.2⟫ := by
    intro p
    rw [← Finset.prod_attach t]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    have hb_eq := orthogonalDirectSumBasis_repr_symm W b₁ b₂ p
    have h0 : ⟪v j.1, (b₁.repr.symm p.ofLp.1 : V)⟫ = 0 := by
      rw [real_inner_comm]
      exact (htW j.1 j.2) _ (b₁.repr.symm p.ofLp.1).2
    have hx_proj : ⟪v j.1, x⟫ =
        ⟪(⟨v j.1, htW j.1 j.2⟩ : Wᗮ), Wᗮ.orthogonalProjectionOnto x⟫ :=
      inner_orthogonalProjectionOnto_eq ⟨v j.1, htW j.1 j.2⟩ x
    have hy_in : ⟪v j.1, (b₂.repr.symm p.ofLp.2 : V)⟫ =
        ⟪(⟨v j.1, htW j.1 j.2⟩ : Wᗮ), b₂.repr.symm p.ofLp.2⟫ :=
      (Submodule.coe_inner Wᗮ ⟨v j.1, htW j.1 j.2⟩ (b₂.repr.symm p.ofLp.2)).symm
    change ⟪v j.1, x + (orthogonalDirectSumBasis W b₁ b₂).repr.symm (e p)⟫ = _
    rw [hb_eq, inner_add_right, inner_add_right, h0, zero_add, hx_proj, hy_in, ← inner_add_right]
  let f₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) → ℝ := fun y₁ ↦
    ∏ i ∈ s.attach, realSign ⟪(⟨v i.1, hsW i.1 i.2⟩ : W),
      W.orthogonalProjectionOnto x + b₁.repr.symm y₁⟫
  let f₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ Wᗮ)) → ℝ := fun y₂ ↦
    ∏ j ∈ t.attach, realSign ⟪(⟨v j.1, htW j.1 j.2⟩ : Wᗮ),
      Wᗮ.orthogonalProjectionOnto x + b₂.repr.symm y₂⟫
  rw [boostedErf_eq_integral_orthonormalBasis b (s ∪ t) v x,
    ← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  have hsplit :
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ×
          EuclideanSpace ℝ (Fin (Module.finrank ℝ Wᗮ))) ↦
        Real.exp (-Real.pi * ‖e p‖ ^ 2) *
          ∏ k ∈ s ∪ t, realSign ⟪v k, x + b.repr.symm (e p)⟫) =
      fun p ↦ Real.exp (-Real.pi * ‖p‖ ^ 2) * (f₁ p.ofLp.1 * f₂ p.ofLp.2) := by
    ext p
    rw [e.norm_map, Finset.prod_union hd, hs_term p, ht_term p]
  rw [hsplit, integral_prod_euclideanSpace f₁ f₂]
  congr 1
  · rw [boostedErf_eq_integral_orthonormalBasis b s v x,
      ← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding]
    have h1 :
        (fun p : WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ×
            EuclideanSpace ℝ (Fin (Module.finrank ℝ Wᗮ))) ↦
          Real.exp (-Real.pi * ‖e p‖ ^ 2) *
            ∏ i ∈ s, realSign ⟪v i, x + b.repr.symm (e p)⟫) =
        fun p ↦ Real.exp (-Real.pi * ‖p‖ ^ 2) * (f₁ p.ofLp.1 * (fun _ ↦ (1 : ℝ)) p.ofLp.2) := by
      ext p
      rw [e.norm_map, hs_term p, mul_one]
    rw [h1, integral_prod_euclideanSpace f₁ (fun _ ↦ 1)]
    simp only [mul_one]
    rw [integral_exp_neg_pi_norm_sq, mul_one]
  · rw [boostedErf_eq_integral_orthonormalBasis b t v x,
      ← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding]
    have h2 :
        (fun p : WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ×
            EuclideanSpace ℝ (Fin (Module.finrank ℝ Wᗮ))) ↦
          Real.exp (-Real.pi * ‖e p‖ ^ 2) *
            ∏ j ∈ t, realSign ⟪v j, x + b.repr.symm (e p)⟫) =
        fun p ↦ Real.exp (-Real.pi * ‖p‖ ^ 2) * ((fun _ ↦ (1 : ℝ)) p.ofLp.1 * f₂ p.ofLp.2) := by
      ext p
      rw [e.norm_map, ht_term p, one_mul]
    rw [h2, integral_prod_euclideanSpace (fun _ ↦ 1) f₂]
    simp only [mul_one]
    rw [integral_exp_neg_pi_norm_sq, one_mul]

/-- Isometric invariance of `boostedErf` under any linear isometric embedding $f \colon V \to W$. -/
theorem boostedErf_isometry {ι V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (f : V →ₗᵢ[ℝ] W) (s : Finset ι) (v : ι → V) (x : V) :
    boostedErf s (f ∘ v) (f x) = boostedErf s v x := by
  let K : Submodule ℝ W := f.range
  let fe : V ≃ₗᵢ[ℝ] K := f.equivRange
  let b₀ := stdOrthonormalBasis ℝ V
  let b₁ := b₀.map fe
  let b₂ := stdOrthonormalBasis ℝ Kᗮ
  let b := orthogonalDirectSumBasis K b₁ b₂
  let e := sumEuclideanEquivProd (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ Kᗮ))
  let f₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) → ℝ := fun y₁ ↦
    ∏ i ∈ s, realSign ⟪v i, x + b₀.repr.symm y₁⟫
  rw [boostedErf_eq_integral_orthonormalBasis b s (f ∘ v) (f x),
    ← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  have hfun :
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ×
          EuclideanSpace ℝ (Fin (Module.finrank ℝ Kᗮ))) ↦
        Real.exp (-Real.pi * ‖e p‖ ^ 2) *
          ∏ i ∈ s, realSign ⟪(f ∘ v) i, f x + b.repr.symm (e p)⟫) =
      fun p ↦ Real.exp (-Real.pi * ‖p‖ ^ 2) * (f₁ p.ofLp.1 * (fun _ ↦ (1 : ℝ)) p.ofLp.2) := by
    ext p
    rw [e.norm_map, mul_one]
    congr 1
    have hb_eq := orthogonalDirectSumBasis_repr_symm K b₁ b₂ p
    have hb₁_eq : (b₁.repr.symm p.ofLp.1 : W) = f (b₀.repr.symm p.ofLp.1) := by
      rw [← b₁.sum_repr_symm, ← b₀.sum_repr_symm, Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Submodule.coe_smul, map_smul]
      rfl
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change realSign ⟪f (v i), f x + (orthogonalDirectSumBasis K b₁ b₂).repr.symm (e p)⟫ = _
    rw [hb_eq, hb₁_eq, ← add_assoc, ← f.map_add, inner_add_right]
    have h0 : ⟪f (v i), (b₂.repr.symm p.ofLp.2 : W)⟫ = 0 :=
      (b₂.repr.symm p.ofLp.2).2 _ ⟨v i, rfl⟩
    rw [h0, add_zero, f.inner_map_map]
  rw [hfun, integral_prod_euclideanSpace f₁ (fun _ ↦ 1)]
  simp only [mul_one]
  rw [integral_exp_neg_pi_norm_sq, mul_one]
  rfl

/-! ### Rank-1 evaluation in terms of `TauCeti.Real.erf` -/

private lemma integral_exp_neg_pi_mul_realSign_nonneg {a : ℝ} (ha : 0 ≤ a) :
    (∫ y : ℝ, Real.exp (-Real.pi * y ^ 2) * realSign (a + y)) =
      TauCeti.Real.erf (Real.sqrt Real.pi * a) := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (-Real.pi * y ^ 2) * realSign (a + y)
  have hg_int : Integrable g := by
    refine Integrable.mono' integrable_exp_neg_pi_sq ?_ ?_
    · exact integrable_exp_neg_pi_sq.aestronglyMeasurable.mul
        (measurable_realSign.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_realSign_le_one _)
  have hg_neg_int : Integrable (fun y ↦ g (-y)) := hg_int.comp_neg
  have hdecomp : (∫ y : ℝ, g y) =
      (∫ y in Iic (-a), g y) + (∫ y in Ioc (-a) a, g y) + (∫ y in Ioi a, g y) := by
    have h1 := integral_add_compl (s := Iic (-a)) measurableSet_Iic hg_int
    have hcompl : (Iic (-a))ᶜ = Ioc (-a) a ∪ Ioi a := by
      ext y
      simp only [mem_compl_iff, mem_Iic, not_le, mem_union, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ (le_or_gt y a).imp (fun hle ↦ ⟨h, hle⟩) id,
        fun h ↦ h.elim And.left fun hy ↦ lt_of_le_of_lt (by linarith) hy⟩
    have hdisj : Disjoint (Ioc (-a) a) (Ioi a) :=
      disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂
    rw [← h1, hcompl, setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn
      hg_int.integrableOn]
    ring
  have hcancel : (∫ y in Iic (-a), g y) + (∫ y in Ioi a, g y) = 0 := by
    have hneg_map : (∫ y in Iic (-a), g y) = ∫ y in Ioi a, g (-y) := by
      have h := integral_comp_neg_Iic (-a) (fun t ↦ g (-t))
      simpa only [neg_neg] using h
    rw [hneg_map, ← integral_add hg_neg_int.integrableOn hg_int.integrableOn]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hy_pos : a < y := hy
    have hpos : 0 < a + y := by linarith
    have hneg : a + (-y) < 0 := by linarith
    simp [g, realSign_of_pos hpos, realSign_of_neg hneg]
  have hmid : (∫ y in Ioc (-a) a, g y) = TauCeti.Real.erf (Real.sqrt Real.pi * a) := by
    have hcongr : (∫ y in Ioc (-a) a, g y) =
        ∫ y in Ioo (-a) a, Real.exp (-Real.pi * y ^ 2) := by
      rw [integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hpos : 0 < a + y := by linarith [hy.1]
      simp [g, realSign_of_pos hpos]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
    have heven : (∫ y in (-a)..a, Real.exp (-Real.pi * y ^ 2)) =
        2 * ∫ y in (0 : ℝ)..a, Real.exp (-Real.pi * y ^ 2) := by
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (a := -a) (b := 0) (c := a)
        integrable_exp_neg_pi_sq.intervalIntegrable
        integrable_exp_neg_pi_sq.intervalIntegrable
      rw [← hsplit2]
      have hneg_iv := intervalIntegral.integral_comp_neg
        (fun y : ℝ ↦ Real.exp (-Real.pi * y ^ 2)) (a := 0) (b := a)
      simp only [neg_zero, neg_sq] at hneg_iv
      linarith
    rw [heven]
    have hscale := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Real.sqrt_ne_zero'.mpr Real.pi_pos) (a := 0) (b := a)
    simp only [mul_zero, smul_eq_mul] at hscale
    have hrew : (fun x : ℝ ↦ Real.exp (-(Real.sqrt Real.pi * x) ^ 2)) =
        fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) := by
      ext x
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, neg_mul]
    rw [hrew] at hscale
    rw [hscale, TauCeti.Real.erf_def]
    ring
  linarith

private lemma integral_exp_neg_pi_mul_realSign (a : ℝ) :
    (∫ y : ℝ, Real.exp (-Real.pi * y ^ 2) * realSign (a + y)) =
      TauCeti.Real.erf (Real.sqrt Real.pi * a) := by
  rcases le_total 0 a with ha | ha
  · exact integral_exp_neg_pi_mul_realSign_nonneg ha
  · have h := integral_exp_neg_pi_mul_realSign_nonneg (neg_nonneg.mpr ha)
    rw [mul_neg, TauCeti.Real.erf_neg] at h
    have hflip : (∫ y : ℝ, Real.exp (-Real.pi * y ^ 2) * realSign (-a + y)) =
        -(∫ y : ℝ, Real.exp (-Real.pi * y ^ 2) * realSign (a + y)) := by
      rw [← integral_neg_eq_self, ← integral_neg]
      congr 1
      ext y
      have heq : -a + (-y) = -(a + y) := by ring
      rw [neg_sq, heq, realSign_neg]
      ring
    linarith

/-- Rank-$1$ evaluation of `generalizedErf`:
$E_1(\mathcal{M}; u) = \mathrm{sgn}(\mathcal{M}_{00})\,\mathrm{erf}(\sqrt{\pi}\, u_0)$. -/
theorem generalizedErf_one (M : Matrix (Fin 1) (Fin 1) ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    generalizedErf 1 M u =
      realSign (M 0 0) * TauCeti.Real.erf (Real.sqrt Real.pi * u.ofLp 0) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp1 : MeasurePreserving e1 volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  let g : ℝ → ℝ := fun t ↦
    Real.exp (-Real.pi * t ^ 2) * realSign (M 0 0 * (u.ofLp 0 + t))
  have hcongr :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-Real.pi * ‖y‖ ^ 2) * ∏ i : Fin 1, realSign ⟪colVec M i, u + y⟫) =
      fun y ↦ g (e1 ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm y)) := by
    ext y
    simp [g, e1, norm_sq_euclideanSpace, Finset.univ_unique, Fin.default_eq_zero,
      inner_colVec_eq_mulVec, Matrix.mulVec, dotProduct]
  rw [generalizedErf_eq_integral_shift, hcongr, hmp.integral_comp' (fun f ↦ g (e1 f)),
    hmp1.integral_comp' g]
  rcases lt_trichotomy (M 0 0) 0 with hM | hM | hM
  · rw [realSign_of_neg hM, neg_one_mul]
    have hfun : g = fun t : ℝ ↦ -(Real.exp (-Real.pi * t ^ 2) * realSign (u.ofLp 0 + t)) := by
      ext t
      have hneg_mul : M 0 0 * (u.ofLp 0 + t) = (-M 0 0) * (-(u.ofLp 0 + t)) := by ring
      dsimp only [g]
      rw [hneg_mul, realSign_mul_pos_left (neg_pos.mpr hM), realSign_neg]
      ring
    rw [hfun, integral_neg, integral_exp_neg_pi_mul_realSign]
  · simp [g, hM]
  · rw [realSign_of_pos hM, one_mul]
    have hfun : g = fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2) * realSign (u.ofLp 0 + t) := by
      ext t
      dsimp only [g]
      rw [realSign_mul_pos_left hM]
    rw [hfun, integral_exp_neg_pi_mul_realSign]

/-- For $\mathcal{M}_{00} > 0$, $E_1(\mathcal{M}; u) = \mathrm{erf}(\sqrt{\pi}\, u_0)$. -/
theorem generalizedErf_one_of_pos {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : 0 < M 0 0)
    (u : EuclideanSpace ℝ (Fin 1)) :
    generalizedErf 1 M u = TauCeti.Real.erf (Real.sqrt Real.pi * u.ofLp 0) := by
  rw [generalizedErf_one, realSign_of_pos hM, one_mul]

/-- Singleton boosted generalized error function on a nonzero vector $v_i \ne 0$:
$\Phi^E(\{i\}; v; x) = \mathrm{erf}(\sqrt{\pi}\,\langle v_i, x \rangle / \|v_i\|)$. -/
theorem boostedErf_singleton {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (i : ι) (v : ι → V) (hv : v i ≠ 0) (x : V) :
    boostedErf {i} v x = TauCeti.Real.erf (Real.sqrt Real.pi * (⟪v i, x⟫ / ‖v i‖)) := by
  have hn : 0 < ‖v i‖ := norm_pos_iff.mpr hv
  let u₀ : V := ‖v i‖⁻¹ • v i
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  let f : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] V :=
    { toLinearMap :=
        { toFun := fun t ↦ t.ofLp 0 • u₀
          map_add' := fun a b ↦ by simp [add_smul]
          map_smul' := fun c a ↦ by simp [mul_smul] }
      norm_map' := fun t ↦ by
        simp [norm_smul, hu₀, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] }
  let w : ι → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ ‖v i‖
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ ⟪v i, x⟫ / ‖v i‖
  have hfw : boostedErf {i} v x = boostedErf {i} (f ∘ w) (f z) := by
    have hvi : f (w i) = v i := by
      simp [f, w, u₀, smul_smul, mul_inv_cancel₀ hn.ne']
    have hvu : ⟪v i, u₀⟫ = ‖v i‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hn.ne', one_mul]
    have hinner : ∀ j ∈ ({i} : Finset ι), ⟪v j, x⟫ = ⟪v j, f z⟫ := by
      intro j hj
      rw [Finset.mem_singleton.mp hj]
      change ⟪v i, x⟫ = ⟪v i, (⟪v i, x⟫ / ‖v i‖) • u₀⟫
      rw [inner_smul_right, hvu, div_mul_cancel₀ _ hn.ne']
    rw [boostedErf_eq_of_inner_eq hinner, boostedErf_def, boostedErf_def]
    congr 1
    ext y
    simp [hvi]
  rw [hfw, boostedErf_isometry]
  let g : Fin 1 ↪ ι := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  have hmap : ({i} : Finset ι) = Finset.univ.map g := by
    ext j
    constructor
    · intro hj
      rw [Finset.mem_singleton.mp hj]
      exact Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    · intro hj
      rcases Finset.mem_map.mp hj with ⟨_, _, rfl⟩
      exact Finset.mem_singleton_self i
  rw [hmap, boostedErf_map]
  let M : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ ‖v i‖
  have hw_eq : w ∘ g = colVec M := by
    ext j k
    fin_cases j
    fin_cases k
    rfl
  rw [hw_eq, boostedErf_univ_colVec, generalizedErf_one_of_pos hn]

/-! ### Large-argument ray asymptotics -/

/-- Asymptotic sign-and-delta sum
$\mathsf{S}(s; v; x) = \sum_{t \subseteq s} \Phi^E(t; v; 0)\,
\delta_{\mathrm{proj}_{\mathrm{Span}(v(t))}(x)} \prod_{j \in s \setminus t}
\mathrm{sgn}\langle v_j, x \rangle$
governing the $\lambda \to +\infty$ ray limit of $\Phi^E(s; v; \lambda x)$. -/
def asymptoticSignSum {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Finset ι) (v : ι → V) (x : V) : ℝ :=
  by classical exact
    ∑ t ∈ s.powerset,
      boostedErf t v 0 *
        kroneckerSpace ((Submodule.span ℝ (v '' (t : Set ι))).orthogonalProjectionOnto x) *
        ∏ j ∈ s \ t, realSign ⟪v j, x⟫

theorem asymptoticSignSum_def {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (s : Finset ι) (v : ι → V) (x : V) :
    asymptoticSignSum s v x =
      ∑ t ∈ s.powerset,
        boostedErf t v 0 *
          kroneckerSpace ((Submodule.span ℝ (v '' (t : Set ι))).orthogonalProjectionOnto x) *
          ∏ j ∈ s \ t, realSign ⟪v j, x⟫ := by
  classical
  rw [asymptoticSignSum]
  congr 1
  ext t
  congr 1
  exact Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl

private lemma orthogonalProjectionOnto_span_eq_zero_iff {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (t : Finset ι) (v : ι → V) (x : V) :
    (Submodule.span ℝ (v '' (t : Set ι))).orthogonalProjectionOnto x = 0 ↔
      ∀ i ∈ t, ⟪v i, x⟫ = 0 := by
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal]
  constructor
  · intro h i hi
    exact h (v i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro h w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, hi, rfl⟩
      exact h i hi
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]

/-- Alternative product-of-deltas representation of `asymptoticSignSum`. -/
theorem asymptoticSignSum_eq_sum_prod_kroneckerZero {ι V : Type*} [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Finset ι) (v : ι → V) (x : V) :
    asymptoticSignSum s v x =
      ∑ t ∈ s.powerset,
        boostedErf t v 0 *
          (∏ i ∈ t, kroneckerZero ⟪v i, x⟫) *
          ∏ j ∈ s \ t, realSign ⟪v j, x⟫ := by
  rw [asymptoticSignSum_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  congr 1
  by_cases h0 : ∀ i ∈ t, ⟪v i, x⟫ = 0
  · have hp : (Submodule.span ℝ (v '' (t : Set ι))).orthogonalProjectionOnto x = 0 :=
      (orthogonalProjectionOnto_span_eq_zero_iff t v x).mpr h0
    rw [hp, kroneckerSpace_zero]
    symm
    exact Finset.prod_eq_one fun i hi ↦ by simp [h0 i hi]
  · have hp : (Submodule.span ℝ (v '' (t : Set ι))).orthogonalProjectionOnto x ≠ 0 := by
      rwa [Ne, orthogonalProjectionOnto_span_eq_zero_iff]
    rw [kroneckerSpace_of_ne hp]
    push Not at h0
    rcases h0 with ⟨i, hi, hne⟩
    symm
    exact Finset.prod_eq_zero hi (kroneckerZero_of_ne hne)

/-- Large-argument ray limit $\lim_{\lambda \to +\infty} \Phi^E(s; v; \lambda x) =
\mathsf{S}(s; v; x)$. -/
theorem tendsto_boostedErf_smul_atTop {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (s : Finset ι) (v : ι → V) (x : V) :
    Tendsto (fun lam : ℝ ↦ boostedErf s v (lam • x)) atTop (𝓝 (asymptoticSignSum s v x)) := by
  classical
  let z₀ : Finset ι := s.filter fun i ↦ ⟪v i, x⟫ = 0
  have hsingle : asymptoticSignSum s v x =
      boostedErf z₀ v 0 * ∏ j ∈ s \ z₀, realSign ⟪v j, x⟫ := by
    rw [asymptoticSignSum_eq_sum_prod_kroneckerZero]
    rw [Finset.sum_eq_single z₀]
    · have hk : (∏ i ∈ z₀, kroneckerZero ⟪v i, x⟫) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [hk, mul_one]
    · intro t ht htz
      have hts : t ⊆ s := Finset.mem_powerset.mp ht
      by_cases hsub : t ⊆ z₀
      · have hss : t ⊂ z₀ := ssubset_of_subset_of_ne hsub htz
        rcases Finset.exists_of_ssubset hss with ⟨j, hjz, hjt⟩
        have hjs : j ∈ s \ t := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hjz).1, hjt⟩
        have hj0 : ⟪v j, x⟫ = 0 := (Finset.mem_filter.mp hjz).2
        have hp0 : (∏ k ∈ s \ t, realSign ⟪v k, x⟫) = 0 :=
          Finset.prod_eq_zero hjs (by simp [hj0])
        rw [hp0, mul_zero]
      · rw [Finset.not_subset] at hsub
        rcases hsub with ⟨i, hit, hiz⟩
        have hi0 : ⟪v i, x⟫ ≠ 0 := fun h ↦ hiz (Finset.mem_filter.mpr ⟨hts hit, h⟩)
        have hk0 : (∏ k ∈ t, kroneckerZero ⟪v k, x⟫) = 0 :=
          Finset.prod_eq_zero hit (kroneckerZero_of_ne hi0)
        rw [hk0, mul_zero, zero_mul]
    · intro hz
      exfalso
      exact hz (Finset.mem_powerset.mpr (Finset.filter_subset _ s))
  rw [hsingle]
  let b := stdOrthonormalBasis ℝ V
  have hlim_int :
      boostedErf z₀ v 0 * (∏ j ∈ s \ z₀, realSign ⟪v j, x⟫) =
        ∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
          Real.exp (-Real.pi * ‖y‖ ^ 2) *
            ((∏ i ∈ z₀, realSign ⟪v i, b.repr.symm y⟫) *
              ∏ j ∈ s \ z₀, realSign ⟪v j, x⟫) := by
    rw [boostedErf_def, ← integral_mul_const]
    congr 1
    ext y
    simp [b, zero_add, mul_assoc]
  rw [hlim_int]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ↦ Real.exp (-Real.pi * ‖y‖ ^ 2))
    ?_ ?_ integrable_exp_neg_pi_norm_sq ?_
  · exact Filter.Eventually.of_forall fun lam ↦
      integrable_exp_neg_pi_norm_sq.aestronglyMeasurable.mul
        (aestronglyMeasurable_prod_realSign b s v (lam • x))
  · refine Filter.Eventually.of_forall fun lam ↦ Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_prod_realSign_le_one _ _)
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    refine Tendsto.const_mul _ ?_
    have hset : s.filter (fun j ↦ ¬ ⟪v j, x⟫ = 0) = s \ z₀ := by
      ext j
      simp only [z₀, Finset.mem_sdiff, Finset.mem_filter, not_and]
      exact ⟨fun ⟨hjs, hnj⟩ ↦ ⟨hjs, fun _ ↦ hnj⟩, fun ⟨hjs, hnj⟩ ↦ ⟨hjs, hnj hjs⟩⟩
    have hpart : ∀ lam : ℝ,
        (∏ i ∈ s, realSign ⟪v i, lam • x + b.repr.symm y⟫) =
          (∏ i ∈ z₀, realSign ⟪v i, b.repr.symm y⟫) *
            ∏ j ∈ s \ z₀, realSign (lam * ⟪v j, x⟫ + ⟪v j, b.repr.symm y⟫) := by
      intro lam
      rw [← Finset.prod_filter_mul_prod_filter_not s (fun i ↦ ⟪v i, x⟫ = 0)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [inner_add_right, inner_smul_right, (Finset.mem_filter.mp hi).2, mul_zero, zero_add]
      · refine Finset.prod_congr hset fun j _ ↦ ?_
        rw [inner_add_right, inner_smul_right]
    change Tendsto (fun lam : ℝ ↦ ∏ i ∈ s, realSign ⟪v i, lam • x + b.repr.symm y⟫) _ _
    simp_rw [hpart]
    refine Tendsto.const_mul _ ?_
    have hprod_tendsto : ∀ u : Finset ι, (∀ j ∈ u, ⟪v j, x⟫ ≠ 0) →
        Tendsto (fun lam : ℝ ↦ ∏ j ∈ u, realSign (lam * ⟪v j, x⟫ + ⟪v j, b.repr.symm y⟫))
          atTop (𝓝 (∏ j ∈ u, realSign ⟪v j, x⟫)) := by
      intro u hu
      induction u using Finset.cons_induction with
      | empty => simp
      | cons j t hjt ih =>
          simp only [Finset.prod_cons]
          refine Tendsto.mul ?_ (ih fun k hk ↦ hu k (Finset.mem_cons_of_mem hk))
          rcases lt_or_gt_of_ne (hu j (Finset.mem_cons_self j t)) with hneg | hpos
          · refine Tendsto.congr' ?_ tendsto_const_nhds
            filter_upwards [Filter.eventually_gt_atTop
              (⟪v j, b.repr.symm y⟫ / (-⟪v j, x⟫))] with lam hlam
            have hlt : lam * ⟪v j, x⟫ + ⟪v j, b.repr.symm y⟫ < 0 := by
              have h1 : ⟪v j, b.repr.symm y⟫ < lam * (-⟪v j, x⟫) :=
                (div_lt_iff₀ (neg_pos.mpr hneg)).mp hlam
              rw [mul_neg] at h1
              linarith
            rw [realSign_of_neg hlt, realSign_of_neg hneg]
          · refine Tendsto.congr' ?_ tendsto_const_nhds
            filter_upwards [Filter.eventually_gt_atTop
              ((-⟪v j, b.repr.symm y⟫) / ⟪v j, x⟫)] with lam hlam
            have hgt : 0 < lam * ⟪v j, x⟫ + ⟪v j, b.repr.symm y⟫ := by
              have h1 : -⟪v j, b.repr.symm y⟫ < lam * ⟪v j, x⟫ :=
                (div_lt_iff₀ hpos).mp hlam
              linarith
            rw [realSign_of_pos hgt, realSign_of_pos hpos]
    refine hprod_tendsto (s \ z₀) fun j hj ↦ ?_
    intro h0
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h0⟩)

/-- Large-argument ray limit for the matrix generalized error function
$E_n(\mathcal{M}; \lambda u)$. -/
theorem tendsto_generalizedErf_smul_atTop (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun lam : ℝ ↦ generalizedErf n M (lam • u)) atTop
      (𝓝 (asymptoticSignSum Finset.univ (colVec M) u)) := by
  simp_rw [← boostedErf_univ_colVec]
  exact tendsto_boostedErf_smul_atTop Finset.univ (colVec M) u

/-! ### Non-vacuity and sharpness witnesses -/

/-- Concrete rank-$1$ evaluation at the origin: $E_1(I_1; 0) = 0$. -/
theorem generalizedErf_one_id_zero :
    generalizedErf 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 := by
  exact generalizedErf_zero_of_odd ⟨0, rfl⟩ 1

/-- Sharpness of the odd-cardinality hypothesis in `boostedErf_zero_of_odd`: for two identical
nonzero vectors ($|s| = 2$ even), $\Phi^E(\{0, 1\}; (e_0, e_0); 0) = 1 \ne 0$. -/
theorem not_boostedErf_zero_of_even_collinear :
    boostedErf (Finset.univ : Finset (Fin 2)) (fun _ : Fin 2 ↦ (1 : ℝ)) (0 : ℝ) = 1 := by
  let b : OrthonormalBasis (Fin 1) ℝ ℝ :=
    OrthonormalBasis.mk (v := fun _ ↦ (1 : ℝ))
      (by rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j; simp)
      (by intro x _; rw [Submodule.mem_span_range_iff_exists_fun]; exact ⟨fun _ ↦ x, by simp⟩)
  rw [boostedErf_eq_integral_orthonormalBasis b]
  have hae :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-Real.pi * ‖y‖ ^ 2) *
          ∏ i : Fin 2, realSign ⟪(1 : ℝ), (0 : ℝ) + b.repr.symm y⟫) =ᵐ[volume]
      fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-Real.pi * ‖y‖ ^ 2) := by
    have hzero_meas : volume {y : EuclideanSpace ℝ (Fin 1) | y = 0} = 0 := by simp
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) hzero_meas
    simp only [Set.mem_ofPred_eq] at hy ⊢
    by_contra hne
    apply hy
    have hy0 : y.ofLp 0 ≠ 0 := fun h0 ↦ hne (by ext i; fin_cases i; exact h0)
    have hsymm : b.repr.symm y = y.ofLp 0 := by
      rw [← b.sum_repr_symm]
      simp [b]
    have hin : ⟪(1 : ℝ), y.ofLp 0⟫ = y.ofLp 0 := by simp
    have hsq : realSign (y.ofLp 0) * realSign (y.ofLp 0) = 1 := by
      rw [← realSign_mul, realSign_of_pos (mul_self_pos.mpr hy0)]
    change Real.exp (-Real.pi * ‖y‖ ^ 2) *
        ∏ i : Fin 2, realSign ⟪(1 : ℝ), (0 : ℝ) + b.repr.symm y⟫ =
      Real.exp (-Real.pi * ‖y‖ ^ 2)
    rw [Fin.prod_univ_two, zero_add, hsymm, hin, hsq, mul_one]
  rw [integral_congr_ae hae, integral_exp_neg_pi_norm_sq]

end GeneralizedError

end
