module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Mixed Spherical Spin Glasses, Full RSB Concavity, and the Huang–Sellke Threshold

Mixed spherical $p$-spin glass Hamiltonians and mixture polynomials $\nu(q) = \sum_{k=2}^d
\gamma_k^2 q^k$, their first and second derivatives, the full replica-symmetry-breaking (RSB)
concavity condition on $(\nu'')^{-1/2}$, the Chen–Sen ground-state energy integral, and the
Huang–Sellke extended variational functional and algorithmic threshold.

## Main declarations
- `ProbabilityTheory.mixturePoly`, `ProbabilityTheory.mixturePolyDeriv`,
  `ProbabilityTheory.mixturePolyDeriv2`: the mixture polynomial $\nu(q) = \sum_{k=2}^d \gamma_k^2
  q^k$ and its first and second formal derivatives, together with explicit evaluation formulas,
  nonnegativity, monotonicity, and strict positivity lemmas.
- `ProbabilityTheory.IsFullRSBMixture`: positivity of $\nu''$ and concavity of $(\nu'')^{-1/2}$ on
  $(0, 1]$.
- `ProbabilityTheory.pureSphericalHamiltonianPoly`,
  `ProbabilityTheory.mixedSphericalHamiltonianPoly`,
  `ProbabilityTheory.mixedSphericalHamiltonian`: multivariate polynomial representations and
  evaluation of pure and mixed spherical $p$-spin Hamiltonians, with degree bounds.
- `ProbabilityTheory.chenSenEnergy`: the Chen–Sen ground-state energy integral
  $\int_0^q \sqrt{\nu''(t)}\,dt$, with zero value, nonnegativity, and monotonicity.
- `ProbabilityTheory.huangSellkeRelaxedCDF`, `ProbabilityTheory.huangSellkeAdmissible`,
  `ProbabilityTheory.huangSellkeFunctional`, `ProbabilityTheory.huangSellkeExplicitThreshold`:
  relaxed cumulative distribution functions, admissible parameter pairs, the Huang–Sellke
  variational functional, and the explicit algorithmic threshold formula.
- `ProbabilityTheory.huangSellke_q1_eq_zero_of_deriv_eq`,
  `ProbabilityTheory.huangSellkeExplicitThreshold_zero`: vanishing of the overlap threshold $q_1$
  when a higher-order spin term ($k \ge 3$) is present, and coincidence of the explicit threshold at
  $q_1 = 0$ with the Chen–Sen energy at $q = 1$.
- `ProbabilityTheory.mixturePolyDeriv2_pureThreeSpin`,
  `ProbabilityTheory.chenSenEnergy_pureThreeSpin_one`,
  `ProbabilityTheory.chenSenEnergy_pureThreeSpin_one_pos`,
  `ProbabilityTheory.isFullRSBMixture_mixedTwoFourSpin`,
  `ProbabilityTheory.mem_huangSellkeAdmissible_mixedTwoFourSpin`: explicit pure $3$-spin and mixed
  $(2,4)$-spin non-vacuity witnesses.
-/

public section

namespace ProbabilityTheory

open scoped BigOperators

/-! ### Mixture polynomials and derivatives -/

/-- The mixture polynomial $\nu(q) = \sum_{k=2}^d \gamma_k^2 q^k$ of a mixed spherical $p$-spin
glass with coupling weights `γ` and maximum interaction degree `d`. -/
noncomputable def mixturePoly (γ : ℕ → ℝ) (d : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.Icc 2 d, Polynomial.C (γ k ^ 2) * Polynomial.X ^ k

theorem mixturePoly_def (γ : ℕ → ℝ) (d : ℕ) :
    mixturePoly γ d = ∑ k ∈ Finset.Icc 2 d, Polynomial.C (γ k ^ 2) * Polynomial.X ^ k := by
  rfl

@[simp]
theorem eval_mixturePoly (γ : ℕ → ℝ) (d : ℕ) (q : ℝ) :
    (mixturePoly γ d).eval q = ∑ k ∈ Finset.Icc 2 d, γ k ^ 2 * q ^ k := by
  rw [mixturePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- The mixture polynomial vanishes at the origin. -/
theorem eval_mixturePoly_zero (γ : ℕ → ℝ) (d : ℕ) :
    (mixturePoly γ d).eval 0 = 0 := by
  rw [eval_mixturePoly]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by
    have h2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    omega
  simp [zero_pow hk0]

/-- The mixture polynomial is nonnegative on $[0, \infty)$. -/
theorem eval_mixturePoly_nonneg (γ : ℕ → ℝ) (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ (mixturePoly γ d).eval q := by
  rw [eval_mixturePoly]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hq k)

/-- The mixture polynomial is monotone nondecreasing on $[0, \infty)$. -/
theorem mixturePoly_mono (γ : ℕ → ℝ) (d : ℕ) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) :
    (mixturePoly γ d).eval q₁ ≤ (mixturePoly γ d).eval q₂ := by
  rw [eval_mixturePoly, eval_mixturePoly]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₁ hq k) (sq_nonneg _)

/-- The first formal derivative $\nu'(q)$ of the mixture polynomial. -/
noncomputable def mixturePolyDeriv (γ : ℕ → ℝ) (d : ℕ) : Polynomial ℝ :=
  (mixturePoly γ d).derivative

theorem mixturePolyDeriv_def (γ : ℕ → ℝ) (d : ℕ) :
    mixturePolyDeriv γ d = (mixturePoly γ d).derivative := by
  rfl

/-- The second formal derivative $\nu''(q)$ of the mixture polynomial. -/
noncomputable def mixturePolyDeriv2 (γ : ℕ → ℝ) (d : ℕ) : Polynomial ℝ :=
  (mixturePolyDeriv γ d).derivative

theorem mixturePolyDeriv2_def (γ : ℕ → ℝ) (d : ℕ) :
    mixturePolyDeriv2 γ d = (mixturePolyDeriv γ d).derivative := by
  rfl

/-- Explicit sum formula for evaluating the first derivative $\nu'(q)$. -/
theorem eval_mixturePolyDeriv (γ : ℕ → ℝ) (d : ℕ) (q : ℝ) :
    (mixturePolyDeriv γ d).eval q =
      ∑ k ∈ Finset.Icc 2 d, (k : ℝ) * γ k ^ 2 * q ^ (k - 1) := by
  rw [mixturePolyDeriv_def, mixturePoly_def, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  simp [mul_assoc, mul_left_comm]

/-- Explicit sum formula for evaluating the second derivative $\nu''(q)$. -/
theorem eval_mixturePolyDeriv2 (γ : ℕ → ℝ) (d : ℕ) (q : ℝ) :
    (mixturePolyDeriv2 γ d).eval q =
      ∑ k ∈ Finset.Icc 2 d, (k : ℝ) * ((k : ℝ) - 1) * γ k ^ 2 * q ^ (k - 2) := by
  rw [mixturePolyDeriv2_def, mixturePolyDeriv_def, mixturePoly_def,
    map_sum, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hk).1
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hcast, Nat.sub_sub]
  ring

/-- The first derivative $\nu'(q)$ is nonnegative on $[0, \infty)$. -/
theorem eval_mixturePolyDeriv_nonneg (γ : ℕ → ℝ) (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ (mixturePolyDeriv γ d).eval q := by
  rw [eval_mixturePolyDeriv]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)) (pow_nonneg hq _)

/-- The second derivative $\nu''(q)$ is nonnegative on $[0, \infty)$. -/
theorem eval_mixturePolyDeriv2_nonneg (γ : ℕ → ℝ) (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ (mixturePolyDeriv2 γ d).eval q := by
  rw [eval_mixturePolyDeriv2]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hsub : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr hk1
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hsub) (sq_nonneg _))
    (pow_nonneg hq _)

/-- The second derivative $\nu''(q)$ is strictly positive for $q > 0$ whenever at least one
interaction weight $\gamma_k$ ($2 \le k \le d$) is nonzero. -/
theorem eval_mixturePolyDeriv2_pos (γ : ℕ → ℝ) (d : ℕ)
    (hγ : ∃ k ∈ Finset.Icc 2 d, γ k ≠ 0) {q : ℝ} (hq : 0 < q) :
    0 < (mixturePolyDeriv2 γ d).eval q := by
  rw [eval_mixturePolyDeriv2]
  rcases hγ with ⟨k₀, hk₀, hne⟩
  refine Finset.sum_pos' (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩
  · have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hk1))
      (sq_nonneg _)) (pow_nonneg hq.le _)
  · have hk₂ : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk₀).1
    have hkpos : (0 : ℝ) < (k₀ : ℝ) := by linarith
    have hsub : (0 : ℝ) < (k₀ : ℝ) - 1 := by linarith
    have hsq : 0 < γ k₀ ^ 2 := sq_pos_of_ne_zero hne
    exact mul_pos (mul_pos (mul_pos hkpos hsub) hsq) (pow_pos hq _)

/-! ### Full RSB concavity condition -/

/-- A spherical spin glass mixture is full replica-symmetry-breaking (full RSB) if $\nu''(q) > 0$
and $q \mapsto (\nu''(q))^{-1/2}$ is concave on $(0, 1]$. -/
def IsFullRSBMixture (γ : ℕ → ℝ) (d : ℕ) : Prop :=
  (∀ q ∈ Set.Ioc (0 : ℝ) 1, 0 < (mixturePolyDeriv2 γ d).eval q) ∧
    ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1)
      (fun q ↦ ((mixturePolyDeriv2 γ d).eval q) ^ (-(1 / 2 : ℝ)))

theorem isFullRSBMixture_def (γ : ℕ → ℝ) (d : ℕ) :
    IsFullRSBMixture γ d =
      ((∀ q ∈ Set.Ioc (0 : ℝ) 1, 0 < (mixturePolyDeriv2 γ d).eval q) ∧
        ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1)
          (fun q ↦ ((mixturePolyDeriv2 γ d).eval q) ^ (-(1 / 2 : ℝ)))) := by
  rfl

@[simp]
theorem isFullRSBMixture_iff (γ : ℕ → ℝ) (d : ℕ) :
    IsFullRSBMixture γ d ↔
      (∀ q ∈ Set.Ioc (0 : ℝ) 1, 0 < (mixturePolyDeriv2 γ d).eval q) ∧
        ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1)
          (fun q ↦ ((mixturePolyDeriv2 γ d).eval q) ^ (-(1 / 2 : ℝ))) := by
  rfl

/-! ### Pure and mixed spherical spin glass Hamiltonians -/

/-- The pure $k$-spin spherical Hamiltonian polynomial
$\sqrt{n} \sum_{i : \mathrm{Fin}\,k \to \mathrm{Fin}\,n} g(i) \prod_{r} X_{i(r)}$ in $n$
variables. -/
noncomputable def pureSphericalHamiltonianPoly (n k : ℕ) (g : (Fin k → Fin n) → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (Real.sqrt n) *
    ∑ i : Fin k → Fin n, MvPolynomial.C (g i) * ∏ r : Fin k, MvPolynomial.X (i r)

theorem pureSphericalHamiltonianPoly_def (n k : ℕ) (g : (Fin k → Fin n) → ℝ) :
    pureSphericalHamiltonianPoly n k g =
      MvPolynomial.C (Real.sqrt n) *
        ∑ i : Fin k → Fin n, MvPolynomial.C (g i) * ∏ r : Fin k, MvPolynomial.X (i r) := by
  rfl

@[simp]
theorem eval_pureSphericalHamiltonianPoly (n k : ℕ) (g : (Fin k → Fin n) → ℝ) (σ : Fin n → ℝ) :
    MvPolynomial.eval σ (pureSphericalHamiltonianPoly n k g) =
      Real.sqrt n * ∑ i : Fin k → Fin n, g i * ∏ r : Fin k, σ (i r) := by
  simp [pureSphericalHamiltonianPoly, map_sum, map_prod]

/-- The pure $k$-spin spherical Hamiltonian polynomial has total degree at most $k$. -/
theorem totalDegree_pureSphericalHamiltonianPoly_le (n k : ℕ) (g : (Fin k → Fin n) → ℝ) :
    (pureSphericalHamiltonianPoly n k g).totalDegree ≤ k := by
  rw [pureSphericalHamiltonianPoly_def]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  simp [MvPolynomial.totalDegree_X]

/-- The mixed spherical $p$-spin Hamiltonian polynomial
$H_n(X) = \sum_{k=2}^d \gamma_k \sqrt{n} \sum_{i : \mathrm{Fin}\,k \to \mathrm{Fin}\,n} g_k(i)
\prod_r X_{i(r)}$. -/
noncomputable def mixedSphericalHamiltonianPoly (n d : ℕ) (γ : ℕ → ℝ)
    (g : (k : ℕ) → (Fin k → Fin n) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ k ∈ Finset.Icc 2 d, MvPolynomial.C (γ k) * pureSphericalHamiltonianPoly n k (g k)

theorem mixedSphericalHamiltonianPoly_def (n d : ℕ) (γ : ℕ → ℝ)
    (g : (k : ℕ) → (Fin k → Fin n) → ℝ) :
    mixedSphericalHamiltonianPoly n d γ g =
      ∑ k ∈ Finset.Icc 2 d, MvPolynomial.C (γ k) * pureSphericalHamiltonianPoly n k (g k) := by
  rfl

@[simp]
theorem eval_mixedSphericalHamiltonianPoly (n d : ℕ) (γ : ℕ → ℝ)
    (g : (k : ℕ) → (Fin k → Fin n) → ℝ) (σ : Fin n → ℝ) :
    MvPolynomial.eval σ (mixedSphericalHamiltonianPoly n d γ g) =
      ∑ k ∈ Finset.Icc 2 d,
        γ k * Real.sqrt n * ∑ i : Fin k → Fin n, g k i * ∏ r : Fin k, σ (i r) := by
  simp [mixedSphericalHamiltonianPoly, map_sum, mul_assoc]

/-- Evaluation of the mixed spherical $p$-spin Hamiltonian at a spin configuration
$\sigma : \mathrm{Fin}\,n \to \mathbb{R}$. -/
noncomputable def mixedSphericalHamiltonian (n d : ℕ) (γ : ℕ → ℝ)
    (g : (k : ℕ) → (Fin k → Fin n) → ℝ) (σ : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval σ (mixedSphericalHamiltonianPoly n d γ g)

theorem mixedSphericalHamiltonian_def (n d : ℕ) (γ : ℕ → ℝ)
    (g : (k : ℕ) → (Fin k → Fin n) → ℝ) (σ : Fin n → ℝ) :
    mixedSphericalHamiltonian n d γ g σ =
      MvPolynomial.eval σ (mixedSphericalHamiltonianPoly n d γ g) := by
  rfl

@[simp]
theorem mixedSphericalHamiltonian_apply (n d : ℕ) (γ : ℕ → ℝ)
    (g : (k : ℕ) → (Fin k → Fin n) → ℝ) (σ : Fin n → ℝ) :
    mixedSphericalHamiltonian n d γ g σ =
      ∑ k ∈ Finset.Icc 2 d,
        γ k * Real.sqrt n * ∑ i : Fin k → Fin n, g k i * ∏ r : Fin k, σ (i r) := by
  rw [mixedSphericalHamiltonian_def, eval_mixedSphericalHamiltonianPoly]

/-- When the maximum interaction degree is strictly less than $2$, the mixed spherical Hamiltonian
vanishes identically. -/
theorem mixedSphericalHamiltonian_zero_of_lt_two (n d : ℕ) (γ : ℕ → ℝ)
    (g : (k : ℕ) → (Fin k → Fin n) → ℝ) (σ : Fin n → ℝ) (hd : d < 2) :
    mixedSphericalHamiltonian n d γ g σ = 0 := by
  rw [mixedSphericalHamiltonian_apply]
  have hempty : Finset.Icc 2 d = ∅ := Finset.Icc_eq_empty (by omega)
  simp [hempty]

/-- The mixed spherical $p$-spin Hamiltonian polynomial has total degree at most $d$. -/
theorem totalDegree_mixedSphericalHamiltonianPoly_le (n d : ℕ) (γ : ℕ → ℝ)
    (g : (k : ℕ) → (Fin k → Fin n) → ℝ) :
    (mixedSphericalHamiltonianPoly n d γ g).totalDegree ≤ d := by
  rw [mixedSphericalHamiltonianPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact le_trans (totalDegree_pureSphericalHamiltonianPoly_le n k (g k)) (Finset.mem_Icc.mp hk).2

/-! ### Chen–Sen ground-state energy -/

private lemma intervalIntegrable_sqrt_mixturePolyDeriv2 (γ : ℕ → ℝ) (d : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.sqrt ((mixturePolyDeriv2 γ d).eval t))
      MeasureTheory.volume a b :=
  ((mixturePolyDeriv2 γ d).continuous.sqrt).intervalIntegrable a b

/-- The Chen–Sen energy integral $\int_0^q \sqrt{\nu''(t)}\,dt$ associated to the mixture
polynomial $\nu$. -/
noncomputable def chenSenEnergy (γ : ℕ → ℝ) (d : ℕ) (q : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..q, Real.sqrt ((mixturePolyDeriv2 γ d).eval t)

theorem chenSenEnergy_def (γ : ℕ → ℝ) (d : ℕ) (q : ℝ) :
    chenSenEnergy γ d q = ∫ t in (0 : ℝ)..q, Real.sqrt ((mixturePolyDeriv2 γ d).eval t) := by
  rfl

@[simp]
theorem chenSenEnergy_zero (γ : ℕ → ℝ) (d : ℕ) : chenSenEnergy γ d 0 = 0 := by
  simp [chenSenEnergy]

/-- The Chen–Sen energy integral is nonnegative for $q \ge 0$. -/
theorem chenSenEnergy_nonneg (γ : ℕ → ℝ) (d : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ chenSenEnergy γ d q := by
  rw [chenSenEnergy_def]
  exact intervalIntegral.integral_nonneg hq fun t _ ↦ Real.sqrt_nonneg _

/-- The Chen–Sen energy integral is monotone nondecreasing on $[0, \infty)$. -/
theorem chenSenEnergy_mono (γ : ℕ → ℝ) (d : ℕ) :
    MonotoneOn (chenSenEnergy γ d) (Set.Ici 0) := by
  intro q₁ _ q₂ _ hq
  rw [chenSenEnergy_def, chenSenEnergy_def]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sqrt_mixturePolyDeriv2 γ d 0 q₁)
    (intervalIntegrable_sqrt_mixturePolyDeriv2 γ d q₁ q₂)
  have htail : 0 ≤ ∫ t in q₁..q₂, Real.sqrt ((mixturePolyDeriv2 γ d).eval t) :=
    intervalIntegral.integral_nonneg hq fun t _ ↦ Real.sqrt_nonneg _
  linarith

/-! ### Huang–Sellke extended variational functional and algorithmic threshold -/

/-- The class of relaxed cumulative distribution functions on $[0, 1)$ for the Huang–Sellke
extended variational principle: nonnegative, right-continuous functions $\mu$ on $[0, 1)$ such
that $\nu'' \cdot \mu$ is integrable on $[0, 1]$. -/
def huangSellkeRelaxedCDF (γ : ℕ → ℝ) (d : ℕ) : Set (ℝ → ℝ) :=
  {μ : ℝ → ℝ |
    (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ t) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt μ (Set.Ici t) t) ∧
      IntervalIntegrable (fun t ↦ (mixturePolyDeriv2 γ d).eval t * μ t)
        MeasureTheory.volume 0 1}

theorem huangSellkeRelaxedCDF_def (γ : ℕ → ℝ) (d : ℕ) :
    huangSellkeRelaxedCDF γ d =
      {μ : ℝ → ℝ |
        (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ t) ∧
          (∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt μ (Set.Ici t) t) ∧
          IntervalIntegrable (fun t ↦ (mixturePolyDeriv2 γ d).eval t * μ t)
            MeasureTheory.volume 0 1} := by
  rfl

@[simp]
theorem mem_huangSellkeRelaxedCDF (γ : ℕ → ℝ) (d : ℕ) (μ : ℝ → ℝ) :
    μ ∈ huangSellkeRelaxedCDF γ d ↔
      (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ t) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt μ (Set.Ici t) t) ∧
        IntervalIntegrable (fun t ↦ (mixturePolyDeriv2 γ d).eval t * μ t)
          MeasureTheory.volume 0 1 := by
  rfl

/-- Admissible pairs $(B, \mu)$ for the Huang–Sellke extended variational functional:
$B > 0$, $\mu$ belongs to `huangSellkeRelaxedCDF γ d`, and
$\int_0^1 \nu''(t)\mu(t)\,dt < B$. -/
def huangSellkeAdmissible (γ : ℕ → ℝ) (d : ℕ) : Set (ℝ × (ℝ → ℝ)) :=
  {p : ℝ × (ℝ → ℝ) |
    0 < p.1 ∧
      p.2 ∈ huangSellkeRelaxedCDF γ d ∧
      (∫ t in (0 : ℝ)..1, (mixturePolyDeriv2 γ d).eval t * p.2 t) < p.1}

theorem huangSellkeAdmissible_def (γ : ℕ → ℝ) (d : ℕ) :
    huangSellkeAdmissible γ d =
      {p : ℝ × (ℝ → ℝ) |
        0 < p.1 ∧
          p.2 ∈ huangSellkeRelaxedCDF γ d ∧
          (∫ t in (0 : ℝ)..1, (mixturePolyDeriv2 γ d).eval t * p.2 t) < p.1} := by
  rfl

@[simp]
theorem mem_huangSellkeAdmissible (γ : ℕ → ℝ) (d : ℕ) (B : ℝ) (μ : ℝ → ℝ) :
    (B, μ) ∈ huangSellkeAdmissible γ d ↔
      0 < B ∧
        μ ∈ huangSellkeRelaxedCDF γ d ∧
        (∫ t in (0 : ℝ)..1, (mixturePolyDeriv2 γ d).eval t * μ t) < B := by
  rfl

/-- The Huang–Sellke extended variational functional
$$\frac{1}{2}\left(\frac{h^2}{B_\mu(0)} + \int_0^1 \left(\frac{\nu''(t)}{B_\mu(t)} + B_\mu(t)\right)
\,dt\right), \qquad B_\mu(t) = B - \int_t^1 \nu''(s)\mu(s)\,ds.$$ -/
noncomputable def huangSellkeFunctional (γ : ℕ → ℝ) (d : ℕ) (h B : ℝ) (μ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (h ^ 2 / (B - ∫ s in (0 : ℝ)..1, (mixturePolyDeriv2 γ d).eval s * μ s) +
      ∫ t in (0 : ℝ)..1,
        ((mixturePolyDeriv2 γ d).eval t /
            (B - ∫ s in t..1, (mixturePolyDeriv2 γ d).eval s * μ s) +
          (B - ∫ s in t..1, (mixturePolyDeriv2 γ d).eval s * μ s)))

theorem huangSellkeFunctional_def (γ : ℕ → ℝ) (d : ℕ) (h B : ℝ) (μ : ℝ → ℝ) :
    huangSellkeFunctional γ d h B μ =
      (1 / 2 : ℝ) *
        (h ^ 2 / (B - ∫ s in (0 : ℝ)..1, (mixturePolyDeriv2 γ d).eval s * μ s) +
          ∫ t in (0 : ℝ)..1,
            ((mixturePolyDeriv2 γ d).eval t /
                (B - ∫ s in t..1, (mixturePolyDeriv2 γ d).eval s * μ s) +
              (B - ∫ s in t..1, (mixturePolyDeriv2 γ d).eval s * μ s))) := by
  rfl

/-- For every admissible pair $(B, \mu)$ and every $t \in [0, 1]$, the effective denominator
$B_\mu(t) = B - \int_t^1 \nu''(s)\mu(s)\,ds$ is strictly positive. -/
theorem huangSellkeB_pos_of_mem_admissible (γ : ℕ → ℝ) (d : ℕ) {B : ℝ} {μ : ℝ → ℝ}
    (hadm : (B, μ) ∈ huangSellkeAdmissible γ d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < B - ∫ s in t..1, (mixturePolyDeriv2 γ d).eval s * μ s := by
  rcases (mem_huangSellkeAdmissible γ d B μ).mp hadm with ⟨hB, hμ, hlt⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simpa using hB
  rcases (mem_huangSellkeRelaxedCDF γ d μ).mp hμ with ⟨hnonneg, _, hint⟩
  have hsub₁ : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc_right ht.2
  have hsub₂ : Set.uIcc t 1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc_left ht.1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub₁) (hint.mono_set hsub₂)
  have hfirst : 0 ≤ ∫ s in (0 : ℝ)..t, (mixturePolyDeriv2 γ d).eval s * μ s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (eval_mixturePolyDeriv2_nonneg γ d hs.1)
        (hnonneg s ⟨hs.1, lt_of_le_of_lt hs.2 ht1⟩)
  linarith

/-- The explicit Huang–Sellke algorithmic energy threshold
$q_1 \sqrt{\nu''(q_1)} + \int_{q_1}^1 \sqrt{\nu''(q)}\,dq$. -/
noncomputable def huangSellkeExplicitThreshold (γ : ℕ → ℝ) (d : ℕ) (q₁ : ℝ) : ℝ :=
  q₁ * Real.sqrt ((mixturePolyDeriv2 γ d).eval q₁) +
    ∫ q in q₁..1, Real.sqrt ((mixturePolyDeriv2 γ d).eval q)

theorem huangSellkeExplicitThreshold_def (γ : ℕ → ℝ) (d : ℕ) (q₁ : ℝ) :
    huangSellkeExplicitThreshold γ d q₁ =
      q₁ * Real.sqrt ((mixturePolyDeriv2 γ d).eval q₁) +
        ∫ q in q₁..1, Real.sqrt ((mixturePolyDeriv2 γ d).eval q) := by
  rfl

/-! ### Key threshold theorems -/

/-- If the mixture contains at least one interaction of degree $k \ge 3$ with $\gamma_k \ne 0$,
then the only solution $q_1 \in [0, 1)$ to $\nu'(q_1) = q_1 \nu''(q_1)$ is $q_1 = 0$. -/
theorem huangSellke_q1_eq_zero_of_deriv_eq (γ : ℕ → ℝ) (d : ℕ)
    (hγ : ∃ k ∈ Finset.Icc 3 d, γ k ≠ 0) {q₁ : ℝ} (hq₁ : q₁ ∈ Set.Ico (0 : ℝ) 1)
    (heq : (mixturePolyDeriv γ d).eval q₁ = q₁ * (mixturePolyDeriv2 γ d).eval q₁) :
    q₁ = 0 := by
  by_contra hne
  have hpos : 0 < q₁ := lt_of_le_of_ne hq₁.1 (Ne.symm hne)
  have hdiff :
      q₁ * (mixturePolyDeriv2 γ d).eval q₁ - (mixturePolyDeriv γ d).eval q₁ =
        ∑ k ∈ Finset.Icc 2 d, (k : ℝ) * ((k : ℝ) - 2) * γ k ^ 2 * q₁ ^ (k - 1) := by
    rw [eval_mixturePolyDeriv2, eval_mixturePolyDeriv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : q₁ * q₁ ^ (k - 2) = q₁ ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    calc
      q₁ * ((k : ℝ) * ((k : ℝ) - 1) * γ k ^ 2 * q₁ ^ (k - 2)) -
          (k : ℝ) * γ k ^ 2 * q₁ ^ (k - 1)
          = (k : ℝ) * ((k : ℝ) - 1) * γ k ^ 2 * (q₁ * q₁ ^ (k - 2)) -
              (k : ℝ) * γ k ^ 2 * q₁ ^ (k - 1) := by ring
      _ = (k : ℝ) * ((k : ℝ) - 1) * γ k ^ 2 * q₁ ^ (k - 1) -
            (k : ℝ) * γ k ^ 2 * q₁ ^ (k - 1) := by rw [hpow]
      _ = (k : ℝ) * ((k : ℝ) - 2) * γ k ^ 2 * q₁ ^ (k - 1) := by ring
  rcases hγ with ⟨k₀, hk₀, hγk₀⟩
  have hk₀_mem : k₀ ∈ Finset.Icc 2 d := by
    rw [Finset.mem_Icc] at hk₀ ⊢
    omega
  have hsum_pos :
      0 < ∑ k ∈ Finset.Icc 2 d, (k : ℝ) * ((k : ℝ) - 2) * γ k ^ 2 * q₁ ^ (k - 1) := by
    refine Finset.sum_pos' (fun k hk ↦ ?_) ⟨k₀, hk₀_mem, ?_⟩
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hk2))
        (sq_nonneg _)) (pow_nonneg hpos.le _)
    · have hk3 : (3 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk₀).1
      exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_ne_zero hγk₀))
        (pow_pos hpos _)
  linarith

/-- At $q_1 = 0$, the explicit Huang–Sellke threshold coincides with the Chen–Sen energy at
$q = 1$. -/
@[simp]
theorem huangSellkeExplicitThreshold_zero (γ : ℕ → ℝ) (d : ℕ) :
    huangSellkeExplicitThreshold γ d 0 = chenSenEnergy γ d 1 := by
  simp [huangSellkeExplicitThreshold_def, chenSenEnergy_def]

/-! ### Non-vacuity witnesses -/

/-- For the pure $3$-spin spherical glass ($\gamma_3 = 1$, $d = 3$), $\nu''(q) = 6 q$. -/
theorem mixturePolyDeriv2_pureThreeSpin :
    mixturePolyDeriv2 (fun k ↦ if k = 3 then (1 : ℝ) else 0) 3 =
      Polynomial.C 6 * Polynomial.X := by
  have hIcc : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  rw [mixturePolyDeriv2_def, mixturePolyDeriv_def, mixturePoly_def, hIcc]
  simp only [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), ite_true,
    show (2 : ℕ) ≠ 3 by decide, ite_false]
  simp only [zero_pow (by decide : 2 ≠ 0), one_pow, map_zero, zero_mul, zero_add, map_one, one_mul,
    Polynomial.derivative_X_pow, Polynomial.derivative_C_mul]
  rw [← mul_assoc, ← map_mul]
  norm_num

/-- For the pure $3$-spin spherical glass, the Chen–Sen energy at $q = 1$ equals
$\frac{2\sqrt{6}}{3}$. -/
theorem chenSenEnergy_pureThreeSpin_one :
    chenSenEnergy (fun k ↦ if k = 3 then (1 : ℝ) else 0) 3 1 = 2 * Real.sqrt 6 / 3 := by
  rw [chenSenEnergy_def, mixturePolyDeriv2_pureThreeSpin]
  have hfn :
      (fun t : ℝ ↦ Real.sqrt ((Polynomial.C (6 : ℝ) * Polynomial.X).eval t)) =
        fun t : ℝ ↦ Real.sqrt 6 * t ^ (1 / 2 : ℝ) := by
    ext t
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_eq_rpow t]
  rw [hfn, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
  norm_num
  ring

/-- The Chen–Sen energy of the pure $3$-spin spherical glass at $q = 1$ is strictly positive. -/
theorem chenSenEnergy_pureThreeSpin_one_pos :
    0 < chenSenEnergy (fun k ↦ if k = 3 then (1 : ℝ) else 0) 3 1 := by
  rw [chenSenEnergy_pureThreeSpin_one]
  positivity

private lemma eval_mixturePolyDeriv2_mixedTwoFourSpin (q : ℝ) :
    (mixturePolyDeriv2 (fun k ↦ if k = 2 then (4 : ℝ) else if k = 4 then 1 else 0) 4).eval q =
      32 + 12 * q ^ 2 := by
  have hIcc : Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) := by decide
  rw [eval_mixturePolyDeriv2, hIcc]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private lemma hasDerivAt_inner_mixedTwoFourSpin (q : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 32 + 12 * x ^ 2) (24 * q) q := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * q) q := by
    simpa using hasDerivAt_pow 2 q
  convert (h1.const_mul 12).const_add 32 using 1
  ring

private lemma hasDerivAt_invSqrt_mixedTwoFourSpin (q : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (32 + 12 * x ^ 2) ^ (-(1 / 2 : ℝ)))
      (-12 * q * (32 + 12 * q ^ 2) ^ (-(3 / 2 : ℝ))) q := by
  have hpos : 0 < 32 + 12 * q ^ 2 := by positivity
  have hcomp := (hasDerivAt_inner_mixedTwoFourSpin q).rpow_const (p := -(1 / 2 : ℝ))
    (Or.inl hpos.ne')
  convert hcomp using 1
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp]
  ring

private lemma hasDerivAt_deriv_invSqrt_mixedTwoFourSpin (q : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -12 * x * (32 + 12 * x ^ 2) ^ (-(3 / 2 : ℝ)))
      ((288 * q ^ 2 - 384) * (32 + 12 * q ^ 2) ^ (-(5 / 2 : ℝ))) q := by
  have hpos : 0 < 32 + 12 * q ^ 2 := by positivity
  have hrpow := (hasDerivAt_inner_mixedTwoFourSpin q).rpow_const (p := -(3 / 2 : ℝ))
    (Or.inl hpos.ne')
  have hlin : HasDerivAt (fun x : ℝ ↦ -12 * x) (-12) q := by
    simpa using (hasDerivAt_id q).const_mul (-12 : ℝ)
  have hprod := hlin.mul hrpow
  have hpow_split :
      (32 + 12 * q ^ 2) ^ (-(3 / 2 : ℝ)) =
        (32 + 12 * q ^ 2) * (32 + 12 * q ^ 2) ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' hpos.le (by norm_num : (1 : ℝ) + -(5 / 2 : ℝ) ≠ 0)]
    norm_num
  convert hprod using 1
  have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
  rw [hexp, hpow_split]
  ring

/-- The mixed $(2,4)$-spin glass with $\gamma_2 = 4$, $\gamma_4 = 1$, and all other $\gamma_k = 0$
satisfies the full RSB concavity condition on $(0, 1]$. -/
theorem isFullRSBMixture_mixedTwoFourSpin :
    IsFullRSBMixture (fun k ↦ if k = 2 then (4 : ℝ) else if k = 4 then 1 else 0) 4 := by
  rw [isFullRSBMixture_iff]
  have heq :
      (fun q : ℝ ↦
        ((mixturePolyDeriv2 (fun k ↦ if k = 2 then (4 : ℝ) else if k = 4 then 1 else 0) 4).eval q) ^
          (-(1 / 2 : ℝ))) =
        fun q : ℝ ↦ (32 + 12 * q ^ 2) ^ (-(1 / 2 : ℝ)) := by
    ext q
    rw [eval_mixturePolyDeriv2_mixedTwoFourSpin]
  refine ⟨fun q _ ↦ ?_, ?_⟩
  · rw [eval_mixturePolyDeriv2_mixedTwoFourSpin]
    positivity
  · rw [heq]
    have hderiv :
        deriv (fun x : ℝ ↦ (32 + 12 * x ^ 2) ^ (-(1 / 2 : ℝ))) =
          fun x : ℝ ↦ -12 * x * (32 + 12 * x ^ 2) ^ (-(3 / 2 : ℝ)) := by
      ext x
      exact (hasDerivAt_invSqrt_mixedTwoFourSpin x).deriv
    refine concaveOn_of_deriv2_nonpos' (convex_Ioc (0 : ℝ) 1)
      (fun x _ ↦ (hasDerivAt_invSqrt_mixedTwoFourSpin x).differentiableAt.differentiableWithinAt)
      ?_ ?_
    · rw [hderiv]
      exact fun x _ ↦
        (hasDerivAt_deriv_invSqrt_mixedTwoFourSpin x).differentiableAt.differentiableWithinAt
    · intro x hx
      change deriv (deriv (fun t : ℝ ↦ (32 + 12 * t ^ 2) ^ (-(1 / 2 : ℝ)))) x ≤ 0
      rw [hderiv, (hasDerivAt_deriv_invSqrt_mixedTwoFourSpin x).deriv]
      have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hnum : 288 * x ^ 2 - 384 ≤ 0 := by linarith
      have hrpow_nonneg : 0 ≤ (32 + 12 * x ^ 2) ^ (-(5 / 2 : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      exact mul_nonpos_of_nonpos_of_nonneg hnum hrpow_nonneg

/-- The mixed $(2,4)$-spin glass admits explicit nontrivial admissible pairs in the Huang–Sellke
variational domain, such as $B = 100$ and $\mu \equiv 1$. -/
theorem mem_huangSellkeAdmissible_mixedTwoFourSpin :
    ((100 : ℝ), fun _ ↦ (1 : ℝ)) ∈
      huangSellkeAdmissible (fun k ↦ if k = 2 then (4 : ℝ) else if k = 4 then 1 else 0) 4 := by
  rw [mem_huangSellkeAdmissible, mem_huangSellkeRelaxedCDF]
  have hint :
      IntervalIntegrable
        (fun t ↦
          (mixturePolyDeriv2 (fun k ↦ if k = 2 then (4 : ℝ) else if k = 4 then 1 else 0) 4).eval t *
            (1 : ℝ))
        MeasureTheory.volume 0 1 :=
    ((mixturePolyDeriv2 _ 4).continuous.mul continuous_const).intervalIntegrable 0 1
  refine ⟨by norm_num, ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ continuousWithinAt_const, hint⟩, ?_⟩
  have hfn :
      (fun t : ℝ ↦
        (mixturePolyDeriv2 (fun k ↦ if k = 2 then (4 : ℝ) else if k = 4 then 1 else 0) 4).eval t *
          (1 : ℝ)) =
        fun t : ℝ ↦ 32 + 12 * t ^ 2 := by
    ext t
    rw [eval_mixturePolyDeriv2_mixedTwoFourSpin, mul_one]
  rw [hfn, intervalIntegral.integral_add (f := fun _ : ℝ ↦ (32 : ℝ)) (g := fun t : ℝ ↦ 12 * t ^ 2)
    (continuous_const.intervalIntegrable 0 1)
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

end ProbabilityTheory

end
