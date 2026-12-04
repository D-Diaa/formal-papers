module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Discrete $\Lambda(r)$ Sets, Torus Trigonometric Polynomials, and Finite-Field Transference

A subset $\Gamma \subseteq \mathbb{Z}^d$ is a $\Lambda(r)$ set (for $r > 0$) if the
$L^r(\mathbb{T}^d)$ norm of every trigonometric polynomial with frequency support in $\Gamma$ is
controlled uniformly by the $\ell^2$ norm of its Fourier coefficients. Identifying
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ with the unit cube $[0, 1]^d$ equipped with
$d$-dimensional Lebesgue measure, Riemann-sum
convergence along the $p$-torsion grid $(\frac{1}{p}\mathbb{Z}/\mathbb{Z})^d$ transfers uniform
finite-field exponential-sum bounds over $(\mathbb{Z}/p\mathbb{Z})^d$ into continuous $\Lambda(r)$
estimates on $\mathbb{T}^d$.

## Main declarations

* `PaperLib.LambdaSet.intRealDot`, `PaperLib.LambdaSet.expTwoPiI`,
  `PaperLib.LambdaSet.trigPoly`, `PaperLib.LambdaSet.l2CoeffNorm`:
  integer-real inner product, additive character $e(x) = e^{2\pi i x}$, trigonometric polynomials,
  and $\ell^2$ coefficient norms on finite subsets of $\mathbb{Z}^d$.
* `PaperLib.LambdaSet.unitCube`, `PaperLib.LambdaSet.openUnitCube`,
  `PaperLib.LambdaSet.torusLpNorm`:
  unit cube $[0, 1]^d$, half-open unit cube $[0, 1)^d$, and $L^r(\mathbb{T}^d)$ norm.
* `PaperLib.LambdaSet.IsLambdaSetWithConst`, `PaperLib.LambdaSet.IsLambdaSet`:
  $\Lambda(r)$ set predicates with explicit and existential constants, monotonicity, positive
  singleton witnesses, lower bound $C \ge 1$ for nonempty sets, and the negative witness
  `PaperLib.LambdaSet.not_isLambdaSet_univ_of_two_lt` showing $\mathbb{Z}^d$ is not $\Lambda(r)$
  for $d \ge 1$ and $r > 2$.
* `PaperLib.LambdaSet.modCastVec`, `PaperLib.LambdaSet.modCastThreshold`,
  `PaperLib.LambdaSet.injOn_modCastVec_of_ge`:
  coordinatewise reduction modulo $p$ and explicit threshold guaranteeing injectivity on any finite
  subset of $\mathbb{Z}^d$.
* `PaperLib.LambdaSet.ffExpSumLpNorm`, `PaperLib.LambdaSet.ffExpSumLpNorm_eq_stdAddChar`,
  `PaperLib.LambdaSet.ffNormalizedExtension`, `PaperLib.LambdaSet.ffNormalizedL2Norm`:
  discrete $L^r$ exponential-sum norms on $(\mathbb{Z}/p\mathbb{Z})^d$, bridge to
  `ZMod.stdAddChar`, and normalized finite-field extension operators.
* `PaperLib.LambdaSet.tendsto_riemannSum_unitCube`,
  `PaperLib.LambdaSet.tendsto_ffExpSumLpNorm_rpow_atTop`,
  `PaperLib.LambdaSet.tendsto_ffExpSumLpNorm_atTop`,
  `PaperLib.LambdaSet.torusLpNorm_trigPoly_le_of_frequently_ffExpSumLpNorm_le`,
  `PaperLib.LambdaSet.isLambdaSetWithConst_of_frequently_ffExpSumLpNorm_le`:
  multi-dimensional Riemann-sum convergence on $[0, 1]^d$ and finite-field-to-torus $\Lambda(r)$
  transference.
* `PaperLib.LambdaSet.integerParaboloid`, `PaperLib.LambdaSet.latticeSphere`,
  `PaperLib.LambdaSet.paraboloidLossExponent`,
  `PaperLib.LambdaSet.ffExpSumLpNorm_le_of_ffNormalizedExtension_le`:
  three-dimensional integer paraboloid, lattice spheres, scaling bridge, and the critical loss
  exponent $(d - 1)/2 - d/r$ vanishing at $r = 2d/(d - 1)$ (in particular $d = 3, r = 3$).
-/

public section

open scoped BigOperators
open MeasureTheory

namespace PaperLib.LambdaSet

/-! ### Characters, trigonometric polynomials, and $\ell^2$ coefficient norms -/

section TrigPoly

/-- The standard pairing $\langle n, t \rangle = \sum_{i} n_i t_i$ between an integer frequency
vector $n \in \mathbb{Z}^d$ and a real coordinate vector $t \in \mathbb{R}^d$. -/
def intRealDot {d : ℕ} (n : Fin d → ℤ) (t : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (n i : ℝ) * t i

lemma intRealDot_def {d : ℕ} (n : Fin d → ℤ) (t : Fin d → ℝ) :
    intRealDot n t = ∑ i : Fin d, (n i : ℝ) * t i := by
  rfl

lemma intRealDot_apply {d : ℕ} (n : Fin d → ℤ) (t : Fin d → ℝ) :
    intRealDot n t = ∑ i : Fin d, (n i : ℝ) * t i := by
  rfl

@[simp]
lemma intRealDot_zero_left {d : ℕ} (t : Fin d → ℝ) : intRealDot 0 t = 0 := by
  simp [intRealDot]

@[simp]
lemma intRealDot_zero_right {d : ℕ} (n : Fin d → ℤ) : intRealDot n 0 = 0 := by
  simp [intRealDot]

@[simp]
lemma intRealDot_add_left {d : ℕ} (m n : Fin d → ℤ) (t : Fin d → ℝ) :
    intRealDot (m + n) t = intRealDot m t + intRealDot n t := by
  simp [intRealDot, add_mul, Finset.sum_add_distrib]

@[simp]
lemma intRealDot_add_right {d : ℕ} (n : Fin d → ℤ) (s t : Fin d → ℝ) :
    intRealDot n (s + t) = intRealDot n s + intRealDot n t := by
  simp [intRealDot, mul_add, Finset.sum_add_distrib]

@[simp]
lemma intRealDot_neg_left {d : ℕ} (n : Fin d → ℤ) (t : Fin d → ℝ) :
    intRealDot (-n) t = -intRealDot n t := by
  simp [intRealDot, Finset.sum_neg_distrib]

@[simp]
lemma intRealDot_neg_right {d : ℕ} (n : Fin d → ℤ) (t : Fin d → ℝ) :
    intRealDot n (-t) = -intRealDot n t := by
  simp [intRealDot, Finset.sum_neg_distrib]

@[simp]
lemma intRealDot_smul_right {d : ℕ} (n : Fin d → ℤ) (c : ℝ) (t : Fin d → ℝ) :
    intRealDot n (c • t) = c * intRealDot n t := by
  simp only [intRealDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[fun_prop]
lemma continuous_intRealDot {d : ℕ} (n : Fin d → ℤ) : Continuous (intRealDot n) := by
  unfold intRealDot
  fun_prop

/-- The standard additive character $e(x) = e^{2\pi i x}$ on $\mathbb{R}$. -/
noncomputable def expTwoPiI (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma expTwoPiI_def (x : ℝ) :
    expTwoPiI x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
  rfl

@[simp]
lemma expTwoPiI_zero : expTwoPiI 0 = 1 := by
  simp [expTwoPiI]

@[simp]
lemma expTwoPiI_add (x y : ℝ) : expTwoPiI (x + y) = expTwoPiI x * expTwoPiI y := by
  simp only [expTwoPiI, Complex.ofReal_add, mul_add, Complex.exp_add]

@[simp]
lemma expTwoPiI_neg (x : ℝ) : expTwoPiI (-x) = (expTwoPiI x)⁻¹ := by
  simp only [expTwoPiI, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

@[simp]
lemma norm_expTwoPiI (x : ℝ) : ‖expTwoPiI x‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [expTwoPiI, h, Complex.norm_exp_ofReal_mul_I]

@[simp]
lemma expTwoPiI_int (k : ℤ) : expTwoPiI (k : ℝ) = 1 := by
  rw [expTwoPiI, Complex.ofReal_intCast]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

@[simp]
lemma expTwoPiI_nat (k : ℕ) : expTwoPiI (k : ℝ) = 1 := by
  simpa using expTwoPiI_int (k : ℤ)

@[simp]
lemma expTwoPiI_one : expTwoPiI 1 = 1 := by
  simpa using expTwoPiI_int 1

lemma expTwoPiI_add_int (x : ℝ) (k : ℤ) : expTwoPiI (x + k) = expTwoPiI x := by
  simp

@[fun_prop]
lemma continuous_expTwoPiI : Continuous expTwoPiI := by
  unfold expTwoPiI
  fun_prop

/-- Compatibility of `expTwoPiI` on rational multiples of $1/p$ with Mathlib's canonical additive
character `ZMod.stdAddChar` on $\mathbb{Z}/p\mathbb{Z}$. -/
@[simp]
lemma expTwoPiI_div_natCast_eq_stdAddChar {p : ℕ} [NeZero p] (k : ℤ) :
    expTwoPiI ((k : ℝ) / (p : ℝ)) = ZMod.stdAddChar (N := p) (k : ZMod p) := by
  rw [expTwoPiI, ZMod.stdAddChar_coe]
  push_cast
  rw [mul_div_assoc]

@[simp]
lemma expTwoPiI_natCast_div_natCast_eq_stdAddChar {p : ℕ} [NeZero p] (k : ℕ) :
    expTwoPiI ((k : ℝ) / (p : ℝ)) = ZMod.stdAddChar (N := p) (k : ZMod p) := by
  simpa using expTwoPiI_div_natCast_eq_stdAddChar (p := p) (k : ℤ)

/-- Multivariate compatibility between `expTwoPiI (intRealDot n (x / p))` and `ZMod.stdAddChar`
evaluated on the finite-field inner product $\sum_i x_i n_i \in \mathbb{Z}/p\mathbb{Z}$. -/
lemma expTwoPiI_intRealDot_div_natCast {d p : ℕ} [NeZero p]
    (n : Fin d → ℤ) (x : Fin d → Fin p) :
    expTwoPiI (intRealDot n (fun i ↦ ((x i : ℕ) : ℝ) / (p : ℝ))) =
      ZMod.stdAddChar (N := p) (∑ i : Fin d, ((x i : ℕ) : ZMod p) * (n i : ZMod p)) := by
  have hdot :
      intRealDot n (fun i ↦ ((x i : ℕ) : ℝ) / (p : ℝ)) =
        (((∑ i : Fin d, ((x i : ℕ) : ℤ) * n i : ℤ) : ℝ) / (p : ℝ)) := by
    rw [intRealDot]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdot, expTwoPiI_div_natCast_eq_stdAddChar]
  congr 1
  push_cast
  rfl

/-- The trigonometric polynomial $\sum_{n \in A} a_n e(\langle n, t \rangle)$ on $\mathbb{R}^d$
with frequency support contained in the finite set $A \subset \mathbb{Z}^d$. -/
noncomputable def trigPoly {d : ℕ} (A : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) (t : Fin d → ℝ) : ℂ :=
  ∑ n ∈ A, a n * expTwoPiI (intRealDot n t)

lemma trigPoly_def {d : ℕ} (A : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) (t : Fin d → ℝ) :
    trigPoly A a t = ∑ n ∈ A, a n * expTwoPiI (intRealDot n t) := by
  rfl

@[simp]
lemma trigPoly_empty {d : ℕ} (a : (Fin d → ℤ) → ℂ) (t : Fin d → ℝ) :
    trigPoly (∅ : Finset (Fin d → ℤ)) a t = 0 := by
  simp [trigPoly]

@[simp]
lemma trigPoly_singleton {d : ℕ} (n : Fin d → ℤ)
    (a : (Fin d → ℤ) → ℂ) (t : Fin d → ℝ) :
    trigPoly {n} a t = a n * expTwoPiI (intRealDot n t) := by
  simp [trigPoly]

@[simp]
lemma trigPoly_zero_coeff {d : ℕ} (A : Finset (Fin d → ℤ)) (t : Fin d → ℝ) :
    trigPoly A 0 t = 0 := by
  simp [trigPoly]

lemma trigPoly_add_coeff {d : ℕ} (A : Finset (Fin d → ℤ))
    (a b : (Fin d → ℤ) → ℂ) (t : Fin d → ℝ) :
    trigPoly A (a + b) t = trigPoly A a t + trigPoly A b t := by
  simp [trigPoly, add_mul, Finset.sum_add_distrib]

lemma trigPoly_smul_coeff {d : ℕ} (A : Finset (Fin d → ℤ))
    (c : ℂ) (a : (Fin d → ℤ) → ℂ) (t : Fin d → ℝ) :
    trigPoly A (c • a) t = c * trigPoly A a t := by
  simp [trigPoly, Finset.mul_sum, mul_assoc]

lemma trigPoly_congr_coeff {d : ℕ} {A : Finset (Fin d → ℤ)}
    {a b : (Fin d → ℤ) → ℂ} (h : ∀ n ∈ A, a n = b n) (t : Fin d → ℝ) :
    trigPoly A a t = trigPoly A b t :=
  Finset.sum_congr rfl fun n hn ↦ by rw [h n hn]

lemma norm_trigPoly_singleton {d : ℕ} (n : Fin d → ℤ)
    (a : (Fin d → ℤ) → ℂ) (t : Fin d → ℝ) :
    ‖trigPoly {n} a t‖ = ‖a n‖ := by
  simp [trigPoly]

@[fun_prop]
lemma continuous_trigPoly {d : ℕ} (A : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) : Continuous (trigPoly A a) := by
  unfold trigPoly
  fun_prop

lemma trigPoly_periodic {d : ℕ} (A : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) (t : Fin d → ℝ) (k : Fin d → ℤ) :
    trigPoly A a (t + fun i ↦ (k i : ℝ)) = trigPoly A a t := by
  unfold trigPoly
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hk : intRealDot n (fun i ↦ (k i : ℝ)) = ((∑ i : Fin d, n i * k i : ℤ) : ℝ) := by
    rw [intRealDot]
    push_cast
    rfl
  rw [intRealDot_add_right, hk, expTwoPiI_add_int]

/-- The $\ell^2$ norm $(\sum_{n \in A} \|a_n\|^2)^{1/2}$ of a complex coefficient sequence on a
finite subset $A \subset \mathbb{Z}^d$. -/
noncomputable def l2CoeffNorm {d : ℕ} (A : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) : ℝ :=
  (∑ n ∈ A, ‖a n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

lemma l2CoeffNorm_def {d : ℕ} (A : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) :
    l2CoeffNorm A a = (∑ n ∈ A, ‖a n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rfl

lemma l2CoeffNorm_eq_sqrt {d : ℕ} (A : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) :
    l2CoeffNorm A a = Real.sqrt (∑ n ∈ A, ‖a n‖ ^ 2) := by
  rw [l2CoeffNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact Real.rpow_two ‖a n‖

lemma l2CoeffNorm_nonneg {d : ℕ} (A : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) : 0 ≤ l2CoeffNorm A a := by
  rw [l2CoeffNorm_eq_sqrt]
  exact Real.sqrt_nonneg _

lemma l2CoeffNorm_sq {d : ℕ} (A : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) :
    (l2CoeffNorm A a) ^ 2 = ∑ n ∈ A, ‖a n‖ ^ 2 := by
  rw [l2CoeffNorm_eq_sqrt]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
lemma l2CoeffNorm_empty {d : ℕ} (a : (Fin d → ℤ) → ℂ) :
    l2CoeffNorm (∅ : Finset (Fin d → ℤ)) a = 0 := by
  simp [l2CoeffNorm_eq_sqrt]

@[simp]
lemma l2CoeffNorm_zero {d : ℕ} (A : Finset (Fin d → ℤ)) :
    l2CoeffNorm A 0 = 0 := by
  simp [l2CoeffNorm_eq_sqrt]

@[simp]
lemma l2CoeffNorm_singleton {d : ℕ} (n : Fin d → ℤ) (a : (Fin d → ℤ) → ℂ) :
    l2CoeffNorm {n} a = ‖a n‖ := by
  rw [l2CoeffNorm_eq_sqrt, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]

lemma l2CoeffNorm_smul {d : ℕ} (A : Finset (Fin d → ℤ))
    (c : ℂ) (a : (Fin d → ℤ) → ℂ) :
    l2CoeffNorm A (c • a) = ‖c‖ * l2CoeffNorm A a := by
  rw [l2CoeffNorm_eq_sqrt, l2CoeffNorm_eq_sqrt]
  have hsum : ∑ n ∈ A, ‖(c • a) n‖ ^ 2 = ‖c‖ ^ 2 * ∑ n ∈ A, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma l2CoeffNorm_congr_coeff {d : ℕ} {A : Finset (Fin d → ℤ)}
    {a b : (Fin d → ℤ) → ℂ} (h : ∀ n ∈ A, a n = b n) :
    l2CoeffNorm A a = l2CoeffNorm A b := by
  rw [l2CoeffNorm_eq_sqrt, l2CoeffNorm_eq_sqrt]
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦ by rw [h n hn]

lemma l2CoeffNorm_mono_subset {d : ℕ} {A B : Finset (Fin d → ℤ)}
    (hAB : A ⊆ B) (a : (Fin d → ℤ) → ℂ) :
    l2CoeffNorm A a ≤ l2CoeffNorm B a := by
  rw [l2CoeffNorm_eq_sqrt, l2CoeffNorm_eq_sqrt]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ sq_nonneg _)

end TrigPoly

/-! ### Unit cube and $L^r(\mathbb{T}^d)$ norm -/

section TorusLp

/-- The closed unit cube $[0, 1]^d \subset \mathbb{R}^d$, serving as a fundamental domain for the
$d$-dimensional torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

/-- The half-open unit cube $[0, 1)^d \subset \mathbb{R}^d$. -/
def openUnitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1

lemma unitCube_def (d : ℕ) :
    unitCube d = Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := by
  rfl

lemma openUnitCube_def (d : ℕ) :
    openUnitCube d = Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1 := by
  rfl

lemma mem_unitCube_iff {d : ℕ} {t : Fin d → ℝ} :
    t ∈ unitCube d ↔ ∀ i : Fin d, t i ∈ Set.Icc (0 : ℝ) 1 := by
  simp [unitCube, Pi.le_def, forall_and]

lemma mem_openUnitCube_iff {d : ℕ} {t : Fin d → ℝ} :
    t ∈ openUnitCube d ↔ ∀ i : Fin d, t i ∈ Set.Ico (0 : ℝ) 1 := by
  simp [openUnitCube]

lemma openUnitCube_subset_unitCube (d : ℕ) : openUnitCube d ⊆ unitCube d :=
  fun _ ht ↦ mem_unitCube_iff.2 fun i ↦ Set.Ico_subset_Icc_self (mem_openUnitCube_iff.1 ht i)

lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

lemma measurableSet_openUnitCube (d : ℕ) : MeasurableSet (openUnitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

@[simp]
lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube, Set.pi_univ_Icc, Real.volume_Icc_pi]
  simp

@[simp]
lemma volume_real_unitCube (d : ℕ) : volume.real (unitCube d) = 1 := by
  simp [Measure.real, volume_unitCube]

@[simp]
lemma volume_openUnitCube (d : ℕ) : volume (openUnitCube d) = 1 := by
  rw [openUnitCube, Real.volume_pi_Ico]
  simp

lemma openUnitCube_ae_eq_unitCube (d : ℕ) : openUnitCube d =ᵐ[volume] unitCube d := by
  rw [openUnitCube, unitCube, Set.pi_univ_Icc]
  exact Measure.univ_pi_Ico_ae_eq_Icc

lemma setIntegral_openUnitCube_eq_unitCube {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin d → ℝ) → E) :
    ∫ t in openUnitCube d, f t = ∫ t in unitCube d, f t :=
  setIntegral_congr_set (openUnitCube_ae_eq_unitCube d)

/-- The $L^r(\mathbb{T}^d)$ norm $(\int_{[0, 1]^d} \|F(t)\|^r \, \mathrm{d}t)^{1/r}$ of a
complex-valued function $F$ on $\mathbb{R}^d$. -/
noncomputable def torusLpNorm (d : ℕ) (r : ℝ) (F : (Fin d → ℝ) → ℂ) : ℝ :=
  (∫ t in unitCube d, ‖F t‖ ^ r) ^ (1 / r)

lemma torusLpNorm_def (d : ℕ) (r : ℝ) (F : (Fin d → ℝ) → ℂ) :
    torusLpNorm d r F = (∫ t in unitCube d, ‖F t‖ ^ r) ^ (1 / r) := by
  rfl

lemma torusLpNorm_nonneg (d : ℕ) (r : ℝ) (F : (Fin d → ℝ) → ℂ) :
    0 ≤ torusLpNorm d r F :=
  Real.rpow_nonneg
    (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
    (1 / r)

lemma torusLpNorm_rpow {d : ℕ} {r : ℝ} (hr : 0 < r) (F : (Fin d → ℝ) → ℂ) :
    (torusLpNorm d r F) ^ r = ∫ t in unitCube d, ‖F t‖ ^ r := by
  rw [torusLpNorm, ← Real.rpow_mul
    (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r),
    one_div_mul_cancel hr.ne', Real.rpow_one]

lemma torusLpNorm_zero {d : ℕ} {r : ℝ} (hr : 0 < r) :
    torusLpNorm d r 0 = 0 := by
  have h0 : (0 : ℝ) ^ r = 0 := Real.zero_rpow hr.ne'
  simp only [torusLpNorm, Pi.zero_apply, norm_zero, h0, integral_zero,
    Real.zero_rpow (one_div_ne_zero hr.ne')]

lemma torusLpNorm_const {d : ℕ} {r : ℝ} (hr : 0 < r) (c : ℂ) :
    torusLpNorm d r (fun _ ↦ c) = ‖c‖ := by
  rw [torusLpNorm, setIntegral_const, volume_real_unitCube, one_smul,
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hr.ne', Real.rpow_one]

lemma torusLpNorm_smul {d : ℕ} {r : ℝ} (hr : 0 < r) (c : ℂ) (F : (Fin d → ℝ) → ℂ) :
    torusLpNorm d r (fun t ↦ c * F t) = ‖c‖ * torusLpNorm d r F := by
  rw [torusLpNorm, torusLpNorm]
  have hint :
      ∫ t in unitCube d, ‖c * F t‖ ^ r = ‖c‖ ^ r * ∫ t in unitCube d, ‖F t‖ ^ r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦ ?_
    rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (F t))]
  rw [hint, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) r)
    (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hr.ne', Real.rpow_one]

lemma torusLpNorm_trigPoly_singleton {d : ℕ} {r : ℝ} (hr : 0 < r)
    (n : Fin d → ℤ) (a : (Fin d → ℤ) → ℂ) :
    torusLpNorm d r (trigPoly {n} a) = ‖a n‖ := by
  have hEq :
      ∫ t in unitCube d, ‖trigPoly {n} a t‖ ^ r = ∫ _t in unitCube d, ‖a n‖ ^ r :=
    setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦ by simp
  rw [torusLpNorm, hEq, setIntegral_const, volume_real_unitCube, one_smul,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]

lemma torusLpNorm_le_of_rpow_le {d : ℕ} {r B : ℝ} {F : (Fin d → ℝ) → ℂ}
    (hr : 0 < r) (hB : 0 ≤ B) (h : ∫ t in unitCube d, ‖F t‖ ^ r ≤ B ^ r) :
    torusLpNorm d r F ≤ B := by
  rw [torusLpNorm]
  calc
    (∫ t in unitCube d, ‖F t‖ ^ r) ^ (1 / r)
      ≤ (B ^ r) ^ (1 / r) := Real.rpow_le_rpow
        (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
        h (one_div_nonneg.2 hr.le)
    _ = B := by rw [← Real.rpow_mul hB, mul_one_div_cancel hr.ne', Real.rpow_one]

end TorusLp

/-! ### $\Lambda(r)$ set predicates and witnesses -/

section LambdaPred

/-- A subset $\Gamma \subseteq \mathbb{Z}^d$ is a $\Lambda(r)$ set with constant $C \ge 0$ if
$\|\sum_{n \in A} a_n e(\langle n, \cdot \rangle)\|_{L^r(\mathbb{T}^d)} \le
C (\sum_{n \in A} |a_n|^2)^{1/2}$ for every finite subset $A \subseteq \Gamma$ and all complex
coefficients $a$. -/
def IsLambdaSetWithConst {d : ℕ} (Γ : Set (Fin d → ℤ)) (r C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (A : Finset (Fin d → ℤ)), (A : Set (Fin d → ℤ)) ⊆ Γ →
    ∀ a : (Fin d → ℤ) → ℂ, torusLpNorm d r (trigPoly A a) ≤ C * l2CoeffNorm A a

/-- A subset $\Gamma \subseteq \mathbb{Z}^d$ is a $\Lambda(r)$ set if it satisfies the $\Lambda(r)$
inequality for some constant $C \ge 0$. -/
def IsLambdaSet {d : ℕ} (Γ : Set (Fin d → ℤ)) (r : ℝ) : Prop :=
  ∃ C : ℝ, IsLambdaSetWithConst Γ r C

lemma isLambdaSetWithConst_iff {d : ℕ} {Γ : Set (Fin d → ℤ)} {r C : ℝ} :
    IsLambdaSetWithConst Γ r C ↔
      0 ≤ C ∧ ∀ (A : Finset (Fin d → ℤ)), (A : Set (Fin d → ℤ)) ⊆ Γ →
        ∀ a : (Fin d → ℤ) → ℂ, torusLpNorm d r (trigPoly A a) ≤ C * l2CoeffNorm A a :=
  Iff.rfl

lemma isLambdaSet_iff {d : ℕ} {Γ : Set (Fin d → ℤ)} {r : ℝ} :
    IsLambdaSet Γ r ↔ ∃ C : ℝ, IsLambdaSetWithConst Γ r C :=
  Iff.rfl

lemma IsLambdaSetWithConst.nonneg {d : ℕ} {Γ : Set (Fin d → ℤ)} {r C : ℝ}
    (h : IsLambdaSetWithConst Γ r C) : 0 ≤ C :=
  h.1

lemma IsLambdaSetWithConst.torusLpNorm_le {d : ℕ} {Γ : Set (Fin d → ℤ)} {r C : ℝ}
    (h : IsLambdaSetWithConst Γ r C) {A : Finset (Fin d → ℤ)}
    (hA : (A : Set (Fin d → ℤ)) ⊆ Γ) (a : (Fin d → ℤ) → ℂ) :
    torusLpNorm d r (trigPoly A a) ≤ C * l2CoeffNorm A a :=
  h.2 A hA a

lemma IsLambdaSetWithConst.isLambdaSet {d : ℕ} {Γ : Set (Fin d → ℤ)} {r C : ℝ}
    (h : IsLambdaSetWithConst Γ r C) : IsLambdaSet Γ r :=
  ⟨C, h⟩

lemma IsLambdaSetWithConst.mono {d : ℕ} {Γ : Set (Fin d → ℤ)} {r C₁ C₂ : ℝ}
    (h : IsLambdaSetWithConst Γ r C₁) (hC : C₁ ≤ C₂) :
    IsLambdaSetWithConst Γ r C₂ :=
  ⟨h.1.trans hC, fun A hA a ↦
    (h.2 A hA a).trans (mul_le_mul_of_nonneg_right hC (l2CoeffNorm_nonneg A a))⟩

lemma IsLambdaSetWithConst.mono_subset {d : ℕ} {Γ₁ Γ₂ : Set (Fin d → ℤ)} {r C : ℝ}
    (h : IsLambdaSetWithConst Γ₂ r C) (hsub : Γ₁ ⊆ Γ₂) :
    IsLambdaSetWithConst Γ₁ r C :=
  ⟨h.1, fun A hA a ↦ h.2 A (hA.trans hsub) a⟩

lemma IsLambdaSet.mono_subset {d : ℕ} {Γ₁ Γ₂ : Set (Fin d → ℤ)} {r : ℝ}
    (h : IsLambdaSet Γ₂ r) (hsub : Γ₁ ⊆ Γ₂) : IsLambdaSet Γ₁ r :=
  let ⟨C, hC⟩ := h
  ⟨C, hC.mono_subset hsub⟩

lemma isLambdaSetWithConst_empty {d : ℕ} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) :
    IsLambdaSetWithConst (∅ : Set (Fin d → ℤ)) r C := by
  refine ⟨hC, fun A hA a ↦ ?_⟩
  have hAempty : A = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hA)
  subst hAempty
  have htrig : trigPoly (∅ : Finset (Fin d → ℤ)) a = 0 := by
    ext t
    simp
  rw [htrig, torusLpNorm_zero hr, l2CoeffNorm_empty, mul_zero]

/-- Any singleton frequency set $\{n\} \subset \mathbb{Z}^d$ is a $\Lambda(r)$ set with any
constant $C \ge 1$ whenever $r > 0$. -/
theorem isLambdaSetWithConst_singleton {d : ℕ} (n : Fin d → ℤ) {r C : ℝ}
    (hr : 0 < r) (hC : 1 ≤ C) :
    IsLambdaSetWithConst ({n} : Set (Fin d → ℤ)) r C := by
  refine ⟨zero_le_one.trans hC, fun A hA a ↦ ?_⟩
  rcases Finset.subset_singleton_iff.1 (Finset.coe_subset.1 (by simpa using hA)) with rfl | rfl
  · have htrig : trigPoly (∅ : Finset (Fin d → ℤ)) a = 0 := by
      ext t
      simp
    rw [htrig, torusLpNorm_zero hr, l2CoeffNorm_empty, mul_zero]
  · rw [torusLpNorm_trigPoly_singleton hr, l2CoeffNorm_singleton]
    exact le_mul_of_one_le_left (norm_nonneg _) hC

theorem isLambdaSetWithConst_singleton_zero {d : ℕ} {r C : ℝ}
    (hr : 0 < r) (hC : 1 ≤ C) :
    IsLambdaSetWithConst ({(0 : Fin d → ℤ)} : Set (Fin d → ℤ)) r C :=
  isLambdaSetWithConst_singleton 0 hr hC

theorem isLambdaSet_singleton {d : ℕ} (n : Fin d → ℤ) {r : ℝ} (hr : 0 < r) :
    IsLambdaSet ({n} : Set (Fin d → ℤ)) r :=
  (isLambdaSetWithConst_singleton n hr le_rfl).isLambdaSet

lemma not_isLambdaSetWithConst_of_lt_zero {d : ℕ} {Γ : Set (Fin d → ℤ)} {r C : ℝ}
    (hC : C < 0) : ¬ IsLambdaSetWithConst Γ r C :=
  fun h ↦ not_lt_of_ge h.nonneg hC

/-- Every nonempty $\Lambda(r)$ set ($r > 0$) has $\Lambda(r)$ constant at least $1$. -/
theorem not_isLambdaSetWithConst_of_lt_one_of_nonempty {d : ℕ} {Γ : Set (Fin d → ℤ)} {r C : ℝ}
    (hΓ : Γ.Nonempty) (hr : 0 < r) (hC : C < 1) : ¬ IsLambdaSetWithConst Γ r C := by
  intro h
  obtain ⟨n, hn⟩ := hΓ
  have hsub : (({n} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ⊆ Γ := by
    simpa using Set.singleton_subset_iff.2 hn
  have hbound := h.torusLpNorm_le hsub (fun _ ↦ (1 : ℂ))
  rw [torusLpNorm_trigPoly_singleton hr, l2CoeffNorm_singleton] at hbound
  norm_num at hbound
  linarith

private lemma dirichlet_torusLpNorm_lower {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    {N : ℕ} (hNpos : 0 < N) :
    let i0 : Fin d := ⟨0, hd⟩
    let A : Finset (Fin d → ℤ) :=
      (Finset.range N).image fun (k : ℕ) i ↦ if i = i0 then (k : ℤ) else 0
    (1 / (8 * (N : ℝ))) ^ (1 / r) * ((N : ℝ) / 2) ≤
      torusLpNorm d r (trigPoly A (fun _ ↦ (1 : ℂ))) := by
  intro i0 A
  have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  let vec : ℕ → Fin d → ℤ := fun k i ↦ if i = i0 then (k : ℤ) else 0
  have hvec_inj : Function.Injective vec := fun k₁ k₂ h ↦ by
    have h0 := congr_fun h i0
    simp only [vec, ↓reduceIte] at h0
    exact Int.ofNat.inj h0
  let u : Fin d → ℝ := fun i ↦ if i = i0 then 1 / (8 * (N : ℝ)) else 1
  let S : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) u
  have hS_sub : S ⊆ unitCube d := by
    intro t ht
    rw [mem_unitCube_iff]
    intro i
    refine ⟨ht.1 i, (ht.2 i).trans ?_⟩
    by_cases h : i = i0
    · simp only [u, h, ↓reduceIte]
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      linarith
    · simp [u, h]
  have hS_vol : volume.real S = 1 / (8 * (N : ℝ)) := by
    have hvol : volume S = ENNReal.ofReal (1 / (8 * (N : ℝ))) := by
      rw [Real.volume_Icc_pi]
      simp only [Pi.zero_apply, sub_zero]
      rw [Finset.prod_eq_single i0]
      · simp [u]
      · intro i _ hi
        simp [u, hi]
      · intro hi0
        exact (hi0 (Finset.mem_univ i0)).elim
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
  have hpt : ∀ t ∈ S, ((N : ℝ) / 2) ^ r ≤ ‖trigPoly A (fun _ ↦ (1 : ℂ)) t‖ ^ r := by
    intro t ht
    have ht0 : 0 ≤ t i0 ∧ t i0 ≤ 1 / (8 * (N : ℝ)) := by
      simpa [u] using And.intro (ht.1 i0) (ht.2 i0)
    have hre : (N : ℝ) / 2 ≤ (trigPoly A (fun _ ↦ (1 : ℂ)) t).re := by
      rw [trigPoly, Complex.re_sum, Finset.sum_image (fun x _ y _ hxy ↦ hvec_inj hxy)]
      have hterm : ∀ k : ℕ, ((1 : ℂ) * expTwoPiI (intRealDot (vec k) t)).re =
          Real.cos (2 * Real.pi * (k : ℝ) * t i0) := by
        intro k
        have hdot : intRealDot (vec k) t = (k : ℝ) * t i0 := by
          rw [intRealDot, Finset.sum_eq_single i0]
          · simp [vec]
          · intro i _ hi; simp [vec, hi]
          · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
        rw [one_mul, expTwoPiI, hdot]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) * t i0 : ℝ) =
            ((2 * Real.pi * (k : ℝ) * t i0 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re]
      simp_rw [hterm]
      calc
        (N : ℝ) / 2 = ∑ _k ∈ Finset.range N, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * (k : ℝ) * t i0) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hklt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.2 (Finset.mem_range.1 hk)
          have hnonneg : 0 ≤ 2 * Real.pi * (k : ℝ) * t i0 :=
            mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg k))
              ht0.1
          have hle : 2 * Real.pi * (k : ℝ) * t i0 ≤ Real.pi / 3 := by
            have h1 : (k : ℝ) * t i0 ≤ (N : ℝ) * (1 / (8 * (N : ℝ))) :=
              mul_le_mul hklt.le ht0.2 ht0.1 hNRpos.le
            have h2 : (N : ℝ) * (1 / (8 * (N : ℝ))) = 1 / 8 := by field_simp [hNRpos.ne']
            have h3 : 2 * Real.pi * (k : ℝ) * t i0 = 2 * Real.pi * ((k : ℝ) * t i0) := by ring
            rw [h3]
            nlinarith [Real.pi_pos]
          have hcos := Real.strictAntiOn_cos.antitoneOn
            ⟨hnonneg, hle.trans (by linarith [Real.pi_pos])⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
          rwa [Real.cos_pi_div_three] at hcos
    exact Real.rpow_le_rpow (by positivity) (hre.trans (Complex.re_le_norm _)) hr.le
  have hint_cube : IntegrableOn (fun t ↦ ‖trigPoly A (fun _ ↦ (1 : ℂ)) t‖ ^ r) (unitCube d) := by
    have hcont : Continuous fun t ↦ ‖trigPoly A (fun _ ↦ (1 : ℂ)) t‖ ^ r :=
      (continuous_trigPoly A _).norm.rpow_const fun _ ↦ Or.inr hr.le
    exact hcont.continuousOn.integrableOn_compact (isCompact_unitCube d)
  have hlower_int :
      (1 / (8 * (N : ℝ))) * ((N : ℝ) / 2) ^ r ≤
        ∫ t in unitCube d, ‖trigPoly A (fun _ ↦ (1 : ℂ)) t‖ ^ r := by
    calc
      (1 / (8 * (N : ℝ))) * ((N : ℝ) / 2) ^ r = ∫ _t in S, ((N : ℝ) / 2) ^ r := by
        rw [setIntegral_const, hS_vol, smul_eq_mul]
      _ ≤ ∫ t in S, ‖trigPoly A (fun _ ↦ (1 : ℂ)) t‖ ^ r :=
        setIntegral_mono_on (integrableOn_const (by
          rw [← lt_top_iff_ne_top]
          exact (measure_mono hS_sub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)))
          (hint_cube.mono_set hS_sub) measurableSet_Icc hpt
      _ ≤ ∫ t in unitCube d, ‖trigPoly A (fun _ ↦ (1 : ℂ)) t‖ ^ r :=
        setIntegral_mono_set hint_cube
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r) hS_sub.eventuallySubset
  rw [torusLpNorm]
  have h1 : ((1 / (8 * (N : ℝ))) * ((N : ℝ) / 2) ^ r) ^ (1 / r) =
      (1 / (8 * (N : ℝ))) ^ (1 / r) * ((N : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) r),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one]
  rw [← h1]
  exact Real.rpow_le_rpow (by positivity) hlower_int (one_div_nonneg.2 hr.le)

/-- For $d \ge 1$ and $r > 2$, the full integer lattice $\mathbb{Z}^d$ is not a $\Lambda(r)$ set.
Testing on the one-dimensional Dirichlet kernel along the first coordinate of length $N$ gives
$L^r$ norm $\gtrsim N^{1 - 1/r}$ while the $\ell^2$ norm is $N^{1/2}$. -/
theorem not_isLambdaSet_univ_of_two_lt {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 2 < r) :
    ¬ IsLambdaSet (Set.univ : Set (Fin d → ℤ)) r := by
  rintro ⟨C, _, hC⟩
  have hrpos : 0 < r := by linarith
  have hexp : 0 < (1 : ℝ) / 2 - 1 / r := by
    linarith [one_div_lt_one_div_of_lt (show (0 : ℝ) < 2 by norm_num) hr]
  let B : ℝ := max C 1 * (8 : ℝ) ^ (1 / r) * 2
  have hBpos : 0 < B := by
    have : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (B ^ (1 / ((1 : ℝ) / 2 - 1 / r)))
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    linarith [Real.rpow_nonneg hBpos.le (1 / ((1 : ℝ) / 2 - 1 / r))]
  have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  let i0 : Fin d := ⟨0, hd⟩
  let vec : ℕ → Fin d → ℤ := fun k i ↦ if i = i0 then (k : ℤ) else 0
  have hvec_inj : Function.Injective vec := fun k₁ k₂ h ↦ by
    have h0 := congr_fun h i0
    simp only [vec, ↓reduceIte] at h0
    exact Int.ofNat.inj h0
  let A : Finset (Fin d → ℤ) := (Finset.range N).image vec
  have hl2 : l2CoeffNorm A (fun _ ↦ (1 : ℂ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [l2CoeffNorm_eq_sqrt, Real.sqrt_eq_rpow]
    simp [A, Finset.card_image_of_injective _ hvec_inj]
  have hcomb : (1 / (8 * (N : ℝ))) ^ (1 / r) * ((N : ℝ) / 2) ≤
      max C 1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (1 / (8 * (N : ℝ))) ^ (1 / r) * ((N : ℝ) / 2)
        ≤ torusLpNorm d r (trigPoly A (fun _ ↦ (1 : ℂ))) :=
          dirichlet_torusLpNorm_lower hd hrpos hNpos
      _ ≤ C * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← hl2]
          exact hC A (Set.subset_univ _) (fun _ ↦ (1 : ℂ))
      _ ≤ max C 1 * (N : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hNRpos.le _)
  have hpow_le : (N : ℝ) ^ ((1 : ℝ) / 2 - 1 / r) ≤ B := by
    have hsplit : (1 / (8 * (N : ℝ))) ^ (1 / r) =
        ((8 : ℝ) ^ (1 / r))⁻¹ * ((N : ℝ) ^ (1 / r))⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hNRpos.le, mul_inv]
    have h8pos : 0 < (8 : ℝ) ^ (1 / r) := Real.rpow_pos_of_pos (by norm_num) _
    have hNrpos : 0 < (N : ℝ) ^ (1 / r) := Real.rpow_pos_of_pos hNRpos _
    have hNhalf : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNRpos _
    rw [hsplit] at hcomb
    have htmp := mul_le_mul_of_nonneg_left hcomb (mul_nonneg h8pos.le hNrpos.le)
    have hlhs : (8 : ℝ) ^ (1 / r) * (N : ℝ) ^ (1 / r) *
        (((8 : ℝ) ^ (1 / r))⁻¹ * ((N : ℝ) ^ (1 / r))⁻¹ * ((N : ℝ) / 2)) = (N : ℝ) / 2 := by
      field_simp [h8pos.ne', hNrpos.ne']
    rw [hlhs] at htmp
    have hN1 : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2 - 1 / r) *
        ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / r)) := by
      rw [← Real.rpow_add hNRpos, ← Real.rpow_add hNRpos]; ring_nf; rw [Real.rpow_one]
    have hmul2 : (N : ℝ) ^ ((1 : ℝ) / 2 - 1 / r) *
        ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / r)) ≤
        B * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / r)) := by
      rw [← hN1]
      dsimp only [B]
      linarith
    exact le_of_mul_le_mul_right hmul2 (mul_pos hNhalf hNrpos)
  have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hBpos.le _) hN hexp
  rw [← Real.rpow_mul hBpos.le, one_div_mul_cancel hexp.ne', Real.rpow_one] at hlt
  linarith

end LambdaPred

/-! ### Modulo-$p$ reduction, finite-field exponential sums, and Riemann-sum convergence -/

section FiniteFieldAndRiemann

/-- Coordinatewise reduction $\mathbb{Z}^d \to (\mathbb{Z}/p\mathbb{Z})^d$ modulo $p$. -/
def modCastVec {d : ℕ} (p : ℕ) (n : Fin d → ℤ) : Fin d → ZMod p :=
  fun i ↦ (n i : ZMod p)

lemma modCastVec_def {d : ℕ} (p : ℕ) (n : Fin d → ℤ) :
    modCastVec p n = fun i ↦ (n i : ZMod p) := by
  rfl

@[simp]
lemma modCastVec_apply {d : ℕ} (p : ℕ) (n : Fin d → ℤ) (i : Fin d) :
    modCastVec p n i = (n i : ZMod p) := by
  rfl

@[simp]
lemma modCastVec_zero {d : ℕ} (p : ℕ) :
    modCastVec p (0 : Fin d → ℤ) = 0 := by
  ext i
  simp

@[simp]
lemma modCastVec_add {d : ℕ} (p : ℕ) (m n : Fin d → ℤ) :
    modCastVec p (m + n) = modCastVec p m + modCastVec p n := by
  ext i
  simp

@[simp]
lemma modCastVec_neg {d : ℕ} (p : ℕ) (n : Fin d → ℤ) :
    modCastVec p (-n) = -modCastVec p n := by
  ext i
  simp

/-- An explicit positive threshold $M(A) \ge 1$ such that reduction modulo any integer $p \ge M(A)$
is injective on the finite set $A \subset \mathbb{Z}^d$. -/
def modCastThreshold {d : ℕ} (A : Finset (Fin d → ℤ)) : ℕ :=
  1 + A.sup fun n ↦ A.sup fun m ↦ Finset.univ.sup fun i : Fin d ↦ (n i - m i).natAbs

lemma modCastThreshold_def {d : ℕ} (A : Finset (Fin d → ℤ)) :
    modCastThreshold A =
      1 + A.sup fun n ↦ A.sup fun m ↦ Finset.univ.sup fun i : Fin d ↦ (n i - m i).natAbs := by
  rfl

lemma modCastThreshold_pos {d : ℕ} (A : Finset (Fin d → ℤ)) :
    0 < modCastThreshold A := by
  rw [modCastThreshold]
  omega

/-- Coordinatewise reduction modulo $p$ is injective on $A \subset \mathbb{Z}^d$ whenever
$p \ge \mathrm{modCastThreshold}(A)$. -/
theorem injOn_modCastVec_of_ge {d : ℕ} {A : Finset (Fin d → ℤ)} {p : ℕ}
    (hp : modCastThreshold A ≤ p) :
    Set.InjOn (modCastVec p) (A : Set (Fin d → ℤ)) := by
  intro n hn m hm hEq
  ext i
  have hcoord : (n i : ZMod p) = (m i : ZMod p) := congr_fun hEq i
  have hsub : ((n i - m i : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.2 hcoord
  have hdvdZ : (p : ℤ) ∣ n i - m i := (ZMod.intCast_zmod_eq_zero_iff_dvd (n i - m i) p).1 hsub
  have hdvdN : p ∣ (n i - m i).natAbs := Int.natCast_dvd.1 hdvdZ
  have hlt : (n i - m i).natAbs < p := by
    have h1 : (n i - m i).natAbs ≤
        Finset.univ.sup fun j : Fin d ↦ (n j - m j).natAbs :=
      Finset.le_sup (f := fun j : Fin d ↦ (n j - m j).natAbs) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun j : Fin d ↦ (n j - m j).natAbs) ≤
        A.sup fun m' ↦ Finset.univ.sup fun j : Fin d ↦ (n j - m' j).natAbs :=
      Finset.le_sup (f := fun m' ↦ Finset.univ.sup fun j : Fin d ↦ (n j - m' j).natAbs) hm
    have h3 : (A.sup fun m' ↦ Finset.univ.sup fun j : Fin d ↦ (n j - m' j).natAbs) ≤
        A.sup fun n' ↦ A.sup fun m' ↦ Finset.univ.sup fun j : Fin d ↦ (n' j - m' j).natAbs :=
      Finset.le_sup
        (f := fun n' ↦ A.sup fun m' ↦ Finset.univ.sup fun j : Fin d ↦ (n' j - m' j).natAbs) hn
    rw [modCastThreshold] at hp
    omega
  have hzero : (n i - m i).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN hlt
  exact sub_eq_zero.1 (Int.natAbs_eq_zero.1 hzero)

lemma eventually_injOn_modCastVec {d : ℕ} (A : Finset (Fin d → ℤ)) :
    ∀ᶠ p in Filter.atTop, Set.InjOn (modCastVec p) (A : Set (Fin d → ℤ)) :=
  Filter.eventually_atTop.2 ⟨modCastThreshold A, fun _ hp ↦ injOn_modCastVec_of_ge hp⟩

/-- The discrete normalized $L^r$ norm on the $p$-torsion grid of a trigonometric polynomial with
frequency support in $A \subset \mathbb{Z}^d$. -/
noncomputable def ffExpSumLpNorm {d : ℕ} (p : ℕ) (r : ℝ)
    (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) : ℝ :=
  ((p : ℝ) ^ (-(d : ℝ)) *
    ∑ x : Fin d → Fin p,
      ‖trigPoly A a (fun i ↦ ((x i : ℕ) : ℝ) / (p : ℝ))‖ ^ r) ^ (1 / r)

lemma ffExpSumLpNorm_def {d : ℕ} (p : ℕ) (r : ℝ)
    (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    ffExpSumLpNorm p r A a =
      ((p : ℝ) ^ (-(d : ℝ)) *
        ∑ x : Fin d → Fin p,
          ‖trigPoly A a (fun i ↦ ((x i : ℕ) : ℝ) / (p : ℝ))‖ ^ r) ^ (1 / r) := by
  rfl

lemma ffExpSumLpNorm_nonneg {d : ℕ} (p : ℕ) (r : ℝ)
    (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    0 ≤ ffExpSumLpNorm p r A a :=
  Real.rpow_nonneg
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r))
    (1 / r)

lemma ffExpSumLpNorm_rpow {d : ℕ} (p : ℕ) {r : ℝ} (hr : 0 < r)
    (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    (ffExpSumLpNorm p r A a) ^ r =
      (p : ℝ) ^ (-(d : ℝ)) *
        ∑ x : Fin d → Fin p,
          ‖trigPoly A a (fun i ↦ ((x i : ℕ) : ℝ) / (p : ℝ))‖ ^ r := by
  rw [ffExpSumLpNorm, ← Real.rpow_mul
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)),
    one_div_mul_cancel hr.ne', Real.rpow_one]

/-- Identification of the discrete torus Riemann sum `ffExpSumLpNorm` with the finite-field
exponential sum over $(\mathbb{Z}/p\mathbb{Z})^d$ using `ZMod.stdAddChar`. -/
theorem ffExpSumLpNorm_eq_stdAddChar {d p : ℕ} [NeZero p] (r : ℝ)
    (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    ffExpSumLpNorm p r A a =
      ((p : ℝ) ^ (-(d : ℝ)) *
        ∑ y : Fin d → ZMod p,
          ‖∑ ξ ∈ A, a ξ * ZMod.stdAddChar (N := p) (∑ i : Fin d, y i * (ξ i : ZMod p))‖ ^ r) ^
        (1 / r) := by
  rw [ffExpSumLpNorm]
  congr 2
  let e : (Fin d → Fin p) ≃ (Fin d → ZMod p) :=
    Equiv.piCongrRight fun _ ↦ (ZMod.finEquiv p).toEquiv
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have hval : ∀ i : Fin d, e x i = ((x i : ℕ) : ZMod p) := by
    intro i
    change ZMod.finEquiv p (x i) = ((x i : ℕ) : ZMod p)
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      let y : ZMod (m + 1) := x i
      exact (ZMod.natCast_zmod_val y).symm
  congr 2
  rw [trigPoly]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [expTwoPiI_intRealDot_div_natCast]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hval i]

/-- The surface-normalized finite-field Fourier extension operator
$p^{-(d-1)} \sum_{y \in V} f(y) K(x, y)$ associated with $V \subseteq (\mathbb{Z}/p\mathbb{Z})^d$
and kernel $K$. -/
noncomputable def ffNormalizedExtension {d : ℕ} (p : ℕ)
    (V : Finset (Fin d → ZMod p))
    (K : (Fin d → ZMod p) → (Fin d → ZMod p) → ℂ)
    (f : (Fin d → ZMod p) → ℂ) (x : Fin d → ZMod p) : ℂ :=
  (p : ℂ) ^ (-((d - 1 : ℕ) : ℤ)) * ∑ y ∈ V, f y * K x y

lemma ffNormalizedExtension_def {d : ℕ} (p : ℕ)
    (V : Finset (Fin d → ZMod p))
    (K : (Fin d → ZMod p) → (Fin d → ZMod p) → ℂ)
    (f : (Fin d → ZMod p) → ℂ) (x : Fin d → ZMod p) :
    ffNormalizedExtension p V K f x =
      (p : ℂ) ^ (-((d - 1 : ℕ) : ℤ)) * ∑ y ∈ V, f y * K x y := by
  rfl

/-- The surface-normalized finite-field $L^2$ norm
$(p^{-(d-1)} \sum_{y \in V} \|f(y)\|^2)^{1/2}$ on $V \subseteq (\mathbb{Z}/p\mathbb{Z})^d$. -/
noncomputable def ffNormalizedL2Norm {d : ℕ} (p : ℕ)
    (V : Finset (Fin d → ZMod p)) (f : (Fin d → ZMod p) → ℂ) : ℝ :=
  ((p : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * ∑ y ∈ V, ‖f y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

lemma ffNormalizedL2Norm_def {d : ℕ} (p : ℕ)
    (V : Finset (Fin d → ZMod p)) (f : (Fin d → ZMod p) → ℂ) :
    ffNormalizedL2Norm p V f =
      ((p : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * ∑ y ∈ V, ‖f y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rfl

lemma ffNormalizedL2Norm_nonneg {d : ℕ} (p : ℕ)
    (V : Finset (Fin d → ZMod p)) (f : (Fin d → ZMod p) → ℂ) :
    0 ≤ ffNormalizedL2Norm p V f :=
  Real.rpow_nonneg
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    _

private noncomputable def gridSubcube {d p : ℕ} (x : Fin d → Fin p) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico (((x i : ℕ) : ℝ) / (p : ℝ)) ((((x i : ℕ) : ℝ) + 1) / (p : ℝ))

private lemma gridSubcube_subset_unitCube {d p : ℕ} (hp : 0 < p) (x : Fin d → Fin p) :
    gridSubcube x ⊆ unitCube d := by
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  intro t ht
  rw [mem_unitCube_iff]
  intro i
  have hi := ht i (Set.mem_univ i)
  have hxlt : ((x i : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (x i).isLt
  exact ⟨le_trans (by positivity) hi.1, hi.2.le.trans ((div_le_one hppos).2 hxlt)⟩

private lemma gridSubcube_pairwise_disjoint {d p : ℕ} (hp : 0 < p) :
    Pairwise (Function.onFun Disjoint (@gridSubcube d p)) := by
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  intro x y hxy
  rw [Function.onFun, Set.disjoint_left]
  intro t htx hty
  apply hxy
  ext i
  by_contra hne
  have hxi := htx i (Set.mem_univ i)
  have hyi := hty i (Set.mem_univ i)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc : ((x i : ℕ) : ℝ) + 1 ≤ ((y i : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have := div_le_div_of_nonneg_right hsucc hppos.le
    linarith [hxi.2, hyi.1]
  · have hsucc : ((y i : ℕ) : ℝ) + 1 ≤ ((x i : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    have := div_le_div_of_nonneg_right hsucc hppos.le
    linarith [hyi.2, hxi.1]

private lemma biUnion_gridSubcube {d p : ℕ} (hp : 0 < p) :
    (⋃ x ∈ (Finset.univ : Finset (Fin d → Fin p)), gridSubcube x) = openUnitCube d := by
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  ext t
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, mem_openUnitCube_iff]
  constructor
  · rintro ⟨x, hx⟩ i
    have hi := hx i (Set.mem_univ i)
    have hxlt : ((x i : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (x i).isLt
    exact ⟨le_trans (by positivity) hi.1, hi.2.trans_le ((div_le_one hppos).2 hxlt)⟩
  · intro ht
    have hfloor_lt : ∀ i : Fin d, ⌊t i * (p : ℝ)⌋₊ < p :=
      fun i ↦ (Nat.floor_lt (mul_nonneg (ht i).1 hppos.le)).2 (by nlinarith [(ht i).2])
    refine ⟨fun i ↦ ⟨⌊t i * (p : ℝ)⌋₊, hfloor_lt i⟩, fun i _ ↦ ⟨?_, ?_⟩⟩
    · exact (div_le_iff₀ hppos).2 (Nat.floor_le (mul_nonneg (ht i).1 hppos.le))
    · exact (lt_div_iff₀ hppos).2 (Nat.lt_floor_add_one (t i * (p : ℝ)))

private lemma volume_real_gridSubcube {d p : ℕ} (hp : 0 < p) (x : Fin d → Fin p) :
    volume.real (gridSubcube x) = (p : ℝ) ^ (-(d : ℝ)) := by
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hle : (fun i : Fin d ↦ ((x i : ℕ) : ℝ) / (p : ℝ)) ≤
      (fun i : Fin d ↦ (((x i : ℕ) : ℝ) + 1) / (p : ℝ)) :=
    fun _ ↦ div_le_div_of_nonneg_right (by linarith) hppos.le
  rw [gridSubcube, Measure.real, Real.volume_pi_Ico_toReal hle]
  have hsub : ∀ i : Fin d,
      (((x i : ℕ) : ℝ) + 1) / (p : ℝ) - ((x i : ℕ) : ℝ) / (p : ℝ) = (p : ℝ)⁻¹ := by
    intro i
    field_simp [hppos.ne']
    ring
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.rpow_neg hppos.le, Real.rpow_natCast, inv_pow]

/-- Multi-dimensional Riemann-sum convergence on the unit cube $[0, 1]^d$: for every continuous
function $g \colon \mathbb{R}^d \to \mathbb{R}$, the uniform $p$-grid averages
$p^{-d} \sum_{x \in \{0, \dots, p-1\}^d} g(x / p)$ converge to $\int_{[0, 1]^d} g(t)\,\mathrm{d}t$
as $p \to \infty$. -/
theorem tendsto_riemannSum_unitCube {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (p : ℝ) ^ (-(d : ℝ)) *
          ∑ x : Fin d → Fin p, g (fun i ↦ ((x i : ℕ) : ℝ) / (p : ℝ)))
      Filter.atTop
      (nhds (∫ t in unitCube d, g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := (isCompact_unitCube d).uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨P, hP⟩ := exists_nat_gt (1 / δ)
  refine ⟨max P 1, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := Nat.succ_le_iff.1 ((le_max_right P 1).trans hp)
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp0
  have hinv_lt : 1 / (p : ℝ) < δ := by
    have h1 : 1 / δ < (p : ℝ) := hP.trans_le (Nat.cast_le.2 ((le_max_left P 1).trans hp))
    exact (div_lt_iff₀ hppos).2 (by linarith [(div_lt_iff₀ hδpos).1 h1])
  let pt : (Fin d → Fin p) → (Fin d → ℝ) := fun x i ↦ ((x i : ℕ) : ℝ) / (p : ℝ)
  have hpt_mem : ∀ x : Fin d → Fin p, pt x ∈ unitCube d := fun x ↦
    mem_unitCube_iff.2 fun i ↦
      ⟨by positivity, (div_le_one hppos).2 (by exact_mod_cast (x i).isLt.le)⟩
  have hQ_meas : ∀ x : Fin d → Fin p, MeasurableSet (gridSubcube x) :=
    fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hint_cube : IntegrableOn g (unitCube d) :=
    hg.continuousOn.integrableOn_compact (isCompact_unitCube d)
  have hint_Q : ∀ x : Fin d → Fin p, IntegrableOn g (gridSubcube x) :=
    fun x ↦ hint_cube.mono_set (gridSubcube_subset_unitCube hp0 x)
  have hQ_fin : ∀ x : Fin d → Fin p, volume (gridSubcube x) ≠ ⊤ := fun x ↦ by
    rw [← lt_top_iff_ne_top]
    exact (measure_mono (gridSubcube_subset_unitCube hp0 x)).trans_lt
      (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
  have hint_split :
      ∫ t in unitCube d, g t = ∑ x : Fin d → Fin p, ∫ t in gridSubcube x, g t := by
    rw [← setIntegral_openUnitCube_eq_unitCube, ← biUnion_gridSubcube hp0]
    exact integral_biUnion_finset Finset.univ (fun x _ ↦ hQ_meas x)
      (fun x _ y _ hxy ↦ gridSubcube_pairwise_disjoint hp0 hxy) (fun x _ ↦ hint_Q x)
  have hsum_split :
      (p : ℝ) ^ (-(d : ℝ)) * ∑ x : Fin d → Fin p, g (pt x) =
        ∑ x : Fin d → Fin p, ∫ _t in gridSubcube x, g (pt x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [setIntegral_const, volume_real_gridSubcube hp0 x, smul_eq_mul]
  rw [Real.dist_eq, hsum_split, hint_split, ← Finset.sum_sub_distrib]
  have hterm : ∀ x : Fin d → Fin p,
      |(∫ _t in gridSubcube x, g (pt x)) - ∫ t in gridSubcube x, g t| ≤
        (ε / 2) * (p : ℝ) ^ (-(d : ℝ)) := by
    intro x
    rw [← integral_sub (integrableOn_const (hQ_fin x)) (hint_Q x)]
    calc
      |∫ t in gridSubcube x, (g (pt x) - g t)|
        ≤ ∫ t in gridSubcube x, |g (pt x) - g t| := abs_integral_le_integral_abs
      _ ≤ ∫ _t in gridSubcube x, (ε / 2) := by
          refine setIntegral_mono_on ((integrableOn_const (hQ_fin x)).sub (hint_Q x)).abs
            (integrableOn_const (hQ_fin x)) (hQ_meas x) fun t ht ↦ ?_
          have hdist : dist (pt x) t < δ := by
            rw [dist_pi_lt_iff hδpos]
            intro i
            have hi := ht i (Set.mem_univ i)
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hi.1), neg_sub]
            have hstep :
                (((x i : ℕ) : ℝ) + 1) / (p : ℝ) - ((x i : ℕ) : ℝ) / (p : ℝ) = 1 / (p : ℝ) := by
              field_simp [hppos.ne']; ring
            linarith [hi.2]
          exact (hδ (pt x) (hpt_mem x) t (gridSubcube_subset_unitCube hp0 x ht) hdist).le
      _ = (ε / 2) * (p : ℝ) ^ (-(d : ℝ)) := by
          rw [setIntegral_const, volume_real_gridSubcube hp0 x, smul_eq_mul, mul_comm]
  calc
    |∑ x : Fin d → Fin p, ((∫ _t in gridSubcube x, g (pt x)) - ∫ t in gridSubcube x, g t)|
      ≤ ∑ x : Fin d → Fin p,
          |(∫ _t in gridSubcube x, g (pt x)) - ∫ t in gridSubcube x, g t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Fin d → Fin p, (ε / 2) * (p : ℝ) ^ (-(d : ℝ)) :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Real.rpow_neg hppos.le,
          Real.rpow_natCast]
        have hne : ((p : ℝ) ^ d) ≠ 0 := pow_ne_zero d hppos.ne'
        field_simp [hne]
    _ < ε := half_lt_self hε

/-- Convergence of the $r$-th powers of the discrete $p$-grid exponential-sum norms to the torus
integral $\int_{[0, 1]^d} \|\sum_{n \in A} a_n e(\langle n, t \rangle)\|^r\,\mathrm{d}t$. -/
theorem tendsto_ffExpSumLpNorm_rpow_atTop {d : ℕ} {r : ℝ} (hr : 0 < r)
    (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    Filter.Tendsto
      (fun p : ℕ ↦ (ffExpSumLpNorm p r A a) ^ r)
      Filter.atTop
      (nhds (∫ t in unitCube d, ‖trigPoly A a t‖ ^ r)) := by
  have hcont : Continuous fun t : Fin d → ℝ ↦ ‖trigPoly A a t‖ ^ r :=
    (continuous_trigPoly A a).norm.rpow_const fun _ ↦ Or.inr hr.le
  simpa only [ffExpSumLpNorm_rpow _ hr] using
    tendsto_riemannSum_unitCube (fun t ↦ ‖trigPoly A a t‖ ^ r) hcont

/-- Convergence of the discrete $p$-grid $L^r$ norms `ffExpSumLpNorm p r A a` to the continuous
torus $L^r$ norm `torusLpNorm d r (trigPoly A a)` as $p \to \infty$. -/
theorem tendsto_ffExpSumLpNorm_atTop {d : ℕ} {r : ℝ} (hr : 0 < r)
    (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    Filter.Tendsto
      (fun p : ℕ ↦ ffExpSumLpNorm p r A a)
      Filter.atTop
      (nhds (torusLpNorm d r (trigPoly A a))) := by
  have hrpow := (tendsto_ffExpSumLpNorm_rpow_atTop hr A a).rpow_const
    (p := 1 / r) (Or.inr (one_div_nonneg.2 hr.le))
  have heq : (fun p : ℕ ↦ ((ffExpSumLpNorm p r A a) ^ r) ^ (1 / r)) =
      fun p : ℕ ↦ ffExpSumLpNorm p r A a := by
    ext p
    rw [← Real.rpow_mul (ffExpSumLpNorm_nonneg p r A a), mul_one_div_cancel hr.ne', Real.rpow_one]
  simpa only [heq, torusLpNorm] using hrpow

/-- Transference of frequent finite-field $L^r$ exponential-sum bounds to the continuous torus
$L^r$ norm of a trigonometric polynomial. -/
theorem torusLpNorm_trigPoly_le_of_frequently_ffExpSumLpNorm_le {d : ℕ} {r B : ℝ}
    {A : Finset (Fin d → ℤ)} {a : (Fin d → ℤ) → ℂ} (hr : 0 < r)
    (hfreq : ∃ᶠ p in Filter.atTop, ffExpSumLpNorm p r A a ≤ B) :
    torusLpNorm d r (trigPoly A a) ≤ B :=
  isClosed_Iic.mem_of_frequently_of_tendsto hfreq (tendsto_ffExpSumLpNorm_atTop hr A a)

/-- Set-level finite-field-to-torus $\Lambda(r)$ transference: if every finite $A \subseteq \Gamma$
and coefficient sequence $a$ satisfies the discrete $L^r$ bound frequently as $p \to \infty$ with
a uniform constant $C \ge 0$, then $\Gamma$ is a $\Lambda(r)$ set with constant $C$. -/
theorem isLambdaSetWithConst_of_frequently_ffExpSumLpNorm_le {d : ℕ}
    {Γ : Set (Fin d → ℤ)} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hfreq : ∀ (A : Finset (Fin d → ℤ)), (A : Set (Fin d → ℤ)) ⊆ Γ →
      ∀ a : (Fin d → ℤ) → ℂ,
        ∃ᶠ p in Filter.atTop, ffExpSumLpNorm p r A a ≤ C * l2CoeffNorm A a) :
    IsLambdaSetWithConst Γ r C :=
  ⟨hC, fun A hA a ↦ torusLpNorm_trigPoly_le_of_frequently_ffExpSumLpNorm_le hr (hfreq A hA a)⟩

end FiniteFieldAndRiemann

/-! ### Lattice surfaces and the critical scaling exponent -/

section LatticeSurfaces

/-- The three-dimensional integer paraboloid
$\{(n_0, n_1, n_2) \in \mathbb{Z}^3 : n_2 = n_0^2 + n_1^2\}$. -/
def integerParaboloid : Set (Fin 3 → ℤ) :=
  {ξ | ξ 2 = ξ 0 ^ 2 + ξ 1 ^ 2}

lemma integerParaboloid_def :
    integerParaboloid = {ξ : Fin 3 → ℤ | ξ 2 = ξ 0 ^ 2 + ξ 1 ^ 2} := by
  rfl

@[simp]
lemma mem_integerParaboloid_iff {ξ : Fin 3 → ℤ} :
    ξ ∈ integerParaboloid ↔ ξ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 :=
  Iff.rfl

lemma zero_mem_integerParaboloid : (0 : Fin 3 → ℤ) ∈ integerParaboloid := by
  simp

lemma integerParaboloid_nonempty : integerParaboloid.Nonempty :=
  ⟨0, zero_mem_integerParaboloid⟩

lemma modCastVec_mem_paraboloid {p : ℕ} {ξ : Fin 3 → ℤ} (hξ : ξ ∈ integerParaboloid) :
    modCastVec p ξ 2 = (modCastVec p ξ 0) ^ 2 + (modCastVec p ξ 1) ^ 2 := by
  simp only [modCastVec_apply]
  have h : (ξ 2 : ZMod p) = ((ξ 0 ^ 2 + ξ 1 ^ 2 : ℤ) : ZMod p) := congrArg (Int.cast) hξ
  simpa using h

/-- The three-dimensional integer lattice sphere of squared radius $R \in \mathbb{Z}$,
$S_R = \{n \in \mathbb{Z}^3 : n_0^2 + n_1^2 + n_2^2 = R\}$. -/
def latticeSphere (R : ℤ) : Set (Fin 3 → ℤ) :=
  {n | n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = R}

lemma latticeSphere_def (R : ℤ) :
    latticeSphere R = {n : Fin 3 → ℤ | n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = R} := by
  rfl

@[simp]
lemma mem_latticeSphere_iff {R : ℤ} {n : Fin 3 → ℤ} :
    n ∈ latticeSphere R ↔ n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = R :=
  Iff.rfl

lemma latticeSphere_zero : latticeSphere 0 = {(0 : Fin 3 → ℤ)} := by
  ext n
  simp only [mem_latticeSphere_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    have h0 : 0 ≤ n 0 ^ 2 := sq_nonneg (n 0)
    have h1 : 0 ≤ n 1 ^ 2 := sq_nonneg (n 1)
    have h2 : 0 ≤ n 2 ^ 2 := sq_nonneg (n 2)
    have hn0 : n 0 = 0 := sq_eq_zero_iff.1 (by linarith)
    have hn1 : n 1 = 0 := sq_eq_zero_iff.1 (by linarith)
    have hn2 : n 2 = 0 := sq_eq_zero_iff.1 (by linarith)
    ext i
    fin_cases i <;> simp [hn0, hn1, hn2]
  · rintro rfl
    simp

lemma latticeSphere_eq_empty_of_neg {R : ℤ} (hR : R < 0) : latticeSphere R = ∅ := by
  ext n
  simp only [mem_latticeSphere_iff, Set.mem_empty_iff_false, iff_false]
  have h0 : 0 ≤ n 0 ^ 2 := sq_nonneg (n 0)
  have h1 : 0 ≤ n 1 ^ 2 := sq_nonneg (n 1)
  have h2 : 0 ≤ n 2 ^ 2 := sq_nonneg (n 2)
  linarith

lemma modCastVec_mem_sphere {p : ℕ} {R : ℤ} {n : Fin 3 → ℤ} (hn : n ∈ latticeSphere R) :
    (modCastVec p n 0) ^ 2 + (modCastVec p n 1) ^ 2 + (modCastVec p n 2) ^ 2 = (R : ZMod p) := by
  simp only [modCastVec_apply]
  have h : ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 : ℤ) : ZMod p) = (R : ZMod p) := congrArg Int.cast hn
  simpa using h

lemma isLambdaSetWithConst_latticeSphere_zero {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C) :
    IsLambdaSetWithConst (latticeSphere 0) r C := by
  rw [latticeSphere_zero]
  exact isLambdaSetWithConst_singleton_zero hr hC

/-- The scaling loss exponent $(d - 1)/2 - d/r$ governing the power of $p$ that remains when
transferring a normalized $L^2(V, d\sigma) \to L^r(\mathbb{F}_p^d)$ extension estimate on a
hypersurface of size $\sim p^{d-1}$ to an unnormalized discrete $L^r$ exponential-sum estimate. -/
noncomputable def paraboloidLossExponent (d : ℕ) (r : ℝ) : ℝ :=
  ((d : ℝ) - 1) / 2 - (d : ℝ) / r

lemma paraboloidLossExponent_def (d : ℕ) (r : ℝ) :
    paraboloidLossExponent d r = ((d : ℝ) - 1) / 2 - (d : ℝ) / r := by
  rfl

lemma paraboloidLossExponent_eq_zero_iff {d : ℕ} {r : ℝ} (hd : 1 < d) (hr : r ≠ 0) :
    paraboloidLossExponent d r = 0 ↔ r = 2 * (d : ℝ) / ((d : ℝ) - 1) := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [paraboloidLossExponent]
  constructor
  · intro h
    have h1 : ((d : ℝ) - 1) / 2 = (d : ℝ) / r := sub_eq_zero.1 h
    field_simp [hr, hd1] at h1 ⊢
    linarith
  · intro h
    rw [h]
    field_simp [hd1]
    ring

@[simp]
lemma paraboloidLossExponent_three : paraboloidLossExponent 3 3 = 0 := by
  norm_num [paraboloidLossExponent]

lemma paraboloidLossExponent_nonpos_iff {d : ℕ} {r : ℝ} (hd : 1 < d) (hr : 0 < r) :
    paraboloidLossExponent d r ≤ 0 ↔ r ≤ 2 * (d : ℝ) / ((d : ℝ) - 1) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [paraboloidLossExponent, sub_nonpos, div_le_div_iff₀ two_pos hr, le_div_iff₀ hd1]
  constructor <;> intro h <;> linarith

/-- Scaling bridge from a surface-normalized finite-field $L^2 \to L^r$ extension estimate on
$V \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ to the discrete torus norm `ffExpSumLpNorm`: when
reduction modulo $p$ maps $A$ injectively into $V$ and $d \ge 1$, the resulting factor of $p$ is
precisely $p^{\mathrm{paraboloidLossExponent}(d, r)} = p^{(d-1)/2 - d/r}$. -/
theorem ffExpSumLpNorm_le_of_ffNormalizedExtension_le {d p : ℕ} [NeZero p]
    {r C : ℝ} {A : Finset (Fin d → ℤ)} {V : Finset (Fin d → ZMod p)}
    {a : (Fin d → ℤ) → ℂ} {f : (Fin d → ZMod p) → ℂ}
    (hd : 1 ≤ d) (hr : 0 < r)
    (hinj : Set.InjOn (modCastVec p) (A : Set (Fin d → ℤ)))
    (himg : ∀ ξ ∈ A, modCastVec p ξ ∈ V)
    (hf_on : ∀ ξ ∈ A, f (modCastVec p ξ) = a ξ)
    (hf_off : ∀ y ∈ V, (∀ ξ ∈ A, modCastVec p ξ ≠ y) → f y = 0)
    (hest :
      (∑ x : Fin d → ZMod p,
        ‖ffNormalizedExtension p V
            (fun u v ↦ ZMod.stdAddChar (N := p) (∑ i : Fin d, u i * v i)) f x‖ ^ r) ^
          (1 / r) ≤
        C * ffNormalizedL2Norm p V f) :
    ffExpSumLpNorm p r A a ≤
      C * (p : ℝ) ^ paraboloidLossExponent d r * l2CoeffNorm A a := by
  classical
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hdcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  let K : (Fin d → ZMod p) → (Fin d → ZMod p) → ℂ :=
    fun u v ↦ ZMod.stdAddChar (N := p) (∑ i : Fin d, u i * v i)
  have hsub : A.image (modCastVec p) ⊆ V := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨ξ, hξ, rfl⟩
    exact himg ξ hξ
  have hsum_V : ∀ x : Fin d → ZMod p,
      ∑ y ∈ V, f y * K x y =
        ∑ ξ ∈ A, a ξ * ZMod.stdAddChar (N := p) (∑ i : Fin d, x i * (ξ i : ZMod p)) := by
    intro x
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun ξ₁ hξ₁ ξ₂ hξ₂ hEq ↦ hinj hξ₁ hξ₂ hEq)]
      exact Finset.sum_congr rfl fun ξ hξ ↦ by rw [hf_on ξ hξ]; rfl
    · intro y hy hyA
      rw [hf_off y hy fun ξ hξ hEq ↦ hyA (Finset.mem_image.2 ⟨ξ, hξ, hEq⟩), zero_mul]
  have hl2_V : ∑ y ∈ V, ‖f y‖ ^ (2 : ℝ) = ∑ ξ ∈ A, ‖a ξ‖ ^ (2 : ℝ) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun ξ₁ hξ₁ ξ₂ hξ₂ hEq ↦ hinj hξ₁ hξ₂ hEq)]
      exact Finset.sum_congr rfl fun ξ hξ ↦ by rw [hf_on ξ hξ]
    · intro y hy hyA
      rw [hf_off y hy fun ξ hξ hEq ↦ hyA (Finset.mem_image.2 ⟨ξ, hξ, hEq⟩),
        norm_zero, Real.zero_rpow two_ne_zero]
  have hL2_id :
      ffNormalizedL2Norm p V f = (p : ℝ) ^ (-(((d : ℝ) - 1) / 2)) * l2CoeffNorm A a := by
    rw [ffNormalizedL2Norm, hl2_V,
      Real.mul_rpow (Real.rpow_nonneg hppos.le _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul hppos.le, l2CoeffNorm, hdcast]
    congr 2
    ring
  have hnorm_ext : ∀ x : Fin d → ZMod p,
      ‖∑ ξ ∈ A, a ξ * ZMod.stdAddChar (N := p) (∑ i : Fin d, x i * (ξ i : ZMod p))‖ =
        (p : ℝ) ^ ((d : ℝ) - 1) * ‖ffNormalizedExtension p V K f x‖ := by
    intro x
    rw [ffNormalizedExtension, hsum_V x, norm_mul]
    have hpow : ‖(p : ℂ) ^ (-((d - 1 : ℕ) : ℤ))‖ = (p : ℝ) ^ (-((d : ℝ) - 1)) := by
      rw [norm_zpow, Complex.norm_natCast, Real.rpow_neg hppos.le, ← hdcast,
        Real.rpow_natCast, zpow_neg, zpow_natCast]
    rw [hpow, ← mul_assoc, ← Real.rpow_add hppos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hLHS :
      ffExpSumLpNorm p r A a =
        (p : ℝ) ^ (((d : ℝ) - 1) - (d : ℝ) / r) *
          (∑ x : Fin d → ZMod p, ‖ffNormalizedExtension p V K f x‖ ^ r) ^ (1 / r) := by
    rw [ffExpSumLpNorm_eq_stdAddChar]
    have hsum_eq :
        ∑ y : Fin d → ZMod p,
          ‖∑ ξ ∈ A, a ξ * ZMod.stdAddChar (N := p) (∑ i : Fin d, y i * (ξ i : ZMod p))‖ ^ r =
          (p : ℝ) ^ (((d : ℝ) - 1) * r) *
            ∑ x : Fin d → ZMod p, ‖ffNormalizedExtension p V K f x‖ ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hnorm_ext x, Real.mul_rpow (Real.rpow_nonneg hppos.le _) (norm_nonneg _),
        ← Real.rpow_mul hppos.le]
    rw [hsum_eq, ← mul_assoc, ← Real.rpow_add hppos,
      Real.mul_rpow (Real.rpow_nonneg hppos.le _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r),
      ← Real.rpow_mul hppos.le]
    congr 2
    field_simp [hr.ne']
    ring
  rw [hLHS]
  calc
    (p : ℝ) ^ (((d : ℝ) - 1) - (d : ℝ) / r) *
        (∑ x : Fin d → ZMod p, ‖ffNormalizedExtension p V K f x‖ ^ r) ^ (1 / r)
      ≤ (p : ℝ) ^ (((d : ℝ) - 1) - (d : ℝ) / r) * (C * ffNormalizedL2Norm p V f) :=
        mul_le_mul_of_nonneg_left hest (Real.rpow_nonneg hppos.le _)
    _ = C * ((p : ℝ) ^ (((d : ℝ) - 1) - (d : ℝ) / r) *
          (p : ℝ) ^ (-(((d : ℝ) - 1) / 2))) * l2CoeffNorm A a := by
        rw [hL2_id]
        ring
    _ = C * (p : ℝ) ^ paraboloidLossExponent d r * l2CoeffNorm A a := by
        rw [← Real.rpow_add hppos, paraboloidLossExponent]
        congr 3
        ring

end LatticeSurfaces

end PaperLib.LambdaSet
