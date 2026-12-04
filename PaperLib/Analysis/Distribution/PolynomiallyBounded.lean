module

public import PaperLib.Data.Fin.MonomialCalculus
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Polynomially Bounded Continuous Functions and Whittaker Schwartz Spaces

This module develops two fundamental function spaces on $\mathbb{R}^n$ valued in an arbitrary
normed space:

1. **Continuous polynomially bounded functions** (`Function.IsPolyBounded`,
   `Function.polyBoundedSet`): continuous maps $\varphi : \mathbb{R}^n \to E$ whose pointwise norm
   is dominated by a multivariate polynomial in $(|x_1|, \dots, |x_n|)$. We establish equivalent
   characterizations via nonnegative-coefficient monomial sums, total $\ell^1$-norm powers
   $(1 + \sum_i |x_i|)^d$, coordinatewise product weights $\prod_i (1 + |x_i|)^d$, and sup-norm
   powers $(1 + \|x\|_\infty)^d$, together with closure under linear combinations, ring
   multiplication, norm taking, coordinate permutations, negation, spatial reflection, unitary
   plane-wave modulation, and multivariate polynomial evaluation, as well as the non-membership
   witness $x \mapsto e^{x_0}$ on $\mathbb{R}^1$.
2. **Euclidean norm and Whittaker weights** (`Function.euclideanNorm`,
   `Function.whittakerWeight`): the standard $\ell^2$-norm on $\mathbb{R}^n$ with its comparison
   inequalities against the sup-norm, and the exponential simple-root weight
   $\exp(\sum_{j=0}^{n-2} m_j (x_j - x_{j+1}) / 2)$ used in Wallach's Whittaker Schwartz space.
3. **Wallach's Whittaker Schwartz space** (`Function.IsWhittakerSchwartz`,
   `Function.whittakerSchwartzSet`): smooth functions $\psi : \mathbb{R}^n \to E$ whose
   multi-index coordinate partial derivatives $\partial^k \psi$ decay faster than any combination
   of Whittaker weights and polynomial weights $(1 + |x|_2)^d$. We prove equivalence with the
   sup-norm weight $(1 + \|x\|_\infty)^d$, vector-space closure (over $\mathbb{R}$ and any
   commuting normed field such as $\mathbb{C}$), invariance under coordinate and multi-index
   partial differentiation, inclusion into `Function.IsPolyBounded`, containment of all compactly
   supported smooth functions $C_c^\infty(\mathbb{R}^n, E)$, and existence of a concrete nonzero
   element in every dimension $n \in \mathbb{N}$.

All results are proved under standard Lean axioms.

## Main declarations

- `Function.IsPolyBounded`, `Function.polyBoundedSet`,
  `Function.IsPolyBounded.exists_nonneg_monomial_bound`,
  `Function.isPolyBounded_iff_exists_sum_pow`, `Function.isPolyBounded_iff_exists_prod_pow`,
  `Function.isPolyBounded_iff_exists_norm_pow`.
- `Function.isPolyBounded_zero`, `Function.isPolyBounded_const`,
  `Function.isPolyBounded_of_bounded`, `Function.IsPolyBounded.add`,
  `Function.IsPolyBounded.neg`, `Function.IsPolyBounded.sub`, `Function.IsPolyBounded.smul`,
  `Function.IsPolyBounded.mul`, `Function.IsPolyBounded.norm`,
  `Function.IsPolyBounded.ofReal_norm`, `Function.IsPolyBounded.comp_perm`,
  `Function.IsPolyBounded.comp_neg`, `Function.IsPolyBounded.spatialReflect`,
  `Function.IsPolyBounded.mul_exp_I_linear`, `Function.isPolyBounded_mvPolynomial`,
  `Function.isPolyBounded_mvPolynomial_complex`, `Function.IsPolyBounded.of_le_norm`,
  `Function.not_isPolyBounded_exp`.
- `Function.euclideanNorm`, `Function.piNorm_le_euclideanNorm`,
  `Function.euclideanNorm_le_sqrt_mul_piNorm`, `Function.whittakerWeight`.
- `Function.IsWhittakerSchwartz`, `Function.whittakerSchwartzSet`,
  `Function.isWhittakerSchwartz_iff_piNorm`, `Function.isWhittakerSchwartz_zero`,
  `Function.IsWhittakerSchwartz.add`, `Function.IsWhittakerSchwartz.neg`,
  `Function.IsWhittakerSchwartz.sub`, `Function.IsWhittakerSchwartz.smul`,
  `Function.IsWhittakerSchwartz.comp_clm`, `Function.IsWhittakerSchwartz.coordDeriv`,
  `Function.IsWhittakerSchwartz.iteratedCoordDeriv`,
  `Function.IsWhittakerSchwartz.isPolyBounded`,
  `Function.isWhittakerSchwartz_of_hasCompactSupport`,
  `Function.exists_nonzero_isWhittakerSchwartz`.
-/

public section

open Finset
open scoped ContDiff

namespace Function

section PolyBounded

/-- A function $\varphi : \mathbb{R}^n \to E$ is polynomially bounded if it is continuous and its
norm is dominated everywhere by a multivariate real polynomial in $(|x_1|, \dots, |x_n|)$. -/
def IsPolyBounded {n : ℕ} {E : Type*} [NormedAddCommGroup E] (φ : (Fin n → ℝ) → E) : Prop :=
  Continuous φ ∧
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, ‖φ x‖ ≤ MvPolynomial.eval (fun i ↦ |x i|) P

/-- The set of all continuous polynomially bounded functions from $\mathbb{R}^n$ to $E$. -/
def polyBoundedSet (n : ℕ) (E : Type*) [NormedAddCommGroup E] : Set ((Fin n → ℝ) → E) :=
  {φ | IsPolyBounded φ}

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Defining equivalence for `Function.IsPolyBounded`. -/
theorem isPolyBounded_def (φ : (Fin n → ℝ) → E) :
    IsPolyBounded φ ↔
      Continuous φ ∧
        ∃ P : MvPolynomial (Fin n) ℝ,
          ∀ x : Fin n → ℝ, ‖φ x‖ ≤ MvPolynomial.eval (fun i ↦ |x i|) P :=
  Iff.rfl

/-- Defining formula for `Function.polyBoundedSet`. -/
theorem polyBoundedSet_def : polyBoundedSet n E = {φ | IsPolyBounded φ} := by rfl

/-- Membership characterization for `Function.polyBoundedSet`. -/
@[simp, grind =] theorem mem_polyBoundedSet_iff (φ : (Fin n → ℝ) → E) :
    φ ∈ polyBoundedSet n E ↔ IsPolyBounded φ :=
  Iff.rfl

/-- A polynomially bounded function is continuous. -/
theorem IsPolyBounded.continuous {φ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ) : Continuous φ :=
  hφ.1

/-- Extract the dominating multivariate polynomial from `Function.IsPolyBounded`. -/
theorem IsPolyBounded.exists_mvPolynomial_bound {φ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, ‖φ x‖ ≤ MvPolynomial.eval (fun i ↦ |x i|) P :=
  hφ.2

/-- Every polynomially bounded function admits a finite monomial-sum upper bound with nonnegative
coefficients. -/
theorem IsPolyBounded.exists_nonneg_monomial_bound {φ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ) :
    ∃ (s : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → ℝ),
      (∀ m ∈ s, 0 ≤ c m) ∧
        ∀ x : Fin n → ℝ, ‖φ x‖ ≤ ∑ m ∈ s, c m * ∏ i : Fin n, |x i| ^ (m i) := by
  rcases hφ.exists_mvPolynomial_bound with ⟨P, hP⟩
  refine ⟨P.support, fun m ↦ |P.coeff m|, fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
  refine (hP x).trans ?_
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_le_sum fun m _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.prod_nonneg fun i _ ↦ by positivity)

/-- Equivalence of `Function.IsPolyBounded` with a power bound in $1 + \sum_i |x_i|$. -/
theorem isPolyBounded_iff_exists_sum_pow (φ : (Fin n → ℝ) → E) :
    IsPolyBounded φ ↔
      Continuous φ ∧
        ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x : Fin n → ℝ, ‖φ x‖ ≤ C * (1 + ∑ i : Fin n, |x i|) ^ d := by
  constructor
  · intro hφ
    refine ⟨hφ.continuous, ?_⟩
    rcases hφ.exists_nonneg_monomial_bound with ⟨s, c, hc, hbound⟩
    let d : ℕ := s.sup fun m ↦ ∑ i : Fin n, m i
    refine ⟨∑ m ∈ s, c m, d, Finset.sum_nonneg hc, fun x ↦ ?_⟩
    refine (hbound x).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hbase : 1 ≤ 1 + ∑ i : Fin n, |x i| := by
      have hsum : 0 ≤ ∑ i : Fin n, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hprod : ∏ i : Fin n, |x i| ^ (m i) ≤ (1 + ∑ i : Fin n, |x i|) ^ d := by
      calc ∏ i : Fin n, |x i| ^ (m i)
          ≤ ∏ i : Fin n, (1 + ∑ j : Fin n, |x j|) ^ (m i) := by
            gcongr with i _
            have hi : |x i| ≤ ∑ j : Fin n, |x j| :=
              Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
            linarith
        _ = (1 + ∑ j : Fin n, |x j|) ^ (∑ i : Fin n, m i) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ (1 + ∑ j : Fin n, |x j|) ^ d :=
            pow_le_pow_right₀ hbase (Finset.le_sup (f := fun m ↦ ∑ i : Fin n, m i) hm)
    exact mul_le_mul_of_nonneg_left hprod (hc m hm)
  · rintro ⟨hcont, C, d, _, hC⟩
    refine ⟨hcont, MvPolynomial.C C * (1 + ∑ i : Fin n, MvPolynomial.X i) ^ d, fun x ↦ ?_⟩
    simpa [map_mul, map_pow, map_add, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X] using hC x

/-- Equivalence of `Function.IsPolyBounded` with a coordinatewise product bound
$C \prod_i (1 + |x_i|)^d$. -/
theorem isPolyBounded_iff_exists_prod_pow (φ : (Fin n → ℝ) → E) :
    IsPolyBounded φ ↔
      Continuous φ ∧
        ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x : Fin n → ℝ, ‖φ x‖ ≤ C * ∏ i : Fin n, (1 + |x i|) ^ d := by
  constructor
  · intro hφ
    refine ⟨hφ.continuous, ?_⟩
    rcases hφ.exists_nonneg_monomial_bound with ⟨s, c, hc, hbound⟩
    let d : ℕ := s.sup fun m ↦ ∑ i : Fin n, m i
    refine ⟨∑ m ∈ s, c m, d, Finset.sum_nonneg hc, fun x ↦ ?_⟩
    refine (hbound x).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hprod : ∏ i : Fin n, |x i| ^ (m i) ≤ ∏ i : Fin n, (1 + |x i|) ^ d := by
      gcongr with i _
      have hmi : m i ≤ d :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun m ↦ ∑ j : Fin n, m j) hm)
      calc |x i| ^ (m i)
          ≤ (1 + |x i|) ^ (m i) := by gcongr; linarith
        _ ≤ (1 + |x i|) ^ d := pow_le_pow_right₀ (by linarith [abs_nonneg (x i)]) hmi
    exact mul_le_mul_of_nonneg_left hprod (hc m hm)
  · rintro ⟨hcont, C, d, _, hC⟩
    refine ⟨hcont, MvPolynomial.C C * ∏ i : Fin n, (1 + MvPolynomial.X i) ^ d, fun x ↦ ?_⟩
    simpa [map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X] using hC x

/-- Equivalence of `Function.IsPolyBounded` with a sup-norm bound $C (1 + \|x\|_\infty)^d$. -/
theorem isPolyBounded_iff_exists_norm_pow (φ : (Fin n → ℝ) → E) :
    IsPolyBounded φ ↔
      Continuous φ ∧
        ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x : Fin n → ℝ, ‖φ x‖ ≤ C * (1 + ‖x‖) ^ d := by
  rw [isPolyBounded_iff_exists_sum_pow]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨C, d, hC, hbound⟩
    refine ⟨C * (1 + (n : ℝ)) ^ d, d, by positivity, fun x ↦ ?_⟩
    refine (hbound x).trans ?_
    have hsum : 1 + ∑ i : Fin n, |x i| ≤ (1 + (n : ℝ)) * (1 + ‖x‖) := by
      have hle : ∑ i : Fin n, |x i| ≤ (n : ℝ) * ‖x‖ := by
        calc ∑ i : Fin n, |x i|
            ≤ ∑ _i : Fin n, ‖x‖ :=
              Finset.sum_le_sum fun i _ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
          _ = (n : ℝ) * ‖x‖ := by simp
      have hnx : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hx : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    have hpow : (1 + ∑ i : Fin n, |x i|) ^ d ≤ (1 + (n : ℝ)) ^ d * (1 + ‖x‖) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hsum d
    calc C * (1 + ∑ i : Fin n, |x i|) ^ d
        ≤ C * ((1 + (n : ℝ)) ^ d * (1 + ‖x‖) ^ d) := mul_le_mul_of_nonneg_left hpow hC
      _ = C * (1 + (n : ℝ)) ^ d * (1 + ‖x‖) ^ d := by ring
  · rintro ⟨C, d, hC, hbound⟩
    refine ⟨C, d, hC, fun x ↦ (hbound x).trans ?_⟩
    have hnx : ‖x‖ ≤ ∑ i : Fin n, |x i| := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun i ↦ ?_
      simpa [Real.norm_eq_abs] using
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
    gcongr

/-- Every bounded continuous function on $\mathbb{R}^n$ is polynomially bounded. -/
theorem isPolyBounded_of_bounded {φ : (Fin n → ℝ) → E} (hcont : Continuous φ)
    (hC : ∃ C : ℝ, ∀ x : Fin n → ℝ, ‖φ x‖ ≤ C) : IsPolyBounded φ := by
  rcases hC with ⟨C, hC⟩
  exact ⟨hcont, MvPolynomial.C C, fun x ↦ by simpa [MvPolynomial.eval_C] using hC x⟩

/-- Every constant function on $\mathbb{R}^n$ is polynomially bounded. -/
theorem isPolyBounded_const (c : E) : IsPolyBounded (fun _ : Fin n → ℝ ↦ c) :=
  isPolyBounded_of_bounded continuous_const ⟨‖c‖, fun _ ↦ le_rfl⟩

/-- The zero function on $\mathbb{R}^n$ is polynomially bounded. -/
theorem isPolyBounded_zero : IsPolyBounded (0 : (Fin n → ℝ) → E) :=
  isPolyBounded_const (0 : E)

/-- Domination by a polynomially bounded function preserves `Function.IsPolyBounded`. -/
theorem IsPolyBounded.of_le_norm {F : Type*} [NormedAddCommGroup F] {φ : (Fin n → ℝ) → E}
    {ψ : (Fin n → ℝ) → F} (hφ : IsPolyBounded φ) (hcont : Continuous ψ)
    (hle : ∀ x : Fin n → ℝ, ‖ψ x‖ ≤ ‖φ x‖) : IsPolyBounded ψ := by
  rcases hφ.exists_mvPolynomial_bound with ⟨P, hP⟩
  exact ⟨hcont, P, fun x ↦ (hle x).trans (hP x)⟩

/-- The pointwise norm of a polynomially bounded function is polynomially bounded. -/
theorem IsPolyBounded.norm {φ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ) :
    IsPolyBounded (fun x ↦ ‖φ x‖) :=
  hφ.of_le_norm hφ.continuous.norm fun x ↦ by simp

/-- The complex-coerced pointwise norm of a polynomially bounded function is polynomially
bounded. -/
theorem IsPolyBounded.ofReal_norm {φ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ) :
    IsPolyBounded (fun x ↦ (‖φ x‖ : ℂ)) :=
  hφ.of_le_norm (Complex.continuous_ofReal.comp hφ.continuous.norm) fun x ↦ by simp

/-- The sum of two polynomially bounded functions is polynomially bounded. -/
theorem IsPolyBounded.add {φ ψ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ) (hψ : IsPolyBounded ψ) :
    IsPolyBounded (φ + ψ) := by
  rcases hφ.exists_mvPolynomial_bound with ⟨P, hP⟩
  rcases hψ.exists_mvPolynomial_bound with ⟨Q, hQ⟩
  refine ⟨hφ.continuous.add hψ.continuous, P + Q, fun x ↦ ?_⟩
  rw [map_add]
  exact (norm_add_le (φ x) (ψ x)).trans (add_le_add (hP x) (hQ x))

/-- The negation of a polynomially bounded function is polynomially bounded. -/
theorem IsPolyBounded.neg {φ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ) : IsPolyBounded (-φ) :=
  hφ.of_le_norm hφ.continuous.neg fun x ↦ by simp

/-- The difference of two polynomially bounded functions is polynomially bounded. -/
theorem IsPolyBounded.sub {φ ψ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ) (hψ : IsPolyBounded ψ) :
    IsPolyBounded (φ - ψ) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

/-- Scalar multiples of polynomially bounded functions are polynomially bounded. -/
theorem IsPolyBounded.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] {φ : (Fin n → ℝ) → E}
    (c : 𝕜) (hφ : IsPolyBounded φ) : IsPolyBounded (c • φ) := by
  rcases (isPolyBounded_iff_exists_norm_pow φ).mp hφ with ⟨hcont, C, d, hC, hbound⟩
  refine (isPolyBounded_iff_exists_norm_pow (c • φ)).mpr
    ⟨hcont.const_smul c, ‖c‖ * C, d, by positivity, fun x ↦ ?_⟩
  calc ‖(c • φ) x‖ = ‖c‖ * ‖φ x‖ := norm_smul c (φ x)
    _ ≤ ‖c‖ * (C * (1 + ‖x‖) ^ d) := mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg c)
    _ = ‖c‖ * C * (1 + ‖x‖) ^ d := by ring

/-- Pointwise products of polynomially bounded ring-valued functions are polynomially bounded. -/
theorem IsPolyBounded.mul {R : Type*} [NormedRing R] {φ ψ : (Fin n → ℝ) → R}
    (hφ : IsPolyBounded φ) (hψ : IsPolyBounded ψ) : IsPolyBounded (φ * ψ) := by
  rcases (isPolyBounded_iff_exists_norm_pow φ).mp hφ with ⟨hcφ, C₁, d₁, hC₁, hb₁⟩
  rcases (isPolyBounded_iff_exists_norm_pow ψ).mp hψ with ⟨hcψ, C₂, d₂, hC₂, hb₂⟩
  refine (isPolyBounded_iff_exists_norm_pow (φ * ψ)).mpr
    ⟨hcφ.mul hcψ, C₁ * C₂, d₁ + d₂, by positivity, fun x ↦ ?_⟩
  calc ‖(φ * ψ) x‖ ≤ ‖φ x‖ * ‖ψ x‖ := norm_mul_le (φ x) (ψ x)
    _ ≤ (C₁ * (1 + ‖x‖) ^ d₁) * (C₂ * (1 + ‖x‖) ^ d₂) :=
        mul_le_mul (hb₁ x) (hb₂ x) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * (1 + ‖x‖) ^ (d₁ + d₂) := by rw [pow_add]; ring

/-- Precomposition with a coordinate permutation preserves `Function.IsPolyBounded`. -/
theorem IsPolyBounded.comp_perm {φ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ)
    (σ : Equiv.Perm (Fin n)) : IsPolyBounded (fun x ↦ φ (fun i ↦ x (σ i))) := by
  rcases (isPolyBounded_iff_exists_norm_pow φ).mp hφ with ⟨hcont, C, d, hC, hbound⟩
  have hperm_cont : Continuous (fun x : Fin n → ℝ ↦ fun i ↦ x (σ i)) :=
    continuous_pi fun i ↦ continuous_apply (σ i)
  refine (isPolyBounded_iff_exists_norm_pow _).mpr ⟨hcont.comp hperm_cont, C, d, hC, fun x ↦ ?_⟩
  refine (hbound (fun i ↦ x (σ i))).trans ?_
  have hnorm : ‖(fun i ↦ x (σ i))‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ norm_le_pi_norm x (σ i)
  gcongr

/-- Precomposition with coordinate negation $x \mapsto -x$ preserves `Function.IsPolyBounded`. -/
theorem IsPolyBounded.comp_neg {φ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ) :
    IsPolyBounded (fun x ↦ φ (-x)) := by
  rcases (isPolyBounded_iff_exists_norm_pow φ).mp hφ with ⟨hcont, C, d, hC, hbound⟩
  refine (isPolyBounded_iff_exists_norm_pow _).mpr ⟨hcont.comp continuous_neg, C, d, hC, fun x ↦ ?_⟩
  simpa [norm_neg] using hbound (-x)

/-- Precomposition with spatial reflection $x \mapsto (-x_{n-1-i})_i$ preserves
`Function.IsPolyBounded`. -/
theorem IsPolyBounded.spatialReflect {φ : (Fin n → ℝ) → E} (hφ : IsPolyBounded φ) :
    IsPolyBounded (fun x ↦ φ (fun i ↦ -x i.rev)) := by
  simpa using (hφ.comp_perm Fin.revPerm).comp_neg

/-- Multiplication by a unitary plane wave $x \mapsto e^{i \sum_j c_j x_j}$ preserves
`Function.IsPolyBounded`. -/
theorem IsPolyBounded.mul_exp_I_linear {φ : (Fin n → ℝ) → ℂ} (hφ : IsPolyBounded φ)
    (c : Fin n → ℝ) :
    IsPolyBounded (fun x ↦ Complex.exp (Complex.I * ∑ i : Fin n, (c i : ℂ) * (x i : ℂ)) * φ x) := by
  have hexp_cont : Continuous (fun x : Fin n → ℝ ↦
      Complex.exp (Complex.I * ∑ i : Fin n, (c i : ℂ) * (x i : ℂ))) := by
    fun_prop
  refine hφ.of_le_norm (hexp_cont.mul hφ.continuous) fun x ↦ ?_
  have hsum : Complex.I * ∑ i : Fin n, (c i : ℂ) * (x i : ℂ) =
      ((∑ i : Fin n, c i * x i : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, hsum, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Every multivariate real polynomial defines a polynomially bounded function on $\mathbb{R}^n$. -/
theorem isPolyBounded_mvPolynomial (P : MvPolynomial (Fin n) ℝ) :
    IsPolyBounded (fun x : Fin n → ℝ ↦ MvPolynomial.eval x P) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval x P) := by
    simp_rw [MvPolynomial.eval_eq']
    fun_prop
  refine ⟨hcont, ∑ m ∈ P.support, MvPolynomial.monomial m |P.coeff m|, fun x ↦ ?_⟩
  dsimp only
  rw [map_sum, MvPolynomial.eval_eq']
  calc ‖∑ m ∈ P.support, P.coeff m * ∏ i : Fin n, x i ^ (m i)‖
      ≤ ∑ m ∈ P.support, ‖P.coeff m * ∏ i : Fin n, x i ^ (m i)‖ := norm_sum_le _ _
    _ = ∑ m ∈ P.support, |P.coeff m| * ∏ i : Fin n, |x i| ^ (m i) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [Real.norm_eq_abs]
    _ = ∑ m ∈ P.support,
          MvPolynomial.eval (fun i ↦ |x i|) (MvPolynomial.monomial m |P.coeff m|) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
        intro _; simp

/-- Every multivariate complex polynomial evaluated on $\mathbb{R}^n$ is polynomially bounded. -/
theorem isPolyBounded_mvPolynomial_complex (P : MvPolynomial (Fin n) ℂ) :
    IsPolyBounded (fun x : Fin n → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) P) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) P) := by
    simp_rw [MvPolynomial.eval_eq']
    fun_prop
  refine ⟨hcont, ∑ m ∈ P.support, MvPolynomial.monomial m ‖P.coeff m‖, fun x ↦ ?_⟩
  dsimp only
  rw [map_sum, MvPolynomial.eval_eq']
  calc ‖∑ m ∈ P.support, P.coeff m * ∏ i : Fin n, (x i : ℂ) ^ (m i)‖
      ≤ ∑ m ∈ P.support, ‖P.coeff m * ∏ i : Fin n, (x i : ℂ) ^ (m i)‖ := norm_sum_le _ _
    _ = ∑ m ∈ P.support, ‖P.coeff m‖ * ∏ i : Fin n, |x i| ^ (m i) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [Complex.norm_real, Real.norm_eq_abs]
    _ = ∑ m ∈ P.support,
          MvPolynomial.eval (fun i ↦ |x i|) (MvPolynomial.monomial m ‖P.coeff m‖) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
        intro _; simp

/-- The exponential function $x \mapsto e^{x_0}$ on $\mathbb{R}^1$ is not polynomially bounded. -/
theorem not_isPolyBounded_exp : ¬ IsPolyBounded (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) := by
  intro h
  rcases (isPolyBounded_iff_exists_norm_pow _).mp h with ⟨_, C, d, hC, hbound⟩
  let t : ℝ := max 1 (C * (2 : ℝ) ^ d * ((d + 1).factorial : ℝ) + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hnorm : ‖(fun _ : Fin 1 ↦ t)‖ = t := by
    have hle : ‖(fun _ : Fin 1 ↦ t)‖ ≤ t :=
      (pi_norm_le_iff_of_nonneg ht0).mpr fun _ ↦ by simp [Real.norm_eq_abs, abs_of_nonneg ht0]
    have hge : t ≤ ‖(fun _ : Fin 1 ↦ t)‖ := by
      have h0 := norm_le_pi_norm (fun _ : Fin 1 ↦ t) 0
      rw [Real.norm_eq_abs, abs_of_nonneg ht0] at h0
      exact h0
    exact le_antisymm hle hge
  have hexp : Real.exp t ≤ C * (2 * t) ^ d := by
    have hb := hbound (fun _ : Fin 1 ↦ t)
    rw [Real.norm_of_nonneg (Real.exp_pos t).le, hnorm] at hb
    refine hb.trans ?_
    gcongr
    linarith
  have hfac : t ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ C * (2 * t) ^ d :=
    (Real.pow_div_factorial_le_exp t ht0 (d + 1)).trans hexp
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmul : t ^ (d + 1) ≤ C * (2 * t) ^ d * ((d + 1).factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hfac
  have htd_pos : 0 < t ^ d := pow_pos htpos d
  have hle_t : t ≤ C * (2 : ℝ) ^ d * ((d + 1).factorial : ℝ) := by
    have hrew : t * t ^ d ≤ (C * (2 : ℝ) ^ d * ((d + 1).factorial : ℝ)) * t ^ d := by
      calc t * t ^ d = t ^ (d + 1) := by rw [pow_succ']
        _ ≤ C * (2 * t) ^ d * ((d + 1).factorial : ℝ) := hmul
        _ = (C * (2 : ℝ) ^ d * ((d + 1).factorial : ℝ)) * t ^ d := by rw [mul_pow]; ring
    exact le_of_mul_le_mul_right hrew htd_pos
  have hgt : C * (2 : ℝ) ^ d * ((d + 1).factorial : ℝ) + 1 ≤ t := le_max_right _ _
  linarith

end PolyBounded

section Weights

/-- The Euclidean $\ell^2$-norm on $\mathbb{R}^n$. -/
noncomputable def euclideanNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (x i) ^ 2)

/-- Defining formula for `Function.euclideanNorm`. -/
theorem euclideanNorm_def {n : ℕ} (x : Fin n → ℝ) :
    euclideanNorm x = Real.sqrt (∑ i : Fin n, (x i) ^ 2) := by rfl

/-- The Euclidean norm is nonnegative. -/
theorem euclideanNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _

/-- The Euclidean norm of the zero vector vanishes. -/
@[simp, grind =] theorem euclideanNorm_zero (n : ℕ) : euclideanNorm (0 : Fin n → ℝ) = 0 := by
  simp [euclideanNorm_def]

/-- The square of `Function.euclideanNorm` equals the sum of squared coordinates. -/
theorem euclideanNorm_sq {n : ℕ} (x : Fin n → ℝ) : euclideanNorm x ^ 2 = ∑ i : Fin n, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The sup-norm on $\mathbb{R}^n$ is bounded above by the Euclidean norm. -/
theorem piNorm_le_euclideanNorm {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ euclideanNorm x := by
  refine (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg x)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, euclideanNorm_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))

/-- The Euclidean norm on $\mathbb{R}^n$ is bounded above by $\sqrt{n} \|x\|_\infty$. -/
theorem euclideanNorm_le_sqrt_mul_piNorm {n : ℕ} (x : Fin n → ℝ) :
    euclideanNorm x ≤ Real.sqrt n * ‖x‖ := by
  rw [euclideanNorm_def, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, (x i) ^ 2
      ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        rw [← sq_abs (x i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = (n : ℝ) * ‖x‖ ^ 2 := by simp

/-- The Euclidean norm is continuous on $\mathbb{R}^n$. -/
theorem continuous_euclideanNorm (n : ℕ) : Continuous (euclideanNorm (n := n)) := by
  unfold euclideanNorm
  fun_prop

/-- The exponential simple-root weight
$\exp(\sum_{j=0}^{n-2} m_j (x_j - x_{j+1}) / 2)$ defining Wallach's Whittaker Schwartz seminorms
on $\mathbb{R}^n$. -/
noncomputable def whittakerWeight {n : ℕ} (m : Fin (n - 1) → ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (∑ j : Fin (n - 1), (m j : ℝ) * ((x ⟨j.1, by omega⟩ - x ⟨j.1 + 1, by omega⟩) / 2))

/-- Defining formula for `Function.whittakerWeight`. -/
theorem whittakerWeight_def {n : ℕ} (m : Fin (n - 1) → ℕ) (x : Fin n → ℝ) :
    whittakerWeight m x =
      Real.exp (∑ j : Fin (n - 1),
        (m j : ℝ) * ((x ⟨j.1, by omega⟩ - x ⟨j.1 + 1, by omega⟩) / 2)) := by rfl

/-- The Whittaker weight is strictly positive everywhere. -/
theorem whittakerWeight_pos {n : ℕ} (m : Fin (n - 1) → ℕ) (x : Fin n → ℝ) :
    0 < whittakerWeight m x :=
  Real.exp_pos _

/-- At exponent $m = 0$, the Whittaker weight is identically $1$. -/
@[simp, grind =] theorem whittakerWeight_zero {n : ℕ} (x : Fin n → ℝ) :
    whittakerWeight (0 : Fin (n - 1) → ℕ) x = 1 := by
  simp [whittakerWeight_def]

/-- For each multi-exponent $m$, the Whittaker weight is continuous on $\mathbb{R}^n$. -/
theorem continuous_whittakerWeight {n : ℕ} (m : Fin (n - 1) → ℕ) :
    Continuous (whittakerWeight m) := by
  unfold whittakerWeight
  fun_prop

end Weights

section WhittakerSchwartz

/-- Wallach's Whittaker Schwartz condition on $\mathbb{R}^n$: $\psi$ is smooth and every
multi-index coordinate partial derivative is uniformly bounded against all Whittaker weights
and polynomial weights $(1 + |x|_2)^d$. -/
def IsWhittakerSchwartz {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : (Fin n → ℝ) → E) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧
    ∀ (m : Fin (n - 1) → ℕ) (d : ℕ) (k : MultiIndex n),
      ∃ C : ℝ, ∀ x : Fin n → ℝ,
        whittakerWeight m x * (1 + euclideanNorm x) ^ d *
          ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖ ≤ C

/-- The set of all Whittaker Schwartz functions from $\mathbb{R}^n$ to $E$. -/
def whittakerSchwartzSet (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set ((Fin n → ℝ) → E) :=
  {ψ | IsWhittakerSchwartz ψ}

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Defining equivalence for `Function.IsWhittakerSchwartz`. -/
theorem isWhittakerSchwartz_def (ψ : (Fin n → ℝ) → E) :
    IsWhittakerSchwartz ψ ↔
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        ∀ (m : Fin (n - 1) → ℕ) (d : ℕ) (k : MultiIndex n),
          ∃ C : ℝ, ∀ x : Fin n → ℝ,
            whittakerWeight m x * (1 + euclideanNorm x) ^ d *
              ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖ ≤ C :=
  Iff.rfl

/-- Defining formula for `Function.whittakerSchwartzSet`. -/
theorem whittakerSchwartzSet_def :
    whittakerSchwartzSet n E = {ψ | IsWhittakerSchwartz ψ} := by rfl

/-- Membership characterization for `Function.whittakerSchwartzSet`. -/
@[simp, grind =] theorem mem_whittakerSchwartzSet_iff (ψ : (Fin n → ℝ) → E) :
    ψ ∈ whittakerSchwartzSet n E ↔ IsWhittakerSchwartz ψ :=
  Iff.rfl

/-- A Whittaker Schwartz function is smooth. -/
theorem IsWhittakerSchwartz.contDiff {ψ : (Fin n → ℝ) → E} (hψ : IsWhittakerSchwartz ψ) :
    ContDiff ℝ (⊤ : ℕ∞) ψ :=
  hψ.1

/-- Extract the uniform weighted seminorm bound from `Function.IsWhittakerSchwartz`. -/
theorem IsWhittakerSchwartz.bddAbove_weighted {ψ : (Fin n → ℝ) → E} (hψ : IsWhittakerSchwartz ψ)
    (m : Fin (n - 1) → ℕ) (d : ℕ) (k : MultiIndex n) :
    ∃ C : ℝ, ∀ x : Fin n → ℝ,
      whittakerWeight m x * (1 + euclideanNorm x) ^ d *
        ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖ ≤ C :=
  hψ.2 m d k

/-- Equivalence of `Function.IsWhittakerSchwartz` with sup-norm polynomial weights
$(1 + \|x\|_\infty)^d$. -/
theorem isWhittakerSchwartz_iff_piNorm (ψ : (Fin n → ℝ) → E) :
    IsWhittakerSchwartz ψ ↔
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        ∀ (m : Fin (n - 1) → ℕ) (d : ℕ) (k : MultiIndex n),
          ∃ C : ℝ, ∀ x : Fin n → ℝ,
            whittakerWeight m x * (1 + ‖x‖) ^ d *
              ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖ ≤ C := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h m d k
    rcases h m d k with ⟨C, hC⟩
    refine ⟨C, fun x ↦ ?_⟩
    have hle : 1 + ‖x‖ ≤ 1 + euclideanNorm x := by linarith [piNorm_le_euclideanNorm x]
    have hwt : 0 ≤ whittakerWeight m x := (whittakerWeight_pos m x).le
    have hpow : (1 + ‖x‖) ^ d ≤ (1 + euclideanNorm x) ^ d :=
      pow_le_pow_left₀ (by positivity) hle d
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hwt)
      (norm_nonneg _)).trans (hC x)
  · intro h m d k
    rcases h m d k with ⟨C, hC⟩
    let K : ℝ := (1 + Real.sqrt n) ^ d
    have hK : 0 ≤ K := by positivity
    refine ⟨K * max C 0, fun x ↦ ?_⟩
    have hle : 1 + euclideanNorm x ≤ (1 + Real.sqrt n) * (1 + ‖x‖) := by
      have he : euclideanNorm x ≤ Real.sqrt n * ‖x‖ := euclideanNorm_le_sqrt_mul_piNorm x
      have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
      have hx : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    have hpow : (1 + euclideanNorm x) ^ d ≤ K * (1 + ‖x‖) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity [euclideanNorm_nonneg x]) hle d
    have hwt : 0 ≤ whittakerWeight m x := (whittakerWeight_pos m x).le
    calc whittakerWeight m x * (1 + euclideanNorm x) ^ d *
          ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖
        ≤ whittakerWeight m x * (K * (1 + ‖x‖) ^ d) *
          ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hwt) (norm_nonneg _)
      _ = K * (whittakerWeight m x * (1 + ‖x‖) ^ d *
          ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖) := by ring
      _ ≤ K * max C 0 :=
          mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left C 0)) hK

private lemma contDiff_coordDeriv_top {f : (Fin n → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (MultiIndex.coordDeriv ℝ i f) := by
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hfun : MultiIndex.coordDeriv ℝ i f =
      (ContinuousLinearMap.apply ℝ E (Pi.single i (1 : ℝ))) ∘ fderiv ℝ f := by
    ext x
    simp [MultiIndex.coordDeriv_apply]
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ E (Pi.single i (1 : ℝ))).contDiff.comp hf'

private lemma contDiff_iterate_coordDeriv_top {f : (Fin n → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin n) (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) ((MultiIndex.coordDeriv ℝ i)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_coordDeriv_top ih i

private lemma contDiff_iteratedCoordDeriv_top {f : (Fin n → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : MultiIndex n) : ContDiff ℝ (⊤ : ℕ∞) (MultiIndex.iteratedCoordDeriv ℝ k f) := by
  rw [MultiIndex.iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin n),
      ContDiff ℝ (⊤ : ℕ∞) (l.foldr (fun i g ↦ (MultiIndex.coordDeriv ℝ i)^[k i] g) f) from this _
  intro l
  induction l with
  | nil => exact hf
  | cons i l ih =>
    rw [List.foldr_cons]
    exact contDiff_iterate_coordDeriv_top ih i (k i)

private lemma coordDeriv_add_of_contDiff {f g : (Fin n → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin n) :
    MultiIndex.coordDeriv ℝ i (f + g) =
      MultiIndex.coordDeriv ℝ i f + MultiIndex.coordDeriv ℝ i g := by
  ext x
  have hdf : DifferentiableAt ℝ f x := (hf.differentiable (by simp)) x
  have hdg : DifferentiableAt ℝ g x := (hg.differentiable (by simp)) x
  simp [MultiIndex.coordDeriv_apply, Pi.add_def, fderiv_fun_add hdf hdg]

private lemma iterate_coordDeriv_add_of_contDiff {f g : (Fin n → ℝ) → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin n) (m : ℕ) :
    (MultiIndex.coordDeriv ℝ i)^[m] (f + g) =
      (MultiIndex.coordDeriv ℝ i)^[m] f + (MultiIndex.coordDeriv ℝ i)^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, coordDeriv_add_of_contDiff (contDiff_iterate_coordDeriv_top hf i m)
        (contDiff_iterate_coordDeriv_top hg i m)]

private lemma iteratedCoordDeriv_add_of_contDiff {f g : (Fin n → ℝ) → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : MultiIndex n) :
    MultiIndex.iteratedCoordDeriv ℝ k (f + g) =
      MultiIndex.iteratedCoordDeriv ℝ k f + MultiIndex.iteratedCoordDeriv ℝ k g := by
  rw [MultiIndex.iteratedCoordDeriv_def, MultiIndex.iteratedCoordDeriv_def,
    MultiIndex.iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin n),
      l.foldr (fun i h ↦ (MultiIndex.coordDeriv ℝ i)^[k i] h) (f + g) =
        l.foldr (fun i h ↦ (MultiIndex.coordDeriv ℝ i)^[k i] h) f +
          l.foldr (fun i h ↦ (MultiIndex.coordDeriv ℝ i)^[k i] h) g ∧
      ContDiff ℝ (⊤ : ℕ∞) (l.foldr (fun i h ↦ (MultiIndex.coordDeriv ℝ i)^[k i] h) f) ∧
      ContDiff ℝ (⊤ : ℕ∞) (l.foldr (fun i h ↦ (MultiIndex.coordDeriv ℝ i)^[k i] h) g) from
    (this _).1
  intro l
  induction l with
  | nil => exact ⟨rfl, hf, hg⟩
  | cons i l ih =>
    rcases ih with ⟨heq, hcf, hcg⟩
    refine ⟨?_, contDiff_iterate_coordDeriv_top hcf i (k i),
      contDiff_iterate_coordDeriv_top hcg i (k i)⟩
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, heq,
      iterate_coordDeriv_add_of_contDiff hcf hcg i (k i)]

private lemma coordDeriv_comp_clm_of_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : (Fin n → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin n) :
    MultiIndex.coordDeriv ℝ i (L ∘ f) = L ∘ MultiIndex.coordDeriv ℝ i f := by
  ext x
  have hdf : DifferentiableAt ℝ f x := (hf.differentiable (by simp)) x
  have hcomp : fderiv ℝ (L ∘ f) x = L.comp (fderiv ℝ f x) :=
    (L.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
  simp [MultiIndex.coordDeriv_apply, hcomp]

private lemma iteratedCoordDeriv_comp_clm_of_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : (Fin n → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : MultiIndex n) :
    MultiIndex.iteratedCoordDeriv ℝ k (L ∘ f) = L ∘ MultiIndex.iteratedCoordDeriv ℝ k f := by
  have hiter : ∀ (i : Fin n) (m : ℕ) (g : (Fin n → ℝ) → E), ContDiff ℝ (⊤ : ℕ∞) g →
      (MultiIndex.coordDeriv ℝ i)^[m] (L ∘ g) = L ∘ (MultiIndex.coordDeriv ℝ i)^[m] g := by
    intro i m g hg
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        coordDeriv_comp_clm_of_contDiff L (contDiff_iterate_coordDeriv_top hg i m)]
  rw [MultiIndex.iteratedCoordDeriv_def, MultiIndex.iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin n),
      l.foldr (fun i h ↦ (MultiIndex.coordDeriv ℝ i)^[k i] h) (L ∘ f) =
        L ∘ l.foldr (fun i h ↦ (MultiIndex.coordDeriv ℝ i)^[k i] h) f ∧
      ContDiff ℝ (⊤ : ℕ∞) (l.foldr (fun i h ↦ (MultiIndex.coordDeriv ℝ i)^[k i] h) f) from
    (this _).1
  intro l
  induction l with
  | nil => exact ⟨rfl, hf⟩
  | cons i l ih =>
    rcases ih with ⟨heq, hcf⟩
    refine ⟨?_, contDiff_iterate_coordDeriv_top hcf i (k i)⟩
    rw [List.foldr_cons, List.foldr_cons, heq, hiter i (k i) _ hcf]

private lemma coordDeriv_comm_of_contDiff {f : (Fin n → ℝ) → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i j : Fin n) :
    MultiIndex.coordDeriv ℝ i (MultiIndex.coordDeriv ℝ j f) =
      MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i f) := by
  ext x
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have hsymm := ((hf2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq
    (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have h1 : MultiIndex.coordDeriv ℝ i (MultiIndex.coordDeriv ℝ j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
    have hev : HasFDerivAt (fun y ↦ fderiv ℝ f y (Pi.single j (1 : ℝ)))
        (ContinuousLinearMap.flip (fderiv ℝ (fderiv ℝ f) x) (Pi.single j (1 : ℝ))) x := by
      simpa using hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) x)
    simpa [MultiIndex.coordDeriv_def, MultiIndex.coordDeriv_apply] using
      congrArg (fun L ↦ L (Pi.single i (1 : ℝ))) hev.fderiv
  have h2 : MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) := by
    have hev : HasFDerivAt (fun y ↦ fderiv ℝ f y (Pi.single i (1 : ℝ)))
        (ContinuousLinearMap.flip (fderiv ℝ (fderiv ℝ f) x) (Pi.single i (1 : ℝ))) x := by
      simpa using hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) x)
    simpa [MultiIndex.coordDeriv_def, MultiIndex.coordDeriv_apply] using
      congrArg (fun L ↦ L (Pi.single j (1 : ℝ))) hev.fderiv
  rw [h1, h2, hsymm]

private lemma iterate_coordDeriv_comm_of_contDiff {f : (Fin n → ℝ) → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin n) (m : ℕ) :
    (MultiIndex.coordDeriv ℝ j)^[m] (MultiIndex.coordDeriv ℝ i f) =
      MultiIndex.coordDeriv ℝ i ((MultiIndex.coordDeriv ℝ j)^[m] f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      coordDeriv_comm_of_contDiff (contDiff_iterate_coordDeriv_top hf j m) j i]

private lemma iteratedCoordDeriv_coordDeriv_of_contDiff {f : (Fin n → ℝ) → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : MultiIndex n) (i : Fin n) :
    MultiIndex.iteratedCoordDeriv ℝ k (MultiIndex.coordDeriv ℝ i f) =
      MultiIndex.iteratedCoordDeriv ℝ (k + Pi.single i 1) f := by
  let k' : MultiIndex n := k + Pi.single i 1
  change MultiIndex.iteratedCoordDeriv ℝ k (MultiIndex.coordDeriv ℝ i f) =
    MultiIndex.iteratedCoordDeriv ℝ k' f
  rw [MultiIndex.iteratedCoordDeriv_def, MultiIndex.iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin n), l.Nodup →
      (i ∈ l →
        l.foldr (fun j h ↦ (MultiIndex.coordDeriv ℝ j)^[k j] h) (MultiIndex.coordDeriv ℝ i f) =
          l.foldr (fun j h ↦ (MultiIndex.coordDeriv ℝ j)^[k' j] h) f) ∧
      (i ∉ l →
        l.foldr (fun j h ↦ (MultiIndex.coordDeriv ℝ j)^[k j] h) (MultiIndex.coordDeriv ℝ i f) =
          MultiIndex.coordDeriv ℝ i (l.foldr (fun j h ↦ (MultiIndex.coordDeriv ℝ j)^[k j] h) f)) ∧
      (i ∉ l →
        l.foldr (fun j h ↦ (MultiIndex.coordDeriv ℝ j)^[k' j] h) f =
          l.foldr (fun j h ↦ (MultiIndex.coordDeriv ℝ j)^[k j] h) f) ∧
      ContDiff ℝ (⊤ : ℕ∞) (l.foldr (fun j h ↦ (MultiIndex.coordDeriv ℝ j)^[k j] h) f) from
    (this (List.finRange n) (List.nodup_finRange n)).1 (List.mem_finRange i)
  intro l hnd
  induction l with
  | nil => exact ⟨(fun h ↦ by cases h), fun _ ↦ rfl, fun _ ↦ rfl, hf⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rcases ih hnd.2 with ⟨hin, hnotin, heq, hcd⟩
    refine ⟨?_, ?_, ?_, contDiff_iterate_coordDeriv_top hcd a (k a)⟩
    · intro hmem
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [hnotin hnd.1, heq hnd.1]
        have hka : k' i = k i + 1 := by simp [k']
        rw [hka, Function.iterate_succ_apply]
      · have hne : a ≠ i := fun h ↦ hnd.1 (h ▸ hmem')
        have hka : k' a = k a := by simp [k', hne]
        rw [hka, hin hmem']
    · intro hmem
      have hnotl : i ∉ l := fun h ↦ hmem (List.mem_cons_of_mem a h)
      simp only [List.foldr_cons]
      rw [hnotin hnotl, iterate_coordDeriv_comm_of_contDiff hcd i a (k a)]
    · intro hmem
      have hne : a ≠ i := fun h ↦ hmem (by simp [h])
      have hnotl : i ∉ l := fun h ↦ hmem (List.mem_cons_of_mem a h)
      have hka : k' a = k a := by simp [k', hne]
      simp only [List.foldr_cons, hka, heq hnotl]

private lemma tsupport_coordDeriv_subset {f : (Fin n → ℝ) → E} (i : Fin n) :
    tsupport (MultiIndex.coordDeriv ℝ i f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  by_contra hnot
  have hzero : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ f x = 0 := by
    rw [hzero.fderiv_eq]
    simp
  exact hx (by simp [MultiIndex.coordDeriv_apply, hfd])

private lemma tsupport_iteratedCoordDeriv_subset {f : (Fin n → ℝ) → E} (k : MultiIndex n) :
    tsupport (MultiIndex.iteratedCoordDeriv ℝ k f) ⊆ tsupport f := by
  have hiter : ∀ (i : Fin n) (m : ℕ) (g : (Fin n → ℝ) → E),
      tsupport ((MultiIndex.coordDeriv ℝ i)^[m] g) ⊆ tsupport g := by
    intro i m g
    induction m with
    | zero => exact Set.Subset.rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (tsupport_coordDeriv_subset i).trans ih
  rw [MultiIndex.iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin n),
      tsupport (l.foldr (fun i g ↦ (MultiIndex.coordDeriv ℝ i)^[k i] g) f) ⊆ tsupport f from this _
  intro l
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i l ih =>
    rw [List.foldr_cons]
    exact (hiter i (k i) _).trans ih

/-- The zero function belongs to the Whittaker Schwartz space. -/
theorem isWhittakerSchwartz_zero : IsWhittakerSchwartz (0 : (Fin n → ℝ) → E) := by
  refine ⟨contDiff_const, fun m d k ↦ ⟨0, fun x ↦ ?_⟩⟩
  simp [MultiIndex.iteratedCoordDeriv_zero_fun]

/-- Postcomposition with a continuous $\mathbb{R}$-linear map preserves
`Function.IsWhittakerSchwartz`. -/
theorem IsWhittakerSchwartz.comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {ψ : (Fin n → ℝ) → E} (hψ : IsWhittakerSchwartz ψ) :
    IsWhittakerSchwartz (L ∘ ψ) := by
  refine ⟨L.contDiff.comp hψ.contDiff, fun m d k ↦ ?_⟩
  rcases hψ.bddAbove_weighted m d k with ⟨C, hC⟩
  refine ⟨‖L‖ * max C 0, fun x ↦ ?_⟩
  rw [iteratedCoordDeriv_comp_clm_of_contDiff L hψ.contDiff k, Function.comp_apply]
  have hwt : 0 ≤ whittakerWeight m x * (1 + euclideanNorm x) ^ d :=
    mul_nonneg (whittakerWeight_pos m x).le (by positivity [euclideanNorm_nonneg x])
  calc whittakerWeight m x * (1 + euclideanNorm x) ^ d *
        ‖L (MultiIndex.iteratedCoordDeriv ℝ k ψ x)‖
      ≤ whittakerWeight m x * (1 + euclideanNorm x) ^ d *
        (‖L‖ * ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm _) hwt
    _ = ‖L‖ * (whittakerWeight m x * (1 + euclideanNorm x) ^ d *
        ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖) := by ring
    _ ≤ ‖L‖ * max C 0 :=
        mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left C 0)) (norm_nonneg L)

/-- The sum of two Whittaker Schwartz functions is Whittaker Schwartz. -/
theorem IsWhittakerSchwartz.add {φ ψ : (Fin n → ℝ) → E} (hφ : IsWhittakerSchwartz φ)
    (hψ : IsWhittakerSchwartz ψ) : IsWhittakerSchwartz (φ + ψ) := by
  refine ⟨hφ.contDiff.add hψ.contDiff, fun m d k ↦ ?_⟩
  rcases hφ.bddAbove_weighted m d k with ⟨C₁, hC₁⟩
  rcases hψ.bddAbove_weighted m d k with ⟨C₂, hC₂⟩
  refine ⟨C₁ + C₂, fun x ↦ ?_⟩
  rw [iteratedCoordDeriv_add_of_contDiff hφ.contDiff hψ.contDiff k, Pi.add_apply]
  have hwt : 0 ≤ whittakerWeight m x * (1 + euclideanNorm x) ^ d :=
    mul_nonneg (whittakerWeight_pos m x).le (by positivity [euclideanNorm_nonneg x])
  calc whittakerWeight m x * (1 + euclideanNorm x) ^ d *
        ‖MultiIndex.iteratedCoordDeriv ℝ k φ x + MultiIndex.iteratedCoordDeriv ℝ k ψ x‖
      ≤ whittakerWeight m x * (1 + euclideanNorm x) ^ d *
        (‖MultiIndex.iteratedCoordDeriv ℝ k φ x‖ + ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hwt
    _ = whittakerWeight m x * (1 + euclideanNorm x) ^ d *
          ‖MultiIndex.iteratedCoordDeriv ℝ k φ x‖ +
        whittakerWeight m x * (1 + euclideanNorm x) ^ d *
          ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖ := by ring
    _ ≤ C₁ + C₂ := add_le_add (hC₁ x) (hC₂ x)

/-- Scalar multiplication by any normed field commuting with the $\mathbb{R}$-action (in
particular $\mathbb{R}$ or $\mathbb{C}$) preserves `Function.IsWhittakerSchwartz`. -/
theorem IsWhittakerSchwartz.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) {ψ : (Fin n → ℝ) → E} (hψ : IsWhittakerSchwartz ψ) :
    IsWhittakerSchwartz (c • ψ) := by
  let Llin : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ c • v
      map_add' := smul_add c
      map_smul' := fun r v ↦ by simp [smul_comm] }
  let L : E →L[ℝ] E := Llin.mkContinuous ‖c‖ fun v ↦ by simp [Llin, norm_smul]
  have hL : c • ψ = L ∘ ψ := funext fun _ ↦ rfl
  rw [hL]
  exact hψ.comp_clm L

/-- The negation of a Whittaker Schwartz function is Whittaker Schwartz. -/
theorem IsWhittakerSchwartz.neg {ψ : (Fin n → ℝ) → E} (hψ : IsWhittakerSchwartz ψ) :
    IsWhittakerSchwartz (-ψ) := by
  simpa using hψ.smul (-1 : ℝ)

/-- The difference of two Whittaker Schwartz functions is Whittaker Schwartz. -/
theorem IsWhittakerSchwartz.sub {φ ψ : (Fin n → ℝ) → E} (hφ : IsWhittakerSchwartz φ)
    (hψ : IsWhittakerSchwartz ψ) : IsWhittakerSchwartz (φ - ψ) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

/-- First-order coordinate partial differentiation preserves `Function.IsWhittakerSchwartz`. -/
theorem IsWhittakerSchwartz.coordDeriv {ψ : (Fin n → ℝ) → E} (hψ : IsWhittakerSchwartz ψ)
    (i : Fin n) : IsWhittakerSchwartz (MultiIndex.coordDeriv ℝ i ψ) := by
  refine ⟨contDiff_coordDeriv_top hψ.contDiff i, fun m d k ↦ ?_⟩
  rcases hψ.bddAbove_weighted m d (k + Pi.single i 1) with ⟨C, hC⟩
  refine ⟨C, fun x ↦ ?_⟩
  rw [iteratedCoordDeriv_coordDeriv_of_contDiff hψ.contDiff k i]
  exact hC x

/-- Multi-index coordinate partial differentiation preserves `Function.IsWhittakerSchwartz`. -/
theorem IsWhittakerSchwartz.iteratedCoordDeriv {ψ : (Fin n → ℝ) → E} (hψ : IsWhittakerSchwartz ψ)
    (k : MultiIndex n) : IsWhittakerSchwartz (MultiIndex.iteratedCoordDeriv ℝ k ψ) := by
  have hiter : ∀ (i : Fin n) (r : ℕ) (f : (Fin n → ℝ) → E),
      IsWhittakerSchwartz f → IsWhittakerSchwartz ((MultiIndex.coordDeriv ℝ i)^[r] f) := by
    intro i r f hf
    induction r with
    | zero => exact hf
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact ih.coordDeriv i
  rw [MultiIndex.iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin n),
      IsWhittakerSchwartz (l.foldr (fun i g ↦ (MultiIndex.coordDeriv ℝ i)^[k i] g) ψ) from this _
  intro l
  induction l with
  | nil => exact hψ
  | cons i l ih =>
    rw [List.foldr_cons]
    exact hiter i (k i) _ ih

/-- Every Whittaker Schwartz function is continuous and polynomially bounded (in fact bounded). -/
theorem IsWhittakerSchwartz.isPolyBounded {ψ : (Fin n → ℝ) → E} (hψ : IsWhittakerSchwartz ψ) :
    IsPolyBounded ψ := by
  rcases hψ.bddAbove_weighted 0 0 0 with ⟨C, hC⟩
  refine isPolyBounded_of_bounded hψ.contDiff.continuous ⟨C, fun x ↦ ?_⟩
  simpa [whittakerWeight_zero, MultiIndex.iteratedCoordDeriv_zero] using hC x

/-- Every compactly supported smooth function on $\mathbb{R}^n$ belongs to the Whittaker Schwartz
space. -/
theorem isWhittakerSchwartz_of_hasCompactSupport {ψ : (Fin n → ℝ) → E}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : HasCompactSupport ψ) : IsWhittakerSchwartz ψ := by
  refine ⟨hψ, fun m d k ↦ ?_⟩
  let g : (Fin n → ℝ) → ℝ := fun x ↦
    whittakerWeight m x * (1 + euclideanNorm x) ^ d *
      ‖MultiIndex.iteratedCoordDeriv ℝ k ψ x‖
  have hg_cont : Continuous g := by
    refine ((continuous_whittakerWeight m).mul
      ((continuous_const.add (continuous_euclideanNorm n)).pow d)).mul ?_
    exact (contDiff_iteratedCoordDeriv_top hψ k).continuous.norm
  rcases hsupp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn with ⟨C, hC⟩
  refine ⟨max C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · exact (le_abs_self (g x)).trans ((hC x hx).trans (le_max_left C 0))
  · have hnot : x ∉ tsupport (MultiIndex.iteratedCoordDeriv ℝ k ψ) :=
      fun h ↦ hx (tsupport_iteratedCoordDeriv_subset k h)
    have hzero : MultiIndex.iteratedCoordDeriv ℝ k ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport hnot
    simp [hzero]

/-- In every dimension $n \in \mathbb{N}$, there exists a nonzero Whittaker Schwartz function on
$\mathbb{R}^n$. -/
theorem exists_nonzero_isWhittakerSchwartz (n : ℕ) :
    ∃ ψ : (Fin n → ℝ) → ℝ, IsWhittakerSchwartz ψ ∧ ψ ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ψ : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i : Fin n, b (x i)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    suffices ∀ s : Finset (Fin n), ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ ↦ ∏ i ∈ s, b (x i)) from
      this Finset.univ
    intro s
    classical
    refine Finset.induction_on s (by simpa using contDiff_const) fun a s ha ih ↦ ?_
    simp_rw [Finset.prod_insert ha]
    exact (b.contDiff.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) a)).mul ih
  have hsupp : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin n ↦ isCompact_closedBall (0 : ℝ) 2) fun x hx ↦ ?_
    intro i _
    have hbi : x i ∈ Function.support b := fun h0 ↦
      hx (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    rw [b.support_eq] at hbi
    exact Metric.ball_subset_closedBall hbi
  have hne : ψ ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [ψ, hb0] at hval
  exact ⟨ψ, isWhittakerSchwartz_of_hasCompactSupport hcd hsupp, hne⟩

end WhittakerSchwartz

end Function
