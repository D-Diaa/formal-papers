module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.TaylorIdempotent
public import PaperLib.Combinatorics.Additive.AsymmetricBoundary

/-!
# Symmetric Idempotent Exponential Sums, Cosine Sums, and the Roth–Bedert Estimate

This module develops real-valued symmetric idempotent exponential sums, cosine sums on
`AddCircle T`, Chowla's extremal negative-minimum functional, the unconditional Roth–Bedert
difference-density estimate, and parameterized asymmetric-boundary bound predicates on `ℤ`.

1. **Real and imaginary parts of Fourier monomials, symmetric idempotents, and cosine sums**:
   on `AddCircle T`, every Fourier character `fourier n` evaluates on real lifts `x : ℝ` with real
   part `Real.cos (2 * Real.pi * n * x / T)` and imaginary part
   `Real.sin (2 * Real.pi * n * x / T)`. Whenever a finite frequency set `A : Finset ℤ` is
   symmetric (`-A = A`), `AddCircle.trigIdempotent A` is real-valued. For `S : Finset ℕ`, the
   cosine sum `AddCircle.cosineSum S x = ∑ s ∈ S, (fourier (s : ℤ) x).re` is continuous and, when
   `0 ∉ S`, equals half of `AddCircle.trigIdempotent (Finset.symmetrizePos S)`.
2. **Haar orthogonality, extremal minima, and Chowla's functional**: using normalized Haar measure
   `haarAddCircle` and `AddCircle.fourierCoeff_trigIdempotent`, zero-free idempotents and cosine
   sums have vanishing mean. By compactness of `AddCircle T`, the real minima
   `AddCircle.minReTrigIdempotent A` and `AddCircle.minCosineSum S` are attained and are invariant
   under period rescaling (`T ↦ 1`). The negated minimum `AddCircle.chowlaK S` and its extremal
   infimum `AddCircle.chowlaExtremal N` over `N`-element subsets of `ℕ \ {0}` satisfy the
   unconditional Fourier lower bounds `1 ≤ AddCircle.negMinReTrigIdempotent A`,
   `1 / 2 ≤ AddCircle.chowlaK S`, and `1 / 2 ≤ AddCircle.chowlaExtremal N` (`N > 0`).
3. **Unconditional Roth–Bedert difference-density estimate**: for any symmetric zero-free
   `A : Finset ℤ`, subset `E ⊆ A`, and real shift `K > 0` with `0 ≤ (trigIdempotent A x).re + K`
   everywhere on `AddCircle T`, expanding the non-negative weighted $L^2$ integral
   `∫ ‖trigIdempotent E x - |E| / K‖² ((trigIdempotent A x).re + K)` yields
   `|E|² / K - K |E| ≤ Finset.diffPairCount E A`, and hence `|E|² / (2 K) ≤ diffPairCount E A`
   whenever `2 K² ≤ |E|`.
4. **Parameterized asymmetric-boundary bound predicates**: `AddCircle.HasAsymmetricBoundaryBoundAt`,
   `AddCircle.HasAsymmetricBoundaryBound`, and `AddCircle.HasBedertAsymmetricBoundaryBound`
   package polynomial upper bounds `|(Finset.asymmetricBoundary A t)| ≤ C₀ * K ^ α` for nonzero
   shifts `t ≠ 0`, together with monotonicity, positivity, and concrete `[Nontrivial]` witnesses on
   `ℤ`.

## Main declarations

* `AddCircle.re_fourier_coe_apply`, `AddCircle.im_fourier_coe_apply`,
  `AddCircle.re_fourier_coe_unit`, `AddCircle.fourier_add_fourier_neg`:
  trigonometric real/imaginary parts and conjugate pairing of Fourier characters.
* `AddCircle.conj_trigIdempotent_of_neg_eq`, `AddCircle.im_trigIdempotent_eq_zero_of_neg_eq`,
  `AddCircle.trigIdempotent_eq_re_of_neg_eq`: reality of symmetric idempotent exponential sums.
* `AddCircle.cosineSum`, `AddCircle.cosineSum_def`, `AddCircle.cosineSum_apply`,
  `AddCircle.cosineSum_empty`, `AddCircle.cosineSum_coe_apply`, `AddCircle.cosineSum_coe_unit`,
  `AddCircle.continuous_cosineSum`, `AddCircle.trigIdempotent_symmetrizePos`,
  `AddCircle.re_trigIdempotent_symmetrizePos`: cosine sums on `AddCircle T` and symmetrization
  bridge.
* `AddCircle.integral_trigIdempotent`, `AddCircle.integral_re_trigIdempotent_eq_zero`,
  `AddCircle.integral_re_trigIdempotent_add_const`, `AddCircle.integral_cosineSum_eq_zero`:
  Haar orthogonality and mean identities.
* `AddCircle.minReTrigIdempotent`, `AddCircle.negMinReTrigIdempotent`, `AddCircle.minCosineSum`,
  `AddCircle.chowlaK`, `AddCircle.chowlaExtremal`, `AddCircle.range_re_trigIdempotent_eq_range_cos`,
  `AddCircle.minReTrigIdempotent_eq_unit`, `AddCircle.minCosineSum_eq_unit`,
  `AddCircle.minReTrigIdempotent_symmetrizePos`, `AddCircle.negMinReTrigIdempotent_symmetrizePos`,
  `AddCircle.chowlaK_nonneg`, `AddCircle.chowlaExtremal_le_chowlaK`,
  `AddCircle.le_chowlaExtremal_iff`: attained extremal minima, period invariance, and Chowla's
  functional.
* `AddCircle.one_le_of_re_trigIdempotent_add_nonneg`, `AddCircle.one_le_negMinReTrigIdempotent`,
  `AddCircle.one_half_le_chowlaK`, `AddCircle.one_half_le_chowlaExtremal`:
  unconditional Fourier lower bounds.
* `AddCircle.integral_re_trigIdempotent_mul_add_const`,
  `AddCircle.integral_norm_sq_trigIdempotent_mul_add_const`, `AddCircle.sub_le_diffPairCount`,
  `AddCircle.div_two_mul_le_diffPairCount`: unconditional Roth–Bedert difference-density estimate.
* `AddCircle.HasAsymmetricBoundaryBoundAt`, `AddCircle.HasAsymmetricBoundaryBound`,
  `AddCircle.HasBedertAsymmetricBoundaryBound`, `AddCircle.hasAsymmetricBoundaryBoundAt_pair`,
  `AddCircle.not_hasAsymmetricBoundaryBoundAt_four_zero`,
  `AddCircle.HasAsymmetricBoundaryBound.pos`, `AddCircle.not_hasAsymmetricBoundaryBound_zero`:
  parameterized asymmetric-boundary bound predicates and concrete witnesses on `ℤ`.
-/

@[expose] public section

open MeasureTheory
open scoped Pointwise

namespace AddCircle

/-! ### Part 1: Fourier Monomial Real/Imaginary Parts, Symmetric Idempotents, and Cosine Sums -/

section CosineSumBasic

variable {T : ℝ}

private lemma fourier_coe_eq_exp_mul_I (n : ℤ) (x : ℝ) :
    fourier (T := T) n (x : AddCircle T) =
      Complex.exp (((2 * Real.pi * n * x / T : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- The real part of the `n`-th Fourier monomial on `AddCircle T` evaluated at a real lift `x` is
`Real.cos (2 * Real.pi * n * x / T)`. -/
theorem re_fourier_coe_apply (n : ℤ) (x : ℝ) :
    (fourier (T := T) n (x : AddCircle T)).re = Real.cos (2 * Real.pi * n * x / T) := by
  rw [fourier_coe_eq_exp_mul_I, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the `n`-th Fourier monomial on `AddCircle T` evaluated at a real lift
`x` is `Real.sin (2 * Real.pi * n * x / T)`. -/
theorem im_fourier_coe_apply (n : ℤ) (x : ℝ) :
    (fourier (T := T) n (x : AddCircle T)).im = Real.sin (2 * Real.pi * n * x / T) := by
  rw [fourier_coe_eq_exp_mul_I, Complex.exp_ofReal_mul_I_im]

/-- On `UnitAddCircle`, the real part of the `n`-th Fourier monomial at a real lift `x` is
`Real.cos (2 * Real.pi * n * x)`. -/
theorem re_fourier_coe_unit (n : ℤ) (x : ℝ) :
    (fourier (T := 1) n (x : UnitAddCircle)).re = Real.cos (2 * Real.pi * n * x) := by
  rw [re_fourier_coe_apply, div_one]

/-- Conjugate pairing of opposite Fourier monomials on `AddCircle T`:
`fourier n x + fourier (-n) x = 2 * (fourier n x).re`. -/
theorem fourier_add_fourier_neg (n : ℤ) (x : AddCircle T) :
    fourier n x + fourier (-n) x = ((2 * (fourier n x).re : ℝ) : ℂ) := by
  rw [fourier_neg, Complex.add_conj]

/-- For a symmetric frequency set `A : Finset ℤ` satisfying `-A = A`, `AddCircle.trigIdempotent A`
is fixed pointwise by complex conjugation. -/
theorem conj_trigIdempotent_of_neg_eq {A : Finset ℤ} (hA : -A = A) (x : AddCircle T) :
    starRingEnd ℂ (trigIdempotent A x) = trigIdempotent A x := by
  rw [trigIdempotent_apply, map_sum]
  refine Finset.sum_bij (fun n _ ↦ -n) (fun n hn ↦ by rwa [← Finset.mem_neg', hA])
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun m hm ↦ ⟨-m, by rwa [← Finset.mem_neg', hA], neg_neg m⟩)
    (fun n _ ↦ (fourier_neg (n := n) (x := x)).symm)

/-- For a symmetric frequency set `A : Finset ℤ` satisfying `-A = A`, `AddCircle.trigIdempotent A`
has vanishing imaginary part at every point of `AddCircle T`. -/
theorem im_trigIdempotent_eq_zero_of_neg_eq {A : Finset ℤ} (hA : -A = A) (x : AddCircle T) :
    (trigIdempotent A x).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_trigIdempotent_of_neg_eq hA x)

/-- For a symmetric frequency set `A : Finset ℤ` satisfying `-A = A`, `AddCircle.trigIdempotent A`
equals the real coercion of its real part at every point of `AddCircle T`. -/
theorem trigIdempotent_eq_re_of_neg_eq {A : Finset ℤ} (hA : -A = A) (x : AddCircle T) :
    trigIdempotent A x = ((trigIdempotent A x).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (conj_trigIdempotent_of_neg_eq hA x)).symm

/-- The cosine sum `∑ s ∈ S, (fourier (s : ℤ) x).re` on `AddCircle T` associated to a finite
frequency set `S : Finset ℕ`. -/
noncomputable def cosineSum (S : Finset ℕ) (x : AddCircle T) : ℝ :=
  ∑ s ∈ S, (fourier (T := T) (s : ℤ) x).re

/-- Explicit function definition of `AddCircle.cosineSum`. -/
theorem cosineSum_def (S : Finset ℕ) :
    cosineSum (T := T) S = fun x ↦ ∑ s ∈ S, (fourier (T := T) (s : ℤ) x).re :=
  rfl

/-- Pointwise evaluation of `AddCircle.cosineSum`. -/
@[simp, grind =]
theorem cosineSum_apply (S : Finset ℕ) (x : AddCircle T) :
    cosineSum S x = ∑ s ∈ S, (fourier (T := T) (s : ℤ) x).re :=
  rfl

/-- The cosine sum of the empty frequency set is the zero function. -/
@[simp]
theorem cosineSum_empty : cosineSum (T := T) ∅ = 0 := by
  ext x
  simp

/-- Trigonometric evaluation of `AddCircle.cosineSum` at a real lift `x : ℝ` on `AddCircle T`. -/
theorem cosineSum_coe_apply (S : Finset ℕ) (x : ℝ) :
    cosineSum (T := T) S (x : AddCircle T) = ∑ s ∈ S, Real.cos (2 * Real.pi * s * x / T) := by
  rw [cosineSum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [re_fourier_coe_apply, Int.cast_natCast]

/-- Trigonometric evaluation of `AddCircle.cosineSum` at a real lift `x : ℝ` on
`UnitAddCircle`. -/
theorem cosineSum_coe_unit (S : Finset ℕ) (x : ℝ) :
    cosineSum (T := 1) S (x : UnitAddCircle) = ∑ s ∈ S, Real.cos (2 * Real.pi * s * x) := by
  rw [cosineSum_coe_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [div_one]

/-- Continuity of `AddCircle.cosineSum` on `AddCircle T`. -/
@[fun_prop]
theorem continuous_cosineSum (S : Finset ℕ) : Continuous (cosineSum (T := T) S) := by
  rw [cosineSum_def]
  fun_prop

/-- Symmetrization bridge: for any zero-free `S : Finset ℕ`, the idempotent exponential sum on
`Finset.symmetrizePos S` equals `2 * cosineSum S x` coerced into `ℂ`. -/
theorem trigIdempotent_symmetrizePos {S : Finset ℕ} (h0 : 0 ∉ S) (x : AddCircle T) :
    trigIdempotent (Finset.symmetrizePos S) x = ((2 * cosineSum S x : ℝ) : ℂ) := by
  rw [trigIdempotent_apply, Finset.sum_symmetrizePos h0, cosineSum_apply, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fourier_add_fourier_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Real-part symmetrization bridge: for any zero-free `S : Finset ℕ`, the real part of
`trigIdempotent (Finset.symmetrizePos S) x` equals `2 * cosineSum S x`. -/
theorem re_trigIdempotent_symmetrizePos {S : Finset ℕ} (h0 : 0 ∉ S) (x : AddCircle T) :
    (trigIdempotent (Finset.symmetrizePos S) x).re = 2 * cosineSum S x := by
  rw [trigIdempotent_symmetrizePos h0, Complex.ofReal_re]

end CosineSumBasic

/-! ### Part 2: Haar Orthogonality, Extremal Minima, and Chowla's Functional -/

section HaarOrthogonality

variable {T : ℝ} [Fact (0 < T)]

private lemma fourierCoeff_zero_eq_integral (f : AddCircle T → ℂ) :
    fourierCoeff f 0 = ∫ x : AddCircle T, f x ∂haarAddCircle := by
  simp [fourierCoeff]

private lemma integral_complex_re {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle) :
    ∫ x : AddCircle T, (f x).re ∂haarAddCircle = (∫ x : AddCircle T, f x ∂haarAddCircle).re :=
  Complex.reCLM.integral_comp_comm hf

private lemma integrable_re_trigIdempotent (A : Finset ℤ) :
    Integrable (fun x : AddCircle T ↦ (trigIdempotent A x).re) haarAddCircle :=
  Complex.reCLM.integrable_comp (integrable_trigIdempotent A)

private lemma integrable_of_continuous_real {f : AddCircle T → ℝ} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_of_continuous_complex {f : AddCircle T → ℂ} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Haar mean of `AddCircle.trigIdempotent A` on `AddCircle T`: equals `1` when `0 ∈ A` and `0`
otherwise. -/
theorem integral_trigIdempotent (A : Finset ℤ) :
    ∫ x : AddCircle T, trigIdempotent A x ∂haarAddCircle = if 0 ∈ A then 1 else 0 := by
  rw [← fourierCoeff_zero_eq_integral, fourierCoeff_trigIdempotent]

/-- Haar mean of the real part of a zero-free `AddCircle.trigIdempotent A` vanishes. -/
theorem integral_re_trigIdempotent_eq_zero {A : Finset ℤ} (h0 : 0 ∉ A) :
    ∫ x : AddCircle T, (trigIdempotent A x).re ∂haarAddCircle = 0 := by
  rw [integral_complex_re (integrable_trigIdempotent A), integral_trigIdempotent]
  simp [h0]

/-- Adding a real constant `K` to the real part of a zero-free `AddCircle.trigIdempotent A` yields
Haar integral `K`. -/
theorem integral_re_trigIdempotent_add_const {A : Finset ℤ} (h0 : 0 ∉ A) (K : ℝ) :
    ∫ x : AddCircle T, ((trigIdempotent A x).re + K) ∂haarAddCircle = K := by
  rw [integral_add (integrable_re_trigIdempotent A) (integrable_const K),
    integral_re_trigIdempotent_eq_zero h0, integral_const, probReal_univ, one_smul, zero_add]

/-- Haar mean of `AddCircle.cosineSum S` vanishes whenever `0 ∉ S`. -/
theorem integral_cosineSum_eq_zero {S : Finset ℕ} (h0 : 0 ∉ S) :
    ∫ x : AddCircle T, cosineSum S x ∂haarAddCircle = 0 := by
  have hpoint : (fun x : AddCircle T ↦ cosineSum S x) =
      fun x : AddCircle T ↦ (1 / 2 : ℝ) * (trigIdempotent (Finset.symmetrizePos S) x).re := by
    ext x
    rw [re_trigIdempotent_symmetrizePos h0]
    ring
  rw [hpoint, integral_const_mul,
    integral_re_trigIdempotent_eq_zero (Finset.zero_notMem_symmetrizePos h0), mul_zero]

end HaarOrthogonality

section ExtremalDefs

variable {T : ℝ}

/-- The minimum value of `(trigIdempotent A x).re` over `x : AddCircle T`. -/
noncomputable def minReTrigIdempotent (A : Finset ℤ) : ℝ :=
  sInf (Set.range fun x : AddCircle T ↦ (trigIdempotent A x).re)

/-- Explicit definition of `AddCircle.minReTrigIdempotent`. -/
theorem minReTrigIdempotent_def (A : Finset ℤ) :
    minReTrigIdempotent (T := T) A =
      sInf (Set.range fun x : AddCircle T ↦ (trigIdempotent A x).re) :=
  rfl

/-- The negated minimum `-minReTrigIdempotent A` of `(trigIdempotent A x).re` over `AddCircle T`. -/
noncomputable def negMinReTrigIdempotent (A : Finset ℤ) : ℝ :=
  -minReTrigIdempotent (T := T) A

/-- Explicit definition of `AddCircle.negMinReTrigIdempotent`. -/
theorem negMinReTrigIdempotent_def (A : Finset ℤ) :
    negMinReTrigIdempotent (T := T) A = -minReTrigIdempotent (T := T) A :=
  rfl

/-- The minimum value of `cosineSum S x` over `x : AddCircle T`. -/
noncomputable def minCosineSum (S : Finset ℕ) : ℝ :=
  sInf (Set.range (cosineSum (T := T) S))

/-- Explicit definition of `AddCircle.minCosineSum`. -/
theorem minCosineSum_def (S : Finset ℕ) :
    minCosineSum (T := T) S = sInf (Set.range (cosineSum (T := T) S)) :=
  rfl

/-- Chowla's functional `K(S) = -min_{x ∈ UnitAddCircle} cosineSum S x` for a finite frequency set
`S : Finset ℕ`. -/
noncomputable def chowlaK (S : Finset ℕ) : ℝ :=
  -minCosineSum (T := 1) S

/-- Explicit definition of `AddCircle.chowlaK`. -/
theorem chowlaK_def (S : Finset ℕ) : chowlaK S = -minCosineSum (T := 1) S :=
  rfl

/-- Chowla's extremal quantity `inf {chowlaK S | 0 ∉ S, S.card = N}` over `N`-element subsets of
`ℕ \ {0}`. -/
noncomputable def chowlaExtremal (N : ℕ) : ℝ :=
  sInf (chowlaK '' {S : Finset ℕ | 0 ∉ S ∧ S.card = N})

/-- Explicit definition of `AddCircle.chowlaExtremal`. -/
theorem chowlaExtremal_def (N : ℕ) :
    chowlaExtremal N = sInf (chowlaK '' {S : Finset ℕ | 0 ∉ S ∧ S.card = N}) :=
  rfl

end ExtremalDefs

section ExtremalMinima

variable {T : ℝ} [Fact (0 < T)]

/-- Compactness attainment for the real part of `AddCircle.trigIdempotent A` on `AddCircle T`:
its range admits a least element. -/
theorem exists_isLeast_re_trigIdempotent (A : Finset ℤ) :
    ∃ m : ℝ, IsLeast (Set.range fun x : AddCircle T ↦ (trigIdempotent A x).re) m := by
  have hcomp : IsCompact (Set.range fun x : AddCircle T ↦ (trigIdempotent A x).re) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image (Complex.continuous_re.comp (continuous_trigIdempotent A))
  exact hcomp.exists_isLeast (Set.range_nonempty _)

/-- Attainment of `AddCircle.minReTrigIdempotent A` at some point of `AddCircle T`. -/
theorem exists_eq_minReTrigIdempotent (A : Finset ℤ) :
    ∃ x : AddCircle T, (trigIdempotent A x).re = minReTrigIdempotent (T := T) A := by
  obtain ⟨m, hm⟩ := exists_isLeast_re_trigIdempotent (T := T) A
  obtain ⟨x, hx⟩ := hm.1
  exact ⟨x, hx.trans hm.csInf_eq.symm⟩

/-- Pointwise lower bound `minReTrigIdempotent A ≤ (trigIdempotent A x).re`. -/
theorem minReTrigIdempotent_le (A : Finset ℤ) (x : AddCircle T) :
    minReTrigIdempotent (T := T) A ≤ (trigIdempotent A x).re := by
  obtain ⟨m, hm⟩ := exists_isLeast_re_trigIdempotent (T := T) A
  rw [minReTrigIdempotent_def, hm.csInf_eq]
  exact hm.2 ⟨x, rfl⟩

/-- Nonnegativity of `(trigIdempotent A x).re + negMinReTrigIdempotent A` everywhere on
`AddCircle T`. -/
theorem zero_le_re_trigIdempotent_add_negMin (A : Finset ℤ) (x : AddCircle T) :
    0 ≤ (trigIdempotent A x).re + negMinReTrigIdempotent (T := T) A := by
  rw [negMinReTrigIdempotent_def]
  linarith [minReTrigIdempotent_le A x]

/-- Characterization of upper bounds on `AddCircle.negMinReTrigIdempotent A`:
`negMinReTrigIdempotent A ≤ K` if and only if `0 ≤ (trigIdempotent A x).re + K` for all
`x : AddCircle T`. -/
theorem negMinReTrigIdempotent_le_iff (A : Finset ℤ) (K : ℝ) :
    negMinReTrigIdempotent (T := T) A ≤ K ↔
      ∀ x : AddCircle T, 0 ≤ (trigIdempotent A x).re + K := by
  refine ⟨fun hK x ↦ by linarith [zero_le_re_trigIdempotent_add_negMin A x], fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_eq_minReTrigIdempotent (T := T) A
  have hxK := h x
  rw [negMinReTrigIdempotent_def]
  linarith

/-- The range of `x ↦ (trigIdempotent A x).re` on `AddCircle T` coincides with the real cosine-sum
range `θ ↦ ∑ a ∈ A, Real.cos (2 * Real.pi * a * θ)`, independently of the period `T > 0`. -/
theorem range_re_trigIdempotent_eq_range_cos (A : Finset ℤ) :
    (Set.range fun x : AddCircle T ↦ (trigIdempotent A x).re) =
      Set.range fun θ : ℝ ↦ ∑ a ∈ A, Real.cos (2 * Real.pi * a * θ) := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨t / T, ?_⟩
    dsimp only
    rw [trigIdempotent_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [re_fourier_coe_apply]
    congr 1
    ring
  · rintro ⟨θ, rfl⟩
    refine ⟨((T * θ : ℝ) : AddCircle T), ?_⟩
    dsimp only
    rw [trigIdempotent_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [re_fourier_coe_apply]
    congr 1
    field_simp [hT]

/-- Period invariance of `AddCircle.minReTrigIdempotent`: for every `T > 0`, the minimum over
`AddCircle T` equals the minimum over `UnitAddCircle`. -/
theorem minReTrigIdempotent_eq_unit (A : Finset ℤ) :
    minReTrigIdempotent (T := T) A = minReTrigIdempotent (T := 1) A := by
  rw [minReTrigIdempotent_def, minReTrigIdempotent_def,
    range_re_trigIdempotent_eq_range_cos (T := T),
    range_re_trigIdempotent_eq_range_cos (T := 1)]

/-- Period invariance of `AddCircle.negMinReTrigIdempotent`: for every `T > 0`, the negated
minimum over `AddCircle T` equals that over `UnitAddCircle`. -/
theorem negMinReTrigIdempotent_eq_unit (A : Finset ℤ) :
    negMinReTrigIdempotent (T := T) A = negMinReTrigIdempotent (T := 1) A := by
  rw [negMinReTrigIdempotent_def, negMinReTrigIdempotent_def, minReTrigIdempotent_eq_unit]

/-- Compactness attainment for `AddCircle.cosineSum S` on `AddCircle T`: its range admits a least
element. -/
theorem exists_isLeast_cosineSum (S : Finset ℕ) :
    ∃ m : ℝ, IsLeast (Set.range (cosineSum (T := T) S)) m := by
  have hcomp : IsCompact (Set.range (cosineSum (T := T) S)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image (continuous_cosineSum S)
  exact hcomp.exists_isLeast (Set.range_nonempty _)

/-- Attainment of `AddCircle.minCosineSum S` at some point of `AddCircle T`. -/
theorem exists_eq_minCosineSum (S : Finset ℕ) :
    ∃ x : AddCircle T, cosineSum S x = minCosineSum (T := T) S := by
  obtain ⟨m, hm⟩ := exists_isLeast_cosineSum (T := T) S
  obtain ⟨x, hx⟩ := hm.1
  exact ⟨x, hx.trans hm.csInf_eq.symm⟩

/-- Pointwise lower bound `minCosineSum S ≤ cosineSum S x`. -/
theorem minCosineSum_le (S : Finset ℕ) (x : AddCircle T) :
    minCosineSum (T := T) S ≤ cosineSum S x := by
  obtain ⟨m, hm⟩ := exists_isLeast_cosineSum (T := T) S
  rw [minCosineSum_def, hm.csInf_eq]
  exact hm.2 ⟨x, rfl⟩

/-- The range of `AddCircle.cosineSum S` on `AddCircle T` coincides with the real cosine-sum range
`θ ↦ ∑ s ∈ S, Real.cos (2 * Real.pi * s * θ)`, independently of the period `T > 0`. -/
theorem range_cosineSum_eq_range_cos (S : Finset ℕ) :
    Set.range (cosineSum (T := T) S) =
      Set.range fun θ : ℝ ↦ ∑ s ∈ S, Real.cos (2 * Real.pi * s * θ) := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨t / T, ?_⟩
    rw [cosineSum_coe_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    ring
  · rintro ⟨θ, rfl⟩
    refine ⟨((T * θ : ℝ) : AddCircle T), ?_⟩
    rw [cosineSum_coe_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    field_simp [hT]

/-- Period invariance of `AddCircle.minCosineSum`: for every `T > 0`, the minimum over
`AddCircle T` equals the minimum over `UnitAddCircle`. -/
theorem minCosineSum_eq_unit (S : Finset ℕ) :
    minCosineSum (T := T) S = minCosineSum (T := 1) S := by
  rw [minCosineSum_def, minCosineSum_def, range_cosineSum_eq_range_cos (T := T),
    range_cosineSum_eq_range_cos (T := 1)]

/-- Nonnegativity of `cosineSum S x + chowlaK S` at every point `x : AddCircle T`. -/
theorem zero_le_cosineSum_add_chowlaK (S : Finset ℕ) (x : AddCircle T) :
    0 ≤ cosineSum S x + chowlaK S := by
  rw [chowlaK_def, ← minCosineSum_eq_unit (T := T)]
  linarith [minCosineSum_le S x]

/-- Symmetrization identity for extremal minima: for any zero-free `S : Finset ℕ`,
`minReTrigIdempotent (Finset.symmetrizePos S) = 2 * minCosineSum S`. -/
theorem minReTrigIdempotent_symmetrizePos {S : Finset ℕ} (h0 : 0 ∉ S) :
    minReTrigIdempotent (T := T) (Finset.symmetrizePos S) = 2 * minCosineSum (T := T) S := by
  obtain ⟨m, hm⟩ := exists_isLeast_cosineSum (T := T) S
  have hleast : IsLeast
      (Set.range fun x : AddCircle T ↦ (trigIdempotent (Finset.symmetrizePos S) x).re) (2 * m) := by
    constructor
    · obtain ⟨x, hx⟩ := hm.1
      refine ⟨x, ?_⟩
      dsimp only
      rw [re_trigIdempotent_symmetrizePos h0, hx]
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rw [re_trigIdempotent_symmetrizePos h0]
      linarith [hm.2 ⟨x, rfl⟩]
  rw [minReTrigIdempotent_def, hleast.csInf_eq, minCosineSum_def, hm.csInf_eq]

/-- Symmetrization identity for negated minima: for any zero-free `S : Finset ℕ`,
`negMinReTrigIdempotent (Finset.symmetrizePos S) = 2 * chowlaK S`. -/
theorem negMinReTrigIdempotent_symmetrizePos {S : Finset ℕ} (h0 : 0 ∉ S) :
    negMinReTrigIdempotent (T := T) (Finset.symmetrizePos S) = 2 * chowlaK S := by
  rw [negMinReTrigIdempotent_def, minReTrigIdempotent_symmetrizePos h0, minCosineSum_eq_unit,
    chowlaK_def]
  ring

/-- **Fourier lower bound**: if `A : Finset ℤ` is symmetric (`-A = A`), zero-free (`0 ∉ A`), and
nonempty, and `0 ≤ (trigIdempotent A x).re + K` everywhere on `AddCircle T`, then `1 ≤ K`. -/
theorem one_le_of_re_trigIdempotent_add_nonneg {A : Finset ℤ} {K : ℝ}
    (hA : -A = A) (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hK : ∀ x : AddCircle T, 0 ≤ (trigIdempotent A x).re + K) :
    1 ≤ K := by
  obtain ⟨a₀, ha₀⟩ := hne
  have ha₀_ne : a₀ ≠ 0 := fun h ↦ h0 (h ▸ ha₀)
  let G : AddCircle T → ℂ := fun x ↦ trigIdempotent A x + (K : ℂ)
  have hG_eq : ∀ x : AddCircle T, G x = (((trigIdempotent A x).re + K : ℝ) : ℂ) := fun x ↦ by
    simp only [G, Complex.ofReal_add]
    rw [← trigIdempotent_eq_re_of_neg_eq hA x]
  have hcoeff : fourierCoeff G a₀ = 1 := by
    have hsplit : G = trigIdempotent A + fun _ ↦ (K : ℂ) := rfl
    rw [hsplit, fourierCoeff.add (integrable_trigIdempotent A) (integrable_const _),
      Pi.add_apply, fourierCoeff_trigIdempotent, fourierCoeff_const,
      Pi.single_eq_of_ne ha₀_ne, add_zero]
    simp [ha₀]
  have hnorm_integrand : ∀ x : AddCircle T,
      ‖fourier (-a₀) x • G x‖ = (trigIdempotent A x).re + K := fun x ↦ by
    rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul, hG_eq x,
      Complex.norm_real, Real.norm_of_nonneg (hK x)]
  calc (1 : ℝ)
    _ = ‖fourierCoeff G a₀‖ := by rw [hcoeff, norm_one]
    _ = ‖∫ x : AddCircle T, fourier (-a₀) x • G x ∂haarAddCircle‖ := rfl
    _ ≤ ∫ x : AddCircle T, ‖fourier (-a₀) x • G x‖ ∂haarAddCircle :=
        norm_integral_le_integral_norm _
    _ = ∫ x : AddCircle T, ((trigIdempotent A x).re + K) ∂haarAddCircle := by
        simp_rw [hnorm_integrand]
    _ = K := integral_re_trigIdempotent_add_const h0 K

/-- Unconditional lower bound `1 ≤ negMinReTrigIdempotent A` for every symmetric, zero-free,
nonempty `A : Finset ℤ`. -/
theorem one_le_negMinReTrigIdempotent {A : Finset ℤ}
    (hA : -A = A) (h0 : 0 ∉ A) (hne : A.Nonempty) :
    1 ≤ negMinReTrigIdempotent (T := T) A :=
  one_le_of_re_trigIdempotent_add_nonneg hA h0 hne (zero_le_re_trigIdempotent_add_negMin A)

end ExtremalMinima

section ChowlaExtremalAPI

/-- Characterization of upper bounds on `AddCircle.chowlaK S`: `chowlaK S ≤ K` if and only if
`0 ≤ cosineSum S x + K` for all `x : UnitAddCircle`. -/
theorem chowlaK_le_iff (S : Finset ℕ) (K : ℝ) :
    chowlaK S ≤ K ↔ ∀ x : UnitAddCircle, 0 ≤ cosineSum S x + K := by
  refine ⟨fun hK x ↦ by linarith [zero_le_cosineSum_add_chowlaK S x], fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_eq_minCosineSum (T := 1) S
  have hxK := h x
  rw [chowlaK_def]
  linarith

/-- Chowla's functional vanishes on the empty frequency set. -/
@[simp]
theorem chowlaK_empty : chowlaK ∅ = 0 := by
  have hrange : Set.range (cosineSum (T := 1) ∅) = {0} := by
    ext y
    simp only [Set.mem_range, cosineSum_empty, Pi.zero_apply, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun h ↦ ⟨0, h.symm⟩⟩
  rw [chowlaK_def, minCosineSum_def, hrange, csInf_singleton, neg_zero]

/-- Nonnegativity of `AddCircle.chowlaK S` for every zero-free `S : Finset ℕ`. -/
theorem chowlaK_nonneg {S : Finset ℕ} (h0 : 0 ∉ S) : 0 ≤ chowlaK S := by
  have hint : 0 ≤ ∫ x : UnitAddCircle, (cosineSum S x + chowlaK S) ∂haarAddCircle :=
    integral_nonneg (zero_le_cosineSum_add_chowlaK S)
  rw [integral_add (integrable_of_continuous_real (continuous_cosineSum S)) (integrable_const _),
    integral_cosineSum_eq_zero h0, integral_const, probReal_univ, one_smul, zero_add] at hint
  exact hint

/-- Unconditional lower bound `1 / 2 ≤ chowlaK S` for every nonempty zero-free `S : Finset ℕ`. -/
theorem one_half_le_chowlaK {S : Finset ℕ} (h0 : 0 ∉ S) (hne : S.Nonempty) :
    (1 / 2 : ℝ) ≤ chowlaK S := by
  have h1 : 1 ≤ negMinReTrigIdempotent (T := 1) (Finset.symmetrizePos S) :=
    one_le_negMinReTrigIdempotent (Finset.neg_symmetrizePos S)
      (Finset.zero_notMem_symmetrizePos h0) ((Finset.symmetrizePos_nonempty_iff S).mpr hne)
  rw [negMinReTrigIdempotent_symmetrizePos h0] at h1
  linarith

/-- The image of `chowlaK` over `N`-element subsets of `ℕ \ {0}` is nonempty for every `N : ℕ`,
witnessed by `Finset.Icc 1 N`. -/
theorem nonempty_chowlaK_image (N : ℕ) :
    (chowlaK '' {S : Finset ℕ | 0 ∉ S ∧ S.card = N}).Nonempty := by
  refine ⟨chowlaK (Finset.Icc 1 N), Finset.Icc 1 N, ⟨?_, ?_⟩, rfl⟩
  · simp
  · simp

/-- The image of `chowlaK` over `N`-element subsets of `ℕ \ {0}` is bounded below by `0`. -/
theorem bddBelow_chowlaK_image (N : ℕ) :
    BddBelow (chowlaK '' {S : Finset ℕ | 0 ∉ S ∧ S.card = N}) := by
  refine ⟨0, ?_⟩
  rintro y ⟨S, ⟨h0, _⟩, rfl⟩
  exact chowlaK_nonneg h0

/-- Every `N`-element subset `S` of `ℕ \ {0}` satisfies `chowlaExtremal N ≤ chowlaK S`. -/
theorem chowlaExtremal_le_chowlaK {S : Finset ℕ} {N : ℕ} (h0 : 0 ∉ S) (hN : S.card = N) :
    chowlaExtremal N ≤ chowlaK S :=
  csInf_le (bddBelow_chowlaK_image N) ⟨S, ⟨h0, hN⟩, rfl⟩

/-- Lower-bound characterization for `AddCircle.chowlaExtremal N`: `c ≤ chowlaExtremal N` if and
only if `c ≤ chowlaK S` for every `N`-element subset `S` of `ℕ \ {0}`. -/
theorem le_chowlaExtremal_iff {N : ℕ} {c : ℝ} :
    c ≤ chowlaExtremal N ↔ ∀ S : Finset ℕ, 0 ∉ S → S.card = N → c ≤ chowlaK S := by
  rw [chowlaExtremal_def, le_csInf_iff (bddBelow_chowlaK_image N) (nonempty_chowlaK_image N)]
  constructor
  · intro h S h0 hN
    exact h (chowlaK S) ⟨S, ⟨h0, hN⟩, rfl⟩
  · rintro h y ⟨S, ⟨h0, hN⟩, rfl⟩
    exact h S h0 hN

/-- Chowla's extremal quantity vanishes at `N = 0`. -/
@[simp]
theorem chowlaExtremal_zero : chowlaExtremal 0 = 0 := by
  have himg : chowlaK '' {S : Finset ℕ | 0 ∉ S ∧ S.card = 0} = {0} := by
    ext y
    constructor
    · rintro ⟨S, ⟨_, hcard⟩, rfl⟩
      rw [Finset.card_eq_zero.mp hcard, chowlaK_empty]
      rfl
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨∅, ⟨by simp, by simp⟩, chowlaK_empty⟩
  rw [chowlaExtremal_def, himg, csInf_singleton]

/-- Unconditional lower bound `1 / 2 ≤ chowlaExtremal N` for every positive integer `N > 0`. -/
theorem one_half_le_chowlaExtremal {N : ℕ} (hN : 0 < N) :
    (1 / 2 : ℝ) ≤ chowlaExtremal N := by
  rw [le_chowlaExtremal_iff]
  intro S h0 hcard
  exact one_half_le_chowlaK h0 (Finset.card_pos.mp (hcard ▸ hN))

end ChowlaExtremalAPI

/-! ### Part 3: Unconditional Roth–Bedert Difference-Density Estimate -/

section RothBedert

variable {T : ℝ} [Fact (0 < T)]

private lemma norm_sub_ofReal_sq (z : ℂ) (r : ℝ) :
    ‖z - (r : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * r * z.re + r ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero]
  ring

/-- Weighted linear Haar integral: for symmetric zero-free `A : Finset ℤ`, subset `E ⊆ A`, and
real constant `K`, `∫ (trigIdempotent E x).re * ((trigIdempotent A x).re + K) = |E|`. -/
theorem integral_re_trigIdempotent_mul_add_const {A E : Finset ℤ}
    (hA : -A = A) (h0 : 0 ∉ A) (hE : E ⊆ A) (K : ℝ) :
    ∫ x : AddCircle T, (trigIdempotent E x).re * ((trigIdempotent A x).re + K) ∂haarAddCircle =
      (E.card : ℝ) := by
  let G : AddCircle T → ℂ := fun x ↦ trigIdempotent A x + (K : ℂ)
  have hG_re : ∀ x : AddCircle T, G x = (((trigIdempotent A x).re + K : ℝ) : ℂ) := fun x ↦ by
    simp only [G, Complex.ofReal_add]
    rw [← trigIdempotent_eq_re_of_neg_eq hA x]
  have hpoint : (fun x : AddCircle T ↦ (trigIdempotent E x).re * ((trigIdempotent A x).re + K)) =
      fun x : AddCircle T ↦ (trigIdempotent E x * G x).re := by
    ext x
    rw [hG_re x, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hprod_int : Integrable (fun x : AddCircle T ↦ trigIdempotent E x * G x) haarAddCircle :=
    integrable_of_continuous_complex (by fun_prop)
  rw [hpoint, integral_complex_re hprod_int]
  have hexpand : (fun x : AddCircle T ↦ trigIdempotent E x * G x) =
      fun x : AddCircle T ↦ ∑ u ∈ E, fourier u x * G x := by
    ext x
    rw [trigIdempotent_apply, Finset.sum_mul]
  rw [hexpand, integral_finsetSum E fun u _ ↦
    integrable_of_continuous_complex (by fun_prop)]
  have hterm : ∀ u ∈ E, ∫ x : AddCircle T, fourier u x * G x ∂haarAddCircle = (1 : ℂ) := by
    intro u hu
    have huA : u ∈ A := hE hu
    have hneg_mem : -u ∈ A := by rwa [← Finset.mem_neg', hA]
    have hneg_ne : -u ≠ 0 := fun h ↦ h0 (h ▸ hneg_mem)
    have hfc : ∫ x : AddCircle T, fourier u x * G x ∂haarAddCircle = fourierCoeff G (-u) := by
      simp only [fourierCoeff, neg_neg, smul_eq_mul]
    rw [hfc]
    have hsplit : G = trigIdempotent A + fun _ ↦ (K : ℂ) := rfl
    rw [hsplit, fourierCoeff.add (integrable_trigIdempotent A) (integrable_const _),
      Pi.add_apply, fourierCoeff_trigIdempotent, fourierCoeff_const,
      Pi.single_eq_of_ne hneg_ne, add_zero]
    simp [hneg_mem]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re]

/-- Weighted quadratic Haar integral: for symmetric `A : Finset ℤ`, any `E : Finset ℤ`, and any
real constant `K`,
`∫ ‖trigIdempotent E x‖² * ((trigIdempotent A x).re + K) = diffPairCount E A + K * |E|`. -/
theorem integral_norm_sq_trigIdempotent_mul_add_const {A : Finset ℤ} (hA : -A = A)
    (E : Finset ℤ) (K : ℝ) :
    ∫ x : AddCircle T, ‖trigIdempotent E x‖ ^ 2 * ((trigIdempotent A x).re + K) ∂haarAddCircle =
      (Finset.diffPairCount E A : ℝ) + K * (E.card : ℝ) := by
  have hsplit : (fun x : AddCircle T ↦
      ‖trigIdempotent E x‖ ^ 2 * ((trigIdempotent A x).re + K)) =
      fun x : AddCircle T ↦
        ‖trigIdempotent E x‖ ^ 2 * (trigIdempotent A x).re + K * ‖trigIdempotent E x‖ ^ 2 := by
    ext x
    ring
  rw [hsplit, integral_add (integrable_of_continuous_real (by fun_prop))
      (integrable_of_continuous_real (by fun_prop)),
    integral_const_mul, integral_norm_sq_trigIdempotent E]
  congr 1
  have hpoint : (fun x : AddCircle T ↦ ‖trigIdempotent E x‖ ^ 2 * (trigIdempotent A x).re) =
      fun x : AddCircle T ↦
        (trigIdempotent E x * starRingEnd ℂ (trigIdempotent E x) * trigIdempotent A x).re := by
    ext x
    conv_rhs =>
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, trigIdempotent_eq_re_of_neg_eq hA x,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_prod : Integrable
      (fun x : AddCircle T ↦
        trigIdempotent E x * starRingEnd ℂ (trigIdempotent E x) * trigIdempotent A x)
      haarAddCircle :=
    integrable_of_continuous_complex (by fun_prop)
  rw [hpoint, integral_complex_re hint_prod]
  have hexpand : (fun x : AddCircle T ↦
      trigIdempotent E x * starRingEnd ℂ (trigIdempotent E x) * trigIdempotent A x) =
      fun x : AddCircle T ↦ ∑ p ∈ E ×ˢ E, fourier (p.1 - p.2) x * trigIdempotent A x := by
    ext x
    rw [trigIdempotent_apply, map_sum, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← fourier_neg, ← fourier_add, ← sub_eq_add_neg]
  rw [hexpand, integral_finsetSum (E ×ˢ E) fun p _ ↦
    integrable_of_continuous_complex (by fun_prop)]
  have hterm : ∀ p ∈ E ×ˢ E,
      ∫ x : AddCircle T, fourier (p.1 - p.2) x * trigIdempotent A x ∂haarAddCircle =
        if p.1 - p.2 ∈ A then (1 : ℂ) else 0 := by
    intro p _
    have hfc : ∫ x : AddCircle T, fourier (p.1 - p.2) x * trigIdempotent A x ∂haarAddCircle =
        fourierCoeff (trigIdempotent (T := T) A) (p.2 - p.1) := by
      simp only [fourierCoeff, neg_sub, smul_eq_mul]
    have hmem : p.2 - p.1 ∈ A ↔ p.1 - p.2 ∈ A := by
      rw [← neg_sub p.1 p.2, ← Finset.mem_neg', hA]
    rw [hfc, fourierCoeff_trigIdempotent]
    simp only [hmem]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Complex.natCast_re,
    Finset.diffPairCount_eq_card_filter]

/-- **Unconditional Roth–Bedert difference-density estimate**: if `A : Finset ℤ` is symmetric
(`-A = A`) and zero-free (`0 ∉ A`), `K > 0` satisfies `0 ≤ (trigIdempotent A x).re + K` on
`AddCircle T`, and `E ⊆ A`, then `|E|² / K - K * |E| ≤ diffPairCount E A`. -/
theorem sub_le_diffPairCount {A E : Finset ℤ} {K : ℝ}
    (hA : -A = A) (h0 : 0 ∉ A) (hKpos : 0 < K)
    (hK : ∀ x : AddCircle T, 0 ≤ (trigIdempotent A x).re + K) (hE : E ⊆ A) :
    (E.card : ℝ) ^ 2 / K - K * (E.card : ℝ) ≤ (Finset.diffPairCount E A : ℝ) := by
  let r : ℝ := (E.card : ℝ) / K
  let w : AddCircle T → ℝ := fun x ↦ (trigIdempotent A x).re + K
  have hnonneg :
      0 ≤ ∫ x : AddCircle T, ‖trigIdempotent E x - (r : ℂ)‖ ^ 2 * w x ∂haarAddCircle :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hK x)
  have hexpand : (fun x : AddCircle T ↦ ‖trigIdempotent E x - (r : ℂ)‖ ^ 2 * w x) =
      fun x : AddCircle T ↦
        (‖trigIdempotent E x‖ ^ 2 * w x - (2 * r) * ((trigIdempotent E x).re * w x)) +
          r ^ 2 * w x := by
    ext x
    rw [norm_sub_ofReal_sq]
    ring
  rw [hexpand,
    integral_add (integrable_of_continuous_real (by fun_prop))
      (integrable_of_continuous_real (by fun_prop)),
    integral_sub (integrable_of_continuous_real (by fun_prop))
      (integrable_of_continuous_real (by fun_prop)),
    integral_const_mul, integral_const_mul,
    integral_norm_sq_trigIdempotent_mul_add_const hA E K,
    integral_re_trigIdempotent_mul_add_const hA h0 hE K,
    integral_re_trigIdempotent_add_const h0 K] at hnonneg
  have halg :
      ((Finset.diffPairCount E A : ℝ) + K * (E.card : ℝ) - 2 * r * (E.card : ℝ)) + r ^ 2 * K =
        (Finset.diffPairCount E A : ℝ) + K * (E.card : ℝ) - (E.card : ℝ) ^ 2 / K := by
    have hKne : K ≠ 0 := hKpos.ne'
    dsimp only [r]
    field_simp [hKne]
    ring
  linarith

/-- Simplified Roth–Bedert difference-density estimate: under the additional size threshold
`2 * K ^ 2 ≤ |E|`, one obtains `|E|² / (2 * K) ≤ diffPairCount E A`. -/
theorem div_two_mul_le_diffPairCount {A E : Finset ℤ} {K : ℝ}
    (hA : -A = A) (h0 : 0 ∉ A) (hKpos : 0 < K)
    (hK : ∀ x : AddCircle T, 0 ≤ (trigIdempotent A x).re + K) (hE : E ⊆ A)
    (hcard : 2 * K ^ 2 ≤ (E.card : ℝ)) :
    (E.card : ℝ) ^ 2 / (2 * K) ≤ (Finset.diffPairCount E A : ℝ) := by
  have hmain := sub_le_diffPairCount hA h0 hKpos hK hE
  have hmul : 2 * K ^ 2 * (E.card : ℝ) ≤ (E.card : ℝ) ^ 2 := by
    calc 2 * K ^ 2 * (E.card : ℝ)
      _ ≤ (E.card : ℝ) * (E.card : ℝ) := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
      _ = (E.card : ℝ) ^ 2 := by ring
  have hhalf : K * (E.card : ℝ) ≤ (E.card : ℝ) ^ 2 / (2 * K) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hdiv : (E.card : ℝ) ^ 2 / K - (E.card : ℝ) ^ 2 / (2 * K) = (E.card : ℝ) ^ 2 / (2 * K) := by
    have hKne : K ≠ 0 := hKpos.ne'
    field_simp [hKne]
    ring
  linarith

end RothBedert

/-! ### Part 4: Parameterized Asymmetric-Boundary Bound Predicates and Witnesses -/

section AsymmetricBoundaryBound

/-- A finite integer frequency set `A : Finset ℤ` satisfies the asymmetric-boundary bound with
exponent `α` and constant `C₀` if, for every `K > 0` with `0 ≤ (trigIdempotent A x).re + K` on
`UnitAddCircle` and every nonzero shift `t ≠ 0`, `|(asymmetricBoundary A t)| ≤ C₀ * K ^ α`. -/
def HasAsymmetricBoundaryBoundAt (A : Finset ℤ) (α C₀ : ℝ) : Prop :=
  ∀ (K : ℝ), 0 < K → (∀ x : UnitAddCircle, 0 ≤ (trigIdempotent A x).re + K) →
    ∀ (t : ℤ), t ≠ 0 → ((Finset.asymmetricBoundary A t).card : ℝ) ≤ C₀ * K ^ α

/-- Definitional characterization of `AddCircle.HasAsymmetricBoundaryBoundAt`. -/
@[simp, grind =]
theorem hasAsymmetricBoundaryBoundAt_iff (A : Finset ℤ) (α C₀ : ℝ) :
    HasAsymmetricBoundaryBoundAt A α C₀ ↔
      ∀ (K : ℝ), 0 < K → (∀ x : UnitAddCircle, 0 ≤ (trigIdempotent A x).re + K) →
        ∀ (t : ℤ), t ≠ 0 → ((Finset.asymmetricBoundary A t).card : ℝ) ≤ C₀ * K ^ α :=
  Iff.rfl

/-- Nontrivial positive witness on `ℤ`: for every `α ≥ 0`, the symmetric pair `{-1, 1}` satisfies
`HasAsymmetricBoundaryBoundAt {-1, 1} α 1`. -/
theorem hasAsymmetricBoundaryBoundAt_pair (α : ℝ) (hα : 0 ≤ α) :
    HasAsymmetricBoundaryBoundAt ({-1, 1} : Finset ℤ) α 1 := by
  intro K _ hK t ht
  have hsymm : -({-1, 1} : Finset ℤ) = {-1, 1} := by decide
  have h0 : (0 : ℤ) ∉ ({-1, 1} : Finset ℤ) := by decide
  have hne : ({-1, 1} : Finset ℤ).Nonempty := by decide
  have hK1 : 1 ≤ K := one_le_of_re_trigIdempotent_add_nonneg hsymm h0 hne hK
  have hcard : (Finset.asymmetricBoundary ({-1, 1} : Finset ℤ) t).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rw [Finset.mem_asymmetricBoundary_iff_of_neg_eq hsymm] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;> omega
  calc ((Finset.asymmetricBoundary ({-1, 1} : Finset ℤ) t).card : ℝ)
    _ ≤ 1 := by exact_mod_cast hcard
    _ ≤ K ^ α := Real.one_le_rpow hK1 hα
    _ = 1 * K ^ α := (one_mul _).symm

/-- Nontrivial negative witness on `ℤ`: for every `α : ℝ`, the symmetric four-element set
`{-2, -1, 1, 2}` fails `HasAsymmetricBoundaryBoundAt {-2, -1, 1, 2} α 0`. -/
theorem not_hasAsymmetricBoundaryBoundAt_four_zero (α : ℝ) :
    ¬ HasAsymmetricBoundaryBoundAt ({-2, -1, 1, 2} : Finset ℤ) α 0 := by
  intro h
  let A : Finset ℤ := {-2, -1, 1, 2}
  have hsymm : -A = A := by decide
  have h0 : (0 : ℤ) ∉ A := by decide
  have hne : A.Nonempty := by decide
  have hK1 : 1 ≤ negMinReTrigIdempotent (T := 1) A :=
    one_le_negMinReTrigIdempotent hsymm h0 hne
  have hbound := h (negMinReTrigIdempotent (T := 1) A) (by linarith)
    (zero_le_re_trigIdempotent_add_negMin A) 1 one_ne_zero
  rw [Finset.card_asymmetricBoundary_four_one, zero_mul] at hbound
  norm_num at hbound

/-- Uniform asymmetric-boundary bound predicate with exponent `α` and constant `C₀`: every
symmetric, zero-free, nonempty `A : Finset ℤ` satisfies `HasAsymmetricBoundaryBoundAt A α C₀`. -/
def HasAsymmetricBoundaryBound (α C₀ : ℝ) : Prop :=
  ∀ (A : Finset ℤ), -A = A → 0 ∉ A → A.Nonempty → HasAsymmetricBoundaryBoundAt A α C₀

/-- Definitional characterization of `AddCircle.HasAsymmetricBoundaryBound`. -/
@[simp, grind =]
theorem hasAsymmetricBoundaryBound_iff (α C₀ : ℝ) :
    HasAsymmetricBoundaryBound α C₀ ↔
      ∀ (A : Finset ℤ), -A = A → 0 ∉ A → A.Nonempty → HasAsymmetricBoundaryBoundAt A α C₀ :=
  Iff.rfl

/-- Applying `AddCircle.HasAsymmetricBoundaryBound` to a specific symmetric zero-free nonempty
frequency set `A`, admissible shift `K > 0`, and nonzero translate `t ≠ 0`. -/
theorem HasAsymmetricBoundaryBound.card_le {α C₀ : ℝ} (h : HasAsymmetricBoundaryBound α C₀)
    {A : Finset ℤ} (hA : -A = A) (h0 : 0 ∉ A) (hne : A.Nonempty)
    {K : ℝ} (hKpos : 0 < K) (hK : ∀ x : UnitAddCircle, 0 ≤ (trigIdempotent A x).re + K)
    {t : ℤ} (ht : t ≠ 0) :
    ((Finset.asymmetricBoundary A t).card : ℝ) ≤ C₀ * K ^ α :=
  h A hA h0 hne K hKpos hK t ht

/-- Monotonicity of `AddCircle.HasAsymmetricBoundaryBound` in the multiplicative constant `C₀`. -/
theorem HasAsymmetricBoundaryBound.mono_const {α C₀ C₁ : ℝ}
    (h : HasAsymmetricBoundaryBound α C₀) (hC : C₀ ≤ C₁) :
    HasAsymmetricBoundaryBound α C₁ := by
  intro A hA h0 hne K hKpos hK t ht
  exact (h A hA h0 hne K hKpos hK t ht).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hKpos.le α))

/-- Monotonicity of `AddCircle.HasAsymmetricBoundaryBound` in the exponent `α` for nonnegative
constant `C₀ ≥ 0`, using the unconditional lower bound `1 ≤ K`. -/
theorem HasAsymmetricBoundaryBound.mono_exponent {α β C₀ : ℝ}
    (h : HasAsymmetricBoundaryBound α C₀) (hαβ : α ≤ β) (hC₀ : 0 ≤ C₀) :
    HasAsymmetricBoundaryBound β C₀ := by
  intro A hA h0 hne K hKpos hK t ht
  have hK1 : 1 ≤ K := one_le_of_re_trigIdempotent_add_nonneg hA h0 hne hK
  exact (h A hA h0 hne K hKpos hK t ht).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 hαβ) hC₀)

/-- Positivity of the constant `C₀` in any uniform `AddCircle.HasAsymmetricBoundaryBound α C₀`,
witnessed by `{-2, -1, 1, 2}` at shift `1`. -/
theorem HasAsymmetricBoundaryBound.pos {α C₀ : ℝ} (h : HasAsymmetricBoundaryBound α C₀) :
    0 < C₀ := by
  let A : Finset ℤ := {-2, -1, 1, 2}
  have hsymm : -A = A := by decide
  have h0 : (0 : ℤ) ∉ A := by decide
  have hne : A.Nonempty := by decide
  have hK1 : 1 ≤ negMinReTrigIdempotent (T := 1) A :=
    one_le_negMinReTrigIdempotent hsymm h0 hne
  have hKpos : 0 < negMinReTrigIdempotent (T := 1) A := by linarith
  have hbound := h A hsymm h0 hne (negMinReTrigIdempotent (T := 1) A) hKpos
    (zero_le_re_trigIdempotent_add_negMin A) 1 one_ne_zero
  rw [Finset.card_asymmetricBoundary_four_one] at hbound
  have hrpow : 0 < (negMinReTrigIdempotent (T := 1) A) ^ α := Real.rpow_pos_of_pos hKpos α
  by_contra hle
  push Not at hle
  have hnonpos : C₀ * (negMinReTrigIdempotent (T := 1) A) ^ α ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle hrpow.le
  norm_num at hbound
  linarith

/-- Non-tautology witness: for every `α : ℝ`, `HasAsymmetricBoundaryBound α 0` is false. -/
theorem not_hasAsymmetricBoundaryBound_zero (α : ℝ) : ¬ HasAsymmetricBoundaryBound α 0 :=
  fun h ↦ lt_irrefl 0 h.pos

/-- Bedert's quartic asymmetric-boundary bound hypothesis: there exists `C₀ > 0` such that
`HasAsymmetricBoundaryBound 4 C₀` holds. -/
def HasBedertAsymmetricBoundaryBound : Prop :=
  ∃ C₀ > 0, HasAsymmetricBoundaryBound 4 C₀

/-- Definitional characterization of `AddCircle.HasBedertAsymmetricBoundaryBound`. -/
@[simp, grind =]
theorem hasBedertAsymmetricBoundaryBound_iff :
    HasBedertAsymmetricBoundaryBound ↔ ∃ C₀ > 0, HasAsymmetricBoundaryBound 4 C₀ :=
  Iff.rfl

end AsymmetricBoundaryBound

end AddCircle
