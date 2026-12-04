module

public import PaperLib.NumberTheory.NumberField.DedekindHasse
public import PaperLib.NumberTheory.NumberField.ExceptionalUnit
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.NumberField.Norm

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Euclidean Minima and Norm-Euclidean Number Fields

This module develops the Euclidean minimum at a point $M(K, \xi)$, the global Euclidean minimum
$M(K) \in [0, \infty]$, the norm-Euclidean predicate `NumberField.IsNormEuclidean`, and the
integral coset minimum criterion for algebraic number fields:

- **Pointwise Euclidean minimum**: `NumberField.euclideanMinimumAt` defines
  $M(K, \xi) := \inf \{ |\mathrm{N}_{K/\mathbb{Q}}(\xi - \gamma)| : \gamma \in \mathcal{O}_K \}$
  for any field $K$ with `[Algebra ℚ K]` (in particular any `[NumberField K]`). We establish
  nonnegativity, the universal upper bound $M(K, \xi) \le |\mathrm{N}(\xi - \gamma)|$, invariance
  under translation by $\mathcal{O}_K$, vanishing at $\mathcal{O}_K$, invariance under
  multiplication by units $u \in \mathcal{O}_K^\times$ and negation, and attainment of the infimum
  at some $\gamma \in \mathcal{O}_K$ for every $\xi \in K$ when $K$ is a number field.
- **Global Euclidean minimum**: `NumberField.euclideanMinimum` defines
  $M(K) := \sup_{\xi \in K} \mathrm{ENNReal.ofReal}(M(K, \xi)) \in [0, \infty]$, using `ℝ≥0∞` so
  that unbounded families evaluate to $\infty$ rather than the `Real.sSup` default $0$.
- **Norm-Euclidean number fields**: `NumberField.IsNormEuclidean` asserts that every $\xi \in K$
  admits $\gamma \in \mathcal{O}_K$ with $|\mathrm{N}_{K/\mathbb{Q}}(\xi - \gamma)| < 1$. We prove
  the equivalence with $\forall \xi \in K, M(K, \xi) < 1$ via attainment, sufficiency of
  $M(K) < 1$, bridges to `EuclideanDomain.IsEuclideanFunction`, `EuclideanDomain (𝓞 K)`,
  `IsPrincipalIdealRing (𝓞 K)`, `NumberField.classNumber K = 1`, and Lenstra's
  exceptional-sequence criterion `NumberField.isNormEuclidean_of_minkowskiConstant_lt`.
- **Integral coset minimum criterion**: `NumberField.cosetMinNorm` defines
  $m(\alpha + \beta \mathcal{O}_K) := \min \{ |\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha +
  \beta \gamma)| : \gamma \in \mathcal{O}_K \} \in \mathbb{N}$ for
  $\alpha, \beta \in \mathcal{O}_K$.
  We prove attainment, the exact quotient formula
  $M(K, \alpha / \beta) = m(\alpha + \beta \mathcal{O}_K) / |\mathrm{N}(\beta)|$ for
  $\beta \ne 0$, the resulting non-norm-Euclideanity certificate when
  $m(\alpha + \beta \mathcal{O}_K) \ge |\mathrm{N}(\beta)|$, the divisibility characterization
  $m(\alpha + \beta \mathcal{O}_K) = 0 \iff \beta \mid \alpha$, and the least nonzero norm
  evaluation in the principal ideal $\beta \mathcal{O}_K$.
- **Concrete `[Nontrivial]` witnesses**: positive witnesses on $\mathbb{Q}$ (with exact
  evaluations $M(\mathbb{Q}, 1/2) = 1/2$, $M(\mathbb{Q}) \le 1/2$, and $M(\mathbb{Q}) = 1/2$) and
  on $\mathbb{Q}(\sqrt{5})$ (`QuadraticAlgebra ℚ 5 0`), and a negative witness on
  $\mathbb{Q}(\sqrt{-19})$ (`QuadraticAlgebra ℚ (-19) 0`).

## Main declarations

- `NumberField.euclideanMinimumAt`: pointwise Euclidean minimum $M(K, \xi) \in \mathbb{R}$.
- `NumberField.exists_abs_norm_sub_eq_euclideanMinimumAt`: attainment of $M(K, \xi)$ on a number
  field $K$.
- `NumberField.euclideanMinimum`: global Euclidean minimum $M(K) \in \mathbb{R}_{\ge 0}^\infty$.
- `NumberField.IsNormEuclidean`: predicate that $K$ is norm-Euclidean.
- `NumberField.isNormEuclidean_iff_forall_euclideanMinimumAt_lt_one`: equivalence between
  `IsNormEuclidean K` and $\forall \xi \in K, M(K, \xi) < 1$.
- `NumberField.IsNormEuclidean.isEuclideanFunction_natAbs_norm`,
  `NumberField.IsNormEuclidean.toEuclideanDomain`,
  `NumberField.IsNormEuclidean.isPrincipalIdealRing`,
  `NumberField.IsNormEuclidean.classNumber_eq_one`: structural bridges to Euclidean domains, PIDs,
  and $h_K = 1$.
- `NumberField.isNormEuclidean_of_minkowskiConstant_lt`: bridge from Lenstra's exceptional-sequence
  criterion.
- `NumberField.cosetMinNorm`, `NumberField.euclideanMinimumAt_div_eq`,
  `NumberField.one_le_euclideanMinimum_of_cosetMinNorm_ge`,
  `NumberField.not_isNormEuclidean_of_cosetMinNorm_ge`,
  `NumberField.cosetMinNorm_eq_zero_iff_dvd`,
  `NumberField.sInf_natAbs_norm_span_singleton_ne_zero`: integral coset minimum criterion and
  zero-coset guard.
- `NumberField.isNormEuclidean_rat`, `NumberField.euclideanMinimumAt_rat_half`,
  `NumberField.euclideanMinimum_rat_le_half`, `NumberField.euclideanMinimum_rat`,
  `NumberField.isNormEuclidean_quadratic_five`,
  `NumberField.not_isNormEuclidean_quadratic_neg_nineteen`: concrete positive and negative
  witnesses.
-/

@[expose] public section

open scoped NumberField ENNReal

namespace NumberField

/-! ### Pointwise Euclidean minimum -/

section PointwiseDefs

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- The *pointwise Euclidean minimum* of a field $K$ over $\mathbb{Q}$ at $\xi \in K$:
\[
  M(K, \xi) := \inf \bigl\{ |\mathrm{N}_{K/\mathbb{Q}}(\xi - \gamma)| \;\big|\;
    \gamma \in \mathcal{O}_K \bigr\} \in \mathbb{R}.
\] -/
noncomputable def euclideanMinimumAt (ξ : K) : ℝ :=
  sInf {x : ℝ | ∃ γ : 𝓞 K, x = |(Algebra.norm ℚ (ξ - (γ : K)) : ℝ)|}

/-- Definitional formula for `NumberField.euclideanMinimumAt`. -/
lemma euclideanMinimumAt_def (ξ : K) :
    euclideanMinimumAt K ξ =
      sInf {x : ℝ | ∃ γ : 𝓞 K, x = |(Algebra.norm ℚ (ξ - (γ : K)) : ℝ)|} :=
  rfl

/-- The pointwise Euclidean minimum $M(K, \xi)$ is nonnegative for every $\xi \in K$. -/
theorem euclideanMinimumAt_nonneg (ξ : K) : 0 ≤ euclideanMinimumAt K ξ := by
  rw [euclideanMinimumAt_def]
  exact Real.sInf_nonneg fun x ⟨γ, hx⟩ ↦ hx ▸ abs_nonneg _

/-- For every $\xi \in K$ and $\gamma \in \mathcal{O}_K$, we have
$M(K, \xi) \le |\mathrm{N}_{K/\mathbb{Q}}(\xi - \gamma)|$. -/
theorem euclideanMinimumAt_le_abs_norm_sub (ξ : K) (γ : 𝓞 K) :
    euclideanMinimumAt K ξ ≤ |(Algebra.norm ℚ (ξ - (γ : K)) : ℝ)| := by
  rw [euclideanMinimumAt_def]
  exact csInf_le ⟨0, fun x ⟨δ, hδ⟩ ↦ hδ ▸ abs_nonneg _⟩ ⟨γ, rfl⟩

/-- Lower-bound characterization of the pointwise Euclidean minimum: $c \le M(K, \xi)$ if and only
if $c \le |\mathrm{N}_{K/\mathbb{Q}}(\xi - \gamma)|$ for all $\gamma \in \mathcal{O}_K$. -/
theorem le_euclideanMinimumAt_iff {ξ : K} {c : ℝ} :
    c ≤ euclideanMinimumAt K ξ ↔ ∀ γ : 𝓞 K, c ≤ |(Algebra.norm ℚ (ξ - (γ : K)) : ℝ)| := by
  constructor
  · intro hc γ
    exact hc.trans (euclideanMinimumAt_le_abs_norm_sub K ξ γ)
  · intro h
    rw [euclideanMinimumAt_def]
    refine le_csInf ⟨|(Algebra.norm ℚ (ξ - ((0 : 𝓞 K) : K)) : ℝ)|, 0, rfl⟩ ?_
    rintro x ⟨γ, rfl⟩
    exact h γ

/-- Translation invariance of the pointwise Euclidean minimum under addition of an algebraic
integer $\gamma_0 \in \mathcal{O}_K$: $M(K, \xi + \gamma_0) = M(K, \xi)$. -/
@[simp]
theorem euclideanMinimumAt_add_int (ξ : K) (γ₀ : 𝓞 K) :
    euclideanMinimumAt K (ξ + (γ₀ : K)) = euclideanMinimumAt K ξ := by
  rw [euclideanMinimumAt_def, euclideanMinimumAt_def]
  congr 1
  ext x
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨γ - γ₀, ?_⟩
    have hsub : ξ + (γ₀ : K) - (γ : K) = ξ - ((γ - γ₀ : 𝓞 K) : K) := by
      simp only [← RingOfIntegers.coe_eq_algebraMap, map_sub]
      ring
    rw [hsub]
  · rintro ⟨γ, rfl⟩
    refine ⟨γ + γ₀, ?_⟩
    have hsub : ξ - (γ : K) = ξ + (γ₀ : K) - ((γ + γ₀ : 𝓞 K) : K) := by
      simp only [← RingOfIntegers.coe_eq_algebraMap, map_add]
      ring
    rw [hsub]

/-- Translation invariance of the pointwise Euclidean minimum under subtraction of an algebraic
integer $\gamma_0 \in \mathcal{O}_K$: $M(K, \xi - \gamma_0) = M(K, \xi)$. -/
@[simp]
theorem euclideanMinimumAt_sub_int (ξ : K) (γ₀ : 𝓞 K) :
    euclideanMinimumAt K (ξ - (γ₀ : K)) = euclideanMinimumAt K ξ := by
  have h : ξ - (γ₀ : K) = ξ + ((-γ₀ : 𝓞 K) : K) := by
    simp only [← RingOfIntegers.coe_eq_algebraMap, map_neg, sub_eq_add_neg]
  rw [h, euclideanMinimumAt_add_int]

end PointwiseDefs

/-! ### Coset minimum norm -/

section CosetDefs

variable {K : Type*} [Field K]

/-- The *coset minimum norm* $m(\alpha + \beta \mathcal{O}_K) \in \mathbb{N}$ of an integral
coset $\alpha + \beta \mathcal{O}_K \subseteq \mathcal{O}_K$:
\[
  m(\alpha + \beta \mathcal{O}_K) :=
    \min \bigl\{ |\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha + \beta \gamma)| \;\big|\;
      \gamma \in \mathcal{O}_K \bigr\}.
\] -/
noncomputable def cosetMinNorm (α β : 𝓞 K) : ℕ :=
  sInf {n : ℕ | ∃ γ : 𝓞 K, n = (Algebra.norm ℤ (α + β * γ)).natAbs}

/-- Definitional formula for `NumberField.cosetMinNorm`. -/
lemma cosetMinNorm_def (α β : 𝓞 K) :
    cosetMinNorm α β = sInf {n : ℕ | ∃ γ : 𝓞 K, n = (Algebra.norm ℤ (α + β * γ)).natAbs} :=
  rfl

/-- Attainment of the coset minimum norm: there exists $\gamma \in \mathcal{O}_K$ such that
$|\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha + \beta \gamma)| =
m(\alpha + \beta \mathcal{O}_K)$. -/
theorem exists_mem_coset_natAbs_norm_eq_cosetMinNorm (α β : 𝓞 K) :
    ∃ γ : 𝓞 K, (Algebra.norm ℤ (α + β * γ)).natAbs = cosetMinNorm α β := by
  have hne : {n : ℕ | ∃ γ : 𝓞 K, n = (Algebra.norm ℤ (α + β * γ)).natAbs}.Nonempty :=
    ⟨(Algebra.norm ℤ (α + β * 0)).natAbs, 0, rfl⟩
  obtain ⟨γ, hγ⟩ := Nat.sInf_mem hne
  exact ⟨γ, hγ.symm⟩

/-- Upper bound for `NumberField.cosetMinNorm`: for every $\gamma \in \mathcal{O}_K$,
$m(\alpha + \beta \mathcal{O}_K) \le
|\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha + \beta \gamma)|$. -/
theorem cosetMinNorm_le (α β γ : 𝓞 K) :
    cosetMinNorm α β ≤ (Algebra.norm ℤ (α + β * γ)).natAbs :=
  Nat.sInf_le ⟨γ, rfl⟩

/-- Lower-bound characterization of `NumberField.cosetMinNorm`:
$n \le m(\alpha + \beta \mathcal{O}_K)$ if and only if
$n \le |\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha + \beta \gamma)|$ for every
$\gamma \in \mathcal{O}_K$. -/
theorem le_cosetMinNorm_iff {α β : 𝓞 K} {n : ℕ} :
    n ≤ cosetMinNorm α β ↔ ∀ γ : 𝓞 K, n ≤ (Algebra.norm ℤ (α + β * γ)).natAbs := by
  constructor
  · intro hn γ
    exact hn.trans (cosetMinNorm_le α β γ)
  · intro h
    obtain ⟨γ, hγ⟩ := exists_mem_coset_natAbs_norm_eq_cosetMinNorm α β
    exact hγ ▸ h γ

end CosetDefs

/-! ### Unit invariance, coset criterion, and attainment on number fields -/

section CosetAndAttainment

variable {K : Type*} [Field K] [NumberField K]

private lemma abs_norm_unit_eq_one (u : (𝓞 K)ˣ) :
    |(Algebra.norm ℚ ((u : 𝓞 K) : K) : ℝ)| = 1 := by
  have habsZ : |Algebra.norm ℤ (u : 𝓞 K)| = 1 :=
    Int.isUnit_iff_abs_eq.mp ((Units.isUnit u).map (Algebra.norm ℤ))
  rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, habsZ, Int.cast_one]

private lemma abs_norm_coe_eq_natAbs (α : 𝓞 K) :
    |(Algebra.norm ℚ (α : K) : ℝ)| = ((Algebra.norm ℤ α).natAbs : ℝ) := by
  rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]

private lemma norm_div_eq (x : K) {y : K} (hy : y ≠ 0) :
    Algebra.norm ℚ (x / y) = Algebra.norm ℚ x / Algebra.norm ℚ y := by
  have hny : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  rw [eq_div_iff hny, ← map_mul, div_mul_cancel₀ _ hy]

/-- At any algebraic integer $\gamma \in \mathcal{O}_K$ of a number field $K$, the pointwise
Euclidean minimum vanishes: $M(K, \gamma) = 0$. -/
@[simp]
theorem euclideanMinimumAt_int (γ : 𝓞 K) : euclideanMinimumAt K (γ : K) = 0 := by
  refine le_antisymm ?_ (euclideanMinimumAt_nonneg K (γ : K))
  have h := euclideanMinimumAt_le_abs_norm_sub K (γ : K) γ
  simpa [sub_self, Algebra.norm_zero] using h

/-- At $0 \in K$ in a number field $K$, the pointwise Euclidean minimum vanishes:
$M(K, 0) = 0$. -/
@[simp]
theorem euclideanMinimumAt_zero : euclideanMinimumAt K 0 = 0 := by
  simpa only [← RingOfIntegers.coe_eq_algebraMap, map_zero] using
    euclideanMinimumAt_int (0 : 𝓞 K)

/-- Invariance of the pointwise Euclidean minimum under multiplication by any unit
$u \in \mathcal{O}_K^\times$: $M(K, u \xi) = M(K, \xi)$. -/
@[simp]
theorem euclideanMinimumAt_unit_mul (u : (𝓞 K)ˣ) (ξ : K) :
    euclideanMinimumAt K (((u : 𝓞 K) : K) * ξ) = euclideanMinimumAt K ξ := by
  have hu_inv : ((u : 𝓞 K) : K) * ((↑u⁻¹ : 𝓞 K) : K) = 1 := by
    simpa only [map_mul, map_one, RingOfIntegers.coe_eq_algebraMap] using
      congrArg (algebraMap (𝓞 K) K) (Units.mul_inv u)
  have hunorm : |(Algebra.norm ℚ ((u : 𝓞 K) : K) : ℝ)| = 1 := abs_norm_unit_eq_one u
  rw [euclideanMinimumAt_def, euclideanMinimumAt_def]
  congr 1
  ext x
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨(↑u⁻¹ : 𝓞 K) * γ, ?_⟩
    have hmul : ((u : 𝓞 K) : K) * (ξ - (((↑u⁻¹ : 𝓞 K) * γ : 𝓞 K) : K)) =
        ((u : 𝓞 K) : K) * ξ - (γ : K) := by
      simp only [← RingOfIntegers.coe_eq_algebraMap, map_mul]
      calc ((u : 𝓞 K) : K) * (ξ - ((↑u⁻¹ : 𝓞 K) : K) * (γ : K))
          = ((u : 𝓞 K) : K) * ξ - (((u : 𝓞 K) : K) * ((↑u⁻¹ : 𝓞 K) : K)) * (γ : K) := by ring
        _ = ((u : 𝓞 K) : K) * ξ - (γ : K) := by rw [hu_inv, one_mul]
    rw [← hmul, map_mul, Rat.cast_mul, abs_mul, hunorm, one_mul]
  · rintro ⟨γ, rfl⟩
    refine ⟨(u : 𝓞 K) * γ, ?_⟩
    have hmul : ((u : 𝓞 K) : K) * (ξ - (γ : K)) =
        ((u : 𝓞 K) : K) * ξ - (((u : 𝓞 K) * γ : 𝓞 K) : K) := by
      simp only [← RingOfIntegers.coe_eq_algebraMap, map_mul]
      ring
    rw [← hmul, map_mul, Rat.cast_mul, abs_mul, hunorm, one_mul]

/-- Negation invariance of the pointwise Euclidean minimum: $M(K, -\xi) = M(K, \xi)$. -/
@[simp]
theorem euclideanMinimumAt_neg (ξ : K) : euclideanMinimumAt K (-ξ) = euclideanMinimumAt K ξ := by
  have h := euclideanMinimumAt_unit_mul (-1 : (𝓞 K)ˣ) ξ
  simpa only [Units.val_neg, Units.val_one, ← RingOfIntegers.coe_eq_algebraMap, map_neg, map_one,
    neg_one_mul] using h

/-- **Coset Minimum Criterion**: for $\alpha, \beta \in \mathcal{O}_K$ with $\beta \ne 0$, the
pointwise Euclidean minimum at $\alpha / \beta \in K$ equals the exact rational ratio
\[
  M\!\left(K, \frac{\alpha}{\beta}\right)
    = \frac{m(\alpha + \beta \mathcal{O}_K)}{|\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\beta)|}.
\] -/
theorem euclideanMinimumAt_div_eq {α β : 𝓞 K} (hβ : β ≠ 0) :
    euclideanMinimumAt K ((α : K) / (β : K)) =
      (cosetMinNorm α β : ℝ) / ((Algebra.norm ℤ β).natAbs : ℝ) := by
  have hβK : (β : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hβ
  have hNβ_pos : 0 < ((Algebra.norm ℤ β).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hβ))
  have hquot : ∀ γ : 𝓞 K,
      |(Algebra.norm ℚ ((α : K) / (β : K) - (γ : K)) : ℝ)| =
        ((Algebra.norm ℤ (α + β * (-γ))).natAbs : ℝ) / ((Algebra.norm ℤ β).natAbs : ℝ) := by
    intro γ
    have hdiff : (α : K) / (β : K) - (γ : K) = ((α + β * (-γ) : 𝓞 K) : K) / (β : K) := by
      simp only [← RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_neg]
      field_simp [hβK]
      ring
    rw [hdiff, norm_div_eq _ hβK, Rat.cast_div, abs_div, abs_norm_coe_eq_natAbs,
      abs_norm_coe_eq_natAbs]
  apply le_antisymm
  · obtain ⟨γ, hγ⟩ := exists_mem_coset_natAbs_norm_eq_cosetMinNorm α β
    have hle := euclideanMinimumAt_le_abs_norm_sub K ((α : K) / (β : K)) (-γ)
    rw [hquot (-γ), neg_neg, hγ] at hle
    exact hle
  · rw [le_euclideanMinimumAt_iff]
    intro γ
    rw [hquot γ]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cosetMinNorm_le α β (-γ))) hNβ_pos.le

/-- **Attainment of the pointwise Euclidean minimum**: for every element $\xi$ of a number field
$K$, there exists an algebraic integer $\gamma \in \mathcal{O}_K$ realizing $M(K, \xi)$, i.e.
$|\mathrm{N}_{K/\mathbb{Q}}(\xi - \gamma)| = M(K, \xi)$. -/
theorem exists_abs_norm_sub_eq_euclideanMinimumAt (ξ : K) :
    ∃ γ : 𝓞 K, |(Algebra.norm ℚ (ξ - (γ : K)) : ℝ)| = euclideanMinimumAt K ξ := by
  obtain ⟨⟨α, β, hβmem⟩, hξ⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) ξ
  have hβ0 : β ≠ 0 := nonZeroDivisors.ne_zero hβmem
  have hβK : (β : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hβ0
  have hξ_eq : ξ = (α : K) / (β : K) := by
    rw [eq_div_iff hβK]
    simpa only [RingOfIntegers.coe_eq_algebraMap] using hξ
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_coset_natAbs_norm_eq_cosetMinNorm α β
  refine ⟨-γ₀, ?_⟩
  rw [hξ_eq, euclideanMinimumAt_div_eq hβ0]
  have hdiff : (α : K) / (β : K) - ((-γ₀ : 𝓞 K) : K) =
      ((α + β * γ₀ : 𝓞 K) : K) / (β : K) := by
    simp only [← RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_neg]
    field_simp [hβK]
    ring
  rw [hdiff, norm_div_eq _ hβK, Rat.cast_div, abs_div, abs_norm_coe_eq_natAbs,
    abs_norm_coe_eq_natAbs, hγ₀]

/-- The coset minimum norm $m(\alpha + \beta \mathcal{O}_K)$ vanishes if and only if
$\beta \mid \alpha$ in $\mathcal{O}_K$. -/
@[simp, grind =]
theorem cosetMinNorm_eq_zero_iff_dvd {α β : 𝓞 K} : cosetMinNorm α β = 0 ↔ β ∣ α := by
  constructor
  · intro h0
    obtain ⟨γ, hγ⟩ := exists_mem_coset_natAbs_norm_eq_cosetMinNorm α β
    rw [h0, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff] at hγ
    exact ⟨-γ, by linear_combination hγ⟩
  · rintro ⟨q, rfl⟩
    refine Nat.eq_zero_of_le_zero ?_
    have hle := cosetMinNorm_le (β * q) β (-q)
    simpa [mul_neg, add_neg_cancel] using hle

/-- If $\beta \nmid \alpha$ in $\mathcal{O}_K$, then the coset minimum norm is strictly positive:
$0 < m(\alpha + \beta \mathcal{O}_K)$. -/
theorem cosetMinNorm_pos_of_not_dvd {α β : 𝓞 K} (h : ¬ β ∣ α) : 0 < cosetMinNorm α β :=
  Nat.pos_of_ne_zero (mt cosetMinNorm_eq_zero_iff_dvd.mp h)

/-- If $\beta \in \mathcal{O}_K^\times$ is a unit, then $\beta \mathcal{O}_K = \mathcal{O}_K$ and
$m(\alpha + \beta \mathcal{O}_K) = 0$ for every $\alpha \in \mathcal{O}_K$. -/
theorem cosetMinNorm_eq_zero_of_isUnit (α : 𝓞 K) {β : 𝓞 K} (hβ : IsUnit β) :
    cosetMinNorm α β = 0 :=
  cosetMinNorm_eq_zero_iff_dvd.mpr hβ.dvd

/-- The least nonzero absolute integer norm attained in the principal ideal $\beta \mathcal{O}_K$
for $\beta \ne 0$ equals $|\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\beta)|$. -/
theorem sInf_natAbs_norm_span_singleton_ne_zero {β : 𝓞 K} (hβ : β ≠ 0) :
    sInf {n : ℕ | ∃ x ∈ Ideal.span ({β} : Set (𝓞 K)), x ≠ 0 ∧ n = (Algebra.norm ℤ x).natAbs} =
      (Algebra.norm ℤ β).natAbs := by
  have hne : {n : ℕ | ∃ x ∈ Ideal.span ({β} : Set (𝓞 K)),
      x ≠ 0 ∧ n = (Algebra.norm ℤ x).natAbs}.Nonempty :=
    ⟨(Algebra.norm ℤ β).natAbs, β, Ideal.mem_span_singleton_self β, hβ, rfl⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨β, Ideal.mem_span_singleton_self β, hβ, rfl⟩
  · obtain ⟨x, hxI, hx0, hxeq⟩ := Nat.sInf_mem hne
    obtain ⟨γ, rfl⟩ := Ideal.mem_span_singleton.mp hxI
    have hγ0 : γ ≠ 0 := right_ne_zero_of_mul hx0
    rw [hxeq, map_mul, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hγ0))

end CosetAndAttainment

/-! ### Global Euclidean minimum -/

section GlobalMinimum

/-- The *global Euclidean minimum* of a field $K$ over $\mathbb{Q}$, valued in
$\mathbb{R}_{\ge 0}^\infty$ so that unbounded pointwise minima evaluate to $\infty$ rather than
the `Real.sSup` default $0$:
\[
  M(K) := \sup_{\xi \in K} M(K, \xi) \in [0, \infty].
\] -/
noncomputable def euclideanMinimum (K : Type*) [Field K] [Algebra ℚ K] : ℝ≥0∞ :=
  ⨆ ξ : K, ENNReal.ofReal (euclideanMinimumAt K ξ)

/-- Definitional formula for `NumberField.euclideanMinimum`. -/
lemma euclideanMinimum_def (K : Type*) [Field K] [Algebra ℚ K] :
    euclideanMinimum K = ⨆ ξ : K, ENNReal.ofReal (euclideanMinimumAt K ξ) :=
  rfl

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Every pointwise Euclidean minimum $M(K, \xi)$ is bounded above by the global Euclidean minimum
$M(K)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem euclideanMinimumAt_le_euclideanMinimum (ξ : K) :
    ENNReal.ofReal (euclideanMinimumAt K ξ) ≤ euclideanMinimum K :=
  le_iSup (fun x : K ↦ ENNReal.ofReal (euclideanMinimumAt K x)) ξ

/-- Upper-bound characterization of `NumberField.euclideanMinimum`: $M(K) \le c$ if and only if
$\mathrm{ENNReal.ofReal}(M(K, \xi)) \le c$ for every $\xi \in K$. -/
theorem euclideanMinimum_le_iff {c : ℝ≥0∞} :
    euclideanMinimum K ≤ c ↔ ∀ ξ : K, ENNReal.ofReal (euclideanMinimumAt K ξ) ≤ c := by
  rw [euclideanMinimum_def, iSup_le_iff]

/-- Lower-bound characterization of `NumberField.euclideanMinimum`: for every $c \in [0, \infty]$,
$c \le M(K)$ if and only if every $b < c$ is exceeded by some
$\mathrm{ENNReal.ofReal}(M(K, \xi))$. -/
theorem le_euclideanMinimum_iff {c : ℝ≥0∞} :
    c ≤ euclideanMinimum K ↔ ∀ b < c, ∃ ξ : K, b < ENNReal.ofReal (euclideanMinimumAt K ξ) := by
  rw [euclideanMinimum_def]
  constructor
  · intro hc b hb
    by_contra h
    push Not at h
    have hle : (⨆ ξ : K, ENNReal.ofReal (euclideanMinimumAt K ξ)) ≤ b := iSup_le h
    exact not_lt_of_ge (hc.trans hle) hb
  · intro h
    refine le_of_forall_lt fun b hb ↦ ?_
    obtain ⟨ξ, hξ⟩ := h b hb
    exact hξ.trans_le (le_iSup (fun x : K ↦ ENNReal.ofReal (euclideanMinimumAt K x)) ξ)

end GlobalMinimum

/-! ### Norm-Euclidean number fields and bridges -/

section IsNormEuclidean

/-- A field $K$ over $\mathbb{Q}$ is *norm-Euclidean* if every $\xi \in K$ admits an algebraic
integer $\gamma \in \mathcal{O}_K$ such that $|\mathrm{N}_{K/\mathbb{Q}}(\xi - \gamma)| < 1$. -/
def IsNormEuclidean (K : Type*) [Field K] [Algebra ℚ K] : Prop :=
  ∀ ξ : K, ∃ γ : 𝓞 K, |(Algebra.norm ℚ (ξ - (γ : K)) : ℝ)| < 1

/-- Definitional equality for `NumberField.IsNormEuclidean`. -/
lemma isNormEuclidean_def (K : Type*) [Field K] [Algebra ℚ K] :
    IsNormEuclidean K = ∀ ξ : K, ∃ γ : 𝓞 K, |(Algebra.norm ℚ (ξ - (γ : K)) : ℝ)| < 1 :=
  rfl

/-- Unfolding equivalence characterizing `NumberField.IsNormEuclidean`. -/
@[simp, grind =]
theorem isNormEuclidean_iff (K : Type*) [Field K] [Algebra ℚ K] :
    IsNormEuclidean K ↔ ∀ ξ : K, ∃ γ : 𝓞 K, |(Algebra.norm ℚ (ξ - (γ : K)) : ℝ)| < 1 :=
  Iff.rfl

variable {K : Type*} [Field K] [NumberField K]

/-- On a number field $K$, norm-Euclideanity is equivalent to the strict pointwise bound
$M(K, \xi) < 1$ for every $\xi \in K$. -/
theorem isNormEuclidean_iff_forall_euclideanMinimumAt_lt_one :
    IsNormEuclidean K ↔ ∀ ξ : K, euclideanMinimumAt K ξ < 1 := by
  constructor
  · intro hK ξ
    obtain ⟨γ, hγ⟩ := hK ξ
    exact (euclideanMinimumAt_le_abs_norm_sub K ξ γ).trans_lt hγ
  · intro hM ξ
    obtain ⟨γ, hγ⟩ := exists_abs_norm_sub_eq_euclideanMinimumAt ξ
    exact ⟨γ, hγ.trans_lt (hM ξ)⟩

/-- If a number field $K$ satisfies $M(K) < 1$ in $\mathbb{R}_{\ge 0}^\infty$, then $K$ is
norm-Euclidean. -/
theorem isNormEuclidean_of_euclideanMinimum_lt_one (h : euclideanMinimum K < 1) :
    IsNormEuclidean K := by
  rw [isNormEuclidean_iff_forall_euclideanMinimumAt_lt_one]
  intro ξ
  have hlt : ENNReal.ofReal (euclideanMinimumAt K ξ) < ENNReal.ofReal 1 := by
    simpa only [ENNReal.ofReal_one] using (euclideanMinimumAt_le_euclideanMinimum ξ).trans_lt h
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hlt

/-- **Coset Lower Bound for $M(K)$**: if $\alpha, \beta \in \mathcal{O}_K$ with $\beta \ne 0$
satisfy $m(\alpha + \beta \mathcal{O}_K) \ge |\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\beta)|$, then
$1 \le M(K)$. -/
theorem one_le_euclideanMinimum_of_cosetMinNorm_ge {α β : 𝓞 K} (hβ : β ≠ 0)
    (hge : (Algebra.norm ℤ β).natAbs ≤ cosetMinNorm α β) :
    1 ≤ euclideanMinimum K := by
  have hNβ_pos : 0 < ((Algebra.norm ℤ β).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hβ))
  have h1 : (1 : ℝ) ≤ euclideanMinimumAt K ((α : K) / (β : K)) := by
    rw [euclideanMinimumAt_div_eq hβ, one_le_div hNβ_pos]
    exact Nat.cast_le.mpr hge
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (euclideanMinimumAt K ((α : K) / (β : K))) :=
        ENNReal.ofReal_le_ofReal h1
    _ ≤ euclideanMinimum K := euclideanMinimumAt_le_euclideanMinimum _

/-- **Coset Obstruction to Norm-Euclideanity**: if $\alpha, \beta \in \mathcal{O}_K$ with
$\beta \ne 0$ satisfy
$m(\alpha + \beta \mathcal{O}_K) \ge |\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\beta)|$, then $K$ is
not norm-Euclidean. -/
theorem not_isNormEuclidean_of_cosetMinNorm_ge {α β : 𝓞 K} (hβ : β ≠ 0)
    (hge : (Algebra.norm ℤ β).natAbs ≤ cosetMinNorm α β) :
    ¬ IsNormEuclidean K := by
  rw [isNormEuclidean_iff_forall_euclideanMinimumAt_lt_one]
  intro hlt
  have hNβ_pos : 0 < ((Algebra.norm ℤ β).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hβ))
  have h1 : (1 : ℝ) ≤ euclideanMinimumAt K ((α : K) / (β : K)) := by
    rw [euclideanMinimumAt_div_eq hβ, one_le_div hNβ_pos]
    exact Nat.cast_le.mpr hge
  exact not_lt_of_ge h1 (hlt ((α : K) / (β : K)))

/-- If $K$ is a norm-Euclidean number field, then the absolute integer norm
$\alpha \mapsto |\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha)|$ is a Euclidean function on
$\mathcal{O}_K$. -/
theorem IsNormEuclidean.isEuclideanFunction_natAbs_norm (hK : IsNormEuclidean K) :
    EuclideanDomain.IsEuclideanFunction (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs) := by
  rw [EuclideanDomain.isEuclideanFunction_iff_forall]
  intro α β hβ
  have hβK : (β : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hβ
  obtain ⟨q, hq⟩ := hK ((α : K) / (β : K))
  have hqQ : |Algebra.norm ℚ ((α : K) / (β : K) - (q : K))| < 1 := by
    rwa [← Rat.cast_abs, ← Rat.cast_one, Rat.cast_lt] at hq
  refine ⟨q, α - q * β, by ring, Or.inr ?_⟩
  have hdiff : ((α - q * β : 𝓞 K) : K) = (β : K) * ((α : K) / (β : K) - (q : K)) := by
    simp only [← RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul]
    rw [mul_sub, mul_div_cancel₀ _ hβK, mul_comm]
  have hnormK : |Algebra.norm ℚ ((α - q * β : 𝓞 K) : K)| < |Algebra.norm ℚ (β : K)| := by
    rw [hdiff, map_mul, abs_mul]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hqQ
      (abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hβK))
  rwa [← Algebra.coe_norm_int, ← Algebra.coe_norm_int, ← Int.cast_abs, ← Int.cast_abs,
    Int.cast_lt, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.ofNat_lt] at hnormK

/-- Every norm-Euclidean number field $K$ equips $\mathcal{O}_K$ with a `EuclideanDomain`
structure whose remainder relation is strictly decreasing in
$|\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\cdot)|$. -/
@[instance_reducible]
noncomputable def IsNormEuclidean.toEuclideanDomain (hK : IsNormEuclidean K) :
    EuclideanDomain (𝓞 K) :=
  let f : 𝓞 K → ℕ := fun α ↦ (Algebra.norm ℤ α).natAbs
  have hdiv : ∀ (a : 𝓞 K) {b : 𝓞 K}, b ≠ 0 → ∃ q r : 𝓞 K, b * q + r = a ∧ f r < f b :=
    fun a {b} hb ↦ by
      obtain ⟨q, r, hqr, rfl | hlt⟩ := hK.isEuclideanFunction_natAbs_norm.exists_div_mod a hb
      · refine ⟨q, 0, by rw [hqr, mul_comm], ?_⟩
        simpa only [f, Algebra.norm_zero, Int.natAbs_zero, Int.natAbs_pos] using
          (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 K)).mpr hb
      · exact ⟨q, r, by rw [hqr, mul_comm], hlt⟩
  { quotient := fun a b ↦ by classical exact if hb : b = 0 then 0 else (hdiv a hb).choose
    quotient_zero := fun _ ↦ by simp
    remainder := fun a b ↦ by
      classical exact if hb : b = 0 then a else (hdiv a hb).choose_spec.choose
    quotient_mul_add_remainder_eq := fun a b ↦ by
      classical
      by_cases hb : b = 0
      · simp [hb]
      · simp only [hb, ↓reduceDIte]
        exact (hdiv a hb).choose_spec.choose_spec.1
    r := fun a b ↦ (Algebra.norm ℤ a).natAbs < (Algebra.norm ℤ b).natAbs
    r_wellFounded := InvImage.wf (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs) wellFounded_lt
    remainder_lt := fun a {b} hb ↦ by
      classical simp only [hb, ↓reduceDIte]
      exact (hdiv a hb).choose_spec.choose_spec.2
    mul_left_not_lt := fun a {b} hb ↦ by
      simp only [not_lt, map_mul, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _
        (Int.natAbs_pos.mpr ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 K)).mpr hb)) }

/-- The ring of integers $\mathcal{O}_K$ of any norm-Euclidean number field $K$ is a principal
ideal domain. -/
theorem IsNormEuclidean.isPrincipalIdealRing (hK : IsNormEuclidean K) :
    IsPrincipalIdealRing (𝓞 K) :=
  let _ : EuclideanDomain (𝓞 K) := hK.toEuclideanDomain
  inferInstance

/-- Every norm-Euclidean number field $K$ has class number $h_K = 1$. -/
theorem IsNormEuclidean.classNumber_eq_one (hK : IsNormEuclidean K) :
    NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr hK.isPrincipalIdealRing

/-- **Bridge from Lenstra's exceptional-sequence criterion**: if $\mathcal{O}_K$ admits an
exceptional sequence of length $m > M_K$, then $K$ is norm-Euclidean. -/
theorem isNormEuclidean_of_minkowskiConstant_lt {m : ℕ} {ω : Fin m → 𝓞 K}
    (hω : Ring.IsExceptionalSeq ω) (hm : minkowskiConstant K < (m : ℝ)) :
    IsNormEuclidean K :=
  exists_norm_sub_lt_one_of_minkowskiConstant_lt hω hm

end IsNormEuclidean

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

private lemma abs_rat_sub_round_le_half (ξ : ℚ) :
    |((ξ - ((round ξ : ℤ) : ℚ) : ℚ) : ℝ)| ≤ 1 / 2 := by
  have h : |ξ - ((round ξ : ℤ) : ℚ)| ≤ 1 / 2 := abs_sub_round ξ
  have hR : ((|ξ - ((round ξ : ℤ) : ℚ)| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr h
  simpa [Rat.cast_abs] using hR

/-- For every rational number $\xi \in \mathbb{Q}$, $M(\mathbb{Q}, \xi) \le 1 / 2$. -/
theorem euclideanMinimumAt_rat_le_half (ξ : ℚ) : euclideanMinimumAt ℚ ξ ≤ 1 / 2 := by
  let γ : 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm (round ξ)
  have hle := euclideanMinimumAt_le_abs_norm_sub ℚ ξ γ
  have hcoe : (γ : ℚ) = ((round ξ : ℤ) : ℚ) := Rat.ringOfIntegersEquiv_symm_apply_coe (round ξ)
  have hnorm : Algebra.norm ℚ (ξ - (γ : ℚ)) = ξ - ((round ξ : ℤ) : ℚ) := by
    rw [Algebra.norm_self, MonoidHom.id_apply, hcoe]
  rw [hnorm] at hle
  exact hle.trans (abs_rat_sub_round_le_half ξ)

/-- Exact evaluation $M(\mathbb{Q}, 1 / 2) = 1 / 2$. -/
theorem euclideanMinimumAt_rat_half : euclideanMinimumAt ℚ (1 / 2 : ℚ) = 1 / 2 := by
  apply le_antisymm (euclideanMinimumAt_rat_le_half (1 / 2 : ℚ))
  rw [le_euclideanMinimumAt_iff]
  intro γ
  let k : ℤ := Rat.ringOfIntegersEquiv γ
  have hcoe : (γ : ℚ) = (k : ℚ) := by
    simpa only [RingOfIntegers.coe_eq_algebraMap] using (Rat.ringOfIntegersEquiv_apply_coe γ).symm
  have hnorm : Algebra.norm ℚ ((1 / 2 : ℚ) - (γ : ℚ)) = (1 / 2 : ℚ) - (k : ℚ) := by
    rw [Algebra.norm_self, MonoidHom.id_apply, hcoe]
  rw [hnorm]
  have hcast : (((1 / 2 : ℚ) - (k : ℚ) : ℚ) : ℝ) = (1 - 2 * (k : ℝ)) / 2 := by
    push_cast
    ring
  rw [hcast, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : (1 : ℝ) ≤ |1 - 2 * (k : ℝ)| := by
    have hk : 1 ≤ |1 - 2 * k| := by
      have hne : 1 - 2 * k ≠ 0 := by omega
      exact Int.one_le_abs hne
    have hkr : ((1 : ℤ) : ℝ) ≤ ((|1 - 2 * k| : ℤ) : ℝ) := Int.cast_le.mpr hk
    simpa [Int.cast_abs] using hkr
  linarith

/-- The global Euclidean minimum of $\mathbb{Q}$ satisfies $M(\mathbb{Q}) \le 1 / 2$. -/
theorem euclideanMinimum_rat_le_half : euclideanMinimum ℚ ≤ 1 / 2 := by
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [← hhalf, euclideanMinimum_le_iff]
  exact fun ξ ↦ ENNReal.ofReal_le_ofReal (euclideanMinimumAt_rat_le_half ξ)

/-- Exact evaluation of the global Euclidean minimum of $\mathbb{Q}$: $M(\mathbb{Q}) = 1 / 2$. -/
theorem euclideanMinimum_rat : euclideanMinimum ℚ = 1 / 2 := by
  refine le_antisymm euclideanMinimum_rat_le_half ?_
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hhalf, ← euclideanMinimumAt_rat_half]
  exact euclideanMinimumAt_le_euclideanMinimum (1 / 2 : ℚ)

/-- Positive witness: the rational number field $\mathbb{Q}$ is norm-Euclidean. -/
theorem isNormEuclidean_rat : IsNormEuclidean ℚ := by
  rw [isNormEuclidean_iff_forall_euclideanMinimumAt_lt_one]
  intro ξ
  exact (euclideanMinimumAt_rat_le_half ξ).trans_lt (by norm_num)

/-- Positive witness: $\mathbb{Q}(\sqrt{5})$ (`QuadraticAlgebra ℚ 5 0`) is norm-Euclidean,
established directly from Lenstra's exceptional-sequence criterion. -/
theorem isNormEuclidean_quadratic_five : IsNormEuclidean (QuadraticAlgebra ℚ 5 0) :=
  isNormEuclidean_of_minkowskiConstant_lt isExceptionalSeq_goldenRatioInt
    (by exact_mod_cast minkowskiConstant_sqrtFive_lt_four)

open scoped QuadraticAlgebra in
/-- Negative witness: $\mathbb{Q}(\sqrt{-19})$ (`QuadraticAlgebra ℚ (-19) 0`) is not
norm-Euclidean, since $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ admits no Euclidean function. -/
theorem not_isNormEuclidean_quadratic_neg_nineteen :
    ¬ IsNormEuclidean (QuadraticAlgebra ℚ (-19) 0) := fun h ↦
  QuadraticAlgebra.not_exists_isEuclideanFunction_neg_nineteen
    ⟨_, h.isEuclideanFunction_natAbs_norm⟩

end Witnesses

end NumberField
