module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Fourier Analysis and Weyl Equidistribution on the Multi-Dimensional Unit Torus

This module develops multi-dimensional harmonic analysis, Weyl's exponential-sum equidistribution
criterion, topological density of equidistributed orbits, and non-collinear integer hyperplane
wall-crossing on the compact unit torus `UnitAddTorus d = (d → AddCircle (1 : ℝ))`, following
H. Weyl (1916), L. Kuipers and H. Niederreiter (1974), B. Ferrero and L. C. Washington (1979),
and L. C. Washington, *Introduction to Cyclotomic Fields* (GTM 83, 2nd ed., §7.5, Proposition
7.12). All theorems are proved unconditionally under standard Lean axioms.

## Main declarations

* `Iwasawa.WeylTorusEquidistribution.torusHaar`,
  `Iwasawa.WeylTorusEquidistribution.isProbabilityMeasure_torusHaar`,
  `Iwasawa.WeylTorusEquidistribution.isOpenPosMeasure_torusHaar`: normalized product Haar
  probability measure on `UnitAddTorus d` and strict positivity on non-empty open sets.
* `Iwasawa.WeylTorusEquidistribution.integral_mFourier_zero`,
  `Iwasawa.WeylTorusEquidistribution.integral_mFourier_of_ne_zero`: Fourier character
  orthogonality on `UnitAddTorus d`.
* `Iwasawa.WeylTorusEquidistribution.weylCesaro`,
  `Iwasawa.WeylTorusEquidistribution.IsEquidistributedOnTorus`,
  `Iwasawa.WeylTorusEquidistribution.isEquidistributedOnTorus_iff_complex`,
  `Iwasawa.WeylTorusEquidistribution.isEquidistributedOnTorus_iff_weylCesaro`: Cesàro exponential
  averages and the multi-dimensional Weyl criterion.
* `Iwasawa.WeylTorusEquidistribution.IsEquidistributedOnTorus.infinite_mem_of_isOpen`,
  `Iwasawa.WeylTorusEquidistribution.IsEquidistributedOnTorus.denseRange`: infinitely many visits
  to non-empty open sets and topological density of equidistributed orbits.
* `Iwasawa.WeylTorusEquidistribution.evalIntRow`,
  `Iwasawa.WeylTorusEquidistribution.torusOpenSector`,
  `Iwasawa.WeylTorusEquidistribution.exists_torus_open_wall_crossing`,
  `Iwasawa.WeylTorusEquidistribution.kroneckerSqrtTwoOrbit`: non-collinear integer hyperplane
  wall-crossing and concrete classical producers and sharpness counterexamples.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace Iwasawa.WeylTorusEquidistribution

/-! ### 1. Normalized Torus Haar Measure and Character Orthogonality -/

/-- The normalized Borel Haar measure on the `d`-dimensional additive unit torus
`UnitAddTorus d = (d → AddCircle (1 : ℝ))`, constructed as the finite product of
`AddCircle.haarAddCircle` across coordinates `i : d`. -/
noncomputable def torusHaar (d : Type*) [Fintype d] :
    MeasureTheory.Measure (UnitAddTorus d) :=
  MeasureTheory.Measure.pi (fun _ : d ↦ AddCircle.haarAddCircle)

/-- Definitional expansion of `torusHaar` as the product measure of `AddCircle.haarAddCircle`. -/
theorem torusHaar_def (d : Type*) [Fintype d] :
    torusHaar d = MeasureTheory.Measure.pi (fun _ : d ↦ AddCircle.haarAddCircle) :=
  rfl

/-- The normalized product Haar measure `torusHaar d` on `UnitAddTorus d` is a probability
measure. -/
theorem isProbabilityMeasure_torusHaar (d : Type*) [Fintype d] :
    MeasureTheory.IsProbabilityMeasure (torusHaar d) := by
  unfold torusHaar
  infer_instance

local instance instIsProbabilityMeasureTorusHaar (d : Type*) [Fintype d] :
    MeasureTheory.IsProbabilityMeasure (torusHaar d) :=
  isProbabilityMeasure_torusHaar d

/-- The total mass of `UnitAddTorus d` under `torusHaar d` equals `1`. -/
theorem torusHaar_univ (d : Type*) [Fintype d] :
    torusHaar d Set.univ = 1 :=
  measure_univ

/-- Every non-empty open subset of `UnitAddTorus d` has strictly positive `torusHaar d` mass. -/
theorem isOpenPosMeasure_torusHaar (d : Type*) [Fintype d] :
    MeasureTheory.Measure.IsOpenPosMeasure (torusHaar d) := by
  classical
  refine ⟨fun U hU hne ↦ ?_⟩
  rcases hne with ⟨u₀, hu₀⟩
  rcases isOpen_pi_iff.mp hU u₀ hu₀ with ⟨I, t, ht_open, ht_sub⟩
  let V : d → Set UnitAddCircle := fun i ↦ if i ∈ I then t i else Set.univ
  have hV_sub : Set.univ.pi V ⊆ U := by
    intro u hu
    apply ht_sub
    intro i hi
    have hui : u i ∈ V i := hu i (Set.mem_univ i)
    have hiI : i ∈ I := Finset.mem_coe.mp hi
    simpa only [V, hiI, ↓reduceIte] using hui
  have hV_pos : ∀ i : d, AddCircle.haarAddCircle (V i) ≠ 0 := by
    intro i
    by_cases hi : i ∈ I
    · simpa [V, hi] using (ht_open i hi).1.measure_ne_zero AddCircle.haarAddCircle
        ⟨u₀ i, (ht_open i hi).2⟩
    · simp [V, hi]
  have h_prod_ne : (∏ i : d, AddCircle.haarAddCircle (V i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hV_pos i)
  intro hU_zero
  have h_cyl_zero : torusHaar d (Set.univ.pi V) = 0 := measure_mono_null hV_sub hU_zero
  rw [torusHaar_def, Measure.pi_pi] at h_cyl_zero
  exact h_prod_ne h_cyl_zero

local instance instIsOpenPosMeasureTorusHaar (d : Type*) [Fintype d] :
    MeasureTheory.Measure.IsOpenPosMeasure (torusHaar d) :=
  isOpenPosMeasure_torusHaar d

private lemma integral_fourier_haarAddCircle_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ t : AddCircle (1 : ℝ), fourier k t ∂AddCircle.haarAddCircle = 0 :=
  integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
    (fourier_add_half_inv_index hk zero_lt_one)

/-- Integrating the trivial Fourier character `m = 0` against `torusHaar d` yields `1`. -/
@[scoped simp]
theorem integral_mFourier_zero {d : Type*} [Fintype d] :
    ∫ u, UnitAddTorus.mFourier (0 : d → ℤ) u ∂torusHaar d = 1 := by
  have hzero : ∀ u : UnitAddTorus d, UnitAddTorus.mFourier (0 : d → ℤ) u = (1 : ℂ) := by
    intro u
    rw [UnitAddTorus.mFourier_zero]
    rfl
  simp_rw [hzero]
  rw [integral_const]
  simp [Measure.real]

/-- Integrating any non-zero Fourier character `m ≠ 0` against `torusHaar d` yields `0`. -/
theorem integral_mFourier_of_ne_zero {d : Type*} [Fintype d] {m : d → ℤ} (hm : m ≠ 0) :
    ∫ u, UnitAddTorus.mFourier m u ∂torusHaar d = 0 := by
  rcases Function.ne_iff.mp hm with ⟨i₀, hi₀⟩
  have hprod :
      ∫ u, UnitAddTorus.mFourier m u ∂torusHaar d =
        ∏ i : d, ∫ t : AddCircle (1 : ℝ), fourier (m i) t ∂AddCircle.haarAddCircle := by
    rw [torusHaar_def]
    exact MeasureTheory.integral_fintype_prod_eq_prod
      (fun i : d ↦ fun t : AddCircle (1 : ℝ) ↦ fourier (m i) t)
  rw [hprod]
  apply Finset.prod_eq_zero (Finset.mem_univ i₀)
  exact integral_fourier_haarAddCircle_of_ne_zero hi₀

/-- Unit $L^2$ norm of each multivariate Fourier character `UnitAddTorus.mFourier m` under
`torusHaar d`. -/
theorem integral_mFourier_mul_conj_self {d : Type*} [Fintype d] (m : d → ℤ) :
    ∫ u, UnitAddTorus.mFourier m u * conj (UnitAddTorus.mFourier m u) ∂torusHaar d = 1 := by
  have hident :
      ∀ u : UnitAddTorus d,
        UnitAddTorus.mFourier m u * conj (UnitAddTorus.mFourier m u) =
          UnitAddTorus.mFourier (0 : d → ℤ) u := by
    intro u
    rw [← sub_self m, sub_eq_add_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg]
  simp_rw [hident]
  exact integral_mFourier_zero

/-- Pairwise $L^2$ orthogonality of distinct Fourier characters `m₁ ≠ m₂` under `torusHaar d`. -/
theorem integral_mFourier_mul_conj_of_ne {d : Type*} [Fintype d]
    {m₁ m₂ : d → ℤ} (h : m₁ ≠ m₂) :
    ∫ u, UnitAddTorus.mFourier m₁ u * conj (UnitAddTorus.mFourier m₂ u) ∂torusHaar d = 0 := by
  have hident :
      ∀ u : UnitAddTorus d,
        UnitAddTorus.mFourier m₁ u * conj (UnitAddTorus.mFourier m₂ u) =
          UnitAddTorus.mFourier (m₁ - m₂) u := by
    intro u
    rw [sub_eq_add_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg]
  simp_rw [hident]
  exact integral_mFourier_of_ne_zero (sub_ne_zero.mpr h)

/-! ### 2. Cesàro Exponential Sums and Continuous Test-Function Equidistribution -/

/-- The Weyl Cesàro exponential average of an orbit `x : ℕ → UnitAddTorus d` at character
frequency `m : d → ℤ` over the initial block `0, 1, ..., N` of length `N + 1`. -/
noncomputable def weylCesaro {d : Type*} [Fintype d]
    (x : ℕ → UnitAddTorus d) (m : d → ℤ) (N : ℕ) : ℂ :=
  ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), UnitAddTorus.mFourier m (x n)

/-- A sequence `x : ℕ → UnitAddTorus d` is equidistributed on the `d`-dimensional unit torus if
for every continuous real-valued test function `f : C(UnitAddTorus d, ℝ)`, the Cesàro averages of
`f ∘ x` over `0, ..., N` converge as `N → ∞` to the Haar integral `∫ u, f u ∂torusHaar d`. -/
def IsEquidistributedOnTorus {d : Type*} [Fintype d] (x : ℕ → UnitAddTorus d) : Prop :=
  ∀ f : C(UnitAddTorus d, ℝ),
    Filter.Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ n ∈ Finset.range (N + 1), f (x n))
      Filter.atTop
      (nhds (∫ u, f u ∂torusHaar d))

/-- At the trivial frequency `m = 0`, every Weyl Cesàro average equals `1`. -/
@[scoped simp]
theorem weylCesaro_zero {d : Type*} [Fintype d] (x : ℕ → UnitAddTorus d) (N : ℕ) :
    weylCesaro x 0 N = 1 := by
  unfold weylCesaro
  have hterm : ∀ n : ℕ, UnitAddTorus.mFourier (0 : d → ℤ) (x n) = 1 := by
    intro n
    rw [UnitAddTorus.mFourier_zero]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  exact inv_mul_cancel₀ (Nat.cast_add_one_ne_zero N)

/-- Along a constant sequence `fun _ ↦ u₀`, the Weyl Cesàro average equals the character value
`UnitAddTorus.mFourier m u₀` at every horizon `N`. -/
theorem weylCesaro_const {d : Type*} [Fintype d]
    (u₀ : UnitAddTorus d) (m : d → ℤ) (N : ℕ) :
    weylCesaro (fun _ : ℕ ↦ u₀) m N = UnitAddTorus.mFourier m u₀ := by
  unfold weylCesaro
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_add_one_ne_zero N), one_mul]

private lemma norm_mFourier_apply {d : Type*} [Fintype d] (m : d → ℤ) (u : UnitAddTorus d) :
    ‖UnitAddTorus.mFourier m u‖ = 1 := by
  change ‖∏ i : d, fourier (m i) (u i)‖ = 1
  rw [norm_prod]
  have h1 : ∀ i : d, ‖fourier (m i) (u i)‖ = 1 := fun i ↦ Circle.norm_coe _
  simp_rw [h1]
  exact Finset.prod_const_one

private lemma norm_inv_nat_add_one (N : ℕ) :
    ‖((N + 1 : ℂ))⁻¹‖ = ((N : ℝ) + 1)⁻¹ := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [norm_inv]
  have hcast : ((N + 1 : ℂ)) = Complex.ofReal ((N : ℝ) + 1) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le]

/-- Every Weyl Cesàro average has complex norm bounded above by `1`. -/
theorem norm_weylCesaro_le_one {d : Type*} [Fintype d]
    (x : ℕ → UnitAddTorus d) (m : d → ℤ) (N : ℕ) :
    ‖weylCesaro x m N‖ ≤ 1 := by
  unfold weylCesaro
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [norm_mul, norm_inv_nat_add_one]
  have hsum : ‖∑ n ∈ Finset.range (N + 1), UnitAddTorus.mFourier m (x n)‖ ≤ (N : ℝ) + 1 := by
    calc
      ‖∑ n ∈ Finset.range (N + 1), UnitAddTorus.mFourier m (x n)‖
          ≤ ∑ n ∈ Finset.range (N + 1), ‖UnitAddTorus.mFourier m (x n)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.range (N + 1), (1 : ℝ) := by simp_rw [norm_mFourier_apply]
      _ = (N : ℝ) + 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  calc
    ((N : ℝ) + 1)⁻¹ * ‖∑ n ∈ Finset.range (N + 1), UnitAddTorus.mFourier m (x n)‖
        ≤ ((N : ℝ) + 1)⁻¹ * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private lemma integrable_continuousMap_torusHaar {d : Type*} [Fintype d]
    {E : Type*} [NormedAddCommGroup E] (f : C(UnitAddTorus d, E)) :
    Integrable f (torusHaar d) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Real-valued and complex-valued continuous test-function definitions of torus equidistribution
are equivalent. -/
theorem isEquidistributedOnTorus_iff_complex {d : Type*} [Fintype d]
    (x : ℕ → UnitAddTorus d) :
    IsEquidistributedOnTorus x ↔
      ∀ g : C(UnitAddTorus d, ℂ),
        Filter.Tendsto
          (fun N : ℕ ↦ ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), g (x n))
          Filter.atTop
          (nhds (∫ u, g u ∂torusHaar d)) := by
  constructor
  · intro hx g
    let gRe : C(UnitAddTorus d, ℝ) :=
      ⟨fun u ↦ (g u).re, Complex.continuous_re.comp g.continuous⟩
    let gIm : C(UnitAddTorus d, ℝ) :=
      ⟨fun u ↦ (g u).im, Complex.continuous_im.comp g.continuous⟩
    have hRe_lim := Complex.continuous_ofReal.continuousAt.tendsto.comp (hx gRe)
    have hIm_lim :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hx gIm)).mul_const Complex.I
    have hintRe : Integrable (fun u ↦ Complex.ofReal (gRe u)) (torusHaar d) :=
      (integrable_continuousMap_torusHaar gRe).ofReal
    have hintIm : Integrable (fun u ↦ Complex.ofReal (gIm u) * Complex.I) (torusHaar d) :=
      (integrable_continuousMap_torusHaar gIm).ofReal.mul_const Complex.I
    have hIntReEq :
        ∫ u, Complex.ofReal (gRe u) ∂torusHaar d =
          Complex.ofReal (∫ u, gRe u ∂torusHaar d) := integral_ofReal
    have hIntImEq :
        ∫ u, Complex.ofReal (gIm u) ∂torusHaar d =
          Complex.ofReal (∫ u, gIm u ∂torusHaar d) := integral_ofReal
    have h_int_eq :
        Complex.ofReal (∫ u, gRe u ∂torusHaar d) +
            Complex.ofReal (∫ u, gIm u ∂torusHaar d) * Complex.I =
          ∫ u, g u ∂torusHaar d := by
      rw [← hIntReEq, ← hIntImEq, ← integral_mul_const, ← integral_add hintRe hintIm]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun u ↦ Complex.re_add_im (g u)))
    rw [← h_int_eq]
    refine (hRe_lim.add hIm_lim).congr (fun N ↦ ?_)
    dsimp only [Function.comp_apply]
    push_cast
    rw [mul_assoc, Finset.sum_mul, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun n _ ↦ Complex.re_add_im (g (x n)))
  · intro hg f
    let g : C(UnitAddTorus d, ℂ) :=
      ⟨fun u ↦ Complex.ofReal (f u), Complex.continuous_ofReal.comp f.continuous⟩
    have hIntEq :
        ∫ u, Complex.ofReal (f u) ∂torusHaar d =
          Complex.ofReal (∫ u, f u ∂torusHaar d) := integral_ofReal
    have h_int : (∫ u, g u ∂torusHaar d).re = ∫ u, f u ∂torusHaar d := by
      change (∫ u, Complex.ofReal (f u) ∂torusHaar d).re = _
      rw [hIntEq, Complex.ofReal_re]
    rw [← h_int]
    refine (Complex.continuous_re.continuousAt.tendsto.comp (hg g)).congr (fun N ↦ ?_)
    dsimp only [Function.comp_apply, g, ContinuousMap.coe_mk]
    have hcast :
        ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), Complex.ofReal (f (x n)) =
          Complex.ofReal (((N + 1 : ℝ))⁻¹ * ∑ n ∈ Finset.range (N + 1), f (x n)) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]

/-! ### 3. The Multi-Dimensional Weyl Criterion (Washington GTM 83, Prop. 7.12) -/

private lemma tendsto_cesaro_mFourier_of_weyl {d : Type*} [Fintype d]
    {x : ℕ → UnitAddTorus d}
    (hw : ∀ m : d → ℤ, m ≠ 0 → Filter.Tendsto (weylCesaro x m) Filter.atTop (nhds 0))
    (m : d → ℤ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), UnitAddTorus.mFourier m (x n))
      Filter.atTop
      (nhds (∫ u, UnitAddTorus.mFourier m u ∂torusHaar d)) := by
  by_cases hm : m = 0
  · subst hm
    rw [integral_mFourier_zero]
    have h1 :
        ∀ N : ℕ,
          ((N + 1 : ℂ))⁻¹ *
              ∑ n ∈ Finset.range (N + 1), UnitAddTorus.mFourier (0 : d → ℤ) (x n) = 1 :=
      weylCesaro_zero x
    simp_rw [h1]
    exact tendsto_const_nhds
  · rw [integral_mFourier_of_ne_zero hm]
    exact hw m hm

private lemma tendsto_cesaro_of_mem_span_mFourier {d : Type*} [Fintype d]
    {x : ℕ → UnitAddTorus d}
    (hw : ∀ m : d → ℤ, m ≠ 0 → Filter.Tendsto (weylCesaro x m) Filter.atTop (nhds 0))
    {P : C(UnitAddTorus d, ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := d)))) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), P (x n))
      Filter.atTop
      (nhds (∫ u, P u ∂torusHaar d)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨m, rfl⟩
    exact tendsto_cesaro_mFourier_of_weyl hw m
  · simp
  · intro P₁ P₂ _ _ ih₁ ih₂
    have hsum :
        ∀ N : ℕ,
          ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), (P₁ + P₂) (x n) =
            ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), P₁ (x n) +
              ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), P₂ (x n) := by
      intro N
      simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
    have hint :
        ∫ u, (P₁ + P₂) u ∂torusHaar d =
          ∫ u, P₁ u ∂torusHaar d + ∫ u, P₂ u ∂torusHaar d :=
      integral_add (integrable_continuousMap_torusHaar P₁) (integrable_continuousMap_torusHaar P₂)
    simp_rw [hsum]
    rw [hint]
    exact ih₁.add ih₂
  · intro c P₁ _ ih
    have hsmul :
        ∀ N : ℕ,
          ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), (c • P₁) (x n) =
            c * (((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), P₁ (x n)) := by
      intro N
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    have hint : ∫ u, (c • P₁) u ∂torusHaar d = c * ∫ u, P₁ u ∂torusHaar d := by
      change ∫ u, c • P₁ u ∂torusHaar d = c * ∫ u, P₁ u ∂torusHaar d
      rw [integral_smul, smul_eq_mul]
    simp_rw [hsmul]
    rw [hint]
    exact ih.const_mul c

private lemma norm_cesaro_sub_le_norm {d : Type*}
    (x : ℕ → UnitAddTorus d) (g P : C(UnitAddTorus d, ℂ)) (N : ℕ) :
    ‖((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), g (x n) -
        ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), P (x n)‖ ≤ ‖g - P‖ := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hdiff :
      ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), g (x n) -
          ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), P (x n) =
        ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), (g - P) (x n) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    rfl
  rw [hdiff, norm_mul, norm_inv_nat_add_one]
  have hsum : ‖∑ n ∈ Finset.range (N + 1), (g - P) (x n)‖ ≤ ((N : ℝ) + 1) * ‖g - P‖ := by
    calc
      ‖∑ n ∈ Finset.range (N + 1), (g - P) (x n)‖
          ≤ ∑ n ∈ Finset.range (N + 1), ‖(g - P) (x n)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range (N + 1), ‖g - P‖ :=
        Finset.sum_le_sum (fun n _ ↦ ContinuousMap.norm_coe_le_norm (g - P) (x n))
      _ = ((N : ℝ) + 1) * ‖g - P‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    ((N : ℝ) + 1)⁻¹ * ‖∑ n ∈ Finset.range (N + 1), (g - P) (x n)‖
        ≤ ((N : ℝ) + 1)⁻¹ * (((N : ℝ) + 1) * ‖g - P‖) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = ‖g - P‖ := inv_mul_cancel_left₀ hpos.ne' ‖g - P‖

private lemma norm_integral_sub_le_norm {d : Type*} [Fintype d]
    (g P : C(UnitAddTorus d, ℂ)) :
    ‖∫ u, P u ∂torusHaar d - ∫ u, g u ∂torusHaar d‖ ≤ ‖g - P‖ := by
  have hsub :
      ∫ u, P u ∂torusHaar d - ∫ u, g u ∂torusHaar d = ∫ u, (P - g) u ∂torusHaar d :=
    (integral_sub (integrable_continuousMap_torusHaar P)
      (integrable_continuousMap_torusHaar g)).symm
  rw [hsub]
  calc
    ‖∫ u, (P - g) u ∂torusHaar d‖
        ≤ ∫ u, ‖(P - g) u‖ ∂torusHaar d := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, ‖P - g‖ ∂torusHaar d :=
      integral_mono (integrable_continuousMap_torusHaar (P - g)).norm (integrable_const _)
        (fun u ↦ ContinuousMap.norm_coe_le_norm (P - g) u)
    _ = ‖P - g‖ := by
      rw [integral_const]
      simp [Measure.real]
    _ = ‖g - P‖ := norm_sub_rev P g

/-- **Multi-Dimensional Weyl Equidistribution Criterion** (Weyl 1916, Washington GTM 83,
Proposition 7.12): a sequence `x : ℕ → UnitAddTorus d` is equidistributed on the `d`-dimensional
unit torus if and only if for every non-zero frequency vector `m : d → ℤ`, the Cesàro exponential
averages `weylCesaro x m N` converge to `0` as `N → ∞`. -/
theorem isEquidistributedOnTorus_iff_weylCesaro {d : Type*} [Fintype d]
    (x : ℕ → UnitAddTorus d) :
    IsEquidistributedOnTorus x ↔
      ∀ m : d → ℤ, m ≠ 0 → Filter.Tendsto (weylCesaro x m) Filter.atTop (nhds 0) := by
  constructor
  · intro hx m hm
    have hc := (isEquidistributedOnTorus_iff_complex x).mp hx (UnitAddTorus.mFourier m)
    rwa [integral_mFourier_of_ne_zero hm] at hc
  · intro hw
    rw [isEquidistributedOnTorus_iff_complex]
    intro g
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    have hclos :
        g ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := d))) :
          Set C(UnitAddTorus d, ℂ)) := by
      change g ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := d)))).topologicalClosure
      rw [UnitAddTorus.span_mFourier_closure_eq_top]
      trivial
    rcases Metric.mem_closure_iff.mp hclos (ε / 3) hε3 with ⟨P, hP_mem, hdist_gP⟩
    rw [dist_eq_norm] at hdist_gP
    rcases (Metric.tendsto_atTop.mp (tendsto_cesaro_of_mem_span_mFourier hw hP_mem)) (ε / 3) hε3
      with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm]
    let avgG : ℂ := ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), g (x n)
    let avgP : ℂ := ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), P (x n)
    let intG : ℂ := ∫ u, g u ∂torusHaar d
    let intP : ℂ := ∫ u, P u ∂torusHaar d
    have hmid : ‖avgP - intP‖ < ε / 3 := by simpa [avgP, intP, dist_eq_norm] using hN₀ N hN
    have h1 : ‖avgG - avgP‖ ≤ ‖g - P‖ := norm_cesaro_sub_le_norm x g P N
    have h2 : ‖intP - intG‖ ≤ ‖g - P‖ := norm_integral_sub_le_norm g P
    have hsplit : avgG - intG = (avgG - avgP) + (avgP - intP) + (intP - intG) := by ring
    change ‖avgG - intG‖ < ε
    rw [hsplit]
    calc
      ‖(avgG - avgP) + (avgP - intP) + (intP - intG)‖
          ≤ ‖avgG - avgP‖ + ‖avgP - intP‖ + ‖intP - intG‖ := norm_add₃_le
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-! ### 4. Topological Density and Infinitely Many Open-Set Visits -/

private lemma tendsto_inv_nat_add_one_zero :
    Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Every equidistributed sequence on `UnitAddTorus d` visits every non-empty open set `U`
infinitely often. -/
theorem IsEquidistributedOnTorus.infinite_mem_of_isOpen {d : Type*} [Fintype d]
    {x : ℕ → UnitAddTorus d} (hx : IsEquidistributedOnTorus x)
    {U : Set (UnitAddTorus d)} (hU : IsOpen U) (hne : U.Nonempty) :
    {n : ℕ | x n ∈ U}.Infinite := by
  rcases hne with ⟨u₀, hu₀⟩
  rcases Metric.isOpen_iff.mp hU u₀ hu₀ with ⟨r, hr, hball⟩
  let f : C(UnitAddTorus d, ℝ) :=
    ⟨fun u ↦ max 0 (r - dist u u₀),
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
  have hf_nonneg : ∀ u : UnitAddTorus d, 0 ≤ f u := fun u ↦ le_max_left 0 (r - dist u u₀)
  have hf_zero_outside : ∀ u : UnitAddTorus d, u ∉ U → f u = 0 := by
    intro u hu
    have hnotball : u ∉ Metric.ball u₀ r := fun hb ↦ hu (hball hb)
    rw [Metric.mem_ball, not_lt] at hnotball
    exact max_eq_left (by linarith)
  have hball_supp : Metric.ball u₀ r ⊆ Function.support f := by
    intro u hu
    rw [Function.mem_support]
    rw [Metric.mem_ball] at hu
    exact ne_of_gt (lt_of_lt_of_le (by linarith) (le_max_right 0 (r - dist u u₀)))
  have hint_pos : 0 < ∫ u, f u ∂torusHaar d := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hf_nonneg
      (integrable_continuousMap_torusHaar f)]
    exact lt_of_lt_of_le (Metric.measure_ball_pos (torusHaar d) u₀ hr) (measure_mono hball_supp)
  by_contra hnot_inf
  have hfin : {n : ℕ | x n ∈ U}.Finite := Set.not_infinite.mp hnot_inf
  let S : Finset ℕ := hfin.toFinset
  have hsum_bound : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), f (x n) ≤ ∑ n ∈ S, f (x n) := by
    intro N
    have hfilter :
        ∑ n ∈ Finset.range (N + 1), f (x n) =
          ∑ n ∈ (Finset.range (N + 1)).filter (· ∈ S), f (x n) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs with hnS
      · rfl
      · exact hf_zero_outside (x n) (fun hxU ↦ hnS (hfin.mem_toFinset.mpr hxU))
    rw [hfilter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ (Finset.mem_filter.mp hn).2) (fun n _ _ ↦ hf_nonneg (x n))
  have h_upper_zero :
      Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ n ∈ S, f (x n)) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_nat_add_one_zero.mul_const (∑ n ∈ S, f (x n))
  have h_cesaro_zero :
      Filter.Tendsto
        (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ n ∈ Finset.range (N + 1), f (x n))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper_zero ?_ ?_
    · exact fun N ↦ mul_nonneg (by positivity) (Finset.sum_nonneg (fun n _ ↦ hf_nonneg (x n)))
    · exact fun N ↦ mul_le_mul_of_nonneg_left (hsum_bound N) (by positivity)
  linarith [tendsto_nhds_unique (hx f) h_cesaro_zero]

/-- Every equidistributed sequence on `UnitAddTorus d` has topologically dense range. -/
theorem IsEquidistributedOnTorus.denseRange {d : Type*} [Fintype d]
    {x : ℕ → UnitAddTorus d} (hx : IsEquidistributedOnTorus x) :
    DenseRange x := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hne
  rcases (hx.infinite_mem_of_isOpen hU hne).nonempty with ⟨n, hn⟩
  exact ⟨x n, hn, ⟨n, rfl⟩⟩

/-! ### 5. Non-Collinear Hyperplane Wall-Crossing on `UnitAddTorus (Fin r)` -/

/-- Evaluation of an integer row vector `v : Fin r → ℤ` as a continuous group homomorphism on the
`r`-dimensional torus `UnitAddTorus (Fin r) → AddCircle (1 : ℝ)`. -/
def evalIntRow {r : ℕ} (v : Fin r → ℤ) (u : UnitAddTorus (Fin r)) : AddCircle (1 : ℝ) :=
  ∑ j, v j • u j

/-- The open `M`-sector `(k / M, (k + 1) / M) mod 1` on `AddCircle (1 : ℝ)`. -/
noncomputable def torusOpenSector (M k : ℕ) : Set (AddCircle (1 : ℝ)) :=
  QuotientAddGroup.mk '' Set.Ioo ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ))

/-- Evaluating the zero integer row vector gives `0` on `AddCircle (1 : ℝ)`. -/
@[scoped simp]
theorem evalIntRow_zero_left {r : ℕ} (u : UnitAddTorus (Fin r)) :
    evalIntRow (0 : Fin r → ℤ) u = 0 := by
  simp [evalIntRow]

/-- Linearity of `evalIntRow` in the integer row vector argument. -/
theorem evalIntRow_add_left {r : ℕ} (v₁ v₂ : Fin r → ℤ) (u : UnitAddTorus (Fin r)) :
    evalIntRow (v₁ + v₂) u = evalIntRow v₁ u + evalIntRow v₂ u := by
  simp only [evalIntRow, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

/-- Additivity of `evalIntRow v` as an abelian group homomorphism on `UnitAddTorus (Fin r)`. -/
theorem evalIntRow_add_right {r : ℕ} (v : Fin r → ℤ) (u₁ u₂ : UnitAddTorus (Fin r)) :
    evalIntRow v (u₁ + u₂) = evalIntRow v u₁ + evalIntRow v u₂ := by
  simp only [evalIntRow, Pi.add_apply, zsmul_add, Finset.sum_add_distrib]

/-- Continuity of the integer linear form `evalIntRow v` on `UnitAddTorus (Fin r)`. -/
theorem continuous_evalIntRow {r : ℕ} (v : Fin r → ℤ) :
    Continuous (evalIntRow v) := by
  unfold evalIntRow
  fun_prop

/-- Every multivariate character `UnitAddTorus.mFourier v` factors as `fourier 1` composed with the
integer linear form `evalIntRow v`. -/
theorem mFourier_eq_fourier_one_evalIntRow {r : ℕ}
    (v : Fin r → ℤ) (u : UnitAddTorus (Fin r)) :
    UnitAddTorus.mFourier v u = fourier 1 (evalIntRow v u) := by
  unfold evalIntRow
  change (∏ j : Fin r, fourier (v j) (u j)) = fourier 1 (∑ j : Fin r, v j • u j)
  rw [fourier_one]
  induction r with
  | zero =>
    simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, AddCircle.toCircle_add, Circle.coe_mul]
    have hhead :
        (∏ i : Fin n, fourier (v i.castSucc) (u i.castSucc)) =
          (AddCircle.toCircle (∑ i : Fin n, v i.castSucc • u i.castSucc) : ℂ) := by
      simpa [fourier_one] using ih (fun i ↦ v i.castSucc) (fun i ↦ u i.castSucc)
    rw [hhead, fourier_apply]

/-- Every sector `torusOpenSector M k` is an open subset of `AddCircle (1 : ℝ)`. -/
theorem isOpen_torusOpenSector (M k : ℕ) :
    IsOpen (torusOpenSector M k) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- For every positive modulus `0 < M`, each open sector `torusOpenSector M k` is non-empty. -/
theorem torusOpenSector_nonempty {M : ℕ} (hM : 0 < M) (k : ℕ) :
    (torusOpenSector M k).Nonempty := by
  unfold torusOpenSector
  apply Set.Nonempty.image
  rw [Set.nonempty_Ioo]
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr hM)
  exact_mod_cast Nat.lt_succ_self k

private lemma mem_Ico_zero_one_of_sector {M k : ℕ} (hk : k < M) {x : ℝ}
    (hx : x ∈ Set.Ioo ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ))) :
    x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  refine ⟨?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ (k : ℝ) / (M : ℝ) := by positivity
    linarith [hx.1]
  · have htop : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]
      exact_mod_cast hk
    linarith [hx.2]

/-- Distinct open sectors `torusOpenSector M k₁` and `torusOpenSector M k₂` with `k₁, k₂ < M` are
disjoint in `AddCircle (1 : ℝ)`. -/
theorem disjoint_torusOpenSector {M k₁ k₂ : ℕ}
    (hk₁ : k₁ < M) (hk₂ : k₂ < M) (hne : k₁ ≠ k₂) :
    Disjoint (torusOpenSector M k₁) (torusOpenSector M k₂) := by
  rw [Set.disjoint_left]
  rintro u ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk₁)
  have hx_eq : x₁ = x₂ :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (mem_Ico_zero_one_of_sector hk₁ hx₁) (mem_Ico_zero_one_of_sector hk₂ hx₂)).mp heq.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : ((k₁ + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (k₂ : ℝ) / (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ hM_pos.le
      exact_mod_cast hlt
    linarith [hx₁.2, hx₂.1]
  · have hstep : ((k₂ + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (k₁ : ℝ) / (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ hM_pos.le
      exact_mod_cast hgt
    linarith [hx₂.2, hx₁.1]

private noncomputable def realRow {r : ℕ} (v : Fin r → ℤ) : Fin r → ℝ :=
  fun j ↦ (v j : ℝ)

private noncomputable def dotReal {r : ℕ} (w x : Fin r → ℝ) : ℝ :=
  ∑ j : Fin r, w j * x j

private noncomputable def piToTorus {r : ℕ} (x : Fin r → ℝ) : UnitAddTorus (Fin r) :=
  fun j ↦ QuotientAddGroup.mk (x j)

private lemma evalIntRow_piToTorus {r : ℕ} (v : Fin r → ℤ) (x : Fin r → ℝ) :
    evalIntRow v (piToTorus x) = QuotientAddGroup.mk (dotReal (realRow v) x) := by
  unfold evalIntRow piToTorus dotReal realRow
  have hterm :
      ∀ j : Fin r,
        v j • (QuotientAddGroup.mk (x j) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk ((v j : ℝ) * x j) := by
    intro j
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  simp_rw [hterm]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
    (fun j : Fin r ↦ (v j : ℝ) * x j) Finset.univ).symm

private lemma dotReal_add_right {r : ℕ} (w x y : Fin r → ℝ) :
    dotReal w (fun j ↦ x j + y j) = dotReal w x + dotReal w y := by
  simp only [dotReal, mul_add, Finset.sum_add_distrib]

private lemma dotReal_sub_right {r : ℕ} (w x y : Fin r → ℝ) :
    dotReal w (fun j ↦ x j - y j) = dotReal w x - dotReal w y := by
  simp only [dotReal, mul_sub, Finset.sum_sub_distrib]

private lemma dotReal_smul_right {r : ℕ} (w z : Fin r → ℝ) (τ : ℝ) :
    dotReal w (fun j ↦ τ * z j) = τ * dotReal w z := by
  unfold dotReal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma abs_dotReal_sub_le {r : ℕ} (w x y : Fin r → ℝ) {δ : ℝ}
    (hy : ∀ j : Fin r, |y j - x j| ≤ δ) :
    |dotReal w y - dotReal w x| ≤ (∑ j : Fin r, |w j|) * δ := by
  have hdiff : dotReal w y - dotReal w x = ∑ j : Fin r, w j * (y j - x j) := by
    simp only [dotReal, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff, Finset.sum_mul]
  calc
    |∑ j : Fin r, w j * (y j - x j)|
        ≤ ∑ j : Fin r, |w j * (y j - x j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin r, |w j| * |y j - x j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin r, |w j| * δ :=
      Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hy j) (abs_nonneg (w j)))

private lemma dotReal_self_pos_of_ne_zero {r : ℕ} {v₀ : Fin r → ℤ} (hv₀ : v₀ ≠ 0) :
    0 < dotReal (realRow v₀) (realRow v₀) := by
  rcases Function.ne_iff.mp hv₀ with ⟨j₀, hj₀⟩
  unfold dotReal realRow
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v₀ j : ℝ))
    ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr (Int.cast_ne_zero.mpr hj₀)⟩

private lemma exists_orthogonal_sep_of_noncollinear {r : ℕ}
    {v₀ v : Fin r → ℤ} (hv₀ : v₀ ≠ 0)
    (hnc : ∀ q₁ q₂ : ℤ, (q₁ ≠ 0 ∨ q₂ ≠ 0) → q₁ • v ≠ q₂ • v₀) :
    ∃ z : Fin r → ℝ, dotReal (realRow v₀) z = 0 ∧ dotReal (realRow v) z ≠ 0 := by
  let Q₁ : ℤ := ∑ i : Fin r, v₀ i * v₀ i
  let Q₂ : ℤ := ∑ i : Fin r, v₀ i * v i
  have hQ₁_real : (Q₁ : ℝ) = dotReal (realRow v₀) (realRow v₀) := by
    unfold Q₁ dotReal realRow
    push_cast
    rfl
  have hQ₂_real : (Q₂ : ℝ) = dotReal (realRow v₀) (realRow v) := by
    unfold Q₂ dotReal realRow
    push_cast
    rfl
  have hS₀_pos : 0 < dotReal (realRow v₀) (realRow v₀) := dotReal_self_pos_of_ne_zero hv₀
  have hQ₁_ne : Q₁ ≠ 0 := fun hzero ↦ by
    rw [hzero, Int.cast_zero] at hQ₁_real
    linarith
  let z : Fin r → ℝ := fun j ↦ (Q₁ : ℝ) * (v j : ℝ) - (Q₂ : ℝ) * (v₀ j : ℝ)
  have hz_orth : dotReal (realRow v₀) z = 0 := by
    unfold z
    rw [dotReal_sub_right, dotReal_smul_right, dotReal_smul_right]
    change (Q₁ : ℝ) * dotReal (realRow v₀) (realRow v) -
      (Q₂ : ℝ) * dotReal (realRow v₀) (realRow v₀) = 0
    rw [hQ₁_real, hQ₂_real]
    ring
  refine ⟨z, hz_orth, fun h_vz_zero ↦ ?_⟩
  have hzz_zero : dotReal z z = 0 := by
    have hexp :
        dotReal z z = (Q₁ : ℝ) * dotReal (realRow v) z - (Q₂ : ℝ) * dotReal (realRow v₀) z := by
      unfold dotReal z realRow
      simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, h_vz_zero, hz_orth]
    ring
  have h_each :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (z i))).mp hzz_zero
  have hcol : Q₁ • v = Q₂ • v₀ := by
    ext j
    have hzj : z j = 0 := mul_self_eq_zero.mp (h_each j (Finset.mem_univ j))
    have hint_cast : ((Q₁ * v j - Q₂ * v₀ j : ℤ) : ℝ) = 0 := by
      push_cast
      exact hzj
    have hint_eq : Q₁ * v j - Q₂ * v₀ j = 0 := Int.cast_eq_zero.mp hint_cast
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  exact hnc Q₁ Q₂ (Or.inl hQ₁_ne) hcol

private noncomputable def latticeGap (y : ℝ) : ℝ := min (Int.fract y) (1 - Int.fract y)

private lemma latticeGap_pos {y : ℝ} (hy : ∀ m : ℤ, y ≠ (m : ℝ)) : 0 < latticeGap y := by
  rw [latticeGap, lt_min_iff]
  refine ⟨?_, by linarith [Int.fract_lt_one y]⟩
  rcases eq_or_lt_of_le (Int.fract_nonneg y) with heq | hpos
  · have hsub : y - (⌊y⌋ : ℝ) = Int.fract y := rfl
    exact False.elim (hy ⌊y⌋ (by linarith))
  · exact hpos

private lemma ne_intCast_of_abs_sub_lt_latticeGap {y y' : ℝ}
    (hdist : |y' - y| < latticeGap y) (m : ℤ) : y' ≠ (m : ℝ) := by
  have hmin := abs_lt.mp hdist
  have hg1 : latticeGap y ≤ Int.fract y := min_le_left _ _
  have hg2 : latticeGap y ≤ 1 - Int.fract y := min_le_right _ _
  have hy_decomp : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
  intro hm_eq
  rcases le_or_gt m ⌊y⌋ with hle | hgt
  · linarith [hmin.1, Int.cast_le (R := ℝ).mpr hle]
  · have hm_ge : (⌊y⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show ⌊y⌋ + 1 ≤ m from hgt)
    linarith [hmin.2]

private lemma ne_intCast_of_small_nonzero_shift (m₀ : ℤ) {δ : ℝ}
    (hδ_ne : δ ≠ 0) (hδ_small : |δ| < 1) (n : ℤ) : (m₀ : ℝ) + δ ≠ (n : ℝ) := by
  intro heq
  have hdiff_cast : ((n - m₀ : ℤ) : ℝ) = δ := by
    push_cast
    linarith
  have hdiff_ne : n - m₀ ≠ 0 := fun hzero ↦ by
    rw [hzero, Int.cast_zero] at hdiff_cast
    exact hδ_ne hdiff_cast.symm
  have habs_real : (1 : ℝ) ≤ |((n - m₀ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hdiff_ne
  linarith [hdiff_cast ▸ habs_real]

private lemma exists_hyperplane_lattice_avoidance {ι : Type*}
    {r M : ℕ} (hM : 0 < M) (c : ι → Fin r → ℤ) {a₀ : ι} (hc₀ : c a₀ ≠ 0)
    (t : Finset ι)
    (ht_nc : ∀ a ∈ t, ∀ q₁ q₂ : ℤ, (q₁ ≠ 0 ∨ q₂ ≠ 0) → q₁ • c a ≠ q₂ • c a₀) :
    ∃ x : Fin r → ℝ,
      dotReal (realRow (c a₀)) x = 1 / (M : ℝ) ∧
        ∀ a ∈ t, ∀ m : ℤ, (M : ℝ) * dotReal (realRow (c a)) x ≠ (m : ℝ) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  induction t using Finset.induction_on with
  | empty =>
    let S₀ : ℝ := dotReal (realRow (c a₀)) (realRow (c a₀))
    have hS₀_pos : 0 < S₀ := dotReal_self_pos_of_ne_zero hc₀
    let x_init : Fin r → ℝ := fun j ↦ (1 / ((M : ℝ) * S₀)) * realRow (c a₀) j
    refine ⟨x_init, ?_, fun a ha ↦ False.elim (Finset.notMem_empty a ha)⟩
    unfold x_init
    rw [dotReal_smul_right]
    change (1 / ((M : ℝ) * S₀)) * S₀ = 1 / (M : ℝ)
    field_simp [hM_pos.ne', hS₀_pos.ne']
  | @insert b t hb_not_mem ih =>
    rcases ih (fun a ha ↦ ht_nc a (Finset.mem_insert_of_mem ha)) with ⟨x, hx_wall, hx_avoid⟩
    by_cases hb_int : ∃ m_b : ℤ, (M : ℝ) * dotReal (realRow (c b)) x = (m_b : ℝ)
    · rcases hb_int with ⟨m_b, hm_b⟩
      rcases exists_orthogonal_sep_of_noncollinear hc₀ (ht_nc b (Finset.mem_insert_self b t))
        with ⟨z, hz_orth, hz_sep⟩
      let y : ι → ℝ := fun a ↦ (M : ℝ) * dotReal (realRow (c a)) x
      let slope : ι → ℝ := fun a ↦ (M : ℝ) * dotReal (realRow (c a)) z
      have hgap_pos : ∀ a ∈ t, 0 < latticeGap (y a) :=
        fun a ha ↦ latticeGap_pos (hx_avoid a ha)
      let B : ℝ := 1 + |slope b| + ∑ a ∈ t, |slope a| / latticeGap (y a)
      have hsum_nonneg : 0 ≤ ∑ a ∈ t, |slope a| / latticeGap (y a) :=
        Finset.sum_nonneg (fun a ha ↦ div_nonneg (abs_nonneg (slope a)) (hgap_pos a ha).le)
      have hB_pos : 0 < B := by
        unfold B
        linarith [abs_nonneg (slope b)]
      let τ : ℝ := 1 / (2 * B)
      have hτ_pos : 0 < τ := by positivity
      let x' : Fin r → ℝ := fun j ↦ x j + τ * z j
      refine ⟨x', ?_, ?_⟩
      · unfold x'
        rw [dotReal_add_right, dotReal_smul_right, hx_wall, hz_orth]
        ring
      · intro a ha m
        rcases Finset.mem_insert.mp ha with hab | ha_t
        · rw [hab]
          have hlin : (M : ℝ) * dotReal (realRow (c b)) x' = (m_b : ℝ) + τ * slope b := by
            unfold x' slope
            rw [dotReal_add_right, dotReal_smul_right, mul_add, hm_b]
            ring
          rw [hlin]
          have hshift_ne : τ * slope b ≠ 0 :=
            mul_ne_zero hτ_pos.ne' (mul_ne_zero hM_pos.ne' hz_sep)
          have hshift_lt : |τ * slope b| < 1 := by
            rw [abs_mul, abs_of_pos hτ_pos]
            unfold τ
            rw [one_div_mul_eq_div, div_lt_one (by positivity)]
            unfold B
            linarith [abs_nonneg (slope b)]
          exact ne_intCast_of_small_nonzero_shift m_b hshift_ne hshift_lt m
        · have hlin : (M : ℝ) * dotReal (realRow (c a)) x' - y a = τ * slope a := by
            unfold x' y slope
            rw [dotReal_add_right, dotReal_smul_right]
            ring
          have hsingle :
              |slope a| / latticeGap (y a) ≤ ∑ i ∈ t, |slope i| / latticeGap (y i) :=
            Finset.single_le_sum (f := fun i ↦ |slope i| / latticeGap (y i))
              (fun i hi ↦ div_nonneg (abs_nonneg (slope i)) (hgap_pos i hi).le) ha_t
          have hterm_le_B : |slope a| / latticeGap (y a) ≤ B := by
            unfold B
            linarith [abs_nonneg (slope b)]
          have hdist : |(M : ℝ) * dotReal (realRow (c a)) x' - y a| < latticeGap (y a) := by
            rw [hlin, abs_mul, abs_of_pos hτ_pos]
            have hmul_le : |slope a| ≤ B * latticeGap (y a) :=
              (div_le_iff₀ (hgap_pos a ha_t)).mp hterm_le_B
            unfold τ
            calc
              1 / (2 * B) * |slope a|
                  ≤ 1 / (2 * B) * (B * latticeGap (y a)) :=
                mul_le_mul_of_nonneg_left hmul_le hτ_pos.le
              _ = latticeGap (y a) / 2 := by field_simp [hB_pos.ne']
              _ < latticeGap (y a) := by linarith [hgap_pos a ha_t]
          exact ne_intCast_of_abs_sub_lt_latticeGap hdist m
    · push Not at hb_int
      refine ⟨x, hx_wall, fun a ha ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with hab | ha_t
      · rw [hab]
        exact hb_int
      · exact hx_avoid a ha_t

private lemma fract_sector_bounds_of_ne_intCast {M : ℕ} (hM : 0 < M) {α : ℝ}
    (hα : ∀ m : ℤ, (M : ℝ) * α ≠ (m : ℝ)) :
    let k := ⌊(M : ℝ) * Int.fract α⌋₊
    k < M ∧
      (k : ℝ) / (M : ℝ) < Int.fract α ∧
      Int.fract α < ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hfr_nonneg : 0 ≤ (M : ℝ) * Int.fract α := mul_nonneg hM_pos.le (Int.fract_nonneg α)
  have hfr_lt_M : (M : ℝ) * Int.fract α < (M : ℝ) := by
    calc
      (M : ℝ) * Int.fract α < (M : ℝ) * 1 :=
        mul_lt_mul_of_pos_left (Int.fract_lt_one α) hM_pos
      _ = (M : ℝ) := mul_one _
  let k : ℕ := ⌊(M : ℝ) * Int.fract α⌋₊
  have hk_lt_M : k < M := (Nat.floor_lt hfr_nonneg).mpr hfr_lt_M
  have hk_ne : (k : ℝ) ≠ (M : ℝ) * Int.fract α := by
    intro heq
    have hfr_def : Int.fract α = α - (⌊α⌋ : ℝ) := rfl
    rw [hfr_def, mul_sub] at heq
    have hMα : (M : ℝ) * α = (((k : ℤ) + (M : ℤ) * ⌊α⌋ : ℤ) : ℝ) := by
      push_cast
      linarith [heq]
    exact hα ((k : ℤ) + (M : ℤ) * ⌊α⌋) hMα
  have hk_lt : (k : ℝ) < (M : ℝ) * Int.fract α :=
    lt_of_le_of_ne (Nat.floor_le hfr_nonneg) hk_ne
  have hlt_succ : (M : ℝ) * Int.fract α < ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one ((M : ℝ) * Int.fract α)
  refine ⟨hk_lt_M, ?_, ?_⟩
  · rw [div_lt_iff₀ hM_pos]
    linarith [hk_lt]
  · rw [lt_div_iff₀ hM_pos]
    linarith [hlt_succ]

private lemma isOpen_piToTorus_openCube {r : ℕ} (center : Fin r → ℝ) {δ : ℝ} :
    IsOpen (piToTorus '' Set.univ.pi (fun j : Fin r ↦ Set.Ioo (center j - δ) (center j + δ))) := by
  have heq :
      piToTorus '' Set.univ.pi (fun j : Fin r ↦ Set.Ioo (center j - δ) (center j + δ)) =
        Set.univ.pi
          (fun j : Fin r ↦ QuotientAddGroup.mk '' Set.Ioo (center j - δ) (center j + δ)) := by
    ext u
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨y j, hy j, rfl⟩
    · intro h
      choose y hy_mem hy_eq using h
      exact ⟨y, hy_mem, funext hy_eq⟩
  rw [heq]
  exact isOpen_set_pi Set.finite_univ (fun j _ ↦ QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)

private lemma nonempty_piToTorus_openCube {r : ℕ} (center : Fin r → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (piToTorus ''
      Set.univ.pi (fun j : Fin r ↦ Set.Ioo (center j - δ) (center j + δ))).Nonempty :=
  ⟨piToTorus center, center, fun _ _ ↦ ⟨by linarith, by linarith⟩, rfl⟩

private lemma mem_torusOpenSector_of_close_to_fract {M k : ℕ} {α val : ℝ}
    (hdist :
      |val - α| <
        min (Int.fract α - (k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ) - Int.fract α)) :
    (QuotientAddGroup.mk val : AddCircle (1 : ℝ)) ∈ torusOpenSector M k := by
  have hbounds := abs_lt.mp hdist
  have hlo := min_le_left
    (Int.fract α - (k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ) - Int.fract α)
  have hhi := min_le_right
    (Int.fract α - (k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ) - Int.fract α)
  have hfr : Int.fract α = α - (⌊α⌋ : ℝ) := rfl
  refine ⟨val - (⌊α⌋ : ℝ), ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩, ?_⟩
  rw [AddCircle.coe_sub]
  have hint_zero : (QuotientAddGroup.mk (⌊α⌋ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨⌊α⌋, by simp⟩
  rw [hint_zero, sub_zero]

private lemma inv_sum_mul_lt_half {a b D : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hD_pos : 0 < D) (h_le : 4 * (1 + a) / b ≤ D) :
    a * (1 / D) < b / 2 := by
  have hmul : 4 * (1 + a) ≤ D * b := (div_le_iff₀ hb).mp h_le
  rw [mul_one_div, div_lt_iff₀ hD_pos]
  nlinarith

/-- **Non-Collinear Hyperplane Wall-Crossing Separation on `UnitAddTorus (Fin r)`**:
given `M ≥ 2`, a finite index set `s` containing `a₀`, and integer vectors `c : ι → Fin r → ℤ`
with `c a₀ ≠ 0` such that no `c a` (`a ∈ s`, `a ≠ a₀`) is integer-collinear with `c a₀`, there
exist non-empty open subsets `U₀, U₁ ⊆ UnitAddTorus (Fin r)` and a sector index map `k : ι → ℕ`
with `k a < M` (`a ∈ s`, `a ≠ a₀`) such that `evalIntRow (c a₀)` lands in `torusOpenSector M 0`
on `U₀` and in `torusOpenSector M 1` on `U₁`, while every other `evalIntRow (c a)` lands in the
same sector `torusOpenSector M (k a)` on both `U₀` and `U₁`. -/
theorem exists_torus_open_wall_crossing {ι : Type*} {r M : ℕ}
    (hM : 2 ≤ M) (s : Finset ι) {a₀ : ι} (ha₀ : a₀ ∈ s) (c : ι → Fin r → ℤ)
    (hc₀ : c a₀ ≠ 0)
    (hnc : ∀ a ∈ s, a ≠ a₀ → ∀ q₁ q₂ : ℤ, (q₁ ≠ 0 ∨ q₂ ≠ 0) → q₁ • c a ≠ q₂ • c a₀) :
    ∃ (U₀ U₁ : Set (UnitAddTorus (Fin r))) (k : ι → ℕ),
      IsOpen U₀ ∧ U₀.Nonempty ∧ IsOpen U₁ ∧ U₁.Nonempty ∧
        (∀ a ∈ s, a ≠ a₀ → k a < M) ∧
        (∀ u ∈ U₀,
          evalIntRow (c a₀) u ∈ torusOpenSector M 0 ∧
            ∀ a ∈ s, a ≠ a₀ → evalIntRow (c a) u ∈ torusOpenSector M (k a)) ∧
        (∀ u ∈ U₁,
          evalIntRow (c a₀) u ∈ torusOpenSector M 1 ∧
            ∀ a ∈ s, a ≠ a₀ → evalIntRow (c a) u ∈ torusOpenSector M (k a)) := by
  classical
  have hM_pos_nat : 0 < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hinvM_pos : 0 < (M : ℝ)⁻¹ := inv_pos.mpr hM_pos
  let t : Finset ι := s.erase a₀
  have ht_mem : ∀ a : ι, a ∈ s → a ≠ a₀ → a ∈ t := by
    intro a has hne
    rw [← Finset.insert_erase ha₀] at has
    exact (Finset.mem_insert.mp has).resolve_left hne
  have ht_nc : ∀ a ∈ t, ∀ q₁ q₂ : ℤ, (q₁ ≠ 0 ∨ q₂ ≠ 0) → q₁ • c a ≠ q₂ • c a₀ := by
    intro a ha
    rcases Finset.mem_erase.mp ha with ⟨hne, has⟩
    exact hnc a has hne
  rcases exists_hyperplane_lattice_avoidance hM_pos_nat c hc₀ t ht_nc with ⟨x₀, hx₀_wall, hx₀_av⟩
  let w₀ : Fin r → ℝ := realRow (c a₀)
  let S₀ : ℝ := dotReal w₀ w₀
  have hS₀_pos : 0 < S₀ := dotReal_self_pos_of_ne_zero hc₀
  let α : ι → ℝ := fun a ↦ dotReal (realRow (c a)) x₀
  let k : ι → ℕ := fun a ↦ ⌊(M : ℝ) * Int.fract (α a)⌋₊
  have hk_props := fun a (ha : a ∈ t) ↦ fract_sector_bounds_of_ne_intCast hM_pos_nat (hx₀_av a ha)
  let η : ι → ℝ := fun a ↦
    min (Int.fract (α a) - (k a : ℝ) / (M : ℝ)) (((k a + 1 : ℕ) : ℝ) / (M : ℝ) - Int.fract (α a))
  have hη_pos : ∀ a ∈ t, 0 < η a := by
    intro a ha
    rcases hk_props a ha with ⟨_, hlo, hhi⟩
    exact lt_min (by linarith) (by linarith)
  let fEps : ι → ℝ := fun a ↦ 4 * (1 + |dotReal (realRow (c a)) w₀|) / η a
  have hfEps_nn : ∀ a ∈ t, 0 ≤ fEps a :=
    fun a ha ↦ div_nonneg (by positivity) (hη_pos a ha).le
  let D_eps : ℝ := 2 * (M : ℝ) * S₀ + ∑ a ∈ t, fEps a
  have hD_eps_ge : 2 * (M : ℝ) * S₀ ≤ D_eps := by
    unfold D_eps
    linarith [Finset.sum_nonneg hfEps_nn]
  have hD_eps_pos : 0 < D_eps := lt_of_lt_of_le (by positivity) hD_eps_ge
  let ε : ℝ := 1 / D_eps
  have hε_pos : 0 < ε := by positivity
  have hεS₀_pos : 0 < ε * S₀ := mul_pos hε_pos hS₀_pos
  have hεS₀_le : ε * S₀ ≤ (M : ℝ)⁻¹ / 2 := by
    have h1 : ε * S₀ ≤ 1 / (2 * (M : ℝ)) := by
      unfold ε
      rw [one_div_mul_eq_div, div_le_div_iff₀ hD_eps_pos (by positivity)]
      nlinarith
    have h2 : 1 / (2 * (M : ℝ)) = (M : ℝ)⁻¹ / 2 := by ring
    linarith
  let l1 : (Fin r → ℝ) → ℝ := fun w ↦ ∑ j : Fin r, |w j|
  have hl1_nn : ∀ w : Fin r → ℝ, 0 ≤ l1 w :=
    fun w ↦ Finset.sum_nonneg (fun j _ ↦ abs_nonneg (w j))
  let fDel : ι → ℝ := fun a ↦ 4 * (1 + l1 (realRow (c a))) / η a
  have hfDel_nn : ∀ a ∈ t, 0 ≤ fDel a :=
    fun a ha ↦ div_nonneg (by linarith [hl1_nn (realRow (c a))]) (hη_pos a ha).le
  let D_del : ℝ := 1 + 4 * (1 + l1 w₀) / (ε * S₀) + ∑ a ∈ t, fDel a
  have hw₀_nn : 0 ≤ 4 * (1 + l1 w₀) / (ε * S₀) :=
    div_nonneg (by linarith [hl1_nn w₀]) hεS₀_pos.le
  have hD_del_pos : 0 < D_del := by
    unfold D_del
    linarith [Finset.sum_nonneg hfDel_nn]
  let δ : ℝ := 1 / D_del
  have hδ_pos : 0 < δ := by positivity
  have hδ_w₀ : l1 w₀ * δ < ε * S₀ / 2 := by
    apply inv_sum_mul_lt_half (hl1_nn w₀) hεS₀_pos hD_del_pos
    unfold D_del
    linarith [Finset.sum_nonneg hfDel_nn]
  let xM : Fin r → ℝ := fun j ↦ x₀ j - ε * w₀ j
  let xP : Fin r → ℝ := fun j ↦ x₀ j + ε * w₀ j
  have h_other :
      ∀ (sgn : ℝ), |sgn| = 1 → ∀ y : Fin r → ℝ,
        (∀ j : Fin r, |y j - (x₀ j + sgn * (ε * w₀ j))| ≤ δ) →
          ∀ a ∈ s, a ≠ a₀ → evalIntRow (c a) (piToTorus y) ∈ torusOpenSector M (k a) := by
    intro sgn hsgn y hy a has hne
    have ha_t := ht_mem a has hne
    have h_eps_a : |dotReal (realRow (c a)) w₀| * ε < η a / 2 :=
      inv_sum_mul_lt_half (abs_nonneg _) (hη_pos a ha_t) hD_eps_pos (by
        have hs := Finset.single_le_sum hfEps_nn ha_t
        unfold D_eps
        linarith [mul_pos hM_pos hS₀_pos])
    have h_del_a : l1 (realRow (c a)) * δ < η a / 2 :=
      inv_sum_mul_lt_half (hl1_nn _) (hη_pos a ha_t) hD_del_pos (by
        have hs := Finset.single_le_sum hfDel_nn ha_t
        unfold D_del
        linarith)
    let ctr : Fin r → ℝ := fun j ↦ x₀ j + sgn * (ε * w₀ j)
    have hbox := abs_dotReal_sub_le (realRow (c a)) ctr y hy
    have hctr_abs : |dotReal (realRow (c a)) ctr - α a| = |dotReal (realRow (c a)) w₀| * ε := by
      have hdiff : dotReal (realRow (c a)) ctr - α a = sgn * (ε * dotReal (realRow (c a)) w₀) := by
        unfold ctr α
        have hf : (fun j ↦ x₀ j + sgn * (ε * w₀ j)) = fun j ↦ x₀ j + (sgn * ε) * w₀ j := by
          ext j
          ring
        rw [hf, dotReal_add_right, dotReal_smul_right]
        ring
      rw [hdiff, abs_mul, hsgn, one_mul, abs_mul, abs_of_pos hε_pos, mul_comm]
    have htot : |dotReal (realRow (c a)) y - α a| < η a := by
      have htri := abs_sub_le (dotReal (realRow (c a)) y) (dotReal (realRow (c a)) ctr) (α a)
      linarith [htri, hbox, hctr_abs, h_eps_a, h_del_a]
    rw [evalIntRow_piToTorus]
    exact mem_torusOpenSector_of_close_to_fract htot
  refine ⟨piToTorus '' Set.univ.pi (fun j ↦ Set.Ioo (xM j - δ) (xM j + δ)),
    piToTorus '' Set.univ.pi (fun j ↦ Set.Ioo (xP j - δ) (xP j + δ)), k,
    isOpen_piToTorus_openCube xM, nonempty_piToTorus_openCube xM hδ_pos,
    isOpen_piToTorus_openCube xP, nonempty_piToTorus_openCube xP hδ_pos,
    fun a has hne ↦ (hk_props a (ht_mem a has hne)).1, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy_le : ∀ j : Fin r, |y j - xM j| ≤ δ := fun j ↦
      abs_le.mpr ⟨by linarith [(hy j (Set.mem_univ j)).1], by linarith [(hy j (Set.mem_univ j)).2]⟩
    refine ⟨?_, ?_⟩
    · rw [evalIntRow_piToTorus]
      have hxM_val : dotReal w₀ xM = (M : ℝ)⁻¹ - ε * S₀ := by
        unfold xM
        rw [dotReal_sub_right, dotReal_smul_right, hx₀_wall, one_div]
      have hy_b := abs_le.mp (abs_dotReal_sub_le w₀ xM y hy_le)
      refine ⟨dotReal w₀ y, ⟨?_, ?_⟩, rfl⟩
      · simp only [Nat.cast_zero, zero_div]
        linarith [hy_b.1, hδ_w₀, hxM_val, hεS₀_le, hεS₀_pos]
      · have h1 : (((0 + 1 : ℕ) : ℝ) / (M : ℝ)) = (M : ℝ)⁻¹ := by norm_num
        rw [h1]
        linarith [hy_b.2, hδ_w₀, hxM_val]
    · refine h_other (-1) (by norm_num) y (fun j ↦ ?_)
      have heq : x₀ j + (-1 : ℝ) * (ε * w₀ j) = xM j := by
        unfold xM
        ring
      rw [heq]
      exact hy_le j
  · rintro _ ⟨y, hy, rfl⟩
    have hy_le : ∀ j : Fin r, |y j - xP j| ≤ δ := fun j ↦
      abs_le.mpr ⟨by linarith [(hy j (Set.mem_univ j)).1], by linarith [(hy j (Set.mem_univ j)).2]⟩
    refine ⟨?_, ?_⟩
    · rw [evalIntRow_piToTorus]
      have hxP_val : dotReal w₀ xP = (M : ℝ)⁻¹ + ε * S₀ := by
        unfold xP
        rw [dotReal_add_right, dotReal_smul_right, hx₀_wall, one_div]
      have hy_b := abs_le.mp (abs_dotReal_sub_le w₀ xP y hy_le)
      refine ⟨dotReal w₀ y, ⟨?_, ?_⟩, rfl⟩
      · have h1 : ((1 : ℕ) : ℝ) / (M : ℝ) = (M : ℝ)⁻¹ := by rw [Nat.cast_one, one_div]
        rw [h1]
        linarith [hy_b.1, hδ_w₀, hxP_val]
      · have h2 : (((1 + 1 : ℕ) : ℝ) / (M : ℝ)) = 2 * (M : ℝ)⁻¹ := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        rw [h2]
        linarith [hy_b.2, hδ_w₀, hxP_val, hεS₀_le, hinvM_pos]
    · refine h_other 1 (by norm_num) y (fun j ↦ ?_)
      have heq : x₀ j + (1 : ℝ) * (ε * w₀ j) = xP j := by
        unfold xP
        ring
      rw [heq]
      exact hy_le j

/-! ### 6. Classical Orbits, Non-Vacuity Witnesses, and Sharpness Counterexamples -/

/-- **Producer 1 (Zero-Dimensional Torus)**: when the coordinate index type `d` is empty, every
sequence `x : ℕ → UnitAddTorus d` is unconditionally equidistributed. -/
theorem isEquidistributedOnTorus_of_isEmpty {d : Type*} [Fintype d] [IsEmpty d]
    (x : ℕ → UnitAddTorus d) :
    IsEquidistributedOnTorus x := by
  rw [isEquidistributedOnTorus_iff_weylCesaro]
  intro m hm
  exact False.elim (hm (funext (fun i ↦ IsEmpty.elim ‹IsEmpty d› i)))

/-- Specialization of `isEquidistributedOnTorus_of_isEmpty` to `UnitAddTorus (Fin 0)`. -/
theorem isEquidistributedOnTorus_fin_zero (x : ℕ → UnitAddTorus (Fin 0)) :
    IsEquidistributedOnTorus x :=
  isEquidistributedOnTorus_of_isEmpty x

/-- **Kronecker's $\sqrt{2}$ Circle Rotation Orbit** on `UnitAddTorus (Fin 1)`:
`n ↦ (n * √2 mod 1)`. -/
noncomputable def kroneckerSqrtTwoOrbit (n : ℕ) : UnitAddTorus (Fin 1) :=
  fun _ ↦ (((n : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))

/-- At step `0`, `kroneckerSqrtTwoOrbit 0` is the zero element of `UnitAddTorus (Fin 1)`. -/
@[scoped simp]
theorem kroneckerSqrtTwoOrbit_zero :
    kroneckerSqrtTwoOrbit 0 = 0 := by
  ext _
  simp [kroneckerSqrtTwoOrbit]

/-- Translation recurrence of `kroneckerSqrtTwoOrbit`: advancing `n` to `n + 1` adds `√2 mod 1`. -/
theorem kroneckerSqrtTwoOrbit_succ (n : ℕ) :
    kroneckerSqrtTwoOrbit (n + 1) =
      kroneckerSqrtTwoOrbit n + fun _ ↦ (Real.sqrt 2 : AddCircle (1 : ℝ)) := by
  ext _
  simp only [kroneckerSqrtTwoOrbit, Pi.add_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rfl

private lemma exp_two_pi_I_int_mul_ne_one_of_irrational {α : ℝ} (hα : Irrational α)
    {k : ℤ} (hk : k ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * α)) ≠ 1 := by
  intro hexp
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨q, hq⟩
  have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcancel : Complex.ofReal ((k : ℝ) * α) = Complex.ofReal (q : ℝ) := by
    apply mul_left_cancel₀ h2pi_ne
    calc
      (2 : ℂ) * Real.pi * Complex.I * Complex.ofReal ((k : ℝ) * α)
          = 2 * Real.pi * Complex.I * ((k : ℂ) * (α : ℂ)) := by
            push_cast
            ring
      _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
      _ = (2 : ℂ) * Real.pi * Complex.I * Complex.ofReal (q : ℝ) := by
            push_cast
            ring
  have hreal_eq : (k : ℝ) * α = (q : ℝ) := Complex.ofReal_inj.mp hcancel
  have hrat : (((q : ℚ) / (k : ℚ) : ℚ) : ℝ) = α := by
    push_cast
    rw [div_eq_iff (Int.cast_ne_zero.mpr hk)]
    linarith [hreal_eq]
  exact hα ⟨(q : ℚ) / (k : ℚ), hrat⟩

/-- **Producer 2 (Kronecker–Weyl 1D Irrational Rotation Theorem)**: for any irrational `α : ℝ`,
the rotation orbit `n ↦ (n * α mod 1)` on `UnitAddTorus (Fin 1)` is equidistributed. -/
theorem isEquidistributedOnTorus_kronecker_of_irrational {α : ℝ} (hα : Irrational α) :
    IsEquidistributedOnTorus
      (fun n : ℕ ↦ fun _ : Fin 1 ↦ (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))) := by
  rw [isEquidistributedOnTorus_iff_weylCesaro]
  intro m hm
  have hm0 : m 0 ≠ 0 := fun h0 ↦ hm (funext (fun i ↦ Subsingleton.elim i 0 ▸ h0))
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m 0 : ℝ) * α))
  have hz_ne_one : z ≠ 1 := exp_two_pi_I_int_mul_ne_one_of_irrational hα hm0
  have hz_sub_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne_one)
  have hz_norm : ‖z‖ = 1 := by
    have hz_fourier : z = fourier (m 0) ((α : ℝ) : AddCircle (1 : ℝ)) := by
      dsimp only [z]
      rw [fourier_coe_apply]
      congr 1
      push_cast
      ring
    rw [hz_fourier, fourier_apply]
    exact Circle.norm_coe _
  have hterm_pow :
      ∀ n : ℕ,
        UnitAddTorus.mFourier m
            (fun _ : Fin 1 ↦ (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))) = z ^ n := by
    intro n
    change (∏ i : Fin 1, fourier (m i) (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))) = z ^ n
    dsimp only [z]
    rw [Fin.prod_univ_one, fourier_coe_apply, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hbound :
      ∀ N : ℕ,
        ‖weylCesaro
            (fun n : ℕ ↦ fun _ : Fin 1 ↦ (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))) m N‖ ≤
          ((N + 1 : ℝ))⁻¹ * (2 / ‖z - 1‖) := by
    intro N
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    unfold weylCesaro
    simp_rw [hterm_pow]
    rw [geom_sum_eq hz_ne_one, norm_mul, norm_inv_nat_add_one, norm_div]
    have hnum_le : ‖z ^ (N + 1) - 1‖ ≤ 2 := by
      calc
        ‖z ^ (N + 1) - 1‖ ≤ ‖z ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ (N + 1) + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hz_norm, one_pow, one_add_one_eq_two]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hnum_le hz_sub_pos.le) (inv_nonneg.mpr hpos.le)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper :
      Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * (2 / ‖z - 1‖)) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_nat_add_one_zero.mul_const (2 / ‖z - 1‖)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper (fun _ ↦ norm_nonneg _) hbound

/-- **Producer 2 (Concrete $\sqrt{2}$ Instance)**: `kroneckerSqrtTwoOrbit` is unconditionally
equidistributed on `UnitAddTorus (Fin 1)`. -/
theorem isEquidistributedOnTorus_kroneckerSqrtTwoOrbit :
    IsEquidistributedOnTorus kroneckerSqrtTwoOrbit :=
  isEquidistributedOnTorus_kronecker_of_irrational irrational_sqrt_two

/-- Topological density of `kroneckerSqrtTwoOrbit` on `UnitAddTorus (Fin 1)`. -/
theorem denseRange_kroneckerSqrtTwoOrbit :
    DenseRange kroneckerSqrtTwoOrbit :=
  isEquidistributedOnTorus_kroneckerSqrtTwoOrbit.denseRange

/-- **Sharpness Counterexample 1 (General Non-Empty Torus)**: no constant sequence on a
positive-dimensional torus (`[Nonempty d]`) is equidistributed. -/
theorem not_isEquidistributedOnTorus_const {d : Type*} [Fintype d] [Nonempty d]
    (u₀ : UnitAddTorus d) :
    ¬ IsEquidistributedOnTorus (fun _ : ℕ ↦ u₀) := by
  intro hx
  let i₀ : d := Classical.arbitrary d
  let m : d → ℤ := fun _ ↦ 1
  have hm_ne : m ≠ 0 := by
    intro h0
    have hi₀ : m i₀ = 0 := congr_fun h0 i₀
    simp [m] at hi₀
  have hlim := (isEquidistributedOnTorus_iff_weylCesaro (fun _ : ℕ ↦ u₀)).mp hx m hm_ne
  have hfun : weylCesaro (fun _ : ℕ ↦ u₀) m = fun _ ↦ UnitAddTorus.mFourier m u₀ :=
    funext (weylCesaro_const u₀ m)
  rw [hfun] at hlim
  have hval_zero : UnitAddTorus.mFourier m u₀ = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hnorm_one : ‖UnitAddTorus.mFourier m u₀‖ = 1 := norm_mFourier_apply m u₀
  rw [hval_zero, norm_zero] at hnorm_one
  norm_num at hnorm_one

/-- **Sharpness Counterexample 1 (`Fin 1` Specialization)**: no constant sequence on
`UnitAddTorus (Fin 1)` is equidistributed. -/
theorem not_isEquidistributedOnTorus_const_fin_one (u₀ : UnitAddTorus (Fin 1)) :
    ¬ IsEquidistributedOnTorus (fun _ : ℕ ↦ u₀) :=
  not_isEquidistributedOnTorus_const u₀

/-- Along any diagonal sequence `n ↦ ![u n, u n]` in `UnitAddTorus (Fin 2)`, the Weyl Cesàro
average at the off-axis frequency `![1, -1]` is identically `1`. -/
theorem weylCesaro_diagonal_one_neg_one (u : ℕ → AddCircle (1 : ℝ)) (N : ℕ) :
    weylCesaro (fun n : ℕ ↦ ![u n, u n]) ![1, -1] N = 1 := by
  unfold weylCesaro
  have hterm :
      ∀ n : ℕ, UnitAddTorus.mFourier (![1, -1] : Fin 2 → ℤ) (![u n, u n]) = 1 := by
    intro n
    change (∏ i : Fin 2, fourier ((![1, -1] : Fin 2 → ℤ) i) ((![u n, u n]) i)) = 1
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← fourier_add]
    norm_num
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  exact inv_mul_cancel₀ (Nat.cast_add_one_ne_zero N)

/-- **Sharpness Counterexample 2 (Diagonal Failure)**: for *every* 1D sequence
`u : ℕ → AddCircle (1 : ℝ)`, the diagonal lift `n ↦ ![u n, u n]` fails joint equidistribution on
`UnitAddTorus (Fin 2)`. -/
theorem not_isEquidistributedOnTorus_diagonal (u : ℕ → AddCircle (1 : ℝ)) :
    ¬ IsEquidistributedOnTorus (fun n : ℕ ↦ ![u n, u n]) := by
  intro hx
  have hm_ne : (![1, -1] : Fin 2 → ℤ) ≠ 0 := by
    intro h0
    have h1 : (![1, -1] : Fin 2 → ℤ) 0 = 0 := congr_fun h0 0
    simp at h1
  have hlim :=
    (isEquidistributedOnTorus_iff_weylCesaro (fun n : ℕ ↦ ![u n, u n])).mp hx ![1, -1] hm_ne
  have hfun : weylCesaro (fun n : ℕ ↦ ![u n, u n]) ![1, -1] = fun _ ↦ (1 : ℂ) :=
    funext (weylCesaro_diagonal_one_neg_one u)
  rw [hfun] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Coordinatewise 1D equidistribution does *not* imply 2D joint equidistribution: the $\sqrt{2}$
rotation is equidistributed in 1D, whereas its diagonal embedding in `UnitAddTorus (Fin 2)` is not
equidistributed. -/
theorem kroneckerSqrtTwo_marginal_equidistributed_not_diagonal :
    IsEquidistributedOnTorus kroneckerSqrtTwoOrbit ∧
      ¬ IsEquidistributedOnTorus
        (fun n : ℕ ↦
          ![(((n : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)),
            (((n : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))]) :=
  ⟨isEquidistributedOnTorus_kroneckerSqrtTwoOrbit,
    not_isEquidistributedOnTorus_diagonal
      (fun n : ℕ ↦ (((n : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)))⟩

/-- **Concrete Non-Vacuity Witness for `exists_torus_open_wall_crossing`**: on
`UnitAddTorus (Fin 2)` with `M = 3` and the non-collinear rows `![1, 0]` and `![1, 1]`, there
exist disjoint non-empty open subsets `U₀, U₁` and a sector `k : Fin 3` separating `![1, 0]`
across sectors `0` and `1` while holding `![1, 1]` inside sector `k`. -/
theorem exists_planar_wall_crossing_witness :
    ∃ (U₀ U₁ : Set (UnitAddTorus (Fin 2))) (k : Fin 3),
      IsOpen U₀ ∧ U₀.Nonempty ∧ IsOpen U₁ ∧ U₁.Nonempty ∧ Disjoint U₀ U₁ ∧
        (∀ u ∈ U₀,
          evalIntRow ![1, 0] u ∈ torusOpenSector 3 0 ∧
            evalIntRow ![1, 1] u ∈ torusOpenSector 3 k.1) ∧
        (∀ u ∈ U₁,
          evalIntRow ![1, 0] u ∈ torusOpenSector 3 1 ∧
            evalIntRow ![1, 1] u ∈ torusOpenSector 3 k.1) := by
  let c : Fin 2 → Fin 2 → ℤ := Fin.cases (![1, 0] : Fin 2 → ℤ) (fun _ ↦ ![1, 1])
  have hc0 : c 0 ≠ 0 := by
    intro h0
    have h00 : c 0 0 = 0 := congr_fun h0 0
    simp [c] at h00
  have hnc :
      ∀ a ∈ (Finset.univ : Finset (Fin 2)), a ≠ 0 →
        ∀ q₁ q₂ : ℤ, (q₁ ≠ 0 ∨ q₂ ≠ 0) → q₁ • c a ≠ q₂ • c 0 := by
    intro a _ ha q₁ q₂ hq hcol
    have ha1 : a = 1 := by omega
    subst ha1
    have hcoord1 : (q₁ • c 1) 1 = (q₂ • c 0) 1 := congr_fun hcol 1
    have hcoord0 : (q₁ • c 1) 0 = (q₂ • c 0) 0 := congr_fun hcol 0
    change q₁ * 1 = q₂ * 0 at hcoord1
    change q₁ * 1 = q₂ * 1 at hcoord0
    rcases hq with hq₁ | hq₂
    · exact hq₁ (by linarith)
    · exact hq₂ (by linarith)
  rcases exists_torus_open_wall_crossing (by omega : 2 ≤ 3) Finset.univ
      (Finset.mem_univ (0 : Fin 2)) c hc0 hnc with
    ⟨U₀, U₁, k, hU₀_open, hU₀_ne, hU₁_open, hU₁_ne, hk_lt, hU₀_sec, hU₁_sec⟩
  have hk1_lt : k 1 < 3 := hk_lt 1 (Finset.mem_univ 1) (by decide)
  have hdisj_sec : Disjoint (torusOpenSector 3 0) (torusOpenSector 3 1) :=
    disjoint_torusOpenSector (by omega) (by omega) (by omega)
  have hdisj_U : Disjoint U₀ U₁ := by
    rw [Set.disjoint_left]
    intro u hu₀ hu₁
    exact Set.disjoint_left.mp hdisj_sec (hU₀_sec u hu₀).1 (hU₁_sec u hu₁).1
  refine ⟨U₀, U₁, ⟨k 1, hk1_lt⟩, hU₀_open, hU₀_ne, hU₁_open, hU₁_ne, hdisj_U, ?_, ?_⟩
  · intro u hu
    rcases hU₀_sec u hu with ⟨h0, hrest⟩
    exact ⟨h0, hrest 1 (Finset.mem_univ 1) (by decide)⟩
  · intro u hu
    rcases hU₁_sec u hu with ⟨h1, hrest⟩
    exact ⟨h1, hrest 1 (Finset.mem_univ 1) (by decide)⟩

/-- **Sharpness Counterexample for Wall-Crossing Non-Collinearity (`hnc`)**: when two integer linear
forms are collinear (`![1]` and `![1]` on `UnitAddTorus (Fin 1)`), no non-empty subsets `U₀, U₁` and
sector index `k < 3` can separate the first form into sectors `0` and `1` while keeping the second
form inside sector `k`. -/
theorem not_exists_wall_crossing_collinear :
    ¬ ∃ (U₀ U₁ : Set (UnitAddTorus (Fin 1))) (k : ℕ),
      U₀.Nonempty ∧ U₁.Nonempty ∧ k < 3 ∧
        (∀ u ∈ U₀,
          evalIntRow ![1] u ∈ torusOpenSector 3 0 ∧
            evalIntRow ![1] u ∈ torusOpenSector 3 k) ∧
        (∀ u ∈ U₁,
          evalIntRow ![1] u ∈ torusOpenSector 3 1 ∧
            evalIntRow ![1] u ∈ torusOpenSector 3 k) := by
  rintro ⟨U₀, U₁, k, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩, hk, h₀, h₁⟩
  rcases h₀ u₀ hu₀ with ⟨hu₀_0, hu₀_k⟩
  rcases h₁ u₁ hu₁ with ⟨hu₁_1, hu₁_k⟩
  have hk_eq_0 : k = 0 := by
    by_contra hk0
    exact Set.disjoint_left.mp
      (disjoint_torusOpenSector (by omega : 0 < 3) hk (Ne.symm hk0)) hu₀_0 hu₀_k
  have hk_eq_1 : k = 1 := by
    by_contra hk1
    exact Set.disjoint_left.mp
      (disjoint_torusOpenSector (by omega : 1 < 3) hk (Ne.symm hk1)) hu₁_1 hu₁_k
  omega

end Iwasawa.WeylTorusEquidistribution
end
