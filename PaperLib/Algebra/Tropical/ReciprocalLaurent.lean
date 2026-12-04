module

public import PaperLib.Algebra.Tropical.AmoebaComplement

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Reciprocal Laurent Series, Amoeba Complement Bijection, and Power-Series Components

This module formalizes Corollary 1.6 of Gelfand, Kapranov, and Zelevinsky, *Discriminants,
Resultants and Multidimensional Determinants* (Birkhäuser, 1994/2008), Chapter 6, Section 1,
together with the characterization of the power-series amoeba complement component for ordinary
polynomials with nonzero constant term, under standard Lean axioms:

1. **Polycircle Fourier Extraction and Uniqueness of Convergent Laurent Series**:
   When `ι` is finite and `x ∈ AddMonoidAlgebra.laurentLogConvSet c`, normalized Fourier
   integration of `AddMonoidAlgebra.laurentSeriesEval c` over the polycircle
   `θ ↦ Complex.polyTorus x θ` on `[0, 2π]^ι` recovers every coefficient `c α`
   (`AddMonoidAlgebra.laurentSeries_polycircle_fourier_eq`), yielding uniqueness of convergent
   Laurent series from agreement on a single torus fiber
   (`AddMonoidAlgebra.eq_of_laurentSeriesEval_eq_on_torusLog`).
2. **Bijection Between Amoeba Complement Components and Reciprocal Laurent Expansions**:
   `AddMonoidAlgebra.IsReciprocalLaurentSeries f c` characterizes formal Laurent series `c` with
   nonempty open logarithmic convergence domain on which `f(z) · Φ_c(z) = 1`. Every such `c`
   coincides with `f.amoebaComplCoeff x₀` for any `x₀ ∈ laurentLogConvDomain c` and has
   `laurentLogConvDomain c = connectedComponentIn (Complex.amoeba (torusZeroLocus {f}))ᶜ x₀`,
   inducing the canonical equivalence
   `AddMonoidAlgebra.amoebaComplComponentEquivReciprocalLaurent` on
   `AddMonoidAlgebra.AmoebaComplComponent f`.
3. **Power-Series Component Characterization**:
   For `AddMonoidAlgebra.IsNonnegSupportLaurent f` with `f.coeff 0 ≠ 0`, the negative diagonal
   rays `fun _ ↦ -N` (`N ≥ N₀ > 0`) lie in `f.ronkinRegion 0` and belong to a single connected
   component of `(Complex.amoeba (torusZeroLocus {f}))ᶜ` whose reciprocal Laurent expansion
   satisfies `AddMonoidAlgebra.IsPowerSeriesCoeff`; conversely, a reciprocal Laurent series of `f`
   has nonnegative exponent support if and only if it arises from this component, yielding unique
   existence (`AddMonoidAlgebra.existsUnique_isReciprocalLaurentSeries_and_isPowerSeriesCoeff`).
4. **Planar Trinomial Benchmarks**:
   For `1 - Z₀ - Z₁` in `AddMonoidAlgebra ℂ (Fin 2 →₀ ℤ)`, `![-2, -2]` lies in the power-series
   component while `![2, 0]` lies in a distinct amoeba complement component whose reciprocal
   Laurent series has strictly negative exponents.

## Main declarations

* `AddMonoidAlgebra.laurentSeries_polycircle_fourier_eq`,
  `AddMonoidAlgebra.eq_of_laurentSeriesEval_polyTorus_eq`,
  `AddMonoidAlgebra.eq_of_laurentSeriesEval_eq_on_torusLog`
* `AddMonoidAlgebra.IsReciprocalLaurentSeries`,
  `AddMonoidAlgebra.laurentLogConvDomain_subset_compl_amoeba_of_isReciprocalLaurentSeries`,
  `AddMonoidAlgebra.isReciprocalLaurentSeries_amoebaComplCoeff`,
  `AddMonoidAlgebra.eq_amoebaComplCoeff_of_isReciprocalLaurentSeries`,
  `AddMonoidAlgebra.laurentLogConvDomain_eq_connectedComponentIn_of_isReciprocalLaurentSeries`
* `AddMonoidAlgebra.AmoebaComplComponent`,
  `AddMonoidAlgebra.amoebaComplComponentEquivReciprocalLaurent`,
  `AddMonoidAlgebra.laurentLogConvDomain_amoebaComplComponentEquivReciprocalLaurent`,
  `AddMonoidAlgebra.coe_amoebaComplComponentEquivReciprocalLaurent_symm_apply`
* `AddMonoidAlgebra.IsNonnegSupportLaurent`, `AddMonoidAlgebra.IsPowerSeriesCoeff`,
  `AddMonoidAlgebra.ronkinRegion_zero_downward_closed`,
  `AddMonoidAlgebra.laurentLogConvDomain_downward_closed_of_isPowerSeriesCoeff`,
  `AddMonoidAlgebra.exists_neg_const_mem_ronkinRegion_zero`,
  `AddMonoidAlgebra.isPowerSeriesCoeff_amoebaComplCoeff_of_mem_ronkinRegion_zero`,
  `AddMonoidAlgebra.eq_amoebaComplCoeff_of_isReciprocalLaurentSeries_of_isPowerSeriesCoeff`,
  `AddMonoidAlgebra.existsUnique_isReciprocalLaurentSeries_and_isPowerSeriesCoeff`
* `AddMonoidAlgebra.planarOneSubVars`,
  `AddMonoidAlgebra.isPowerSeriesCoeff_planarOneSubVars_neg_two`,
  `AddMonoidAlgebra.not_isPowerSeriesCoeff_planarOneSubVars_two_zero`,
  `AddMonoidAlgebra.connectedComponentIn_planarOneSubVars_ne`
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Finset Real

namespace AddMonoidAlgebra

/-! ### Polycircle Fourier extraction and uniqueness of convergent Laurent series -/

section PolycircleUniqueness

private noncomputable def rPolyCube (ι : Type*) : Set (ι → ℝ) :=
  univ.pi fun _ : ι ↦ Icc (0 : ℝ) (2 * Real.pi)

private theorem rIsCompact_polyCube {ι : Type*} : IsCompact (rPolyCube ι) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem rPolyCube_eq_Icc (ι : Type*) :
    rPolyCube ι = Icc (fun _ : ι ↦ (0 : ℝ)) (fun _ : ι ↦ 2 * Real.pi) := by
  ext θ
  simp [rPolyCube, Pi.le_def]

private theorem rVolume_polyCube_lt_top {ι : Type*} [Fintype ι] :
    volume (rPolyCube ι) < ∞ := by
  rw [rPolyCube_eq_Icc, Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private theorem rVolume_real_polyCube {ι : Type*} [Fintype ι] :
    volume.real (rPolyCube ι) = (2 * Real.pi) ^ Fintype.card ι := by
  rw [Measure.real, rPolyCube_eq_Icc,
    Real.volume_Icc_pi_toReal (fun _ ↦ (by positivity : (0 : ℝ) ≤ 2 * Real.pi))]
  simp

private theorem rExpPairing_eq_fintype_sum {ι : Type*} [Fintype ι] (α : ι →₀ ℤ) (x : ι → ℝ) :
    expPairing α x = ∑ i : ι, (α i : ℝ) * x i := by
  rw [expPairing_def, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]

private theorem rPolyTorus_monomial_eq_exp {ι : Type*} [Fintype ι] (α : ι →₀ ℤ) (x θ : ι → ℝ) :
    α.prod (fun i m ↦ (Complex.polyTorus x θ i) ^ m) =
      Complex.exp (∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)) := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.polyTorus_apply, ← Complex.exp_int_mul]

private theorem rNorm_exp_neg_polyTorus_sum {ι : Type*} [Fintype ι] (γ : ι →₀ ℤ) (x θ : ι → ℝ) :
    ‖Complex.exp (-∑ i : ι, (γ i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))‖ =
      Real.exp (-expPairing γ x) := by
  rw [Complex.norm_exp, rExpPairing_eq_fintype_sum]
  congr 1
  simp [Complex.neg_re]

private theorem rIntegral_Icc_exp_int_mul_I (m : ℤ) :
    (∫ t in Icc (0 : ℝ) (2 * Real.pi), Complex.exp (-(m : ℂ) * Complex.I * (t : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hm : m = 0
  · subst hm
    simp [Complex.real_smul]
  · simp only [hm, ↓reduceIte]
    have hc : -(m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hm)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hexp : Complex.exp (-(m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : -(m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    rw [hexp]
    simp

private theorem rIntegral_polyCube_exp {ι : Type*} [Fintype ι] [DecidableEq (ι →₀ ℤ)]
    (γ : ι →₀ ℤ) (x : ι → ℝ) :
    (2 * Real.pi)⁻¹ ^ Fintype.card ι •
      (∫ θ in rPolyCube ι,
        Complex.exp (-∑ i : ι, (γ i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) =
      if γ = 0 then 1 else 0 := by
  by_cases hγ : γ = 0
  · subst hγ
    have h1 : (∫ θ in rPolyCube ι,
        Complex.exp (-∑ i : ι, ((0 : ι →₀ ℤ) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) =
        ∫ _ in rPolyCube ι, (1 : ℂ) := by
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun _ _ ↦ ?_
      simp
    simp only [↓reduceIte]
    rw [h1, setIntegral_const, rVolume_real_polyCube, inv_pow, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  · simp only [hγ, ↓reduceIte]
    have hex : ∃ i₀ : ι, γ i₀ ≠ 0 := by
      by_contra! hall
      exact hγ (Finsupp.ext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hrew : (fun θ : ι → ℝ ↦
        Complex.exp (-∑ i : ι, (γ i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) =
        fun θ : ι → ℝ ↦ ∏ i : ι,
          (Complex.exp (-(γ i : ℂ) * (x i : ℂ)) *
            Complex.exp (-(γ i : ℂ) * Complex.I * (θ i : ℂ))) := by
      ext θ
      rw [← Finset.sum_neg_distrib, Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      ring
    have hvol : (volume : Measure (ι → ℝ)).restrict (rPolyCube ι) =
        Measure.pi (fun _ : ι ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) (2 * Real.pi))) :=
      Measure.restrict_pi_pi (μ := fun _ : ι ↦ (volume : Measure ℝ)) _
    have hint0 : (∫ θ in rPolyCube ι,
        Complex.exp (-∑ i : ι, (γ i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) = 0 := by
      rw [hrew, hvol,
        integral_fintype_prod_eq_prod
          (f := fun i (t : ℝ) ↦ Complex.exp (-(γ i : ℂ) * (x i : ℂ)) *
            Complex.exp (-(γ i : ℂ) * Complex.I * (t : ℂ)))]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [integral_const_mul, rIntegral_Icc_exp_int_mul_I (γ i₀)]
      simp [hi₀]
    rw [hint0, smul_zero]

/-- **Polycircle Fourier Coefficient Extraction**: when `ι` is finite and
`x ∈ laurentLogConvSet c`, every coefficient `c α` is recovered from `laurentSeriesEval c` along
the polycircle `Complex.polyTorus x` by normalized Fourier integration over `[0, 2π]^ι`. -/
theorem laurentSeries_polycircle_fourier_eq {ι : Type*} [Fintype ι]
    {c : (ι →₀ ℤ) → ℂ} {x : ι → ℝ} (hx : x ∈ laurentLogConvSet c) (α : ι →₀ ℤ) :
    (2 * Real.pi)⁻¹ ^ Fintype.card ι •
      (∫ θ in univ.pi (fun _ : ι ↦ Icc (0 : ℝ) (2 * Real.pi)),
        laurentSeriesEval c (Complex.polyTorus x θ) *
          Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) =
      c α := by
  classical
  have : Countable (ι →₀ ℤ) :=
    (Finsupp.equivFunOnFinite (α := ι) (M := ℤ)).injective.countable
  let μ : Measure (ι → ℝ) := (volume : Measure (ι → ℝ)).restrict (rPolyCube ι)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact rVolume_polyCube_lt_top⟩
  let F : (ι →₀ ℤ) → (ι → ℝ) → ℂ := fun β θ ↦
    c β * Complex.exp (-∑ i : ι, ((α - β) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))
  have hpt : ∀ θ : ι → ℝ,
      laurentSeriesEval c (Complex.polyTorus x θ) *
        Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)) =
      ∑' β : ι →₀ ℤ, F β θ := by
    intro θ
    rw [laurentSeriesEval_def, ← tsum_mul_right]
    refine tsum_congr fun β ↦ ?_
    rw [rPolyTorus_monomial_eq_exp, mul_assoc, ← Complex.exp_add]
    dsimp only [F]
    congr 1
    congr 1
    rw [← Finset.sum_neg_distrib
        (f := fun i : ι ↦ (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)),
      ← Finset.sum_neg_distrib
        (f := fun i : ι ↦ ((α - β) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finsupp.coe_sub, Pi.sub_apply, Int.cast_sub]
    ring
  have hF_int : ∀ β : ι →₀ ℤ, Integrable (F β) μ := by
    intro β
    have hcont : Continuous (F β) := by dsimp [F]; fun_prop
    exact hcont.continuousOn.integrableOn_compact rIsCompact_polyCube
  have hF_norm : ∀ (β : ι →₀ ℤ) (θ : ι → ℝ),
      ‖F β θ‖ = (‖c β‖ * Real.exp (expPairing β x)) * Real.exp (-expPairing α x) := by
    intro β θ
    dsimp only [F]
    rw [norm_mul, rNorm_exp_neg_polyTorus_sum, expPairing_sub, neg_sub, sub_eq_add_neg,
      Real.exp_add, mul_assoc]
  have hF_sum : Summable fun β : ι →₀ ℤ ↦ ∫ θ, ‖F β θ‖ ∂μ := by
    have hcongr : (fun β : ι →₀ ℤ ↦ ∫ θ, ‖F β θ‖ ∂μ) =
        fun β : ι →₀ ℤ ↦
          μ.real univ * ((‖c β‖ * Real.exp (expPairing β x)) * Real.exp (-expPairing α x)) := by
      ext β
      simp_rw [hF_norm β, integral_const, smul_eq_mul]
    rw [hcongr]
    exact (((mem_laurentLogConvSet_iff.mp hx).mul_right
      (Real.exp (-expPairing α x))).mul_left (μ.real univ))
  change (2 * Real.pi)⁻¹ ^ Fintype.card ι •
    (∫ θ, laurentSeriesEval c (Complex.polyTorus x θ) *
      Complex.exp (-∑ i : ι, (α i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I)) ∂μ) = c α
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  let r : ℝ := (2 * Real.pi)⁻¹ ^ Fintype.card ι
  change r • (∑' β : ι →₀ ℤ, ∫ θ, F β θ ∂μ) = c α
  rw [Complex.real_smul, ← tsum_mul_left]
  have hterm : ∀ β : ι →₀ ℤ,
      (r : ℂ) * (∫ θ, F β θ ∂μ) = if β = α then c α else 0 := by
    intro β
    dsimp only [F]
    rw [integral_const_mul, ← mul_assoc, mul_comm (r : ℂ), mul_assoc, ← Complex.real_smul]
    change c β * (r • ∫ θ in rPolyCube ι,
      Complex.exp (-∑ i : ι, ((α - β) i : ℂ) * ((x i : ℂ) + (θ i : ℂ) * Complex.I))) = _
    rw [rIntegral_polyCube_exp (α - β) x]
    by_cases hβα : β = α
    · subst hβα; simp
    · have hsub : α - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβα)
      simp [hβα, hsub]
  simp_rw [hterm]
  simp

/-- **Uniqueness of Convergent Laurent Series on a Polycircle**: if two formal Laurent series
converge absolutely at `x` and agree everywhere on `θ ↦ Complex.polyTorus x θ`, then `c₁ = c₂`. -/
theorem eq_of_laurentSeriesEval_polyTorus_eq {ι : Type*} [Finite ι]
    {c₁ c₂ : (ι →₀ ℤ) → ℂ} {x : ι → ℝ}
    (hc₁ : x ∈ laurentLogConvSet c₁) (hc₂ : x ∈ laurentLogConvSet c₂)
    (heval : ∀ θ : ι → ℝ,
      laurentSeriesEval c₁ (Complex.polyTorus x θ) =
        laurentSeriesEval c₂ (Complex.polyTorus x θ)) :
    c₁ = c₂ := by
  cases nonempty_fintype ι
  ext α
  rw [← laurentSeries_polycircle_fourier_eq hc₁ α, ← laurentSeries_polycircle_fourier_eq hc₂ α]
  simp_rw [heval]

/-- **Uniqueness of Convergent Laurent Series on a Torus Fiber**: if `x` lies in both
`laurentLogConvSet c₁` and `laurentLogConvSet c₂` (`[Finite ι]`) and `laurentSeriesEval c₁` agrees
with `laurentSeriesEval c₂` on `{z ∈ Complex.algebraicTorus ι | Complex.torusLog z = x}`, then
`c₁ = c₂`. -/
theorem eq_of_laurentSeriesEval_eq_on_torusLog {ι : Type*} [Finite ι]
    {c₁ c₂ : (ι →₀ ℤ) → ℂ} {x : ι → ℝ}
    (hc₁ : x ∈ laurentLogConvSet c₁) (hc₂ : x ∈ laurentLogConvSet c₂)
    (heval : ∀ z ∈ Complex.algebraicTorus ι, Complex.torusLog z = x →
      laurentSeriesEval c₁ z = laurentSeriesEval c₂ z) :
    c₁ = c₂ :=
  eq_of_laurentSeriesEval_polyTorus_eq hc₁ hc₂ fun θ ↦
    heval _ (Complex.polyTorus_mem_algebraicTorus x θ) (Complex.torusLog_polyTorus x θ)

end PolycircleUniqueness

/-! ### Bijection between amoeba complement components and reciprocal Laurent series -/

section BijectionGKZCor16

/-- A formal Laurent coefficient family `c : (ι →₀ ℤ) → ℂ` is a *convergent reciprocal Laurent
series* for `f : AddMonoidAlgebra ℂ (ι →₀ ℤ)` if its open logarithmic domain of convergence
`laurentLogConvDomain c` is nonempty and `f.laurentEval z * laurentSeriesEval c z = 1` whenever
`z ∈ Complex.algebraicTorus ι` satisfies `Complex.torusLog z ∈ laurentLogConvDomain c`. -/
def IsReciprocalLaurentSeries {ι : Type*} (f : AddMonoidAlgebra ℂ (ι →₀ ℤ))
    (c : (ι →₀ ℤ) → ℂ) : Prop :=
  (laurentLogConvDomain c).Nonempty ∧
    ∀ z ∈ Complex.algebraicTorus ι, Complex.torusLog z ∈ laurentLogConvDomain c →
      f.laurentEval z * laurentSeriesEval c z = 1

/-- Explicit defining formula for `AddMonoidAlgebra.IsReciprocalLaurentSeries`. -/
theorem isReciprocalLaurentSeries_def {ι : Type*} (f : AddMonoidAlgebra ℂ (ι →₀ ℤ))
    (c : (ι →₀ ℤ) → ℂ) :
    f.IsReciprocalLaurentSeries c =
      ((laurentLogConvDomain c).Nonempty ∧
        ∀ z ∈ Complex.algebraicTorus ι, Complex.torusLog z ∈ laurentLogConvDomain c →
          f.laurentEval z * laurentSeriesEval c z = 1) := by rfl

@[simp, grind =]
theorem isReciprocalLaurentSeries_iff {ι : Type*} {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {c : (ι →₀ ℤ) → ℂ} :
    f.IsReciprocalLaurentSeries c ↔
      (laurentLogConvDomain c).Nonempty ∧
        ∀ z ∈ Complex.algebraicTorus ι, Complex.torusLog z ∈ laurentLogConvDomain c →
          f.laurentEval z * laurentSeriesEval c z = 1 := by rfl

/-- The logarithmic convergence domain of any reciprocal Laurent series of `f` is disjoint from the
amoeba of `f`. -/
theorem laurentLogConvDomain_subset_compl_amoeba_of_isReciprocalLaurentSeries {ι : Type*}
    {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {c : (ι →₀ ℤ) → ℂ}
    (hc : f.IsReciprocalLaurentSeries c) :
    laurentLogConvDomain c ⊆ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ := by
  intro x hx hamoeba
  rcases Complex.mem_amoeba_iff.mp hamoeba with ⟨z, hz0, hzT, rfl⟩
  have hmul := (isReciprocalLaurentSeries_iff.mp hc).2 z hzT hx
  have hzero : f.laurentEval z = 0 := (mem_torusZeroLocus_iff.mp hz0).2 f (Set.mem_singleton f)
  rw [hzero, zero_mul] at hmul
  exact zero_ne_one hmul

/-- Every point `x₀ ∈ (Complex.amoeba (torusZeroLocus {f}))ᶜ` defines a convergent reciprocal
Laurent series `f.amoebaComplCoeff x₀` of `f`. -/
theorem isReciprocalLaurentSeries_amoebaComplCoeff {ι : Type*} [Fintype ι]
    {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ) :
    f.IsReciprocalLaurentSeries (f.amoebaComplCoeff x₀) := by
  rw [isReciprocalLaurentSeries_iff]
  refine ⟨⟨x₀, ?_⟩, fun z hz hlog ↦
    laurentEval_mul_laurentSeriesEval_amoebaComplCoeff hx₀ hz
      (laurentLogConvDomain_subset_laurentLogConvSet _ hlog)⟩
  rw [← connectedComponentIn_eq_laurentLogConvDomain hx₀]
  exact mem_connectedComponentIn hx₀

/-- Any reciprocal Laurent series `c` of `f` coincides with the polycircle Cauchy–Laurent family
`f.amoebaComplCoeff x₀` at every point `x₀ ∈ laurentLogConvDomain c`. -/
theorem eq_amoebaComplCoeff_of_isReciprocalLaurentSeries {ι : Type*} [Fintype ι]
    {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {c : (ι →₀ ℤ) → ℂ}
    (hc : f.IsReciprocalLaurentSeries c) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ laurentLogConvDomain c) :
    c = f.amoebaComplCoeff x₀ := by
  have hx₀_compl : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ :=
    laurentLogConvDomain_subset_compl_amoeba_of_isReciprocalLaurentSeries hc hx₀
  have hx₀_c : x₀ ∈ laurentLogConvSet c := laurentLogConvDomain_subset_laurentLogConvSet c hx₀
  have hx₀_f : x₀ ∈ laurentLogConvSet (f.amoebaComplCoeff x₀) := by
    rw [← connectedComponentIn_eq_laurentLogConvSet hx₀_compl]
    exact mem_connectedComponentIn hx₀_compl
  refine eq_of_laurentSeriesEval_eq_on_torusLog hx₀_c hx₀_f fun z hz hz_log ↦ ?_
  have hmul₁ : f.laurentEval z * laurentSeriesEval c z = 1 :=
    (isReciprocalLaurentSeries_iff.mp hc).2 z hz (hz_log ▸ hx₀)
  have hmul₂ : f.laurentEval z * laurentSeriesEval (f.amoebaComplCoeff x₀) z = 1 :=
    laurentEval_mul_laurentSeriesEval_amoebaComplCoeff hx₀_compl hz (hz_log ▸ hx₀_f)
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hmul₁) (hmul₁.trans hmul₂.symm)

/-- **GKZ Chapter 6, Corollary 1.6 (Domain Characterization)**: for every reciprocal Laurent series
`c` of `f` (`[Finite ι]`) and every `x₀ ∈ laurentLogConvDomain c`, the convergence domain
`laurentLogConvDomain c` equals the connected component of `x₀` in
`(Complex.amoeba (torusZeroLocus {f}))ᶜ`. -/
theorem laurentLogConvDomain_eq_connectedComponentIn_of_isReciprocalLaurentSeries
    {ι : Type*} [Finite ι] {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {c : (ι →₀ ℤ) → ℂ}
    (hc : f.IsReciprocalLaurentSeries c) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ laurentLogConvDomain c) :
    laurentLogConvDomain c =
      connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀ := by
  cases nonempty_fintype ι
  have hx₀_compl : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ :=
    laurentLogConvDomain_subset_compl_amoeba_of_isReciprocalLaurentSeries hc hx₀
  rw [eq_amoebaComplCoeff_of_isReciprocalLaurentSeries hc hx₀,
    connectedComponentIn_eq_laurentLogConvDomain hx₀_compl]

/-- Subtype of nonempty connected components of the amoeba complement
`(Complex.amoeba (torusZeroLocus {f}))ᶜ` in `ι → ℝ`. -/
@[expose] def AmoebaComplComponent {ι : Type*} (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) : Type _ :=
  {U : Set (ι → ℝ) //
    U.Nonempty ∧
      ∃ x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ,
        U = connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀}

/-- **GKZ Chapter 6, Corollary 1.6 (Bijection of Components and Reciprocal Laurent Series)**: when
`ι` is finite, nonempty connected components of `(Complex.amoeba (torusZeroLocus {f}))ᶜ` stand in
canonical bijection with convergent reciprocal Laurent expansions of `f`, pairing each component
`U` with the unique reciprocal Laurent series whose logarithmic convergence domain equals `U`. -/
noncomputable def amoebaComplComponentEquivReciprocalLaurent {ι : Type*} [Finite ι]
    (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) :
    f.AmoebaComplComponent ≃ {c : (ι →₀ ℤ) → ℂ // f.IsReciprocalLaurentSeries c} where
  toFun U :=
    let _ : Fintype ι := Fintype.ofFinite ι
    ⟨f.amoebaComplCoeff U.2.2.choose,
      isReciprocalLaurentSeries_amoebaComplCoeff U.2.2.choose_spec.1⟩
  invFun c :=
    ⟨laurentLogConvDomain c.1, c.2.1, c.2.1.some,
      laurentLogConvDomain_subset_compl_amoeba_of_isReciprocalLaurentSeries c.2 c.2.1.some_mem,
      laurentLogConvDomain_eq_connectedComponentIn_of_isReciprocalLaurentSeries c.2
        c.2.1.some_mem⟩
  left_inv U := by
    let _ : Fintype ι := Fintype.ofFinite ι
    apply Subtype.ext
    dsimp only
    rw [← connectedComponentIn_eq_laurentLogConvDomain U.2.2.choose_spec.1]
    exact U.2.2.choose_spec.2.symm
  right_inv c := by
    let _ : Fintype ι := Fintype.ofFinite ι
    apply Subtype.ext
    dsimp only
    have hc_eq :
        laurentLogConvDomain c.1 =
          connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ c.2.1.some :=
      laurentLogConvDomain_eq_connectedComponentIn_of_isReciprocalLaurentSeries c.2 c.2.1.some_mem
    have hex :
        ∃ x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ,
          laurentLogConvDomain c.1 =
            connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀ :=
      ⟨c.2.1.some,
        laurentLogConvDomain_subset_compl_amoeba_of_isReciprocalLaurentSeries c.2 c.2.1.some_mem,
        hc_eq⟩
    have hchoose_mem : hex.choose ∈ laurentLogConvDomain c.1 :=
      hex.choose_spec.2.ge (mem_connectedComponentIn hex.choose_spec.1)
    exact (eq_amoebaComplCoeff_of_isReciprocalLaurentSeries c.2 hchoose_mem).symm

@[simp]
theorem coe_amoebaComplComponentEquivReciprocalLaurent_symm_apply {ι : Type*} [Finite ι]
    (f : AddMonoidAlgebra ℂ (ι →₀ ℤ))
    (c : {c : (ι →₀ ℤ) → ℂ // f.IsReciprocalLaurentSeries c}) :
    (f.amoebaComplComponentEquivReciprocalLaurent.symm c).1 = laurentLogConvDomain c.1 := by rfl

@[simp]
theorem laurentLogConvDomain_amoebaComplComponentEquivReciprocalLaurent {ι : Type*} [Finite ι]
    (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (U : f.AmoebaComplComponent) :
    laurentLogConvDomain (f.amoebaComplComponentEquivReciprocalLaurent U).1 = U.1 := by
  change (f.amoebaComplComponentEquivReciprocalLaurent.symm
    (f.amoebaComplComponentEquivReciprocalLaurent U)).1 = U.1
  rw [Equiv.symm_apply_apply]

/-- Over `[Fintype ι]`, evaluating `f.amoebaComplComponentEquivReciprocalLaurent U` yields
`f.amoebaComplCoeff x₀` for any basepoint `x₀ ∈ U.1`. -/
theorem amoebaComplComponentEquivReciprocalLaurent_apply_coe_eq_amoebaComplCoeff
    {ι : Type*} [Fintype ι] (f : AddMonoidAlgebra ℂ (ι →₀ ℤ))
    (U : f.AmoebaComplComponent) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U.1) :
    (f.amoebaComplComponentEquivReciprocalLaurent U).1 = f.amoebaComplCoeff x₀ := by
  have hx₀_dom : x₀ ∈ laurentLogConvDomain (f.amoebaComplComponentEquivReciprocalLaurent U).1 := by
    rwa [laurentLogConvDomain_amoebaComplComponentEquivReciprocalLaurent]
  exact eq_amoebaComplCoeff_of_isReciprocalLaurentSeries
    (f.amoebaComplComponentEquivReciprocalLaurent U).2 hx₀_dom

end BijectionGKZCor16

/-! ### Nonnegative-support polynomials and the power-series amoeba complement component -/

section PowerSeriesComponent

/-- Predicate that a Laurent polynomial `f : AddMonoidAlgebra ℂ (ι →₀ ℤ)` has only nonnegative
exponents (`∀ α ∈ f.coeff.support, ∀ i, 0 ≤ α i`), i.e., comes from an ordinary polynomial. -/
def IsNonnegSupportLaurent {ι : Type*} (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) : Prop :=
  ∀ α ∈ f.coeff.support, ∀ i : ι, 0 ≤ α i

/-- Explicit defining formula for `AddMonoidAlgebra.IsNonnegSupportLaurent`. -/
theorem isNonnegSupportLaurent_def {ι : Type*} (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) :
    f.IsNonnegSupportLaurent = (∀ α ∈ f.coeff.support, ∀ i : ι, 0 ≤ α i) := by rfl

@[simp, grind =]
theorem isNonnegSupportLaurent_iff {ι : Type*} {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} :
    f.IsNonnegSupportLaurent ↔ ∀ α ∈ f.coeff.support, ∀ i : ι, 0 ≤ α i := by rfl

/-- Predicate that a formal Laurent coefficient family `c : (ι →₀ ℤ) → ℂ` is supported on
nonnegative multi-indices (`(∃ i, α i < 0) → c α = 0`), i.e., defines a formal power series. -/
def IsPowerSeriesCoeff {ι : Type*} (c : (ι →₀ ℤ) → ℂ) : Prop :=
  ∀ α : ι →₀ ℤ, (∃ i : ι, α i < 0) → c α = 0

/-- Explicit defining formula for `AddMonoidAlgebra.IsPowerSeriesCoeff`. -/
theorem isPowerSeriesCoeff_def {ι : Type*} (c : (ι →₀ ℤ) → ℂ) :
    IsPowerSeriesCoeff c = (∀ α : ι →₀ ℤ, (∃ i : ι, α i < 0) → c α = 0) := by rfl

@[simp, grind =]
theorem isPowerSeriesCoeff_iff {ι : Type*} {c : (ι →₀ ℤ) → ℂ} :
    IsPowerSeriesCoeff c ↔ ∀ α : ι →₀ ℤ, (∃ i : ι, α i < 0) → c α = 0 := by rfl

private theorem expPairing_mono_of_nonneg {ι : Type*} {α : ι →₀ ℤ}
    (hα : ∀ i : ι, 0 ≤ α i) {y x : ι → ℝ} (hyx : y ≤ x) :
    expPairing α y ≤ expPairing α x := by
  rw [expPairing_def, expPairing_def]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hyx i) (by exact_mod_cast hα i)

/-- Every Ronkin dominance region `f.ronkinRegion ν` containing `x₀` is contained in the connected
component of `x₀` inside `(Complex.amoeba (torusZeroLocus {f}))ᶜ`. -/
theorem ronkinRegion_subset_connectedComponentIn_compl_amoeba {ι : Type*}
    (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (ν : ι →₀ ℤ) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ f.ronkinRegion ν) :
    f.ronkinRegion ν ⊆
      connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀ :=
  (convex_ronkinRegion f ν).isPreconnected.subset_connectedComponentIn hx₀
    (Set.disjoint_left.mp (disjoint_ronkinRegion_amoeba_torusZeroLocus f ν))

/-- When `f.IsNonnegSupportLaurent`, the constant-term Ronkin dominance region `f.ronkinRegion 0`
is downward closed with respect to the coordinatewise order on `ι → ℝ`. -/
theorem ronkinRegion_zero_downward_closed {ι : Type*} {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    (hf : f.IsNonnegSupportLaurent) {y x : ι → ℝ} (hyx : y ≤ x)
    (hx : x ∈ f.ronkinRegion 0) :
    y ∈ f.ronkinRegion 0 := by
  classical
  rw [mem_ronkinRegion_iff] at hx ⊢
  simp only [Finsupp.sum_zero_index, Real.exp_zero, mul_one] at hx ⊢
  refine lt_of_le_of_lt (Finset.sum_le_sum fun α hα ↦ ?_) hx
  have hα_supp : α ∈ f.coeff.support := Finset.mem_of_mem_erase hα
  have hpair : α.sum (fun i m ↦ (m : ℝ) * y i) ≤ α.sum (fun i m ↦ (m : ℝ) * x i) :=
    expPairing_mono_of_nonneg (hf α hα_supp) hyx
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpair) (norm_nonneg _)

/-- When `IsPowerSeriesCoeff c`, `laurentLogConvSet c` is downward closed in `ι → ℝ`. -/
theorem laurentLogConvSet_downward_closed_of_isPowerSeriesCoeff {ι : Type*}
    {c : (ι →₀ ℤ) → ℂ} (hc : IsPowerSeriesCoeff c) {y x : ι → ℝ} (hyx : y ≤ x)
    (hx : x ∈ laurentLogConvSet c) :
    y ∈ laurentLogConvSet c := by
  rw [mem_laurentLogConvSet_iff] at hx ⊢
  refine Summable.of_nonneg_of_le (fun α ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun α ↦ ?_) hx
  by_cases hneg : ∃ i : ι, α i < 0
  · simp [hc α hneg]
  · push Not at hneg
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (expPairing_mono_of_nonneg hneg hyx)) (norm_nonneg _)

/-- When `IsPowerSeriesCoeff c`, the open convergence domain `laurentLogConvDomain c` is downward
closed in `ι → ℝ`. -/
theorem laurentLogConvDomain_downward_closed_of_isPowerSeriesCoeff {ι : Type*}
    {c : (ι →₀ ℤ) → ℂ} (hc : IsPowerSeriesCoeff c) {y x : ι → ℝ} (hyx : y ≤ x)
    (hx : x ∈ laurentLogConvDomain c) :
    y ∈ laurentLogConvDomain c := by
  let W : Set (ι → ℝ) := (fun w : ι → ℝ ↦ w + (x - y)) ⁻¹' laurentLogConvDomain c
  have hW_open : IsOpen W :=
    (isOpen_laurentLogConvDomain c).preimage (continuous_id.add continuous_const)
  have hyW : y ∈ W := by
    change y + (x - y) ∈ laurentLogConvDomain c
    simpa [add_sub_cancel] using hx
  have hW_sub : W ⊆ laurentLogConvSet c := by
    intro w hw
    have hw_set : w + (x - y) ∈ laurentLogConvSet c :=
      laurentLogConvDomain_subset_laurentLogConvSet c hw
    have hw_le : w ≤ w + (x - y) := fun i ↦ le_add_of_nonneg_right (sub_nonneg.mpr (hyx i))
    exact laurentLogConvSet_downward_closed_of_isPowerSeriesCoeff hc hw_le hw_set
  rw [laurentLogConvDomain_def]
  exact interior_maximal hW_sub hW_open hyW

/-- For every nonnegative-support Laurent polynomial `f` with `f.coeff 0 ≠ 0`, there exists
`N₀ > 0` such that `(fun _ ↦ -N) ∈ f.ronkinRegion 0` (and hence `(fun _ ↦ -N)` avoids the amoeba
of `f`) for all `N ≥ N₀`, and all such points lie in a single connected component of
`(Complex.amoeba (torusZeroLocus {f}))ᶜ`. -/
theorem exists_neg_const_mem_ronkinRegion_zero {ι : Type*} {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    (hf : f.IsNonnegSupportLaurent) (h0 : f.coeff 0 ≠ 0) :
    0 ∈ f.coeff.support ∧
      ∃ N₀ : ℝ, 0 < N₀ ∧
        (∀ N : ℝ, N₀ ≤ N → (fun _ : ι ↦ -N) ∈ f.ronkinRegion 0) ∧
        (∀ N : ℝ, N₀ ≤ N →
          (fun _ : ι ↦ -N) ∈
            connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ
              (fun _ : ι ↦ -N₀)) := by
  classical
  have h0_mem : 0 ∈ f.coeff.support := Finsupp.mem_support_iff.mpr h0
  let S : ℝ := ∑ α ∈ f.coeff.support.erase 0, ‖f.coeff α‖
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hc0_pos : 0 < ‖f.coeff 0‖ := norm_pos_iff.mpr h0
  let N₀ : ℝ := max 1 (Real.log ((S + 1) / ‖f.coeff 0‖) + 1)
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hN₀_mem : (fun _ : ι ↦ -N₀) ∈ f.ronkinRegion 0 := by
    rw [mem_ronkinRegion_iff]
    simp only [Finsupp.sum_zero_index, Real.exp_zero, mul_one]
    have hterm_le : ∀ α ∈ f.coeff.support.erase 0,
        ‖f.coeff α‖ * Real.exp (α.sum (fun _ m ↦ (m : ℝ) * (-N₀))) ≤
          ‖f.coeff α‖ * Real.exp (-N₀) := by
      intro α hα
      rcases Finset.mem_erase.mp hα with ⟨hα_ne, hα_supp⟩
      obtain ⟨i₀, hi₀⟩ : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα_ne
      have hi₀_pos : 1 ≤ α i₀ := by
        have hnn := hf α hα_supp i₀
        have hne := Finsupp.mem_support_iff.mp hi₀
        omega
      have hsum_ge : (1 : ℝ) ≤ ∑ i ∈ α.support, (α i : ℝ) := by
        calc
          (1 : ℝ) ≤ (α i₀ : ℝ) := by exact_mod_cast hi₀_pos
          _ ≤ ∑ i ∈ α.support, (α i : ℝ) :=
            Finset.single_le_sum (f := fun i ↦ (α i : ℝ))
              (fun i _ ↦ show (0 : ℝ) ≤ (α i : ℝ) by exact_mod_cast hf α hα_supp i) hi₀
      have hpair_le : α.sum (fun _ m ↦ (m : ℝ) * (-N₀)) ≤ -N₀ := by
        change ∑ i ∈ α.support, (α i : ℝ) * (-N₀) ≤ -N₀
        rw [← Finset.sum_mul]
        nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpair_le) (norm_nonneg _)
    have hsum_le :
        ∑ α ∈ f.coeff.support.erase 0,
            ‖f.coeff α‖ * Real.exp (α.sum (fun _ m ↦ (m : ℝ) * (-N₀))) ≤
          S * Real.exp (-N₀) := by
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.sum_mul]
    have hlog_lt : Real.log ((S + 1) / ‖f.coeff 0‖) < N₀ :=
      (lt_add_one _).trans_le (le_max_right _ _)
    have hquot_pos : 0 < (S + 1) / ‖f.coeff 0‖ := div_pos (by linarith) hc0_pos
    have hexp_gt : (S + 1) / ‖f.coeff 0‖ < Real.exp N₀ := by
      rw [← Real.exp_log hquot_pos]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hS1_lt : (S + 1) * Real.exp (-N₀) < ‖f.coeff 0‖ := by
      have h1 : S + 1 < Real.exp N₀ * ‖f.coeff 0‖ := (div_lt_iff₀ hc0_pos).mp hexp_gt
      have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-N₀))
      calc
        (S + 1) * Real.exp (-N₀) < Real.exp N₀ * ‖f.coeff 0‖ * Real.exp (-N₀) := h2
        _ = ‖f.coeff 0‖ * (Real.exp N₀ * Real.exp (-N₀)) := by ring
        _ = ‖f.coeff 0‖ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hS_lt : S * Real.exp (-N₀) < ‖f.coeff 0‖ :=
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hS1_lt
    exact lt_of_le_of_lt hsum_le hS_lt
  have hmem_all : ∀ N : ℝ, N₀ ≤ N → (fun _ : ι ↦ -N) ∈ f.ronkinRegion 0 := fun N hN ↦
    ronkinRegion_zero_downward_closed hf (fun _ ↦ neg_le_neg hN) hN₀_mem
  refine ⟨h0_mem, N₀, hN₀_pos, hmem_all, fun N hN ↦
    ronkinRegion_subset_connectedComponentIn_compl_amoeba f 0 hN₀_mem (hmem_all N hN)⟩

/-- Whenever `f.IsNonnegSupportLaurent` (`[Fintype ι]`) and `x₀ ∈ f.ronkinRegion 0`, the polycircle
Cauchy–Laurent expansion `f.amoebaComplCoeff x₀` is a genuine formal power series
(`IsPowerSeriesCoeff (f.amoebaComplCoeff x₀)`). -/
theorem isPowerSeriesCoeff_amoebaComplCoeff_of_mem_ronkinRegion_zero {ι : Type*} [Fintype ι]
    {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} (hf : f.IsNonnegSupportLaurent)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ f.ronkinRegion 0) :
    IsPowerSeriesCoeff (f.amoebaComplCoeff x₀) := by
  classical
  rw [isPowerSeriesCoeff_iff]
  rintro α ⟨i₀, hi₀⟩
  have h0_mem : 0 ∈ f.coeff.support := mem_support_of_mem_ronkinRegion hx₀
  let R₀ : ℝ := ∑ β ∈ f.coeff.support.erase 0, ‖f.coeff β‖ * Real.exp (expPairing β x₀)
  have hlt₀ : R₀ < ‖f.coeff 0‖ := by
    have h := mem_ronkinRegion_iff.mp hx₀
    simpa [R₀, expPairing_def] using h
  let δ : ℝ := ‖f.coeff 0‖ - R₀
  have hδ_pos : 0 < δ := sub_pos.mpr hlt₀
  have hinv_bound : ∀ {y : ι → ℝ}, y ≤ x₀ → ∀ θ ∈ rPolyCube ι,
      ‖(f.laurentEval (Complex.polyTorus y θ))⁻¹‖ ≤ δ⁻¹ := by
    intro y hyx θ _
    have hsplit : f.laurentEval (Complex.polyTorus y θ) =
        f.coeff 0 +
          ∑ β ∈ f.coeff.support.erase 0,
            f.coeff β * β.prod (fun i m ↦ (Complex.polyTorus y θ i) ^ m) := by
      rw [laurentEval_eq_sum_support, ← Finset.add_sum_erase _ _ h0_mem]
      simp
    have htail_le :
        ‖∑ β ∈ f.coeff.support.erase 0,
            f.coeff β * β.prod (fun i m ↦ (Complex.polyTorus y θ i) ^ m)‖ ≤ R₀ := by
      calc
        ‖∑ β ∈ f.coeff.support.erase 0,
            f.coeff β * β.prod (fun i m ↦ (Complex.polyTorus y θ i) ^ m)‖
            ≤ ∑ β ∈ f.coeff.support.erase 0,
                ‖f.coeff β * β.prod (fun i m ↦ (Complex.polyTorus y θ i) ^ m)‖ :=
              norm_sum_le _ _
        _ = ∑ β ∈ f.coeff.support.erase 0, ‖f.coeff β‖ * Real.exp (expPairing β y) := by
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              rw [norm_mul, rPolyTorus_monomial_eq_exp, Complex.norm_exp,
                rExpPairing_eq_fintype_sum]
              congr 1
              simp
        _ ≤ R₀ := by
              refine Finset.sum_le_sum fun β hβ ↦ mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr
                  (expPairing_mono_of_nonneg (hf β (Finset.mem_of_mem_erase hβ)) hyx))
                (norm_nonneg _)
    have hlow : δ ≤ ‖f.laurentEval (Complex.polyTorus y θ)‖ := by
      have htri : ‖f.coeff 0‖ ≤ ‖f.laurentEval (Complex.polyTorus y θ)‖ +
          ‖∑ β ∈ f.coeff.support.erase 0,
            f.coeff β * β.prod (fun i m ↦ (Complex.polyTorus y θ i) ^ m)‖ := by
        have h := norm_sub_le (f.laurentEval (Complex.polyTorus y θ))
          (∑ β ∈ f.coeff.support.erase 0,
            f.coeff β * β.prod (fun i m ↦ (Complex.polyTorus y θ i) ^ m))
        have hsub : f.laurentEval (Complex.polyTorus y θ) -
            ∑ β ∈ f.coeff.support.erase 0,
              f.coeff β * β.prod (fun i m ↦ (Complex.polyTorus y θ i) ^ m) = f.coeff 0 := by
          rw [hsplit, add_sub_cancel_right]
        rwa [hsub] at h
      linarith
    rw [norm_inv]
    exact inv_anti₀ hδ_pos hlow
  by_contra hne
  have hnorm_pos : 0 < ‖f.amoebaComplCoeff x₀ α‖ * Real.exp (expPairing α x₀) :=
    mul_pos (norm_pos_iff.mpr hne) (Real.exp_pos _)
  let t : ℝ := max 0 (Real.log (δ⁻¹ / (‖f.amoebaComplCoeff x₀ α‖ * Real.exp (expPairing α x₀))) + 1)
  have ht_nn : 0 ≤ t := le_max_left _ _
  let y : ι → ℝ := Function.update x₀ i₀ (x₀ i₀ - t)
  have hy_le : y ≤ x₀ := by
    intro i
    dsimp only [y]
    by_cases hi : i = i₀
    · subst hi; simp [ht_nn]
    · simp [hi]
  have hy_mem : y ∈ f.ronkinRegion 0 := ronkinRegion_zero_downward_closed hf hy_le hx₀
  have hy_comp : y ∈ connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀ :=
    ronkinRegion_subset_connectedComponentIn_compl_amoeba f 0 hx₀ hy_mem
  have hcoeff_eq : f.amoebaComplCoeff x₀ α = f.amoebaComplCoeff y α :=
    (amoebaComplCoeff_eq_of_mem_connectedComponentIn hy_comp α).symm
  have hcauchy : ‖f.amoebaComplCoeff y α‖ * Real.exp (expPairing α y) ≤ δ⁻¹ :=
    norm_amoebaComplCoeff_mul_exp_le α (hinv_bound hy_le)
  have hy_eq : y = x₀ + (-t) • Pi.single i₀ (1 : ℝ) := by
    ext i
    dsimp only [y]
    by_cases hi : i = i₀
    · subst hi; simp [sub_eq_add_neg]
    · simp [hi]
  have hpair_y : expPairing α x₀ + t ≤ expPairing α y := by
    have hsingle : expPairing α (Pi.single i₀ (1 : ℝ)) = (α i₀ : ℝ) := by
      rw [rExpPairing_eq_fintype_sum]
      simp [Pi.single_apply]
    have hαi : (α i₀ : ℝ) ≤ -1 := by
      have hle : α i₀ ≤ -1 := by omega
      exact_mod_cast hle
    rw [hy_eq, expPairing_add_right, expPairing_smul_right, hsingle]
    nlinarith
  have hle_bound :
      (‖f.amoebaComplCoeff x₀ α‖ * Real.exp (expPairing α x₀)) * Real.exp t ≤ δ⁻¹ := by
    calc
      (‖f.amoebaComplCoeff x₀ α‖ * Real.exp (expPairing α x₀)) * Real.exp t
          = ‖f.amoebaComplCoeff y α‖ * Real.exp (expPairing α x₀ + t) := by
            rw [hcoeff_eq, Real.exp_add, mul_assoc]
      _ ≤ ‖f.amoebaComplCoeff y α‖ * Real.exp (expPairing α y) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpair_y) (norm_nonneg _)
      _ ≤ δ⁻¹ := hcauchy
  have hlog_lt :
      Real.log (δ⁻¹ / (‖f.amoebaComplCoeff x₀ α‖ * Real.exp (expPairing α x₀))) < t :=
    (lt_add_one _).trans_le (le_max_right _ _)
  have hquot_pos :
      0 < δ⁻¹ / (‖f.amoebaComplCoeff x₀ α‖ * Real.exp (expPairing α x₀)) :=
    div_pos (inv_pos.mpr hδ_pos) hnorm_pos
  have hexp_gt :
      δ⁻¹ / (‖f.amoebaComplCoeff x₀ α‖ * Real.exp (expPairing α x₀)) < Real.exp t := by
    rw [← Real.exp_log hquot_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hgt : δ⁻¹ < Real.exp t * (‖f.amoebaComplCoeff x₀ α‖ * Real.exp (expPairing α x₀)) :=
    (div_lt_iff₀ hnorm_pos).mp hexp_gt
  linarith

/-- If `[Finite ι]`, `(laurentLogConvDomain c).Nonempty`, and `IsPowerSeriesCoeff c`, then
`laurentLogConvDomain c` contains `(fun _ ↦ -N)` for all sufficiently large `N > 0`. -/
theorem exists_neg_const_mem_laurentLogConvDomain_of_isPowerSeriesCoeff {ι : Type*} [Finite ι]
    {c : (ι →₀ ℤ) → ℂ} (hne : (laurentLogConvDomain c).Nonempty) (hc : IsPowerSeriesCoeff c) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N → (fun _ : ι ↦ -N) ∈ laurentLogConvDomain c := by
  cases nonempty_fintype ι
  rcases hne with ⟨x₁, hx₁⟩
  let N₀ : ℝ := max 1 (∑ i : ι, |x₁ i|)
  refine ⟨N₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N hN ↦ ?_⟩
  refine laurentLogConvDomain_downward_closed_of_isPowerSeriesCoeff hc (fun i ↦ ?_) hx₁
  have hi_le : |x₁ i| ≤ N :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x₁ j)) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hN)
  linarith [neg_abs_le (x₁ i)]

/-- **Converse Characterization of the Power-Series Component**: if `f.IsNonnegSupportLaurent`
(`[Fintype ι]`), `x₀ ∈ f.ronkinRegion 0`, `f.IsReciprocalLaurentSeries c`, and
`IsPowerSeriesCoeff c`, then `c = f.amoebaComplCoeff x₀` and `laurentLogConvDomain c` coincides
with the connected component of `x₀` in `(Complex.amoeba (torusZeroLocus {f}))ᶜ`. -/
theorem eq_amoebaComplCoeff_of_isReciprocalLaurentSeries_of_isPowerSeriesCoeff
    {ι : Type*} [Fintype ι] {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} (hf : f.IsNonnegSupportLaurent)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ f.ronkinRegion 0) {c : (ι →₀ ℤ) → ℂ}
    (hrec : f.IsReciprocalLaurentSeries c) (hpow : IsPowerSeriesCoeff c) :
    c = f.amoebaComplCoeff x₀ ∧
      laurentLogConvDomain c =
        connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀ := by
  rcases hrec.1 with ⟨x₁, hx₁⟩
  let M : ℝ := (∑ i : ι, |x₀ i|) + ∑ i : ι, |x₁ i|
  let y : ι → ℝ := fun _ ↦ -M
  have hy_x₀ : y ≤ x₀ := fun i ↦ by
    have h0 : |x₀ i| ≤ ∑ j : ι, |x₀ j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (x₀ j)) (Finset.mem_univ i)
    have h1 : 0 ≤ ∑ j : ι, |x₁ j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (x₁ j)
    dsimp only [y, M]
    linarith [neg_abs_le (x₀ i)]
  have hy_x₁ : y ≤ x₁ := fun i ↦ by
    have h0 : 0 ≤ ∑ j : ι, |x₀ j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (x₀ j)
    have h1 : |x₁ i| ≤ ∑ j : ι, |x₁ j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (x₁ j)) (Finset.mem_univ i)
    dsimp only [y, M]
    linarith [neg_abs_le (x₁ i)]
  have hy_dom : y ∈ laurentLogConvDomain c :=
    laurentLogConvDomain_downward_closed_of_isPowerSeriesCoeff hpow hy_x₁ hx₁
  have hy_ronkin : y ∈ f.ronkinRegion 0 := ronkinRegion_zero_downward_closed hf hy_x₀ hx₀
  have hy_comp : y ∈ connectedComponentIn (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ x₀ :=
    ronkinRegion_subset_connectedComponentIn_compl_amoeba f 0 hx₀ hy_ronkin
  have hc_eq_y : c = f.amoebaComplCoeff y :=
    eq_amoebaComplCoeff_of_isReciprocalLaurentSeries hrec hy_dom
  have hy_eq_x₀ : f.amoebaComplCoeff y = f.amoebaComplCoeff x₀ := by
    ext α
    exact amoebaComplCoeff_eq_of_mem_connectedComponentIn hy_comp α
  have hx₀_compl : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ :=
    Set.disjoint_left.mp (disjoint_ronkinRegion_amoeba_torusZeroLocus f 0) hx₀
  have hc_eq : c = f.amoebaComplCoeff x₀ := hc_eq_y.trans hy_eq_x₀
  exact ⟨hc_eq, hc_eq ▸ (connectedComponentIn_eq_laurentLogConvDomain hx₀_compl).symm⟩

/-- **Unique Existence of the Reciprocal Power Series**: every nonnegative-support Laurent
polynomial `f` (`[Finite ι]`) with `f.coeff 0 ≠ 0` admits a unique convergent reciprocal Laurent
series supported on nonnegative multi-indices. -/
theorem existsUnique_isReciprocalLaurentSeries_and_isPowerSeriesCoeff {ι : Type*} [Finite ι]
    {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} (hf : f.IsNonnegSupportLaurent) (h0 : f.coeff 0 ≠ 0) :
    ∃! c : (ι →₀ ℤ) → ℂ, f.IsReciprocalLaurentSeries c ∧ IsPowerSeriesCoeff c := by
  cases nonempty_fintype ι
  obtain ⟨_, N₀, _, hmem, _⟩ := exists_neg_const_mem_ronkinRegion_zero hf h0
  let x₀ : ι → ℝ := fun _ ↦ -N₀
  have hx₀ : x₀ ∈ f.ronkinRegion 0 := hmem N₀ le_rfl
  have hx₀_compl : x₀ ∈ (Complex.amoeba (torusZeroLocus ({f} : Set _)))ᶜ :=
    Set.disjoint_left.mp (disjoint_ronkinRegion_amoeba_torusZeroLocus f 0) hx₀
  refine ⟨f.amoebaComplCoeff x₀,
    ⟨isReciprocalLaurentSeries_amoebaComplCoeff hx₀_compl,
      isPowerSeriesCoeff_amoebaComplCoeff_of_mem_ronkinRegion_zero hf hx₀⟩,
    fun c ⟨hrec, hpow⟩ ↦
      (eq_amoebaComplCoeff_of_isReciprocalLaurentSeries_of_isPowerSeriesCoeff
        hf hx₀ hrec hpow).1⟩

end PowerSeriesComponent

/-! ### Concrete planar trinomial benchmarks (`1 - Z₀ - Z₁` on `Fin 2`) -/

section PlanarBenchmarks

/-- The planar linear trinomial `1 - Z₀ - Z₁` in `AddMonoidAlgebra ℂ (Fin 2 →₀ ℤ)`. -/
noncomputable def planarOneSubVars : AddMonoidAlgebra ℂ (Fin 2 →₀ ℤ) :=
  single 0 1 - single (Finsupp.single 0 1) 1 - single (Finsupp.single 1 1) 1

/-- Explicit defining formula for `AddMonoidAlgebra.planarOneSubVars`. -/
theorem planarOneSubVars_def :
    planarOneSubVars =
      single 0 1 - single (Finsupp.single (0 : Fin 2) 1) 1 -
        single (Finsupp.single (1 : Fin 2) 1) 1 := by rfl

private theorem fin2_single_ne :
    Finsupp.single (0 : Fin 2) (1 : ℤ) ≠ 0 ∧
      Finsupp.single (1 : Fin 2) (1 : ℤ) ≠ 0 ∧
      Finsupp.single (0 : Fin 2) (1 : ℤ) ≠ Finsupp.single (1 : Fin 2) (1 : ℤ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := Finsupp.ext_iff.mp h 0; simp at this
  · have := Finsupp.ext_iff.mp h 1; simp at this
  · have := Finsupp.ext_iff.mp h 0; simp at this

private theorem planarOneSubVars_coeff (α : Fin 2 →₀ ℤ) :
    planarOneSubVars.coeff α =
      if α = 0 then 1
      else if α = Finsupp.single 0 1 ∨ α = Finsupp.single 1 1 then -1
      else 0 := by
  obtain ⟨he0_ne0, he1_ne0, he01⟩ := fin2_single_ne
  let e₀ : Fin 2 →₀ ℤ := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ ℤ := Finsupp.single 1 1
  change (single 0 (1 : ℂ) - single e₀ 1 - single e₁ 1).coeff α =
    if α = 0 then 1 else if α = e₀ ∨ α = e₁ then -1 else 0
  simp only [sub_eq_add_neg, ← single_neg, coeff_add, coeff_single, Finsupp.add_apply,
    Finsupp.single_apply]
  rcases eq_or_ne α 0 with rfl | h0
  · simp [e₀, e₁, he0_ne0, he1_ne0]
  · rcases eq_or_ne α e₀ with rfl | h1
    · simp [e₀, e₁, h0, h0.symm, he01, he01.symm]
    · rcases eq_or_ne α e₁ with rfl | h2
      · simp [e₀, e₁, h0, h0.symm, h1, h1.symm]
      · simp [h0, h1, h2, h0.symm, h1.symm, h2.symm]

private theorem planarOneSubVars_support :
    planarOneSubVars.coeff.support = {0, Finsupp.single 0 1, Finsupp.single 1 1} := by
  ext α
  simp only [Finsupp.mem_support_iff, planarOneSubVars_coeff, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h0 : α = 0
  · simp [h0]
  · by_cases h1 : α = Finsupp.single 0 1 ∨ α = Finsupp.single 1 1 <;> simp [h0, h1]

/-- `planarOneSubVars` (`1 - Z₀ - Z₁`) has nonnegative exponent support and constant coefficient
`1 ≠ 0`. -/
theorem isNonnegSupportLaurent_planarOneSubVars :
    planarOneSubVars.IsNonnegSupportLaurent ∧ planarOneSubVars.coeff 0 = 1 := by
  refine ⟨fun α hα i ↦ ?_, by simp [planarOneSubVars_coeff]⟩
  rw [planarOneSubVars_support] at hα
  rcases Finset.mem_insert.mp hα with rfl | hα
  · simp
  · rcases Finset.mem_insert.mp hα with rfl | hα
    · fin_cases i <;> simp
    · rw [Finset.mem_singleton.mp hα]
      fin_cases i <;> simp

private theorem neg_two_mem_ronkinRegion_zero_planarOneSubVars :
    (![-2, -2] : Fin 2 → ℝ) ∈ planarOneSubVars.ronkinRegion 0 := by
  classical
  obtain ⟨he0_ne0, he1_ne0, he01⟩ := fin2_single_ne
  have herase :
      planarOneSubVars.coeff.support.erase 0 = {Finsupp.single 0 1, Finsupp.single 1 1} := by
    ext α
    simp only [planarOneSubVars_support, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne,
      fun h ↦ ⟨h.elim (fun h0 ↦ h0 ▸ he0_ne0) (fun h1 ↦ h1 ▸ he1_ne0), Or.inr h⟩⟩
  rw [mem_ronkinRegion_iff, herase, Finset.sum_pair he01]
  have he0_sum :
      (Finsupp.single (0 : Fin 2) (1 : ℤ)).sum
        (fun i m ↦ (m : ℝ) * (![-2, -2] : Fin 2 → ℝ) i) = -2 := by simp
  have he1_sum :
      (Finsupp.single (1 : Fin 2) (1 : ℤ)).sum
        (fun i m ↦ (m : ℝ) * (![-2, -2] : Fin 2 → ℝ) i) = -2 := by simp
  simp only [planarOneSubVars_coeff, he0_ne0, he1_ne0, ↓reduceIte, true_or, or_true, norm_neg,
    norm_one, one_mul, Finsupp.sum_zero_index, Real.exp_zero, he0_sum, he1_sum]
  have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
  have hprod : Real.exp 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (-2)]

private theorem two_zero_mem_ronkinRegion_e0_planarOneSubVars :
    (![2, 0] : Fin 2 → ℝ) ∈ planarOneSubVars.ronkinRegion (Finsupp.single 0 1) := by
  classical
  obtain ⟨he0_ne0, he1_ne0, he01⟩ := fin2_single_ne
  have herase :
      planarOneSubVars.coeff.support.erase (Finsupp.single 0 1) = {0, Finsupp.single 1 1} := by
    ext α
    simp only [planarOneSubVars_support, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim Or.inl fun h' ↦ Or.inr (h'.resolve_left hne),
      fun h ↦ h.elim (fun h0 ↦ ⟨h0 ▸ he0_ne0.symm, Or.inl h0⟩)
        (fun h1 ↦ ⟨h1 ▸ he01.symm, Or.inr (Or.inr h1)⟩)⟩
  rw [mem_ronkinRegion_iff, herase, Finset.sum_pair he1_ne0.symm]
  have he0_sum :
      (Finsupp.single (0 : Fin 2) (1 : ℤ)).sum
        (fun i m ↦ (m : ℝ) * (![2, 0] : Fin 2 → ℝ) i) = 2 := by simp
  have he1_sum :
      (Finsupp.single (1 : Fin 2) (1 : ℤ)).sum
        (fun i m ↦ (m : ℝ) * (![2, 0] : Fin 2 → ℝ) i) = 0 := by simp
  simp only [planarOneSubVars_coeff, he0_ne0, he1_ne0, ↓reduceIte, true_or, or_true, norm_neg,
    norm_one, one_mul, Finsupp.sum_zero_index, Real.exp_zero, he0_sum, he1_sum]
  linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]

private theorem zero_mem_amoeba_planarOneSubVars :
    (![0, 0] : Fin 2 → ℝ) ∈ Complex.amoeba (torusZeroLocus ({planarOneSubVars} : Set _)) := by
  let z : Fin 2 → ℂ :=
    ![Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I),
      Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I)]
  have hzT : z ∈ Complex.algebraicTorus (Fin 2) := fun i ↦ by
    fin_cases i <;> exact Complex.exp_ne_zero _
  have heval : planarOneSubVars.laurentEval z = 1 - z 0 - z 1 := by
    rw [planarOneSubVars_def, sub_eq_add_neg, sub_eq_add_neg, ← single_neg, ← single_neg,
      laurentEval_add, laurentEval_add, laurentEval_single, laurentEval_single, laurentEval_single]
    simp [sub_eq_add_neg]
  have hz_sum : z 0 + z 1 = 1 := by
    dsimp only [z]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    have hcos : Complex.cos ((Real.pi : ℂ) / 3) = (1 / 2 : ℂ) := by
      rw [show ((Real.pi : ℂ) / 3) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, Real.cos_pi_div_three]
      push_cast
      ring
    rw [hcos]
    ring
  rw [Complex.mem_amoeba_iff]
  refine ⟨z, ⟨hzT, fun g hg ↦ ?_⟩, hzT, ?_⟩
  · rcases Set.mem_singleton_iff.mp hg with rfl
    rw [heval]
    linear_combination -hz_sum
  · ext i
    fin_cases i
    · change Real.log ‖z 0‖ = 0
      dsimp only [z, Matrix.cons_val_zero]
      rw [Complex.norm_exp_ofReal_mul_I (Real.pi / 3), Real.log_one]
    · change Real.log ‖z 1‖ = 0
      dsimp only [z, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Complex.norm_exp_ofReal_mul_I (-(Real.pi / 3)), Real.log_one]

/-- Positive power-series benchmark on `Fin 2`: `![-2, -2]` avoids the amoeba of
`planarOneSubVars` (`1 - Z₀ - Z₁`) and defines the reciprocal power-series expansion of
`(1 - z₀ - z₁)⁻¹`. -/
theorem isPowerSeriesCoeff_planarOneSubVars_neg_two :
    (![-2, -2] : Fin 2 → ℝ) ∈ (Complex.amoeba (torusZeroLocus ({planarOneSubVars} : Set _)))ᶜ ∧
      planarOneSubVars.IsReciprocalLaurentSeries (planarOneSubVars.amoebaComplCoeff ![-2, -2]) ∧
      IsPowerSeriesCoeff (planarOneSubVars.amoebaComplCoeff ![-2, -2]) := by
  have hmem := neg_two_mem_ronkinRegion_zero_planarOneSubVars
  have hcompl :
      (![-2, -2] : Fin 2 → ℝ) ∈
        (Complex.amoeba (torusZeroLocus ({planarOneSubVars} : Set _)))ᶜ :=
    Set.disjoint_left.mp (disjoint_ronkinRegion_amoeba_torusZeroLocus planarOneSubVars 0) hmem
  exact ⟨hcompl, isReciprocalLaurentSeries_amoebaComplCoeff hcompl,
    isPowerSeriesCoeff_amoebaComplCoeff_of_mem_ronkinRegion_zero
      isNonnegSupportLaurent_planarOneSubVars.1 hmem⟩

/-- Negative power-series benchmark on `Fin 2`: `![2, 0]` avoids the amoeba of `planarOneSubVars`
(`1 - Z₀ - Z₁`) and defines a convergent reciprocal Laurent series that is NOT a power series. -/
theorem not_isPowerSeriesCoeff_planarOneSubVars_two_zero :
    (![2, 0] : Fin 2 → ℝ) ∈ (Complex.amoeba (torusZeroLocus ({planarOneSubVars} : Set _)))ᶜ ∧
      planarOneSubVars.IsReciprocalLaurentSeries (planarOneSubVars.amoebaComplCoeff ![2, 0]) ∧
      ¬ IsPowerSeriesCoeff (planarOneSubVars.amoebaComplCoeff ![2, 0]) := by
  have hmem := two_zero_mem_ronkinRegion_e0_planarOneSubVars
  have hcompl :
      (![2, 0] : Fin 2 → ℝ) ∈
        (Complex.amoeba (torusZeroLocus ({planarOneSubVars} : Set _)))ᶜ :=
    Set.disjoint_left.mp
      (disjoint_ronkinRegion_amoeba_torusZeroLocus planarOneSubVars (Finsupp.single 0 1)) hmem
  refine ⟨hcompl, isReciprocalLaurentSeries_amoebaComplCoeff hcompl, fun hpow ↦ ?_⟩
  have h20_dom :
      (![2, 0] : Fin 2 → ℝ) ∈
        laurentLogConvDomain (planarOneSubVars.amoebaComplCoeff ![2, 0]) := by
    rw [← connectedComponentIn_eq_laurentLogConvDomain hcompl]
    exact mem_connectedComponentIn hcompl
  have hle : (![0, 0] : Fin 2 → ℝ) ≤ ![2, 0] := fun i ↦ by fin_cases i <;> norm_num
  have h00_dom :
      (![0, 0] : Fin 2 → ℝ) ∈
        laurentLogConvDomain (planarOneSubVars.amoebaComplCoeff ![2, 0]) :=
    laurentLogConvDomain_downward_closed_of_isPowerSeriesCoeff hpow hle h20_dom
  exact laurentLogConvDomain_subset_compl_amoeba_of_isReciprocalLaurentSeries
    (isReciprocalLaurentSeries_amoebaComplCoeff hcompl) h00_dom zero_mem_amoeba_planarOneSubVars

/-- The amoeba complement of `planarOneSubVars` (`1 - Z₀ - Z₁`) in `ℝ²` has distinct nonempty
connected components at `![-2, -2]` and `![2, 0]`. -/
theorem connectedComponentIn_planarOneSubVars_ne :
    connectedComponentIn (Complex.amoeba (torusZeroLocus ({planarOneSubVars} : Set _)))ᶜ
        ![-2, -2] ≠
      connectedComponentIn (Complex.amoeba (torusZeroLocus ({planarOneSubVars} : Set _)))ᶜ
        ![2, 0] := by
  intro heq
  have h20_mem :
      (![2, 0] : Fin 2 → ℝ) ∈
        connectedComponentIn (Complex.amoeba (torusZeroLocus ({planarOneSubVars} : Set _)))ᶜ
          ![-2, -2] := by
    rw [heq]
    exact mem_connectedComponentIn not_isPowerSeriesCoeff_planarOneSubVars_two_zero.1
  have hcoeff_eq :
      planarOneSubVars.amoebaComplCoeff ![2, 0] =
        planarOneSubVars.amoebaComplCoeff ![-2, -2] := by
    ext α
    exact amoebaComplCoeff_eq_of_mem_connectedComponentIn h20_mem α
  exact not_isPowerSeriesCoeff_planarOneSubVars_two_zero.2.2
    (hcoeff_eq ▸ isPowerSeriesCoeff_planarOneSubVars_neg_two.2.2)

end PlanarBenchmarks

end AddMonoidAlgebra
