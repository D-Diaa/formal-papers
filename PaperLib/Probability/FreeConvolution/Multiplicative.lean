module

public import PaperLib.Probability.FreeProbability.STransform
public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
public import Mathlib.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.Analytic.TaylorSeries

import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Star
import TauCeti.Probability.FreeProbability.Cumulant.BoxedConvolution.Associative
import TauCeti.Probability.FreeProbability.FreeProduct.Positive
import TauCeti.Probability.Moments.CompactDeterminacy
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Free Multiplicative Convolution and Voiculescu's Analytic S-Transform

For compactly supported Borel probability measures `μ` and `ν` on `[0, ∞)`
(`ProbabilityTheory.IsCompactNonnegProbMeasure`), this module constructs their free
multiplicative convolution `ProbabilityTheory.freeMultConv μ ν` (`μ ⊠ ν`), iterated powers
`ProbabilityTheory.freeMultConvPow μ n`, analytic transform `ProbabilityTheory.psiTransform`
and local inverse `ProbabilityTheory.psiInvTransform`, and Voiculescu's `S`-transform
`ProbabilityTheory.sTransform`. Existence on `[0, 1]` uses the tracial algebraic free product
state (`TauCeti.freeProductPositiveFunctional`) on `C(unitInterval, ℂ)` and Hausdorff's moment
theorem (`TauCeti.hausdorffMeasure`). Every declaration is proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.measureMomentSeries`: formal power series `∑_{n ≥ 0} (∫ x^n dμ) X^n`.
* `ProbabilityTheory.freeMultConv`, `ProbabilityTheory.freeMultConvPow`: free multiplicative
  convolution `μ ⊠ ν` and `n`-fold power, with support bounds, moment characterization,
  commutativity, associativity, and Dirac/scaling laws.
* `ProbabilityTheory.psiTransform`, `ProbabilityTheory.psiInvTransform`,
  `ProbabilityTheory.sTransform`: analytic `ψ`, `ψ⁻¹`, and `S`-transforms, formal `sSeries`
  bridge, multiplicativity, local characterization, measure uniqueness, and Bernoulli evaluation.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace ProbabilityTheory

/-! ### Formal moment power series of a real measure -/

/-- Formal moment generating series `∑_{n ≥ 0} (∫ x^n dμ(x)) X^n` in `ℂ⟦X⟧`. -/
noncomputable def measureMomentSeries (μ : Measure ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ ((∫ x : ℝ, x ^ n ∂μ : ℝ) : ℂ)

/-- Unapplied definitional equation for `measureMomentSeries`. -/
theorem measureMomentSeries_def (μ : Measure ℝ) :
    measureMomentSeries μ = PowerSeries.mk fun n ↦ ((∫ x : ℝ, x ^ n ∂μ : ℝ) : ℂ) := (rfl)

/-- The `n`-th coefficient of `measureMomentSeries μ` is the cast real `n`-th moment. -/
@[simp, grind =]
theorem coeff_measureMomentSeries (μ : Measure ℝ) (n : ℕ) :
    PowerSeries.coeff n (measureMomentSeries μ) = ((∫ x : ℝ, x ^ n ∂μ : ℝ) : ℂ) :=
  PowerSeries.coeff_mk n _

/-- Each coefficient of `measureMomentSeries μ` equals `∫ x, (x : ℂ) ^ n ∂μ`. -/
theorem coeff_measureMomentSeries_eq_integral (μ : Measure ℝ) (n : ℕ) :
    PowerSeries.coeff n (measureMomentSeries μ) = ∫ x : ℝ, (x : ℂ) ^ n ∂μ := by
  rw [coeff_measureMomentSeries]
  exact (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun x : ℝ ↦ x ^ n)).symm.trans
    (integral_congr_ae (ae_of_all _ fun x ↦ ofReal_pow x n))

/-- For any probability measure `μ`, the constant term of `measureMomentSeries μ` is `1`. -/
@[simp, grind =]
theorem constantCoeff_measureMomentSeries (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    PowerSeries.constantCoeff (measureMomentSeries μ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_measureMomentSeries]; simp

/-- Formal moment series of the Dirac point mass at `1`. -/
@[simp, grind =]
theorem measureMomentSeries_dirac_one :
    measureMomentSeries (Measure.dirac 1) = PowerSeries.mk 1 := by
  ext n; rw [coeff_measureMomentSeries, PowerSeries.coeff_mk, Pi.one_apply, integral_dirac,
    one_pow, ofReal_one]

/-- Formal moment series of the Dirac point mass at `0`. -/
@[simp, grind =]
theorem measureMomentSeries_dirac_zero : measureMomentSeries (Measure.dirac 0) = 1 := by
  ext n; rw [coeff_measureMomentSeries, integral_dirac]; rcases n with _ | n <;> simp

/-- Dilation `x ↦ c * x` rescales `measureMomentSeries μ` by `(c : ℂ)`. -/
theorem measureMomentSeries_map_mul (μ : Measure ℝ) (c : ℝ) :
    measureMomentSeries (μ.map fun x : ℝ ↦ c * x) =
      PowerSeries.rescale (c : ℂ) (measureMomentSeries μ) := by
  ext n; rw [coeff_measureMomentSeries, PowerSeries.coeff_rescale, coeff_measureMomentSeries,
    integral_map (measurable_const_mul c).aemeasurable (continuous_pow n).aestronglyMeasurable]
  simp only [mul_pow, integral_const_mul, ofReal_mul, ofReal_pow]

/-! ### Algebraic free product construction and Hausdorff moment representation -/

private noncomputable def ncMobiusSeries : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : ℂ)

private theorem constantCoeff_ncMobiusSeries : PowerSeries.constantCoeff ncMobiusSeries = 1 := by
  rw [ncMobiusSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp

private theorem coeff_one_ncMobiusSeries : PowerSeries.coeff 1 ncMobiusSeries = 1 := by
  rw [ncMobiusSeries, PowerSeries.coeff_mk]; simp

private theorem rescale_rescale (a b : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.rescale b (PowerSeries.rescale a f) = PowerSeries.rescale (a * b) f := by
  ext n; simp only [PowerSeries.coeff_rescale, mul_pow]; ring

private theorem boxedConvolution_one_right {f : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f = 1) : f.boxedConvolution 1 = 1 := by
  ext n; rcases n with _ | n
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  · rw [PowerSeries.coeff_boxedConvolution (Nat.succ_ne_zero n), PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    obtain ⟨B, hB⟩ : π.kreweras.1.parts.Nonempty := by
      by_contra h; have hsup := π.kreweras.1.sup_parts
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sup_empty, Finset.bot_eq_empty] at hsup
      exact (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n + 1))).Nonempty).ne_empty
        hsup.symm
    have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (π.kreweras.1.ne_empty hB)
    have hcoeff : PowerSeries.coeff B.card (1 : PowerSeries ℂ) = 0 := by
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hBne.card_pos.ne']
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hB hcoeff)

private theorem starPositiveFunctional_mixed_nonneg {R : Type*} [Ring R] [Module ℂ R]
    [StarRing R] (Φ : TauCeti.StarPositiveFunctional R) {x y z₁ z₂ : R}
    (hx_star : star x = x) (hx_sq : x = star y * y)
    (h1x : 1 - x = star z₁ * z₁ + star z₂ * z₂) (n k : ℕ) :
    0 ≤ Φ (x ^ n * (1 - x) ^ k) := by
  let c : ℕ → ℕ → R := fun a b ↦ x ^ a * (1 - x) ^ b
  have hcomm_x : Commute x (1 - x) := (Commute.one_right x).sub_right (Commute.refl x)
  have h1x_star : star (1 - x) = 1 - x := by rw [star_sub, star_one, hx_star]
  have hc_star : ∀ a b, star (c a b) = c a b := fun a b ↦ by
    dsimp only [c]; rw [star_mul, star_pow, star_pow, hx_star, h1x_star,
      ((hcomm_x.symm).pow_pow b a).eq]
  have hc_mul : ∀ a₁ b₁ a₂ b₂, c a₁ b₁ * c a₂ b₂ = c (a₁ + a₂) (b₁ + b₂) := fun a₁ b₁ a₂ b₂ ↦ by
    dsimp only [c]; rw [pow_add, pow_add, mul_assoc, ← mul_assoc ((1 - x) ^ b₁),
      ((hcomm_x.symm).pow_pow b₁ a₂).eq, mul_assoc, mul_assoc]
  have hc_comm_x : ∀ a b, Commute (c a b) x := fun a b ↦
    ((Commute.refl x).pow_left a).mul_left ((hcomm_x.symm).pow_left b)
  have hc_comm_1x : ∀ a b, Commute (c a b) (1 - x) := fun a b ↦
    (hcomm_x.pow_left a).mul_left ((Commute.refl (1 - x)).pow_left b)
  have heven : ∀ m l, 0 ≤ Φ (c (2 * m) (2 * l)) := fun m l ↦ by
    rw [show c (2 * m) (2 * l) = star (c m l) * c m l by rw [hc_star, hc_mul, two_mul, two_mul]]
    exact Φ.square_nonneg (c m l)
  have hodd_even : ∀ m l, 0 ≤ Φ (c (2 * m + 1) (2 * l)) := fun m l ↦ by
    have heq : c (2 * m + 1) (2 * l) = star (y * c m l) * (y * c m l) := by
      calc c (2 * m + 1) (2 * l)
          = x * c (2 * m) (2 * l) := by dsimp only [c]; rw [pow_succ', mul_assoc]
        _ = x * (c m l * c m l) := by rw [hc_mul, two_mul, two_mul]
        _ = c m l * x * c m l := by rw [← mul_assoc, ((hc_comm_x m l).symm).eq]
        _ = star (y * c m l) * (y * c m l) := by
            rw [star_mul y (c m l), hc_star, hx_sq]; noncomm_ring
    rw [heq]; exact Φ.square_nonneg (y * c m l)
  have heven_odd : ∀ m l, 0 ≤ Φ (c (2 * m) (2 * l + 1)) := fun m l ↦ by
    have heq : c (2 * m) (2 * l + 1) =
        star (z₁ * c m l) * (z₁ * c m l) + star (z₂ * c m l) * (z₂ * c m l) := by
      have hsum : star (z₁ * c m l) * (z₁ * c m l) + star (z₂ * c m l) * (z₂ * c m l) =
          c m l * (1 - x) * c m l := by
        rw [star_mul z₁ (c m l), star_mul z₂ (c m l), hc_star]
        calc c m l * star z₁ * (z₁ * c m l) + c m l * star z₂ * (z₂ * c m l)
            = c m l * (star z₁ * z₁ + star z₂ * z₂) * c m l := by noncomm_ring
          _ = c m l * (1 - x) * c m l := by rw [← h1x]
      rw [hsum, (hc_comm_1x m l).eq, mul_assoc, hc_mul, ← two_mul, ← two_mul]
      dsimp only [c]; rw [pow_succ', ← mul_assoc, (hcomm_x.pow_left (2 * m)).eq, mul_assoc]
    rw [heq, map_add]; exact add_nonneg (Φ.square_nonneg _) (Φ.square_nonneg _)
  change 0 ≤ Φ (c n k)
  rcases n.even_or_odd with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases k.even_or_odd with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [← two_mul, ← two_mul]; exact heven m l
  · rw [← two_mul]; exact heven_odd m l
  · rw [← two_mul]; exact hodd_even m l
  · have hsplit : c (2 * m + 1) (2 * l + 1) =
        c (2 * m + 1) (2 * (l + 1)) + c (2 * (m + 1)) (2 * l + 1) := by
      have h1 : (1 : R) = (1 - x) + x := by abel
      calc c (2 * m + 1) (2 * l + 1)
          = c (2 * m + 1) (2 * l + 1) * ((1 - x) + x) := by rw [← h1, mul_one]
        _ = c (2 * m + 1) (2 * l + 1) * c 0 1 + c (2 * m + 1) (2 * l + 1) * c 1 0 := by
            dsimp only [c]; rw [mul_add, pow_zero, one_mul, pow_one, pow_one, pow_zero, mul_one]
        _ = c (2 * m + 1) (2 * (l + 1)) + c (2 * (m + 1)) (2 * l + 1) := by
            rw [hc_mul, hc_mul]; congr 2
    rw [hsplit, map_add]; exact add_nonneg (hodd_even m (l + 1)) (heven_odd (m + 1) l)

private theorem isCompletelyMonotoneSeq_re_of_mixed_nonneg {R : Type*} [Ring R] [Algebra ℂ R]
    [StarRing R] (Φ : TauCeti.StarPositiveFunctional R) (hΦ1 : Φ 1 = 1) {x : R}
    (hmix : ∀ n k : ℕ, 0 ≤ Φ (x ^ n * (1 - x) ^ k)) :
    TauCeti.IsCompletelyMonotoneSeq (fun n ↦ (Φ (x ^ n)).re) ∧ (Φ (x ^ 0)).re = 1 ∧
      ∀ n : ℕ, (((Φ (x ^ n)).re : ℝ) : ℂ) = Φ (x ^ n) := by
  refine ⟨TauCeti.isCompletelyMonotoneSeq_iff_alternating_sum.mpr fun k n ↦ ?_,
    by simp [hΦ1], fun n ↦ ?_⟩
  · have hre : 0 ≤ (Φ (x ^ n * (1 - x) ^ k)).re := (Complex.nonneg_iff.mp (hmix n k)).1
    have hexp : x ^ n * (1 - x) ^ k =
        ∑ j ∈ Finset.range (k + 1), (((-1 : ℂ) ^ j * (k.choose j : ℂ)) • x ^ (n + j)) := by
      have hbin : (1 - x) ^ k =
          ∑ j ∈ Finset.range (k + 1), ((-x) ^ j * 1 ^ (k - j) * (k.choose j : R)) := by
        simpa [sub_eq_add_neg, add_comm] using (Commute.one_right (-x)).add_pow k
      rw [hbin, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hneg : (-x) ^ j = ((-1 : ℂ) ^ j) • x ^ j := by
        rw [neg_eq_neg_one_mul, Commute.mul_pow (Commute.neg_one_left x),
          show (-1 : R) ^ j = algebraMap ℂ R ((-1 : ℂ) ^ j) by simp, Algebra.smul_def]
      have hnat : (k.choose j : R) = ((k.choose j : ℂ)) • (1 : R) := by
        rw [Algebra.smul_def, mul_one]; norm_cast
      rw [one_pow, mul_one, hneg, hnat]
      simp only [mul_smul_comm, smul_smul, mul_one, ← pow_add, mul_comm]
    rw [hexp, map_sum, Complex.re_sum] at hre
    refine hre.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_smul, smul_eq_mul,
      show ((-1 : ℂ) ^ j * (k.choose j : ℂ)) = (((-1 : ℝ) ^ j * (k.choose j : ℝ) : ℝ) : ℂ) by
        push_cast; rfl,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  · obtain ⟨_, him⟩ := Complex.nonneg_iff.mp (by simpa using hmix n 0 : 0 ≤ Φ (x ^ n))
    exact Complex.ext rfl him

private theorem isFiniteMeasure_comap_unitInterval (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap (Subtype.val : unitInterval → ℝ)) := by
  refine ⟨?_⟩; rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top μ univ)

attribute [local instance] isFiniteMeasure_comap_unitInterval in
private noncomputable def unitIntervalStarFunctional (μ : Measure ℝ) [IsFiniteMeasure μ] :
    TauCeti.StarPositiveFunctional C(unitInterval, ℂ) where
  toLinearMap :=
    { toFun f := ∫ t : unitInterval, f t ∂(μ.comap Subtype.val)
      map_add' f g := integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
      map_smul' c f := integral_smul c _ }
  square_nonneg f := by
    change 0 ≤ ∫ t : unitInterval, (star f * f) t ∂(μ.comap Subtype.val)
    have hpt : (fun t : unitInterval ↦ (star f * f) t) =
        fun t : unitInterval ↦ ((Complex.normSq (f t) : ℝ) : ℂ) := by
      ext t; rw [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def, mul_comm,
        Complex.mul_conj]
    rw [hpt, show (∫ t : unitInterval, ((Complex.normSq (f t) : ℝ) : ℂ) ∂(μ.comap Subtype.val)) =
      ((∫ t : unitInterval, Complex.normSq (f t) ∂(μ.comap Subtype.val) : ℝ) : ℂ) from
      integral_ofReal (𝕜 := ℂ)]
    exact Complex.nonneg_iff.mpr ⟨integral_nonneg fun t ↦ Complex.normSq_nonneg (f t), rfl⟩

private theorem map_comap_unitInterval_eq {μ : Measure ℝ} (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    (μ.comap (Subtype.val : unitInterval → ℝ)).map Subtype.val = μ := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)

private theorem unitIntervalStarFunctional_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) : unitIntervalStarFunctional μ 1 = 1 := by
  change ∫ _ : unitInterval, (1 : ℂ) ∂(μ.comap Subtype.val) = 1
  have huniv : (μ.comap (Subtype.val : unitInterval → ℝ)) univ = 1 := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_univ,
      Subtype.range_coe, (prob_compl_eq_zero_iff measurableSet_Icc).mp hμ]
  have : IsProbabilityMeasure (μ.comap (Subtype.val : unitInterval → ℝ)) := ⟨huniv⟩
  simp

private theorem exists_freeMultConv_unitInterval {μ₁ ν₁ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₁] (hμ₁ : μ₁ (Icc (0 : ℝ) 1)ᶜ = 0) (hν₁ : ν₁ (Icc (0 : ℝ) 1)ᶜ = 0) :
    ∃ ρ₁ : Measure ℝ, IsProbabilityMeasure ρ₁ ∧ ρ₁ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      measureMomentSeries ρ₁ =
        ((measureMomentSeries μ₁).boxedConvolution ncMobiusSeries).boxedConvolution
          (measureMomentSeries ν₁) := by
  let A : Fin 2 → Type := fun _ ↦ C(unitInterval, ℂ)
  let φ : ∀ i : Fin 2, TauCeti.StarPositiveFunctional (A i) :=
    Fin.cases (unitIntervalStarFunctional μ₁) (fun _ ↦ unitIntervalStarFunctional ν₁)
  have hφ1 : ∀ i : Fin 2, φ i 1 = 1 :=
    Fin.cases (unitIntervalStarFunctional_one hμ₁) (fun _ ↦ unitIntervalStarFunctional_one hν₁)
  let Φ := TauCeti.freeProductPositiveFunctional φ hφ1
  let E := TauCeti.freeProductExpectation (fun i ↦ (φ i).toLinearMap) hφ1
  have hΦ1 : Φ 1 = 1 := TauCeti.freeProductPositiveFunctional_one φ hφ1
  have htr : ∀ w₁ w₂ : LinearAlgebra.FreeProduct ℂ A, Φ (w₁ * w₂) = Φ (w₂ * w₁) := fun w₁ w₂ ↦ by
    rw [TauCeti.freeProductPositiveFunctional_apply, TauCeti.freeProductPositiveFunctional_apply]
    exact TauCeti.freeProductExpectation_mul_comm (fun i ↦ (φ i).toLinearMap) hφ1
      (fun _ a b ↦ by rw [mul_comm]) w₁ w₂
  let u₀ : C(unitInterval, ℂ) := ⟨fun t ↦ ((Real.sqrt t.1 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_subtype_val)⟩
  let w₀ : C(unitInterval, ℂ) := ⟨fun t ↦ ((Real.sqrt (1 - t.1) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))⟩
  have hu₀_star : star u₀ = u₀ := by ext t; simp [u₀]
  have hw₀_star : star w₀ = w₀ := by ext t; simp [w₀]
  have hu₀_sq : ∀ t : unitInterval, (u₀ ^ 2) t = (t.1 : ℂ) := fun t ↦ by
    change ((Real.sqrt t.1 : ℝ) : ℂ) ^ 2 = (t.1 : ℂ); rw [← ofReal_pow, Real.sq_sqrt t.2.1]
  have hw₀_sq : 1 - u₀ ^ 2 = star w₀ * w₀ := by
    ext t; rw [hw₀_star, ContinuousMap.sub_apply, ContinuousMap.one_apply, hu₀_sq]
    change (1 : ℂ) - (t.1 : ℂ) =
      ((Real.sqrt (1 - t.1) : ℝ) : ℂ) * ((Real.sqrt (1 - t.1) : ℝ) : ℂ)
    rw [← sq, ← ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr t.2.2), ofReal_sub, ofReal_one]
  let ι0 := LinearAlgebra.FreeProduct.ι ℂ A 0; let ι1 := LinearAlgebra.FreeProduct.ι ℂ A 1
  let u := ι0 u₀; let v := ι1 u₀; let p := ι0 (u₀ ^ 2); let q := ι1 (u₀ ^ 2); let x := u * q * u
  have hp_eq : p = u ^ 2 := map_pow ι0 u₀ 2; have hq_eq : q = v ^ 2 := map_pow ι1 u₀ 2
  have hu_star : star u = u := by
    dsimp only [u, ι0]; rw [LinearAlgebra.FreeProduct.star_ι, hu₀_star]
  have hv_star : star v = v := by
    dsimp only [v, ι1]; rw [LinearAlgebra.FreeProduct.star_ι, hu₀_star]
  have hq_star : star q = q := by rw [hq_eq, star_pow, hv_star]
  have hx_star : star x = x := by
    dsimp only [x]; rw [star_mul, star_mul, hu_star, hq_star, mul_assoc]
  have hx_sq : x = star (v * u) * (v * u) := by
    rw [star_mul, hu_star, hv_star, mul_assoc, ← mul_assoc v, ← sq, ← hq_eq, ← mul_assoc]
  have h1x : 1 - x = star (ι0 w₀) * ι0 w₀ + star (ι1 w₀ * u) * (ι1 w₀ * u) := by
    have hz1 : star (ι0 w₀) * ι0 w₀ = 1 - u ^ 2 := by
      dsimp only [u, ι0]
      rw [LinearAlgebra.FreeProduct.star_ι, ← map_mul, ← hw₀_sq, map_sub, map_one, map_pow]
    have hz2 : star (ι1 w₀ * u) * (ι1 w₀ * u) = u * (1 - q) * u := by
      dsimp only [q, ι1]; rw [star_mul, hu_star, LinearAlgebra.FreeProduct.star_ι, mul_assoc,
        ← mul_assoc (ι1 (star w₀)), ← map_mul, ← hw₀_sq, map_sub, map_one, ← mul_assoc]
    rw [hz1, hz2]; dsimp only [x]; noncomm_ring
  obtain ⟨hcm, hm0, hm_cast⟩ := isCompletelyMonotoneSeq_re_of_mixed_nonneg Φ hΦ1
    (starPositiveFunctional_mixed_nonneg Φ hx_star hx_sq h1x)
  let m : ℕ → ℝ := fun n ↦ (Φ (x ^ n)).re
  have hprobH : IsProbabilityMeasure (TauCeti.hausdorffMeasure m) :=
    (TauCeti.isProbabilityMeasure_hausdorffMeasure_iff hcm).mpr hm0
  let ρ₁ : Measure ℝ := (TauCeti.hausdorffMeasure m).map Subtype.val
  have hprob_ρ₁ : IsProbabilityMeasure ρ₁ := ⟨by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hsupp_ρ₁ : ρ₁ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe isClosed_Icc.isOpen_compl.measurableSet,
      show (Subtype.val : unitInterval → ℝ) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ from
        Set.ext fun t ↦ ⟨fun h ↦ h t.2, False.elim⟩, measure_empty]
  have hx_pow_eq : ∀ n : ℕ, Φ (x ^ n) = Φ ((p * q) ^ n) := fun n ↦ by
    rcases n with _ | k
    · simp
    · have h1 : ∀ j : ℕ, x ^ (j + 1) = (u * (q * p) ^ j * q) * u := fun j ↦ by
        induction j with
        | zero => simp [x]
        | succ j ih =>
          rw [pow_succ, ih]; dsimp only [x]
          calc u * (q * p) ^ j * q * u * (u * q * u)
              = u * (q * p) ^ j * (q * (u * u)) * q * u := by noncomm_ring
            _ = u * ((q * p) ^ j * (q * p)) * q * u := by rw [← sq, ← hp_eq]; noncomm_ring
            _ = u * (q * p) ^ (j + 1) * q * u := by rw [← pow_succ]
      have h2 : ∀ j : ℕ, (p * q) ^ (j + 1) = p * (q * p) ^ j * q := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ, ih]
          calc p * (q * p) ^ j * q * (p * q)
              = p * ((q * p) ^ j * (q * p)) * q := by noncomm_ring
            _ = p * (q * p) ^ (j + 1) * q := by rw [← pow_succ]
      rw [h1 k, htr, ← mul_assoc, ← mul_assoc, ← sq, ← hp_eq, h2 k]
  have hmom_u : ∀ {η : Measure ℝ} [IsFiniteMeasure η], η (Icc (0 : ℝ) 1)ᶜ = 0 → ∀ n : ℕ,
      unitIntervalStarFunctional η ((u₀ ^ 2) ^ n) = PowerSeries.coeff n (measureMomentSeries η) :=
    fun {η} _ hη n ↦ by
      rw [coeff_measureMomentSeries_eq_integral]
      change ∫ t : unitInterval, ((u₀ ^ 2) ^ n) t ∂(η.comap Subtype.val) = ∫ y : ℝ, (y : ℂ) ^ n ∂η
      conv_rhs => rw [← map_comap_unitInterval_eq hη]
      rw [integral_map measurable_subtype_coe.aemeasurable
        (by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) ^ n).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by rw [ContinuousMap.pow_apply, hu₀_sq])
  have hmom_p : TauCeti.momentSeries E p = measureMomentSeries μ₁ := by
    ext n; dsimp only [p, ι0, E]; rw [TauCeti.coeff_momentSeries, ← map_pow,
      TauCeti.freeProductExpectation_ι]; exact hmom_u hμ₁ n
  have hmom_q : TauCeti.momentSeries E q = measureMomentSeries ν₁ := by
    ext n; dsimp only [q, ι1, E]; rw [TauCeti.coeff_momentSeries, ← map_pow,
      TauCeti.freeProductExpectation_ι]; exact hmom_u hν₁ n
  have hfree : TauCeti.IsFreelyIndependentElements E
      (fun i : Fin 2 ↦ LinearAlgebra.FreeProduct.ι ℂ A i (u₀ ^ 2)) :=
    TauCeti.isFreelyIndependentElements_ι (fun i ↦ (φ i).toLinearMap) hφ1 _
  have hE1 : E 1 = 1 := TauCeti.freeProductExpectation_one _ hφ1
  have hmul_series : TauCeti.momentSeries E (p * q) =
      ((measureMomentSeries μ₁).boxedConvolution ncMobiusSeries).boxedConvolution
        (measureMomentSeries ν₁) := by
    rw [hfree.momentSeries_mul hE1 (by decide : (0 : Fin 2) ≠ 1),
      ← TauCeti.boxedConvolution_momentSeries_mobius (φ := E) (a := p) hE1, hmom_p, hmom_q]; rfl
  refine ⟨ρ₁, hprob_ρ₁, hsupp_ρ₁, ?_⟩
  ext n; rw [coeff_measureMomentSeries, ← hmul_series, TauCeti.coeff_momentSeries,
    show ∫ y : ℝ, y ^ n ∂ρ₁ = m n from by
      dsimp only [ρ₁]; rw [integral_map continuous_subtype_val.aemeasurable
        (continuous_pow n).aestronglyMeasurable]
      exact TauCeti.integral_pow_hausdorffMeasure hcm n]
  exact (hm_cast n).trans ((hx_pow_eq n).trans
    (TauCeti.freeProductPositiveFunctional_apply φ hφ1 ((p * q) ^ n)))

private theorem isCompactNonnegProbMeasure_of_compl_Icc_eq_zero {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {R : ℝ} (h0 : ρ (Icc 0 R)ᶜ = 0) :
    IsCompactNonnegProbMeasure ρ ∧ ρ.support ⊆ Icc 0 R := by
  have hsupp : ρ.support ⊆ Icc 0 R := fun x hx ↦ by
    by_contra hx_not
    exact absurd h0
      ((Measure.mem_support_iff_forall x).mp hx _ (isClosed_Icc.isOpen_compl.mem_nhds hx_not)).ne'
  exact ⟨isCompactNonnegProbMeasure_iff.mpr ⟨inferInstance,
    IsCompact.of_isClosed_subset isCompact_Icc Measure.isClosed_support hsupp,
    hsupp.trans Icc_subset_Ici_self⟩, hsupp⟩

private theorem map_const_mul_prob_compl {μ : Measure ℝ} [IsProbabilityMeasure μ] {c R : ℝ}
    (hc : 0 ≤ c) (hs : μ.support ⊆ Icc 0 R) :
    IsProbabilityMeasure (μ.map fun x : ℝ ↦ c * x) ∧
      (μ.map fun x : ℝ ↦ c * x) (Icc 0 (c * R))ᶜ = 0 := by
  refine ⟨⟨by rw [Measure.map_apply (measurable_const_mul c) MeasurableSet.univ, preimage_univ,
    measure_univ]⟩, ?_⟩
  rw [Measure.map_apply (measurable_const_mul c) isClosed_Icc.isOpen_compl.measurableSet]
  refine measure_mono_null (show (fun x ↦ c * x) ⁻¹' (Icc 0 (c * R))ᶜ ⊆ μ.supportᶜ from
    fun x hx hmem ↦ hx ⟨mul_nonneg hc (hs hmem).1, mul_le_mul_of_nonneg_left (hs hmem).2 hc⟩)
    Measure.measure_compl_support

private theorem exists_freeMultConv_of_support_Icc {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hsμ : μ.support ⊆ Icc 0 R₁) (hsν : ν.support ⊆ Icc 0 R₂) :
    ∃ ρ : Measure ℝ, IsCompactNonnegProbMeasure ρ ∧ ρ (Icc 0 (R₁ * R₂))ᶜ = 0 ∧
      ρ.support ⊆ Icc 0 (R₁ * R₂) ∧
      measureMomentSeries ρ =
        ((measureMomentSeries μ).boxedConvolution ncMobiusSeries).boxedConvolution
          (measureMomentSeries ν) := by
  have := hμ.isProbabilityMeasure; have := hν.isProbabilityMeasure
  obtain ⟨hprob_μ₁, hsupp_μ₁⟩ := map_const_mul_prob_compl (inv_nonneg.mpr hR₁.le) hsμ
  obtain ⟨hprob_ν₁, hsupp_ν₁⟩ := map_const_mul_prob_compl (inv_nonneg.mpr hR₂.le) hsν
  rw [inv_mul_cancel₀ hR₁.ne'] at hsupp_μ₁; rw [inv_mul_cancel₀ hR₂.ne'] at hsupp_ν₁
  obtain ⟨ρ₁, hprob_ρ₁, hρ₁_compl, hρ₁_mom⟩ := exists_freeMultConv_unitInterval hsupp_μ₁ hsupp_ν₁
  obtain ⟨_, hρ₁_supp⟩ := isCompactNonnegProbMeasure_of_compl_Icc_eq_zero hρ₁_compl
  obtain ⟨hprob_ρ, hρ_compl⟩ := map_const_mul_prob_compl (mul_pos hR₁ hR₂).le hρ₁_supp
  rw [mul_one] at hρ_compl
  obtain ⟨hρ_cnp, hρ_supp⟩ := isCompactNonnegProbMeasure_of_compl_Icc_eq_zero hρ_compl
  refine ⟨ρ₁.map fun t : ℝ ↦ (R₁ * R₂) * t, hρ_cnp, hρ_compl, hρ_supp, ?_⟩
  have hcancel : R₂⁻¹ * (R₁⁻¹ * (R₁ * R₂)) = 1 := by field_simp [hR₁.ne', hR₂.ne']
  rw [measureMomentSeries_map_mul ρ₁ (R₁ * R₂), hρ₁_mom,
    measureMomentSeries_map_mul μ R₁⁻¹, measureMomentSeries_map_mul ν R₂⁻¹,
    PaperLib.PowerSeries.rescale_boxedConvolution_left,
    PaperLib.PowerSeries.rescale_boxedConvolution_left,
    PaperLib.PowerSeries.rescale_boxedConvolution_right, rescale_rescale, rescale_rescale,
    ← ofReal_mul, ← ofReal_mul, hcancel, ofReal_one, PowerSeries.rescale_one, RingHom.id_apply]

private theorem exists_freeMultConv {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν) :
    ∃ ρ : Measure ℝ, IsCompactNonnegProbMeasure ρ ∧
      measureMomentSeries ρ =
        ((measureMomentSeries μ).boxedConvolution ncMobiusSeries).boxedConvolution
          (measureMomentSeries ν) := by
  obtain ⟨ρ, hρ, -, -, hmom⟩ := exists_freeMultConv_of_support_Icc hμ hν
    (zero_lt_one.trans_le (le_max_left 1 (upperSupportEdge μ)))
    (zero_lt_one.trans_le (le_max_left 1 (upperSupportEdge ν)))
    (hμ.support_subset_Icc_upperSupportEdge.trans (Icc_subset_Icc_right (le_max_right _ _)))
    (hν.support_subset_Icc_upperSupportEdge.trans (Icc_subset_Icc_right (le_max_right _ _)))
  exact ⟨ρ, hρ, hmom⟩

private theorem eq_of_measureMomentSeries_eq {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν)
    (hmom : measureMomentSeries μ = measureMomentSeries ν) : μ = ν := by
  have := hμ.isProbabilityMeasure; have := hν.isProbabilityMeasure
  let R := max (upperSupportEdge μ) (upperSupportEdge ν)
  have hμK : μ (Icc 0 R)ᶜ = 0 := measure_mono_null (compl_subset_compl.mpr
    (hμ.support_subset_Icc_upperSupportEdge.trans (Icc_subset_Icc_right (le_max_left _ _))))
    Measure.measure_compl_support
  have hνK : ν (Icc 0 R)ᶜ = 0 := measure_mono_null (compl_subset_compl.mpr
    (hν.support_subset_Icc_upperSupportEdge.trans (Icc_subset_Icc_right (le_max_right _ _))))
    Measure.measure_compl_support
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc hμK hνK fun n ↦ ?_
  have hc := congrArg (PowerSeries.coeff n) hmom
  rw [coeff_measureMomentSeries, coeff_measureMomentSeries] at hc
  exact Complex.ofReal_injective hc

/-- Free multiplicative convolution `μ ⊠ ν` of two compactly supported Borel probability measures
on `[0, ∞)` (`0` outside that domain). -/
noncomputable def freeMultConv (μ ν : Measure ℝ) : Measure ℝ := by
  classical
  exact if h : IsCompactNonnegProbMeasure μ ∧ IsCompactNonnegProbMeasure ν then
    Classical.choose (exists_freeMultConv h.1 h.2)
  else 0

/-- Off-domain default `0` for `freeMultConv`. -/
theorem freeMultConv_of_not {μ ν : Measure ℝ}
    (h : ¬ (IsCompactNonnegProbMeasure μ ∧ IsCompactNonnegProbMeasure ν)) :
    freeMultConv μ ν = 0 := by
  classical exact dite_eq_right_of_eq_false (eq_false h)

/-- Free multiplicative convolution preserves `IsCompactNonnegProbMeasure`. -/
theorem isCompactNonnegProbMeasure_freeMultConv {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν) :
    IsCompactNonnegProbMeasure (freeMultConv μ ν) := by
  classical
  have h : IsCompactNonnegProbMeasure μ ∧ IsCompactNonnegProbMeasure ν := ⟨hμ, hν⟩
  rw [freeMultConv, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec (exists_freeMultConv h.1 h.2)).1

/-- The free multiplicative convolution of two compactly supported nonnegative probability
measures is a probability measure. -/
theorem isProbabilityMeasure_freeMultConv {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν) :
    IsProbabilityMeasure (freeMultConv μ ν) :=
  (isCompactNonnegProbMeasure_freeMultConv hμ hν).isProbabilityMeasure

/-- Noncrossing boxed-convolution formula for the formal moment series of `freeMultConv μ ν`. -/
theorem measureMomentSeries_freeMultConv {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν) :
    measureMomentSeries (freeMultConv μ ν) =
      ((measureMomentSeries μ).boxedConvolution
        (PowerSeries.mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : ℂ))).boxedConvolution
        (measureMomentSeries ν) := by
  classical
  have h : IsCompactNonnegProbMeasure μ ∧ IsCompactNonnegProbMeasure ν := ⟨hμ, hν⟩
  rw [freeMultConv, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec (exists_freeMultConv h.1 h.2)).2

/-- **Free-independence moment characterization**: for any unital `ℂ`-algebra `B`, linear
functional `ψ : B →ₗ[ℂ] ℂ` with `ψ 1 = 1`, and freely independent elements `a, b ∈ B` whose
positive moments match `μ` and `ν`, the `n`-th moment of `freeMultConv μ ν` equals
`ψ ((a * b) ^ n)`. -/
theorem integral_pow_freeMultConv_eq_of_isFreelyIndependentElements {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν)
    {B : Type*} [Ring B] [Algebra ℂ B] {ψ : B →ₗ[ℂ] ℂ} (hψ : ψ 1 = 1) {a b : B}
    (hfree : TauCeti.IsFreelyIndependentElements ψ ![a, b])
    (ha : ∀ n : ℕ, 1 ≤ n → ψ (a ^ n) = ∫ x : ℝ, (x : ℂ) ^ n ∂μ)
    (hb : ∀ n : ℕ, 1 ≤ n → ψ (b ^ n) = ∫ x : ℝ, (x : ℂ) ^ n ∂ν) (n : ℕ) :
    ((∫ x : ℝ, x ^ n ∂(freeMultConv μ ν) : ℝ) : ℂ) = ψ ((a * b) ^ n) := by
  have := hμ.isProbabilityMeasure; have := hν.isProbabilityMeasure
  have ha_series : TauCeti.momentSeries ψ a = measureMomentSeries μ := by
    ext k; rw [TauCeti.coeff_momentSeries, coeff_measureMomentSeries_eq_integral]
    rcases k with _ | k
    · simp [hψ]
    · exact ha (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hb_series : TauCeti.momentSeries ψ b = measureMomentSeries ν := by
    ext k; rw [TauCeti.coeff_momentSeries, coeff_measureMomentSeries_eq_integral]
    rcases k with _ | k
    · simp [hψ]
    · exact hb (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hmul : TauCeti.momentSeries ψ (a * b) = measureMomentSeries (freeMultConv μ ν) := by
    have hm := hfree.momentSeries_mul hψ (by decide : (0 : Fin 2) ≠ 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm
    rw [hm, ← TauCeti.boxedConvolution_momentSeries_mobius (φ := ψ) (a := a) hψ, ha_series,
      hb_series, measureMomentSeries_freeMultConv hμ hν]
  simpa only [coeff_measureMomentSeries, TauCeti.coeff_momentSeries] using
    congrArg (PowerSeries.coeff n) hmul.symm

private theorem measureMomentSeries_eq_one_of_support_subset_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hs : μ.support ⊆ Icc 0 0) : measureMomentSeries μ = 1 := by
  ext k; rw [coeff_measureMomentSeries]; rcases k with _ | k
  · simp
  · have hae : ∀ᵐ x ∂μ, x = 0 := ae_iff.mpr (measure_mono_null
      (show {x : ℝ | x ≠ 0} ⊆ μ.supportᶜ from fun x hx hmem ↦ hx (by simpa using hs hmem))
      Measure.measure_compl_support)
    have hint : ∫ x : ℝ, x ^ (k + 1) ∂μ = ∫ _ : ℝ, (0 : ℝ) ∂μ := integral_congr_ae
      (hae.mono fun x hx ↦ by dsimp only; rw [hx, zero_pow (Nat.succ_ne_zero k)])
    rw [hint, integral_zero, ofReal_zero, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]

/-- Commutativity of free multiplicative convolution: `freeMultConv μ ν = freeMultConv ν μ`. -/
theorem freeMultConv_comm {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν) :
    freeMultConv μ ν = freeMultConv ν μ := by
  refine eq_of_measureMomentSeries_eq (isCompactNonnegProbMeasure_freeMultConv hμ hν)
    (isCompactNonnegProbMeasure_freeMultConv hν hμ) ?_
  rw [measureMomentSeries_freeMultConv hμ hν, measureMomentSeries_freeMultConv hν hμ]
  change ((measureMomentSeries μ).boxedConvolution ncMobiusSeries).boxedConvolution
      (measureMomentSeries ν) =
    ((measureMomentSeries ν).boxedConvolution ncMobiusSeries).boxedConvolution
      (measureMomentSeries μ)
  rw [PowerSeries.boxedConvolution_comm _ (measureMomentSeries ν),
    PowerSeries.boxedConvolution_comm (measureMomentSeries μ) ncMobiusSeries,
    ← PowerSeries.boxedConvolution_assoc]

private theorem freeMultConv_eq_dirac_zero_of_support_zero {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν)
    (hsμ : μ.support ⊆ Icc 0 0) : freeMultConv μ ν = Measure.dirac 0 := by
  have := hμ.isProbabilityMeasure; have := hν.isProbabilityMeasure
  refine eq_of_measureMomentSeries_eq (isCompactNonnegProbMeasure_freeMultConv hμ hν)
    (isCompactNonnegProbMeasure_dirac le_rfl) ?_
  rw [measureMomentSeries_freeMultConv hμ hν,
    measureMomentSeries_eq_one_of_support_subset_zero hsμ, measureMomentSeries_dirac_zero]
  change ((1 : PowerSeries ℂ).boxedConvolution ncMobiusSeries).boxedConvolution _ = 1
  rw [PowerSeries.boxedConvolution_comm (1 : PowerSeries ℂ) ncMobiusSeries,
    boxedConvolution_one_right constantCoeff_ncMobiusSeries, PowerSeries.boxedConvolution_comm]
  exact boxedConvolution_one_right (constantCoeff_measureMomentSeries ν)

/-- If `μ.support ⊆ [0, R₁]` and `ν.support ⊆ [0, R₂]` with `R₁, R₂ ≥ 0`, then `freeMultConv μ ν`
assigns zero mass to `[0, R₁ * R₂]ᶜ`. -/
theorem freeMultConv_compl_Icc_eq_zero {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hsμ : μ.support ⊆ Icc 0 R₁) (hsν : ν.support ⊆ Icc 0 R₂) :
    (freeMultConv μ ν) (Icc 0 (R₁ * R₂))ᶜ = 0 := by
  rcases hR₁.eq_or_lt with rfl | hR₁_pos
  · rw [freeMultConv_eq_dirac_zero_of_support_zero hμ hν hsμ, zero_mul, Icc_self,
      Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]; simp
  · rcases hR₂.eq_or_lt with rfl | hR₂_pos
    · rw [freeMultConv_comm hμ hν, freeMultConv_eq_dirac_zero_of_support_zero hν hμ hsν, mul_zero,
        Icc_self, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]; simp
    · obtain ⟨ρ, hρ_cnp, hρ_compl, -, hρ_mom⟩ :=
        exists_freeMultConv_of_support_Icc hμ hν hR₁_pos hR₂_pos hsμ hsν
      rwa [eq_of_measureMomentSeries_eq (isCompactNonnegProbMeasure_freeMultConv hμ hν) hρ_cnp
        ((measureMomentSeries_freeMultConv hμ hν).trans hρ_mom.symm)]

/-- Multiplicative support inclusion: if `μ.support ⊆ [0, R₁]` and `ν.support ⊆ [0, R₂]` with
`R₁, R₂ ≥ 0`, then `(freeMultConv μ ν).support ⊆ [0, R₁ * R₂]`. -/
theorem support_freeMultConv_subset_Icc {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hsμ : μ.support ⊆ Icc 0 R₁) (hsν : ν.support ⊆ Icc 0 R₂) :
    (freeMultConv μ ν).support ⊆ Icc 0 (R₁ * R₂) := by
  have := isProbabilityMeasure_freeMultConv hμ hν
  exact (isCompactNonnegProbMeasure_of_compl_Icc_eq_zero
    (freeMultConv_compl_Icc_eq_zero hμ hν hR₁ hR₂ hsμ hsν)).2

/-- Submultiplicativity of `upperSupportEdge` under `freeMultConv`. -/
theorem upperSupportEdge_freeMultConv_le {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν) :
    upperSupportEdge (freeMultConv μ ν) ≤ upperSupportEdge μ * upperSupportEdge ν :=
  (support_freeMultConv_subset_Icc hμ hν hμ.upperSupportEdge_nonneg hν.upperSupportEdge_nonneg
    hμ.support_subset_Icc_upperSupportEdge hν.support_subset_Icc_upperSupportEdge
    (isCompactNonnegProbMeasure_freeMultConv hμ hν).mem_support_upperSupportEdge).2

/-- Expectation multiplicativity: `∫ x, x ∂(freeMultConv μ ν) = (∫ x, x ∂μ) * (∫ x, x ∂ν)`. -/
theorem integral_id_freeMultConv {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν) :
    (∫ x : ℝ, x ∂(freeMultConv μ ν)) = (∫ x : ℝ, x ∂μ) * (∫ x : ℝ, x ∂ν) := by
  have hc := congrArg (PowerSeries.coeff 1) (measureMomentSeries_freeMultConv hμ hν)
  rw [coeff_measureMomentSeries, PowerSeries.coeff_one_boxedConvolution,
    PowerSeries.coeff_one_boxedConvolution, coeff_measureMomentSeries, coeff_measureMomentSeries,
    show PowerSeries.coeff 1 (PowerSeries.mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : ℂ)) = 1
      from coeff_one_ncMobiusSeries] at hc
  simp only [pow_one, mul_one, ← ofReal_mul] at hc; exact Complex.ofReal_injective hc

/-- Associativity of free multiplicative convolution. -/
theorem freeMultConv_assoc {μ ν ρ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hν : IsCompactNonnegProbMeasure ν) (hρ : IsCompactNonnegProbMeasure ρ) :
    freeMultConv (freeMultConv μ ν) ρ = freeMultConv μ (freeMultConv ν ρ) := by
  have hμν := isCompactNonnegProbMeasure_freeMultConv hμ hν
  have hνρ := isCompactNonnegProbMeasure_freeMultConv hν hρ
  refine eq_of_measureMomentSeries_eq (isCompactNonnegProbMeasure_freeMultConv hμν hρ)
    (isCompactNonnegProbMeasure_freeMultConv hμ hνρ) ?_
  rw [measureMomentSeries_freeMultConv hμν hρ, measureMomentSeries_freeMultConv hμ hν,
    measureMomentSeries_freeMultConv hμ hνρ, measureMomentSeries_freeMultConv hν hρ]
  simp only [PowerSeries.boxedConvolution_assoc]

private theorem isCompactNonnegProbMeasure_map_const_mul {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) {c : ℝ} (hc : 0 ≤ c) :
    IsCompactNonnegProbMeasure (μ.map fun x : ℝ ↦ c * x) := by
  have := hμ.isProbabilityMeasure
  obtain ⟨hprob, hcompl⟩ := map_const_mul_prob_compl hc hμ.support_subset_Icc_upperSupportEdge
  exact (isCompactNonnegProbMeasure_of_compl_Icc_eq_zero hcompl).1

/-- Dilation equivariance of `freeMultConv` for `a, b ≥ 0`. -/
theorem freeMultConv_map_mul {μ ν : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hν : IsCompactNonnegProbMeasure ν) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    freeMultConv (μ.map fun x : ℝ ↦ a * x) (ν.map fun x : ℝ ↦ b * x) =
      (freeMultConv μ ν).map (fun x : ℝ ↦ (a * b) * x) := by
  have hμa := isCompactNonnegProbMeasure_map_const_mul hμ ha
  have hνb := isCompactNonnegProbMeasure_map_const_mul hν hb
  refine eq_of_measureMomentSeries_eq (isCompactNonnegProbMeasure_freeMultConv hμa hνb)
    (isCompactNonnegProbMeasure_map_const_mul (isCompactNonnegProbMeasure_freeMultConv hμ hν)
      (mul_nonneg ha hb)) ?_
  rw [measureMomentSeries_freeMultConv hμa hνb, measureMomentSeries_map_mul (freeMultConv μ ν) _,
    measureMomentSeries_freeMultConv hμ hν, measureMomentSeries_map_mul μ a,
    measureMomentSeries_map_mul ν b, PaperLib.PowerSeries.rescale_boxedConvolution_left,
    PaperLib.PowerSeries.rescale_boxedConvolution_left,
    PaperLib.PowerSeries.rescale_boxedConvolution_right,
    rescale_rescale, ofReal_mul, mul_comm (b : ℂ) (a : ℂ)]

/-- Free multiplicative convolution with a Dirac point mass `δ_c` (`c ≥ 0`) dilates by `c`. -/
theorem freeMultConv_dirac {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    {c : ℝ} (hc : 0 ≤ c) : freeMultConv μ (Measure.dirac c) = μ.map (fun x : ℝ ↦ c * x) := by
  refine eq_of_measureMomentSeries_eq
    (isCompactNonnegProbMeasure_freeMultConv hμ (isCompactNonnegProbMeasure_dirac hc))
    (isCompactNonnegProbMeasure_map_const_mul hμ hc) ?_
  have hdir : Measure.dirac c = (Measure.dirac (1 : ℝ)).map (fun x : ℝ ↦ c * x) := by
    simpa only [mul_one] using (Measure.map_dirac (f := fun x : ℝ ↦ c * x) 1).symm
  rw [measureMomentSeries_freeMultConv hμ (isCompactNonnegProbMeasure_dirac hc), hdir,
    measureMomentSeries_map_mul (Measure.dirac 1) c, measureMomentSeries_dirac_one,
    measureMomentSeries_map_mul μ c, PaperLib.PowerSeries.rescale_boxedConvolution_right]
  congr 1
  change ((measureMomentSeries μ).boxedConvolution ncMobiusSeries).boxedConvolution
    (PowerSeries.mk 1) = measureMomentSeries μ
  rw [PowerSeries.boxedConvolution_assoc, PowerSeries.boxedConvolution_comm ncMobiusSeries,
    ncMobiusSeries, PowerSeries.boxedConvolution_mk_one_mobius,
    PowerSeries.boxedConvolution_one_add_X]

/-- Free multiplicative convolution with `δ_c` (`c ≥ 0`) on the left dilates by `c`. -/
theorem dirac_freeMultConv {c : ℝ} (hc : 0 ≤ c) {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) :
    freeMultConv (Measure.dirac c) μ = μ.map (fun x : ℝ ↦ c * x) := by
  rw [freeMultConv_comm (isCompactNonnegProbMeasure_dirac hc) hμ, freeMultConv_dirac hμ hc]

/-- `Measure.dirac 1` is a right identity for `freeMultConv`. -/
theorem freeMultConv_dirac_one {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) :
    freeMultConv μ (Measure.dirac 1) = μ := by
  simpa only [one_mul, Measure.map_id'] using freeMultConv_dirac hμ zero_le_one

/-- `Measure.dirac 1` is a left identity for `freeMultConv`. -/
theorem dirac_one_freeMultConv {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) :
    freeMultConv (Measure.dirac 1) μ = μ := by
  rw [freeMultConv_comm (isCompactNonnegProbMeasure_dirac zero_le_one) hμ,
    freeMultConv_dirac_one hμ]

/-- `Measure.dirac 0` is a right absorbing element for `freeMultConv`. -/
theorem freeMultConv_dirac_zero {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) :
    freeMultConv μ (Measure.dirac 0) = Measure.dirac 0 := by
  have := hμ.isProbabilityMeasure; rw [freeMultConv_dirac hμ le_rfl]; simp only [zero_mul]
  ext s hs; rw [Measure.map_apply measurable_const hs, Measure.dirac_apply' _ hs]
  by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0]

/-- `Measure.dirac 0` is a left absorbing element for `freeMultConv`. -/
theorem dirac_zero_freeMultConv {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) :
    freeMultConv (Measure.dirac 0) μ = Measure.dirac 0 := by
  rw [freeMultConv_comm (isCompactNonnegProbMeasure_dirac le_rfl) hμ, freeMultConv_dirac_zero hμ]

/-! ### Iterated free multiplicative convolution powers -/

/-- `n`-fold free multiplicative convolution power `μ^{⊠ n}`, starting at `μ^{⊠ 0} = δ_1`. -/
noncomputable def freeMultConvPow (μ : Measure ℝ) : ℕ → Measure ℝ :=
  Nat.rec (Measure.dirac 1) fun _ acc ↦ freeMultConv acc μ

/-- Unapplied definitional equation for `freeMultConvPow`. -/
theorem freeMultConvPow_def (μ : Measure ℝ) :
    freeMultConvPow μ = Nat.rec (Measure.dirac 1) fun _ acc ↦ freeMultConv acc μ := (rfl)

/-- Zeroth free multiplicative convolution power: `freeMultConvPow μ 0 = Measure.dirac 1`. -/
@[simp, grind =]
theorem freeMultConvPow_zero (μ : Measure ℝ) : freeMultConvPow μ 0 = Measure.dirac 1 := (rfl)

/-- Successor recursion for `freeMultConvPow`. -/
@[simp, grind =]
theorem freeMultConvPow_succ (μ : Measure ℝ) (n : ℕ) :
    freeMultConvPow μ (n + 1) = freeMultConv (freeMultConvPow μ n) μ := (rfl)

/-- Every convolution power `freeMultConvPow μ n` preserves `IsCompactNonnegProbMeasure`. -/
theorem isCompactNonnegProbMeasure_freeMultConvPow {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) :
    ∀ n : ℕ, IsCompactNonnegProbMeasure (freeMultConvPow μ n)
  | 0 => isCompactNonnegProbMeasure_dirac zero_le_one
  | n + 1 => isCompactNonnegProbMeasure_freeMultConv
      (isCompactNonnegProbMeasure_freeMultConvPow hμ n) hμ

/-- Every convolution power `freeMultConvPow μ n` is a probability measure. -/
theorem isProbabilityMeasure_freeMultConvPow {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (n : ℕ) : IsProbabilityMeasure (freeMultConvPow μ n) :=
  (isCompactNonnegProbMeasure_freeMultConvPow hμ n).isProbabilityMeasure

/-- First free multiplicative convolution power: `freeMultConvPow μ 1 = μ`. -/
theorem freeMultConvPow_one {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) :
    freeMultConvPow μ 1 = μ := by
  rw [freeMultConvPow_succ, freeMultConvPow_zero, dirac_one_freeMultConv hμ]

/-- Addition law for `freeMultConvPow`. -/
theorem freeMultConvPow_add {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) (m n : ℕ) :
    freeMultConvPow μ (m + n) = freeMultConv (freeMultConvPow μ m) (freeMultConvPow μ n) := by
  induction n with
  | zero => rw [add_zero, freeMultConvPow_zero,
      freeMultConv_dirac_one (isCompactNonnegProbMeasure_freeMultConvPow hμ m)]
  | succ n ih => rw [Nat.add_succ, freeMultConvPow_succ, ih, freeMultConvPow_succ,
      freeMultConv_assoc (isCompactNonnegProbMeasure_freeMultConvPow hμ m)
        (isCompactNonnegProbMeasure_freeMultConvPow hμ n) hμ]

/-- If `μ.support ⊆ [0, R]` with `R ≥ 0`, then `(freeMultConvPow μ n).support ⊆ [0, R ^ n]`. -/
theorem support_freeMultConvPow_subset_Icc {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    {R : ℝ} (hR : 0 ≤ R) (hs : μ.support ⊆ Icc 0 R) (n : ℕ) :
    (freeMultConvPow μ n).support ⊆ Icc 0 (R ^ n) := by
  induction n with
  | zero =>
    rw [freeMultConvPow_zero, pow_zero]; intro x hx
    have hne : x = 1 := by
      by_contra hx1; have h0 : (Measure.dirac (1 : ℝ)) {1}ᶜ = 0 := by simp
      exact absurd h0 ((Measure.mem_support_iff_forall x).mp hx _
        (isOpen_compl_singleton.mem_nhds hx1)).ne'
    subst hne; exact ⟨zero_le_one, le_rfl⟩
  | succ n ih =>
    rw [freeMultConvPow_succ, pow_succ]
    exact support_freeMultConv_subset_Icc (isCompactNonnegProbMeasure_freeMultConvPow hμ n) hμ
      (pow_nonneg hR n) hR ih hs

/-- If `μ.support ⊆ [0, 1]`, then `(freeMultConvPow μ n).support ⊆ [0, 1]` for all `n : ℕ`. -/
theorem support_freeMultConvPow_subset_Icc_one {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hs : μ.support ⊆ Icc 0 1) (n : ℕ) : (freeMultConvPow μ n).support ⊆ Icc 0 1 := by
  simpa only [one_pow] using support_freeMultConvPow_subset_Icc hμ zero_le_one hs n

/-- First moment of `freeMultConvPow μ n`: `∫ x, x ∂(freeMultConvPow μ n) = (∫ x, x ∂μ) ^ n`. -/
theorem integral_id_freeMultConvPow {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) (n : ℕ) :
    (∫ x : ℝ, x ∂(freeMultConvPow μ n)) = (∫ x : ℝ, x ∂μ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [freeMultConvPow_succ,
      integral_id_freeMultConv (isCompactNonnegProbMeasure_freeMultConvPow hμ n) hμ, ih, pow_succ]

/-! ### Analytic ψ-transform, local inverse, and Voiculescu's S-transform -/

/-- Analytic moment generating transform `ψ_μ(z) = ∫ (x z) / (1 - x z) dμ(x)`. -/
noncomputable def psiTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) * z) / (1 - (x : ℂ) * z) ∂μ

/-- Unapplied definitional equation for `psiTransform`. -/
theorem psiTransform_def (μ : Measure ℝ) :
    psiTransform μ = fun z : ℂ ↦ ∫ x : ℝ, ((x : ℂ) * z) / (1 - (x : ℂ) * z) ∂μ := (rfl)

/-- Pointwise evaluation formula for `psiTransform`. -/
theorem psiTransform_apply (μ : Measure ℝ) (z : ℂ) :
    psiTransform μ z = ∫ x : ℝ, ((x : ℂ) * z) / (1 - (x : ℂ) * z) ∂μ := (rfl)

/-- `psiTransform μ` vanishes at the origin. -/
@[simp, grind =]
theorem psiTransform_zero (μ : Measure ℝ) : psiTransform μ 0 = 0 := by simp [psiTransform_apply]

/-- Geometric power series expansion of `psiTransform μ z` on `‖z‖ < R⁻¹` (`R > 0`). -/
theorem psiTransform_eq_tsum {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    {R : ℝ} (hR : 0 < R) (hs : μ.support ⊆ Icc 0 R) {z : ℂ} (hz : ‖z‖ < R⁻¹) :
    psiTransform μ z = ∑' p : ℕ, ((∫ x : ℝ, x ^ (p + 1) ∂μ : ℝ) : ℂ) * z ^ (p + 1) := by
  have := hμ.isProbabilityMeasure
  have hRz : R * ‖z‖ < 1 := (mul_lt_mul_of_pos_left hz hR).trans_eq (mul_inv_cancel₀ hR.ne')
  have hRz_nn : 0 ≤ R * ‖z‖ := mul_nonneg hR.le (norm_nonneg z)
  have hae : ∀ᵐ x ∂μ, x ∈ Icc 0 R :=
    ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr hs) Measure.measure_compl_support)
  have hmeas : ∀ p : ℕ, AEStronglyMeasurable (fun x : ℝ ↦ ((x : ℂ) * z) ^ (p + 1)) μ :=
    fun p ↦ ((Complex.continuous_ofReal.mul continuous_const).pow (p + 1)).aestronglyMeasurable
  have hbound : ∑' p : ℕ, ∫⁻ x : ℝ, ‖((x : ℂ) * z) ^ (p + 1)‖ₑ ∂μ ≠ ⊤ := by
    have hle : ∀ p : ℕ, ∫⁻ x : ℝ, ‖((x : ℂ) * z) ^ (p + 1)‖ₑ ∂μ ≤
        ENNReal.ofReal ((R * ‖z‖) ^ (p + 1)) := fun p ↦ by
      refine (lintegral_mono_ae (hae.mono fun x hx ↦ ?_)).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])
      rw [← ofReal_norm, norm_pow, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hx.1 (norm_nonneg z))
        (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg z)) (p + 1))
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    have hsum : Summable (fun p : ℕ ↦ (R * ‖z‖) ^ (p + 1)) :=
      (summable_geometric_of_lt_one hRz_nn hRz).comp_injective (add_left_injective 1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ pow_nonneg hRz_nn _) hsum]
    exact ENNReal.ofReal_ne_top
  have hpt : ∀ᵐ (x : ℝ) ∂μ, ((x : ℂ) * z) / (1 - (x : ℂ) * z) =
      ∑' p : ℕ, ((x : ℂ) * z) ^ (p + 1) := hae.mono fun x hx ↦ by
    have hnx : ‖(x : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg z)).trans_lt hRz
    simpa only [← pow_succ', div_eq_mul_inv] using
      ((hasSum_geometric_of_norm_lt_one hnx).mul_left ((x : ℂ) * z)).tsum_eq.symm
  rw [psiTransform_apply, integral_congr_ae hpt, integral_tsum hmeas hbound]
  refine tsum_congr fun p ↦ ?_
  simp_rw [mul_pow, integral_mul_const, ← coeff_measureMomentSeries_eq_integral,
    coeff_measureMomentSeries]

/-- Formal multilinear power series expansion of `psiTransform μ` on the ball of radius `R⁻¹`. -/
theorem hasFPowerSeriesOnBall_psiTransform {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    {R : ℝ} (hR : 0 < R) (hs : μ.support ⊆ Icc 0 R) :
    HasFPowerSeriesOnBall (psiTransform μ)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        PowerSeries.coeff n (measureMomentSeries μ - 1)) 0 (ENNReal.ofReal R⁻¹) := by
  have := hμ.isProbabilityMeasure
  let c : ℕ → ℂ := fun n ↦ PowerSeries.coeff n (measureMomentSeries μ - 1)
  have hc0 : c 0 = 0 := by simp [c]
  have hc_succ : ∀ p : ℕ, c (p + 1) = ((∫ x : ℝ, x ^ (p + 1) ∂μ : ℝ) : ℂ) := fun p ↦ by
    simp [c, PowerSeries.coeff_one]
  have hae : ∀ᵐ x ∂μ, x ∈ Icc 0 R :=
    ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr hs) Measure.measure_compl_support)
  have hrad : ENNReal.ofReal R⁻¹ ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    have hnn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
    rw [← Real.coe_toNNReal R⁻¹ hnn]
    refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal R⁻¹ hnn]
    rcases n with _ | p
    · simp [hc0]
    · rw [hc_succ, norm_real]
      have hint : ‖∫ x : ℝ, x ^ (p + 1) ∂μ‖ ≤ R ^ (p + 1) := by
        simpa only [probReal_univ, mul_one] using
          (norm_integral_le_of_norm_le_const (C := R ^ (p + 1)) (hae.mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
            exact pow_le_pow_left₀ hx.1 hx.2 (p + 1)))
      exact (mul_le_mul_of_nonneg_right hint (pow_nonneg hnn _)).trans_eq
        (by rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow])
  refine ⟨hrad, ENNReal.ofReal_pos.mpr (inv_pos.mpr hR), fun {z} hz ↦ ?_⟩
  have hs_geom : Summable (fun n : ℕ ↦ FormalMultilinearSeries.ofScalars ℂ c n fun _ ↦ z) :=
    (FormalMultilinearSeries.ofScalars ℂ c).summable (Metric.eball_subset_eball hrad hz)
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
    ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hR)] at hz
  rw [zero_add]; refine hs_geom.hasSum_iff.mpr ?_
  rw [psiTransform_eq_tsum hμ hR hs hz, hs_geom.tsum_eq_zero_add]
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hc0, zero_mul, zero_add,
    hc_succ]

/-- For every compactly supported nonnegative probability measure `μ`, `psiTransform μ` is
complex-analytic at `0`. -/
theorem analyticAt_psiTransform {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) :
    AnalyticAt ℂ (psiTransform μ) 0 :=
  (hasFPowerSeriesOnBall_psiTransform hμ
    (zero_lt_one.trans_le (le_max_left 1 (upperSupportEdge μ)))
    (hμ.support_subset_Icc_upperSupportEdge.trans
      (Icc_subset_Icc_right (le_max_right _ _)))).analyticAt

/-- The formal Taylor series of `psiTransform μ` at `0` equals `measureMomentSeries μ - 1`. -/
theorem taylorSeries_psiTransform {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) :
    TauCeti.taylorSeries (psiTransform μ) 0 = measureMomentSeries μ - 1 := by
  have hp := (hasFPowerSeriesOnBall_psiTransform hμ
    (zero_lt_one.trans_le (le_max_left 1 (upperSupportEdge μ)))
    (hμ.support_subset_Icc_upperSupportEdge.trans
      (Icc_subset_Icc_right (le_max_right _ _)))).hasFPowerSeriesAt
  ext n; rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

/-- Derivative of `psiTransform μ` at `0`: `deriv (psiTransform μ) 0 = ∫ x, x ∂μ`. -/
theorem deriv_psiTransform_zero {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) :
    deriv (psiTransform μ) 0 = ((∫ x : ℝ, x ∂μ : ℝ) : ℂ) := by
  have hc := congrArg (PowerSeries.coeff 1) (taylorSeries_psiTransform hμ)
  rw [TauCeti.coeff_taylorSeries] at hc
  simpa only [Function.iterate_one, Function.swap, dslope_same, map_sub,
    coeff_measureMomentSeries, PowerSeries.coeff_one, reduceCtorEq, ↓reduceIte, sub_zero,
    pow_one] using hc

/-- Strict derivative of `psiTransform μ` at `0`. -/
theorem hasStrictDerivAt_psiTransform_zero {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ) :
    HasStrictDerivAt (psiTransform μ) ((∫ x : ℝ, x ∂μ : ℝ) : ℂ) 0 :=
  deriv_psiTransform_zero hμ ▸ (analyticAt_psiTransform hμ).hasStrictDerivAt

/-- **Resolvent–`ψ` identity**: for `z ≠ 0` with `upperSupportEdge μ < ‖z‖`,
`z * ∫ x, (z - x)⁻¹ dμ(x) = 1 + psiTransform μ z⁻¹`. -/
theorem mul_integral_sub_inv_eq_one_add_psiTransform_inv {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) {z : ℂ} (hz0 : z ≠ 0) (hz : upperSupportEdge μ < ‖z‖) :
    z * ∫ x : ℝ, (z - (x : ℂ))⁻¹ ∂μ = 1 + psiTransform μ z⁻¹ := by
  have := hμ.isProbabilityMeasure
  have hne_sub : ∀ x ∈ Icc 0 (upperSupportEdge μ), z - (x : ℂ) ≠ 0 := fun x hx h ↦ by
    have hlt := hz; rw [sub_eq_zero.mp h, norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] at hlt
    exact lt_irrefl _ (hx.2.trans_lt hlt)
  have hne_one : ∀ x ∈ Icc 0 (upperSupportEdge μ), 1 - (x : ℂ) * z⁻¹ ≠ 0 := fun x hx h ↦
    hne_sub x hx (by simpa [sub_mul, inv_mul_cancel_right₀ hz0] using congrArg (· * z) h)
  have hint2 : Integrable (fun x : ℝ ↦ ((x : ℂ) * z⁻¹) / (1 - (x : ℂ) * z⁻¹)) μ :=
    hμ.integrable_of_continuousOn <|
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const).div
        (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        hne_one
  rw [← integral_const_mul,
    show (1 : ℂ) + psiTransform μ z⁻¹ =
        ∫ x : ℝ, ((1 : ℂ) + ((x : ℂ) * z⁻¹) / (1 - (x : ℂ) * z⁻¹)) ∂μ by
      rw [integral_add (integrable_const 1) hint2, integral_const, probReal_univ, one_smul,
        psiTransform_apply]]
  refine integral_congr_ae (hμ.ae_mem_Icc_upperSupportEdge.mono fun x hx ↦ ?_)
  dsimp only; have h1 := hne_sub x hx; have h2 := hne_one x hx; field_simp [hz0, h1, h2]; ring

private theorem deriv_psiTransform_zero_ne_zero {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) :
    deriv (psiTransform μ) 0 ≠ 0 := by
  rw [deriv_psiTransform_zero hμ]; exact ofReal_ne_zero.mpr hm₁

/-- Local holomorphic inverse `ψ_μ⁻¹` of `psiTransform μ` around `0` (`0` off-domain). -/
noncomputable def psiInvTransform (μ : Measure ℝ) (w : ℂ) : ℂ := by
  classical
  exact if h : IsCompactNonnegProbMeasure μ ∧ ∫ x : ℝ, x ∂μ ≠ 0 then
    (analyticAt_psiTransform h.1).hasStrictDerivAt.localInverse (psiTransform μ)
      (deriv (psiTransform μ) 0) 0 (deriv_psiTransform_zero_ne_zero h.1 h.2) w
  else 0

/-- Off-domain default `0` for `psiInvTransform`. -/
theorem psiInvTransform_of_not {μ : Measure ℝ}
    (h : ¬ (IsCompactNonnegProbMeasure μ ∧ ∫ x : ℝ, x ∂μ ≠ 0)) (w : ℂ) :
    psiInvTransform μ w = 0 := by
  classical exact dite_eq_right_of_eq_false (eq_false h)

private theorem psiInvTransform_eq_localInverse {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) :
    psiInvTransform μ = (analyticAt_psiTransform hμ).hasStrictDerivAt.localInverse
      (psiTransform μ) (deriv (psiTransform μ) 0) 0 (deriv_psiTransform_zero_ne_zero hμ hm₁) := by
  classical
  have h : IsCompactNonnegProbMeasure μ ∧ ∫ x : ℝ, x ∂μ ≠ 0 := ⟨hμ, hm₁⟩
  ext w; exact dite_eq_left_of_eq_true (eq_true h)

/-- `psiInvTransform μ` maps `0` to `0`. -/
@[simp, grind =]
theorem psiInvTransform_zero (μ : Measure ℝ) : psiInvTransform μ 0 = 0 := by
  classical
  by_cases h : IsCompactNonnegProbMeasure μ ∧ ∫ x : ℝ, x ∂μ ≠ 0
  · rw [psiInvTransform_eq_localInverse h.1 h.2]
    simpa only [psiTransform_zero] using HasStrictFDerivAt.localInverse_apply_image
      (((analyticAt_psiTransform h.1).hasStrictDerivAt).hasStrictFDerivAt_equiv
        (deriv_psiTransform_zero_ne_zero h.1 h.2))
  · exact psiInvTransform_of_not h 0

/-- `psiInvTransform μ` is complex-analytic at `0` when `∫ x, x ∂μ ≠ 0`. -/
theorem analyticAt_psiInvTransform {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) : AnalyticAt ℂ (psiInvTransform μ) 0 := by
  rw [psiInvTransform_eq_localInverse hμ hm₁]
  simpa only [psiTransform_zero] using (analyticAt_psiTransform hμ).analyticAt_localInverse
    (deriv_psiTransform_zero_ne_zero hμ hm₁)

/-- Strict derivative of `psiInvTransform μ` at `0`: `(∫ x, x ∂μ)⁻¹`. -/
theorem hasStrictDerivAt_psiInvTransform_zero {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) :
    HasStrictDerivAt (psiInvTransform μ) (((∫ x : ℝ, x ∂μ : ℝ) : ℂ))⁻¹ 0 := by
  rw [psiInvTransform_eq_localInverse hμ hm₁, ← deriv_psiTransform_zero hμ]
  simpa only [psiTransform_zero] using
    ((analyticAt_psiTransform hμ).hasStrictDerivAt).to_localInverse
      (deriv_psiTransform_zero_ne_zero hμ hm₁)

/-- Derivative of `psiInvTransform μ` at `0`. -/
theorem deriv_psiInvTransform_zero {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) :
    deriv (psiInvTransform μ) 0 = (((∫ x : ℝ, x ∂μ : ℝ) : ℂ))⁻¹ :=
  (hasStrictDerivAt_psiInvTransform_zero hμ hm₁).hasDerivAt.deriv

/-- Local right-inverse identity: `psiTransform μ (psiInvTransform μ w) = w` near `0`. -/
theorem psiTransform_psiInvTransform {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) : ∀ᶠ w in 𝓝 (0 : ℂ), psiTransform μ (psiInvTransform μ w) = w := by
  rw [psiInvTransform_eq_localInverse hμ hm₁]
  simpa only [psiTransform_zero] using HasStrictDerivAt.eventually_right_inverse
    (f := psiTransform μ) (hf := (analyticAt_psiTransform hμ).hasStrictDerivAt)
    (hf' := deriv_psiTransform_zero_ne_zero hμ hm₁)

/-- Local left-inverse identity: `psiInvTransform μ (psiTransform μ z) = z` near `0`. -/
theorem psiInvTransform_psiTransform {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) : ∀ᶠ z in 𝓝 (0 : ℂ), psiInvTransform μ (psiTransform μ z) = z := by
  rw [psiInvTransform_eq_localInverse hμ hm₁]
  exact HasStrictDerivAt.eventually_left_inverse (f := psiTransform μ)
    (hf := (analyticAt_psiTransform hμ).hasStrictDerivAt)
    (hf' := deriv_psiTransform_zero_ne_zero hμ hm₁)

/-- Local right-inverse uniqueness for `psiInvTransform μ` near `0`. -/
theorem psiInvTransform_eventuallyEq_of_psiTransform_comp {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) {g : ℂ → ℂ}
    (hg_cont : ContinuousAt g 0) (hg0 : g 0 = 0)
    (hcomp : ∀ᶠ w in 𝓝 (0 : ℂ), psiTransform μ (g w) = w) : psiInvTransform μ =ᶠ[𝓝 0] g := by
  have htend : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg0] using hg_cont.tendsto
  filter_upwards [htend.eventually (psiInvTransform_psiTransform hμ hm₁), hcomp] with w hl hr
  exact (congrArg (psiInvTransform μ) hr.symm).trans hl

/-- Local left-inverse uniqueness for `psiInvTransform μ` near `0`. -/
theorem psiInvTransform_eventuallyEq_of_comp_psiTransform {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) {g : ℂ → ℂ}
    (hcomp : ∀ᶠ z in 𝓝 (0 : ℂ), g (psiTransform μ z) = z) : psiInvTransform μ =ᶠ[𝓝 0] g := by
  have htend : Tendsto (psiInvTransform μ) (𝓝 0) (𝓝 0) := by
    simpa only [psiInvTransform_zero] using
      (analyticAt_psiInvTransform hμ hm₁).continuousAt.tendsto
  filter_upwards [htend.eventually hcomp, psiTransform_psiInvTransform hμ hm₁] with w hl hr
  exact hl.symm.trans (congrArg g hr)

/-! ### Formal Taylor composition and Voiculescu's analytic S-transform -/

private theorem eventuallyEq_of_taylorSeries_eq {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (ht : TauCeti.taylorSeries f 0 = TauCeti.taylorSeries g 0) :
    f =ᶠ[𝓝 0] g := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  have hcoeff : p.coeff = q.coeff := by
    ext n; rw [← hp.coeff_taylorSeries, ← hq.coeff_taylorSeries, ht]
  filter_upwards [hasFPowerSeriesAt_iff'.mp hp, hasFPowerSeriesAt_iff'.mp hq] with z hzp hzq
  rw [hcoeff] at hzp; exact hzp.unique hzq

private theorem exists_pow_mul_analyticAt_of_coeff_taylorSeries_eq_zero :
    ∀ (m : ℕ) {h : ℂ → ℂ}, AnalyticAt ℂ h 0 →
      (∀ k < m, PowerSeries.coeff k (TauCeti.taylorSeries h 0) = 0) →
      ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ ∀ w : ℂ, h w = w ^ m * r w
  | 0, h, hh, _ => ⟨h, hh, fun w ↦ by simp⟩
  | m + 1, h, hh, hzero => by
    have h0 : h 0 = 0 := by simpa [TauCeti.coeff_taylorSeries] using hzero 0 (Nat.zero_lt_succ m)
    have hd_zero : ∀ k < m, PowerSeries.coeff k (TauCeti.taylorSeries (dslope h 0) 0) = 0 :=
      fun k hk ↦ by
        have hc := hzero (k + 1) (Nat.succ_lt_succ hk)
        rw [TauCeti.coeff_taylorSeries, Function.iterate_succ_apply] at hc
        simpa only [TauCeti.coeff_taylorSeries, Function.swap] using hc
    obtain ⟨r, hr_an, hr_eq⟩ :=
      exists_pow_mul_analyticAt_of_coeff_taylorSeries_eq_zero m (hh.dslope 0) hd_zero
    refine ⟨r, hr_an, fun w ↦ ?_⟩
    have hsub := sub_smul_dslope h 0 w; rw [sub_zero, h0, sub_zero, smul_eq_mul] at hsub
    rw [← hsub, hr_eq w, ← mul_assoc, pow_succ']

private theorem taylorSeries_id_zero : TauCeti.taylorSeries (id : ℂ → ℂ) 0 = PowerSeries.X :=
  (TauCeti.taylorSeries_congr (Filter.Eventually.of_forall fun z : ℂ ↦ (sub_zero z).symm)).trans
    (TauCeti.taylorSeries_sub_const (a := (0 : ℂ)))

private theorem analyticAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) : AnalyticAt ℂ (∑ i ∈ s, f i) 0 := by
  classical induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact analyticAt_const
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem taylorSeries_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    TauCeti.taylorSeries (∑ i ∈ s, f i) 0 = ∑ i ∈ s, TauCeti.taylorSeries (f i) 0 := by
  classical induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, show (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) from rfl,
      TauCeti.taylorSeries_const, map_zero]
  | insert j s hj ih =>
    have hsum_an := analyticAt_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      TauCeti.taylorSeries_add (hf j (Finset.mem_insert_self j s)) hsum_an,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem coeff_X_pow_mul_eq_zero_of_lt {k m : ℕ} (hk : k < m) (p : PowerSeries ℂ) :
    PowerSeries.coeff k (PowerSeries.X ^ m * p) = 0 := by
  rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hij
  rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul]

private theorem taylorSeries_comp {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) :
    TauCeti.taylorSeries (f ∘ g) 0 =
      (TauCeti.taylorSeries f 0).subst (TauCeti.taylorSeries g 0) := by
  let F := TauCeti.taylorSeries f 0; let G := TauCeti.taylorSeries g 0
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]; exact hg0
  ext n; rw [PowerSeries.coeff_subst_eq_sum_range F hG0]
  let term : ℕ → ℂ → ℂ := fun k ↦ (fun _ ↦ PowerSeries.coeff k F) * (id : ℂ → ℂ) ^ k
  have hterm_an : ∀ k : ℕ, AnalyticAt ℂ (term k) 0 :=
    fun k ↦ analyticAt_const.mul (analyticAt_id.pow k)
  let P : ℂ → ℂ := ∑ k ∈ Finset.range (n + 1), term k
  have hP_an : AnalyticAt ℂ P 0 := analyticAt_finset_sum _ fun k _ ↦ hterm_an k
  have hP_taylor : TauCeti.taylorSeries P 0 =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff k F) * PowerSeries.X ^ k := by
    rw [taylorSeries_finset_sum _ fun k _ ↦ hterm_an k]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [term]; rw [TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.pow k),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow analyticAt_id, taylorSeries_id_zero]
  have hdiff_zero : ∀ k < n + 1,
      PowerSeries.coeff k (TauCeti.taylorSeries (f - P) 0) = 0 := fun k hk ↦ by
    have hc := congrArg (PowerSeries.coeff k)
      ((TauCeti.taylorSeries_add hP_an (hf.sub hP_an)).symm.trans (by rw [add_sub_cancel]))
    rw [map_add, hP_taylor, map_sum] at hc
    have hsum_k : (∑ j ∈ Finset.range (n + 1),
        (PowerSeries.coeff k) (PowerSeries.C (PowerSeries.coeff j F) * PowerSeries.X ^ j)) =
        PowerSeries.coeff k F := by
      rw [Finset.sum_eq_single k]
      · simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      · intro j _ hjk; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk, mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot
    rw [hsum_k] at hc; linear_combination hc
  obtain ⟨r, hr_an, hr_eq⟩ :=
    exists_pow_mul_analyticAt_of_coeff_taylorSeries_eq_zero (n + 1) (hf.sub hP_an) hdiff_zero
  let H : ℂ → ℂ := ((dslope g 0) ^ (n + 1)) * (r ∘ g)
  have hH_an : AnalyticAt ℂ H 0 := ((hg.dslope 0).pow (n + 1)).mul (hr_an.comp_of_eq hg hg0)
  have hcomp_eq : f ∘ g =
      (∑ k ∈ Finset.range (n + 1), ((fun _ ↦ PowerSeries.coeff k F) * g ^ k)) +
        ((id : ℂ → ℂ) ^ (n + 1) * H) := by
    ext z; have hfg : f (g z) = P (g z) + (g z) ^ (n + 1) * r (g z) := by
      have := hr_eq (g z); dsimp only [Pi.sub_apply] at this; linear_combination this
    have hgz : g z = z * dslope g 0 z := by
      have hs := sub_smul_dslope g 0 z; rwa [sub_zero, hg0, sub_zero, smul_eq_mul, eq_comm] at hs
    simp only [Function.comp_apply, hfg, P, term, Finset.sum_apply, Pi.add_apply, Pi.mul_apply,
      Pi.pow_apply, id_eq, H]; congr 1; rw [hgz, mul_pow, mul_assoc]
  have hsum_comp_an : AnalyticAt ℂ
      (∑ k ∈ Finset.range (n + 1), ((fun _ ↦ PowerSeries.coeff k F) * g ^ k)) 0 :=
    analyticAt_finset_sum _ fun k _ ↦ analyticAt_const.mul (hg.pow k)
  rw [hcomp_eq, TauCeti.taylorSeries_add hsum_comp_an ((analyticAt_id.pow (n + 1)).mul hH_an),
    map_add, TauCeti.taylorSeries_mul (analyticAt_id.pow (n + 1)) hH_an,
    TauCeti.taylorSeries_pow analyticAt_id, taylorSeries_id_zero,
    coeff_X_pow_mul_eq_zero_of_lt (Nat.lt_succ_self n), add_zero,
    taylorSeries_finset_sum _ (fun k _ ↦ analyticAt_const.mul (hg.pow k)), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.taylorSeries_mul analyticAt_const (hg.pow k), TauCeti.taylorSeries_const,
    TauCeti.taylorSeries_pow hg, PowerSeries.coeff_C_mul, smul_eq_mul]

/-- Voiculescu's analytic `S`-transform of a Borel measure `μ` on `ℝ`, defined at `0` by
`(∫ x, x ∂μ)⁻¹` and for `w ≠ 0` by `((1 + w) / w) * psiInvTransform μ w`. -/
noncomputable def sTransform (μ : Measure ℝ) (w : ℂ) : ℂ :=
  if w = 0 then (((∫ x : ℝ, x ∂μ : ℝ) : ℂ))⁻¹ else ((1 + w) / w) * psiInvTransform μ w

/-- Unapplied definitional equation for `sTransform`. -/
theorem sTransform_def (μ : Measure ℝ) :
    sTransform μ = fun w : ℂ ↦ if w = 0 then (((∫ x : ℝ, x ∂μ : ℝ) : ℂ))⁻¹
      else ((1 + w) / w) * psiInvTransform μ w := (rfl)

/-- Pointwise evaluation formula for `sTransform`. -/
theorem sTransform_apply (μ : Measure ℝ) (w : ℂ) :
    sTransform μ w = if w = 0 then (((∫ x : ℝ, x ∂μ : ℝ) : ℂ))⁻¹
      else ((1 + w) / w) * psiInvTransform μ w := (rfl)

/-- Value of `sTransform μ` at `0`: `(∫ x, x ∂μ)⁻¹`. -/
@[simp, grind =]
theorem sTransform_zero (μ : Measure ℝ) :
    sTransform μ 0 = (((∫ x : ℝ, x ∂μ : ℝ) : ℂ))⁻¹ := by simp [sTransform_apply]

/-- Off-origin formula `sTransform μ w = ((1 + w) / w) * psiInvTransform μ w` (`w ≠ 0`). -/
theorem sTransform_of_ne_zero (μ : Measure ℝ) {w : ℂ} (hw : w ≠ 0) :
    sTransform μ w = ((1 + w) / w) * psiInvTransform μ w := by
  rw [sTransform_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hw]

/-- Global identity `w * sTransform μ w = (1 + w) * psiInvTransform μ w` for all `w : ℂ`. -/
theorem mul_sTransform_eq (μ : Measure ℝ) (w : ℂ) :
    w * sTransform μ w = (1 + w) * psiInvTransform μ w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [sTransform_of_ne_zero μ hw]; field_simp [hw]

/-- Inversion formula `psiInvTransform μ w = (w / (1 + w)) * sTransform μ w` for `w ≠ -1`. -/
theorem psiInvTransform_eq_div_mul_sTransform (μ : Measure ℝ) {w : ℂ} (hw : w ≠ -1) :
    psiInvTransform μ w = (w / (1 + w)) * sTransform μ w := by
  have h1w : 1 + w ≠ 0 := fun h ↦ hw (by linear_combination h)
  calc psiInvTransform μ w
      = ((1 + w) * psiInvTransform μ w) / (1 + w) := by field_simp [h1w]
    _ = (w * sTransform μ w) / (1 + w) := by rw [mul_sTransform_eq μ w]
    _ = (w / (1 + w)) * sTransform μ w := by ring

/-- Germ identity `psiInvTransform μ =ᶠ[𝓝 0] fun w ↦ (w / (1 + w)) * sTransform μ w`. -/
theorem psiInvTransform_eventuallyEq_div_mul_sTransform (μ : Measure ℝ) :
    psiInvTransform μ =ᶠ[𝓝 0] fun w : ℂ ↦ (w / (1 + w)) * sTransform μ w := by
  filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -1)] with w hw
  exact psiInvTransform_eq_div_mul_sTransform μ hw

/-- `sTransform μ` agrees everywhere with `(1 + w) * dslope (psiInvTransform μ) 0 w`. -/
theorem sTransform_eq_one_add_mul_dslope {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) (w : ℂ) :
    sTransform μ w = (1 + w) * dslope (psiInvTransform μ) 0 w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [sTransform_zero, add_zero, one_mul, dslope_same, deriv_psiInvTransform_zero hμ hm₁]
  · rw [sTransform_of_ne_zero μ hw, dslope_of_ne _ hw, slope_def_field, psiInvTransform_zero,
      sub_zero, sub_zero]; ring

/-- Voiculescu's analytic `S`-transform `sTransform μ` is complex-analytic at `0`. -/
theorem analyticAt_sTransform {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) : AnalyticAt ℂ (sTransform μ) 0 := by
  rw [funext (sTransform_eq_one_add_mul_dslope hμ hm₁)]
  exact (analyticAt_const.add analyticAt_id).mul ((analyticAt_psiInvTransform hμ hm₁).dslope 0)

/-- **Formal `sSeries` bridge**: the Taylor series of `sTransform μ` at `0` equals
`TauCeti.sSeries ψ a` whenever `a` has positive moments matching `μ`. -/
theorem taylorSeries_sTransform_eq_sSeries {μ : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) {B : Type*} [Monoid B] {ψ : B → ℂ} (hψ : ψ 1 = 1) {a : B}
    (ha_mom : ∀ n : ℕ, 1 ≤ n → ψ (a ^ n) = ∫ x : ℝ, (x : ℂ) ^ n ∂μ) (ha_unit : IsUnit (ψ a)) :
    TauCeti.taylorSeries (sTransform μ) 0 = TauCeti.sSeries ψ a ha_unit := by
  have := hμ.isProbabilityMeasure
  have hmom : TauCeti.momentSeries ψ a = measureMomentSeries μ := by
    ext k; rw [TauCeti.coeff_momentSeries, coeff_measureMomentSeries_eq_integral]
    rcases k with _ | k
    · simp [hψ]
    · exact ha_mom (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  let F := TauCeti.momentSeries ψ a - 1; let G := TauCeti.taylorSeries (psiInvTransform μ) 0
  have hF0 : PowerSeries.constantCoeff F = 0 := by
    simp [F, TauCeti.constantCoeff_momentSeries, hψ]
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries,
      Function.iterate_zero_apply, psiInvTransform_zero]
  have hFG : F.subst G = PowerSeries.X := by
    have hcomp := taylorSeries_comp (analyticAt_psiTransform hμ)
      (analyticAt_psiInvTransform hμ hm₁) (psiInvTransform_zero μ)
    rw [taylorSeries_psiTransform hμ, ← hmom] at hcomp
    exact hcomp.symm.trans
      ((TauCeti.taylorSeries_congr (psiTransform_psiInvTransform hμ hm₁)).trans
        taylorSeries_id_zero)
  have hG_inv : G = F.substInvOfIsUnit
      (TauCeti.isUnit_coeff_one_momentSeries_sub_one ψ a ha_unit) :=
    PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X F hF0 _
      (PowerSeries.HasSubst.of_constantCoeff_zero hG0) hFG
  have hX_mul : PowerSeries.X * TauCeti.taylorSeries (sTransform μ) 0 =
      PowerSeries.X * TauCeti.sSeries ψ a ha_unit := by
    have ht := congrArg (fun f ↦ TauCeti.taylorSeries f 0)
      (funext (mul_sTransform_eq μ) :
        ((id : ℂ → ℂ) * sTransform μ) = (((fun _ : ℂ ↦ (1 : ℂ)) + id) * psiInvTransform μ))
    rw [TauCeti.taylorSeries_mul analyticAt_id (analyticAt_sTransform hμ hm₁),
      taylorSeries_id_zero, TauCeti.taylorSeries_mul (analyticAt_const.add analyticAt_id)
        (analyticAt_psiInvTransform hμ hm₁),
      TauCeti.taylorSeries_add analyticAt_const analyticAt_id, TauCeti.taylorSeries_const,
      map_one, taylorSeries_id_zero,
      show TauCeti.taylorSeries (psiInvTransform μ) 0 = G from rfl, hG_inv,
      ← TauCeti.X_mul_sSeries ψ a ha_unit] at ht
    exact ht
  ext n
  simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hX_mul

private theorem isUnit_coeff_one_freeCumulantSeries_measure {μ : Measure ℝ}
    (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) :
    IsUnit (PowerSeries.coeff 1 ((measureMomentSeries μ).boxedConvolution ncMobiusSeries)) := by
  rw [PowerSeries.coeff_one_boxedConvolution, coeff_measureMomentSeries, coeff_one_ncMobiusSeries]
  simp only [pow_one, mul_one]; exact (ofReal_ne_zero.mpr hm₁).isUnit

private theorem taylorSeries_sTransform_eq_boxedSSeries {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) :
    TauCeti.taylorSeries (sTransform μ) 0 =
      ((measureMomentSeries μ).boxedConvolution ncMobiusSeries).boxedSSeries
        (isUnit_coeff_one_freeCumulantSeries_measure hm₁) := by
  have := hμ.isProbabilityMeasure
  let ψ : Multiplicative ℕ → ℂ := fun m ↦ ∫ x : ℝ, (x : ℂ) ^ m.toAdd ∂μ
  let a : Multiplicative ℕ := Multiplicative.ofAdd 1
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  have ha_mom : ∀ n : ℕ, 1 ≤ n → ψ (a ^ n) = ∫ x : ℝ, (x : ℂ) ^ n ∂μ := fun n _ ↦ by
    simp [ψ, a, ← ofAdd_nsmul]
  have ha_unit : IsUnit (ψ a) := by
    rw [show ψ a = ((∫ x : ℝ, x ∂μ : ℝ) : ℂ) by
      simpa [ψ, a] using (coeff_measureMomentSeries_eq_integral μ 1).symm]
    exact (ofReal_ne_zero.mpr hm₁).isUnit
  have hmom : TauCeti.momentSeries ψ a = measureMomentSeries μ := by
    ext k; rw [TauCeti.coeff_momentSeries, coeff_measureMomentSeries_eq_integral]
    simp [ψ, a, ← ofAdd_nsmul]
  have hcum : TauCeti.freeCumulantSeries ψ a =
      (measureMomentSeries μ).boxedConvolution ncMobiusSeries := by
    rw [← TauCeti.boxedConvolution_momentSeries_mobius a hψ1, hmom]; rfl
  rw [taylorSeries_sTransform_eq_sSeries hμ hm₁ hψ1 ha_mom ha_unit,
    TauCeti.sSeries_eq_boxedSSeries_freeCumulantSeries a hψ1 ha_unit]
  congr! 1

/-- **Multiplicativity of Voiculescu's analytic `S`-transform**:
`sTransform (freeMultConv μ ν) =ᶠ[𝓝 0] fun z ↦ sTransform μ z * sTransform ν z`. -/
theorem sTransform_freeMultConv {μ ν : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hν : IsCompactNonnegProbMeasure ν)
    (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) (hn₁ : ∫ x : ℝ, x ∂ν ≠ 0) :
    sTransform (freeMultConv μ ν) =ᶠ[𝓝 0] fun z : ℂ ↦ sTransform μ z * sTransform ν z := by
  have := hμ.isProbabilityMeasure; have := hν.isProbabilityMeasure
  have hconv := isCompactNonnegProbMeasure_freeMultConv hμ hν
  have hmn₁ : ∫ x : ℝ, x ∂(freeMultConv μ ν) ≠ 0 := by
    rw [integral_id_freeMultConv hμ hν]; exact mul_ne_zero hm₁ hn₁
  refine eventuallyEq_of_taylorSeries_eq (analyticAt_sTransform hconv hmn₁)
    ((analyticAt_sTransform hμ hm₁).mul (analyticAt_sTransform hν hn₁)) ?_
  change TauCeti.taylorSeries (sTransform (freeMultConv μ ν)) 0 =
    TauCeti.taylorSeries (sTransform μ * sTransform ν) 0
  have hcum_mul : (measureMomentSeries (freeMultConv μ ν)).boxedConvolution ncMobiusSeries =
      ((measureMomentSeries μ).boxedConvolution ncMobiusSeries).boxedConvolution
        ((measureMomentSeries ν).boxedConvolution ncMobiusSeries) := by
    rw [measureMomentSeries_freeMultConv hμ hν]; exact PowerSeries.boxedConvolution_assoc _ _ _
  have hc_μ : PowerSeries.constantCoeff
      ((measureMomentSeries μ).boxedConvolution ncMobiusSeries) = 1 := by
    rw [PowerSeries.constantCoeff_boxedConvolution, constantCoeff_measureMomentSeries μ,
      constantCoeff_ncMobiusSeries, mul_one]
  have hc_ν : PowerSeries.constantCoeff
      ((measureMomentSeries ν).boxedConvolution ncMobiusSeries) = 1 := by
    rw [PowerSeries.constantCoeff_boxedConvolution, constantCoeff_measureMomentSeries ν,
      constantCoeff_ncMobiusSeries, mul_one]
  rw [TauCeti.taylorSeries_mul (analyticAt_sTransform hμ hm₁) (analyticAt_sTransform hν hn₁),
    taylorSeries_sTransform_eq_boxedSSeries hμ hm₁,
    taylorSeries_sTransform_eq_boxedSSeries hν hn₁,
    taylorSeries_sTransform_eq_boxedSSeries hconv hmn₁,
    ← PowerSeries.boxedSSeries_boxedConvolution hc_μ hc_ν
      (isUnit_coeff_one_freeCumulantSeries_measure hm₁)
      (isUnit_coeff_one_freeCumulantSeries_measure hn₁)]
  congr! 1

/-- **Functional characterization of `sTransform μ` near `0`**: for `S : ℂ → ℂ` continuous at
`0`, `sTransform μ =ᶠ[𝓝 0] S` iff `psiTransform μ ((w / (1 + w)) * S w) = w` near `0`. -/
theorem sTransform_eventuallyEq_iff_psiTransform_comp {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) {S : ℂ → ℂ}
    (hS : ContinuousAt S 0) :
    sTransform μ =ᶠ[𝓝 0] S ↔ ∀ᶠ w in 𝓝 (0 : ℂ), psiTransform μ ((w / (1 + w)) * S w) = w := by
  refine ⟨fun hEq ↦ ?_, fun hcomp ↦ ?_⟩
  · filter_upwards [hEq, psiInvTransform_eventuallyEq_div_mul_sTransform μ,
      psiTransform_psiInvTransform hμ hm₁] with w hw hinv hpsi
    rw [← hw, ← hinv, hpsi]
  · let g : ℂ → ℂ := fun w ↦ (w / (1 + w)) * S w
    have hg_cont : ContinuousAt g 0 :=
      (continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)).mul hS
    have hinv_eq := psiInvTransform_eventuallyEq_of_psiTransform_comp hμ hm₁ hg_cont (by simp [g])
      hcomp
    have hpunct : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → sTransform μ w = S w := by
      filter_upwards [hinv_eq, isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -1)] with w hw hne1 hw0
      have h1w : 1 + w ≠ 0 := fun h ↦ hne1 (by linear_combination h)
      rw [sTransform_of_ne_zero μ hw0, hw]; dsimp only [g]; field_simp [hw0, h1w]
    have h0_eq : sTransform μ 0 = S 0 := by
      have ht1 : Tendsto (sTransform μ) (𝓝[≠] 0) (𝓝 (sTransform μ 0)) :=
        (analyticAt_sTransform hμ hm₁).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto S (𝓝[≠] 0) (𝓝 (S 0)) := hS.tendsto.mono_left nhdsWithin_le_nhds
      have hev : sTransform μ =ᶠ[𝓝[≠] 0] S := by
        filter_upwards [nhdsWithin_le_nhds hpunct, self_mem_nhdsWithin] with w hw hw0
        exact hw hw0
      exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
    filter_upwards [hpunct] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact h0_eq
    · exact hw hw0

/-- `S`-transform of `Measure.dirac c` (`c > 0`): constant `c⁻¹` on a neighborhood of `0`. -/
theorem sTransform_dirac {c : ℝ} (hc : 0 < c) :
    sTransform (Measure.dirac c) =ᶠ[𝓝 0] fun _ : ℂ ↦ ((c : ℂ))⁻¹ := by
  rw [sTransform_eventuallyEq_iff_psiTransform_comp (isCompactNonnegProbMeasure_dirac hc.le)
    (by simpa using hc.ne') continuousAt_const]
  filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -1)] with w hw
  have h1w : 1 + w ≠ 0 := fun h ↦ hw (by linear_combination h)
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  rw [psiTransform_apply, integral_dirac]
  have hden : 1 - (c : ℂ) * (w / (1 + w) * ((c : ℂ))⁻¹) ≠ 0 := by
    have hEq : 1 - (c : ℂ) * (w / (1 + w) * ((c : ℂ))⁻¹) = 1 / (1 + w) := by
      field_simp [hc0, h1w]; ring
    rw [hEq]; exact one_div_ne_zero h1w
  field_simp [hc0, h1w, hden]; ring

/-- `S`-transform of `Measure.dirac 1`: constant `1` on a neighborhood of `0`. -/
theorem sTransform_dirac_one : sTransform (Measure.dirac 1) =ᶠ[𝓝 0] fun _ : ℂ ↦ 1 := by
  simpa using sTransform_dirac zero_lt_one

/-- Power law `sTransform (freeMultConvPow μ n) =ᶠ[𝓝 0] fun z ↦ sTransform μ z ^ n`. -/
theorem sTransform_freeMultConvPow {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0) (n : ℕ) :
    sTransform (freeMultConvPow μ n) =ᶠ[𝓝 0] fun z : ℂ ↦ sTransform μ z ^ n := by
  induction n with
  | zero => simpa only [freeMultConvPow_zero, pow_zero] using sTransform_dirac_one
  | succ n ih =>
    have hn_m1 : ∫ x : ℝ, x ∂(freeMultConvPow μ n) ≠ 0 := by
      rw [integral_id_freeMultConvPow hμ n]; exact pow_ne_zero n hm₁
    filter_upwards [sTransform_freeMultConv (isCompactNonnegProbMeasure_freeMultConvPow hμ n) hμ
      hn_m1 hm₁, ih] with z hmul hpow
    rw [freeMultConvPow_succ, hmul, hpow, pow_succ]

/-- **Uniqueness of compactly supported nonnegative probability measures from `sTransform`**:
if `sTransform μ =ᶠ[𝓝 0] sTransform ν` and `∫ x, x ∂μ ≠ 0`, then `μ = ν`. -/
theorem eq_of_sTransform_eventuallyEq {μ ν : Measure ℝ} (hμ : IsCompactNonnegProbMeasure μ)
    (hν : IsCompactNonnegProbMeasure ν) (hm₁ : ∫ x : ℝ, x ∂μ ≠ 0)
    (hS : sTransform μ =ᶠ[𝓝 0] sTransform ν) : μ = ν := by
  have h0 : sTransform μ 0 = sTransform ν 0 := hS.self_of_nhds
  have hn₁ : ∫ x : ℝ, x ∂ν ≠ 0 := fun hn0 ↦ by
    rw [sTransform_zero, sTransform_zero, hn0, ofReal_zero, inv_zero] at h0
    exact inv_ne_zero (ofReal_ne_zero.mpr hm₁) h0
  have hinv : psiInvTransform μ =ᶠ[𝓝 0] psiInvTransform ν := by
    filter_upwards [psiInvTransform_eventuallyEq_div_mul_sTransform μ,
      psiInvTransform_eventuallyEq_div_mul_sTransform ν, hS] with w h1 h2 h3
    rw [h1, h3, ← h2]
  have htend_ν : Tendsto (psiTransform ν) (𝓝 0) (𝓝 0) := by
    simpa only [psiTransform_zero] using (analyticAt_psiTransform hν).continuousAt.tendsto
  have hleft_ν : ∀ᶠ z in 𝓝 (0 : ℂ), psiInvTransform μ (psiTransform ν z) = z := by
    filter_upwards [htend_ν.eventually hinv, psiInvTransform_psiTransform hν hn₁] with z h1 h2
    rw [h1, h2]
  have hpsi_eq : psiTransform μ =ᶠ[𝓝 0] psiTransform ν := by
    filter_upwards [hleft_ν, htend_ν.eventually (psiTransform_psiInvTransform hμ hm₁)] with z
      h1 h2
    exact (congrArg (psiTransform μ) h1.symm).trans h2
  have hmom_sub : measureMomentSeries μ - 1 = measureMomentSeries ν - 1 := by
    rw [← taylorSeries_psiTransform hμ, ← taylorSeries_psiTransform hν]
    exact TauCeti.taylorSeries_congr hpsi_eq
  exact eq_of_measureMomentSeries_eq hμ hν (sub_left_inj.mp hmom_sub)

/-! ### Explicit S-transform of Bernoulli projection laws -/

/-- Bernoulli projection probability measure `(1 - p) δ_0 + p δ_1` for `p ∈ [0, 1]`. -/
noncomputable def bernoulliProjMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

/-- Unapplied definitional equation for `bernoulliProjMeasure`. -/
theorem bernoulliProjMeasure_def (p : ℝ) :
    bernoulliProjMeasure p =
      ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1 := (rfl)

/-- For `p ∈ [0, 1]`, `bernoulliProjMeasure p` is a compactly supported probability measure. -/
theorem isCompactNonnegProbMeasure_bernoulliProjMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsCompactNonnegProbMeasure (bernoulliProjMeasure p) ∧
      (bernoulliProjMeasure p).support ⊆ Icc 0 1 := by
  have huniv : bernoulliProjMeasure p univ = 1 := by
    rw [bernoulliProjMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one, smul_eq_mul, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0,
      sub_add_cancel, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure (bernoulliProjMeasure p) := ⟨huniv⟩
  have h0 : (0 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ := by simp
  have h1 : (1 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ := by simp
  exact isCompactNonnegProbMeasure_of_compl_Icc_eq_zero (by
    simp [bernoulliProjMeasure_def,
      Measure.dirac_apply' _ isClosed_Icc.isOpen_compl.measurableSet, h0, h1])

/-- First moment of `bernoulliProjMeasure p` (`p ≥ 0`): `∫ x, x ∂(bernoulliProjMeasure p) = p`. -/
@[simp, grind =]
theorem integral_id_bernoulliProjMeasure {p : ℝ} (hp0 : 0 ≤ p) :
    (∫ x : ℝ, x ∂(bernoulliProjMeasure p)) = p := by
  rw [bernoulliProjMeasure_def, integral_add_measure
    ((integrable_dirac (f := fun x : ℝ ↦ x) (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (f := fun x : ℝ ↦ x) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hp0]

/-- **Explicit `S`-transform of Bernoulli projection laws**: for `p ∈ (0, 1]`,
`sTransform (bernoulliProjMeasure p) =ᶠ[𝓝 0] fun w ↦ (1 + w) / (p + w)`. -/
theorem sTransform_bernoulliProjMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    sTransform (bernoulliProjMeasure p) =ᶠ[𝓝 0] fun w : ℂ ↦ (1 + w) / ((p : ℂ) + w) := by
  have hcnp := (isCompactNonnegProbMeasure_bernoulliProjMeasure hp0.le hp1).1
  have hm₁ : ∫ x : ℝ, x ∂(bernoulliProjMeasure p) ≠ 0 := by
    rw [integral_id_bernoulliProjMeasure hp0.le]; exact hp0.ne'
  have hpC : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'
  have hS_cont : ContinuousAt (fun w : ℂ ↦ (1 + w) / ((p : ℂ) + w)) 0 :=
    (continuousAt_const.add continuousAt_id).div (continuousAt_const.add continuousAt_id)
      (by simpa using hpC)
  rw [sTransform_eventuallyEq_iff_psiTransform_comp hcnp hm₁ hS_cont]
  filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -1),
    isOpen_ne.mem_nhds (show (0 : ℂ) ≠ -(p : ℂ) by simpa using hpC)] with w hw1 hwp
  have h1w : 1 + w ≠ 0 := fun h ↦ hw1 (by linear_combination h)
  have hpw : (p : ℂ) + w ≠ 0 := fun h ↦ hwp (by linear_combination h)
  set z : ℂ := w / (1 + w) * ((1 + w) / ((p : ℂ) + w))
  have hz_eq : z = w / ((p : ℂ) + w) := by dsimp only [z]; field_simp [h1w, hpw]
  have h1z : 1 - z ≠ 0 := by
    rw [hz_eq, show 1 - w / ((p : ℂ) + w) = (p : ℂ) / ((p : ℂ) + w) by field_simp [hpw]; ring]
    exact div_ne_zero hpC hpw
  rw [psiTransform_apply, bernoulliProjMeasure_def, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ofReal_zero, zero_mul, zero_div, smul_zero, zero_add, ofReal_one, one_mul,
    ENNReal.toReal_ofReal hp0.le, Complex.real_smul]
  rw [hz_eq]; field_simp [hpC, hpw, h1z]; ring

/-- Non-constancy witness for `bernoulliProjMeasure (1 / 2)`: its `S`-transform equals `2` at `0`
and has nonzero derivative `-2` at `0`. -/
theorem deriv_sTransform_bernoulliProjMeasure_half :
    sTransform (bernoulliProjMeasure (1 / 2)) 0 = 2 ∧
      deriv (sTransform (bernoulliProjMeasure (1 / 2))) 0 = -2 := by
  refine ⟨by rw [sTransform_zero, integral_id_bernoulliProjMeasure (by norm_num)]; push_cast
             norm_num, ?_⟩
  rw [(sTransform_bernoulliProjMeasure (p := 1 / 2) (by norm_num) (by norm_num)).deriv_eq]
  have h1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + w) 1 0 := (hasDerivAt_id 0).const_add 1
  have h2 : HasDerivAt (fun w : ℂ ↦ ((1 / 2 : ℝ) : ℂ) + w) 1 0 :=
    (hasDerivAt_id 0).const_add (((1 / 2 : ℝ) : ℂ))
  have hd : HasDerivAt (fun w : ℂ ↦ (1 + w) / (((1 / 2 : ℝ) : ℂ) + w)) (-2) 0 := by
    convert h1.div h2 (by norm_num) using 1; norm_num
  exact hd.deriv

end ProbabilityTheory
