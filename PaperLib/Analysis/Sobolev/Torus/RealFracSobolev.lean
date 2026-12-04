module

public import PaperLib.Analysis.TorusSobolev.RealFractional

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Monomial

/-!
# Frequency-Weight Comparison, Complex-Fourier API, and Orthogonal Splitting on `RealFracSobolev`

This module extends `PaperLib.Analysis.TorusSobolev.RealFractional` on
`UnitAddTorus ι = (ℝ / ℤ)^ι` with:

1. The $\ell^1$ frequency weight `UnitAddTorus.maxBracket` and its two-sided equivalence with
   `Real.sqrt (torusBracketSq k)`.
2. Hermitian Fourier symmetry `UnitAddTorus.IsRealFourierCoeff`, the closed real submodule
   `UnitAddTorus.realFracSobolevSubmodule`, the isometric equivalence
   `RealFracSobolev.toSubmoduleEquiv`, complex-coefficient Parseval/Plancherel identities
   `hasSum_inner_mFourierCoeff` and `hasSum_norm_sq_mFourierCoeff`, and the coefficient API
   `RealFracSobolev.mFourierCoeff`, `mFourierCoeffCLM`, and `ofCoefficients`.
3. The closed zero-mean phase space `zeroMeanSubmodule` and the orthogonal tangential/normal
   splitting `tangentialSubmodule`, `normalSubmodule`, `tangentialProjL`, and `normalProjL` for
   negation-invariant finite frequency sets.
4. Concrete positive and negative witnesses on `UnitAddTorus (Fin 2)` and `UnitAddTorus ι`.

## Main declarations

* `UnitAddTorus.maxBracket`, `UnitAddTorus.sqrt_torusBracketSq_le_mul_maxBracket`,
  `UnitAddTorus.maxBracket_le_mul_sqrt_torusBracketSq`,
  `UnitAddTorus.maxBracket_le_one_add_card_mul_norm`.
* `UnitAddTorus.IsRealFourierCoeff`, `UnitAddTorus.isRealFourierCoeff_iff_ae_im_eq_zero`,
  `UnitAddTorus.realFracSobolevSubmodule`, `UnitAddTorus.isClosed_realFracSobolevSubmodule`,
  `UnitAddTorus.RealFracSobolev.toSubmoduleEquiv`,
  `UnitAddTorus.RealFracSobolev.mFourierCoeff`, `UnitAddTorus.RealFracSobolev.ofCoefficients`,
  `UnitAddTorus.RealFracSobolev.norm_toContinuousMapCLM_le`.
* `UnitAddTorus.RealFracSobolev.zeroMeanSubmodule`,
  `UnitAddTorus.RealFracSobolev.tangentialSubmodule`,
  `UnitAddTorus.RealFracSobolev.normalSubmodule`,
  `UnitAddTorus.RealFracSobolev.tangentialProjL`, `UnitAddTorus.RealFracSobolev.normalProjL`,
  `UnitAddTorus.RealFracSobolev.inner_tangential_normal_eq_zero`,
  `UnitAddTorus.RealFracSobolev.norm_sq_eq_add`.
* `UnitAddTorus.RealFracSobolev.cosMode`, `UnitAddTorus.RealFracSobolev.exists_nonzero_finTwo`,
  `UnitAddTorus.imag_const_notMem_realFracSobolevSubmodule`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise Real

namespace UnitAddTorus

/-! ### 1. Frequency Weight `maxBracket` and Comparison with `torusBracketSq` -/

section MaxBracket

variable {ι : Type*} [Fintype ι]

/-- **$\ell^1$ frequency weight** `max 1 (∑ i : ι, |(k i : ℝ)|)` on `ι → ℤ`. -/
def maxBracket (k : ι → ℤ) : ℝ := max 1 (∑ i : ι, |(k i : ℝ)|)

/-- Definitional unfolding of `maxBracket`. -/
theorem maxBracket_def :
    (maxBracket : (ι → ℤ) → ℝ) = fun k ↦ max 1 (∑ i : ι, |(k i : ℝ)|) := by rfl

/-- Evaluation formula for `maxBracket`. -/
@[simp, grind =]
theorem maxBracket_apply (k : ι → ℤ) :
    maxBracket k = max 1 (∑ i : ι, |(k i : ℝ)|) := by rfl

/-- At zero frequency, `maxBracket 0 = 1`. -/
theorem maxBracket_zero : maxBracket (0 : ι → ℤ) = 1 := by simp [maxBracket_apply]

/-- `maxBracket` is even in `k`. -/
theorem maxBracket_neg (k : ι → ℤ) : maxBracket (-k) = maxBracket k := by simp [maxBracket_apply]

/-- Lower bound `1 ≤ maxBracket k`. -/
theorem one_le_maxBracket (k : ι → ℤ) : 1 ≤ maxBracket k := le_max_left _ _

/-- Strict positivity `0 < maxBracket k`. -/
theorem maxBracket_pos (k : ι → ℤ) : 0 < maxBracket k :=
  lt_of_lt_of_le zero_lt_one (one_le_maxBracket k)

/-- Sum of coordinate moduli is bounded by `maxBracket k`. -/
theorem sum_abs_le_maxBracket (k : ι → ℤ) : ∑ i : ι, |(k i : ℝ)| ≤ maxBracket k :=
  le_max_right _ _

private theorem sum_sq_le_sq_sum_abs (k : ι → ℤ) :
    ∑ i : ι, (k i : ℝ) ^ 2 ≤ (∑ i : ι, |(k i : ℝ)|) ^ 2 := by
  have hterm (i : ι) : (k i : ℝ) ^ 2 = |(k i : ℝ)| ^ 2 := (sq_abs _).symm
  simp_rw [hterm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)

/-- Upper bound `√(torusBracketSq k) ≤ √2 * maxBracket k`. -/
theorem sqrt_torusBracketSq_le_mul_maxBracket (k : ι → ℤ) :
    Real.sqrt (torusBracketSq k) ≤ Real.sqrt 2 * maxBracket k := by
  have h1 : (1 : ℝ) ≤ maxBracket k ^ 2 := one_le_pow₀ (one_le_maxBracket k)
  have h2 : ∑ i : ι, (k i : ℝ) ^ 2 ≤ maxBracket k ^ 2 :=
    (sum_sq_le_sq_sum_abs k).trans (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sum_abs_le_maxBracket k) 2)
  have hsq : torusBracketSq k ≤ 2 * maxBracket k ^ 2 := by rw [torusBracketSq_apply]; linarith
  calc Real.sqrt (torusBracketSq k) ≤ Real.sqrt (2 * maxBracket k ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * maxBracket k := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (maxBracket_pos k).le]

/-- Upper comparison `maxBracket k ≤ √(card ι + 1) * √(torusBracketSq k)`. -/
theorem maxBracket_le_mul_sqrt_torusBracketSq (k : ι → ℤ) :
    maxBracket k ≤ Real.sqrt ((Fintype.card ι : ℝ) + 1) * Real.sqrt (torusBracketSq k) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by
    linarith [show (0 : ℝ) ≤ Fintype.card ι from Nat.cast_nonneg _]
  have hleft : (1 : ℝ) ≤ Real.sqrt ((Fintype.card ι : ℝ) + 1) * Real.sqrt (torusBracketSq k) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 hcard)
      (Real.one_le_sqrt.2 (one_le_torusBracketSq k))
  have hcs : (∑ i : ι, |(k i : ℝ)|) ^ 2 ≤ ((Fintype.card ι : ℝ) + 1) * torusBracketSq k := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun i ↦ |(k i : ℝ)|)
    simp only [Finset.card_univ, sq_abs] at h1
    have hle : ∑ i : ι, (k i : ℝ) ^ 2 ≤ torusBracketSq k := by
      rw [torusBracketSq_apply]; exact le_add_of_nonneg_left zero_le_one
    calc (∑ i : ι, |(k i : ℝ)|) ^ 2 ≤ (Fintype.card ι : ℝ) * torusBracketSq k :=
          h1.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
      _ ≤ ((Fintype.card ι : ℝ) + 1) * torusBracketSq k :=
          mul_le_mul_of_nonneg_right (by linarith) (torusBracketSq_pos k).le
  refine max_le hleft ?_
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le hcs

/-- Upper bound `maxBracket k ≤ 1 + card ι * ‖k‖`. -/
theorem maxBracket_le_one_add_card_mul_norm (k : ι → ℤ) :
    maxBracket k ≤ 1 + (Fintype.card ι : ℝ) * ‖k‖ := by
  have hsum : ∑ i : ι, |(k i : ℝ)| ≤ (Fintype.card ι : ℝ) * ‖k‖ := by
    calc ∑ i : ι, |(k i : ℝ)| ≤ ∑ _i : ι, ‖k‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa [Int.norm_eq_abs] using norm_le_pi_norm k i
      _ = (Fintype.card ι : ℝ) * ‖k‖ := by simp
  exact max_le (le_add_of_nonneg_right (by positivity))
    (hsum.trans (le_add_of_nonneg_left zero_le_one))

end MaxBracket

/-! ### 2. Real-Valued Fractional Sobolev Space `RealFracSobolev` -/

section RealSymmetry

variable {ι : Type*} [Fintype ι]

/-- **Hermitian Fourier symmetry predicate** characterizing real-valued elements of
`FracSobolev ι s`: `mFourierCoeff u.val (-k) = star (mFourierCoeff u.val k)`. -/
def IsRealFourierCoeff {s : ℝ} (u : FracSobolev ι s) : Prop :=
  ∀ k : ι → ℤ, mFourierCoeff u.val (-k) = star (mFourierCoeff u.val k)

/-- Definitional unfolding of `IsRealFourierCoeff`. -/
theorem isRealFourierCoeff_def {s : ℝ} (u : FracSobolev ι s) :
    IsRealFourierCoeff u ↔
      ∀ k : ι → ℤ, mFourierCoeff u.val (-k) = star (mFourierCoeff u.val k) := by rfl

/-- Characterization of `IsRealFourierCoeff`. -/
@[simp, grind =]
theorem isRealFourierCoeff_iff {s : ℝ} (u : FracSobolev ι s) :
    IsRealFourierCoeff u ↔
      ∀ k : ι → ℤ, mFourierCoeff u.val (-k) = star (mFourierCoeff u.val k) := by rfl

private theorem mFourierCoeff_lp_zero (k : ι → ℤ) :
    mFourierCoeff (0 : Lp ℂ 2 (volume : Measure (UnitAddTorus ι))) k = 0 := by
  have h := (FracSobolev.mFourierCoeffCLM (d := ι) (s := 0) k).map_zero
  simpa only [FracSobolev.mFourierCoeffCLM_apply, FracSobolev.val_zero] using h

private theorem mFourierCoeff_lp_add (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)))
    (k : ι → ℤ) : mFourierCoeff (f + g) k = mFourierCoeff f k + mFourierCoeff g k := by
  have hc := (FracSobolev.mFourierCoeffCLM (d := ι) (s := 0) k).map_add
    ⟨f, memFracSobolev_zero_order f⟩ ⟨g, memFracSobolev_zero_order g⟩
  simpa only [FracSobolev.mFourierCoeffCLM_apply, FracSobolev.val_add] using hc

private theorem mFourierCoeff_lp_smul (c : ℂ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)))
    (k : ι → ℤ) : mFourierCoeff (c • f) k = c * mFourierCoeff f k := by
  have hc := (FracSobolev.mFourierCoeffCLM (d := ι) (s := 0) k).map_smul c
    ⟨f, memFracSobolev_zero_order f⟩
  simpa only [FracSobolev.mFourierCoeffCLM_apply, FracSobolev.val_smul, smul_eq_mul] using hc

private theorem mFourierCoeff_lp_congr_ae {f g : UnitAddTorus ι → ℂ} (h : f =ᵐ[volume] g)
    (k : ι → ℤ) : mFourierCoeff f k = mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- The zero element satisfies `IsRealFourierCoeff`. -/
theorem isRealFourierCoeff_zero (s : ℝ) : IsRealFourierCoeff (0 : FracSobolev ι s) := fun k ↦ by
  rw [FracSobolev.val_zero, mFourierCoeff_lp_zero, mFourierCoeff_lp_zero, star_zero]

/-- `IsRealFourierCoeff` is closed under addition. -/
theorem IsRealFourierCoeff.add {s : ℝ} {u v : FracSobolev ι s}
    (hu : IsRealFourierCoeff u) (hv : IsRealFourierCoeff v) : IsRealFourierCoeff (u + v) :=
  fun k ↦ by
    rw [FracSobolev.val_add, mFourierCoeff_lp_add, mFourierCoeff_lp_add, hu k, hv k, star_add]

/-- `IsRealFourierCoeff` is closed under negation. -/
theorem IsRealFourierCoeff.neg {s : ℝ} {u : FracSobolev ι s} (hu : IsRealFourierCoeff u) :
    IsRealFourierCoeff (-u) := fun k ↦ by
  have hneg : (-u).val = (-1 : ℂ) • u.val := by rw [← neg_one_smul ℂ u, FracSobolev.val_smul]
  rw [hneg, mFourierCoeff_lp_smul, mFourierCoeff_lp_smul, hu k, star_mul,
    show star (-1 : ℂ) = (-1 : ℂ) by simp, mul_comm]

/-- `IsRealFourierCoeff` is closed under subtraction. -/
theorem IsRealFourierCoeff.sub {s : ℝ} {u v : FracSobolev ι s}
    (hu : IsRealFourierCoeff u) (hv : IsRealFourierCoeff v) : IsRealFourierCoeff (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- `IsRealFourierCoeff` is closed under real scalar multiplication. -/
theorem IsRealFourierCoeff.smul_real {s : ℝ} (r : ℝ) {u : FracSobolev ι s}
    (hu : IsRealFourierCoeff u) : IsRealFourierCoeff (r • u) := fun k ↦ by
  have hsmul : (r • u).val = (r : ℂ) • u.val := by
    rw [← Complex.coe_smul r u, FracSobolev.val_smul]
  rw [hsmul, mFourierCoeff_lp_smul, mFourierCoeff_lp_smul, hu k, star_mul, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

/-- `IsRealFourierCoeff` is preserved by `FracSobolev.toLower`. -/
theorem IsRealFourierCoeff.toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {u : FracSobolev ι s₂}
    (hu : IsRealFourierCoeff u) : IsRealFourierCoeff (FracSobolev.toLower h u) := fun k ↦ by
  rw [FracSobolev.val_toLower]; exact hu k

/-- `IsRealFourierCoeff u` holds iff `u.val` has zero imaginary part almost everywhere. -/
theorem isRealFourierCoeff_iff_ae_im_eq_zero {s : ℝ} (u : FracSobolev ι s) :
    IsRealFourierCoeff u ↔ ∀ᵐ z, (u.val z).im = 0 := by
  let uConj : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) :=
    (Complex.conjCLE.toContinuousLinearMap).compLpL 2 volume u.val
  have hconj_ae : (uConj : UnitAddTorus ι → ℂ) =ᵐ[volume] fun z ↦ conj (u.val z) :=
    (Complex.conjCLE.toContinuousLinearMap).coeFn_compLpL u.val
  have hcoeff (k : ι → ℤ) : mFourierCoeff uConj k = conj (mFourierCoeff u.val (-k)) := by
    rw [mFourierCoeff_lp_congr_ae hconj_ae k,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hfun : (fun z : UnitAddTorus ι ↦ mFourier (-k) z • conj (u.val z)) =
        fun z ↦ Complex.conjCLE.toContinuousLinearMap (mFourier (- -k) z • u.val z) :=
      funext fun z ↦ by
        simp only [neg_neg, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
          Complex.conjCLE_apply, map_mul, ← mFourier_neg]
    have hint : Integrable (fun z ↦ mFourier (- -k) z • u.val z) volume := by
      have hb : Integrable (fun z : UnitAddTorus ι ↦ mFourier k z • u.val z) volume :=
        ((Lp.memLp u.val).integrable one_le_two).bdd_smul 1
          (mFourier k).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z ↦ (norm_mFourier_apply k z).le)
      simpa only [neg_neg] using hb
    rw [hfun, Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
    rfl
  constructor
  · intro hu
    have heq : u.val = uConj := eq_of_mFourierCoeff_eq fun k ↦ by
      rw [hcoeff k, show mFourierCoeff u.val (-k) = star (mFourierCoeff u.val k) from hu k,
        Complex.star_def, starRingEnd_self_apply]
    filter_upwards [show (u.val : UnitAddTorus ι → ℂ) =ᵐ[volume] uConj by rw [heq],
      hconj_ae] with z hzu hzc
    have him := congrArg Complex.im (hzu.trans hzc)
    simp only [Complex.conj_im] at him; linarith
  · intro him k
    have heq : u.val = uConj := Lp.ext <| by
      filter_upwards [him, hconj_ae] with z hz hzc
      rw [hzc]; exact Complex.ext rfl (by simp [hz])
    have hk := congrArg (fun f : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) ↦
      mFourierCoeff f (-k)) heq
    rwa [hcoeff (-k), neg_neg] at hk

end RealSymmetry

/-- **Real-valued fractional Sobolev submodule** of `FracSobolev ι s`. -/
def realFracSobolevSubmodule (ι : Type*) [Fintype ι] (s : ℝ) :
    Submodule ℝ (FracSobolev ι s) where
  carrier := {u | IsRealFourierCoeff u}
  zero_mem' := isRealFourierCoeff_zero s
  add_mem' := fun hu hv ↦ hu.add hv
  smul_mem' := fun r _ hu ↦ hu.smul_real r

/-- Definitional unfolding of `realFracSobolevSubmodule`. -/
theorem realFracSobolevSubmodule_def (ι : Type*) [Fintype ι] (s : ℝ) :
    (realFracSobolevSubmodule ι s : Set (FracSobolev ι s)) = {u | IsRealFourierCoeff u} := by rfl

/-- Membership characterization for `realFracSobolevSubmodule`. -/
@[simp, grind =]
theorem mem_realFracSobolevSubmodule_iff {ι : Type*} [Fintype ι] {s : ℝ}
    (u : FracSobolev ι s) :
    u ∈ realFracSobolevSubmodule ι s ↔ IsRealFourierCoeff u := by rfl

/-- `realFracSobolevSubmodule ι s` is closed in `FracSobolev ι s` for every `s : ℝ`. -/
theorem isClosed_realFracSobolevSubmodule (ι : Type*) [Fintype ι] (s : ℝ) :
    IsClosed (realFracSobolevSubmodule ι s : Set (FracSobolev ι s)) := by
  have heq : (realFracSobolevSubmodule ι s : Set (FracSobolev ι s)) =
      ⋂ k : ι → ℤ, {u : FracSobolev ι s |
        FracSobolev.mFourierCoeffCLM (-k) u - star (FracSobolev.mFourierCoeffCLM k u) = 0} := by
    ext u; simp [sub_eq_zero]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_singleton.preimage
    ((FracSobolev.mFourierCoeffCLM (-k)).continuous.sub
      (continuous_star.comp (FracSobolev.mFourierCoeffCLM k).continuous))

namespace RealFracSobolev

section CoreSpace

variable {ι : Type*} [Fintype ι] {s : ℝ}

/-- Every element of `RealFracSobolev ι s` satisfies Hermitian Fourier symmetry. -/
theorem isReal (u : RealFracSobolev ι s) : IsRealFourierCoeff u.toFracSobolev := fun k ↦ by
  rw [val_toFracSobolev]
  exact mFourierCoeff_ofRealLp_neg u.val k

/-- Linear isometric embedding `RealFracSobolev ι s →ₗᵢ[ℝ] FracSobolev ι s`. -/
def toFracSobolevLI : RealFracSobolev ι s →ₗᵢ[ℝ] FracSobolev ι s where
  toLinearMap := toFracSobolevLM
  norm_map' _ := rfl

/-- Definitional unfolding of `RealFracSobolev.toFracSobolevLI`. -/
theorem toFracSobolevLI_def :
    (toFracSobolevLI (ι := ι) (s := s)).toLinearMap = toFracSobolevLM := by rfl

@[simp] theorem toFracSobolevLI_apply (u : RealFracSobolev ι s) :
    toFracSobolevLI u = u.toFracSobolev := by
  dsimp only [toFracSobolevLI]
  rw [toFracSobolev_def, LinearMap.mkContinuous_apply]
  rfl

/-- For real-valued Sobolev elements `u, v`, `⟪u.toFracSobolev, v.toFracSobolev⟫_ℂ` is real. -/
theorem ofReal_inner_eq_complex_inner (u v : RealFracSobolev ι s) :
    (⟪u, v⟫_ℝ : ℂ) = ⟪u.toFracSobolev, v.toFracSobolev⟫_ℂ := by
  have h1 := FracSobolev.hasSum_inner u.toFracSobolev v.toFracSobolev
  have hconj : HasSum (fun k : ι → ℤ ↦ ((torusBracketSq k ^ s : ℝ) : ℂ) *
      (UnitAddTorus.mFourierCoeff u.toFracSobolev.val k *
        conj (UnitAddTorus.mFourierCoeff v.toFracSobolev.val k)))
      (conj ⟪u.toFracSobolev, v.toFracSobolev⟫_ℂ) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum h1).congr_fun fun k ↦ by
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
        Complex.conj_ofReal, starRingEnd_self_apply]
  have hneg : HasSum (fun k : ι → ℤ ↦ ((torusBracketSq k ^ s : ℝ) : ℂ) *
      (conj (UnitAddTorus.mFourierCoeff u.toFracSobolev.val k) *
        UnitAddTorus.mFourierCoeff v.toFracSobolev.val k))
      (conj ⟪u.toFracSobolev, v.toFracSobolev⟫_ℂ) := by
    refine ((Equiv.neg (ι → ℤ)).hasSum_iff.2 hconj).congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, torusBracketSq_neg]
    rw [u.isReal k, v.isReal k, Complex.star_def, starRingEnd_self_apply]
  have him : (⟪u.toFracSobolev, v.toFracSobolev⟫_ℂ).im = 0 := by
    have := congrArg Complex.im (hneg.unique h1)
    simp only [Complex.conj_im] at this; linarith
  rw [inner_toFracSobolev]; exact Complex.ext rfl (by simp [him])

/-- On Hermitian-symmetric `f : FracSobolev ι s`, `ofComplex f` lifts `f` without loss. -/
theorem toFracSobolev_ofComplex_of_isReal {f : FracSobolev ι s} (hf : IsRealFourierCoeff f) :
    (ofComplex f).toFracSobolev = f := by
  apply FracSobolev.eq_of_mFourierCoeff_eq
  intro k
  rw [mFourierCoeff_ofComplex, hf k, Complex.star_def, Complex.conj_conj, add_self_div_two]

/-- For Hermitian-symmetric `f : FracSobolev ι s`, `‖ofComplex f‖ = ‖f‖`. -/
theorem norm_ofComplex_of_isReal {f : FracSobolev ι s} (hf : IsRealFourierCoeff f) :
    ‖ofComplex f‖ = ‖f‖ := by
  rw [← norm_toFracSobolev, toFracSobolev_ofComplex_of_isReal hf]

/-- Canonical linear isometric equivalence between `RealFracSobolev ι s` and
`realFracSobolevSubmodule ι s`. -/
def toSubmoduleEquiv : RealFracSobolev ι s ≃ₗᵢ[ℝ] realFracSobolevSubmodule ι s where
  toFun u := ⟨u.toFracSobolev, (mem_realFracSobolevSubmodule_iff _).2 u.isReal⟩
  invFun u := ofComplex u.1
  left_inv u := ofComplex_toFracSobolev u
  right_inv u := Subtype.ext (toFracSobolev_ofComplex_of_isReal
    ((mem_realFracSobolevSubmodule_iff _).1 u.2))
  map_add' _ _ := Subtype.ext (map_add toFracSobolev _ _)
  map_smul' _ _ := Subtype.ext (map_smul toFracSobolev _ _)
  norm_map' u := norm_toFracSobolev u

/-- Definitional unfolding of `RealFracSobolev.toSubmoduleEquiv`. -/
theorem toSubmoduleEquiv_def (u : RealFracSobolev ι s) :
    toSubmoduleEquiv u = ⟨u.toFracSobolev, (mem_realFracSobolevSubmodule_iff _).2 u.isReal⟩ := by
  dsimp only [toSubmoduleEquiv]; rfl

@[simp] theorem toSubmoduleEquiv_apply (u : RealFracSobolev ι s) :
    (toSubmoduleEquiv u : FracSobolev ι s) = u.toFracSobolev := by
  dsimp only [toSubmoduleEquiv]; rfl

end CoreSpace

section FourierAPI

variable {ι : Type*} [Fintype ι] {s : ℝ}

/-- The `k`-th complex Fourier coefficient of `u : RealFracSobolev ι s`. -/
def mFourierCoeff (u : RealFracSobolev ι s) (k : ι → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff u.toFracSobolev.val k

/-- Definitional unfolding of `RealFracSobolev.mFourierCoeff`. -/
theorem mFourierCoeff_def (u : RealFracSobolev ι s) (k : ι → ℤ) :
    mFourierCoeff u k = UnitAddTorus.mFourierCoeff u.toFracSobolev.val k := by rfl

/-- Evaluation formula for `RealFracSobolev.mFourierCoeff`. -/
@[simp, grind =]
theorem mFourierCoeff_apply (u : RealFracSobolev ι s) (k : ι → ℤ) :
    mFourierCoeff u k = UnitAddTorus.mFourierCoeff u.toFracSobolev.val k := by rfl

theorem mFourierCoeff_neg (u : RealFracSobolev ι s) (k : ι → ℤ) :
    mFourierCoeff u (-k) = star (mFourierCoeff u k) := u.isReal k

theorem mFourierCoeff_zero_im (u : RealFracSobolev ι s) : (mFourierCoeff u 0).im = 0 := by
  have h := mFourierCoeff_neg u 0
  rw [neg_zero, Complex.star_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him; linarith

theorem mFourierCoeff_add (u v : RealFracSobolev ι s) (k : ι → ℤ) :
    mFourierCoeff (u + v) k = mFourierCoeff u k + mFourierCoeff v k := by
  rw [mFourierCoeff_apply, map_add, FracSobolev.val_add, mFourierCoeff_lp_add]; rfl

theorem mFourierCoeff_neg_arg (u : RealFracSobolev ι s) (k : ι → ℤ) :
    mFourierCoeff (-u) k = -mFourierCoeff u k := by
  have h : (-u).toFracSobolev = (-1 : ℂ) • u.toFracSobolev := by
    rw [map_neg, neg_one_smul]
  rw [mFourierCoeff_apply, h, FracSobolev.val_smul, mFourierCoeff_lp_smul, neg_one_mul]; rfl

theorem mFourierCoeff_smul (r : ℝ) (u : RealFracSobolev ι s) (k : ι → ℤ) :
    mFourierCoeff (r • u) k = (r : ℂ) * mFourierCoeff u k := by
  have h : (r • u).toFracSobolev = (r : ℂ) • u.toFracSobolev := by
    rw [map_smul, Complex.coe_smul]
  rw [mFourierCoeff_apply, h, FracSobolev.val_smul, mFourierCoeff_lp_smul]; rfl

theorem mFourierCoeff_zero_val (k : ι → ℤ) :
    mFourierCoeff (0 : RealFracSobolev ι s) k = 0 := by
  rw [mFourierCoeff_apply, map_zero, FracSobolev.val_zero, mFourierCoeff_lp_zero]

/-- Continuous real-linear functional extracting the `k`-th Fourier coefficient. -/
def mFourierCoeffCLM (k : ι → ℤ) : RealFracSobolev ι s →L[ℝ] ℂ :=
  ((FracSobolev.mFourierCoeffCLM (d := ι) (s := s) k).restrictScalars ℝ).comp toFracSobolev

/-- Definitional unfolding of `RealFracSobolev.mFourierCoeffCLM`. -/
theorem mFourierCoeffCLM_def (k : ι → ℤ) :
    mFourierCoeffCLM (ι := ι) (s := s) k =
      ((FracSobolev.mFourierCoeffCLM (d := ι) (s := s) k).restrictScalars ℝ).comp
        toFracSobolev := by rfl

@[simp]
theorem mFourierCoeffCLM_apply (k : ι → ℤ) (u : RealFracSobolev ι s) :
    mFourierCoeffCLM k u = mFourierCoeff u k := by
  dsimp only [mFourierCoeffCLM]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    FracSobolev.mFourierCoeffCLM_apply]; rfl

/-- Complex-Fourier Parseval identity on `RealFracSobolev ι s`. -/
theorem hasSum_inner_mFourierCoeff (u v : RealFracSobolev ι s) :
    HasSum (fun k : ι → ℤ ↦
        ((torusBracketSq k ^ s : ℝ) : ℂ) * (conj (mFourierCoeff u k) * mFourierCoeff v k))
      (⟪u, v⟫_ℝ : ℂ) := by
  rw [ofReal_inner_eq_complex_inner]; exact FracSobolev.hasSum_inner u.toFracSobolev v.toFracSobolev

/-- Complex-Fourier Plancherel identity for `‖u‖ ^ 2` on `RealFracSobolev ι s`. -/
theorem hasSum_norm_sq_mFourierCoeff (u : RealFracSobolev ι s) :
    HasSum (fun k : ι → ℤ ↦ torusBracketSq k ^ s * ‖mFourierCoeff u k‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [← norm_toFracSobolev u, mFourierCoeff_apply] using
    FracSobolev.hasSum_norm_sq u.toFracSobolev

/-- **Real Fourier synthesis** in `RealFracSobolev ι s` from Hermitian-symmetric coefficients. -/
def ofCoefficients (c : (ι → ℤ) → ℂ) (hreal : ∀ k, c (-k) = star (c k))
    (hs : Summable fun k : ι → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2)
    (hl2 : Summable fun k : ι → ℤ ↦ ‖c k‖ ^ 2) : RealFracSobolev ι s :=
  ofRealCoeffs c hreal hs hl2

/-- Definitional unfolding of `RealFracSobolev.ofCoefficients`. -/
theorem ofCoefficients_def (c : (ι → ℤ) → ℂ) (hreal : ∀ k, c (-k) = star (c k))
    (hs : Summable fun k : ι → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2)
    (hl2 : Summable fun k : ι → ℤ ↦ ‖c k‖ ^ 2) :
    ofCoefficients c hreal hs hl2 = ofRealCoeffs c hreal hs hl2 := by rfl

/-- Underlying complex Sobolev element of `RealFracSobolev.ofCoefficients`. -/
@[simp]
theorem toFracSobolev_ofCoefficients (c : (ι → ℤ) → ℂ) (hreal : ∀ k, c (-k) = star (c k))
    (hs : Summable fun k : ι → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2)
    (hl2 : Summable fun k : ι → ℤ ↦ ‖c k‖ ^ 2) :
    (ofCoefficients c hreal hs hl2).toFracSobolev = FracSobolev.ofCoefficients c hs hl2 := by
  apply FracSobolev.eq_of_mFourierCoeff_eq
  intro k
  dsimp only [ofCoefficients]
  rw [mFourierCoeff_ofRealCoeffs, FracSobolev.mFourierCoeff_ofCoefficients]

theorem mFourierCoeff_ofCoefficients (c : (ι → ℤ) → ℂ) (hreal : ∀ k, c (-k) = star (c k))
    (hs : Summable fun k : ι → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2)
    (hl2 : Summable fun k : ι → ℤ ↦ ‖c k‖ ^ 2) (k : ι → ℤ) :
    mFourierCoeff (ofCoefficients c hreal hs hl2) k = c k :=
  mFourierCoeff_ofRealCoeffs c hreal hs hl2 k

theorem mFourierCoeff_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : RealFracSobolev ι s₂)
    (k : ι → ℤ) : mFourierCoeff (toLower h u) k = mFourierCoeff u k := by
  rw [mFourierCoeff_apply, toFracSobolev_toLower, FracSobolev.val_toLower]; rfl

/-- Supercritical Fourier representative `FracSobolev.toContinuousMapCLM hs u.toFracSobolev`
takes purely real values on `UnitAddTorus ι`. -/
theorem im_toContinuousMapCLM_eq_zero {s : ℝ} (hs : (Fintype.card ι : ℝ) / 2 < s)
    (u : RealFracSobolev ι s) (z : UnitAddTorus ι) :
    (FracSobolev.toContinuousMapCLM hs u.toFracSobolev z).im = 0 := by
  have h1 := FracSobolev.toContinuousMapCLM_ae_eq hs u.toFracSobolev
  have h2 := (isRealFourierCoeff_iff_ae_im_eq_zero u.toFracSobolev).1 u.isReal
  have hae : (fun x ↦ (FracSobolev.toContinuousMapCLM hs u.toFracSobolev x).im) =ᵐ[volume] 0 := by
    filter_upwards [h1, h2] with x hx1 hx2
    change (FracSobolev.toContinuousMapCLM hs u.toFracSobolev x).im = 0
    rw [← hx1, hx2]
  exact congrFun (Measure.eq_of_ae_eq hae (Complex.continuous_im.comp
    (FracSobolev.toContinuousMapCLM hs u.toFracSobolev).continuous) continuous_const) z

/-- Norm bound `‖toContinuousMapCLM hs u‖ ≤ √(∑' k, torusBracketSq k ^ (-s)) * ‖u‖`. -/
theorem norm_toContinuousMapCLM_le {s : ℝ} (hs : (Fintype.card ι : ℝ) / 2 < s)
    (u : RealFracSobolev ι s) :
    ‖toContinuousMapCLM hs u‖ ≤ Real.sqrt (∑' k : ι → ℤ, torusBracketSq k ^ (-s)) * ‖u‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))]
  intro z
  rw [toContinuousMapCLM_apply, Real.norm_eq_abs]
  exact norm_realSobolevRep_le hs u z

end FourierAPI

/-! ### 3. Zero-Mean Phase Space and Tangential/Normal Orthogonal Splitting -/

section SubspacesAndSplitting

/-- **Zero-mean phase space** `RealFracSobolev.zeroMeanSubmodule ι s`. -/
def zeroMeanSubmodule (ι : Type*) [Fintype ι] (s : ℝ) :
    Submodule ℝ (RealFracSobolev ι s) :=
  LinearMap.ker (mFourierCoeffCLM (ι := ι) (s := s) 0).toLinearMap

/-- Definitional unfolding of `zeroMeanSubmodule`. -/
theorem zeroMeanSubmodule_def {ι : Type*} [Fintype ι] {s : ℝ} :
    (zeroMeanSubmodule ι s : Set (RealFracSobolev ι s)) = {u | mFourierCoeff u 0 = 0} := by
  ext u; simp [zeroMeanSubmodule]

/-- Membership characterization for `zeroMeanSubmodule`. -/
@[simp, grind =]
theorem mem_zeroMeanSubmodule_iff {ι : Type*} [Fintype ι] {s : ℝ}
    (u : RealFracSobolev ι s) :
    u ∈ zeroMeanSubmodule ι s ↔ mFourierCoeff u 0 = 0 := by
  simp [zeroMeanSubmodule]

/-- `zeroMeanSubmodule ι s` is closed in `RealFracSobolev ι s`. -/
theorem isClosed_zeroMeanSubmodule (ι : Type*) [Fintype ι] (s : ℝ) :
    IsClosed (zeroMeanSubmodule ι s : Set (RealFracSobolev ι s)) :=
  (mFourierCoeffCLM (ι := ι) (s := s) 0).isClosed_ker

variable {ι : Type*} [Fintype ι] {s : ℝ}

/-- Completeness of `zeroMeanSubmodule ι s` when `0 ≤ s` (`[Fact (0 ≤ s)]`). -/
instance instCompleteSpaceZeroMeanSubmodule [Fact (0 ≤ s)] :
    CompleteSpace (zeroMeanSubmodule ι s) :=
  (isClosed_zeroMeanSubmodule ι s).completeSpace_coe

/-- Explicit-hypothesis completeness of `zeroMeanSubmodule ι s` when `0 ≤ s`. -/
theorem completeSpace_zeroMeanSubmodule_of_nonneg (hs : 0 ≤ s) :
    CompleteSpace (zeroMeanSubmodule ι s) := by
  have : Fact (0 ≤ s) := ⟨hs⟩; exact instCompleteSpaceZeroMeanSubmodule

/-- **Tangential subspace** of `RealFracSobolev ι s` supported on frequencies `S`. -/
def tangentialSubmodule (S : Finset (ι → ℤ)) : Submodule ℝ (RealFracSobolev ι s) where
  carrier := {u | ∀ k ∉ S, mFourierCoeff u k = 0}
  zero_mem' := fun _ _ ↦ mFourierCoeff_zero_val _
  add_mem' := fun hu hv k hk ↦ by rw [mFourierCoeff_add, hu k hk, hv k hk, add_zero]
  smul_mem' := fun r _ hu k hk ↦ by rw [mFourierCoeff_smul, hu k hk, mul_zero]

/-- Definitional unfolding of `tangentialSubmodule`. -/
theorem tangentialSubmodule_def (S : Finset (ι → ℤ)) :
    (tangentialSubmodule (ι := ι) (s := s) S : Set (RealFracSobolev ι s)) =
      {u | ∀ k ∉ S, mFourierCoeff u k = 0} := by rfl

/-- Membership characterization for `tangentialSubmodule`. -/
@[simp, grind =]
theorem mem_tangentialSubmodule_iff (S : Finset (ι → ℤ)) (u : RealFracSobolev ι s) :
    u ∈ tangentialSubmodule S ↔ ∀ k ∉ S, mFourierCoeff u k = 0 := by rfl

/-- `tangentialSubmodule S` is closed in `RealFracSobolev ι s`. -/
theorem isClosed_tangentialSubmodule (S : Finset (ι → ℤ)) :
    IsClosed (tangentialSubmodule (ι := ι) (s := s) S : Set (RealFracSobolev ι s)) := by
  have heq : (tangentialSubmodule (ι := ι) (s := s) S : Set (RealFracSobolev ι s)) =
      ⋂ k : {k : ι → ℤ // k ∉ S},
        (LinearMap.ker (mFourierCoeffCLM (ι := ι) (s := s) k.1).toLinearMap :
          Set (RealFracSobolev ι s)) := by
    ext u; simp [mem_tangentialSubmodule_iff]
  rw [heq]
  exact isClosed_iInter fun k ↦ (mFourierCoeffCLM (ι := ι) (s := s) k.1).isClosed_ker

/-- Completeness of `tangentialSubmodule S` when `0 ≤ s`. -/
instance instCompleteSpaceTangentialSubmodule (S : Finset (ι → ℤ)) [Fact (0 ≤ s)] :
    CompleteSpace (tangentialSubmodule (ι := ι) (s := s) S) :=
  (isClosed_tangentialSubmodule S).completeSpace_coe

/-- **Normal subspace** of `RealFracSobolev ι s` vanishing on frequencies `S`. -/
def normalSubmodule (S : Finset (ι → ℤ)) : Submodule ℝ (RealFracSobolev ι s) where
  carrier := {u | ∀ k ∈ S, mFourierCoeff u k = 0}
  zero_mem' := fun _ _ ↦ mFourierCoeff_zero_val _
  add_mem' := fun hu hv k hk ↦ by rw [mFourierCoeff_add, hu k hk, hv k hk, add_zero]
  smul_mem' := fun r _ hu k hk ↦ by rw [mFourierCoeff_smul, hu k hk, mul_zero]

/-- Definitional unfolding of `normalSubmodule`. -/
theorem normalSubmodule_def (S : Finset (ι → ℤ)) :
    (normalSubmodule (ι := ι) (s := s) S : Set (RealFracSobolev ι s)) =
      {u | ∀ k ∈ S, mFourierCoeff u k = 0} := by rfl

/-- Membership characterization for `normalSubmodule`. -/
@[simp, grind =]
theorem mem_normalSubmodule_iff (S : Finset (ι → ℤ)) (u : RealFracSobolev ι s) :
    u ∈ normalSubmodule S ↔ ∀ k ∈ S, mFourierCoeff u k = 0 := by rfl

/-- `normalSubmodule S` is closed in `RealFracSobolev ι s`. -/
theorem isClosed_normalSubmodule (S : Finset (ι → ℤ)) :
    IsClosed (normalSubmodule (ι := ι) (s := s) S : Set (RealFracSobolev ι s)) := by
  have heq : (normalSubmodule (ι := ι) (s := s) S : Set (RealFracSobolev ι s)) =
      ⋂ k : {k : ι → ℤ // k ∈ S},
        (LinearMap.ker (mFourierCoeffCLM (ι := ι) (s := s) k.1).toLinearMap :
          Set (RealFracSobolev ι s)) := by
    ext u; simp [mem_normalSubmodule_iff]
  rw [heq]
  exact isClosed_iInter fun k ↦ (mFourierCoeffCLM (ι := ι) (s := s) k.1).isClosed_ker

/-- Completeness of `normalSubmodule S` when `0 ≤ s`. -/
instance instCompleteSpaceNormalSubmodule (S : Finset (ι → ℤ)) [Fact (0 ≤ s)] :
    CompleteSpace (normalSubmodule (ι := ι) (s := s) S) :=
  (isClosed_normalSubmodule S).completeSpace_coe

/-- The normal subspace of `{0}` coincides with `zeroMeanSubmodule`. -/
theorem normalSubmodule_singleton_zero :
    normalSubmodule (ι := ι) (s := s) {0} = zeroMeanSubmodule ι s := by
  ext u; simp [mem_normalSubmodule_iff, mem_zeroMeanSubmodule_iff]

private def tangentialProjFun (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) : RealFracSobolev ι s := by
  classical
  exact ofCoefficients (fun k ↦ if k ∈ S then mFourierCoeff u k else 0)
    (fun k ↦ by
      by_cases hk : k ∈ S
      · simp only [hk, hS k hk, ↓reduceIte, mFourierCoeff_neg]
      · have hnk : -k ∉ S := fun h ↦ hk (neg_neg k ▸ hS (-k) h)
        simp only [hk, hnk, ↓reduceIte, star_zero])
    (summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk])
    (summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk])

private theorem eq_of_coeff {u v : RealFracSobolev ι s}
    (h : ∀ k : ι → ℤ, mFourierCoeff u k = mFourierCoeff v k) : u = v :=
  eq_of_mFourierCoeff_eq h

private theorem mFourierCoeff_tangentialProjFun (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) (k : ι → ℤ) [Decidable (k ∈ S)] :
    mFourierCoeff (tangentialProjFun S hS u) k = if k ∈ S then mFourierCoeff u k else 0 := by
  classical
  dsimp only [tangentialProjFun]
  rw [mFourierCoeff_ofCoefficients]
  by_cases hk : k ∈ S <;> simp [hk]

/-- **Tangential orthogonal projector** onto `tangentialSubmodule S` for negation-invariant
finite frequency sets `S : Finset (ι → ℤ)`. -/
def tangentialProjL (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S) :
    RealFracSobolev ι s →L[ℝ] RealFracSobolev ι s := by
  classical
  refine LinearMap.mkContinuous
    { toFun := tangentialProjFun S hS
      map_add' := fun u v ↦ eq_of_coeff fun k ↦ by
        simp only [mFourierCoeff_add, mFourierCoeff_tangentialProjFun]; split_ifs <;> simp
      map_smul' := fun r u ↦ eq_of_coeff fun k ↦ by
        simp only [RingHom.id_apply, mFourierCoeff_smul, mFourierCoeff_tangentialProjFun]
        split_ifs <;> simp }
    1 fun u ↦ by
      change ‖tangentialProjFun S hS u‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖tangentialProjFun S hS u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_)
          (hasSum_norm_sq_mFourierCoeff _) (hasSum_norm_sq_mFourierCoeff u)
        rw [mFourierCoeff_tangentialProjFun]
        split_ifs
        · exact le_rfl
        · simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero] using mul_nonneg (torusBracketSq_rpow_nonneg s k) (sq_nonneg _)
      nlinarith [norm_nonneg (tangentialProjFun S hS u), norm_nonneg u]

/-- Definitional coefficient unfolding of `RealFracSobolev.tangentialProjL`. -/
theorem tangentialProjL_def (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) (k : ι → ℤ) [Decidable (k ∈ S)] :
    mFourierCoeff (tangentialProjL S hS u) k = if k ∈ S then mFourierCoeff u k else 0 := by
  dsimp only [tangentialProjL]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    mFourierCoeff_tangentialProjFun]

/-- **Normal orthogonal projector** onto `normalSubmodule S`, defined as `id - tangentialProjL`. -/
def normalProjL (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S) :
    RealFracSobolev ι s →L[ℝ] RealFracSobolev ι s :=
  ContinuousLinearMap.id ℝ _ - tangentialProjL S hS

/-- Definitional unfolding of `normalProjL`. -/
theorem normalProjL_def (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S) :
    normalProjL (ι := ι) (s := s) S hS = ContinuousLinearMap.id ℝ _ - tangentialProjL S hS := by
  rfl

/-- Evaluation formula for `normalProjL`. -/
theorem normalProjL_apply (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) : normalProjL S hS u = u - tangentialProjL S hS u := by rfl

theorem mFourierCoeff_tangentialProjL_of_mem {S : Finset (ι → ℤ)} (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) {k : ι → ℤ} (hk : k ∈ S) :
    mFourierCoeff (tangentialProjL S hS u) k = mFourierCoeff u k := by
  classical
  rw [tangentialProjL_def]; simp [hk]

theorem mFourierCoeff_tangentialProjL_of_notMem {S : Finset (ι → ℤ)} (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) {k : ι → ℤ} (hk : k ∉ S) :
    mFourierCoeff (tangentialProjL S hS u) k = 0 := by
  classical
  rw [tangentialProjL_def]; simp [hk]

theorem mFourierCoeff_normalProjL_of_mem {S : Finset (ι → ℤ)} (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) {k : ι → ℤ} (hk : k ∈ S) :
    mFourierCoeff (normalProjL S hS u) k = 0 := by
  rw [normalProjL_apply, sub_eq_add_neg, mFourierCoeff_add, mFourierCoeff_neg_arg,
    mFourierCoeff_tangentialProjL_of_mem hS u hk, add_neg_cancel]

theorem mFourierCoeff_normalProjL_of_notMem {S : Finset (ι → ℤ)} (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) {k : ι → ℤ} (hk : k ∉ S) :
    mFourierCoeff (normalProjL S hS u) k = mFourierCoeff u k := by
  rw [normalProjL_apply, sub_eq_add_neg, mFourierCoeff_add, mFourierCoeff_neg_arg,
    mFourierCoeff_tangentialProjL_of_notMem hS u hk, neg_zero, add_zero]

/-- `tangentialProjL S hS u` lies in `tangentialSubmodule S`. -/
theorem tangentialProjL_mem (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) : tangentialProjL S hS u ∈ tangentialSubmodule S :=
  fun _ hk ↦ mFourierCoeff_tangentialProjL_of_notMem hS u hk

/-- `normalProjL S hS u` lies in `normalSubmodule S`. -/
theorem normalProjL_mem (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) : normalProjL S hS u ∈ normalSubmodule S :=
  fun _ hk ↦ mFourierCoeff_normalProjL_of_mem hS u hk

/-- Decomposition identity `tangentialProjL S hS u + normalProjL S hS u = u`. -/
@[simp]
theorem tangentialProjL_add_normalProjL (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) : tangentialProjL S hS u + normalProjL S hS u = u := by
  rw [normalProjL_apply]; exact add_sub_cancel _ _

/-- Operator decomposition identity `tangentialProjL S hS + normalProjL S hS = id`. -/
theorem tangentialProjL_add_normalProjL_eq_id (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S) :
    tangentialProjL (ι := ι) (s := s) S hS + normalProjL S hS = ContinuousLinearMap.id ℝ _ := by
  ext u : 1; exact tangentialProjL_add_normalProjL S hS u

@[simp] theorem tangentialProjL_idem (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) :
    tangentialProjL S hS (tangentialProjL S hS u) = tangentialProjL S hS u := by
  apply eq_of_coeff; intro k
  by_cases hk : k ∈ S
  · rw [mFourierCoeff_tangentialProjL_of_mem hS _ hk]
  · rw [mFourierCoeff_tangentialProjL_of_notMem hS _ hk,
      mFourierCoeff_tangentialProjL_of_notMem hS u hk]

@[simp] theorem normalProjL_idem (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) :
    normalProjL S hS (normalProjL S hS u) = normalProjL S hS u := by
  apply eq_of_coeff; intro k
  by_cases hk : k ∈ S
  · rw [mFourierCoeff_normalProjL_of_mem hS _ hk, mFourierCoeff_normalProjL_of_mem hS u hk]
  · rw [mFourierCoeff_normalProjL_of_notMem hS _ hk]

/-- Contraction bound `‖tangentialProjL S hS u‖ ≤ ‖u‖`. -/
theorem norm_tangentialProjL_le (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) : ‖tangentialProjL S hS u‖ ≤ ‖u‖ := by
  have hop : ‖tangentialProjL (ι := ι) (s := s) S hS‖ ≤ 1 := by
    dsimp only [tangentialProjL]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((tangentialProjL S hS).le_opNorm u).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hop (norm_nonneg u))

/-- **Orthogonality** of `tangentialSubmodule S` and `normalSubmodule S`. -/
theorem inner_tangential_normal_eq_zero (S : Finset (ι → ℤ)) {u v : RealFracSobolev ι s}
    (hu : u ∈ tangentialSubmodule S) (hv : v ∈ normalSubmodule S) : ⟪u, v⟫_ℝ = 0 := by
  have hsum := hasSum_inner_mFourierCoeff u v
  have hzero : (fun k : ι → ℤ ↦
      ((torusBracketSq k ^ s : ℝ) : ℂ) * (conj (mFourierCoeff u k) * mFourierCoeff v k)) =
      fun _ ↦ 0 := funext fun k ↦ by
    by_cases hk : k ∈ S
    · rw [hv k hk, mul_zero, mul_zero]
    · rw [hu k hk, map_zero, zero_mul, mul_zero]
  rw [hzero] at hsum; exact Complex.ofReal_injective (hsum.unique hasSum_zero)

/-- Orthogonality of `tangentialProjL S hS` and `normalProjL S hS`. -/
theorem inner_tangentialProjL_normalProjL (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u v : RealFracSobolev ι s) :
    ⟪tangentialProjL S hS u, normalProjL S hS v⟫_ℝ = 0 :=
  inner_tangential_normal_eq_zero S (tangentialProjL_mem S hS u) (normalProjL_mem S hS v)

/-- **Pythagorean energy identity** for the tangential/normal splitting. -/
theorem norm_sq_eq_add (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) :
    ‖u‖ ^ 2 = ‖tangentialProjL S hS u‖ ^ 2 + ‖normalProjL S hS u‖ ^ 2 := by
  conv_lhs => rw [(tangentialProjL_add_normalProjL S hS u).symm]
  rw [norm_add_sq_real, inner_tangentialProjL_normalProjL, mul_zero, add_zero]

/-- Contraction bound `‖normalProjL S hS u‖ ≤ ‖u‖`. -/
theorem norm_normalProjL_le (S : Finset (ι → ℤ)) (hS : ∀ k ∈ S, -k ∈ S)
    (u : RealFracSobolev ι s) : ‖normalProjL S hS u‖ ≤ ‖u‖ := by
  have hsq : ‖normalProjL S hS u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [norm_sq_eq_add S hS u, sq_nonneg ‖tangentialProjL S hS u‖]
  nlinarith [norm_nonneg (normalProjL S hS u), norm_nonneg u]

/-- Commutation of `tangentialProjL` with `toLower`. -/
theorem toLower_tangentialProjL {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (S : Finset (ι → ℤ))
    (hS : ∀ k ∈ S, -k ∈ S) (u : RealFracSobolev ι s₂) :
    toLower h (tangentialProjL S hS u) = tangentialProjL S hS (toLower h u) := by
  apply eq_of_coeff; intro k; rw [mFourierCoeff_toLower]
  by_cases hk : k ∈ S
  · rw [mFourierCoeff_tangentialProjL_of_mem hS _ hk,
      mFourierCoeff_tangentialProjL_of_mem hS _ hk, mFourierCoeff_toLower]
  · rw [mFourierCoeff_tangentialProjL_of_notMem hS _ hk,
      mFourierCoeff_tangentialProjL_of_notMem hS _ hk]

/-- Commutation of `normalProjL` with `toLower`. -/
theorem toLower_normalProjL {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (S : Finset (ι → ℤ))
    (hS : ∀ k ∈ S, -k ∈ S) (u : RealFracSobolev ι s₂) :
    toLower h (normalProjL S hS u) = normalProjL S hS (toLower h u) := by
  rw [normalProjL_apply, normalProjL_apply, map_sub, toLower_tangentialProjL]

end SubspacesAndSplitting

end RealFracSobolev

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Real cosine Fourier mode `e_{e_0} + e_{-e_0}` in `RealFracSobolev (Fin 2) s`. -/
@[expose]
def RealFracSobolev.cosMode (s : ℝ) : RealFracSobolev (Fin 2) s := by
  classical
  refine RealFracSobolev.ofCoefficients
    (fun k : Fin 2 → ℤ ↦ if k = Pi.single 0 1 ∨ k = -(Pi.single 0 1) then 1 else 0)
    (fun k ↦ by
      have hiff : -k = Pi.single 0 1 ∨ -k = -(Pi.single 0 1) ↔
          k = Pi.single 0 1 ∨ k = -(Pi.single 0 1) := by
        constructor <;> rintro (h | h)
        · exact Or.inr (neg_eq_iff_eq_neg.1 h)
        · exact Or.inl (neg_inj.1 h)
        · exact Or.inr (by rw [h])
        · exact Or.inl (by rw [h, neg_neg])
      by_cases hk : k = Pi.single 0 1 ∨ k = -(Pi.single 0 1)
      · have hnk : -k = Pi.single 0 1 ∨ -k = -(Pi.single 0 1) := hiff.2 hk
        simp only [hk, hnk, ↓reduceIte, star_one]
      · have hnk : ¬(-k = Pi.single 0 1 ∨ -k = -(Pi.single 0 1)) := fun h ↦ hk (hiff.1 h)
        simp only [hk, hnk, ↓reduceIte, star_zero])
    (summable_of_ne_finset_zero
      (s := ({Pi.single 0 1, -(Pi.single 0 1)} : Finset (Fin 2 → ℤ)))
      fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2])
    (summable_of_ne_finset_zero
      (s := ({Pi.single 0 1, -(Pi.single 0 1)} : Finset (Fin 2 → ℤ)))
      fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2])

/-- Fourier coefficients of `RealFracSobolev.cosMode`. -/
theorem RealFracSobolev.mFourierCoeff_cosMode (s : ℝ) (k : Fin 2 → ℤ) :
    mFourierCoeff (cosMode s) k =
      if k = Pi.single 0 1 ∨ k = -(Pi.single 0 1) then 1 else 0 := by
  classical
  dsimp only [cosMode]
  rw [mFourierCoeff_ofCoefficients]

/-- **Non-vacuity witness** on `UnitAddTorus (Fin 2)`. -/
theorem RealFracSobolev.exists_nonzero_finTwo (s : ℝ) :
    ∃ u : RealFracSobolev (Fin 2) s, u ≠ 0 ∧ mFourierCoeff u (Pi.single 0 1) = 1 := by
  refine ⟨cosMode s, fun h0 ↦ ?_, ?_⟩
  · have hc := congrArg (fun u ↦ mFourierCoeff u (Pi.single 0 1)) h0
    rw [mFourierCoeff_cosMode, mFourierCoeff_zero_val] at hc
    simp only [true_or, ↓reduceIte] at hc
    exact one_ne_zero hc
  · rw [mFourierCoeff_cosMode]; simp

/-- **Negative witness**: `singleMode s 0 Complex.I ∉ realFracSobolevSubmodule ι s`. -/
theorem imag_const_notMem_realFracSobolevSubmodule (ι : Type*) [Fintype ι] (s : ℝ) :
    FracSobolev.singleMode s (0 : ι → ℤ) Complex.I ∉ realFracSobolevSubmodule ι s := by
  intro h; have h0 := h 0
  rw [neg_zero, FracSobolev.mFourierCoeff_singleMode] at h0
  simp only [↓reduceIte, Complex.star_def, Complex.conj_I] at h0
  have him := congrArg Complex.im h0; norm_num at him

end Witnesses

end UnitAddTorus

end
end
