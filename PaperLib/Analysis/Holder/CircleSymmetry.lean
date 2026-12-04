module

public import PaperLib.Analysis.Holder.CircleSpaces

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.MetricSpace.Holder

/-!
# Symmetric Fourier Subspaces and Basis Functions on the Unit Circle

Trigonometric sine and anti-analytic Laurent basis functions on `Circle`, closed `ℝ`-subspaces of
`CircleC1Holder β` and `CircleHolder β` defined by anti-analyticity, real-odd reflection symmetry,
and `m`-fold rotational equivariance, together with the coordinate inclusion `idCircleC1` and
positive and negative symmetry witnesses. All results use only standard Lean axioms.

## Main declarations

* `CircleAnalysis.sineBasis`, `CircleAnalysis.sineBasisHolder`, `CircleAnalysis.antiPolyBasis`,
  `CircleAnalysis.antiPolyBasisHolder`, `CircleAnalysis.antiPolyBasisC1`,
  `CircleAnalysis.circleFourierCoeff_antiPolyBasis`: trigonometric and anti-analytic Laurent bases.
* `CircleAnalysis.antiAnalyticReal`, `CircleAnalysis.isClosed_antiAnalyticReal`,
  `CircleAnalysis.instCompleteSpaceAntiAnalyticReal`, `CircleAnalysis.apply_star_eq_star`:
  closed real-coefficient anti-analytic `C^{1+β}` subspace and conjugation symmetry.
* `CircleAnalysis.oddRealImag`, `CircleAnalysis.isClosed_oddRealImag`,
  `CircleAnalysis.instCompleteSpaceOddRealImag`,
  `CircleAnalysis.circleFourierCoeff_neg_of_mem_oddRealImag`,
  `CircleAnalysis.re_circleFourierCoeff_of_mem_oddRealImag`: closed odd real-valued `C^{0,β}`
  subspace and its Fourier symmetry.
* `CircleAnalysis.antiAnalyticRealFold`, `CircleAnalysis.mem_antiAnalyticRealFold_iff_rotate`,
  `CircleAnalysis.oddRealImagFold`, `CircleAnalysis.mem_oddRealImagFold_iff_fourierCoeff`:
  `m`-fold rotationally equivariant/invariant closed subspaces and Fourier characterizations.
* `CircleAnalysis.idCircleC1` and positive/negative symmetry witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction ComplexConjugate CircleAnalysis

namespace CircleAnalysis

local instance instFactTwoPiPosCircleSymmetry : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private theorem hasDerivAt_cexp_int_mul_sym (m : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I))
      ((m : ℂ) * Complex.I * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
  have h0 : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * (t : ℂ) * Complex.I)
      ((m : ℂ) * Complex.I) θ := by
    simpa [mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (m : ℂ)).mul_const Complex.I
  simpa [mul_comm] using h0.cexp

private theorem fourier_two_pi_coe_sym (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

/-! ### 1. Trigonometric and Anti-Analytic Laurent Basis Functions -/

section BasisFunctions

/-- Imaginary-part sine basis function `e_n(w) = Im(w^n)` on `Circle`. -/
def sineBasis (n : ℕ) (w : Circle) : ℂ := (((w : ℂ) ^ n).im : ℂ)

@[simp, grind =]
theorem sineBasis_apply (n : ℕ) (w : Circle) : sineBasis n w = (((w : ℂ) ^ n).im : ℂ) := by rfl

theorem sineBasis_exp (n : ℕ) (θ : ℝ) :
    sineBasis n (Circle.exp θ) = (Real.sin ((n : ℝ) * θ) : ℂ) := by
  rw [sineBasis_apply, Circle.coe_exp, ← Complex.exp_nat_mul,
    show (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]

private theorem lipschitzWith_circle_pow (n : ℕ) :
    LipschitzWith (n : ℝ≥0) (fun w : Circle ↦ (w : ℂ) ^ n) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  change dist ((z : ℂ) ^ n) ((w : ℂ) ^ n) ≤ (n : ℝ) * dist (z : ℂ) (w : ℂ)
  rw [Complex.dist_eq, Complex.dist_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (z : ℂ) ^ (n + 1) - (w : ℂ) ^ (n + 1) =
        (z : ℂ) ^ n * ((z : ℂ) - w) + ((z : ℂ) ^ n - (w : ℂ) ^ n) * w := by ring
    calc ‖(z : ℂ) ^ (n + 1) - (w : ℂ) ^ (n + 1)‖
        ≤ ‖(z : ℂ) ^ n * ((z : ℂ) - w)‖ + ‖((z : ℂ) ^ n - (w : ℂ) ^ n) * w‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ 1 * ‖(z : ℂ) - w‖ + (n : ℝ) * ‖(z : ℂ) - w‖ * 1 := by
          rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, norm_mul, Circle.norm_coe,
            mul_one]; gcongr; rw [mul_one]; exact ih
      _ = ((n + 1 : ℕ) : ℝ) * ‖(z : ℂ) - w‖ := by push_cast; ring

private theorem lipschitzWith_sineBasis (n : ℕ) : LipschitzWith (n : ℝ≥0) (sineBasis n) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  have him : ‖sineBasis n z - sineBasis n w‖ ≤ ‖(z : ℂ) ^ n - (w : ℂ) ^ n‖ := by
    rw [sineBasis_apply, sineBasis_apply, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  rw [dist_eq_norm]
  exact him.trans (by simpa only [dist_eq_norm] using (lipschitzWith_circle_pow n).dist_le_mul z w)

/-- `sineBasis n` promoted to `CircleHolder β` for `β ≤ 1`. -/
def sineBasisHolder (n : ℕ) (β : ℝ≥0) (hβ : β ≤ 1) : CircleHolder β :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨sineBasis n, (lipschitzWith_sineBasis n).continuous⟩)
    (TauCeti.holderWith_of_lipschitzWith hβ zero_le_one
      (fun w ↦ by
        change ‖sineBasis n w‖ ≤ 1
        rw [sineBasis_apply, Complex.norm_real, Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm _).trans_eq (by simp))
      (lipschitzWith_sineBasis n)).memHolder

@[simp, grind =]
theorem sineBasisHolder_apply (n : ℕ) (β : ℝ≥0) (hβ : β ≤ 1) (w : Circle) :
    sineBasisHolder n β hβ w = sineBasis n w :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ w

/-- Anti-analytic Laurent basis function `w ↦ (star w)^n = w^{-n}` on `Circle`. -/
def antiPolyBasis (n : ℕ) (w : Circle) : ℂ := (star (w : ℂ)) ^ n

@[simp, grind =]
theorem antiPolyBasis_apply (n : ℕ) (w : Circle) :
    antiPolyBasis n w = (star (w : ℂ)) ^ n := by rfl

theorem antiPolyBasis_exp (n : ℕ) (θ : ℝ) :
    antiPolyBasis n (Circle.exp θ) = Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
  rw [antiPolyBasis_apply, Circle.coe_exp, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_nat_mul]
  congr 1; ring

private theorem antiPolyBasis_eq_zpow (n : ℕ) (w : Circle) :
    antiPolyBasis n w = (w : ℂ) ^ (-(n : ℤ)) := by
  rw [antiPolyBasis_apply, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
    zpow_neg, zpow_natCast, inv_pow]

private theorem lipschitzWith_antiPolyBasis (n : ℕ) :
    LipschitzWith (n : ℝ≥0) (antiPolyBasis n) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [dist_eq_norm, antiPolyBasis_apply, antiPolyBasis_apply, ← star_pow, ← star_pow,
    ← star_sub, norm_star]
  simpa only [dist_eq_norm] using (lipschitzWith_circle_pow n).dist_le_mul z w

/-- `antiPolyBasis n` promoted to `CircleHolder β` for `β ≤ 1`. -/
def antiPolyBasisHolder (n : ℕ) (β : ℝ≥0) (hβ : β ≤ 1) : CircleHolder β :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact
      ⟨antiPolyBasis n, (lipschitzWith_antiPolyBasis n).continuous⟩)
    (TauCeti.holderWith_of_lipschitzWith hβ zero_le_one
      (fun w ↦ by
        change ‖antiPolyBasis n w‖ ≤ 1
        rw [antiPolyBasis_apply, norm_pow, norm_star, Circle.norm_coe, one_pow])
      (lipschitzWith_antiPolyBasis n)).memHolder

@[simp, grind =]
theorem antiPolyBasisHolder_apply (n : ℕ) (β : ℝ≥0) (hβ : β ≤ 1) (w : Circle) :
    antiPolyBasisHolder n β hβ w = antiPolyBasis n w :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ w

/-- `antiPolyBasis n` promoted to `CircleC1Holder β` for `β ≤ 1`, with circle derivative
`-(n : ℝ) • antiPolyBasisHolder (n + 1) β hβ`. -/
def antiPolyBasisC1 (n : ℕ) (β : ℝ≥0) (hβ : β ≤ 1) : CircleC1Holder β where
  toHolder := antiPolyBasisHolder n β hβ
  circleDeriv := (-(n : ℝ)) • antiPolyBasisHolder (n + 1) β hβ
  hasDerivAt_lift := fun θ ↦ by
    have hd := hasDerivAt_cexp_int_mul_sym (-(n : ℤ)) θ
    have hfun : (fun t : ℝ ↦ antiPolyBasisHolder n β hβ (Circle.exp t)) =
        fun t : ℝ ↦ Complex.exp (((-(n : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := funext fun t ↦ by
      rw [antiPolyBasisHolder_apply, antiPolyBasis_exp]; push_cast; ring_nf
    have hval : Complex.I * (Circle.exp θ : ℂ) *
        ((-(n : ℝ) • antiPolyBasisHolder (n + 1) β hβ) (Circle.exp θ)) =
        (((-(n : ℤ) : ℤ) : ℂ) * Complex.I *
          Complex.exp (((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
      rw [TauCeti.HolderSpace.smul_apply, antiPolyBasisHolder_apply, antiPolyBasis_exp,
        Circle.coe_exp, Complex.real_smul]
      push_cast
      have hexp : (θ : ℂ) * Complex.I + -(((n : ℂ) + 1) * (θ : ℂ) * Complex.I) =
          -(n : ℂ) * (θ : ℂ) * Complex.I := by ring
      calc Complex.I * Complex.exp ((θ : ℂ) * Complex.I) *
            (-(n : ℂ) * Complex.exp (-(((n : ℂ) + 1) * (θ : ℂ) * Complex.I)))
          = -(n : ℂ) * Complex.I *
            (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp (-(((n : ℂ) + 1) * (θ : ℂ) * Complex.I))) := by ring
        _ = -(n : ℂ) * Complex.I * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
              rw [← Complex.exp_add, hexp]
    rw [hfun, hval]; exact hd

@[simp, grind =]
theorem antiPolyBasisC1_apply (n : ℕ) (β : ℝ≥0) (hβ : β ≤ 1) (w : Circle) :
    antiPolyBasisC1 n β hβ w = antiPolyBasis n w :=
  antiPolyBasisHolder_apply n β hβ w

theorem circleDeriv_antiPolyBasisC1 (n : ℕ) (β : ℝ≥0) (hβ : β ≤ 1) :
    (antiPolyBasisC1 n β hβ).circleDeriv =
      (-(n : ℝ)) • antiPolyBasisHolder (n + 1) β hβ := by rfl

@[simp]
theorem circleDeriv_antiPolyBasisC1_apply (n : ℕ) (β : ℝ≥0) (hβ : β ≤ 1) (w : Circle) :
    (antiPolyBasisC1 n β hβ).circleDeriv w = -(n : ℂ) * antiPolyBasis (n + 1) w := by
  rw [circleDeriv_antiPolyBasisC1, TauCeti.HolderSpace.smul_apply, antiPolyBasisHolder_apply,
    Complex.real_smul]
  push_cast; ring

@[simp]
theorem circleFourierCoeff_antiPolyBasis (n : ℕ) (k : ℤ) :
    circleFourierCoeff (antiPolyBasis n) k = if k = -(n : ℤ) then 1 else 0 := by
  rw [show antiPolyBasis n = fun w : Circle ↦ (w : ℂ) ^ (-(n : ℤ)) from
    funext (antiPolyBasis_eq_zpow n), circleFourierCoeff_zpow]

end BasisFunctions

/-! ### 2. Closed Symmetric Fourier Subspaces -/

section SymmetricSubspaces

private theorem coe_zero_c1 {β : ℝ≥0} : (⇑(0 : CircleC1Holder β) : Circle → ℂ) = 0 :=
  funext fun w ↦ CircleC1Holder.zero_apply w

private theorem coe_add_c1 {β : ℝ≥0} (f g : CircleC1Holder β) :
    (⇑(f + g : CircleC1Holder β) : Circle → ℂ) = (f : Circle → ℂ) + g :=
  funext fun w ↦ CircleC1Holder.add_apply f g w

private theorem coe_smul_c1 {β : ℝ≥0} (r : ℝ) (f : CircleC1Holder β) :
    (⇑(r • f : CircleC1Holder β) : Circle → ℂ) = (r : ℂ) • (f : Circle → ℂ) :=
  funext fun w ↦ by rw [CircleC1Holder.smul_apply, Complex.real_smul]; rfl

/-- Closed `ℝ`-subspace `X^{1+β}` of `CircleC1Holder β` consisting of anti-analytic functions
(`circleFourierCoeff f k = 0` for `k > 0`) with real non-positive Fourier coefficients
(`(circleFourierCoeff f (-n)).im = 0` for `n : ℕ`). -/
def antiAnalyticReal (β : ℝ≥0) : Submodule ℝ (CircleC1Holder β) where
  carrier := {f | (∀ k : ℤ, 0 < k → circleFourierCoeff f k = 0) ∧
    (∀ n : ℕ, (circleFourierCoeff f (-(n : ℤ))).im = 0)}
  zero_mem' := ⟨fun _ _ ↦ by rw [coe_zero_c1, circleFourierCoeff_zero],
    fun _ ↦ by rw [coe_zero_c1, circleFourierCoeff_zero, Complex.zero_im]⟩
  add_mem' := fun {f g} hf hg ↦
    ⟨fun k hk ↦ by rw [coe_add_c1, circleFourierCoeff_add f.continuous g.continuous k, hf.1 k hk,
        hg.1 k hk, add_zero],
    fun n ↦ by rw [coe_add_c1, circleFourierCoeff_add f.continuous g.continuous (-(n : ℤ)),
      Complex.add_im, hf.2 n, hg.2 n, add_zero]⟩
  smul_mem' := fun r {f} hf ↦
    ⟨fun k hk ↦ by rw [coe_smul_c1, circleFourierCoeff_smul, hf.1 k hk, mul_zero],
    fun n ↦ by rw [coe_smul_c1, circleFourierCoeff_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hf.2 n, mul_zero, zero_mul, add_zero]⟩

@[simp, grind =]
theorem mem_antiAnalyticReal_iff {β : ℝ≥0} {f : CircleC1Holder β} :
    f ∈ antiAnalyticReal β ↔
      (∀ k : ℤ, 0 < k → circleFourierCoeff f k = 0) ∧
      (∀ n : ℕ, (circleFourierCoeff f (-(n : ℤ))).im = 0) := by rfl

/-- `antiAnalyticReal β` is closed in `CircleC1Holder β`. -/
theorem isClosed_antiAnalyticReal (β : ℝ≥0) :
    IsClosed (antiAnalyticReal β : Set (CircleC1Holder β)) := by
  let coeffR : ℤ → CircleC1Holder β →L[ℝ] ℂ := fun k ↦
    ((circleFourierCoeffCLM (β := β) k).comp CircleC1Holder.valueL).restrictScalars ℝ
  have hset : (antiAnalyticReal β : Set (CircleC1Holder β)) =
      (⋂ k : ℤ, ⋂ (_ : 0 < k), coeffR k ⁻¹' {0}) ∩
        (⋂ n : ℕ, (Complex.imCLM.comp (coeffR (-(n : ℤ)))) ⁻¹' {0}) := by
    ext f
    simp only [SetLike.mem_coe, mem_antiAnalyticReal_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.comp_apply, circleFourierCoeffCLM_apply, CircleC1Holder.valueL_apply,
      Complex.imCLM_apply, coeffR]
    rfl
  rw [hset]
  exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (ContinuousLinearMap.continuous _)).inter
    (isClosed_iInter fun _ ↦ isClosed_singleton.preimage (ContinuousLinearMap.continuous _))

instance instCompleteSpaceAntiAnalyticReal (β : ℝ≥0) : CompleteSpace (antiAnalyticReal β) :=
  (isClosed_antiAnalyticReal β).completeSpace_coe

/-- Every `antiPolyBasisC1 n β hβ` lies in `antiAnalyticReal β`. -/
theorem antiPolyBasisC1_mem_antiAnalyticReal (n : ℕ) (β : ℝ≥0) (hβ : β ≤ 1) :
    antiPolyBasisC1 n β hβ ∈ antiAnalyticReal β := by
  rw [mem_antiAnalyticReal_iff,
    show (⇑(antiPolyBasisC1 n β hβ) : Circle → ℂ) = antiPolyBasis n from
      funext (antiPolyBasisC1_apply n β hβ)]
  refine ⟨fun k hk ↦ ?_, fun m ↦ ?_⟩
  · rw [circleFourierCoeff_antiPolyBasis, ite_eq_right_iff.mpr (by omega)]
  · rw [circleFourierCoeff_antiPolyBasis]; split_ifs <;> simp

/-- Every `f ∈ antiAnalyticReal β` satisfies conjugation symmetry `f w⁻¹ = star (f w)`. -/
theorem apply_star_eq_star {β : ℝ≥0} {f : CircleC1Holder β}
    (hf : f ∈ antiAnalyticReal β) (w : Circle) : f w⁻¹ = star (f w) := by
  rw [mem_antiAnalyticReal_iff] at hf
  let g : C(AddCircle (2 * Real.pi), ℂ) := ⟨fun x ↦ f (AddCircle.toCircle x),
    f.continuous.comp AddCircle.continuous_toCircle⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) k =
      star (fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) k) := fun k ↦ by
    have hk : fourierCoeff (g : AddCircle (2 * Real.pi) → ℂ) k = circleFourierCoeff f k := by
      simpa [g] using (circleFourierCoeff_eq_fourierCoeff f k).symm
    rw [hk]
    rcases le_or_gt k 0 with hk0 | hkpos
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk0)
      rw [show k = -(n : ℤ) by omega, Complex.star_def, Complex.conj_eq_iff_im.mpr (hf.2 n)]
    · rw [hf.1 k hkpos, star_zero]
  have hces : ∀ (N : ℕ) (θ : ℝ),
      AddCircle.circleCesaroMean N (g : AddCircle (2 * Real.pi) → ℂ)
        (-(θ : AddCircle (2 * Real.pi))) =
      star (AddCircle.circleCesaroMean N (g : AddCircle (2 * Real.pi) → ℂ)
        (θ : AddCircle (2 * Real.pi))) := fun N θ ↦ by
    rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.circleCesaroMean_eq_sum, star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfour : fourier (T := 2 * Real.pi) k (-(θ : AddCircle (2 * Real.pi))) =
        star (fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi))) := by
      rw [← QuotientAddGroup.mk_neg, fourier_two_pi_coe_sym, fourier_two_pi_coe_sym,
        Complex.star_def, ← Complex.exp_conj]
      congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [show (starRingEnd ℂ) (k : ℂ) = (k : ℂ) by exact_mod_cast Complex.conj_ofReal (k : ℝ)]
      push_cast; ring
    simp only [smul_eq_mul, star_mul, hfour, ← hcoeff k, Complex.star_def, Complex.conj_ofReal]
    ring
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  have hlim := AddCircle.tendstoUniformly_circleCesaroMean g
  have ht1 := hlim.tendsto_at (-((θ : ℝ) : AddCircle (2 * Real.pi)))
  have ht2 := (continuous_star.continuousAt.tendsto).comp
    (hlim.tendsto_at (θ : AddCircle (2 * Real.pi)))
  simp_rw [hces] at ht1
  have huniq := tendsto_nhds_unique ht1 ht2
  have hg1 : g (-((θ : ℝ) : AddCircle (2 * Real.pi))) = f (Circle.exp θ)⁻¹ := by
    change f (AddCircle.toCircle (-((θ : ℝ) : AddCircle (2 * Real.pi)))) = f (Circle.exp θ)⁻¹
    rw [AddCircle.toCircle_neg, AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
  have hg2 : g (θ : AddCircle (2 * Real.pi)) = f (Circle.exp θ) := by
    change f (AddCircle.toCircle (θ : AddCircle (2 * Real.pi))) = f (Circle.exp θ)
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
  rwa [hg1, hg2] at huniq

/-- Closed `ℝ`-subspace `Y^β` of `CircleHolder β` consisting of real-valued functions that are
odd under circle inversion `w ↦ w⁻¹`. -/
def oddRealImag (β : ℝ≥0) : Submodule ℝ (CircleHolder β) where
  carrier := {g | (∀ w : Circle, (g w).im = 0) ∧ (∀ w : Circle, g w⁻¹ = -g w)}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' := fun {f g} hf hg ↦
    ⟨fun w ↦ by simp [hf.1 w, hg.1 w], fun w ↦ by simp [hf.2 w, hg.2 w]; ring⟩
  smul_mem' := fun r {f} hf ↦ ⟨fun w ↦ by simp [hf.1 w], fun w ↦ by simp [hf.2 w]⟩

@[simp, grind =]
theorem mem_oddRealImag_iff {β : ℝ≥0} {g : CircleHolder β} :
    g ∈ oddRealImag β ↔ (∀ w : Circle, (g w).im = 0) ∧ (∀ w : Circle, g w⁻¹ = -g w) := by rfl

/-- `oddRealImag β` is closed in `CircleHolder β`. -/
theorem isClosed_oddRealImag (β : ℝ≥0) :
    IsClosed (oddRealImag β : Set (CircleHolder β)) := by
  have hset : (oddRealImag β : Set (CircleHolder β)) =
      (⋂ w : Circle, (Complex.imCLM.comp (TauCeti.HolderSpace.evalCLM w)) ⁻¹' {0}) ∩
        (⋂ w : Circle, (TauCeti.HolderSpace.evalCLM (α := β) (Y := ℂ) w⁻¹ +
          TauCeti.HolderSpace.evalCLM (α := β) (Y := ℂ) w) ⁻¹' {0}) := by
    ext g; simp [add_eq_zero_iff_eq_neg]
  rw [hset]
  exact (isClosed_iInter fun _ ↦ isClosed_singleton.preimage
      (ContinuousLinearMap.continuous _)).inter
    (isClosed_iInter fun _ ↦ isClosed_singleton.preimage (ContinuousLinearMap.continuous _))

instance instCompleteSpaceOddRealImag (β : ℝ≥0) : CompleteSpace (oddRealImag β) :=
  (isClosed_oddRealImag β).completeSpace_coe

/-- Every `sineBasisHolder n β hβ` lies in `oddRealImag β`. -/
theorem sineBasisHolder_mem_oddRealImag (n : ℕ) (β : ℝ≥0) (hβ : β ≤ 1) :
    sineBasisHolder n β hβ ∈ oddRealImag β := by
  rw [mem_oddRealImag_iff]
  refine ⟨fun w ↦ by simp, fun w ↦ ?_⟩
  rw [sineBasisHolder_apply, sineBasisHolder_apply, sineBasis_apply, sineBasis_apply,
    Circle.coe_inv_eq_conj, ← Complex.star_def, ← star_pow, Complex.star_def, Complex.conj_im,
    Complex.ofReal_neg]

/-- Oddness under inversion forces `circleFourierCoeff g (-k) = -circleFourierCoeff g k`. -/
theorem circleFourierCoeff_neg_of_mem_oddRealImag {β : ℝ≥0} {g : CircleHolder β}
    (hg : g ∈ oddRealImag β) (k : ℤ) :
    circleFourierCoeff g (-k) = -circleFourierCoeff g k := by
  rw [mem_oddRealImag_iff] at hg
  rw [← circleFourierCoeff_inv, show (fun w : Circle ↦ g w⁻¹) = -(g : Circle → ℂ) from
    funext fun w ↦ hg.2 w, circleFourierCoeff_neg_fun]

/-- Every `g ∈ oddRealImag β` has vanishing zeroth Fourier mode `circleFourierCoeff g 0 = 0`. -/
theorem circleFourierCoeff_zero_of_mem_oddRealImag {β : ℝ≥0} {g : CircleHolder β}
    (hg : g ∈ oddRealImag β) : circleFourierCoeff g 0 = 0 := by
  have h0 := circleFourierCoeff_neg_of_mem_oddRealImag hg 0
  rw [neg_zero] at h0
  exact CharZero.eq_neg_self_iff.mp h0

/-- Real-valuedness and oddness force every Fourier coefficient of `g ∈ oddRealImag β` to be
purely imaginary: `(circleFourierCoeff g k).re = 0`. -/
theorem re_circleFourierCoeff_of_mem_oddRealImag {β : ℝ≥0} {g : CircleHolder β}
    (hg : g ∈ oddRealImag β) (k : ℤ) : (circleFourierCoeff g k).re = 0 := by
  have hneg := circleFourierCoeff_neg_of_mem_oddRealImag hg k
  rw [mem_oddRealImag_iff] at hg
  have h1 := circleFourierCoeff_star (g : Circle → ℂ) k
  rw [show (fun w : Circle ↦ star (g w)) = g from
    funext fun w ↦ Complex.conj_eq_iff_im.mpr (hg.1 w), hneg, star_neg] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
  linarith

/-- Closed `m`-fold rotationally equivariant subspace `X_m^{1+β} ⊆ X^{1+β}` of `CircleC1Holder β`,
characterized by `f ∈ antiAnalyticReal β` and vanishing Fourier coefficients whenever
`¬ ((m : ℤ) ∣ k - 1)` (equivalently `f (e^{2πi/m} w) = e^{2πi/m} f w` for `m ≠ 0`). -/
def antiAnalyticRealFold (β : ℝ≥0) (m : ℕ) : Submodule ℝ (CircleC1Holder β) where
  carrier := {f | f ∈ antiAnalyticReal β ∧
    ∀ k : ℤ, ¬ ((m : ℤ) ∣ k - 1) → circleFourierCoeff f k = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ by rw [coe_zero_c1, circleFourierCoeff_zero]⟩
  add_mem' := fun {f g} hf hg ↦
    ⟨Submodule.add_mem _ hf.1 hg.1, fun k hk ↦ by
      rw [coe_add_c1, circleFourierCoeff_add f.continuous g.continuous k, hf.2 k hk, hg.2 k hk,
        add_zero]⟩
  smul_mem' := fun r {f} hf ↦
    ⟨Submodule.smul_mem _ r hf.1, fun k hk ↦ by
      rw [coe_smul_c1, circleFourierCoeff_smul, hf.2 k hk, mul_zero]⟩

@[simp, grind =]
theorem mem_antiAnalyticRealFold_iff {β : ℝ≥0} {m : ℕ} {f : CircleC1Holder β} :
    f ∈ antiAnalyticRealFold β m ↔
      f ∈ antiAnalyticReal β ∧ ∀ k : ℤ, ¬ ((m : ℤ) ∣ k - 1) → circleFourierCoeff f k = 0 := by
  rfl

/-- `antiAnalyticRealFold β m` is closed in `CircleC1Holder β`. -/
theorem isClosed_antiAnalyticRealFold (β : ℝ≥0) (m : ℕ) :
    IsClosed (antiAnalyticRealFold β m : Set (CircleC1Holder β)) := by
  let coeffR : ℤ → CircleC1Holder β →L[ℝ] ℂ := fun k ↦
    ((circleFourierCoeffCLM (β := β) k).comp CircleC1Holder.valueL).restrictScalars ℝ
  have hset : (antiAnalyticRealFold β m : Set (CircleC1Holder β)) =
      (antiAnalyticReal β : Set (CircleC1Holder β)) ∩
        ⋂ k : ℤ, ⋂ (_ : ¬ ((m : ℤ) ∣ k - 1)), coeffR k ⁻¹' {0} := by
    ext f
    simp only [SetLike.mem_coe, mem_antiAnalyticRealFold_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.comp_apply, circleFourierCoeffCLM_apply, CircleC1Holder.valueL_apply,
      coeffR]
    rfl
  rw [hset]
  exact (isClosed_antiAnalyticReal β).inter
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (ContinuousLinearMap.continuous _))

instance instCompleteSpaceAntiAnalyticRealFold (β : ℝ≥0) (m : ℕ) :
    CompleteSpace (antiAnalyticRealFold β m) :=
  (isClosed_antiAnalyticRealFold β m).completeSpace_coe

private theorem exp_two_pi_div_mul_eq_one_iff {m : ℕ} (hm : m ≠ 0) (j : ℤ) :
    Complex.exp ((j : ℂ) * ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 ↔
      (m : ℤ) ∣ j := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨q, hq⟩; refine ⟨q, ?_⟩
    have hre : (j : ℝ) * (2 * Real.pi / m) = q * (2 * Real.pi) := by
      have h := congrArg Complex.im hq; simpa using h
    have hR : (j : ℝ) = (m : ℝ) * q := by field_simp [hmR, Real.two_pi_pos.ne'] at hre ⊢; linarith
    exact_mod_cast hR
  · rintro ⟨q, rfl⟩; refine ⟨q, ?_⟩; push_cast; field_simp [hmR]

/-- For `m ≠ 0`, `f ∈ antiAnalyticRealFold β m` is equivalent to `f ∈ antiAnalyticReal β`
together with `m`-fold equivariance `f (exp (2πi/m) * w) = exp (2πi/m) * f w`. -/
theorem mem_antiAnalyticRealFold_iff_rotate {β : ℝ≥0} {m : ℕ} (hm : m ≠ 0) {f : CircleC1Holder β} :
    f ∈ antiAnalyticRealFold β m ↔
      f ∈ antiAnalyticReal β ∧
      ∀ w : Circle, f (Circle.exp (2 * Real.pi / m) * w) =
        (Circle.exp (2 * Real.pi / m) : ℂ) * f w := by
  let α : ℝ := 2 * Real.pi / m
  let g₁ : Circle → ℂ := fun w ↦ f (Circle.exp α * w)
  let g₂ : Circle → ℂ := fun w ↦ -((Circle.exp α : ℂ) * f w)
  have hg₁ : Continuous g₁ := f.continuous.comp (continuous_const.mul continuous_id)
  have hg₂ : Continuous g₂ := (continuous_const.mul f.continuous).neg
  have hcoeff : ∀ k : ℤ, circleFourierCoeff (g₁ + g₂) k =
      (Circle.exp α : ℂ) *
        (Complex.exp (((k - 1 : ℤ) : ℂ) * (α : ℂ) * Complex.I) - 1) *
        circleFourierCoeff f k := fun k ↦ by
    rw [circleFourierCoeff_add hg₁ hg₂ k]
    have hg₂_eq : g₂ = -((Circle.exp α : ℂ) • (f : Circle → ℂ)) := funext fun w ↦ by simp [g₂]
    rw [hg₂_eq, circleFourierCoeff_neg_fun, circleFourierCoeff_smul]
    dsimp only [g₁]
    rw [circleFourierCoeff_rotate, Circle.coe_exp,
      show Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I) =
        Complex.exp ((α : ℂ) * Complex.I) *
          Complex.exp (((k - 1 : ℤ) : ℂ) * (α : ℂ) * Complex.I) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  refine ⟨fun hf ↦ ⟨hf.1, fun w ↦ ?_⟩, fun ⟨hf1, hrot⟩ ↦ ⟨hf1, fun k hk ↦ ?_⟩⟩
  · have hzero : ∀ k : ℤ, circleFourierCoeff (g₁ + g₂) k = 0 := fun k ↦ by
      rw [hcoeff k]
      by_cases hdiv : (m : ℤ) ∣ k - 1
      · rw [(exp_two_pi_div_mul_eq_one_iff hm (k - 1)).mpr hdiv, sub_self, mul_zero, zero_mul]
      · rw [hf.2 k hdiv, mul_zero]
    have h0 := congrFun (eq_zero_of_forall_circleFourierCoeff_eq_zero (hg₁.add hg₂) hzero) w
    dsimp only [Pi.add_apply, Pi.zero_apply, g₁, g₂, α] at h0
    exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  · have hdiff0 : g₁ + g₂ = 0 := funext fun w ↦ by
      dsimp only [g₁, g₂, α]; rw [Pi.add_apply, Pi.zero_apply, hrot w, add_neg_cancel]
    have h0 := hcoeff k
    rw [hdiff0, circleFourierCoeff_zero] at h0
    have hne : (Circle.exp α : ℂ) *
        (Complex.exp (((k - 1 : ℤ) : ℂ) * (α : ℂ) * Complex.I) - 1) ≠ 0 :=
      mul_ne_zero (Circle.coe_ne_zero _)
        (sub_ne_zero.mpr fun he ↦ hk ((exp_two_pi_div_mul_eq_one_iff hm (k - 1)).mp he))
    exact (mul_eq_zero.mp h0.symm).resolve_left hne

/-- Closed `m`-fold rotationally invariant subspace `Y_m^β ⊆ Y^β` of `CircleHolder β`. -/
def oddRealImagFold (β : ℝ≥0) (m : ℕ) : Submodule ℝ (CircleHolder β) where
  carrier := {g | g ∈ oddRealImag β ∧
    ∀ w : Circle, g (Circle.exp (2 * Real.pi / m) * w) = g w}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ by simp⟩
  add_mem' := fun {f g} hf hg ↦ ⟨Submodule.add_mem _ hf.1 hg.1, fun w ↦ by simp [hf.2 w, hg.2 w]⟩
  smul_mem' := fun r {g} hg ↦ ⟨Submodule.smul_mem _ r hg.1, fun w ↦ by simp [hg.2 w]⟩

@[simp, grind =]
theorem mem_oddRealImagFold_iff {β : ℝ≥0} {m : ℕ} {g : CircleHolder β} :
    g ∈ oddRealImagFold β m ↔
      g ∈ oddRealImag β ∧ ∀ w : Circle, g (Circle.exp (2 * Real.pi / m) * w) = g w := by rfl

/-- `oddRealImagFold β m` is closed in `CircleHolder β`. -/
theorem isClosed_oddRealImagFold (β : ℝ≥0) (m : ℕ) :
    IsClosed (oddRealImagFold β m : Set (CircleHolder β)) := by
  have hset : (oddRealImagFold β m : Set (CircleHolder β)) =
      (oddRealImag β : Set (CircleHolder β)) ∩
        ⋂ w : Circle, (TauCeti.HolderSpace.evalCLM (α := β) (Y := ℂ)
          (Circle.exp (2 * Real.pi / m) * w) -
          TauCeti.HolderSpace.evalCLM (α := β) (Y := ℂ) w) ⁻¹' {0} := by
    ext g; simp [sub_eq_zero]
  rw [hset]
  exact (isClosed_oddRealImag β).inter
    (isClosed_iInter fun _ ↦ isClosed_singleton.preimage (ContinuousLinearMap.continuous _))

instance instCompleteSpaceOddRealImagFold (β : ℝ≥0) (m : ℕ) :
    CompleteSpace (oddRealImagFold β m) :=
  (isClosed_oddRealImagFold β m).completeSpace_coe

/-- For `m ≠ 0`, every `g ∈ oddRealImagFold β m` has vanishing Fourier modes whenever
`¬ ((m : ℤ) ∣ k)`. -/
theorem circleFourierCoeff_eq_zero_of_mem_oddRealImagFold {β : ℝ≥0} {m : ℕ} (hm : m ≠ 0)
    {g : CircleHolder β} (hg : g ∈ oddRealImagFold β m) {k : ℤ} (hk : ¬ ((m : ℤ) ∣ k)) :
    circleFourierCoeff g k = 0 := by
  let α : ℝ := 2 * Real.pi / m
  have h0 := congrArg (fun φ ↦ circleFourierCoeff φ k) (funext fun w ↦ hg.2 w)
  rw [circleFourierCoeff_rotate] at h0
  have hdiff : (Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I) - 1) * circleFourierCoeff g k = 0 :=
    by linear_combination h0
  have hne : Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun he ↦ hk ((exp_two_pi_div_mul_eq_one_iff hm k).mp he)
  exact (mul_eq_zero.mp hdiff).resolve_left hne

/-- Characterization of `oddRealImagFold β m` (`m ≠ 0`) by Fourier support `m ∣ k`. -/
theorem mem_oddRealImagFold_iff_fourierCoeff {β : ℝ≥0} {m : ℕ} (hm : m ≠ 0)
    {g : CircleHolder β} :
    g ∈ oddRealImagFold β m ↔
      g ∈ oddRealImag β ∧ ∀ k : ℤ, ¬ ((m : ℤ) ∣ k) → circleFourierCoeff g k = 0 := by
  refine ⟨fun hg ↦ ⟨hg.1, fun k hk ↦ circleFourierCoeff_eq_zero_of_mem_oddRealImagFold hm hg hk⟩,
    fun ⟨hg1, hsupp⟩ ↦ ⟨hg1, fun w ↦ ?_⟩⟩
  let α : ℝ := 2 * Real.pi / m
  let g₁ : Circle → ℂ := fun z ↦ g (Circle.exp α * z)
  let g₂ : Circle → ℂ := -(g : Circle → ℂ)
  have hg₁ : Continuous g₁ := g.continuous.comp (continuous_const.mul continuous_id)
  have hg₂ : Continuous g₂ := g.continuous.neg
  have hzero : ∀ k : ℤ, circleFourierCoeff (g₁ + g₂) k = 0 := fun k ↦ by
    rw [circleFourierCoeff_add hg₁ hg₂ k]
    dsimp only [g₁, g₂]
    rw [circleFourierCoeff_neg_fun, circleFourierCoeff_rotate]
    by_cases hdiv : (m : ℤ) ∣ k
    · rw [(exp_two_pi_div_mul_eq_one_iff hm k).mpr hdiv, one_mul, add_neg_cancel]
    · rw [hsupp k hdiv, mul_zero, neg_zero, add_zero]
  have h0 := congrFun (eq_zero_of_forall_circleFourierCoeff_eq_zero (hg₁.add hg₂) hzero) w
  exact sub_eq_zero.mp (by simpa [g₁, g₂, sub_eq_add_neg] using h0)

end SymmetricSubspaces

/-! ### 3. Coordinate Inclusion and Positive/Negative Symmetry Witnesses -/

section Witnesses

/-- Positive witness: `antiPolyBasisC1 2 β hβ` belongs to `antiAnalyticRealFold β 3`. -/
theorem antiPolyBasisC1_two_mem_antiAnalyticRealFold_three (β : ℝ≥0) (hβ : β ≤ 1) :
    antiPolyBasisC1 2 β hβ ∈ antiAnalyticRealFold β 3 := by
  rw [mem_antiAnalyticRealFold_iff]
  refine ⟨antiPolyBasisC1_mem_antiAnalyticReal 2 β hβ, fun k hk ↦ ?_⟩
  rw [show (⇑(antiPolyBasisC1 2 β hβ) : Circle → ℂ) = antiPolyBasis 2 from
    funext (antiPolyBasisC1_apply 2 β hβ), circleFourierCoeff_antiPolyBasis]
  split_ifs with hkm
  · exfalso; apply hk; rw [hkm]; exact ⟨-1, by norm_num⟩
  · rfl

/-- Positive witness: `sineBasisHolder 3 β hβ` belongs to `oddRealImagFold β 3`. -/
theorem sineBasisHolder_three_mem_oddRealImagFold_three (β : ℝ≥0) (hβ : β ≤ 1) :
    sineBasisHolder 3 β hβ ∈ oddRealImagFold β 3 := by
  rw [mem_oddRealImagFold_iff]
  refine ⟨sineBasisHolder_mem_oddRealImag 3 β hβ, fun w ↦ ?_⟩
  rw [sineBasisHolder_apply, sineBasisHolder_apply, sineBasis_apply, sineBasis_apply,
    Circle.coe_mul, mul_pow, ← Circle.coe_pow]
  have hcube : Circle.exp (2 * Real.pi / (3 : ℕ)) ^ 3 = 1 := by
    rw [← Circle.exp_natCast_mul]
    norm_cast
    rw [mul_div_cancel₀ _ (by norm_num), Circle.exp_two_pi]
  rw [hcube, Circle.coe_one, one_mul]

/-- Negative witness: the constant function `1` does not belong to `oddRealImag β`. -/
theorem const_one_not_mem_oddRealImag (β : ℝ≥0) :
    TauCeti.HolderSpace.const (α := β) (X := Circle) (1 : ℂ) ∉ oddRealImag β := by
  intro h
  rw [mem_oddRealImag_iff] at h
  have h1 := h.2 1
  simp only [inv_one, TauCeti.HolderSpace.const_apply] at h1
  norm_num at h1

private theorem lipschitzWith_coe_circle : LipschitzWith 1 (fun w : Circle ↦ (w : ℂ)) :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by
    change dist (z : ℂ) (w : ℂ) ≤ (1 : ℝ≥0) * dist (z : ℂ) (w : ℂ); simp

/-- The coordinate inclusion `w ↦ (w : ℂ)` as an element of `CircleC1Holder β` (`β ≤ 1`),
with `circleDeriv = const 1`. -/
def idCircleC1 (β : ℝ≥0) (hβ : β ≤ 1) : CircleC1Holder β where
  toHolder := TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨fun w : Circle ↦ (w : ℂ), continuous_subtype_val⟩)
    (TauCeti.holderWith_of_lipschitzWith hβ zero_le_one
      (fun w ↦ by simp) lipschitzWith_coe_circle).memHolder
  circleDeriv := TauCeti.HolderSpace.const 1
  hasDerivAt_lift := fun θ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
      simpa [mul_comm] using
        ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
    convert hd using 1
    · funext t; exact TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ (Circle.exp t)
    · rw [TauCeti.HolderSpace.const_apply, mul_one, Circle.coe_exp]

@[simp, grind =]
theorem idCircleC1_apply (β : ℝ≥0) (hβ : β ≤ 1) (w : Circle) :
    idCircleC1 β hβ w = (w : ℂ) :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ w

@[simp]
theorem circleDeriv_idCircleC1 (β : ℝ≥0) (hβ : β ≤ 1) :
    (idCircleC1 β hβ).circleDeriv = TauCeti.HolderSpace.const 1 := by rfl

/-- Negative witness: `w ↦ (w : ℂ)` does not belong to `antiAnalyticReal β`. -/
theorem idCircleC1_not_mem_antiAnalyticReal (β : ℝ≥0) (hβ : β ≤ 1) :
    idCircleC1 β hβ ∉ antiAnalyticReal β := by
  intro h
  rw [mem_antiAnalyticReal_iff] at h
  have h1 := h.1 1 zero_lt_one
  have hcoe : (⇑(idCircleC1 β hβ) : Circle → ℂ) = fun w : Circle ↦ (w : ℂ) ^ (1 : ℤ) := by
    funext w; rw [idCircleC1_apply, zpow_one]
  rw [hcoe, circleFourierCoeff_zpow] at h1
  simp at h1

end Witnesses

end CircleAnalysis
