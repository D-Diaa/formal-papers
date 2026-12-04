/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.ParametrixCalculus

/-!
# Global Parameter-Dependent Parametrix and Scaling Asymptotics

Assembles the local parameter-dependent parametrix calculus (`ParametrixCalculus`) into a global
parametrix on a closed smooth manifold, together with radial frequency scaling and odd-polynomial
asymptotic vanishing.

## Main declarations

- `TauCeti.integrable_norm_add_zpow`, `TauCeti.integral_norm_add_zpow_eq`,
  `TauCeti.eq_zero_of_odd_poly_asymptotic`: radial frequency scaling and odd-polynomial vanishing.
- `TauCeti.chartInput`, `TauCeti.chartInputSchwartz`,
  `TauCeti.sum_complexSectionOfLocal_chartInput`: partition-of-unity local input sections.
- `TauCeti.globalParamSec`, `TauCeti.globalErrSec`,
  `TauCeti.laplacianPosAdd_pow_globalParamSec`: global parametrix and exact remainder identity
  `(Δ₁ + μ^{2d} · id)^N (P(μ) s) = s + E(μ) s`.
- `TauCeti.norm_toBundleL2_complexSectionOfLocal_le`: `L²` norm bound on compactly supported
  chart sections.
-/

public section

open scoped Manifold ContDiff RealInnerProductSpace FourierTransform SchwartzMap
open MeasureTheory Filter Topology Real Bundle
open PaperLib.Geometry.IndexTheory

noncomputable section

namespace TauCeti
open PaperLib.Geometry.IndexTheory

open PaperLib

/-! ### 1. Radial scaling integrals and odd-polynomial asymptotic vanishing -/

section ScalingAndAsymptotics

/-- Integrability of `ξ ↦ (‖ξ‖ + μ)^{-p}` on `ℝⁿ` for `p > n` and `μ > 0`. -/
theorem integrable_norm_add_zpow {n p : ℕ} (hp : n < p) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun ξ : CoordinateSpace n ↦ (‖ξ‖ + μ) ^ (-(p : ℤ))) := by
  have hbase : Integrable (fun ξ : CoordinateSpace n ↦ (1 + ‖ξ‖ ^ 2) ^ (-(p : ℝ) / 2)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (CoordinateSpace n)))
      (r := (p : ℝ)) (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hp)
    simpa only [neg_div] using h
  set c : ℝ := min 1 μ
  have hc : 0 < c := lt_min zero_lt_one hμ
  have hmeas : AEStronglyMeasurable (fun ξ : CoordinateSpace n ↦ (‖ξ‖ + μ) ^ (-(p : ℤ)))
      volume :=
    ((continuous_norm.add continuous_const).zpow₀ _ fun ξ ↦
        Or.inl (add_pos_of_nonneg_of_pos (norm_nonneg ξ) hμ).ne')
      |>.aestronglyMeasurable
  refine (hbase.const_mul (c ^ p)⁻¹).mono' hmeas (ae_of_all _ fun ξ ↦ ?_)
  have hpos : 0 < ‖ξ‖ + μ := by positivity
  rw [Real.norm_of_nonneg (zpow_nonneg hpos.le _), zpow_neg, zpow_natCast]
  have hc_le : c * (1 + ‖ξ‖) ≤ ‖ξ‖ + μ := by
    have h1 : c ≤ 1 := min_le_left 1 μ
    have h2 : c ≤ μ := min_le_right 1 μ
    nlinarith [norm_nonneg ξ]
  have hpow1 : (c * (1 + ‖ξ‖)) ^ p ≤ (‖ξ‖ + μ) ^ p :=
    pow_le_pow_left₀ (by positivity) hc_le p
  have hsq : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
  have hrpow : (1 + ‖ξ‖ ^ 2) ^ ((p : ℝ) / 2) ≤ (1 + ‖ξ‖) ^ p := by
    calc (1 + ‖ξ‖ ^ 2) ^ ((p : ℝ) / 2)
        ≤ ((1 + ‖ξ‖) ^ 2) ^ ((p : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hsq (by positivity)
      _ = (1 + ‖ξ‖) ^ ((2 : ℝ) * ((p : ℝ) / 2)) := by
          rw [← Real.rpow_natCast (1 + ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]
          norm_cast
      _ = (1 + ‖ξ‖) ^ p := by
          have : (2 : ℝ) * ((p : ℝ) / 2) = (p : ℝ) := by ring
          rw [this, Real.rpow_natCast]
  have hpow2 : c ^ p * (1 + ‖ξ‖ ^ 2) ^ ((p : ℝ) / 2) ≤ (‖ξ‖ + μ) ^ p := by
    rw [mul_pow] at hpow1
    exact (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans hpow1
  have hinv : ((‖ξ‖ + μ) ^ p)⁻¹ ≤ (c ^ p * (1 + ‖ξ‖ ^ 2) ^ ((p : ℝ) / 2))⁻¹ :=
    inv_anti₀ (by positivity) hpow2
  calc ((‖ξ‖ + μ) ^ p)⁻¹
      ≤ (c ^ p * (1 + ‖ξ‖ ^ 2) ^ ((p : ℝ) / 2))⁻¹ := hinv
    _ = (c ^ p)⁻¹ * ((1 + ‖ξ‖ ^ 2) ^ ((p : ℝ) / 2))⁻¹ := mul_inv _ _
    _ = (c ^ p)⁻¹ * (1 + ‖ξ‖ ^ 2) ^ (-(p : ℝ) / 2) := by
        rw [← Real.rpow_neg (by positivity), neg_div]

/-- Radial scaling identity for `∫ (‖ξ‖ + μ)^{-p} dξ` on `ℝⁿ`. -/
theorem integral_norm_add_zpow_eq {n p : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    ∫ ξ : CoordinateSpace n, (‖ξ‖ + μ) ^ (-(p : ℤ)) =
      μ ^ ((n : ℤ) - (p : ℤ)) * ∫ η : CoordinateSpace n, (‖η‖ + 1) ^ (-(p : ℤ)) := by
  have hcomp := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace n)))
    (f := fun ξ : CoordinateSpace n ↦ (‖ξ‖ + μ) ^ (-(p : ℤ))) μ
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hμ n)), smul_eq_mul] at hcomp
  have hlhs : ∫ η : CoordinateSpace n, (‖μ • η‖ + μ) ^ (-(p : ℤ)) =
      μ ^ (-(p : ℤ)) * ∫ η : CoordinateSpace n, (‖η‖ + 1) ^ (-(p : ℤ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg hμ.le, ← mul_add_one, mul_zpow]
  rw [hlhs] at hcomp
  have hmul := congrArg (fun x : ℝ ↦ μ ^ n * x) hcomp.symm
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hμ.ne'), one_mul] at hmul
  rw [hmul, ← mul_assoc, ← zpow_natCast μ n, ← zpow_add₀ hμ.ne', sub_eq_add_neg]

private theorem eq_zero_of_norm_le_const_mul_inv {z : ℂ} {C : ℝ}
    (h : ∀ μ : ℝ, 1 ≤ μ → ‖z‖ ≤ C * μ⁻¹) : z = 0 := by
  by_contra hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  set μ : ℝ := max 1 ((|C| + 1) * 2 / ‖z‖)
  have hμ1 : 1 ≤ μ := le_max_left _ _
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  have hμ2 : (|C| + 1) * 2 / ‖z‖ ≤ μ := le_max_right _ _
  have hbound := h μ hμ1
  have h1 : ‖z‖ * μ ≤ C := by
    have := mul_le_mul_of_nonneg_right hbound hμpos.le
    rwa [inv_mul_cancel_right₀ hμpos.ne'] at this
  have h2 : (|C| + 1) * 2 ≤ ‖z‖ * μ := by
    have := mul_le_mul_of_nonneg_left hμ2 hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  linarith [le_abs_self C, abs_nonneg C]

/-- If `n` is odd and `c = ∑_{l=0}^n μ^{n-l} a_l + O(μ⁻¹)` as `μ → ∞` with `a_l = 0` for all
odd `l`, then `c = 0`. -/
theorem eq_zero_of_odd_poly_asymptotic {n : ℕ} (hodd : Odd n) {c : ℂ}
    (a : Fin (n + 1) → ℂ) (ha_odd : ∀ l : Fin (n + 1), Odd l.1 → a l = 0)
    (hasymp : ∃ C : ℝ, ∀ μ : ℝ, 1 ≤ μ →
      ‖c - ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)‖ ≤ C * μ⁻¹) :
    c = 0 := by
  obtain ⟨C, hC⟩ := hasymp
  have ha_lt : ∀ k : ℕ, (hk : k < n) → a ⟨k, Nat.lt_succ_of_lt hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      refine eq_zero_of_norm_le_const_mul_inv (C := |C| + ‖c‖ + ∑ l : Fin (n + 1), ‖a l‖) ?_
      intro μ hμ
      have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
      set kFin : Fin (n + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
      have hsplit : ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l) =
          (((μ ^ (n - k) : ℝ) : ℂ) * a kFin) +
            ∑ l ∈ Finset.univ.erase kFin, (((μ ^ (n - l.1) : ℝ) : ℂ) * a l) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ kFin)).symm
      have hdom : ‖(((μ ^ (n - k) : ℝ) : ℂ) * a kFin)‖ ≤
          ‖c - ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)‖ + ‖c‖ +
            ‖∑ l ∈ Finset.univ.erase kFin, (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)‖ := by
        have hEq : (((μ ^ (n - k) : ℝ) : ℂ) * a kFin) =
            -(c - ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)) + c +
              -(∑ l ∈ Finset.univ.erase kFin, (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)) := by
          rw [hsplit]; ring
        rw [hEq]
        calc ‖-(c - ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)) + c +
                -(∑ l ∈ Finset.univ.erase kFin, (((μ ^ (n - l.1) : ℝ) : ℂ) * a l))‖
            ≤ ‖-(c - ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)) + c‖ +
                ‖-(∑ l ∈ Finset.univ.erase kFin, (((μ ^ (n - l.1) : ℝ) : ℂ) * a l))‖ :=
              norm_add_le _ _
          _ ≤ (‖-(c - ∑ l : Fin (n + 1), (((μ ^ (n - l.1) : ℝ) : ℂ) * a l))‖ + ‖c‖) +
                ‖-(∑ l ∈ Finset.univ.erase kFin, (((μ ^ (n - l.1) : ℝ) : ℂ) * a l))‖ := by
              gcongr; exact norm_add_le _ _
          _ = _ := by simp only [norm_neg]
      have htail : ‖∑ l ∈ Finset.univ.erase kFin, (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)‖ ≤
          μ ^ (n - k - 1) * ∑ l : Fin (n + 1), ‖a l‖ := by
        calc ‖∑ l ∈ Finset.univ.erase kFin, (((μ ^ (n - l.1) : ℝ) : ℂ) * a l)‖
            ≤ ∑ l ∈ Finset.univ.erase kFin, ‖(((μ ^ (n - l.1) : ℝ) : ℂ) * a l)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ l ∈ Finset.univ.erase kFin, μ ^ (n - k - 1) * ‖a l‖ := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              have hne : l.1 ≠ k := fun h ↦ (Finset.mem_erase.1 hl).1 (Fin.ext h)
              by_cases hlt : l.1 < k
              · have ha0 : a l = 0 := ih l.1 hlt (lt_trans hlt hk)
                simp [ha0]
              · have hgt : k < l.1 := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
                have hexp : n - l.1 ≤ n - k - 1 := by omega
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hμpos.le _)]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hμ hexp) (norm_nonneg _)
          _ = μ ^ (n - k - 1) * ∑ l ∈ Finset.univ.erase kFin, ‖a l‖ :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ μ ^ (n - k - 1) * ∑ l : Fin (n + 1), ‖a l‖ := by
              gcongr
              exact Finset.subset_univ _
      have hpow_ge : 1 ≤ μ ^ (n - k - 1) := one_le_pow₀ hμ
      have hpow_split : μ ^ (n - k) = μ * μ ^ (n - k - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hnorm_lhs : ‖(((μ ^ (n - k) : ℝ) : ℂ) * a kFin)‖ = μ ^ (n - k) * ‖a kFin‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hμpos.le _)]
      have hC_le : C * μ⁻¹ ≤ |C| * μ ^ (n - k - 1) := by
        have hinv1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ
        calc C * μ⁻¹ ≤ |C| * μ⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
          _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hinv1 (abs_nonneg C)
          _ ≤ |C| * μ ^ (n - k - 1) := mul_le_mul_of_nonneg_left hpow_ge (abs_nonneg C)
      have hc_le : ‖c‖ ≤ ‖c‖ * μ ^ (n - k - 1) := by nlinarith [norm_nonneg c]
      have hcomb : μ * μ ^ (n - k - 1) * ‖a kFin‖ ≤
          (|C| + ‖c‖ + ∑ l : Fin (n + 1), ‖a l‖) * μ ^ (n - k - 1) := by
        rw [← hpow_split, ← hnorm_lhs]
        have := hdom.trans (add_le_add (add_le_add (hC μ hμ) le_rfl) htail)
        linarith
      have hcancel : μ * ‖a kFin‖ ≤ |C| + ‖c‖ + ∑ l : Fin (n + 1), ‖a l‖ := by
        have hposp : 0 < μ ^ (n - k - 1) := pow_pos hμpos _
        nlinarith
      have := mul_le_mul_of_nonneg_right hcancel (inv_nonneg.2 hμpos.le)
      rwa [mul_comm μ ‖a kFin‖, mul_inv_cancel_right₀ hμpos.ne'] at this
  have ha_all : ∀ l : Fin (n + 1), a l = 0 := fun l ↦ by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 l.2) with hlt | heq
    · exact ha_lt l.1 hlt
    · exact ha_odd l (heq.symm ▸ hodd)
  refine eq_zero_of_norm_le_const_mul_inv (C := C) fun μ hμ ↦ ?_
  have h0 := hC μ hμ
  simp only [ha_all, mul_zero, Finset.sum_const_zero, sub_zero] at h0
  exact h0

end ScalingAndAsymptotics

/-! ### 2. Partition-of-unity local input and global parametrix -/

section ChartInput

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] {rV : ℕ}

/-- Partition-of-unity weighted local representation `(θ_i)^2 • localComplex s i` of a complex
section `s` in chart `i`, supported in `Metric.closedBall 0 2`. -/
def chartInput (FrmV : BundleFraming A F V rV) (i : Fin A.card) (s : ComplexSection I F V)
    (z : CoordinateSpace n) : EuclideanSpace ℂ (Fin rV) :=
  A.thetaLoc i z • FrmV.weightedComplex s i z

omit [ContMDiffVectorBundle ∞ F V I] in
@[simp]
theorem chartInput_apply (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (s : ComplexSection I F V) (z : CoordinateSpace n) :
    chartInput FrmV i s z = A.thetaLoc i z • FrmV.weightedComplex s i z := by rfl

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Expresses `chartInput FrmV i s` as `(A.thetaLoc i)^2 • localComplex s i`. -/
theorem chartInput_eq_sq_smul (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (s : ComplexSection I F V) (z : CoordinateSpace n) :
    chartInput FrmV i s z = (A.thetaLoc i z) ^ 2 • FrmV.localComplex s i z := by
  rw [chartInput_apply, FrmV.weightedComplex_eq_smul, smul_smul, sq]

/-- Smoothness of the localized chart input `chartInput FrmV i s`. -/
theorem contDiff_chartInput (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (s : ComplexSection I F V) : ContDiff ℝ ∞ (chartInput FrmV i s) :=
  (A.contDiff_thetaLoc i).smul (FrmV.contDiff_weightedComplex s i)

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Support containment `tsupport (chartInput FrmV i s) ⊆ Metric.closedBall 0 2`. -/
theorem tsupport_chartInput_subset (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (s : ComplexSection I F V) :
    tsupport (chartInput FrmV i s) ⊆ Metric.closedBall 0 2 :=
  (tsupport_smul_subset_right (A.thetaLoc i) (FrmV.weightedComplex s i)).trans
    (FrmV.tsupport_weightedComplex_subset s i)

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Compact support of `chartInput FrmV i s`. -/
theorem hasCompactSupport_chartInput (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (s : ComplexSection I F V) : HasCompactSupport (chartInput FrmV i s) :=
  (isCompact_closedBall (0 : CoordinateSpace n) 2).of_isClosed_subset isClosed_closure
    (tsupport_chartInput_subset FrmV i s)

/-- Schwartz-space packaging of `chartInput FrmV i s`. -/
def chartInputSchwartz (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (s : ComplexSection I F V) : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin rV)) :=
  (hasCompactSupport_chartInput FrmV i s).toSchwartzMap (contDiff_chartInput FrmV i s)

@[simp]
theorem chartInputSchwartz_apply (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (s : ComplexSection I F V) (z : CoordinateSpace n) :
    chartInputSchwartz FrmV i s z = chartInput FrmV i s z :=
  HasCompactSupport.toSchwartzMap_toFun _ _ z

/-- Additivity of `chartInputSchwartz` in the smooth section `s`. -/
theorem chartInputSchwartz_add (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (s t : ComplexSection I F V) :
    chartInputSchwartz FrmV i (s + t) =
      chartInputSchwartz FrmV i s + chartInputSchwartz FrmV i t := by
  ext z a
  simp only [add_apply, PiLp.add_apply, chartInputSchwartz_apply, chartInput_apply,
    FrmV.weightedComplex_add, smul_add]

/-- Complex scalar homogeneity of `chartInputSchwartz` in the smooth section `s`. -/
theorem chartInputSchwartz_smul (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (c : ℂ) (s : ComplexSection I F V) :
    chartInputSchwartz FrmV i (c • s) = c • chartInputSchwartz FrmV i s := by
  ext z a
  simp only [smul_apply, PiLp.smul_apply, chartInputSchwartz_apply, chartInput_apply,
    FrmV.weightedComplex_smul, smul_comm (A.thetaLoc i z) c]

/-- Finite-sum linearity of `chartInputSchwartz`. -/
theorem chartInputSchwartz_sum (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    {ι : Type*} (S : Finset ι) (f : ι → ComplexSection I F V) :
    chartInputSchwartz FrmV i (∑ k ∈ S, f k) =
      ∑ k ∈ S, chartInputSchwartz FrmV i (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext z a
    have h0 : FrmV.weightedComplex 0 i z = 0 := by
      rw [← zero_smul ℂ (0 : ComplexSection I F V), FrmV.weightedComplex_smul, zero_smul]
    simp [chartInputSchwartz_apply, chartInput_apply, h0]
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, chartInputSchwartz_add, ih]

omit [ContMDiffVectorBundle ∞ F V I] in
private theorem weightedComplex_sum_finset {ι : Type*} (FrmV : BundleFraming A F V rV)
    (S : Finset ι) (f : ι → ComplexSection I F V) (i : Fin A.card) (y : CoordinateSpace n) :
    FrmV.weightedComplex (∑ k ∈ S, f k) i y = ∑ k ∈ S, FrmV.weightedComplex (f k) i y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℂ (0 : ComplexSection I F V),
      FrmV.weightedComplex_smul, zero_smul]
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, FrmV.weightedComplex_add, ih]

private theorem eq_of_forall_weightedComplex_eq (FrmV : BundleFraming A F V rV)
    {s t : ComplexSection I F V}
    (h : ∀ i y, FrmV.weightedComplex s i y = FrmV.weightedComplex t i y) : s = t := by
  rw [← sub_eq_zero, ← FrmV.complexInner_self_eq_zero_iff, FrmV.complexInner_eq]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : ∀ y, FrmV.weightedComplex (s - t) i y = 0 := fun y ↦ by
    have hs : s - t = s + (-1 : ℂ) • t := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hs, FrmV.weightedComplex_add, FrmV.weightedComplex_smul, neg_one_smul, h i y,
      add_neg_cancel]
  simp [h0]

private theorem eq_of_forall_complexInner_eq (FrmV : BundleFraming A F V rV)
    {s t : ComplexSection I F V}
    (h : ∀ w : ComplexSection I F V, FrmV.complexInner s w = FrmV.complexInner t w) :
    s = t := by
  apply toBundleL2_injective FrmV
  rw [← sub_eq_zero]
  have h0 : inner ℂ (toBundleL2 FrmV s - toBundleL2 FrmV t) (toBundleL2 FrmV (s - t)) = 0 := by
    rw [inner_sub_left, inner_toBundleL2_eq_complexInner,
      inner_toBundleL2_eq_complexInner, h (s - t), sub_self]
  rw [map_sub] at h0
  exact inner_self_eq_zero.1 h0

omit [T2Space M] in
/-- Smoothness of `FrmV.localComplex w i` on `Metric.ball 0 5`. -/
theorem contDiffOn_localComplex (FrmV : BundleFraming A F V rV)
    (w : ComplexSection I F V) (i : Fin A.card) :
    ContDiffOn ℝ ∞ (FrmV.localComplex w i) (Metric.ball 0 5) := by
  have hEq : FrmV.localComplex w i =
      fun z ↦ ofRealEucl rV (FrmV.localFun w.re i z) +
        Complex.I • ofRealEucl rV (FrmV.localFun w.im i z) :=
    funext fun z ↦ by rw [FrmV.localComplex_eq, mkComplexEucl_eq_add_smul]
  rw [hEq]
  exact ((ofRealEucl rV).contDiff.comp_contDiffOn (FrmV.contDiffOn_localFun w.re i)).add
    (((Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV))).restrictScalars
      ℝ).contDiff.comp_contDiffOn
      ((ofRealEucl rV).contDiff.comp_contDiffOn (FrmV.contDiffOn_localFun w.im i)))

/-- Integrability of the weighted local inner product against a compactly supported smooth
chart function. -/
theorem integrable_inner_gramMatrixC_localComplex (FrmV : BundleFraming A F V rV)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) (hsupp : tsupport u ⊆ Metric.ball 0 5)
    (w : ComplexSection I F V) :
    Integrable (fun y : CoordinateSpace n ↦
      inner ℂ (u y) (FrmV.gramMatrixC i y (FrmV.localComplex w i y))) := by
  have hcont :
      Continuous (fun y ↦ inner ℂ (u y) (FrmV.gramMatrixC i y (FrmV.localComplex w i y))) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
    · have hopen := Metric.isOpen_ball.mem_nhds hy
      exact hu.continuous.continuousAt.inner
        (((FrmV.contDiffOn_gramMatrixC i).contDiffAt hopen).continuousAt.clm_apply
          ((contDiffOn_localComplex FrmV w i).contDiffAt hopen).continuousAt)
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun h ↦ hy (hsupp h))] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  exact hcont.integrable_of_hasCompactSupport <|
    hcs.of_isClosed_subset isClosed_closure <| closure_minimal (fun y hy ↦ by
      rw [Function.mem_support] at hy
      exact subset_tsupport u fun h0 ↦ hy (by simp [h0])) isClosed_closure

/-- Partition-of-unity reconstruction of a smooth complexified section from its `chartInput`
components. -/
theorem sum_complexSectionOfLocal_chartInput (FrmV : BundleFraming A F V rV)
    (s : ComplexSection I F V) :
    ∑ i : Fin A.card, FrmV.complexSectionOfLocal i (chartInput FrmV i s)
      (contDiff_chartInput FrmV i s) (hasCompactSupport_chartInput FrmV i s)
      ((tsupport_chartInput_subset FrmV i s).trans (Metric.closedBall_subset_ball (by norm_num))) =
    s := by
  refine eq_of_forall_weightedComplex_eq FrmV fun i y ↦ ?_
  rw [weightedComplex_sum_finset]
  by_cases hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · set x : M := (A.chart i).symm y
    have hterm : ∀ j : Fin A.card,
        FrmV.weightedComplex (FrmV.complexSectionOfLocal j (chartInput FrmV j s)
          (contDiff_chartInput FrmV j s) (hasCompactSupport_chartInput FrmV j s)
          ((tsupport_chartInput_subset FrmV j s).trans
            (Metric.closedBall_subset_ball (by norm_num)))) i y =
        (A.theta j x) ^ 2 • FrmV.weightedComplex s i y := fun j ↦ by
      rw [FrmV.weightedComplex_eq_smul, FrmV.weightedComplex_eq_smul]
      by_cases hdom : y ∈ (A.transition j i).source
      · set z : CoordinateSpace n := A.transition j i y with hz_def
        have hz_ij : z ∈ (A.transition i j).source := by
          rw [← A.transition_symm_eq j i]; exact (A.transition j i).mapsTo hdom
        have htr_inv : A.transition i j z = y := by
          rw [← A.transition_symm_eq j i]; exact (A.transition j i).left_inv hdom
        have hxj : x ∈ (A.chart j).source := (by rw [A.transition_source_eq] at hdom; exact hdom.2)
        have hθj : A.thetaLoc j z = A.theta j x := by
          rw [show z = A.chart j x from A.transition_apply j i y]
          exact A.thetaLoc_comp_chart j hxj
        have hloc : FrmV.localComplex (FrmV.complexSectionOfLocal j (chartInput FrmV j s)
              (contDiff_chartInput FrmV j s) (hasCompactSupport_chartInput FrmV j s)
              ((tsupport_chartInput_subset FrmV j s).trans
                (Metric.closedBall_subset_ball (by norm_num)))) i y =
            (A.theta j x) ^ 2 • FrmV.localComplex s i y := by
          rw [← htr_inv, localComplex_transition FrmV _ i j hz_ij,
            FrmV.localComplex_complexSectionOfLocal_self, chartInput_eq_sq_smul, hθj,
            ContinuousLinearMap.map_smul_of_tower, ← localComplex_transition FrmV s i j hz_ij,
            htr_inv]
        rw [hloc, smul_comm]
      · have hnotj : x ∉ (A.chart j).source := fun hx ↦
          hdom (by rw [A.transition_source_eq]; exact ⟨hy5, hx⟩)
        have hθ0 : A.theta j x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hnotj (A.tsupport_theta_subset_source j h)
        rw [FrmV.localComplex_complexSectionOfLocal_eq_zero_of_notMem i j _ _ _ _ hy5 hnotj,
          smul_zero, hθ0, zero_pow (by norm_num), zero_smul]
    simp_rw [hterm, ← Finset.sum_smul, A.sum_theta_sq x, one_smul]
  · have hθ0 : A.thetaLoc i y = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦
      hy5 (Metric.closedBall_subset_ball (by norm_num) (A.tsupport_thetaLoc_subset i ht))
    simp [FrmV.weightedComplex_eq_smul, hθ0]

private theorem complexSectionOfLocal_add (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (u v : CoordinateSpace n → EuclideanSpace ℂ (Fin rV))
    (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u) (hsu : tsupport u ⊆ Metric.ball 0 5)
    (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v) (hsv : tsupport v ⊆ Metric.ball 0 5)
    (huv : ContDiff ℝ ∞ (fun y ↦ u y + v y)) (hcuv : HasCompactSupport (fun y ↦ u y + v y))
    (hsuv : tsupport (fun y ↦ u y + v y) ⊆ Metric.ball 0 5) :
    FrmV.complexSectionOfLocal i u hu hcu hsu + FrmV.complexSectionOfLocal i v hv hcv hsv =
      FrmV.complexSectionOfLocal i (fun y ↦ u y + v y) huv hcuv hsuv := by
  refine eq_of_forall_complexInner_eq FrmV fun w ↦ ?_
  rw [← inner_toBundleL2_eq_complexInner, map_add, inner_add_left,
    inner_toBundleL2_eq_complexInner, inner_toBundleL2_eq_complexInner,
    FrmV.complexInner_complexSectionOfLocal, FrmV.complexInner_complexSectionOfLocal,
    FrmV.complexInner_complexSectionOfLocal,
    ← integral_add (integrable_inner_gramMatrixC_localComplex FrmV i u hu hcu hsu w)
      (integrable_inner_gramMatrixC_localComplex FrmV i v hv hcv hsv w)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  exact (inner_add_left _ _ _).symm

private theorem complexSectionOfLocal_congr (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    {u v : CoordinateSpace n → EuclideanSpace ℂ (Fin rV)} (h : ∀ y, u y = v y)
    (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u) (hsu : tsupport u ⊆ Metric.ball 0 5)
    (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v) (hsv : tsupport v ⊆ Metric.ball 0 5) :
    FrmV.complexSectionOfLocal i u hu hcu hsu = FrmV.complexSectionOfLocal i v hv hcv hsv := by
  have heq : u = v := funext h
  subst heq; rfl

private theorem complexSectionOfLocal_finset_sum (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (S : Finset ℕ) (c : ℕ → ℂ) (u : ℕ → CoordinateSpace n → EuclideanSpace ℂ (Fin rV))
    (hu : ∀ k ∈ S, ContDiff ℝ ∞ (u k)) (hcs : ∀ k ∈ S, HasCompactSupport (u k))
    (hsp : ∀ k ∈ S, tsupport (u k) ⊆ Metric.ball 0 5)
    (hcd_sum : ContDiff ℝ ∞ (fun y ↦ ∑ k ∈ S, c k • u k y))
    (hcs_sum : HasCompactSupport (fun y ↦ ∑ k ∈ S, c k • u k y))
    (hsp_sum : tsupport (fun y ↦ ∑ k ∈ S, c k • u k y) ⊆ Metric.ball 0 5) :
    ∑ k ∈ S.attach, c k.1 • FrmV.complexSectionOfLocal i (u k.1)
        (hu k.1 k.2) (hcs k.1 k.2) (hsp k.1 k.2) =
      FrmV.complexSectionOfLocal i (fun y ↦ ∑ k ∈ S, c k • u k y)
        hcd_sum hcs_sum hsp_sum := by
  refine eq_of_forall_complexInner_eq FrmV fun w ↦ ?_
  rw [← inner_toBundleL2_eq_complexInner, map_sum, sum_inner,
    FrmV.complexInner_complexSectionOfLocal]
  have hterm : ∀ k ∈ S.attach,
      inner ℂ (toBundleL2 FrmV (c k.1 • FrmV.complexSectionOfLocal i (u k.1)
          (hu k.1 k.2) (hcs k.1 k.2) (hsp k.1 k.2))) (toBundleL2 FrmV w) =
        ∫ y, inner ℂ (c k.1 • u k.1 y) (FrmV.gramMatrixC i y (FrmV.localComplex w i y)) := by
    intro k _
    rw [map_smul, inner_smul_left, inner_toBundleL2_eq_complexInner,
      FrmV.complexInner_complexSectionOfLocal, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ (inner_smul_left _ _ _).symm)
  rw [Finset.sum_congr rfl hterm]
  have hint_k : ∀ k ∈ S.attach, Integrable (fun y : CoordinateSpace n ↦
      inner ℂ (c k.1 • u k.1 y) (FrmV.gramMatrixC i y (FrmV.localComplex w i y))) := fun k _ ↦ by
    have h1 := (integrable_inner_gramMatrixC_localComplex FrmV i (u k.1)
      (hu k.1 k.2) (hcs k.1 k.2) (hsp k.1 k.2) w).const_mul (starRingEnd ℂ (c k.1))
    refine h1.congr (ae_of_all _ fun y ↦ (inner_smul_left _ _ _).symm)
  rw [← integral_finsetSum _ hint_k]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← sum_inner, Finset.sum_attach S fun k ↦ c k • u k y]

/-- `L²` norm bound for a compactly supported section supported in `Metric.closedBall 0 (35 / 10)`
in chart `i`. -/
theorem norm_toBundleL2_complexSectionOfLocal_le (FrmV : BundleFraming A F V rV)
    (i : Fin A.card) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV))
      (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
      (hsupp : tsupport u ⊆ Metric.closedBall 0 (35 / 10)),
      ‖toBundleL2 FrmV (FrmV.complexSectionOfLocal i u hu hcs
          (hsupp.trans (Metric.closedBall_subset_ball (by norm_num))))‖ ^ 2 ≤
        C * ∫ y in Metric.closedBall (0 : CoordinateSpace n) (35 / 10), ‖u y‖ ^ 2 := by
  have hK : IsCompact (Metric.closedBall (0 : CoordinateSpace n) (35 / 10)) :=
    isCompact_closedBall _ _
  have hcont : ContinuousOn (fun y ↦ ‖FrmV.gramMatrixC i y‖)
      (Metric.closedBall 0 (35 / 10)) :=
    ((FrmV.contDiffOn_gramMatrixC i).continuousOn.mono
      (Metric.closedBall_subset_ball (by norm_num))).norm
  obtain ⟨CG, hCG⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max CG 0, le_max_right _ _, fun u hu hcs hsupp ↦ ?_⟩
  have hsupp5 : tsupport u ⊆ Metric.ball 0 5 :=
    hsupp.trans (Metric.closedBall_subset_ball (by norm_num))
  set sec := FrmV.complexSectionOfLocal i u hu hcs hsupp5
  have hloc_sec : ∀ y, FrmV.localComplex sec i y = u y :=
    FrmV.localComplex_complexSectionOfLocal_self i u hu hcs hsupp5
  have hnorm : ‖toBundleL2 FrmV sec‖ ^ 2 = (FrmV.complexInner sec sec).re := by
    rw [← inner_toBundleL2_eq_complexInner]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (toBundleL2 FrmV sec)).symm
  rw [hnorm, FrmV.complexInner_complexSectionOfLocal]
  have hint_in : Integrable (fun y ↦
      inner ℂ (u y) (FrmV.gramMatrixC i y (FrmV.localComplex sec i y))) :=
    integrable_inner_gramMatrixC_localComplex FrmV i u hu hcs hsupp5 sec
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_in]
  have hset : ∫ y, Complex.reCLM
        (inner ℂ (u y) (FrmV.gramMatrixC i y (FrmV.localComplex sec i y))) =
      ∫ y in Metric.closedBall (0 : CoordinateSpace n) (35 / 10),
        (inner ℂ (u y) (FrmV.gramMatrixC i y (u y))).re := by
    simp_rw [hloc_sec, Complex.reCLM_apply]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have h0 : u y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsupp h)
      simp [h0]).symm
  rw [hset, ← integral_const_mul]
  have hint_l : IntegrableOn (fun y ↦ (inner ℂ (u y) (FrmV.gramMatrixC i y (u y))).re)
      (Metric.closedBall 0 (35 / 10)) := by
    have hre := (Complex.reCLM.integrable_comp hint_in).integrableOn
      (s := Metric.closedBall (0 : CoordinateSpace n) (35 / 10))
    simpa only [hloc_sec, Complex.reCLM_apply] using hre
  have hint_r : IntegrableOn (fun y ↦ max CG 0 * ‖u y‖ ^ 2) (Metric.closedBall 0 (35 / 10)) :=
    ((hu.continuous.norm.pow 2).const_mul _).continuousOn.integrableOn_compact hK
  refine setIntegral_mono_on hint_l hint_r Metric.isClosed_closedBall.measurableSet fun y hy ↦ ?_
  have hCGy : ‖FrmV.gramMatrixC i y‖ ≤ max CG 0 := by
    have := hCG y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  calc (inner ℂ (u y) (FrmV.gramMatrixC i y (u y))).re
      ≤ ‖inner ℂ (u y) (FrmV.gramMatrixC i y (u y))‖ := Complex.re_le_norm _
    _ ≤ ‖u y‖ * ‖FrmV.gramMatrixC i y (u y)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u y‖ * (‖FrmV.gramMatrixC i y‖ * ‖u y‖) :=
        mul_le_mul_of_nonneg_left ((FrmV.gramMatrixC i y).le_opNorm _) (norm_nonneg _)
    _ = ‖FrmV.gramMatrixC i y‖ * ‖u y‖ ^ 2 := by ring
    _ ≤ max CG 0 * ‖u y‖ ^ 2 := mul_le_mul_of_nonneg_right hCGy (sq_nonneg _)

end ChartInput

section GlobalParametrix

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] {rV : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I] {rW : ℕ}

/-- Local chart parametrix application `Op(a_i) (chartInput i s)`. -/
def chartParamLocal (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) : CoordinateSpace n → EuclideanSpace ℂ (Fin rV) :=
  quantizeSchwartzValue (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient
    (chartInputSchwartz FrmV i s)

/-- Definitional expansion of `chartParamLocal` as quantization of `paramSymbolCutoff`. -/
theorem chartParamLocal_def (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) :
    chartParamLocal FrmV FrmW hD i N K hμ s =
      quantizeSchwartzValue (paramSymbolCutoff FrmV FrmW hD i N K hμ).coefficient
        (chartInputSchwartz FrmV i s) := by rfl

/-- Smoothness of the local chart parametrix output `chartParamLocal`. -/
theorem contDiff_chartParamLocal (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) : ContDiff ℝ ∞ (chartParamLocal FrmV FrmW hD i N K hμ s) :=
  (paramSymbolCutoff FrmV FrmW hD i N K hμ).contDiff_quantizeSchwartzValue _

/-- Support containment `tsupport (chartParamLocal ...) ⊆ Metric.closedBall 0 (35 / 10)`. -/
theorem tsupport_chartParamLocal_subset (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) :
    tsupport (chartParamLocal FrmV FrmW hD i N K hμ s) ⊆ Metric.closedBall 0 (35 / 10) := by
  refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
  by_contra hnot
  apply hy
  simp only [chartParamLocal, quantizeSchwartzValue_def,
    paramSymbolCutoff_eq_zero_of_notMem FrmV FrmW hD i N K hμ hnot,
    zero_apply, smul_zero, integral_zero]

/-- Compact support of `chartParamLocal`. -/
theorem hasCompactSupport_chartParamLocal (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) : HasCompactSupport (chartParamLocal FrmV FrmW hD i N K hμ s) :=
  (isCompact_closedBall (0 : CoordinateSpace n) (35 / 10)).of_isClosed_subset isClosed_closure
    (tsupport_chartParamLocal_subset FrmV FrmW hD i N K hμ s)

/-- Global section contribution of the chart-`i` parametrix. -/
def chartParamSec (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) : ComplexSection I F V :=
  FrmV.complexSectionOfLocal i (chartParamLocal FrmV FrmW hD i N K hμ s)
    (contDiff_chartParamLocal FrmV FrmW hD i N K hμ s)
    (hasCompactSupport_chartParamLocal FrmV FrmW hD i N K hμ s)
    ((tsupport_chartParamLocal_subset FrmV FrmW hD i N K hμ s).trans
      (Metric.closedBall_subset_ball (by norm_num)))

/-- Definitional expansion of `chartParamSec` via `complexSectionOfLocal`. -/
theorem chartParamSec_def (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) :
    chartParamSec FrmV FrmW hD i N K hμ s =
      FrmV.complexSectionOfLocal i (chartParamLocal FrmV FrmW hD i N K hμ s)
        (contDiff_chartParamLocal FrmV FrmW hD i N K hμ s)
        (hasCompactSupport_chartParamLocal FrmV FrmW hD i N K hμ s)
        ((tsupport_chartParamLocal_subset FrmV FrmW hD i N K hμ s).trans
          (Metric.closedBall_subset_ball (by norm_num))) := by rfl

/-- Global parameter-dependent parametrix `P(μ) s = ∑_i chartParamSec i s`. -/
def globalParamSec (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) : ComplexSection I F V :=
  ∑ i : Fin A.card, chartParamSec FrmV FrmW hD i N K hμ s

/-- Definitional expansion of `globalParamSec` as the sum over charts of `chartParamSec`. -/
theorem globalParamSec_def (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) :
    globalParamSec FrmV FrmW hD N K hμ s =
      ∑ i : Fin A.card, chartParamSec FrmV FrmW hD i N K hμ s := by rfl

/-- Local chart error `Op(rem_i) (chartInput i s) + Op(comm_i) (chartInput i s)`. -/
def chartErrLocal (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) (y : CoordinateSpace n) : EuclideanSpace ℂ (Fin rV) :=
  quantizeSchwartzValue (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient
      (chartInputSchwartz FrmV i s) y +
    quantizeSchwartzValue (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient
      (chartInputSchwartz FrmV i s) y

/-- Pointwise expansion of `chartErrLocal` into interior remainder and commutator terms. -/
theorem chartErrLocal_def (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) (y : CoordinateSpace n) :
    chartErrLocal FrmV FrmW hD i N K hμ s y =
      quantizeSchwartzValue (paramRemSymbol FrmV FrmW hD i N K hμ).coefficient
          (chartInputSchwartz FrmV i s) y +
        quantizeSchwartzValue (paramCommSymbol FrmV FrmW hD i N K hμ).coefficient
          (chartInputSchwartz FrmV i s) y := by rfl

/-- Smoothness of the local parametrix remainder `chartErrLocal`. -/
theorem contDiff_chartErrLocal (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) : ContDiff ℝ ∞ (chartErrLocal FrmV FrmW hD i N K hμ s) :=
  ((paramRemSymbol FrmV FrmW hD i N K hμ).contDiff_quantizeSchwartzValue _).add
    ((paramCommSymbol FrmV FrmW hD i N K hμ).contDiff_quantizeSchwartzValue _)

/-- Support containment `tsupport (chartErrLocal ...) ⊆ Metric.closedBall 0 (35 / 10)`. -/
theorem tsupport_chartErrLocal_subset (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) :
    tsupport (chartErrLocal FrmV FrmW hD i N K hμ s) ⊆ Metric.closedBall 0 (35 / 10) := by
  refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
  by_contra hnot
  apply hy
  simp only [chartErrLocal, quantizeSchwartzValue_def,
    paramRemSymbol_eq_zero_of_notMem FrmV FrmW hD i N K hμ hnot,
    paramCommSymbol_eq_zero_of_notMem_annulus FrmV FrmW hD i N K hμ (Or.inr hnot),
    zero_apply, smul_zero, integral_zero, add_zero]

/-- Compact support of `chartErrLocal`. -/
theorem hasCompactSupport_chartErrLocal (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) : HasCompactSupport (chartErrLocal FrmV FrmW hD i N K hμ s) :=
  (isCompact_closedBall (0 : CoordinateSpace n) (35 / 10)).of_isClosed_subset isClosed_closure
    (tsupport_chartErrLocal_subset FrmV FrmW hD i N K hμ s)

/-- Global section contribution of the chart-`i` parametrix error. -/
def chartErrSec (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) : ComplexSection I F V :=
  FrmV.complexSectionOfLocal i (chartErrLocal FrmV FrmW hD i N K hμ s)
    (contDiff_chartErrLocal FrmV FrmW hD i N K hμ s)
    (hasCompactSupport_chartErrLocal FrmV FrmW hD i N K hμ s)
    ((tsupport_chartErrLocal_subset FrmV FrmW hD i N K hμ s).trans
      (Metric.closedBall_subset_ball (by norm_num)))

/-- Definitional expansion of `chartErrSec` via `complexSectionOfLocal`. -/
theorem chartErrSec_def (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) :
    chartErrSec FrmV FrmW hD i N K hμ s =
      FrmV.complexSectionOfLocal i (chartErrLocal FrmV FrmW hD i N K hμ s)
        (contDiff_chartErrLocal FrmV FrmW hD i N K hμ s)
        (hasCompactSupport_chartErrLocal FrmV FrmW hD i N K hμ s)
        ((tsupport_chartErrLocal_subset FrmV FrmW hD i N K hμ s).trans
          (Metric.closedBall_subset_ball (by norm_num))) := by rfl

/-- Global parametrix error `E(μ) s = ∑_i chartErrSec i s`. -/
def globalErrSec (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) : ComplexSection I F V :=
  ∑ i : Fin A.card, chartErrSec FrmV FrmW hD i N K hμ s

/-- Definitional expansion of `globalErrSec` as the sum over charts of `chartErrSec`. -/
theorem globalErrSec_def (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) :
    globalErrSec FrmV FrmW hD N K hμ s =
      ∑ i : Fin A.card, chartErrSec FrmV FrmW hD i N K hμ s := by rfl

/-- **Exact global parametrix identity**:
`(Δ₁ + μ^{2d} · id)^N (globalParamSec s) = s + globalErrSec s`. -/
theorem laplacianPosAdd_pow_globalParamSec (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (N K : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (s : ComplexSection I F V) :
    ((complexifyLinearMap (laplacianPosAdd FrmV FrmW D (μ ^ (d + d))).1) ^ N)
        (globalParamSec FrmV FrmW hD N K hμ s) =
      s + globalErrSec FrmV FrmW hD N K hμ s := by
  rw [globalParamSec, globalErrSec, map_sum]
  conv_rhs => lhs; rw [← sum_complexSectionOfLocal_chartInput FrmV s]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexifyLinearMap_laplacianPosAdd_pow_apply FrmV FrmW D (μ ^ (d + d)) N]
  have hsupp_param : tsupport (chartParamLocal FrmV FrmW hD i N K hμ s) ⊆
      Metric.ball 0 (42 / 10) :=
    (tsupport_chartParamLocal_subset FrmV FrmW hD i N K hμ s).trans
      (Metric.closedBall_subset_ball (by norm_num))
  have hterm_ex : ∀ k ∈ Finset.range (N + 1),
      ∃ (hcd : ContDiff ℝ ∞ (localDiffApplyC FrmV FrmV (laplacianPosPow FrmV FrmW D k) i
          (chartParamLocal FrmV FrmW hD i N K hμ s)))
        (hcs : HasCompactSupport (localDiffApplyC FrmV FrmV (laplacianPosPow FrmV FrmW D k) i
          (chartParamLocal FrmV FrmW hD i N K hμ s)))
        (hsp : tsupport (localDiffApplyC FrmV FrmV (laplacianPosPow FrmV FrmW D k) i
          (chartParamLocal FrmV FrmW hD i N K hμ s)) ⊆ Metric.ball 0 5),
        complexifyLinearMap (laplacianPosPow FrmV FrmW D k).1
          (chartParamSec FrmV FrmW hD i N K hμ s) =
        FrmV.complexSectionOfLocal i
          (localDiffApplyC FrmV FrmV (laplacianPosPow FrmV FrmW D k) i
            (chartParamLocal FrmV FrmW hD i N K hμ s)) hcd hcs hsp := fun k _ ↦
    complexify_diffOp_complexSectionOfLocal_eq FrmV FrmV (laplacianPosPow FrmV FrmW D k) i
      (chartParamLocal FrmV FrmW hD i N K hμ s)
      (contDiff_chartParamLocal FrmV FrmW hD i N K hμ s)
      (hasCompactSupport_chartParamLocal FrmV FrmW hD i N K hμ s) hsupp_param
  have hpt : ∀ y : CoordinateSpace n,
      ∑ k ∈ Finset.range (N + 1),
        (((N.choose k : ℝ) * (μ ^ (d + d)) ^ (N - k) : ℝ) : ℂ) •
          localDiffApplyC FrmV FrmV (laplacianPosPow FrmV FrmW D k) i
            (chartParamLocal FrmV FrmW hD i N K hμ s) y =
      chartInput FrmV i s y + chartErrLocal FrmV FrmW hD i N K hμ s y := fun y ↦ by
    have hloc := localOpApply_quantize_paramSymbolCutoff_eq FrmV FrmW hD i N K hμ
      (chartInputSchwartz FrmV i s) (tsupport_chartInput_subset FrmV i s) y
    simp_rw [chartParamLocal, ← pow_mul]
    rw [hloc, chartInputSchwartz_apply, chartErrLocal, add_assoc]
  have hcd_rhs : ContDiff ℝ ∞ (fun y ↦ chartInput FrmV i s y +
      chartErrLocal FrmV FrmW hD i N K hμ s y) :=
    (contDiff_chartInput FrmV i s).add (contDiff_chartErrLocal FrmV FrmW hD i N K hμ s)
  have hcs_rhs : HasCompactSupport (fun y ↦ chartInput FrmV i s y +
      chartErrLocal FrmV FrmW hD i N K hμ s y) :=
    (hasCompactSupport_chartInput FrmV i s).add
      (hasCompactSupport_chartErrLocal FrmV FrmW hD i N K hμ s)
  have hsp_rhs : tsupport (fun y ↦ chartInput FrmV i s y +
      chartErrLocal FrmV FrmW hD i N K hμ s y) ⊆ Metric.ball 0 5 :=
    (tsupport_add _ _).trans (Set.union_subset
      ((tsupport_chartInput_subset FrmV i s).trans (Metric.closedBall_subset_ball (by norm_num)))
      ((tsupport_chartErrLocal_subset FrmV FrmW hD i N K hμ s).trans
        (Metric.closedBall_subset_ball (by norm_num))))
  have hfun_eq : (fun y ↦ ∑ k ∈ Finset.range (N + 1),
      (((N.choose k : ℝ) * (μ ^ (d + d)) ^ (N - k) : ℝ) : ℂ) •
        localDiffApplyC FrmV FrmV (laplacianPosPow FrmV FrmW D k) i
          (chartParamLocal FrmV FrmW hD i N K hμ s) y) =
    fun y ↦ chartInput FrmV i s y + chartErrLocal FrmV FrmW hD i N K hμ s y := funext hpt
  rw [← Finset.sum_attach (Finset.range (N + 1))]
  have hrew : ∑ k ∈ (Finset.range (N + 1)).attach,
        (((N.choose k.1 : ℝ) * (μ ^ (d + d)) ^ (N - k.1) : ℝ) : ℂ) •
          complexifyLinearMap (laplacianPosPow FrmV FrmW D k.1).1
            (chartParamSec FrmV FrmW hD i N K hμ s) =
      ∑ k ∈ (Finset.range (N + 1)).attach,
        (((N.choose k.1 : ℝ) * (μ ^ (d + d)) ^ (N - k.1) : ℝ) : ℂ) •
          FrmV.complexSectionOfLocal i
            (localDiffApplyC FrmV FrmV (laplacianPosPow FrmV FrmW D k.1) i
              (chartParamLocal FrmV FrmW hD i N K hμ s))
            (hterm_ex k.1 k.2).choose
            (hterm_ex k.1 k.2).choose_spec.choose
            (hterm_ex k.1 k.2).choose_spec.choose_spec.choose :=
    Finset.sum_congr rfl fun k _ ↦
      congrArg _ (hterm_ex k.1 k.2).choose_spec.choose_spec.choose_spec
  rw [hrew, complexSectionOfLocal_finset_sum FrmV i (Finset.range (N + 1))
    (fun k ↦ (((N.choose k : ℝ) * (μ ^ (d + d)) ^ (N - k) : ℝ) : ℂ))
    (fun k ↦ localDiffApplyC FrmV FrmV (laplacianPosPow FrmV FrmW D k) i
      (chartParamLocal FrmV FrmW hD i N K hμ s))
    (fun k hk ↦ (hterm_ex k hk).choose)
    (fun k hk ↦ (hterm_ex k hk).choose_spec.choose)
    (fun k hk ↦ (hterm_ex k hk).choose_spec.choose_spec.choose)
    (hfun_eq ▸ hcd_rhs) (hfun_eq ▸ hcs_rhs) (hfun_eq ▸ hsp_rhs)]
  exact (complexSectionOfLocal_congr FrmV i hpt _ _ _ hcd_rhs hcs_rhs hsp_rhs).trans
    (complexSectionOfLocal_add FrmV i _ _ _ _ _ _ _ _ hcd_rhs hcs_rhs hsp_rhs).symm

end GlobalParametrix

end TauCeti
