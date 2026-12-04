module

public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore1
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1Core1
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1Core2

/-!
# Lattice-Point Sphere Averaging and `L¹` Bounds for Spherical Dirichlet Kernels

This module establishes sharp two-sided bounds of order `R ^ ((d - 1) / 2)` for the `L¹(𝕋^d)`
norm (Lebesgue constant) of the `d`-dimensional spherical Dirichlet kernel
`D_R(x) = ∑_{‖k‖ ≤ R} e^{2π i ⟨k, x⟩}` for every dimension `d ≥ 2`:

1. **Upper bound (`sphericalLebesgueConstant_le`)**: Splitting `D_R = S_{R,1} + (D_R - S_{R,1})`
   using the Gaussian-smoothed Dirichlet kernel `S_{R,1}` at scale `σ = 1`, we control
   `‖D_R - S_{R,1}‖_{L²(𝕋^d)} ≲ R^{(d-1)/2}` via Parseval's identity, Gaussian tail decay, and
   lattice-shell counting, while controlling `‖S_{R,1}‖_{L¹(𝕋^d)} ≲ R^{(d-1)/2}` via Poisson
   summation and the `O(t^{-1/2})` Bessel decay bound.
2. **Lower bound (`sphericalLebesgueConstant_ge`)**: Restricting to a small centered ball
   `B_ε(0) ⊆ [-1/2, 1/2]^d`, the `m = 0` Hankel main term contributes `≳ ε^{(d-1)/2} R^{(d-1)/2}`
   via radial integration and `|cos θ| ≥ cos² θ`, whereas the `m ≠ 0` Poisson tail contributes
   `≲ ε^d R^{(d-1)/2}` and the `L²` smoothing discrepancy contributes `≲ ε^{d/2} R^{(d-1)/2}`
   by Cauchy–Schwarz. Since `(d - 1) / 2 < d / 2 < d`, choosing `ε = ε(d)` sufficiently small
   yields `‖D_R‖_{L¹(𝕋^d)} ≥ c_d R^{(d-1)/2}` for all `R ≥ 1`.
3. **Two-sided asymptotic order and divergence** (`sphericalLebesgueConstant_asymp`,
   `tendsto_sphericalLebesgueConstant_atTop`).
-/

@[expose] public section

namespace PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1

open MeasureTheory Filter Topology Real
open PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet

/-! ### Core Definitions -/

/-- **Upper bound for the spherical Lebesgue constant**: for every dimension `d ≥ 2`, there
exists `C > 0` such that `‖D_R‖_{L¹(𝕋^d)} ≤ C R^{(d-1)/2}` for all `R ≥ 1`. -/
theorem sphericalLebesgueConstant_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      sphericalLebesgueConstant d R ≤ C * R ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨C₁, hC₁, hsmooth⟩ := integral_norm_smoothedDirichletKernel_le d hd
  obtain ⟨C₂, hC₂, hdiff⟩ := l1_diff_on_subset_le d (by omega)
  refine ⟨C₁ + C₂, by positivity, fun R hR => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hcube_eq : unitCube d =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        Set.pi Set.univ (fun _ : Fin d => Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x
    simp only [unitCube, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · intro hx
      exact ⟨fun i => x i, hx, by ext i; rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i
  have hcube_compact : IsCompact (unitCube d) := by
    rw [hcube_eq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hcube_meas : MeasurableSet (unitCube d) := hcube_compact.measurableSet
  have hcont_char : ∀ k : Fin d → ℤ,
      Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)) := fun k =>
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))
  have hcont_D : Continuous (sphericalDirichletKernel d R) := by
    unfold sphericalDirichletKernel
    refine Finset.induction_on (latticeBall d R) ?_ ?_
    · simp only [Finset.sum_empty]
      exact continuous_const
    · intro k s hk hs
      simp only [Finset.sum_insert hk]
      exact (hcont_char k).add hs
  have hsum_int : Summable (fun n : ℤ => Real.exp (-(Real.pi / 4) * (n : ℝ) ^ 2)) := by
    have hr_nn : 0 ≤ Real.exp (-(Real.pi / 4)) := by positivity
    have hr_lt : Real.exp (-(Real.pi / 4)) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [Real.pi_pos]
    have hgeom : Summable (fun n : ℤ => (Real.exp (-(Real.pi / 4))) ^ n.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using summable_geometric_of_lt_one hr_nn hr_lt,
        by simpa using summable_geometric_of_lt_one hr_nn hr_lt⟩
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : (n.natAbs : ℤ) ≤ n ^ 2 := by
        cases Int.natAbs_eq n with
        | inl h => nlinarith
        | inr h => nlinarith
      have h2 : ((n.natAbs : ℤ) : ℝ) ≤ ((n ^ 2 : ℤ) : ℝ) := Int.cast_le.mpr h1
      simpa using h2
    nlinarith [Real.pi_pos]
  have hsum_pi : ∀ m : ℕ,
      Summable (fun k : Fin m → ℤ => ∏ i : Fin m, Real.exp (-(Real.pi / 4) * (k i : ℝ) ^ 2)) := by
    intro m
    induction m with
    | zero => exact Summable.of_finite
    | succ m ih =>
      have hprod : Summable (fun p : ℤ × (Fin m → ℤ) =>
          Real.exp (-(Real.pi / 4) * (p.1 : ℝ) ^ 2) *
            ∏ i : Fin m, Real.exp (-(Real.pi / 4) * (p.2 i : ℝ) ^ 2)) :=
        hsum_int.mul_of_nonneg ih (fun _ => by positivity)
          (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
      refine (Equiv.summable_iff (Fin.consEquiv (fun _ : Fin (m + 1) => ℤ))).mp ?_
      simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv_apply] using hprod
  have hcont_S : Continuous (smoothedDirichletKernel d R) := by
    unfold smoothedDirichletKernel
    let M : ℝ := Real.exp ((Real.pi / 4) * R ^ 2) + (√2) ^ d * Real.exp ((Real.pi / 2) * R ^ 2)
    refine continuous_tsum (fun k => continuous_const.mul (hcont_char k))
      ((hsum_pi d).mul_left M) (fun k x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
    have h1 := abs_indicator_sub_smoothedBallIndicator_le d (by omega) hR_pos (latticePoint k)
    have htri : |smoothedBallIndicator d R 1 (latticePoint k)| ≤
        (if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0) +
          (√2) ^ d * Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2) := by
      have hsub := abs_sub_abs_le_abs_sub
        (smoothedBallIndicator d R 1 (latticePoint k))
        (if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0)
      have hind_nn : 0 ≤ (if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      rw [abs_of_nonneg hind_nn, abs_sub_comm] at hsub
      linarith
    have hnorm_sq : ‖latticePoint k‖ ^ 2 = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [latticePoint, Real.norm_eq_abs]
    have hexp_prod : Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) =
        ∏ i : Fin d, Real.exp (-(Real.pi / 4) * (k i : ℝ) ^ 2) := by
      rw [hnorm_sq, Finset.mul_sum, Real.exp_sum]
    have hind_le : (if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0) ≤
        Real.exp ((Real.pi / 4) * R ^ 2) * Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) := by
      split_ifs with hle
      · rw [← Real.exp_add]
        have hnn : 0 ≤ (Real.pi / 4) * R ^ 2 + -(Real.pi / 4) * ‖latticePoint k‖ ^ 2 := by
          have : ‖latticePoint k‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (latticePoint k)]
          nlinarith [Real.pi_pos]
        exact Real.one_le_exp hnn
      · positivity
    have htail_le : Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2) ≤
        Real.exp ((Real.pi / 2) * R ^ 2) * Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ (‖latticePoint k‖ - 2 * R) ^ 2 := sq_nonneg _
      nlinarith [Real.pi_pos]
    have hsqrt_nn : 0 ≤ (√2) ^ d := by positivity
    calc |smoothedBallIndicator d R 1 (latticePoint k)|
        ≤ (if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0) +
            (√2) ^ d * Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2) := htri
      _ ≤ Real.exp ((Real.pi / 4) * R ^ 2) * Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) +
            (√2) ^ d * (Real.exp ((Real.pi / 2) * R ^ 2) *
              Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2)) := by
          gcongr
      _ = M * ∏ i : Fin d, Real.exp (-(Real.pi / 4) * (k i : ℝ) ^ 2) := by
          rw [← hexp_prod]; ring
  have hint_S : IntegrableOn (fun x => ‖smoothedDirichletKernel d R x‖) (unitCube d) :=
    hcont_S.norm.continuousOn.integrableOn_compact hcube_compact
  have hint_diff : IntegrableOn
      (fun x => ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖) (unitCube d) :=
    (hcont_D.sub hcont_S).norm.continuousOn.integrableOn_compact hcube_compact
  have hle_int : sphericalLebesgueConstant d R ≤
      (∫ x in unitCube d, ‖smoothedDirichletKernel d R x‖) +
        ∫ x in unitCube d, ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖ := by
    unfold sphericalLebesgueConstant
    rw [← integral_add hint_S hint_diff]
    refine setIntegral_mono_on (hcont_D.norm.continuousOn.integrableOn_compact hcube_compact)
      (hint_S.add hint_diff) hcube_meas fun x _ => ?_
    simpa [add_comm] using norm_le_norm_add_norm_sub'
      (sphericalDirichletKernel d R x) (smoothedDirichletKernel d R x)
  have h1 := hsmooth R hR
  have h2 := hdiff R hR (unitCube d) hcube_meas Set.Subset.rfl
  rw [volume_unitCube, ENNReal.toReal_one, Real.one_rpow, mul_one] at h2
  linarith


private lemma summable_exp_neg_lattice_sq_fp19 (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : Fin d → ℤ => Real.exp (-c * ∑ i : Fin d, (k i : ℝ) ^ 2)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    have h1 : Summable (fun m : ℤ => Real.exp (-c * (m : ℝ) ^ 2)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hnat : Summable (fun m : ℕ => Real.exp (-c * (m : ℝ) ^ 2)) := by
        refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_)
          (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
            (Real.exp_lt_one_iff.mpr (by linarith)))
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have hnm : m ≤ m * m := Nat.le_mul_self m
          exact_mod_cast (by simpa [sq] using hnm : m ≤ m ^ 2)
        nlinarith
      exact ⟨hnat, by simpa using hnat⟩
    have hprod := Summable.mul_of_nonneg h1 ih
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨m, f⟩ => by ext <;> simp
        right_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    refine (e.summable_iff).mp ?_
    convert hprod using 1
    ext ⟨m, f⟩
    simp [e, Fin.sum_univ_succ, mul_add, Real.exp_add]

private lemma continuous_smoothedDirichletKernel (d : ℕ) (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    Continuous (smoothedDirichletKernel d R) := by
  unfold smoothedDirichletKernel
  have hsum : Summable (fun k : Fin d → ℤ => |smoothedBallIndicator d R 1 (latticePoint k)|) := by
    set C : ℝ := Real.exp ((Real.pi / 4) * R ^ 2) + (√2) ^ d * Real.exp ((Real.pi / 2) * R ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
      ((summable_exp_neg_lattice_sq_fp19 d (by positivity : (0 : ℝ) < Real.pi / 4)).mul_left C)
    have hnorm_sq : ‖latticePoint k‖ ^ 2 = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [latticePoint, Real.norm_eq_abs, sq_abs]
    have hind : |(if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0)| ≤
        Real.exp ((Real.pi / 4) * R ^ 2) * Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) := by
      split_ifs with h
      · rw [abs_one, ← Real.exp_add]
        have hsq : ‖latticePoint k‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (latticePoint k)]
        exact Real.one_le_exp (by nlinarith [Real.pi_pos])
      · rw [abs_zero]
        positivity
    have hdiff := abs_indicator_sub_smoothedBallIndicator_le d hd hR (latticePoint k)
    have hexp : Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2) ≤
        Real.exp ((Real.pi / 2) * R ^ 2) * Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hq : 0 ≤ (‖latticePoint k‖ - 2 * R) ^ 2 := sq_nonneg _
      nlinarith [Real.pi_pos]
    have htri : |smoothedBallIndicator d R 1 (latticePoint k)| ≤
        |(if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0)| +
          |(if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0) -
            smoothedBallIndicator d R 1 (latticePoint k)| := by
      have := abs_sub (if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0)
        ((if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0) -
          smoothedBallIndicator d R 1 (latticePoint k))
      simpa [sub_sub_cancel] using this
    rw [← hnorm_sq]
    have hmul : (√2) ^ d * Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2) ≤
        (√2) ^ d * (Real.exp ((Real.pi / 2) * R ^ 2) * Real.exp (-(Real.pi / 4) *
          ‖latticePoint k‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    dsimp only [C]
    linarith
  refine continuous_tsum (fun k => ?_) hsum (fun k x => ?_)
  · exact continuous_const.mul (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)))
  · simp [Complex.norm_real, Real.norm_eq_abs]

private lemma continuous_sphericalDirichletKernel (d : ℕ) (R : ℝ) :
    Continuous (sphericalDirichletKernel d R) := by
  unfold sphericalDirichletKernel
  induction (latticeBall d R) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hks ih =>
    have hterm : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id))
    convert hterm.add ih using 1
    ext x
    exact Finset.sum_insert hks

private lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have h : unitCube d = (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
      (Set.pi Set.univ fun _ : Fin d => Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x
    simp [unitCube, Pi.le_def, forall_and]
  rw [h]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- **Lower bound for the spherical Lebesgue constant** (Babenko / Stein–Weiss): for every
dimension `d ≥ 2`, there exists `c > 0` such that `‖D_R‖_{L¹(𝕋^d)} ≥ c R^{(d-1)/2}`
for all `R ≥ 1`. -/
theorem sphericalLebesgueConstant_ge (d : ℕ) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R →
      c * R ^ (((d : ℝ) - 1) / 2) ≤ sphericalLebesgueConstant d R := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c_main, hc_main_pos, h_main⟩ := integral_ballFourierKernel_ball_ge d hd
  obtain ⟨C_tail, hC_tail_pos, h_tail⟩ := abs_poissonTailKernel_le d hd
  obtain ⟨C_diff, hC_diff_pos, h_diff⟩ := l1_diff_on_subset_le d hd1
  have hω_pos : 0 < unitBallVol d := unitBallVol_pos d
  set M : ℝ := C_tail * unitBallVol d + C_diff * (unitBallVol d) ^ ((1 : ℝ) / 2) with hM_def
  have hM_pos : 0 < M := by positivity
  set ε : ℝ := min (1 / 4 : ℝ) ((c_main / (2 * M)) ^ 2) with hε_def
  have hε_pos : 0 < ε := by positivity
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le_sq : ε ≤ (c_main / (2 * M)) ^ 2 := min_le_right _ _
  obtain ⟨R₀, hR₀_ge, h_main_ε⟩ := h_main ε hε_pos hε_le_quarter
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ε with hB_def
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_sub : B ⊆ unitCube d := closedBall_subset_unitCube d (by linarith)
  have hB_vol : (volume B).toReal = ε ^ d * unitBallVol d := by
    rw [hB_def, EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin]
    change (ENNReal.ofReal ε ^ d * ENNReal.ofReal (unitBallVol d)).toReal = _
    rw [← ENNReal.ofReal_pow hε_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hε_pos.le d),
      ENNReal.toReal_ofReal (by positivity)]
  have hB_fin : volume B ≠ ⊤ := by
    rw [hB_def, EuclideanSpace.volume_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  set c₁ : ℝ := (c_main / 2) * ε ^ (((d : ℝ) - 1) / 2) with hc₁_def
  set c₂ : ℝ := 1 / R₀ ^ (((d : ℝ) - 1) / 2) with hc₂_def
  refine ⟨min c₁ c₂, by positivity, fun R hR => ?_⟩
  by_cases hRR₀ : R₀ ≤ R
  · have hR_pos : 0 < R := by linarith
    have h_main_R := h_main_ε R hRR₀
    have h_int_main : IntegrableOn
        (fun x => |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2)) B := by
      by_contra hni
      have h0 : ∫ x in B, |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2) = 0 :=
        integral_undef hni
      have hpos : 0 < c_main * ε ^ (((d : ℝ) - 1) / 2) * R ^ (((d : ℝ) - 1) / 2) := by positivity
      linarith
    have h_int_D_cube : IntegrableOn (fun x => ‖sphericalDirichletKernel d R x‖) (unitCube d) :=
      (continuous_sphericalDirichletKernel d R).norm.continuousOn.integrableOn_compact
        (isCompact_unitCube d)
    have h_int_D_B : IntegrableOn (fun x => ‖sphericalDirichletKernel d R x‖) B :=
      h_int_D_cube.mono_set hB_sub
    have h_int_diff_B : IntegrableOn
        (fun x => ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖) B :=
      ((continuous_sphericalDirichletKernel d R).sub
        (continuous_smoothedDirichletKernel d hd1 hR_pos)).norm.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ε)
    have h_int_const_B : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin d) => C_tail * R ^ (((d : ℝ) - 1) / 2)) B :=
      integrableOn_const hB_fin
    have h_pt : ∀ x ∈ B,
        |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2) ≤
          ‖sphericalDirichletKernel d R x‖ +
            ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖ +
            C_tail * R ^ (((d : ℝ) - 1) / 2) := by
      intro x hx
      have hx_norm : ‖x‖ ≤ ε := by simpa [hB_def, Metric.mem_closedBall, dist_zero_right] using hx
      have hx_tail := h_tail R hR x (hx_norm.trans hε_le_quarter)
      have hS := smoothedDirichletKernel_eq_main_add_tail d hd1 hR_pos x
      have hS_norm : ‖smoothedDirichletKernel d R x‖ =
          |ballFourierKernel d R x * Real.exp (-Real.pi * ‖x‖ ^ 2) + poissonTailKernel d R x| := by
        rw [hS, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2) ≤
          ‖smoothedDirichletKernel d R x‖ + |poissonTailKernel d R x| := by
        rw [hS_norm, ← abs_of_pos (Real.exp_pos (-Real.pi * ‖x‖ ^ 2)), ← abs_mul]
        have := abs_sub (ballFourierKernel d R x * Real.exp (-Real.pi * ‖x‖ ^ 2) +
          poissonTailKernel d R x)
          (poissonTailKernel d R x)
        simpa [add_sub_cancel_right] using this
      have h2 : ‖smoothedDirichletKernel d R x‖ ≤
          ‖sphericalDirichletKernel d R x‖ +
            ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖ := by
        have := norm_sub_le (sphericalDirichletKernel d R x)
          (sphericalDirichletKernel d R x - smoothedDirichletKernel d R x)
        simpa [sub_sub_cancel] using this
      linarith
    have h_int_le :
        ∫ x in B, |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2) ≤
          (∫ x in B, ‖sphericalDirichletKernel d R x‖) +
            (∫ x in B, ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖) +
            (volume B).toReal * (C_tail * R ^ (((d : ℝ) - 1) / 2)) := by
      calc ∫ x in B, |ballFourierKernel d R x| * Real.exp (-Real.pi * ‖x‖ ^ 2)
          ≤ ∫ x in B, (‖sphericalDirichletKernel d R x‖ +
              ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖ +
              C_tail * R ^ (((d : ℝ) - 1) / 2)) :=
            setIntegral_mono_on h_int_main ((h_int_D_B.add h_int_diff_B).add h_int_const_B)
              hB_meas h_pt
        _ = (∫ x in B, (‖sphericalDirichletKernel d R x‖ +
              ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖)) +
              ∫ x in B, C_tail * R ^ (((d : ℝ) - 1) / 2) :=
            integral_add (h_int_D_B.add h_int_diff_B) h_int_const_B
        _ = (∫ x in B, ‖sphericalDirichletKernel d R x‖) +
              (∫ x in B, ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖) +
              (volume B).toReal * (C_tail * R ^ (((d : ℝ) - 1) / 2)) := by
            rw [integral_add h_int_D_B h_int_diff_B, setIntegral_const, smul_eq_mul, Measure.real]
    have h_D_le : ∫ x in B, ‖sphericalDirichletKernel d R x‖ ≤ sphericalLebesgueConstant d R := by
      unfold sphericalLebesgueConstant
      exact setIntegral_mono_set h_int_D_cube
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall hB_sub)
    have h_diff_R := h_diff R hR B hB_meas hB_sub
    have hε_sqrt : ε ^ ((1 : ℝ) / 2) ≤ c_main / (2 * M) := by
      calc ε ^ ((1 : ℝ) / 2)
          ≤ ((c_main / (2 * M)) ^ 2) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hε_pos.le hε_le_sq (by norm_num)
        _ = c_main / (2 * M) := by
            rw [← Real.rpow_natCast (c_main / (2 * M)) 2, ← Real.rpow_mul (by positivity)]
            norm_num
    have hε_pow_d : ε ^ d ≤ ε ^ ((1 : ℝ) / 2) * ε ^ (((d : ℝ) - 1) / 2) := by
      have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      calc ε ^ d = ε ^ (d : ℝ) := (Real.rpow_natCast ε d).symm
        _ = ε ^ (((d : ℝ) + 1) / 2 + ((d : ℝ) - 1) / 2) := by congr 1; ring
        _ = ε ^ (((d : ℝ) + 1) / 2) * ε ^ (((d : ℝ) - 1) / 2) := Real.rpow_add hε_pos _ _
        _ ≤ ε ^ ((1 : ℝ) / 2) * ε ^ (((d : ℝ) - 1) / 2) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith) (by linarith))
              (by positivity)
    have hvol_sqrt : (volume B).toReal ^ ((1 : ℝ) / 2) =
        (unitBallVol d) ^ ((1 : ℝ) / 2) * (ε ^ ((1 : ℝ) / 2) * ε ^ (((d : ℝ) - 1) / 2)) := by
      rw [hB_vol, Real.mul_rpow (pow_nonneg hε_pos.le d) hω_pos.le,
        ← Real.rpow_natCast ε d, ← Real.rpow_mul hε_pos.le, ← Real.rpow_add hε_pos]
      have : (d : ℝ) * ((1 : ℝ) / 2) = (1 : ℝ) / 2 + ((d : ℝ) - 1) / 2 := by ring
      rw [this, mul_comm]
    have h_err_coeff :
        C_diff * (volume B).toReal ^ ((1 : ℝ) / 2) + (volume B).toReal * C_tail ≤
          (c_main / 2) * ε ^ (((d : ℝ) - 1) / 2) := by
      have h1 : (volume B).toReal * C_tail ≤
          C_tail * unitBallVol d * (ε ^ ((1 : ℝ) / 2) * ε ^ (((d : ℝ) - 1) / 2)) := by
        rw [hB_vol]
        have : ε ^ d * unitBallVol d * C_tail = C_tail * unitBallVol d * ε ^ d := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hε_pow_d (by positivity)
      have h2 : C_diff * (volume B).toReal ^ ((1 : ℝ) / 2) =
          C_diff * (unitBallVol d) ^ ((1 : ℝ) / 2) *
            (ε ^ ((1 : ℝ) / 2) * ε ^ (((d : ℝ) - 1) / 2)) := by
        rw [hvol_sqrt]; ring
      have hM_mul : M * ε ^ ((1 : ℝ) / 2) ≤ c_main / 2 := by
        calc M * ε ^ ((1 : ℝ) / 2)
            ≤ M * (c_main / (2 * M)) := mul_le_mul_of_nonneg_left hε_sqrt hM_pos.le
          _ = c_main / 2 := by field_simp
      have h3 : M * (ε ^ ((1 : ℝ) / 2) * ε ^ (((d : ℝ) - 1) / 2)) ≤
          (c_main / 2) * ε ^ (((d : ℝ) - 1) / 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hM_mul (by positivity)
      dsimp only [M] at h3
      linarith
    have h_err :
        C_diff * (volume B).toReal ^ ((1 : ℝ) / 2) * R ^ (((d : ℝ) - 1) / 2) +
          (volume B).toReal * (C_tail * R ^ (((d : ℝ) - 1) / 2)) ≤
          (c_main / 2) * ε ^ (((d : ℝ) - 1) / 2) * R ^ (((d : ℝ) - 1) / 2) := by
      have h := mul_le_mul_of_nonneg_right h_err_coeff (by positivity : 0 ≤ R ^ (((d : ℝ) - 1) / 2))
      linarith
    have h_step : c₁ * R ^ (((d : ℝ) - 1) / 2) ≤ sphericalLebesgueConstant d R := by
      rw [hc₁_def]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) h_step
  · push Not at hRR₀
    have h_one : 1 ≤ sphericalLebesgueConstant d R :=
      one_le_sphericalLebesgueConstant d (by linarith)
    have hR_le : R ^ (((d : ℝ) - 1) / 2) ≤ R₀ ^ (((d : ℝ) - 1) / 2) :=
      Real.rpow_le_rpow (by linarith) hRR₀.le (by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith)
    have h_step : c₂ * R ^ (((d : ℝ) - 1) / 2) ≤ 1 := by
      rw [hc₂_def, one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      (h_step.trans h_one)

/-- **Exact asymptotic order of the spherical Lebesgue constant**: for every `d ≥ 2`,
`‖D_R‖_{L¹(𝕋^d)} ≍ R^{(d-1)/2}` uniformly for `R ≥ 1`. -/
theorem sphericalLebesgueConstant_asymp (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      c * R ^ (((d : ℝ) - 1) / 2) ≤ sphericalLebesgueConstant d R ∧
        sphericalLebesgueConstant d R ≤ C * R ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨c, hc, hge⟩ := sphericalLebesgueConstant_ge d hd
  obtain ⟨C, hC, hle⟩ := sphericalLebesgueConstant_le d hd
  exact ⟨c, C, hc, hC, fun R hR => ⟨hge R hR, hle R hR⟩⟩

/-- **Divergence of spherical Lebesgue constants**: for every dimension `d ≥ 2`,
`‖D_R‖_{L¹(𝕋^d)} → +∞` as `R → +∞`. -/
theorem tendsto_sphericalLebesgueConstant_atTop (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (sphericalLebesgueConstant d) atTop atTop := by
  obtain ⟨c, hc, hge⟩ := sphericalLebesgueConstant_ge d hd
  have hexp : 0 < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpow : Tendsto (fun R : ℝ => c * R ^ (((d : ℝ) - 1) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hexp).const_mul_atTop hc
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono fun R hR => hge R hR) hpow

end PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1
