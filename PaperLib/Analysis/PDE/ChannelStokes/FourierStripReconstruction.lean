module

public import PaperLib.Analysis.PDE.ChannelStokes.FourierStripForward
public import PaperLib.Analysis.PDE.ChannelStokes.StripSobolev

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Converse Plancherel Sobolev Reconstruction on the Channel Strip

This module proves the converse direction to `FourierStripDeriv` and `FourierStripForward` on
the planar channel strip `S = ℝ × (-1, 1)`:
* 1D distributional integration by parts against `𝓓((-1, 1), ℝ)` upgrades `L²(-1, 1; ℂ)` pairs to
  `TauCeti.IsInH1Interval (-1) 1` (`exists_h1_of_ibp_testCross`).
* Weak horizontal and vertical derivative criteria on `channelStrip` in Fourier space
  (`hasWeakLineDerivOn_eX_of_stripRealFourierLI`, `hasWeakLineDerivOn_eY_of_stripRealFourierLI`,
   `hasWeakLineDerivOn_eY_of_stripRealFourierLI_h1`).
* Exact `W^{1,2}(Ω)` norm-square identity and `W^{2,2}(Ω)` norm-square bound in terms of
  coordinate partial derivatives (`norm_sq_wkp1_eq_sum`, `norm_sq_wkp2_le_sum`).
* Converse Plancherel `W^{1,2}(S)` and `W^{2,2}(S)` reconstruction from `CrossSectionL2`-valued
  Fourier mode families (`exists_wkp1_of_fourierModes`, `exists_wkp1_of_fourierModes_h1`,
  `exists_wkp2_of_fourierModes`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace LineDeriv NNReal
  Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

/-! ### Private Helpers -/

section Helpers

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

private abbrev Ioo1 : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma isFiniteMeasure_μY : IsFiniteMeasure μY :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)

private lemma lp_norm_sq_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    Nat.cast_ofNat, show (2 : ℝ)⁻¹ * 2 = 1 from by norm_num, Real.rpow_one]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((Lp.aestronglyMeasurable f).norm.pow 2)]
  congr 1
  refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.rpow_two, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma basisFun_fin2_zero :
    EuclideanSpace.basisFun (Fin 2) ℝ 0 = eX := by
  ext i; fin_cases i <;> simp [eX_def, pt2D_def]

private lemma basisFun_fin2_one :
    EuclideanSpace.basisFun (Fin 2) ℝ 1 = eY := by
  ext i; fin_cases i <;> simp [eY_def, pt2D_def]

private lemma real_inner_test_lp_eq
    (φ : 𝓓(channelStrip, ℝ)) (u : Lp ℝ 2 μStrip) :
    (∫ p, (φ : _ → ℝ) p • (u : _ → ℝ) p ∂μStrip : ℝ) =
      ⟪testFunctionLp (mu := volume) 2 φ, u⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with p hp
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [hp, mul_comm]

private def smoothCutoffIoo (m : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition ((m + 4 : ℝ) * (y + 1 - 1 / (m + 4))) *
    Real.smoothTransition ((m + 4 : ℝ) * (1 - 1 / (m + 4) - y))

private lemma contDiff_smoothCutoffIoo (m : ℕ) : ContDiff ℝ ∞ (smoothCutoffIoo m) := by
  unfold smoothCutoffIoo
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul
      ((contDiff_id.add contDiff_const).sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma smoothCutoffIoo_support_subset (m : ℕ) :
    Function.support (smoothCutoffIoo m) ⊆
      Icc (-1 + 1 / (m + 4 : ℝ)) (1 - 1 / (m + 4 : ℝ)) := by
  intro y hy
  have hm_pos : (0 : ℝ) < (m + 4 : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have h0 : (m + 4 : ℝ) * (y + 1 - 1 / (m + 4)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hm_pos.le (by linarith)
    exact hy (by rw [smoothCutoffIoo, Real.smoothTransition.zero_of_nonpos h0, zero_mul])
  · by_contra hlt
    push Not at hlt
    have h0 : (m + 4 : ℝ) * (1 - 1 / (m + 4) - y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hm_pos.le (by linarith)
    exact hy (by rw [smoothCutoffIoo, Real.smoothTransition.zero_of_nonpos h0, mul_zero])

private lemma smoothCutoffIoo_hasCompactSupport (m : ℕ) : HasCompactSupport (smoothCutoffIoo m) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (smoothCutoffIoo_support_subset m)

private lemma smoothCutoffIoo_tsupport_subset (m : ℕ) :
    tsupport (smoothCutoffIoo m) ⊆ Ioo (-1 : ℝ) 1 := by
  refine (closure_minimal (smoothCutoffIoo_support_subset m) isClosed_Icc).trans fun y hy ↦ ?_
  have hm_pos : (0 : ℝ) < 1 / (m + 4 : ℝ) := by positivity
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma smoothCutoffIoo_eq_one_of_mem {m : ℕ} {y : ℝ}
    (h1 : -1 + 2 / (m + 4 : ℝ) ≤ y) (h2 : y ≤ 1 - 2 / (m + 4 : ℝ)) :
    smoothCutoffIoo m y = 1 := by
  have hm_pos : (0 : ℝ) < (m + 4 : ℝ) := by positivity
  have htwo : (2 : ℝ) / (m + 4 : ℝ) = 1 / (m + 4 : ℝ) + 1 / (m + 4 : ℝ) := by ring
  have ha : 1 ≤ (m + 4 : ℝ) * (y + 1 - 1 / (m + 4)) := by
    calc (1 : ℝ) = (m + 4 : ℝ) * (1 / (m + 4)) := by field_simp
      _ ≤ (m + 4 : ℝ) * (y + 1 - 1 / (m + 4)) :=
        mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
  have hb : 1 ≤ (m + 4 : ℝ) * (1 - 1 / (m + 4) - y) := by
    calc (1 : ℝ) = (m + 4 : ℝ) * (1 / (m + 4)) := by field_simp
      _ ≤ (m + 4 : ℝ) * (1 - 1 / (m + 4) - y) :=
        mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
  rw [smoothCutoffIoo, Real.smoothTransition.one_of_one_le ha,
    Real.smoothTransition.one_of_one_le hb, mul_one]

private def evalQ (q : List ℚ) (y : ℝ) : ℝ :=
  ∑ i : Fin q.length, (q[i] : ℝ) * y ^ (i : ℕ)

private lemma continuous_evalQ (q : List ℚ) : Continuous (evalQ q) := by
  unfold evalQ
  fun_prop

private lemma exists_rat_poly_near_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f I1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : List ℚ, ∀ y ∈ I1, |f y - evalQ q y| < ε := by
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf (ε / 2) (half_pos hε)
  have hdeg : ∀ i : ℕ, ∃ q : ℚ,
      |P.coeff i - (q : ℝ)| < ε / (2 * (P.natDegree + 1 : ℝ)) := fun i ↦ by
    have hδ : (0 : ℝ) < ε / (2 * (P.natDegree + 1 : ℝ)) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show P.coeff i - ε / (2 * (P.natDegree + 1 : ℝ)) <
      P.coeff i + ε / (2 * (P.natDegree + 1 : ℝ)) by linarith)
    exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using hdeg
  let l : List ℚ := List.ofFn fun i : Fin (P.natDegree + 1) ↦ q i
  refine ⟨l, fun y hy ↦ ?_⟩
  have hy_abs : |y| ≤ 1 := abs_le.2 hy
  have hpow (i : ℕ) : |y ^ i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg y) hy_abs
  have hP_eval : P.eval y = ∑ i : Fin (P.natDegree + 1), P.coeff i * y ^ (i : ℕ) := by
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hl_eval : evalQ l y = ∑ i : Fin (P.natDegree + 1), (q i : ℝ) * y ^ (i : ℕ) := by
    rw [evalQ, ← Equiv.sum_comp (Fin.castOrderIso (show P.natDegree + 1 = l.length from
      (List.length_ofFn).symm)).toEquiv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : l[(Fin.cast (List.length_ofFn).symm i : Fin l.length)] = q i :=
      List.getElem_ofFn (f := fun j : Fin (P.natDegree + 1) ↦ q j) (i := i.1)
        (by simpa [l] using i.2)
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.getElem_fin]
    congr 1
    exact congrArg (fun r : ℚ ↦ (r : ℝ)) hi
  have hdiff : |P.eval y - evalQ l y| < ε / 2 := by
    rw [hP_eval, hl_eval, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (P.natDegree + 1))),
        |P.coeff i * y ^ (i : ℕ) - (q i : ℝ) * y ^ (i : ℕ)| <
          ε / (2 * (P.natDegree + 1 : ℝ)) := by
      intro i _
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hpow i)).trans_lt (hq i)
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hterm
    refine hsum_lt.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have hpos : (P.natDegree + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hP' := hP y hy
  exact (abs_sub_le (f y) (P.eval y) (evalQ l y)).trans_lt (by rw [abs_sub_comm (f y)]; linarith)

private def ratPolyTest (m : ℕ) (q : List ℚ) : 𝓓(Ioo1, ℝ) where
  toFun y := smoothCutoffIoo m y * ∫ t in (-1 : ℝ)..y, evalQ q t
  contDiff' := (contDiff_smoothCutoffIoo m).mul (by
    let R : ℝ → ℝ := fun y ↦ ∑ i : Fin q.length,
      ((q[i] : ℝ) / ((i : ℕ) + 1 : ℝ)) * y ^ ((i : ℕ) + 1)
    have hR_deriv (y : ℝ) : HasDerivAt R (evalQ q y) y := by
      have hsum : HasDerivAt R (∑ i : Fin q.length,
          ((q[i] : ℝ) / ((i : ℕ) + 1 : ℝ)) * (((i : ℕ) + 1 : ℝ) * y ^ (i : ℕ))) y := by
        simpa only [R] using HasDerivAt.fun_sum fun i _ ↦ by
          simpa using ((hasDerivAt_pow ((i : ℕ) + 1) y).const_mul
            ((q[i] : ℝ) / ((i : ℕ) + 1 : ℝ)))
      refine hsum.congr_deriv ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    have heq : (fun y ↦ ∫ t in (-1 : ℝ)..y, evalQ q t) = fun y ↦ R y - R (-1) := funext fun y ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hR_deriv t)
        ((continuous_evalQ q).intervalIntegrable _ _)
    rw [heq]
    exact (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)).sub contDiff_const)
  hasCompactSupport' := (smoothCutoffIoo_hasCompactSupport m).mul_right
  tsupport_subset' := tsupport_mul_subset_left.trans (smoothCutoffIoo_tsupport_subset m)

private lemma exists_countable_testCross_ibp_of_forall
    (f g : CrossSectionL2)
    (hibp : ∀ (m : ℕ) (q : List ℚ),
      ∫ y in (-1 : ℝ)..1, (ratPolyTest m q y : ℂ) * (g : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ratPolyTest m q : ℝ → ℝ) y : ℝ) : ℂ) *
          (f : ℝ → ℂ) y) :
    ∀ ψ : 𝓓(Ioo1, ℝ),
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (g : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (f : ℝ → ℂ) y := by
  intro ψ
  have hK : IsCompact (tsupport (ψ : ℝ → ℝ)) := ψ.hasCompactSupport
  have hsub : tsupport (ψ : ℝ → ℝ) ⊆ Ioo (-1 : ℝ) 1 := ψ.tsupport_subset
  obtain ⟨a, ha, ha_sub⟩ : ∃ δ > 0, tsupport (ψ : ℝ → ℝ) ⊆ Icc (-1 + δ) (1 - δ) := by
    by_cases hne : (tsupport (ψ : ℝ → ℝ)).Nonempty
    · obtain ⟨y₀, hy₀_mem, hy₀⟩ := hK.exists_isMinOn hne continuousOn_id
      obtain ⟨y₁, hy₁_mem, hy₁⟩ := hK.exists_isMaxOn hne continuousOn_id
      have hm0 := hsub hy₀_mem
      have hm1 := hsub hy₁_mem
      refine ⟨min (y₀ + 1) (1 - y₁), lt_min (by linarith [hm0.1]) (by linarith [hm1.2]),
        fun y hy ↦ ?_⟩
      have hy0 : y₀ ≤ y := hy₀ hy
      have hy1 : y ≤ y₁ := hy₁ hy
      exact ⟨by linarith [min_le_left (y₀ + 1) (1 - y₁)],
        by linarith [min_le_right (y₀ + 1) (1 - y₁)]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 2, by norm_num, by rw [hne]; exact empty_subset _⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / a)
  have hma : 2 / (m + 4 : ℝ) < a := by
    have hm_pos : (0 : ℝ) < (m + 4 : ℝ) := by positivity
    rw [div_lt_iff₀ hm_pos]
    rw [div_lt_iff₀ ha] at hm
    nlinarith
  have hcut_one : ∀ y ∈ tsupport (ψ : ℝ → ℝ), smoothCutoffIoo m y = 1 := fun y hy ↦
    smoothCutoffIoo_eq_one_of_mem (by linarith [(ha_sub hy).1]) (by linarith [(ha_sub hy).2])
  have hcut_deriv_zero : ∀ y : ℝ, deriv (smoothCutoffIoo m) y * (ψ : ℝ → ℝ) y = 0 := by
    intro y
    by_cases hy : y ∈ tsupport (ψ : ℝ → ℝ)
    · have hev : smoothCutoffIoo m =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show y ∈ Ioo (-1 + 2 / (m + 4 : ℝ))
          (1 - 2 / (m + 4 : ℝ)) from ⟨by linarith [(ha_sub hy).1], by linarith [(ha_sub hy).2]⟩)]
          with z hz
        exact smoothCutoffIoo_eq_one_of_mem hz.1.le hz.2.le
      rw [hev.deriv_eq, deriv_const, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hM_bound : ∃ M : ℝ, 0 ≤ M ∧
      (∀ y ∈ I1, |smoothCutoffIoo m y| ≤ M) ∧
      (∀ y ∈ I1, |deriv (smoothCutoffIoo m) y| ≤ M) := by
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_smoothCutoffIoo m).continuous.continuousOn
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((contDiff_smoothCutoffIoo m).continuous_deriv (by simp)).continuousOn
    refine ⟨max (max M₁ M₂) 1, by positivity,
      fun y hy ↦ (hM₁ y hy).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      fun y hy ↦ (hM₂ y hy).trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  obtain ⟨M, hM0, hM_val, hM_der⟩ := hM_bound
  have happrox (k : ℕ) : ∃ q : List ℚ,
      ∀ y ∈ I1, |deriv (ψ : ℝ → ℝ) y - evalQ q y| < 1 / ((k : ℝ) + 1) :=
    exists_rat_poly_near_continuousOn
      (ψ.contDiff.continuous_deriv (by simp)).continuousOn (by positivity)
  choose q hq using happrox
  let Q (k : ℕ) (y : ℝ) : ℝ := ∫ t in (-1 : ℝ)..y, evalQ (q k) t
  let ψk (k : ℕ) (y : ℝ) : ℝ := smoothCutoffIoo m y * Q k y
  have hQ_contDiff (k : ℕ) : ContDiff ℝ ∞ (Q k) := by
    let R : ℝ → ℝ := fun y ↦ ∑ i : Fin (q k).length,
      (((q k)[i] : ℝ) / ((i : ℕ) + 1 : ℝ)) * y ^ ((i : ℕ) + 1)
    have hR_deriv (y : ℝ) : HasDerivAt R (evalQ (q k) y) y := by
      have hsum : HasDerivAt R (∑ i : Fin (q k).length,
          (((q k)[i] : ℝ) / ((i : ℕ) + 1 : ℝ)) * (((i : ℕ) + 1 : ℝ) * y ^ (i : ℕ))) y := by
        simpa only [R] using HasDerivAt.fun_sum fun i _ ↦ by
          simpa using ((hasDerivAt_pow ((i : ℕ) + 1) y).const_mul
            (((q k)[i] : ℝ) / ((i : ℕ) + 1 : ℝ)))
      refine hsum.congr_deriv ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    have heq : Q k = fun y ↦ R y - R (-1) := funext fun y ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hR_deriv t)
        ((continuous_evalQ (q k)).intervalIntegrable _ _)
    rw [heq]
    exact (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)).sub contDiff_const
  have hQ_deriv (k : ℕ) (y : ℝ) : HasDerivAt (Q k) (evalQ (q k) y) y := by
    have hc := continuous_evalQ (q k)
    simpa only [Q] using intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable (-1) y) hc.stronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt
  have hψ_ftc (y : ℝ) : ∫ t in (-1 : ℝ)..y, deriv (ψ : ℝ → ℝ) t = (ψ : ℝ → ℝ) y := by
    have h := intervalIntegral.integral_deriv_eq_sub (f := (ψ : ℝ → ℝ))
      (fun t _ ↦ ψ.contDiff.differentiable (by simp) t)
      ((ψ.contDiff.continuous_deriv (by simp)).intervalIntegrable (-1) y)
    have hneg1 : (ψ : ℝ → ℝ) (-1) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by have := hsub hm; simp at this
    linarith
  have hQ_unif (k : ℕ) {y : ℝ} (hy : y ∈ I1) : |Q k y - (ψ : ℝ → ℝ) y| ≤ 2 / ((k : ℝ) + 1) := by
    rw [← hψ_ftc y]
    dsimp only [Q]
    rw [← intervalIntegral.integral_sub
      ((continuous_evalQ (q k)).intervalIntegrable (-1) y)
      ((ψ.contDiff.continuous_deriv (by simp)).intervalIntegrable (-1) y)]
    calc |∫ t in (-1 : ℝ)..y, (evalQ (q k) t - deriv (ψ : ℝ → ℝ) t)|
        ≤ ∫ t in (-1 : ℝ)..y, |evalQ (q k) t - deriv (ψ : ℝ → ℝ) t| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun t ↦ evalQ (q k) t - deriv (ψ : ℝ → ℝ) t) hy.1
      _ ≤ ∫ t in (-1 : ℝ)..y, (1 / ((k : ℝ) + 1)) := by
          refine intervalIntegral.integral_mono_on hy.1
            (((continuous_evalQ (q k)).sub
              (ψ.contDiff.continuous_deriv (by simp))).abs.intervalIntegrable (-1) y)
            intervalIntegrable_const fun t ht ↦ ?_
          rw [abs_sub_comm]
          exact (hq k t ⟨ht.1, ht.2.trans hy.2⟩).le
      _ = (y - (-1)) * (1 / ((k : ℝ) + 1)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [hy.2]) (by positivity)
      _ = 2 / ((k : ℝ) + 1) := by ring
  have hψ_mul_cut (y : ℝ) : smoothCutoffIoo m y * (ψ : ℝ → ℝ) y = (ψ : ℝ → ℝ) y := by
    by_cases hy : y ∈ tsupport (ψ : ℝ → ℝ)
    · rw [hcut_one y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hdψ_mul_cut (y : ℝ) :
      deriv (smoothCutoffIoo m) y * (ψ : ℝ → ℝ) y + smoothCutoffIoo m y * deriv (ψ : ℝ → ℝ) y =
        deriv (ψ : ℝ → ℝ) y := by
    rw [hcut_deriv_zero y, zero_add]
    by_cases hy : y ∈ tsupport (ψ : ℝ → ℝ)
    · rw [hcut_one y hy, one_mul]
    · have h0 : deriv (ψ : ℝ → ℝ) y = 0 :=
        Function.notMem_support.1 fun hm ↦ hy (support_deriv_subset hm)
      rw [h0, mul_zero]
  have hdψk (k : ℕ) (y : ℝ) :
      deriv (ψk k) y = deriv (smoothCutoffIoo m) y * Q k y +
        smoothCutoffIoo m y * evalQ (q k) y := by
    have hd := ((contDiff_smoothCutoffIoo m).differentiable (by simp) y).hasDerivAt.mul
      (hQ_deriv k y)
    exact hd.deriv
  have hψk_unif (k : ℕ) {y : ℝ} (hy : y ∈ I1) : |ψk k y - (ψ : ℝ → ℝ) y| ≤
      M * (2 / ((k : ℝ) + 1)) := by
    rw [← hψ_mul_cut y]
    dsimp only [ψk]
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hM_val y hy) (hQ_unif k hy) (abs_nonneg _) hM0
  have hdψk_unif (k : ℕ) {y : ℝ} (hy : y ∈ I1) :
      |deriv (ψk k) y - deriv (ψ : ℝ → ℝ) y| ≤ 3 * M / ((k : ℝ) + 1) := by
    rw [hdψk k y, ← hdψ_mul_cut y]
    have hsplit : deriv (smoothCutoffIoo m) y * Q k y +
          smoothCutoffIoo m y * evalQ (q k) y -
          (deriv (smoothCutoffIoo m) y * (ψ : ℝ → ℝ) y +
            smoothCutoffIoo m y * deriv (ψ : ℝ → ℝ) y) =
        deriv (smoothCutoffIoo m) y * (Q k y - (ψ : ℝ → ℝ) y) +
          smoothCutoffIoo m y * (evalQ (q k) y - deriv (ψ : ℝ → ℝ) y) := by
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm (evalQ (q k) y)]
    have h1 := mul_le_mul (hM_der y hy) (hQ_unif k hy) (abs_nonneg _) hM0
    have h2 := mul_le_mul (hM_val y hy) (hq k y hy).le (abs_nonneg _) hM0
    have hsum : M * (2 / ((k : ℝ) + 1)) + M * (1 / ((k : ℝ) + 1)) = 3 * M / ((k : ℝ) + 1) := by
      ring
    linarith
  have : IsFiniteMeasure μY := isFiniteMeasure_μY
  have hlimL : Tendsto (fun k : ℕ ↦ ∫ y in (-1 : ℝ)..1, (ψk k y : ℂ) * (g : ℝ → ℂ) y) atTop
      (𝓝 (∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (g : ℝ → ℂ) y)) := by
    simp_rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun y ↦ (M * 2 + ‖(ψ : ℝ → ℝ) y‖) * ‖(g : ℝ → ℂ) y‖) ?_ ?_ ?_ ?_
    · intro k
      exact (Complex.continuous_ofReal.comp ((contDiff_smoothCutoffIoo m).mul
        (hQ_contDiff k)).continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
    · have hcψ : MemLp (fun y ↦ ‖(ψ : ℝ → ℝ) y‖) 2 μY := by
        obtain ⟨C, hC⟩ :=
          isCompact_Icc.exists_bound_of_continuousOn ψ.contDiff.continuous.continuousOn
        exact (MemLp.of_bound ψ.contDiff.continuous.aestronglyMeasurable C
          ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun y hy ↦
            hC y (Ioo_subset_Icc_self hy)))).norm
      have hb_l2 : MemLp (fun y ↦ M * 2 + ‖(ψ : ℝ → ℝ) y‖) 2 μY :=
        (memLp_const (M * 2)).add hcψ
      exact hb_l2.integrable_mul (Lp.memLp g).norm
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [norm_mul, Complex.norm_real]
      have hbd : ‖ψk k y‖ ≤ M * 2 + ‖(ψ : ℝ → ℝ) y‖ := by
        have h1 := hψk_unif k (Ioo_subset_Icc_self hy)
        have hk1 : (2 : ℝ) / ((k : ℝ) + 1) ≤ 2 :=
          div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have htri : |ψk k y| ≤ |ψk k y - (ψ : ℝ → ℝ) y| + |(ψ : ℝ → ℝ) y| := by
          simpa [sub_add_cancel] using abs_add_le (ψk k y - (ψ : ℝ → ℝ) y) ((ψ : ℝ → ℝ) y)
        exact htri.trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hk1 hM0)) le_rfl)
      exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have ht0 : Tendsto (fun k : ℕ ↦ M * (2 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa only [mul_zero] using tendsto_const_nhds.mul hdiv
      have hψk_lim : Tendsto (fun k : ℕ ↦ ψk k y) atTop (𝓝 ((ψ : ℝ → ℝ) y)) :=
        tendsto_iff_norm_sub_tendsto_zero.2
          (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ hψk_unif k (Ioo_subset_Icc_self hy)) ht0)
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hψk_lim).mul tendsto_const_nhds
  have hlimR : Tendsto (fun k : ℕ ↦
        -∫ y in (-1 : ℝ)..1, ((deriv (ψk k) y : ℝ) : ℂ) * (f : ℝ → ℂ) y) atTop
      (𝓝 (-∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (f : ℝ → ℂ) y)) := by
    refine Tendsto.neg ?_
    simp_rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun y ↦ (3 * M + ‖deriv (ψ : ℝ → ℝ) y‖) * ‖(f : ℝ → ℂ) y‖) ?_ ?_ ?_ ?_
    · intro k
      exact (Complex.continuous_ofReal.comp (((contDiff_smoothCutoffIoo m).mul
        (hQ_contDiff k)).continuous_deriv (by simp))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)
    · have hcdψ : MemLp (fun y ↦ ‖deriv (ψ : ℝ → ℝ) y‖) 2 μY := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (ψ.contDiff.continuous_deriv (by simp)).continuousOn
        exact (MemLp.of_bound (ψ.contDiff.continuous_deriv (by simp)).aestronglyMeasurable C
          ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun y hy ↦
            hC y (Ioo_subset_Icc_self hy)))).norm
      have hb_l2 : MemLp (fun y ↦ 3 * M + ‖deriv (ψ : ℝ → ℝ) y‖) 2 μY :=
        (memLp_const (3 * M)).add hcdψ
      exact hb_l2.integrable_mul (Lp.memLp f).norm
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [norm_mul, Complex.norm_real]
      have hbd : ‖deriv (ψk k) y‖ ≤ 3 * M + ‖deriv (ψ : ℝ → ℝ) y‖ := by
        have h1 := hdψk_unif k (Ioo_subset_Icc_self hy)
        have hk1 : (3 * M : ℝ) / ((k : ℝ) + 1) ≤ 3 * M :=
          div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have htri : |deriv (ψk k) y| ≤
            |deriv (ψk k) y - deriv (ψ : ℝ → ℝ) y| + |deriv (ψ : ℝ → ℝ) y| := by
          simpa [sub_add_cancel] using
            abs_add_le (deriv (ψk k) y - deriv (ψ : ℝ → ℝ) y) (deriv (ψ : ℝ → ℝ) y)
        exact htri.trans (add_le_add (h1.trans hk1) le_rfl)
      exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have ht0 : Tendsto (fun k : ℕ ↦ 3 * M / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have hdk_lim : Tendsto (fun k : ℕ ↦ deriv (ψk k) y) atTop (𝓝 (deriv (ψ : ℝ → ℝ) y)) :=
        tendsto_iff_norm_sub_tendsto_zero.2
          (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ hdψk_unif k (Ioo_subset_Icc_self hy)) ht0)
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hdk_lim).mul tendsto_const_nhds
  exact tendsto_nhds_unique hlimL (hlimR.congr' (.of_forall fun k ↦ (hibp m (q k)).symm))

private lemma conj_deriv_isInH1_ae {w₀ w₁ : ℝ → ℂ}
    (hw₀ : TauCeti.IsInH1Interval (-1) 1 w₀) (hw₁ : TauCeti.IsInH1Interval (-1) 1 w₁)
    (heq : (fun y ↦ star (w₀ y)) =ᵐ[μY] w₁) :
    (fun y ↦ star (deriv w₀ y)) =ᵐ[μY] deriv w₁ := by
  have hc₀ := (TauCeti.isInH1Interval_iff.1 hw₀.star).1
  have hc₁ := (TauCeti.isInH1Interval_iff.1 hw₁).1
  have heq_Icc : EqOn (fun y ↦ star (w₀ y)) w₁ I1 := by
    dsimp only [μY] at heq
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at heq
    exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) heq hc₀ hc₁
  have hd_eq : deriv (fun y ↦ star (w₀ y)) =ᵐ[μY] deriv w₁ := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ heq_Icc (Ioo_subset_Icc_self ht)
  have h0' : (fun y ↦ star (deriv w₀ y)) =ᵐ[μY] deriv (fun y ↦ star (w₀ y)) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hw₀.ae_hasDerivAt neg_one_le_one] with y hu' hy
    have hI : y ∈ uIoc (-1 : ℝ) 1 := by
      rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
    exact (by simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.star_def] using
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y (hu' hI) :
      HasDerivAt (fun t ↦ star (w₀ t)) (star (deriv w₀ y)) y).deriv.symm
  exact h0'.trans hd_eq

private lemma pairing_of_isInH1_ae {F G : CrossSectionL2} {w : ℝ → ℂ}
    (hw_h1 : TauCeti.IsInH1Interval (-1) 1 w) (hw_ae : w =ᵐ[μY] (F : ℝ → ℂ))
    (hdw_ae : deriv w =ᵐ[μY] (G : ℝ → ℂ)) (ψ : 𝓓(Ioo1, ℝ)) :
    ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (G : ℝ → ℂ) y =
      -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (F : ℝ → ℂ) y := by
  let ψc : ℝ → ℂ := fun y ↦ (ψ y : ℂ)
  have hψ_supp : ∀ y ∉ Ioo (-1 : ℝ) 1, (ψ : ℝ → ℝ) y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hy (ψ.tsupport_subset hm)
  have hψ_h1z : TauCeti.IsInH1ZeroInterval (-1) 1 ψc :=
    TauCeti.isInH1ZeroInterval_iff.2
      ⟨TauCeti.isInH1Interval_of_contDiff ((Complex.ofRealCLM.contDiff.comp ψ.contDiff).of_le
          (by simp)),
        by simp [ψc, hψ_supp (-1) (by norm_num)], by simp [ψc, hψ_supp 1 (by norm_num)]⟩
  have hdψ : ∀ y : ℝ, deriv ψc y = ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) := fun y ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
      (ψ.contDiff.differentiable (by simp) y).hasDerivAt).deriv
  have hibp := TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one hw_h1 hψ_h1z
  have hL : ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (G : ℝ → ℂ) y =
      ∫ y in (-1 : ℝ)..1, deriv w y * star (ψc y) := by
    rw [intervalIntegral.integral_of_le neg_one_le_one,
      intervalIntegral.integral_of_le neg_one_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hdw_ae] with y hy
    simp only [ψc, Complex.star_def, Complex.conj_ofReal]
    rw [hy, mul_comm]
  have hR : ∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (F : ℝ → ℂ) y =
      ∫ y in (-1 : ℝ)..1, w y * star (deriv ψc y) := by
    rw [intervalIntegral.integral_of_le neg_one_le_one,
      intervalIntegral.integral_of_le neg_one_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hw_ae] with y hy
    simp only [hdψ, Complex.star_def, Complex.conj_ofReal]
    rw [hy, mul_comm]
  rw [hL, hR, hibp]

end Helpers

/-! ### Section 1: Weak Derivatives in Fourier Space -/

section WeakDerivFourier

/-- Any `L²(-1, 1; ℂ)` pair `(f, g)` satisfying distributional integration by parts against all
test functions `ψ ∈ 𝓓((-1, 1), ℝ)` admits an `H¹(-1, 1; ℂ)` representative `w` of `f` with
classical derivative `g` almost everywhere on `(-1, 1)`. -/
theorem exists_h1_of_ibp_testCross (f g : CrossSectionL2)
    (hibp : ∀ ψ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (g : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (f : ℝ → ℂ) y) :
    ∃ w : ℝ → ℂ, TauCeti.IsInH1Interval (-1) 1 w ∧
      w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (f : ℝ → ℂ) ∧
      deriv w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (g : ℝ → ℂ) := by
  have hwd : HasWeakLineDerivOn volume Ioo1 (f : ℝ → ℂ) (g : ℝ → ℂ) 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, Lp.locallyIntegrableOn f one_le_two, Lp.locallyIntegrableOn g one_le_two,
        fun ψ ↦ ?_⟩
    have hψ_supp : ∀ y ∉ Ioo (-1 : ℝ) 1, (ψ : ℝ → ℝ) y = 0 := fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hy (ψ.tsupport_subset hm)
    have hdψ_supp : ∀ y ∉ Ioo (-1 : ℝ) 1, deriv (ψ : ℝ → ℝ) y = 0 := fun y hy ↦
      Function.notMem_support.1 fun hm ↦ hy (ψ.tsupport_subset (support_deriv_subset hm))
    have hL : ∫ y : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) y 1 • (f : ℝ → ℂ) y =
        ∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (f : ℝ → ℂ) y := by
      have hld : ∀ y : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) y 1 = deriv (ψ : ℝ → ℝ) y := fun y ↦ by
        rw [(ψ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
      simp_rw [hld, Complex.real_smul]
      rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1 : ℝ) 1) fun y hy ↦ by
        rw [hdψ_supp y hy, Complex.ofReal_zero, zero_mul]).symm
    have hR : ∫ y : ℝ, (ψ : ℝ → ℝ) y • (g : ℝ → ℂ) y =
        ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (g : ℝ → ℂ) y := by
      simp_rw [Complex.real_smul]
      rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1 : ℝ) 1) fun y hy ↦ by
        rw [hψ_supp y hy, Complex.ofReal_zero, zero_mul]).symm
    rw [hL, hR, hibp ψ, neg_neg]
  have hg_int : IntegrableOn (g : ℝ → ℂ) (Ioo (-1 : ℝ) 1) :=
    (Lp.memLp g).integrable one_le_two
  obtain ⟨c, hc⟩ := hwd.exists_ae_eq_add_intervalIntegral_left hg_int
  have hg_l2 : TauCeti.IsInL2Interval (-1) 1 (g : ℝ → ℂ) :=
    TauCeti.isInL2Interval_iff.2 (Lp.memLp g)
  obtain ⟨hp_h1, hp_deriv⟩ := isInH1Interval_integral_left hg_l2
  refine ⟨fun y ↦ c + ∫ s in (-1 : ℝ)..y, (g : ℝ → ℂ) s,
    (TauCeti.isInH1Interval_const (-1) 1 c).add hp_h1, hc.symm, ?_⟩
  filter_upwards [hp_deriv] with y hy
  have hd : deriv (fun t ↦ c + ∫ s in (-1 : ℝ)..t, (g : ℝ → ℂ) s) y =
      deriv (fun t ↦ ∫ s in (-1 : ℝ)..t, (g : ℝ → ℂ) s) y := by
    rw [show (fun t ↦ c + ∫ s in (-1 : ℝ)..t, (g : ℝ → ℂ) s) =
        fun t ↦ (∫ s in (-1 : ℝ)..t, (g : ℝ → ℂ) s) + c from funext fun t ↦ add_comm _ _,
      deriv_add_const]
  exact hd.trans hy

/-- Horizontal weak differentiation criterion on `channelStrip` via `stripRealFourierLI`:
if `(ux)^∧(ξ) = i ξ u^∧(ξ)` for almost every `ξ`, then `ux` is the weak `eX`-derivative of `u`. -/
theorem hasWeakLineDerivOn_eX_of_stripRealFourierLI
    (u ux : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))))
    (hFx : ∀ᵐ ξ : ℝ ∂volume,
      stripRealFourierLI ux ξ = (Complex.I * (ξ : ℂ)) • stripRealFourierLI u ξ) :
    HasWeakLineDerivOn volume channelStrip u ux eX := by
  refine hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, Lp.locallyIntegrableOn u one_le_two, Lp.locallyIntegrableOn ux one_le_two,
      fun φ ↦ ?_⟩
  let wφ : Wkp volume channelStrip 2 1 := Wkp.ofTestFunctionₗ 1 φ
  let dφ : 𝓓(channelStrip, ℝ) := TestFunction.lineDerivCLM ℝ eX φ
  have hpartX : Wkp.value 0 (partXL 0 wφ) = testFunctionLp (mu := volume) 2 dφ := by
    rw [partXL_def, wkpLineDerivL_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
  have hmode : ∀ᵐ ξ : ℝ ∂volume,
      stripRealFourierLI (testFunctionLp (mu := volume) 2 dφ) ξ =
        (Complex.I * (ξ : ℂ)) • stripRealFourierLI (testFunctionLp (mu := volume) 2 φ) ξ := by
    filter_upwards [stripRealFourierLI_partXL_ae 0 wφ] with ξ hξ
    have hval : Wkp.value (0 + 1) wφ = testFunctionLp (mu := volume) 2 φ :=
      Wkp.value_ofTestFunctionₗ 1 φ
    rw [hval] at hξ
    simpa only [hpartX] using hξ
  have h1 : ((∫ p, lineDeriv ℝ (φ : _ → ℝ) p eX • (u : _ → ℝ) p : ℝ) : ℂ) =
      ⟪stripRealFourierLI (testFunctionLp (mu := volume) 2 dφ), stripRealFourierLI u⟫_ℂ := by
    have heq : (fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p eX • (u : _ → ℝ) p) =
        fun p ↦ (dφ : _ → ℝ) p • (u : _ → ℝ) p := by
      ext p; rw [TestFunction.coe_lineDerivCLM]
    rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (channelStrip : Set _))
        fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (dφ.tsupport_subset hm), zero_smul],
      real_inner_test_lp_eq dφ u, inner_stripRealFourierLI]
  have h2 : -((∫ p, (φ : _ → ℝ) p • (ux : _ → ℝ) p : ℝ) : ℂ) =
      -⟪stripRealFourierLI (testFunctionLp (mu := volume) 2 φ), stripRealFourierLI ux⟫_ℂ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (channelStrip : Set _))
        fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φ.tsupport_subset hm), zero_smul],
      real_inner_test_lp_eq φ ux, inner_stripRealFourierLI]
  apply Complex.ofReal_injective
  rw [h1, Complex.ofReal_neg, h2, L2.inner_def, L2.inner_def, ← MeasureTheory.integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hmode, hFx] with ξ hm hx
  rw [hm, hx, inner_smul_left, inner_smul_right, starRingEnd_apply]
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Vertical weak differentiation criterion on `channelStrip` via `stripRealFourierLI` when
almost every Fourier mode has an `H¹(-1, 1; ℂ)` representative matching `u^∧(ξ)` and `uy^∧(ξ)`. -/
theorem hasWeakLineDerivOn_eY_of_stripRealFourierLI_h1
    (u uy : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))))
    (hFy : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, TauCeti.IsInH1Interval (-1) 1 w ∧
      w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (stripRealFourierLI u ξ : ℝ → ℂ) ∧
      deriv w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (stripRealFourierLI uy ξ : ℝ → ℂ)) :
    HasWeakLineDerivOn volume channelStrip u uy eY := by
  refine hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, Lp.locallyIntegrableOn u one_le_two, Lp.locallyIntegrableOn uy one_le_two,
      fun φ ↦ ?_⟩
  let wφ : Wkp volume channelStrip 2 1 := Wkp.ofTestFunctionₗ 1 φ
  let dφ : 𝓓(channelStrip, ℝ) := TestFunction.lineDerivCLM ℝ eY φ
  have hpartY : Wkp.value 0 (partYL 0 wφ) = testFunctionLp (mu := volume) 2 dφ := by
    rw [partYL_def, wkpLineDerivL_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
  have hφ_mem : wφ ∈ wkp0Submodule volume channelStrip 2 1 :=
    Wkp.ofTestFunctionₗ_mem_wkp0Submodule 1 φ
  have h1 : ((∫ p, lineDeriv ℝ (φ : _ → ℝ) p eY • (u : _ → ℝ) p : ℝ) : ℂ) =
      ⟪stripRealFourierLI (testFunctionLp (mu := volume) 2 dφ), stripRealFourierLI u⟫_ℂ := by
    have heq : (fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p eY • (u : _ → ℝ) p) =
        fun p ↦ (dφ : _ → ℝ) p • (u : _ → ℝ) p := by
      ext p; rw [TestFunction.coe_lineDerivCLM]
    rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (channelStrip : Set _))
        fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (dφ.tsupport_subset hm), zero_smul],
      real_inner_test_lp_eq dφ u, inner_stripRealFourierLI]
  have h2 : -((∫ p, (φ : _ → ℝ) p • (uy : _ → ℝ) p : ℝ) : ℂ) =
      -⟪stripRealFourierLI (testFunctionLp (mu := volume) 2 φ), stripRealFourierLI uy⟫_ℂ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (channelStrip : Set _))
        fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φ.tsupport_subset hm), zero_smul],
      real_inner_test_lp_eq φ uy, inner_stripRealFourierLI]
  apply Complex.ofReal_injective
  rw [h1, Complex.ofReal_neg, h2, L2.inner_def, L2.inner_def, ← MeasureTheory.integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [exists_h1Zero_stripRealFourierLI_ae 0 wφ hφ_mem, hFy] with ξ hφξ huξ
  rcases hφξ with ⟨w_φ, hwφ_ae, hdwφ_ae⟩
  rcases huξ with ⟨w_u, hwu_h1, hwu_ae, hdwu_ae⟩
  have hval : Wkp.value (0 + 1) wφ = testFunctionLp (mu := volume) 2 φ :=
    Wkp.value_ofTestFunctionₗ 1 φ
  rw [hval] at hwφ_ae
  rw [hpartY] at hdwφ_ae
  have hL : ⟪stripRealFourierLI (testFunctionLp (mu := volume) 2 dφ) ξ,
      stripRealFourierLI u ξ⟫_ℂ = ∫ y in (-1 : ℝ)..1, w_u y * star (deriv w_φ.1 y) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hdwφ_ae, hwu_ae] with y h1' h2'
    rw [RCLike.inner_apply', ← h1', ← h2', mul_comm, Complex.star_def]
  have hR : -⟪stripRealFourierLI (testFunctionLp (mu := volume) 2 φ) ξ,
      stripRealFourierLI uy ξ⟫_ℂ = -∫ y in (-1 : ℝ)..1, deriv w_u y * star (w_φ.1 y) := by
    congr 1
    rw [L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hwφ_ae, hdwu_ae] with y h1' h2'
    rw [RCLike.inner_apply', ← h1', ← h2', mul_comm, Complex.star_def]
  rw [hL, hR, TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one hwu_h1 w_φ.2, neg_neg]

/-- Vertical weak differentiation criterion on `channelStrip` via `stripRealFourierLI`:
if `(uy)^∧(ξ)` pairs against `ψ ∈ 𝓓((-1, 1), ℝ)` as `-∫ ψ' u^∧(ξ)` for a.e. `ξ`, then `uy` is
the weak `eY`-derivative of `u`. -/
theorem hasWeakLineDerivOn_eY_of_stripRealFourierLI
    (u uy : Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))))
    (hFy : ∀ ψ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ), ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (stripRealFourierLI uy ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) *
          (stripRealFourierLI u ξ : ℝ → ℂ) y) :
    HasWeakLineDerivOn volume channelStrip u uy eY := by
  have hall : ∀ᵐ ξ : ℝ ∂volume, ∀ mq : ℕ × List ℚ,
      ∫ y in (-1 : ℝ)..1, (ratPolyTest mq.1 mq.2 y : ℂ) * (stripRealFourierLI uy ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ratPolyTest mq.1 mq.2 : ℝ → ℝ) y : ℝ) : ℂ) *
          (stripRealFourierLI u ξ : ℝ → ℂ) y :=
    ae_all_iff.2 fun mq ↦ hFy (ratPolyTest mq.1 mq.2)
  refine hasWeakLineDerivOn_eY_of_stripRealFourierLI_h1 u uy ?_
  filter_upwards [hall] with ξ hξ
  exact exists_h1_of_ibp_testCross (stripRealFourierLI u ξ) (stripRealFourierLI uy ξ)
    (exists_countable_testCross_ibp_of_forall (stripRealFourierLI u ξ) (stripRealFourierLI uy ξ)
      fun m q ↦ hξ (m, q))

private lemma conjCrossL2_smul_I_mul (F : Lp (α := ℝ) CrossSectionL2 2 volume)
    (hconjF : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (F (-ξ)) = F ξ)
    (Fx : Lp (α := ℝ) CrossSectionL2 2 volume)
    (hFx : ∀ᵐ ξ : ℝ ∂volume, Fx ξ = (Complex.I * (ξ : ℂ)) • F ξ) :
    ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (Fx (-ξ)) = Fx ξ := by
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
  have hFx_neg : ∀ᵐ ξ : ℝ ∂volume, Fx (-ξ) = (Complex.I * ((-ξ : ℝ) : ℂ)) • F (-ξ) := by
    filter_upwards [hqmp.ae_eq_comp hFx] with ξ hξ
    simpa only [Function.comp_apply, neg_one_mul] using hξ
  filter_upwards [hconjF, hFx, hFx_neg] with ξ h1 h2 h3
  rw [h3, h2]
  apply Lp.ext
  filter_upwards [coeFn_conjCrossL2 ((Complex.I * ((-ξ : ℝ) : ℂ)) • F (-ξ)),
    Lp.coeFn_smul (Complex.I * ((-ξ : ℝ) : ℂ)) (F (-ξ)),
    Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (F ξ),
    coeFn_conjCrossL2 (F (-ξ)),
    Lp.ext_iff.1 h1] with y hy1 hy2 hy3 hy4 hy5
  rw [hy1, hy2, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def]
  simp only [Complex.ofReal_neg, mul_neg, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, neg_neg, ← Complex.star_def]
  rw [hy3, Pi.smul_apply, smul_eq_mul, ← hy5, ← hy4]

end WeakDerivFourier

/-! ### Section 2: Sobolev Norm Decompositions & Converse Plancherel Reconstruction -/

section ConversePlancherel

private lemma norm_sq_lp_e2_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (g : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (g₀ g₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (h0 : (fun x ↦ g x 0) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g₀)
    (h1 : (fun x ↦ g x 1) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g₁) :
    ‖g‖ ^ 2 = ‖g₀‖ ^ 2 + ‖g₁‖ ^ 2 := by
  rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral, lp_norm_sq_eq_integral,
    ← integral_add ((Lp.memLp g₀).integrable_norm_pow two_ne_zero)
      ((Lp.memLp g₁).integrable_norm_pow two_ne_zero)]
  refine integral_congr_ae ?_
  filter_upwards [h0, h1] with x hx0 hx1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hx0, hx1]

private lemma wkp_gradient_coords_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Wkp volume Ω 2 1) :
    ((fun x ↦ (Wkp.iteratedGradient 0 u x) 0) =ᵐ[volume.restrict (Ω : Set _)]
      partXL 0 u) ∧
    ((fun x ↦ (Wkp.iteratedGradient 0 u x) 1) =ᵐ[volume.restrict (Ω : Set _)]
      partYL 0 u) := by
  have hc (v : EuclideanSpace ℝ (Fin 2)) (d : Wkp volume Ω 2 0)
      (hd : HasWeakLineDerivOn volume Ω (Wkp.value 1 u) (Wkp.value 0 d) v) :
      (fun x ↦ ⟪Wkp.iteratedGradient 0 u x, v⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        Wkp.value 0 d := by
    have hgrad := (Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn v
    have h1 : HasWeakLineDerivOn volume Ω (Wkp.value 1 u)
        (fun x ↦ ⟪Wkp.iteratedGradient 0 u x, v⟫_ℝ) v := by
      refine hgrad.congr_ae_deriv (.of_forall fun p ↦ ?_)
      simp only [innerSL_apply_apply, real_inner_comm]
    exact h1.ae_eq hd
  have hx := hc eX (partXL 0 u) (by rw [partXL_def]; exact hasWeakLineDerivOn_wkpLineDerivL eX 0 u)
  have hy := hc eY (partYL 0 u) (by rw [partYL_def]; exact hasWeakLineDerivOn_wkpLineDerivL eY 0 u)
  rw [Wkp.value_zero] at hx hy
  refine ⟨?_, ?_⟩
  · filter_upwards [hx] with x h
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h
    simpa only [eX_zero, eX_one, RCLike.inner_apply, conj_trivial, one_mul, zero_mul,
      add_zero] using h
  · filter_upwards [hy] with x h
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h
    simpa only [eY_zero, eY_one, RCLike.inner_apply, conj_trivial, one_mul, zero_mul,
      zero_add] using h

/-- Exact `L²`-norm decomposition of `W^{1,2}(Ω)` into value and coordinate partial derivatives. -/
theorem norm_sq_wkp1_eq_sum {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : Wkp volume Ω 2 1) :
    ‖u‖ ^ 2 = ‖Wkp.value 1 u‖ ^ 2 + ‖partXL 0 u‖ ^ 2 + ‖partYL 0 u‖ ^ 2 := by
  have heq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 u
  rw [Wkp.lowerOrder_zero, ← Wkp.value_one u] at heq
  have ⟨h0, h1⟩ := wkp_gradient_coords_ae u
  rw [heq, norm_sq_lp_e2_eq (Wkp.iteratedGradient 0 u) _ _ h0 h1]
  ring

/-- Converse Plancherel `H¹(S)` reconstruction: given `F, Fx, Fy ∈ L²(ℝ; L²(-1, 1; ℂ))`
satisfying conjugate symmetry, `Fx ξ = (i ξ) • F ξ`, and vertical IBP against `𝓓((-1, 1), ℝ)`,
reconstruct `u ∈ W^{1,2}(S)` with `u = F^∨`, `∂_x u = Fx^∨`, and `∂_y u = Fy^∨`. -/
theorem exists_wkp1_of_fourierModes
    (F Fx Fy : Lp (α := ℝ) CrossSectionL2 2 volume)
    (hconjF : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (F (-ξ)) = F ξ)
    (hconjFy : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (Fy (-ξ)) = Fy ξ)
    (hFx : ∀ᵐ ξ : ℝ ∂volume, Fx ξ = (Complex.I * (ξ : ℂ)) • F ξ)
    (hFy : ∀ ψ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ), ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (Fy ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (F ξ : ℝ → ℂ) y) :
    ∃ u : Wkp volume channelStrip 2 1,
      Wkp.value 1 u = realInvStripFourier F ∧
      partXL 0 u = realInvStripFourier Fx ∧
      partYL 0 u = realInvStripFourier Fy ∧
      ‖u‖ ^ 2 = ‖F‖ ^ 2 + ‖Fx‖ ^ 2 + ‖Fy‖ ^ 2 := by
  have hconjFx := conjCrossL2_smul_I_mul F hconjF Fx hFx
  let u₀ := realInvStripFourier F
  let ux₀ := realInvStripFourier Fx
  let uy₀ := realInvStripFourier Fy
  have hFu : stripRealFourierLI u₀ = F := stripRealFourierLI_realInvStripFourier F hconjF
  have hFux : stripRealFourierLI ux₀ = Fx := stripRealFourierLI_realInvStripFourier Fx hconjFx
  have hFuy : stripRealFourierLI uy₀ = Fy := stripRealFourierLI_realInvStripFourier Fy hconjFy
  have hwdX : HasWeakLineDerivOn volume channelStrip u₀ ux₀ eX := by
    refine hasWeakLineDerivOn_eX_of_stripRealFourierLI u₀ ux₀ ?_
    filter_upwards [Lp.ext_iff.1 hFux, Lp.ext_iff.1 hFu, hFx] with ξ h1 h2 h3
    rw [h1, h2, h3]
  have hwdY : HasWeakLineDerivOn volume channelStrip u₀ uy₀ eY := by
    refine hasWeakLineDerivOn_eY_of_stripRealFourierLI u₀ uy₀ fun ψ ↦ ?_
    filter_upwards [Lp.ext_iff.1 hFuy, Lp.ext_iff.1 hFu, hFy ψ] with ξ h1 h2 h3
    rw [h1, h2, h3]
  obtain ⟨u, hu_val⟩ := TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn
    (EuclideanSpace.basisFun (Fin 2) ℝ) u₀ 0 fun i ↦ by
      fin_cases i
      · exact ⟨ux₀, by simpa only [Wkp.value_zero, Fin.mk_zero, basisFun_fin2_zero] using hwdX⟩
      · exact ⟨uy₀, by simpa only [Wkp.value_zero, Fin.mk_one, basisFun_fin2_one] using hwdY⟩
  have hux : partXL 0 u = ux₀ := by
    apply Lp.ext
    have hx := hasWeakLineDerivOn_wkpLineDerivL eX 0 u
    rw [← partXL_def, hu_val, Wkp.value_zero] at hx
    exact EventuallyEq.rfl.trans (hx.ae_eq hwdX)
  have huy : partYL 0 u = uy₀ := by
    apply Lp.ext
    have hy := hasWeakLineDerivOn_wkpLineDerivL eY 0 u
    rw [← partYL_def, hu_val, Wkp.value_zero] at hy
    exact EventuallyEq.rfl.trans (hy.ae_eq hwdY)
  have hnorm_u : ‖u₀‖ = ‖F‖ := by rw [← stripRealFourierLI.norm_map u₀, hFu]
  have hnorm_ux : ‖ux₀‖ = ‖Fx‖ := by rw [← stripRealFourierLI.norm_map ux₀, hFux]
  have hnorm_uy : ‖uy₀‖ = ‖Fy‖ := by rw [← stripRealFourierLI.norm_map uy₀, hFuy]
  refine ⟨u, hu_val, hux, huy, ?_⟩
  rw [norm_sq_wkp1_eq_sum u, hu_val, hux, huy, hnorm_u, hnorm_ux, hnorm_uy]

/-- Converse Plancherel `H¹(S)` reconstruction from `H¹(-1, 1; ℂ)` representatives of `F` and
`Fy`, deducing conjugate symmetry of `Fy` automatically from that of `F`. -/
theorem exists_wkp1_of_fourierModes_h1
    (F Fx Fy : Lp (α := ℝ) CrossSectionL2 2 volume)
    (hconjF : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (F (-ξ)) = F ξ)
    (hFx : ∀ᵐ ξ : ℝ ∂volume, Fx ξ = (Complex.I * (ξ : ℂ)) • F ξ)
    (h_h1 : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, TauCeti.IsInH1Interval (-1) 1 w ∧
      w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (F ξ : ℝ → ℂ) ∧
      deriv w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (Fy ξ : ℝ → ℂ)) :
    ∃ u : Wkp volume channelStrip 2 1,
      Wkp.value 1 u = realInvStripFourier F ∧
      partXL 0 u = realInvStripFourier Fx ∧
      partYL 0 u = realInvStripFourier Fy ∧
      ‖u‖ ^ 2 = ‖F‖ ^ 2 + ‖Fx‖ ^ 2 + ‖Fy‖ ^ 2 := by
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
  have h_neg : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, TauCeti.IsInH1Interval (-1) 1 w ∧
      w =ᵐ[μY] (F (-ξ) : ℝ → ℂ) ∧ deriv w =ᵐ[μY] (Fy (-ξ) : ℝ → ℂ) := by
    filter_upwards [hqmp.ae h_h1] with ξ hξ
    simpa only [neg_one_mul] using hξ
  have hconjFy : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (Fy (-ξ)) = Fy ξ := by
    filter_upwards [hconjF, h_h1, h_neg] with ξ hFc ⟨w₁, hw₁, hw₁_ae, hdw₁_ae⟩
      ⟨w₀, hw₀, hw₀_ae, hdw₀_ae⟩
    apply Lp.ext
    have hstar_w : (fun y ↦ star (w₀ y)) =ᵐ[μY] w₁ := by
      filter_upwards [hw₀_ae, coeFn_conjCrossL2 (F (-ξ)), Lp.ext_iff.1 hFc, hw₁_ae]
        with y h1 h2 h3 h4
      rw [h1, ← h2, h3, h4]
    have hd_eq := conj_deriv_isInH1_ae hw₀ hw₁ hstar_w
    filter_upwards [coeFn_conjCrossL2 (Fy (-ξ)), hdw₀_ae, hd_eq, hdw₁_ae] with y h1 h2 h3 h4
    rw [h1, ← h2, h3, h4]
  refine exists_wkp1_of_fourierModes F Fx Fy hconjF hconjFy hFx fun ψ ↦ ?_
  filter_upwards [h_h1] with ξ ⟨w, hw, hw_ae, hdw_ae⟩
  exact pairing_of_isInH1_ae hw hw_ae hdw_ae ψ

/-- Norm bound for `W^{2,2}(Ω)` in terms of its value and coordinate partial derivatives through
order 2. -/
theorem norm_sq_wkp2_le_sum {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : Wkp volume Ω 2 2) :
    ‖u‖ ^ 2 ≤ ‖Wkp.value 2 u‖ ^ 2 +
      ‖Wkp.value 1 (partXL 1 u)‖ ^ 2 + ‖Wkp.value 1 (partYL 1 u)‖ ^ 2 +
      ‖partXL 0 (partXL 1 u)‖ ^ 2 + ‖partYL 0 (partXL 1 u)‖ ^ 2 +
      ‖partXL 0 (partYL 1 u)‖ ^ 2 + ‖partYL 0 (partYL 1 u)‖ ^ 2 := by
  have heq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
  have hx_lo : partXL 0 (Wkp.lowerOrder 1 u) = Wkp.lowerOrder 0 (partXL 1 u) := by
    apply Wkp.ext 0; apply Lp.ext
    have ha := hasWeakLineDerivOn_wkpLineDerivL eX 0 (Wkp.lowerOrder 1 u)
    have hb := hasWeakLineDerivOn_wkpLineDerivL eX 1 u
    rw [← partXL_def, ← Wkp.value_succ 1 u, Wkp.value_zero] at ha
    rw [← partXL_def, Wkp.value_succ 0 (partXL 1 u), Wkp.value_zero] at hb
    simpa only [Wkp.value_zero] using ha.ae_eq hb
  have hy_lo : partYL 0 (Wkp.lowerOrder 1 u) = Wkp.lowerOrder 0 (partYL 1 u) := by
    apply Wkp.ext 0; apply Lp.ext
    have ha := hasWeakLineDerivOn_wkpLineDerivL eY 0 (Wkp.lowerOrder 1 u)
    have hb := hasWeakLineDerivOn_wkpLineDerivL eY 1 u
    rw [← partYL_def, ← Wkp.value_succ 1 u, Wkp.value_zero] at ha
    rw [← partYL_def, Wkp.value_succ 0 (partYL 1 u), Wkp.value_zero] at hb
    simpa only [Wkp.value_zero] using ha.ae_eq hb
  have h1 := norm_sq_wkp1_eq_sum (Wkp.lowerOrder 1 u)
  rw [hx_lo, hy_lo, Wkp.lowerOrder_zero, Wkp.lowerOrder_zero,
    ← Wkp.value_one (partXL 1 u), ← Wkp.value_one (partYL 1 u)] at h1
  have hgrad_x : HasWeakFDerivOn volume Ω (Wkp.value 1 (partXL 1 u))
      (fun x ↦ innerSL ℝ (Wkp.iteratedGradient 0 (partXL 1 u) x)) :=
    Wkp.hasWeakFDerivOn_value (partXL 1 u)
  have hgrad_y : HasWeakFDerivOn volume Ω (Wkp.value 1 (partYL 1 u))
      (fun x ↦ innerSL ℝ (Wkp.iteratedGradient 0 (partYL 1 u) x)) :=
    Wkp.hasWeakFDerivOn_value (partYL 1 u)
  have hH_x : (fun x ↦ (Wkp.iteratedGradient 1 u x).adjoint eX) =ᵐ[volume.restrict (Ω : Set _)]
      Wkp.iteratedGradient 0 (partXL 1 u) := by
    have hH := Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    have hv : (fun x ↦ ⟪eX, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] Wkp.value 1 (partXL 1 u) := by
      have h1' := (wkp_gradient_coords_ae (Wkp.lowerOrder 1 u)).1
      filter_upwards [h1'] with x hx
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [eX_zero, eX_one, RCLike.inner_apply, conj_trivial, mul_one, mul_zero, add_zero]
      rw [hx, hx_lo, Wkp.lowerOrder_zero]
      exact (congrFun (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ))
        (Wkp.value_one (partXL 1 u))) x).symm
    have hfx : HasWeakFDerivOn volume Ω (Wkp.value 1 (partXL 1 u))
        (fun x ↦ innerSL ℝ ((Wkp.iteratedGradient 1 u x).adjoint eX)) := by
      refine ((hH.clm_comp (innerSL ℝ eX)).congr_ae ?_).congr_ae_deriv ?_
      · filter_upwards [hv] with x hx
        exact hx
      · filter_upwards with x
        ext v
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          ContinuousLinearMap.adjoint_inner_left]
    have hae := hfx.ae_eq hgrad_x
    filter_upwards [hae] with x hx
    exact ext_inner_right ℝ fun w ↦ by
      simpa only [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.1 hx w
  have hH_y : (fun x ↦ (Wkp.iteratedGradient 1 u x).adjoint eY) =ᵐ[volume.restrict (Ω : Set _)]
      Wkp.iteratedGradient 0 (partYL 1 u) := by
    have hH := Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    have hv : (fun x ↦ ⟪eY, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] Wkp.value 1 (partYL 1 u) := by
      have h1' := (wkp_gradient_coords_ae (Wkp.lowerOrder 1 u)).2
      filter_upwards [h1'] with x hx
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [eY_zero, eY_one, RCLike.inner_apply, conj_trivial, mul_one, mul_zero, zero_add]
      rw [hx, hy_lo, Wkp.lowerOrder_zero]
      exact (congrFun (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ))
        (Wkp.value_one (partYL 1 u))) x).symm
    have hfy : HasWeakFDerivOn volume Ω (Wkp.value 1 (partYL 1 u))
        (fun x ↦ innerSL ℝ ((Wkp.iteratedGradient 1 u x).adjoint eY)) := by
      refine ((hH.clm_comp (innerSL ℝ eY)).congr_ae ?_).congr_ae_deriv ?_
      · filter_upwards [hv] with x hx
        exact hx
      · filter_upwards with x
        ext v
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          ContinuousLinearMap.adjoint_inner_left]
    have hae := hfy.ae_eq hgrad_y
    filter_upwards [hae] with x hx
    exact ext_inner_right ℝ fun w ↦ by
      simpa only [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.1 hx w
  have hhess_le : ‖Wkp.iteratedGradient 1 u‖ ^ 2 ≤
      ‖Wkp.iteratedGradient 0 (partXL 1 u)‖ ^ 2 + ‖Wkp.iteratedGradient 0 (partYL 1 u)‖ ^ 2 := by
    have hig := lp_norm_sq_eq_integral (Wkp.iteratedGradient 1 u)
    have higx := lp_norm_sq_eq_integral (Wkp.iteratedGradient 0 (partXL 1 u))
    have higy := lp_norm_sq_eq_integral (Wkp.iteratedGradient 0 (partYL 1 u))
    rw [hig, higx, higy,
      ← integral_add ((Lp.memLp _).integrable_norm_pow two_ne_zero)
        ((Lp.memLp _).integrable_norm_pow two_ne_zero)]
    refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero)
      (((Lp.memLp _).integrable_norm_pow two_ne_zero).add
        ((Lp.memLp _).integrable_norm_pow two_ne_zero)) ?_
    filter_upwards [hH_x, hH_y] with x hx hy
    let A := Wkp.iteratedGradient 1 u x
    have hA : ‖A‖ ≤ Real.sqrt
        (‖Wkp.iteratedGradient 0 (partXL 1 u) x‖ ^ 2 +
          ‖Wkp.iteratedGradient 0 (partYL 1 u) x‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg _) fun v ↦ ?_
      have hAv_sq : ‖A v‖ ^ 2 = ⟪A v, eX⟫_ℝ ^ 2 + ⟪A v, eY⟫_ℝ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0x : ⟪A v, eX⟫_ℝ = (A v) 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [eX_zero, eX_one, RCLike.inner_apply, conj_trivial, one_mul, zero_mul, add_zero]
        have h1y : ⟪A v, eY⟫_ℝ = (A v) 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [eY_zero, eY_one, RCLike.inner_apply, conj_trivial, one_mul, zero_mul, zero_add]
        rw [h0x, h1y, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hcx : ⟪A v, eX⟫_ℝ = ⟪Wkp.iteratedGradient 0 (partXL 1 u) x, v⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right A v eX, hx, real_inner_comm]
      have hcy : ⟪A v, eY⟫_ℝ = ⟪Wkp.iteratedGradient 0 (partYL 1 u) x, v⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right A v eY, hy, real_inner_comm]
      rw [hcx, hcy] at hAv_sq
      have hcs : ⟪Wkp.iteratedGradient 0 (partXL 1 u) x, v⟫_ℝ ^ 2 +
          ⟪Wkp.iteratedGradient 0 (partYL 1 u) x, v⟫_ℝ ^ 2 ≤
          (‖Wkp.iteratedGradient 0 (partXL 1 u) x‖ ^ 2 +
            ‖Wkp.iteratedGradient 0 (partYL 1 u) x‖ ^ 2) * ‖v‖ ^ 2 := by
        have h1' := pow_le_pow_left₀ (abs_nonneg _)
          (abs_real_inner_le_norm (Wkp.iteratedGradient 0 (partXL 1 u) x) v) 2
        have h2' := pow_le_pow_left₀ (abs_nonneg _)
          (abs_real_inner_le_norm (Wkp.iteratedGradient 0 (partYL 1 u) x) v) 2
        rw [sq_abs, mul_pow] at h1' h2'
        linarith
      have hsq := hAv_sq.trans_le hcs
      rw [← Real.sqrt_sq (norm_nonneg (A v))]
      refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)]
    have hsq := pow_le_pow_left₀ (norm_nonneg A) hA 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hgx_eq : ‖Wkp.iteratedGradient 0 (partXL 1 u)‖ ^ 2 =
      ‖partXL 0 (partXL 1 u)‖ ^ 2 + ‖partYL 0 (partXL 1 u)‖ ^ 2 :=
    norm_sq_lp_e2_eq _ _ _ (wkp_gradient_coords_ae (partXL 1 u)).1
      (wkp_gradient_coords_ae (partXL 1 u)).2
  have hgy_eq : ‖Wkp.iteratedGradient 0 (partYL 1 u)‖ ^ 2 =
      ‖partXL 0 (partYL 1 u)‖ ^ 2 + ‖partYL 0 (partYL 1 u)‖ ^ 2 :=
    norm_sq_lp_e2_eq _ _ _ (wkp_gradient_coords_ae (partYL 1 u)).1
      (wkp_gradient_coords_ae (partYL 1 u)).2
  rw [show Wkp.value 2 u = Wkp.value 1 (Wkp.lowerOrder 1 u) from Wkp.value_succ 1 u, heq]
  refine (add_le_add (le_refl _) hhess_le).trans_eq ?_
  rw [h1, hgx_eq, hgy_eq]
  ring

private lemma conjCrossL2_ae_of_h2 (F Fy Fyy : Lp (α := ℝ) CrossSectionL2 2 volume)
    (hconjF : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (F (-ξ)) = F ξ)
    (h_h2 : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, IsInH2Interval w ∧
      w =ᵐ[μY] (F ξ : ℝ → ℂ) ∧ deriv w =ᵐ[μY] (Fy ξ : ℝ → ℂ) ∧
      deriv (deriv w) =ᵐ[μY] (Fyy ξ : ℝ → ℂ)) :
    (∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (Fy (-ξ)) = Fy ξ) ∧
      (∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (Fyy (-ξ)) = Fyy ξ) := by
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
  have h_neg : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, IsInH2Interval w ∧
      w =ᵐ[μY] (F (-ξ) : ℝ → ℂ) ∧ deriv w =ᵐ[μY] (Fy (-ξ) : ℝ → ℂ) ∧
      deriv (deriv w) =ᵐ[μY] (Fyy (-ξ) : ℝ → ℂ) := by
    filter_upwards [hqmp.ae h_h2] with ξ hξ
    simpa only [neg_one_mul] using hξ
  have hconjFy : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (Fy (-ξ)) = Fy ξ := by
    filter_upwards [hconjF, h_h2, h_neg] with ξ hFc ⟨w₁, hw₁, hw₁_ae, hdw₁_ae, _⟩
      ⟨w₀, hw₀, hw₀_ae, hdw₀_ae, _⟩
    apply Lp.ext
    have hstar_w : (fun y ↦ star (w₀ y)) =ᵐ[μY] w₁ := by
      filter_upwards [hw₀_ae, coeFn_conjCrossL2 (F (-ξ)), Lp.ext_iff.1 hFc, hw₁_ae]
        with y h1 h2 h3 h4
      rw [h1, ← h2, h3, h4]
    have hd_eq := conj_deriv_isInH1_ae hw₀.1 hw₁.1 hstar_w
    filter_upwards [coeFn_conjCrossL2 (Fy (-ξ)), hdw₀_ae, hd_eq, hdw₁_ae] with y h1 h2 h3 h4
    rw [h1, ← h2, h3, h4]
  refine ⟨hconjFy, ?_⟩
  filter_upwards [hconjFy, h_h2, h_neg] with ξ hGc ⟨w₁, hw₁, _, hdw₁_ae, hddw₁_ae⟩
    ⟨w₀, hw₀, _, hdw₀_ae, hddw₀_ae⟩
  apply Lp.ext
  have hloc (w : ℝ → ℂ) : derivWithin w I1 =ᵐ[μY] deriv w := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ derivWithin_of_mem_nhds
      (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)
  have hloc2 (w : ℝ → ℂ) : deriv (derivWithin w I1) =ᵐ[μY] deriv (deriv w) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  have hstar_dw : (fun y ↦ star (derivWithin w₀ I1 y)) =ᵐ[μY] derivWithin w₁ I1 := by
    filter_upwards [hloc w₀, hdw₀_ae, coeFn_conjCrossL2 (Fy (-ξ)), Lp.ext_iff.1 hGc,
      hdw₁_ae, hloc w₁] with y h1 h2 h3 h4 h5 h6
    rw [h1, h2, ← h3, h4, ← h5, h6]
  have hd_eq := conj_deriv_isInH1_ae hw₀.2 hw₁.2 hstar_dw
  filter_upwards [coeFn_conjCrossL2 (Fyy (-ξ)), hddw₀_ae, hloc2 w₀, hd_eq, hloc2 w₁,
    hddw₁_ae] with y h1 h2 h3 h4 h5 h6
  rw [h1, ← h2, ← h3, h4, h5, h6]

private lemma ibp_mul_I_mul {F Fx Fy Fxy : Lp (α := ℝ) CrossSectionL2 2 volume}
    (hFx : ∀ᵐ ξ : ℝ ∂volume, Fx ξ = (Complex.I * (ξ : ℂ)) • F ξ)
    (hFxy : ∀ᵐ ξ : ℝ ∂volume, Fxy ξ = (Complex.I * (ξ : ℂ)) • Fy ξ)
    (h_h1 : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, TauCeti.IsInH1Interval (-1) 1 w ∧
      w =ᵐ[μY] (F ξ : ℝ → ℂ) ∧ deriv w =ᵐ[μY] (Fy ξ : ℝ → ℂ))
    (ψ : 𝓓(Ioo1, ℝ)) :
    ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (Fxy ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (Fx ξ : ℝ → ℂ) y := by
  filter_upwards [h_h1, hFx, hFxy] with ξ ⟨w, hw, hw_ae, hdw_ae⟩ hFxξ hFxyξ
  have hmul := congrArg (fun z : ℂ ↦ (Complex.I * (ξ : ℂ)) * z)
    (pairing_of_isInH1_ae hw hw_ae hdw_ae ψ)
  rw [← intervalIntegral.integral_const_mul, mul_neg, ← intervalIntegral.integral_const_mul] at hmul
  rw [hFxξ, hFxyξ]
  have hL : ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) *
        (((Complex.I * (ξ : ℂ)) • Fy ξ : CrossSectionL2) : ℝ → ℂ) y =
      ∫ y in (-1 : ℝ)..1, (Complex.I * (ξ : ℂ)) * ((ψ y : ℂ) * (Fy ξ : ℝ → ℂ) y) := by
    rw [intervalIntegral.integral_of_le neg_one_le_one,
      intervalIntegral.integral_of_le neg_one_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (Fy ξ)] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]; ring
  have hR : ∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) *
        (((Complex.I * (ξ : ℂ)) • F ξ : CrossSectionL2) : ℝ → ℂ) y =
      ∫ y in (-1 : ℝ)..1, (Complex.I * (ξ : ℂ)) *
        (((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (F ξ : ℝ → ℂ) y) := by
    rw [intervalIntegral.integral_of_le neg_one_le_one,
      intervalIntegral.integral_of_le neg_one_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (F ξ)] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]; ring
  rw [hL, hR]; exact hmul

private lemma exists_wkp2_of_fourierModes_core
    (F Fx Fxx Fy Fxy Fyy : Lp (α := ℝ) CrossSectionL2 2 volume)
    (hconjF : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (F (-ξ)) = F ξ)
    (hconjFy : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (Fy (-ξ)) = Fy ξ)
    (hconjFyy : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (Fyy (-ξ)) = Fyy ξ)
    (hFx : ∀ᵐ ξ : ℝ ∂volume, Fx ξ = (Complex.I * (ξ : ℂ)) • F ξ)
    (hFxx : ∀ᵐ ξ : ℝ ∂volume, Fxx ξ = (Complex.I * (ξ : ℂ)) • Fx ξ)
    (hFxy : ∀ᵐ ξ : ℝ ∂volume, Fxy ξ = (Complex.I * (ξ : ℂ)) • Fy ξ)
    (hFxy_y : ∀ ψ : 𝓓(Ioo1, ℝ), ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (Fxy ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (Fx ξ : ℝ → ℂ) y)
    (hFy_ibp : ∀ ψ : 𝓓(Ioo1, ℝ), ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (Fy ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (F ξ : ℝ → ℂ) y)
    (hFyy_ibp : ∀ ψ : 𝓓(Ioo1, ℝ), ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (Fyy ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (Fy ξ : ℝ → ℂ) y) :
    ∃ u : Wkp volume channelStrip 2 2,
      Wkp.value 2 u = realInvStripFourier F ∧
      Wkp.value 1 (partXL 1 u) = realInvStripFourier Fx ∧
      Wkp.value 1 (partYL 1 u) = realInvStripFourier Fy ∧
      partXL 0 (partXL 1 u) = realInvStripFourier Fxx ∧
      partYL 0 (partXL 1 u) = realInvStripFourier Fxy ∧
      partXL 0 (partYL 1 u) = realInvStripFourier Fxy ∧
      partYL 0 (partYL 1 u) = realInvStripFourier Fyy := by
  have hconjFx := conjCrossL2_smul_I_mul F hconjF Fx hFx
  have hconjFxy := conjCrossL2_smul_I_mul Fy hconjFy Fxy hFxy
  obtain ⟨ux, hux_val, huxx, huxy, _⟩ :=
    exists_wkp1_of_fourierModes Fx Fxx Fxy hconjFx hconjFxy hFxx hFxy_y
  obtain ⟨uy, huy_val, huyx, huyy, _⟩ :=
    exists_wkp1_of_fourierModes Fy Fxy Fyy hconjFy hconjFyy hFxy hFyy_ibp
  have hFu : stripRealFourierLI (realInvStripFourier F) = F :=
    stripRealFourierLI_realInvStripFourier F hconjF
  have hFux : stripRealFourierLI (realInvStripFourier Fx) = Fx :=
    stripRealFourierLI_realInvStripFourier Fx hconjFx
  have hFuy : stripRealFourierLI (realInvStripFourier Fy) = Fy :=
    stripRealFourierLI_realInvStripFourier Fy hconjFy
  have hwdX :
      HasWeakLineDerivOn volume channelStrip (realInvStripFourier F) (Wkp.value 1 ux) eX := by
    rw [hux_val]
    refine hasWeakLineDerivOn_eX_of_stripRealFourierLI _ _ ?_
    filter_upwards [Lp.ext_iff.1 hFux, Lp.ext_iff.1 hFu, hFx] with ξ h1 h2 h3
    rw [h1, h2, h3]
  have hwdY :
      HasWeakLineDerivOn volume channelStrip (realInvStripFourier F) (Wkp.value 1 uy) eY := by
    rw [huy_val]
    refine hasWeakLineDerivOn_eY_of_stripRealFourierLI _ _ fun ψ ↦ ?_
    filter_upwards [Lp.ext_iff.1 hFuy, Lp.ext_iff.1 hFu, hFy_ibp ψ] with ξ h1 h2 h3
    rw [h1, h2, h3]
  obtain ⟨u, hu_val⟩ := TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn
    (EuclideanSpace.basisFun (Fin 2) ℝ) (realInvStripFourier F) 1 fun i ↦ by
      fin_cases i
      · exact ⟨ux, by simpa only [Fin.mk_zero, basisFun_fin2_zero] using hwdX⟩
      · exact ⟨uy, by simpa only [Fin.mk_one, basisFun_fin2_one] using hwdY⟩
  have hpx : partXL 1 u = ux := by
    apply Wkp.ext 1; apply Lp.ext
    have hx := hasWeakLineDerivOn_wkpLineDerivL eX 1 u
    rw [← partXL_def, hu_val] at hx
    exact hx.ae_eq hwdX
  have hpy : partYL 1 u = uy := by
    apply Wkp.ext 1; apply Lp.ext
    have hy := hasWeakLineDerivOn_wkpLineDerivL eY 1 u
    rw [← partYL_def, hu_val] at hy
    exact hy.ae_eq hwdY
  refine ⟨u, hu_val, (congrArg (Wkp.value 1) hpx).trans hux_val,
    (congrArg (Wkp.value 1) hpy).trans huy_val,
    (congrArg (partXL 0) hpx).trans huxx,
    (congrArg (partYL 0) hpx).trans huxy,
    (congrArg (partXL 0) hpy).trans huyx,
    (congrArg (partYL 0) hpy).trans huyy⟩

/-- Converse Plancherel `H²(S)` reconstruction from Fourier modes `F, Fx, Fxx, Fy, Fxy, Fyy`
in `L²(ℝ; L²(-1, 1; ℂ))` with `H²(-1, 1; ℂ)` cross-sectional representatives. -/
theorem exists_wkp2_of_fourierModes
    (F Fx Fxx Fy Fxy Fyy : Lp (α := ℝ) CrossSectionL2 2 volume)
    (hconjF : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (F (-ξ)) = F ξ)
    (hFx : ∀ᵐ ξ : ℝ ∂volume, Fx ξ = (Complex.I * (ξ : ℂ)) • F ξ)
    (hFxx : ∀ᵐ ξ : ℝ ∂volume, Fxx ξ = (Complex.I * (ξ : ℂ)) • Fx ξ)
    (hFxy : ∀ᵐ ξ : ℝ ∂volume, Fxy ξ = (Complex.I * (ξ : ℂ)) • Fy ξ)
    (h_h2 : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, IsInH2Interval w ∧
      w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (F ξ : ℝ → ℂ) ∧
      deriv w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (Fy ξ : ℝ → ℂ) ∧
      deriv (deriv w) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (Fyy ξ : ℝ → ℂ)) :
    ∃ u : Wkp volume channelStrip 2 2,
      Wkp.value 2 u = realInvStripFourier F ∧
      Wkp.value 1 (partXL 1 u) = realInvStripFourier Fx ∧
      Wkp.value 1 (partYL 1 u) = realInvStripFourier Fy ∧
      partXL 0 (partXL 1 u) = realInvStripFourier Fxx ∧
      partYL 0 (partXL 1 u) = realInvStripFourier Fxy ∧
      partXL 0 (partYL 1 u) = realInvStripFourier Fxy ∧
      partYL 0 (partYL 1 u) = realInvStripFourier Fyy ∧
      ‖u‖ ^ 2 ≤ ‖F‖ ^ 2 + ‖Fx‖ ^ 2 + ‖Fy‖ ^ 2 +
        ‖Fxx‖ ^ 2 + 2 * ‖Fxy‖ ^ 2 + ‖Fyy‖ ^ 2 := by
  have ⟨hconjFy, hconjFyy⟩ := conjCrossL2_ae_of_h2 F Fy Fyy hconjF h_h2
  have hconjFx := conjCrossL2_smul_I_mul F hconjF Fx hFx
  have hconjFxy := conjCrossL2_smul_I_mul Fy hconjFy Fxy hFxy
  have h_h1 : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, TauCeti.IsInH1Interval (-1) 1 w ∧
      w =ᵐ[μY] (F ξ : ℝ → ℂ) ∧ deriv w =ᵐ[μY] (Fy ξ : ℝ → ℂ) :=
    h_h2.mono fun _ ⟨w, hw, h1, h2, _⟩ ↦ ⟨w, hw.1, h1, h2⟩
  have hFxy_y : ∀ ψ : 𝓓(Ioo1, ℝ), ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (Fxy ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (Fx ξ : ℝ → ℂ) y :=
    ibp_mul_I_mul hFx hFxy h_h1
  have hFy_ibp : ∀ ψ : 𝓓(Ioo1, ℝ), ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (Fy ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (F ξ : ℝ → ℂ) y := fun ψ ↦ by
    filter_upwards [h_h2] with ξ ⟨w, hw, hw_ae, hdw_ae, _⟩
    exact pairing_of_isInH1_ae hw.1 hw_ae hdw_ae ψ
  have hFyy_ibp : ∀ ψ : 𝓓(Ioo1, ℝ), ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (Fyy ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) * (Fy ξ : ℝ → ℂ) y := fun ψ ↦ by
    filter_upwards [h_h2] with ξ ⟨w, hw, _, hdw_ae, hddw_ae⟩
    have hloc : derivWithin w I1 =ᵐ[μY] deriv w := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)
    have hloc2 : deriv (derivWithin w I1) =ᵐ[μY] deriv (deriv w) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ derivWithin_of_mem_nhds
          (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
    exact pairing_of_isInH1_ae hw.2 (hloc.trans hdw_ae) (hloc2.trans hddw_ae) ψ
  obtain ⟨u, hu_val, hx1, hy1, hxx1, hxy1, hyx1, hyy1⟩ := exists_wkp2_of_fourierModes_core
    F Fx Fxx Fy Fxy Fyy hconjF hconjFy hconjFyy hFx hFxx hFxy hFxy_y hFy_ibp hFyy_ibp
  refine ⟨u, hu_val, hx1, hy1, hxx1, hxy1, hyx1, hyy1, ?_⟩
  have hnb := norm_sq_wkp2_le_sum u
  have hnorm_lp (G : Lp (α := ℝ) CrossSectionL2 2 volume)
      (hG : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (G (-ξ)) = G ξ) :
      ‖realInvStripFourier G‖ = ‖G‖ := by
    rw [← stripRealFourierLI.norm_map (realInvStripFourier G),
      stripRealFourierLI_realInvStripFourier G hG]
  have hn0 : ‖Wkp.value 2 u‖ = ‖F‖ := by rw [hu_val]; exact hnorm_lp F hconjF
  have hn1 : ‖Wkp.value 1 (partXL 1 u)‖ = ‖Fx‖ := by rw [hx1]; exact hnorm_lp Fx hconjFx
  have hn2 : ‖Wkp.value 1 (partYL 1 u)‖ = ‖Fy‖ := by rw [hy1]; exact hnorm_lp Fy hconjFy
  have hn3 : ‖partXL 0 (partXL 1 u)‖ = ‖Fxx‖ := by
    rw [hxx1]; exact hnorm_lp Fxx (conjCrossL2_smul_I_mul Fx hconjFx Fxx hFxx)
  have hn4 : ‖partYL 0 (partXL 1 u)‖ = ‖Fxy‖ := by
    rw [hxy1]; exact hnorm_lp Fxy hconjFxy
  have hn5 : ‖partXL 0 (partYL 1 u)‖ = ‖Fxy‖ := by
    rw [hyx1]; exact hnorm_lp Fxy hconjFxy
  have hn6 : ‖partYL 0 (partYL 1 u)‖ = ‖Fyy‖ := by
    rw [hyy1]; exact hnorm_lp Fyy hconjFyy
  rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6] at hnb
  linarith

end ConversePlancherel

end TauCeti.PDE.ChannelStokes
