module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.Analysis.Approximation.OperatorApproximation.TauberWiener
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import PaperLib.NumericalAnalysis.Approximation.Lagrange
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Continuous Non-Polynomial Universal Approximation for Shallow and Single-Hidden-Layer Networks

Proves the Leshno–Lin–Pinkus–Schocken theorem (Leshno, Lin, Pinkus, and Schocken, *Neural
Networks* 6 (1993), 861–867; Pinkus, *Acta Numerica* 8 (1999), 143–195) under standard Lean
axioms: a continuous scalar activation `g : ℝ → ℝ` is Tauber–Wiener if and only if it does not
coincide globally on `ℝ` with any polynomial `P : ℝ[X]`. The proof constructs a Banach-space
superposition of normalized smooth bump functions over `ℓ¹(ℕ, ℝ)`, applies the Baire category
theorem together with Lagrange nodal interpolation at natural-number nodes to extract a smooth
non-polynomial convolution `Φ c ⋆ g`, invokes smooth Tauber–Wiener approximation, and discretizes
the compactly supported convolution integral by uniform Riemann sums.

From this univariate characterization and Chen–Chen multivariate ridge approximation, we derive
uniform approximation on compact subsets `K ⊆ EuclideanSpace ℝ (Fin d_in)` both for scalar
`ShallowNetwork.eval` networks and for vector-valued single-hidden-layer architectures
`ShallowNetwork.singleHiddenLayerSpec` realized via `TauCeti.Neuromanifold.MLPSpec.realize`,
together with `C(K, EuclideanSpace ℝ (Fin d_out))` density, a concrete multi-output `Real.relu`
example on the closed unit disk of `ℝ²`, and polynomial non-density sharpness on `[0, 1]`.

## Main declarations

* Continuous non-polynomial Tauber–Wiener equivalence (`Real`):
  `Real.isTauberWiener_of_continuous_not_polynomial`,
  `Real.isTauberWiener_iff_not_polynomial_of_continuous`, `Real.not_polynomial_relu`.
* Scalar shallow-network and vector-valued single-hidden-layer MLP universal approximation
  (`ShallowNetwork`): `ShallowNetwork.exists_eval_sub_lt_of_continuous_not_polynomial`,
  `ShallowNetwork.singleHiddenLayerSpec`, `ShallowNetwork.singleHiddenLayerSpec_def`,
  `ShallowNetwork.singleHiddenLayerSpec_width`,
  `ShallowNetwork.singleHiddenLayerSpec_activation`,
  `ShallowNetwork.exists_mlp_realize_sub_lt_of_continuous_not_polynomial`,
  `ShallowNetwork.dense_mlp_realize_of_continuous_not_polynomial`.
* Sharpness obstruction and concrete example (`ShallowNetwork`):
  `ShallowNetwork.not_dense_mlp_realize_polynomial`,
  `ShallowNetwork.exists_relu_mlp_realize_fin2`.
-/

public section
noncomputable section

open ContinuousLinearMap (lsmul)
open Filter Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Convolution InnerProductSpace Polynomial

/-! ### 1. Leshno–Lin–Pinkus–Schocken Theorem for Continuous Scalar Activations -/

namespace Real

section MollifierSuperposition

private def mollifierBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / ((n : ℝ) + 4)
  rOut := 1 / ((n : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity) (by linarith)

private def mollifierKernel (n : ℕ) : ℝ → ℝ :=
  (mollifierBump n).normed volume

private lemma mollifierBump_rOut_lt_one (n : ℕ) : (mollifierBump n).rOut < 1 := by
  change 1 / ((n : ℝ) + 2) < 1
  exact div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma contDiff_mollifierKernel (n : ℕ) : ContDiff ℝ ∞ (mollifierKernel n) :=
  (mollifierBump n).contDiff_normed

private lemma tsupport_mollifierKernel_subset_Icc (n : ℕ) :
    tsupport (mollifierKernel n) ⊆ Set.Icc (-1 : ℝ) 1 := by
  rw [mollifierKernel, (mollifierBump n).tsupport_normed_eq]
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
  have hlt : |y| ≤ 1 := hy.trans (mollifierBump_rOut_lt_one n).le
  exact abs_le.mp hlt

private lemma mollifierKernel_eq_zero_of_notMem_Icc (n : ℕ) {y : ℝ}
    (hy : y ∉ Set.Icc (-1 : ℝ) 1) : mollifierKernel n y = 0 := by
  by_contra hne
  exact hy (tsupport_mollifierKernel_subset_Icc n (subset_tsupport _ hne))

private lemma tendsto_mollifierBump_rOut :
    Tendsto (fun n : ℕ ↦ (mollifierBump n).rOut) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_mollifierKernel_conv {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (mollifierKernel n ⋆[lsmul ℝ ℝ, volume] g) x) atTop (𝓝 (g x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous tendsto_mollifierBump_rOut hg x

private def derivWeight (n : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range (n + 1),
    sSup ((fun y : ℝ ↦ ‖iteratedFDeriv ℝ k (mollifierKernel n) y‖) '' Set.Icc (-1 : ℝ) 1)

private lemma sSup_iteratedFDeriv_mollifierKernel_nonneg (n k : ℕ) :
    0 ≤ sSup ((fun y : ℝ ↦ ‖iteratedFDeriv ℝ k (mollifierKernel n) y‖) ''
      Set.Icc (-1 : ℝ) 1) := by
  have hcont : Continuous fun y : ℝ ↦ ‖iteratedFDeriv ℝ k (mollifierKernel n) y‖ :=
    ((contDiff_mollifierKernel n).continuous_iteratedFDeriv (by simp)).norm
  have hbdd : BddAbove ((fun y : ℝ ↦ ‖iteratedFDeriv ℝ k (mollifierKernel n) y‖) ''
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.bddAbove_image hcont.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (norm_nonneg (iteratedFDeriv ℝ k (mollifierKernel n) 0)).trans
    (le_csSup hbdd ⟨0, h0, rfl⟩)

private lemma one_le_derivWeight (n : ℕ) : 1 ≤ derivWeight n := by
  have hsum : 0 ≤ ∑ k ∈ Finset.range (n + 1),
      sSup ((fun y : ℝ ↦ ‖iteratedFDeriv ℝ k (mollifierKernel n) y‖) ''
        Set.Icc (-1 : ℝ) 1) :=
    Finset.sum_nonneg fun k _ ↦ sSup_iteratedFDeriv_mollifierKernel_nonneg n k
  rw [derivWeight]
  linarith

private lemma derivWeight_pos (n : ℕ) : 0 < derivWeight n :=
  zero_lt_one.trans_le (one_le_derivWeight n)

private lemma norm_iteratedFDeriv_mollifierKernel_le (n k : ℕ) (hk : k ≤ n) (y : ℝ) :
    ‖iteratedFDeriv ℝ k (mollifierKernel n) y‖ ≤ derivWeight n := by
  by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
  · have hcont : Continuous fun z : ℝ ↦ ‖iteratedFDeriv ℝ k (mollifierKernel n) z‖ :=
      ((contDiff_mollifierKernel n).continuous_iteratedFDeriv (by simp)).norm
    have hbdd : BddAbove ((fun z : ℝ ↦ ‖iteratedFDeriv ℝ k (mollifierKernel n) z‖) ''
        Set.Icc (-1 : ℝ) 1) :=
      isCompact_Icc.bddAbove_image hcont.continuousOn
    have hle_sup : ‖iteratedFDeriv ℝ k (mollifierKernel n) y‖ ≤
        sSup ((fun z : ℝ ↦ ‖iteratedFDeriv ℝ k (mollifierKernel n) z‖) ''
          Set.Icc (-1 : ℝ) 1) :=
      le_csSup hbdd ⟨y, hy, rfl⟩
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle_sum : sSup ((fun z : ℝ ↦ ‖iteratedFDeriv ℝ k (mollifierKernel n) z‖) ''
          Set.Icc (-1 : ℝ) 1) ≤
        ∑ j ∈ Finset.range (n + 1),
          sSup ((fun z : ℝ ↦ ‖iteratedFDeriv ℝ j (mollifierKernel n) z‖) ''
            Set.Icc (-1 : ℝ) 1) :=
      Finset.single_le_sum (fun j _ ↦ sSup_iteratedFDeriv_mollifierKernel_nonneg n j) hmem
    rw [derivWeight]
    linarith
  · have hnot : y ∉ Function.support (iteratedFDeriv ℝ k (mollifierKernel n)) := fun hmem ↦
      hy (tsupport_mollifierKernel_subset_Icc n (support_iteratedFDeriv_subset k hmem))
    rw [Function.notMem_support.mp hnot, norm_zero]
    exact (derivWeight_pos n).le

private lemma abs_mollifierKernel_le (n : ℕ) (y : ℝ) :
    |mollifierKernel n y| ≤ derivWeight n := by
  have h := norm_iteratedFDeriv_mollifierKernel_le n 0 (Nat.zero_le n) y
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h

private abbrev SeqL1 : Type := lp (fun _ : ℕ ↦ ℝ) 1

private def superposedKernel (c : SeqL1) (y : ℝ) : ℝ :=
  ∑' n : ℕ, (c n / derivWeight n) * mollifierKernel n y

private lemma norm_term_le_norm_coord (c : SeqL1) (n : ℕ) (y : ℝ) :
    ‖(c n / derivWeight n) * mollifierKernel n y‖ ≤ ‖c n‖ := by
  have hnn : 0 ≤ |c n| * (derivWeight n)⁻¹ :=
    mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (derivWeight_pos n).le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (derivWeight_pos n), div_eq_mul_inv]
  calc |c n| * (derivWeight n)⁻¹ * |mollifierKernel n y|
      ≤ |c n| * (derivWeight n)⁻¹ * derivWeight n :=
        mul_le_mul_of_nonneg_left (abs_mollifierKernel_le n y) hnn
    _ = |c n| := by rw [mul_assoc, inv_mul_cancel₀ (derivWeight_pos n).ne', mul_one]

private lemma summable_superposedKernel_term (c : SeqL1) (y : ℝ) :
    Summable fun n : ℕ ↦ (c n / derivWeight n) * mollifierKernel n y :=
  Summable.of_norm_bounded c.2.norm.summable_of_one fun n ↦ norm_term_le_norm_coord c n y

private lemma abs_superposedKernel_le_norm (c : SeqL1) (y : ℝ) :
    |superposedKernel c y| ≤ ‖c‖ := by
  have h1 : |superposedKernel c y| ≤
      ∑' n : ℕ, ‖(c n / derivWeight n) * mollifierKernel n y‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (summable_superposedKernel_term c y).norm
  have h2 : ∑' n : ℕ, ‖(c n / derivWeight n) * mollifierKernel n y‖ ≤ ∑' n : ℕ, ‖c n‖ :=
    Summable.tsum_le_tsum (fun n ↦ norm_term_le_norm_coord c n y)
      (summable_superposedKernel_term c y).norm c.2.norm.summable_of_one
  have h3 : ∑' n : ℕ, ‖c n‖ = ‖c‖ := by
    have hp : 0 < (1 : ENNReal).toReal := by norm_num
    simpa using (lp.norm_eq_tsum_rpow hp c).symm
  exact (h1.trans h2).trans_eq h3

private lemma superposedKernel_eq_zero_of_notMem_Icc (c : SeqL1) {y : ℝ}
    (hy : y ∉ Set.Icc (-1 : ℝ) 1) : superposedKernel c y = 0 := by
  simp [superposedKernel, mollifierKernel_eq_zero_of_notMem_Icc _ hy]

private lemma hasCompactSupport_superposedKernel (c : SeqL1) :
    HasCompactSupport (superposedKernel c) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun y hy ↦ ?_
  by_contra hnot
  exact hy (superposedKernel_eq_zero_of_notMem_Icc c hnot)

private lemma contDiff_superposedKernel (c : SeqL1) :
    ContDiff ℝ ∞ (superposedKernel c) := by
  refine contDiff_tsum_of_eventually (v := fun _ n ↦ ‖c n‖)
    (fun n ↦ contDiff_const.mul (contDiff_mollifierKernel n))
    (fun _ _ ↦ c.2.norm.summable_of_one) fun k _ ↦ ?_
  rw [Nat.cofinite_eq_atTop, eventually_atTop]
  refine ⟨k, fun n hn y ↦ ?_⟩
  have hnn : 0 ≤ |c n| * (derivWeight n)⁻¹ :=
    mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (derivWeight_pos n).le)
  have hsmul : (fun z : ℝ ↦ (c n / derivWeight n) * mollifierKernel n z) =
      (c n / derivWeight n) • mollifierKernel n := by ext z; simp
  rw [hsmul, iteratedFDeriv_const_smul_apply
    ((contDiff_mollifierKernel n).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (derivWeight_pos n), div_eq_mul_inv]
  calc |c n| * (derivWeight n)⁻¹ * ‖iteratedFDeriv ℝ k (mollifierKernel n) y‖
      ≤ |c n| * (derivWeight n)⁻¹ * derivWeight n :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_mollifierKernel_le n k hn y) hnn
    _ = ‖c n‖ := by
        rw [mul_assoc, inv_mul_cancel₀ (derivWeight_pos n).ne', mul_one, Real.norm_eq_abs]

private lemma superposedKernel_add (c₁ c₂ : SeqL1) (y : ℝ) :
    superposedKernel (c₁ + c₂) y = superposedKernel c₁ y + superposedKernel c₂ y := by
  have heq : (fun n : ℕ ↦ ((c₁ + c₂) n / derivWeight n) * mollifierKernel n y) =
      fun n : ℕ ↦ (c₁ n / derivWeight n) * mollifierKernel n y +
        (c₂ n / derivWeight n) * mollifierKernel n y := by
    ext n; simp [add_div, add_mul]
  rw [superposedKernel, heq,
    (summable_superposedKernel_term c₁ y).tsum_add (summable_superposedKernel_term c₂ y)]
  rfl

private lemma superposedKernel_smul (r : ℝ) (c : SeqL1) (y : ℝ) :
    superposedKernel (r • c) y = r * superposedKernel c y := by
  have heq : (fun n : ℕ ↦ ((r • c) n / derivWeight n) * mollifierKernel n y) =
      fun n : ℕ ↦ r * ((c n / derivWeight n) * mollifierKernel n y) := by
    ext n; simp [mul_div_assoc, mul_assoc]
  rw [superposedKernel, heq, tsum_mul_left]
  rfl

private lemma superposedKernel_single (n : ℕ) (y : ℝ) :
    superposedKernel (lp.single 1 n (derivWeight n)) y = mollifierKernel n y := by
  rw [superposedKernel, tsum_eq_single n]
  · simp [div_self (derivWeight_pos n).ne']
  · intro m hm
    simp [Pi.single_eq_of_ne hm]

private def superposedConv (g : ℝ → ℝ) (c : SeqL1) : ℝ → ℝ :=
  superposedKernel c ⋆[lsmul ℝ ℝ, volume] g

private lemma contDiff_superposedConv {g : ℝ → ℝ} (hg : Continuous g) (c : SeqL1) :
    ContDiff ℝ ∞ (superposedConv g c) :=
  (hasCompactSupport_superposedKernel c).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_superposedKernel c) hg.locallyIntegrable

private lemma superposedConv_eq_setIntegral_Icc (g : ℝ → ℝ) (c : SeqL1) (x : ℝ) :
    superposedConv g c x =
      ∫ y in Set.Icc (-1 : ℝ) 1, superposedKernel c y * g (x - y) := by
  change (∫ y : ℝ, superposedKernel c y * g (x - y)) = _
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  rw [superposedKernel_eq_zero_of_notMem_Icc c hy, zero_mul]

private lemma superposedConv_eq_intervalIntegral (g : ℝ → ℝ) (c : SeqL1) (x : ℝ) :
    superposedConv g c x =
      ∫ y in (-1 : ℝ)..1, superposedKernel c y * g (x - y) := by
  rw [superposedConv_eq_setIntegral_Icc, intervalIntegral.integral_of_le (by norm_num),
    integral_Icc_eq_integral_Ioc]

private lemma integrable_superposedKernel_mul_shift {g : ℝ → ℝ} (hg : Continuous g)
    (c : SeqL1) (x : ℝ) :
    Integrable (fun y : ℝ ↦ superposedKernel c y * g (x - y)) volume := by
  have hcont : Continuous (fun y : ℝ ↦ superposedKernel c y * g (x - y)) :=
    (contDiff_superposedKernel c).continuous.mul
      (hg.comp (continuous_const.sub continuous_id))
  exact hcont.integrable_of_hasCompactSupport
    ((hasCompactSupport_superposedKernel c).mul_right)

private def superposedConvEvalCLM {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) : SeqL1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun c := superposedConv g c x
      map_add' c₁ c₂ := by
        change (∫ y : ℝ, superposedKernel (c₁ + c₂) y * g (x - y)) =
          (∫ y : ℝ, superposedKernel c₁ y * g (x - y)) +
            ∫ y : ℝ, superposedKernel c₂ y * g (x - y)
        have heq : (fun y : ℝ ↦ superposedKernel (c₁ + c₂) y * g (x - y)) =
            fun y : ℝ ↦ superposedKernel c₁ y * g (x - y) +
              superposedKernel c₂ y * g (x - y) := by
          ext y; rw [superposedKernel_add, add_mul]
        rw [heq, integral_add (integrable_superposedKernel_mul_shift hg c₁ x)
          (integrable_superposedKernel_mul_shift hg c₂ x)]
      map_smul' r c := by
        change (∫ y : ℝ, superposedKernel (r • c) y * g (x - y)) =
          r • ∫ y : ℝ, superposedKernel c y * g (x - y)
        have heq : (fun y : ℝ ↦ superposedKernel (r • c) y * g (x - y)) =
            fun y : ℝ ↦ r * (superposedKernel c y * g (x - y)) := by
          ext y; rw [superposedKernel_smul, mul_assoc]
        rw [heq, integral_const_mul, smul_eq_mul] }
    (∫ y in Set.Icc (-1 : ℝ) 1, |g (x - y)|)
    fun c ↦ by
      have hg_int : IntegrableOn (fun y : ℝ ↦ |g (x - y)|) (Set.Icc (-1 : ℝ) 1) volume :=
        (hg.comp (continuous_const.sub continuous_id)).abs.integrableOn_Icc
      have hf_int : IntegrableOn
          (fun y : ℝ ↦ superposedKernel c y * g (x - y)) (Set.Icc (-1 : ℝ) 1) volume :=
        (integrable_superposedKernel_mul_shift hg c x).integrableOn
      rw [Real.norm_eq_abs]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [superposedConv_eq_setIntegral_Icc]
      calc |∫ y in Set.Icc (-1 : ℝ) 1, superposedKernel c y * g (x - y)|
          ≤ ∫ y in Set.Icc (-1 : ℝ) 1, |superposedKernel c y * g (x - y)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm fun y ↦ superposedKernel c y * g (x - y)
        _ ≤ ∫ y in Set.Icc (-1 : ℝ) 1, ‖c‖ * |g (x - y)| := by
            refine setIntegral_mono_on hf_int.abs (hg_int.const_mul ‖c‖)
              measurableSet_Icc fun y _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_superposedKernel_le_norm c y) (abs_nonneg _)
        _ = (∫ y in Set.Icc (-1 : ℝ) 1, |g (x - y)|) * ‖c‖ := by
            rw [integral_const_mul, mul_comm]

private lemma superposedConvEvalCLM_apply {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ)
    (c : SeqL1) : superposedConvEvalCLM hg x c = superposedConv g c x := rfl

private lemma superposedConv_single (g : ℝ → ℝ) (n : ℕ) :
    superposedConv g (lp.single 1 n (derivWeight n)) =
      mollifierKernel n ⋆[lsmul ℝ ℝ, volume] g := by
  have hk : superposedKernel (lp.single 1 n (derivWeight n)) = mollifierKernel n :=
    funext (superposedKernel_single n)
  rw [superposedConv, hk]

private lemma submodule_eq_univ_of_nonempty_interior {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) (hne : (interior (S : Set E)).Nonempty) :
    (S : Set E) = Set.univ := by
  obtain ⟨c₀, hc₀_int⟩ := hne
  have hc₀ : c₀ ∈ S := interior_subset hc₀_int
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc₀_int)
  refine Set.eq_univ_of_forall fun c ↦ ?_
  let δ : ℝ := r / (2 * (‖c‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  have hmem_ball : c₀ + δ • c ∈ Metric.ball c₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ_pos]
    have hlt : ‖c‖ < 2 * (‖c‖ + 1) := by linarith [norm_nonneg c]
    calc δ * ‖c‖ = r * (‖c‖ / (2 * (‖c‖ + 1))) := by ring
      _ < r * 1 := by
          gcongr
          exact (div_lt_one (by positivity)).mpr hlt
      _ = r := mul_one r
  have hsum : c₀ + δ • c ∈ S := hball hmem_ball
  have hsmul : δ • c ∈ S := by
    have hsub := S.sub_mem hsum hc₀
    rwa [add_sub_cancel_left] at hsub
  have hc_eq : δ⁻¹ • (δ • c) = c := inv_smul_smul₀ hδ_pos.ne' c
  exact hc_eq ▸ S.smul_mem δ⁻¹ hsmul

private lemma exists_nonpolynomial_superposedConv {g : ℝ → ℝ} (hg : Continuous g)
    (hnp : ∀ P : ℝ[X], ∃ t : ℝ, g t ≠ P.eval t) :
    ∃ c : SeqL1, ∀ P : ℝ[X], ∃ t : ℝ, superposedConv g c t ≠ P.eval t := by
  by_contra hall
  push Not at hall
  let nodes : ℕ → ℝ := fun j ↦ (j : ℝ)
  have hinj : ∀ m : ℕ, Set.InjOn nodes (Finset.range m) :=
    fun _ ↦ Nat.cast_injective.injOn
  let interpCLM (m : ℕ) (x : ℝ) : SeqL1 →L[ℝ] ℝ :=
    ∑ j ∈ Finset.range m,
      ((Lagrange.basis (Finset.range m) nodes j).eval x) • superposedConvEvalCLM hg (nodes j)
  have hinterp_apply (m : ℕ) (x : ℝ) (c : SeqL1) :
      interpCLM m x c =
        (Lagrange.interpolate (Finset.range m) nodes
          (fun j ↦ superposedConv g c (nodes j))).eval x := by
    simp only [interpCLM, sum_apply, smul_apply, superposedConvEvalCLM_apply, smul_eq_mul,
      Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let defectCLM (m : ℕ) (x : ℝ) : SeqL1 →L[ℝ] ℝ :=
    superposedConvEvalCLM hg x - interpCLM m x
  let E_sub (m : ℕ) : Submodule ℝ SeqL1 :=
    ⨅ x : ℝ, LinearMap.ker (defectCLM m x).toLinearMap
  have hmem_E (m : ℕ) (c : SeqL1) :
      c ∈ (E_sub m : Set SeqL1) ↔
        ∀ x : ℝ, superposedConv g c x =
          (Lagrange.interpolate (Finset.range m) nodes
            (fun j ↦ superposedConv g c (nodes j))).eval x := by
    simp only [E_sub, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, defectCLM, sub_apply, superposedConvEvalCLM_apply,
      hinterp_apply, sub_eq_zero]
  have hclosed (m : ℕ) : IsClosed (E_sub m : Set SeqL1) := by
    have heq : (E_sub m : Set SeqL1) = ⋂ x : ℝ, defectCLM m x ⁻¹' {(0 : ℝ)} := by
      ext c; simp [E_sub]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_singleton.preimage (defectCLM m x).continuous
  have hcover : (⋃ m : ℕ, (E_sub m : Set SeqL1)) = Set.univ := by
    refine Set.eq_univ_of_forall fun c ↦ ?_
    obtain ⟨P, hP⟩ := hall c
    refine Set.mem_iUnion.mpr ⟨P.natDegree + 1, (hmem_E (P.natDegree + 1) c).mpr fun x ↦ ?_⟩
    have hdeg : P.degree < ↑((Finset.range (P.natDegree + 1)).card) := by
      rw [Finset.card_range]
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self P.natDegree))
    have hP_eq : P = Lagrange.interpolate (Finset.range (P.natDegree + 1)) nodes
        (fun j ↦ superposedConv g c (nodes j)) :=
      Lagrange.eq_interpolate_of_eval_eq _ (hinj (P.natDegree + 1)) hdeg
        fun j _ ↦ (hP (nodes j)).symm
    rw [← hP_eq]
    exact hP x
  obtain ⟨m₀, hm₀_int⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have huniv : (E_sub m₀ : Set SeqL1) = Set.univ :=
    submodule_eq_univ_of_nonempty_interior (E_sub m₀) hm₀_int
  let P₀ : ℝ[X] :=
    Lagrange.interpolate (Finset.range m₀) nodes (fun j ↦ g (nodes j))
  obtain ⟨x₀, hx₀_ne⟩ := hnp P₀
  refine hx₀_ne ?_
  have hlim_lhs : Tendsto (fun n : ℕ ↦ superposedConv g (lp.single 1 n (derivWeight n)) x₀)
      atTop (𝓝 (g x₀)) := by
    simp_rw [superposedConv_single]
    exact tendsto_mollifierKernel_conv hg x₀
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ (Lagrange.interpolate (Finset.range m₀) nodes
        (fun j ↦ superposedConv g (lp.single 1 n (derivWeight n)) (nodes j))).eval x₀)
      atTop (𝓝 (P₀.eval x₀)) := by
    simp only [P₀, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]
    refine tendsto_finsetSum (Finset.range m₀) fun j _ ↦ ?_
    have hj : Tendsto (fun n : ℕ ↦ superposedConv g (lp.single 1 n (derivWeight n)) (nodes j))
        atTop (𝓝 (g (nodes j))) := by
      simp_rw [superposedConv_single]
      exact tendsto_mollifierKernel_conv hg (nodes j)
    exact hj.mul_const _
  have heq_seq : (fun n : ℕ ↦ superposedConv g (lp.single 1 n (derivWeight n)) x₀) =
      fun n : ℕ ↦ (Lagrange.interpolate (Finset.range m₀) nodes
        (fun j ↦ superposedConv g (lp.single 1 n (derivWeight n)) (nodes j))).eval x₀ := by
    ext n
    have hmem : lp.single 1 n (derivWeight n) ∈ (E_sub m₀ : Set SeqL1) := by
      rw [huniv]; trivial
    exact (hmem_E m₀ _).mp hmem x₀
  rw [heq_seq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma exists_riemann_sum_superposedConv {g : ℝ → ℝ} (hg : Continuous g) (c : SeqL1)
    {R η : ℝ} (hη : 0 < η) :
    ∃ (Q : ℕ) (_ : 0 < Q),
      ∀ u ∈ Set.Icc (-R) R,
        |superposedConv g c u -
          ∑ q ∈ Finset.range Q,
            ((2 / (Q : ℝ)) * superposedKernel c (gridKnot (-1) 1 Q q)) *
              g (u - gridKnot (-1) 1 Q q)| ≤ η := by
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ superposedKernel c p.2 * g (p.1 - p.2)
  have hΨ_cont : Continuous Ψ :=
    ((contDiff_superposedKernel c).continuous.comp continuous_snd).mul
      (hg.comp (continuous_fst.sub continuous_snd))
  have hU_cpt : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hΨ_uc : UniformContinuousOn Ψ (Set.Icc (-R) R ×ˢ Set.Icc (-1 : ℝ) 1) :=
    hU_cpt.uniformContinuousOn_of_continuous hΨ_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hΨ_uc (η / 2) (half_pos hη)
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (2 / δ)
  let Q : ℕ := Q₀ + 1
  have hQ_pos : 0 < Q := Nat.succ_pos Q₀
  have hstep_lt : 2 / (Q : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hQ_pos), mul_comm]
    have hlt : 2 / δ < (Q : ℝ) := hQ₀.trans (by exact_mod_cast Nat.lt_succ_self Q₀)
    exact (div_lt_iff₀ hδ_pos).mp hlt
  refine ⟨Q, hQ_pos, fun u hu ↦ ?_⟩
  let t : ℕ → ℝ := gridKnot (-1) 1 Q
  have ht0 : t 0 = -1 := gridKnot_zero (-1) 1 Q
  have htQ : t Q = 1 := gridKnot_self hQ_pos.ne'
  have ht_sub (q : ℕ) : t (q + 1) - t q = 2 / (Q : ℝ) := by
    have h := gridKnot_succ_sub (-1 : ℝ) 1 Q q
    norm_num at h
    exact h
  have ht_le (q : ℕ) : t q ≤ t (q + 1) := by
    have h := ht_sub q
    have hpos : 0 ≤ 2 / (Q : ℝ) := by positivity
    linarith
  have hint_seg (q : ℕ) (_ : q < Q) :
      IntervalIntegrable (fun y : ℝ ↦ Ψ (u, y)) volume (t q) (t (q + 1)) :=
    (hΨ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hsplit : superposedConv g c u =
      ∑ q ∈ Finset.range Q, ∫ y in t q..t (q + 1), Ψ (u, y) := by
    rw [superposedConv_eq_intervalIntegral, ← ht0, ← htQ]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_seg).symm
  have hconst (q : ℕ) :
      ((2 / (Q : ℝ)) * superposedKernel c (t q)) * g (u - t q) =
        ∫ _y in t q..t (q + 1), Ψ (u, t q) := by
    rw [intervalIntegral.integral_const, ht_sub, smul_eq_mul]
    ring
  have hdiff_eq :
      superposedConv g c u -
          ∑ q ∈ Finset.range Q, ((2 / (Q : ℝ)) * superposedKernel c (t q)) * g (u - t q) =
        ∑ q ∈ Finset.range Q,
          ((∫ y in t q..t (q + 1), Ψ (u, y)) - ∫ _y in t q..t (q + 1), Ψ (u, t q)) := by
    rw [hsplit, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hconst q]
  change |superposedConv g c u -
      ∑ q ∈ Finset.range Q, ((2 / (Q : ℝ)) * superposedKernel c (t q)) * g (u - t q)| ≤ η
  rw [hdiff_eq]
  calc |∑ q ∈ Finset.range Q,
          ((∫ y in t q..t (q + 1), Ψ (u, y)) - ∫ _y in t q..t (q + 1), Ψ (u, t q))|
      ≤ ∑ q ∈ Finset.range Q,
          |(∫ y in t q..t (q + 1), Ψ (u, y)) - ∫ _y in t q..t (q + 1), Ψ (u, t q)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Finset.range Q, (η / 2) * (2 / (Q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq_lt : q < Q := Finset.mem_range.mp hq
        rw [← intervalIntegral.integral_sub (hint_seg q hq_lt) intervalIntegrable_const,
          ← Real.norm_eq_abs]
        have hbnd : ‖∫ y in t q..t (q + 1), (Ψ (u, y) - Ψ (u, t q))‖ ≤
            (η / 2) * |t (q + 1) - t q| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
          rw [Set.uIoc_of_le (ht_le q)] at hy
          have htq_mem : t q ∈ Set.Icc (-1 : ℝ) 1 :=
            gridKnot_mem_Icc (by norm_num) hQ_pos hq_lt.le
          have htq1_mem : t (q + 1) ∈ Set.Icc (-1 : ℝ) 1 :=
            gridKnot_mem_Icc (by norm_num) hQ_pos (Nat.succ_le_of_lt hq_lt)
          have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 :=
            ⟨htq_mem.1.trans hy.1.le, hy.2.trans htq1_mem.2⟩
          have hdist : dist (u, y) (u, t q) < δ := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1),
              max_eq_right (sub_pos.mpr hy.1).le]
            exact (sub_le_sub_right hy.2 (t q)).trans_lt ((ht_sub q).trans_lt hstep_lt)
          have hlt := hδ (u, y) ⟨hu, hy_mem⟩ (u, t q) ⟨hu, htq_mem⟩ hdist
          rw [Real.dist_eq] at hlt
          rw [Real.norm_eq_abs]
          exact hlt.le
        rwa [ht_sub q, abs_of_pos (by positivity)] at hbnd
    _ = η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
        field_simp [hQ_ne]

end MollifierSuperposition

/-- **Leshno–Lin–Pinkus–Schocken sufficiency for continuous scalar activations**: every
continuous function `g : ℝ → ℝ` that does not coincide globally on `ℝ` with any polynomial
`P : ℝ[X]` is Tauber–Wiener (`PaperLib.Real.IsTauberWiener g`). -/
theorem isTauberWiener_of_continuous_not_polynomial {g : ℝ → ℝ} (hg : Continuous g)
    (hnp : ∀ P : ℝ[X], ∃ t : ℝ, g t ≠ P.eval t) : PaperLib.Real.IsTauberWiener g := by
  obtain ⟨c, hc_np⟩ := exists_nonpolynomial_superposedConv hg hnp
  have hh_tw : PaperLib.Real.IsTauberWiener (superposedConv g c) :=
    PaperLib.Real.isTauberWiener_of_contDiff_not_polynomial (contDiff_superposedConv hg c) hc_np
  rw [PaperLib.Real.isTauberWiener_def]
  intro a b hab f ε hε
  obtain ⟨N, _, α, lam, θ, happrox⟩ := hh_tw.exists_pos hab f (half_pos hε)
  let S : ℝ := 1 + ∑ i : Fin N, |α i|
  have hS_pos : 0 < S := by
    have hsum : 0 ≤ ∑ i : Fin N, |α i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    dsimp only [S]; linarith
  let η : ℝ := (ε / 2) / S
  have hη_pos : 0 < η := div_pos (half_pos hε) hS_pos
  let B_x : ℝ := max |a| |b|
  let R : ℝ := ∑ i : Fin N, (|lam i| * B_x + |θ i|)
  obtain ⟨Q, _, hQ_approx⟩ := exists_riemann_sum_superposedConv (R := R) hg c hη_pos
  let v : ℝ → ℝ := fun x ↦
    ∑ i : Fin N, α i * ∑ q ∈ Finset.range Q,
      ((2 / (Q : ℝ)) * superposedKernel c (gridKnot (-1) 1 Q q)) *
        g (lam i * x + (θ i - gridKnot (-1) 1 Q q))
  have hv_mem : v ∈ PaperLib.Real.ridgeSubmodule g := by
    have hv_eq : v = ∑ i : Fin N, α i • ∑ q ∈ Finset.range Q,
        ((2 / (Q : ℝ)) * superposedKernel c (gridKnot (-1) 1 Q q)) •
          (fun x : ℝ ↦ g (lam i * x + (θ i - gridKnot (-1) 1 Q q))) := by
      ext x; simp [v, Finset.sum_apply]
    rw [hv_eq, PaperLib.Real.ridgeSubmodule_def]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (α i) ?_
    refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨(lam i, θ i - gridKnot (-1) 1 Q q), rfl⟩
  obtain ⟨M, c', lam', θ', hv_rc⟩ :=
    PaperLib.Real.mem_ridgeSubmodule_iff_exists_ridgeComb.mp hv_mem
  refine ⟨M, c', lam', θ', fun x ↦ ?_⟩
  rw [← hv_rc]
  have hx_le : |(x : ℝ)| ≤ B_x := by
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans x.2.1),
      x.2.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have hu_mem (i : Fin N) : lam i * (x : ℝ) + θ i ∈ Set.Icc (-R) R := by
    rw [Set.mem_Icc, ← abs_le]
    have hterm : |lam i * (x : ℝ) + θ i| ≤ |lam i| * B_x + |θ i| := calc
      |lam i * (x : ℝ) + θ i| ≤ |lam i * (x : ℝ)| + |θ i| := abs_add_le _ _
      _ = |lam i| * |(x : ℝ)| + |θ i| := by rw [abs_mul]
      _ ≤ |lam i| * B_x + |θ i| := by gcongr
    exact hterm.trans
      (Finset.single_le_sum (f := fun j : Fin N ↦ |lam j| * B_x + |θ j|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i))
  have herr_sum :
      |(∑ i : Fin N, α i * superposedConv g c (lam i * (x : ℝ) + θ i)) - v (x : ℝ)| <
        ε / 2 := by
    have hdiff : (∑ i : Fin N, α i * superposedConv g c (lam i * (x : ℝ) + θ i)) - v (x : ℝ) =
        ∑ i : Fin N, α i * (superposedConv g c (lam i * (x : ℝ) + θ i) -
          ∑ q ∈ Finset.range Q,
            ((2 / (Q : ℝ)) * superposedKernel c (gridKnot (-1) 1 Q q)) *
              g ((lam i * (x : ℝ) + θ i) - gridKnot (-1) 1 Q q)) := by
      simp only [v, ← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring_nf
    rw [hdiff]
    calc |∑ i : Fin N, α i * (superposedConv g c (lam i * (x : ℝ) + θ i) -
            ∑ q ∈ Finset.range Q,
              ((2 / (Q : ℝ)) * superposedKernel c (gridKnot (-1) 1 Q q)) *
                g ((lam i * (x : ℝ) + θ i) - gridKnot (-1) 1 Q q))|
        ≤ ∑ i : Fin N, |α i| * |superposedConv g c (lam i * (x : ℝ) + θ i) -
            ∑ q ∈ Finset.range Q,
              ((2 / (Q : ℝ)) * superposedKernel c (gridKnot (-1) 1 Q q)) *
                g ((lam i * (x : ℝ) + θ i) - gridKnot (-1) 1 Q q)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ ∑ i : Fin N, |α i| * η :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hQ_approx _ (hu_mem i)) (abs_nonneg _)
      _ = (∑ i : Fin N, |α i|) * ((ε / 2) / S) := by rw [← Finset.sum_mul]
      _ < S * ((ε / 2) / S) := by
          have hlt : ∑ i : Fin N, |α i| < S := by dsimp only [S]; linarith
          exact mul_lt_mul_of_pos_right hlt hη_pos
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hS_pos.ne'
  have htri := abs_sub_le (f x)
    (∑ i : Fin N, α i * superposedConv g c (lam i * (x : ℝ) + θ i)) (v (x : ℝ))
  linarith [happrox x]

/-- **Leshno–Lin–Pinkus–Schocken theorem for continuous activations**: for a continuous function
`g : ℝ → ℝ`, `PaperLib.Real.IsTauberWiener g` holds if and only if `g` does not coincide on `ℝ`
with any polynomial `P : ℝ[X]`. -/
theorem isTauberWiener_iff_not_polynomial_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    PaperLib.Real.IsTauberWiener g ↔ ∀ P : ℝ[X], ∃ t : ℝ, g t ≠ P.eval t := by
  refine ⟨fun hTW P ↦ ?_, isTauberWiener_of_continuous_not_polynomial hg⟩
  by_contra hpoly
  push Not at hpoly
  have heq : g = fun t ↦ P.eval t := funext hpoly
  exact PaperLib.Polynomial.not_isTauberWiener_eval P (heq ▸ hTW)

/-- The rectified linear unit `Real.relu` does not coincide globally on `ℝ` with any polynomial
`P : ℝ[X]`. -/
theorem not_polynomial_relu : ∀ P : ℝ[X], ∃ t : ℝ, relu t ≠ P.eval t :=
  (isTauberWiener_iff_not_polynomial_of_continuous continuous_relu).mp
    PaperLib.Real.isTauberWiener_relu

end Real

/-! ### 2. Shallow Network and Single-Hidden-Layer `MLPSpec` Universal Approximation -/

namespace ShallowNetwork

/-- **Scalar shallow-network universal approximation for continuous non-polynomial activations**:
for any continuous non-polynomial activation `ψ : ℝ → ℝ`, compact set
`K ⊆ EuclideanSpace ℝ (Fin d)`, `f : EuclideanSpace ℝ (Fin d) → ℝ` continuous on `K`, and
`0 < ε`, there exists a positive-width shallow network `P : Params d M` (`0 < M`) such that
`|eval ψ P x - f x| < ε` for every `x ∈ K`. -/
theorem exists_eval_sub_lt_of_continuous_not_polynomial {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hnp : ∀ P : ℝ[X], ∃ t : ℝ, ψ t ≠ P.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M) (P : Params d M), ∀ x ∈ K, |eval ψ P x - f x| < ε := by
  obtain ⟨M, hM, c, θ, dirs, hpt, -, -⟩ :=
    (Real.isTauberWiener_of_continuous_not_polynomial hψ hnp)
      |>.exists_euclidean_ridge_approx_of_continuousOn hK hf hε
  refine ⟨M, hM, ⟨c, dirs, θ⟩, fun x hx ↦ ?_⟩
  rw [abs_sub_comm, eval_def]
  simpa only [ridgeAtom_def] using hpt x hx

/-- Canonical depth-`2` (single-hidden-layer) architecture specification
`TauCeti.Neuromanifold.MLPSpec ℝ 2` with input dimension `d_in`, hidden width `width`, output
dimension `d_out`, and hidden activation `ψ`. -/
@[expose] def singleHiddenLayerSpec (d_in width d_out : ℕ) (ψ : ℝ → ℝ) :
    TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
  ⟨![d_in, width, d_out], fun _ ↦ ψ⟩

/-- Definitional equation for `ShallowNetwork.singleHiddenLayerSpec`. -/
theorem singleHiddenLayerSpec_def (d_in width d_out : ℕ) (ψ : ℝ → ℝ) :
    singleHiddenLayerSpec d_in width d_out ψ = ⟨![d_in, width, d_out], fun _ ↦ ψ⟩ := rfl

@[simp, grind =]
theorem singleHiddenLayerSpec_width (d_in width d_out : ℕ) (ψ : ℝ → ℝ) :
    (singleHiddenLayerSpec d_in width d_out ψ).width = ![d_in, width, d_out] := rfl

@[simp, grind =]
theorem singleHiddenLayerSpec_activation (d_in width d_out : ℕ) (ψ : ℝ → ℝ) (j : Fin 1) :
    (singleHiddenLayerSpec d_in width d_out ψ).activation j = ψ := rfl

private lemma singleHiddenLayerSpec_realize_apply {d_in M d_out : ℕ} {ψ : ℝ → ℝ}
    (θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters) (x : Fin d_in → ℝ)
    (j : Fin d_out) :
    (singleHiddenLayerSpec d_in M d_out ψ).realize θ x j =
      ∑ k : Fin M, (θ 1).1 j k * ψ (∑ l : Fin d_in, (θ 0).1 k l * x l + (θ 0).2 k) +
        (θ 1).2 j := by
  have hact : (singleHiddenLayerSpec d_in M d_out ψ).layerActivation (0 : Fin 2) = ψ :=
    (singleHiddenLayerSpec d_in M d_out ψ).layerActivation_castSucc (0 : Fin 1)
  have hpref0 : (singleHiddenLayerSpec d_in M d_out ψ).evalPrefix θ x (0 : Fin 2).castSucc = x :=
    (singleHiddenLayerSpec d_in M d_out ψ).evalPrefix_zero θ x
  have hpref1 : (singleHiddenLayerSpec d_in M d_out ψ).evalPrefix θ x (Fin.last 1).castSucc =
      fun k : Fin M ↦ ψ (((θ 0).1 *ᵥ x) k + (θ 0).2 k) := by
    ext k
    have hs := congr_fun ((singleHiddenLayerSpec d_in M d_out ψ).evalPrefix_succ θ x 0) k
    exact hs.trans (by
      change (singleHiddenLayerSpec d_in M d_out ψ).layerActivation 0
        (((θ 0).1 *ᵥ (singleHiddenLayerSpec d_in M d_out ψ).evalPrefix θ x (0 : Fin 2).castSucc)
          k + (θ 0).2 k) = _
      rw [hact, hpref0])
  have hr := congr_fun ((singleHiddenLayerSpec d_in M d_out ψ).realize_succ θ x) j
  exact hr.trans (by
    change (((θ 1).1 *ᵥ (singleHiddenLayerSpec d_in M d_out ψ).evalPrefix θ x
      (Fin.last 1).castSucc) j + (θ 1).2 j) = _
    rw [hpref1]
    simp only [Matrix.mulVec, dotProduct]
    rfl)

private lemma continuous_singleHiddenLayerSpec_realize {d_in M d_out : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d_in) ↦
      (WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ (WithLp.ofLp x)) :
        EuclideanSpace ℝ (Fin d_out))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have heq : (fun x : EuclideanSpace ℝ (Fin d_in) ↦
      (singleHiddenLayerSpec d_in M d_out ψ).realize θ (WithLp.ofLp x) j) =
      fun x : EuclideanSpace ℝ (Fin d_in) ↦
        ∑ k : Fin M, (θ 1).1 j k *
          ψ (∑ l : Fin d_in, (θ 0).1 k l * x.ofLp l + (θ 0).2 k) + (θ 1).2 j :=
    funext fun x ↦ singleHiddenLayerSpec_realize_apply θ (WithLp.ofLp x) j
  rw [heq]
  refine (continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_).add
    continuous_const
  refine hψ.comp ((continuous_finsetSum Finset.univ fun l _ ↦ ?_).add continuous_const)
  exact continuous_const.mul ((continuous_apply l).comp (PiLp.continuous_ofLp 2 _))

/-- **Vector-valued single-hidden-layer MLP universal approximation**: for any continuous
non-polynomial scalar activation `ψ : ℝ → ℝ`, compact set `K ⊆ EuclideanSpace ℝ (Fin d_in)`,
continuous map `f : C(K, EuclideanSpace ℝ (Fin d_out))`, and tolerance `0 < ε`, there exist a
positive hidden width `0 < M` and parameters `θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters`
such that both every pointwise Euclidean error and the uniform `sSup` error on `K` are strictly
less than `ε`. -/
theorem exists_mlp_realize_sub_lt_of_continuous_not_polynomial {d_in d_out : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hnp : ∀ P : ℝ[X], ∃ t : ℝ, ψ t ≠ P.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K)
    (f : C(K, EuclideanSpace ℝ (Fin d_out))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M) (θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters),
      (∀ x : K,
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
            EuclideanSpace ℝ (Fin d_out)) - f x‖ < ε) ∧
      BddAbove (Set.range fun x : K ↦
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
            EuclideanSpace ℝ (Fin d_out)) - f x‖) ∧
      sSup (Set.range fun x : K ↦
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
            EuclideanSpace ℝ (Fin d_out)) - f x‖) < ε := by
  classical
  rcases Nat.eq_zero_or_pos d_out with rfl | hd_out
  · refine ⟨1, Nat.one_pos, 0,
      PaperLib.Real.forall_lt_and_sSup_range_lt_of_forall_lt_half hε fun x ↦ ?_⟩
    have hzero : (WithLp.toLp 2 ((singleHiddenLayerSpec d_in 1 0 ψ).realize 0
        (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
          EuclideanSpace ℝ (Fin 0)) - f x = 0 := by
      ext j; exact Fin.elim0 j
    rw [hzero, norm_zero]
    exact half_pos hε
  · let η : ℝ := (ε / 2) / ((d_out : ℝ) + 1)
    have hη_pos : 0 < η := div_pos (half_pos hε) (by positivity)
    have hcoord (j : Fin d_out) :
        ∃ (M_j : ℕ) (_ : 0 < M_j) (P_j : Params d_in M_j),
          ∀ x : K, |eval ψ P_j (x : EuclideanSpace ℝ (Fin d_in)) - (f x).ofLp j| < η := by
      let fj : C(K, ℝ) :=
        ⟨fun x : K ↦ (f x).ofLp j,
          (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp f.continuous)⟩
      obtain ⟨M_j, hM_j, c, θ_j, dirs, hpt, -, -⟩ :=
        (Real.isTauberWiener_of_continuous_not_polynomial hψ hnp)
          |>.exists_euclidean_ridge_approx hK fj hη_pos
      refine ⟨M_j, hM_j, ⟨c, dirs, θ_j⟩, fun x ↦ ?_⟩
      rw [abs_sub_comm, eval_def]
      simpa only [fj, ContinuousMap.coe_mk, ridgeAtom_def] using hpt x
    choose M_coord hM_coord P_coord hP_coord using hcoord
    let M_max : ℕ := Finset.univ.sup M_coord
    let j₀ : Fin d_out := ⟨0, hd_out⟩
    have hM_max_pos : 0 < M_max :=
      (hM_coord j₀).trans_le (Finset.le_sup (Finset.mem_univ j₀))
    let P_pad : (j : Fin d_out) → Params d_in M_max :=
      fun j ↦ (P_coord j).pad M_max
    let M : ℕ := d_out * M_max
    have hM_pos : 0 < M := Nat.mul_pos hd_out hM_max_pos
    let e : Fin d_out × Fin M_max ≃ Fin M := finProdFinEquiv
    let W₁ : Matrix (Fin M) (Fin d_in) ℝ :=
      Matrix.of fun k l ↦ ((P_pad (e.symm k).1).dirs (e.symm k).2).ofLp l
    let b₁ : Fin M → ℝ := fun k ↦ (P_pad (e.symm k).1).biases (e.symm k).2
    let W₂ : Matrix (Fin d_out) (Fin M) ℝ :=
      Matrix.of fun j k ↦ if (e.symm k).1 = j then (P_pad j).weights (e.symm k).2 else 0
    let θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters :=
      Fin.cons (W₁, b₁) (Fin.cons (W₂, 0) fun i ↦ Fin.elim0 i)
    refine ⟨M, hM_pos, θ,
      PaperLib.Real.forall_lt_and_sSup_range_lt_of_forall_lt_half hε fun x ↦ ?_⟩
    have hrealize_eq (j : Fin d_out) :
        (singleHiddenLayerSpec d_in M d_out ψ).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in))) j =
          eval ψ (P_coord j) (x : EuclideanSpace ℝ (Fin d_in)) := by
      rw [singleHiddenLayerSpec_realize_apply]
      change (∑ k : Fin M,
          W₂ j k * ψ (∑ l : Fin d_in, W₁ k l * x.1.ofLp l + b₁ k)) + 0 = _
      rw [add_zero, ← e.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, W₁, W₂, b₁, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · have heval_pad : eval ψ (P_pad j) (x : EuclideanSpace ℝ (Fin d_in)) =
            eval ψ (P_coord j) (x : EuclideanSpace ℝ (Fin d_in)) :=
          eval_pad ψ (P_coord j) (Finset.le_sup (Finset.mem_univ j)) _
        rw [← heval_pad, eval_def]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [↓reduceIte, ridgeAtom_def]
        congr 2
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      · intro j' _ hj'
        exact Finset.sum_eq_zero fun r _ ↦ by simp [hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [EuclideanSpace.norm_eq]
    have hsum_le :
        ∑ j : Fin d_out,
          ‖((WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
              (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
                EuclideanSpace ℝ (Fin d_out)) - f x).ofLp j‖ ^ 2 ≤
          (d_out : ℝ) * η ^ 2 := by
      calc ∑ j : Fin d_out,
            ‖((WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
                (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
                  EuclideanSpace ℝ (Fin d_out)) - f x).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin d_out, η ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hsub : ((WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
                (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
                  EuclideanSpace ℝ (Fin d_out)) - f x).ofLp j =
                (singleHiddenLayerSpec d_in M d_out ψ).realize θ
                  (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in))) j - (f x).ofLp j := rfl
            have herr : ‖((WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
                (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))) :
                  EuclideanSpace ℝ (Fin d_out)) - f x).ofLp j‖ ≤ η := by
              rw [hsub, Real.norm_eq_abs, hrealize_eq j]
              exact (hP_coord j x).le
            exact pow_le_pow_left₀ (norm_nonneg _) herr 2
        _ = (d_out : ℝ) * η ^ 2 := by simp
    have hsum_lt : (d_out : ℝ) * η ^ 2 < (ε / 2) ^ 2 := by
      have hd_lt : (d_out : ℝ) < ((d_out : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d_out]
      calc (d_out : ℝ) * η ^ 2
          < ((d_out : ℝ) + 1) ^ 2 * η ^ 2 :=
            mul_lt_mul_of_pos_right hd_lt (sq_pos_of_pos hη_pos)
        _ = (((d_out : ℝ) + 1) * η) ^ 2 := by ring
        _ = (ε / 2) ^ 2 := by
            have hne : (d_out : ℝ) + 1 ≠ 0 := by positivity
            exact congrArg (· ^ 2) (mul_div_cancel₀ (ε / 2) hne)
    exact (Real.sqrt_lt' (half_pos hε)).mpr (hsum_le.trans_lt hsum_lt)

/-- **Density of single-hidden-layer MLP realizations in `C(K, EuclideanSpace ℝ (Fin d_out))`**:
for every continuous non-polynomial activation `ψ : ℝ → ℝ` and compact domain
`K ⊆ EuclideanSpace ℝ (Fin d_in)`, the functions realized by
`ShallowNetwork.singleHiddenLayerSpec d_in M d_out ψ` across widths `M : ℕ` are uniformly dense
in `C(K, EuclideanSpace ℝ (Fin d_out))`. -/
theorem dense_mlp_realize_of_continuous_not_polynomial {d_in d_out : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hnp : ∀ P : ℝ[X], ∃ t : ℝ, ψ t ≠ P.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K) :
    Dense {g : C(K, EuclideanSpace ℝ (Fin d_out)) |
      ∃ (M : ℕ) (θ : (singleHiddenLayerSpec d_in M d_out ψ).Parameters),
        ∀ x : K, g x = WithLp.toLp 2
          ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
            (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in))))} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine Metric.dense_iff.mpr fun f ε hε ↦ ?_
  obtain ⟨M, _, θ, hpt, -, -⟩ :=
    exists_mlp_realize_sub_lt_of_continuous_not_polynomial hψ hnp hK f hε
  let g : C(K, EuclideanSpace ℝ (Fin d_out)) :=
    ⟨fun x : K ↦ WithLp.toLp 2 ((singleHiddenLayerSpec d_in M d_out ψ).realize θ
        (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in)))),
      (continuous_singleHiddenLayerSpec_realize hψ θ).comp continuous_subtype_val⟩
  refine ⟨g, ?_, ⟨M, θ, fun _ ↦ rfl⟩⟩
  rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hε]
  intro x
  rw [dist_eq_norm]
  exact hpt x

/-! ### 3. Polynomial Non-Density Sharpness and Concrete `Real.relu` Example -/

/-- **Polynomial activation sharpness obstruction**: for every polynomial `P : ℝ[X]`,
realizations of `singleHiddenLayerSpec 1 M 1 (fun t ↦ P.eval t)` are NOT dense in
`C(K, EuclideanSpace ℝ (Fin 1))` on the unit interval `Set.Icc (0 : ℝ) 1` embedded in
`EuclideanSpace ℝ (Fin 1)`. -/
theorem not_dense_mlp_realize_polynomial (P : ℝ[X]) :
    let K : Set (EuclideanSpace ℝ (Fin 1)) :=
      (fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' Set.Icc (0 : ℝ) 1
    ¬ Dense {g : C(K, EuclideanSpace ℝ (Fin 1)) |
      ∃ (M : ℕ) (θ : (singleHiddenLayerSpec 1 M 1 (fun t ↦ P.eval t)).Parameters),
        ∀ x : K, g x = WithLp.toLp 2
          ((singleHiddenLayerSpec 1 M 1 (fun t ↦ P.eval t)).realize θ
            (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 1))))} := by
  intro K hdense
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t]
  have hemb_cont : Continuous emb :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i; exact continuous_id)
  have hK_cpt : IsCompact K := isCompact_Icc.image hemb_cont
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let n : ℕ := P.natDegree
  let f₀ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    (Polynomial.X ^ (n + 1)).toContinuousMapOn (Set.Icc (0 : ℝ) 1)
  let ε₀ : ℝ := Polynomial.bestUniformError 0 1 n f₀
  have hε₀_ne : ε₀ ≠ 0 := by
    intro h0
    obtain ⟨p, hp, hpf⟩ := Polynomial.bestUniformError_eq_zero_iff.mp h0
    have hinf : Set.Infinite {t : ℝ | p.eval t = (Polynomial.X ^ (n + 1) : ℝ[X]).eval t} := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹)
        (fun j k hjk ↦ by exact_mod_cast add_right_cancel (inv_inj.mp hjk)) fun k ↦ ?_
      have hk_mem : ((k : ℝ) + 1)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
      simpa [f₀] using DFunLike.congr_fun hpf ⟨((k : ℝ) + 1)⁻¹, hk_mem⟩
    have hp_eq : p = Polynomial.X ^ (n + 1) := Polynomial.eq_of_infinite_eval_eq p _ hinf
    rw [hp_eq] at hp
    have hdeg := Polynomial.mem_degreeLE.mp hp
    rw [Polynomial.degree_X_pow (R := ℝ) (n + 1)] at hdeg
    norm_cast at hdeg; omega
  have hε₀_pos : 0 < ε₀ :=
    lt_of_le_of_ne (Polynomial.bestUniformError_nonneg 0 1 n f₀) hε₀_ne.symm
  let i₀ : Fin 1 := 0
  let F : C(K, EuclideanSpace ℝ (Fin 1)) :=
    ⟨fun x : K ↦ emb ((x.1.ofLp i₀) ^ (n + 1)),
      hemb_cont.comp (((continuous_apply i₀).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).pow (n + 1))⟩
  obtain ⟨g, hg_ball, M, θ, hg_eq⟩ := Metric.dense_iff.mp hdense F ε₀ hε₀_pos
  rw [Metric.mem_ball] at hg_ball
  let outIdx : Fin ((singleHiddenLayerSpec 1 M 1 (fun t ↦ P.eval t)).width (Fin.succ 1)) :=
    ⟨0, Nat.one_pos⟩
  let inIdx : Fin ((singleHiddenLayerSpec 1 M 1 (fun t ↦ P.eval t)).width (Fin.castSucc 0)) :=
    ⟨0, Nat.one_pos⟩
  let c_vec : Fin M → ℝ := fun k ↦ (θ 1).1 outIdx k
  let l_vec : Fin M → ℝ := fun k ↦ (θ 0).1 k inIdx
  let b_vec : Fin M → ℝ := fun k ↦ (θ 0).2 k
  obtain ⟨Q₀, hQ₀_deg, hQ₀_eval⟩ :=
    PaperLib.Polynomial.exists_degreeLE_of_mem_ridgeSubmodule P
      (PaperLib.Real.ridgeComb_mem_ridgeSubmodule (fun t ↦ P.eval t) c_vec l_vec b_vec)
  let Q : ℝ[X] := Q₀ + Polynomial.C ((θ 1).2 outIdx)
  have hQ_deg : Q ∈ Polynomial.degreeLE ℝ n :=
    Submodule.add_mem _ hQ₀_deg
      (Polynomial.mem_degreeLE.mpr
        (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))))
  have hnorm_lt : ‖f₀ - Q.toContinuousMapOn (Set.Icc (0 : ℝ) 1)‖ < ε₀ := by
    refine (ContinuousMap.norm_lt_iff _ hε₀_pos).mpr fun t ↦ ?_
    let xt : K := ⟨emb t.1, ⟨t.1, t.2, rfl⟩⟩
    have hdist_xt : dist (g xt) (F xt) < ε₀ :=
      (ContinuousMap.dist_lt_iff hε₀_pos).mp hg_ball xt
    have hreal : (singleHiddenLayerSpec 1 M 1 (fun s ↦ P.eval s)).realize θ
        (WithLp.ofLp (xt : EuclideanSpace ℝ (Fin 1))) i₀ = Q.eval t.1 := by
      have hr := singleHiddenLayerSpec_realize_apply θ
        (WithLp.ofLp (xt : EuclideanSpace ℝ (Fin 1))) i₀
      have hsum : (∑ k : Fin M, (θ 1).1 i₀ k *
          P.eval ((∑ l : Fin 1, (θ 0).1 k l * xt.1.ofLp l) + (θ 0).2 k)) =
          PaperLib.Real.ridgeComb (fun s ↦ P.eval s) c_vec l_vec b_vec t.1 := by
        simp [c_vec, l_vec, b_vec, xt, emb, i₀, outIdx, inIdx]
      have hbias : (θ 1).2 i₀ = (θ 1).2 outIdx := rfl
      have hQ_ev : Q.eval t.1 = Q₀.eval t.1 + (θ 1).2 outIdx := by simp [Q]
      exact hr.trans ((congrArg₂ (· + ·) (hsum.trans (hQ₀_eval t.1)) hbias).trans hQ_ev.symm)
    have hcoord_eq : |(f₀ - Q.toContinuousMapOn (Set.Icc (0 : ℝ) 1)) t| =
        ‖g xt - F xt‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have hsub : (g xt - F xt).ofLp i₀ = (g xt).ofLp i₀ - (F xt).ofLp i₀ := rfl
      have hg_val : (g xt).ofLp i₀ = Q.eval t.1 := by
        rw [hg_eq xt]; exact hreal
      have hF_val : (F xt).ofLp i₀ = t.1 ^ (n + 1) := by simp [F, xt, emb, i₀]
      have h0 : (g xt - F xt).ofLp i₀ = Q.eval t.1 - t.1 ^ (n + 1) := by
        rw [hsub, hg_val, hF_val]
      change _ = Real.sqrt (‖(g xt - F xt).ofLp i₀‖ ^ 2)
      rw [h0, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_sub_comm]
      simp [f₀]
    rw [Real.norm_eq_abs, hcoord_eq, ← dist_eq_norm]
    exact hdist_xt
  exact not_lt_of_ge (Polynomial.bestUniformError_le_of_mem_degreeLE f₀ hQ_deg) hnorm_lt

/-- **2D vector-valued `Real.relu` universal approximation example**: on the closed unit ball
`Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`, single-hidden-layer `Real.relu` MLPs
`singleHiddenLayerSpec 2 M 2 Real.relu` approximate the continuous target
`x ↦ (x₀ * x₁, exp x₀)` uniformly in Euclidean `sSup` norm within `1 / 10`. -/
theorem exists_relu_mlp_realize_fin2 :
    let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let target : C(B₂, EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun x : B₂ ↦ WithLp.toLp 2 ![x.1.ofLp 0 * x.1.ofLp 1, Real.exp (x.1.ofLp 0)], by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        have hc0 : Continuous (fun x : B₂ ↦ x.1.ofLp 0) :=
          (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
        have hc1 : Continuous (fun x : B₂ ↦ x.1.ofLp 1) :=
          (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
        fin_cases i
        · exact hc0.mul hc1
        · exact Real.continuous_exp.comp hc0⟩
    ∃ (M : ℕ) (_ : 0 < M) (θ : (singleHiddenLayerSpec 2 M 2 Real.relu).Parameters),
      (∀ x : B₂,
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec 2 M 2 Real.relu).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 2)))) :
            EuclideanSpace ℝ (Fin 2)) - target x‖ < 1 / 10) ∧
      BddAbove (Set.range fun x : B₂ ↦
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec 2 M 2 Real.relu).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 2)))) :
            EuclideanSpace ℝ (Fin 2)) - target x‖) ∧
      sSup (Set.range fun x : B₂ ↦
        ‖(WithLp.toLp 2 ((singleHiddenLayerSpec 2 M 2 Real.relu).realize θ
          (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 2)))) :
            EuclideanSpace ℝ (Fin 2)) - target x‖) < 1 / 10 := by
  intro B₂ target
  exact exists_mlp_realize_sub_lt_of_continuous_not_polynomial Real.continuous_relu
    Real.not_polynomial_relu (isCompact_closedBall 0 1) target (by norm_num)

end ShallowNetwork
