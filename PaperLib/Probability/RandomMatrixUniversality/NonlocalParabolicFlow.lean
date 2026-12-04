module

public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Discrete Nonlocal Parabolic Contraction, Regularized Log-Gas Convexity, and Entropy Relaxation

Analytic building blocks for local ergodicity of Dyson Brownian motion and localized
$\beta$-ensembles: discrete nonlocal parabolic operators and $L^{2m}$/$L^\infty$/propagator
contraction with inhomogeneous Duhamel bounds; the $C^2$ regularized logarithm $\log_\varepsilon$
and its global concavity; exact directional Hessians and convexity bounds for Gaussian and
localized $\beta$-ensemble Hamiltonians on `ProbabilityTheory.dysonWeylChamber`; and real-valued
Pinsker observable bounds (via `TauCeti`) with Bakry--Émery exponential entropy relaxation.

## Main declarations

* `nonlocalParabolicOp`, `sum_pow_le_initial_of_hasDerivAt_nonlocalParabolic`,
  `sup_norm_le_of_hasDerivAt_nonlocalParabolic_inhom`,
  `propagator_row_l1_le_one_of_hasDerivAt_nonlocalParabolic`: discrete nonlocal parabolic operators,
  $L^{2m}$/$L^\infty$ contraction, and Duhamel/propagator bounds.
* `regLog`, `regLogDeriv`, `regLogDeriv2`, `concaveOn_regLog`: $C^2$ regularized logarithm and
  global concavity.
* `gaussianBetaHamiltonian`, `gaussianBetaHessianQuad`, `externalLogGasPotential`,
  `localizedBetaHamiltonian`, `localizedBetaHessianQuad`, `localizedBetaHessianQuad_ge`:
  directional Hessians and convexity lower bounds for $\beta$-ensemble Hamiltonians.
* `tvDist_le_sqrt_two_klDiv`, `abs_integral_sub_one_le_of_klDiv`,
  `bakryEmery_exp_decay_of_lsi`: Pinsker observable bounds and Bakry--Émery entropy decay.
-/

public section

noncomputable section

open Filter Set MeasureTheory InformationTheory
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Discrete nonlocal parabolic operator and energy dissipation -/

section NonlocalParabolicOp

variable {ι : Type*} [Fintype ι]

/-- Discrete nonlocal parabolic operator `(\mathscr{B} v)_i = ∑_j B_{ij}(v_i - v_j) + W_i v_i`. -/
def nonlocalParabolicOp (B : ι → ι → ℝ) (W : ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, B i j * (v i - v j) + W i * v i

/-- Definitional unfolding of `nonlocalParabolicOp`. -/
theorem nonlocalParabolicOp_def (B : ι → ι → ℝ) (W : ι → ℝ) (v : ι → ℝ) (i : ι) :
    nonlocalParabolicOp B W v i = ∑ j : ι, B i j * (v i - v j) + W i * v i := (rfl)

@[simp, grind =]
theorem nonlocalParabolicOp_zero (B : ι → ι → ℝ) (W : ι → ℝ) (i : ι) :
    nonlocalParabolicOp B W 0 i = 0 := by simp [nonlocalParabolicOp_def]

@[simp, grind =]
theorem nonlocalParabolicOp_const (B : ι → ι → ℝ) (W : ι → ℝ) (c : ℝ) (i : ι) :
    nonlocalParabolicOp B W (Function.const ι c) i = W i * c := by simp [nonlocalParabolicOp_def]

@[simp, grind =]
theorem nonlocalParabolicOp_neg (B : ι → ι → ℝ) (W : ι → ℝ) (v : ι → ℝ) (i : ι) :
    nonlocalParabolicOp B W (-v) i = -nonlocalParabolicOp B W v i := by
  simp only [nonlocalParabolicOp_def, Pi.neg_apply, neg_add, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)

@[simp, grind =]
theorem nonlocalParabolicOp_add (B : ι → ι → ℝ) (W : ι → ℝ) (u v : ι → ℝ) (i : ι) :
    nonlocalParabolicOp B W (u + v) i =
      nonlocalParabolicOp B W u i + nonlocalParabolicOp B W v i := by
  simp only [nonlocalParabolicOp_def, Pi.add_apply]
  have h : (∑ j : ι, B i j * (u i + v i - (u j + v j))) =
      (∑ j : ι, B i j * (u i - u j)) + ∑ j : ι, B i j * (v i - v j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]; ring

@[simp, grind =]
theorem nonlocalParabolicOp_sub (B : ι → ι → ℝ) (W : ι → ℝ) (u v : ι → ℝ) (i : ι) :
    nonlocalParabolicOp B W (u - v) i =
      nonlocalParabolicOp B W u i - nonlocalParabolicOp B W v i := by
  rw [sub_eq_add_neg, nonlocalParabolicOp_add, nonlocalParabolicOp_neg, sub_eq_add_neg]

@[simp, grind =]
theorem nonlocalParabolicOp_smul (B : ι → ι → ℝ) (W : ι → ℝ) (c : ℝ) (v : ι → ℝ) (i : ι) :
    nonlocalParabolicOp B W (c • v) i = c * nonlocalParabolicOp B W v i := by
  simp only [nonlocalParabolicOp_def, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)

/-- **Symmetry quadratic-form identity**: when `B i j = B j i`,
`∑_i u_i (\mathscr{B} v)_i = (1 / 2) ∑_{i, j} B_{ij} (u_i - u_j) (v_i - v_j) + ∑_i W_i u_i v_i`. -/
theorem sum_mul_nonlocalParabolicOp_of_symm {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i)
    (W u v : ι → ℝ) :
    (∑ i : ι, u i * nonlocalParabolicOp B W v i) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, B i j * (u i - u j) * (v i - v j) +
        ∑ i : ι, W i * u i * v i := by
  have hsplit : (∑ i : ι, u i * nonlocalParabolicOp B W v i) =
      (∑ i : ι, ∑ j : ι, B i j * u i * (v i - v j)) + ∑ i : ι, W i * u i * v i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nonlocalParabolicOp_def, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
  have hcomm : (∑ i : ι, ∑ j : ι, B i j * u i * (v i - v j)) =
      ∑ i : ι, ∑ j : ι, B i j * u j * (v j - v i) := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hB j i]
  have hsymm : 2 * (∑ i : ι, ∑ j : ι, B i j * u i * (v i - v j)) =
      ∑ i : ι, ∑ j : ι, B i j * (u i - u j) * (v i - v j) := by
    rw [two_mul]; conv_lhs => arg 2; rw [hcomm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]; linarith

/-- Symmetry of the bilinear pairing `⟨u, \mathscr{B} v⟩ = ⟨v, \mathscr{B} u⟩` for symmetric
`B`. -/
theorem sum_mul_nonlocalParabolicOp_comm {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i)
    (W u v : ι → ℝ) :
    (∑ i : ι, u i * nonlocalParabolicOp B W v i) =
      ∑ i : ι, v i * nonlocalParabolicOp B W u i := by
  rw [sum_mul_nonlocalParabolicOp_of_symm hB, sum_mul_nonlocalParabolicOp_of_symm hB]
  exact congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring)) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Even-power energy dissipation**: for symmetric nonnegative `B`, nonnegative `W`, and `m ≥ 1`,
`0 ≤ ∑_i v_i^{2m - 1} (\mathscr{B} v)_i`. -/
theorem sum_pow_mul_nonlocalParabolicOp_nonneg {B : ι → ι → ℝ} {W : ι → ℝ}
    (hB_symm : ∀ i j, B i j = B j i) (hB_nonneg : ∀ i j, 0 ≤ B i j)
    (hW_nonneg : ∀ i, 0 ≤ W i) (v : ι → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ ∑ i : ι, v i ^ (2 * m - 1) * nonlocalParabolicOp B W v i := by
  rw [sum_mul_nonlocalParabolicOp_of_symm hB_symm]
  have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
  have hmono : Monotone fun x : ℝ ↦ x ^ (2 * m - 1) := hodd.strictMono_pow.monotone
  have h1 : 0 ≤ ∑ i : ι, ∑ j : ι,
      B i j * (v i ^ (2 * m - 1) - v j ^ (2 * m - 1)) * (v i - v j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      rw [mul_assoc]; refine mul_nonneg (hB_nonneg i j) ?_
      rcases le_total (v j) (v i) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr (hmono hle)) (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hle)) (sub_nonpos.mpr hle)
  have h2 : 0 ≤ ∑ i : ι, W i * v i ^ (2 * m - 1) * v i := Finset.sum_nonneg fun i _ ↦ by
    rw [mul_assoc, ← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
    exact mul_nonneg (hW_nonneg i) ((even_two_mul m).pow_nonneg (v i))
  linarith

end NonlocalParabolicOp

/-! ### Homogeneous $L^{2m}$/$L^\infty$ contraction, propagator bounds, and Duhamel estimate -/

section ParabolicContraction

variable {ι : Type*} [Fintype ι]

private lemma continuousOn_sup'_fintype [Nonempty ι] {D : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i : ι, ContinuousOn (f i) D) :
    ContinuousOn (fun s ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ f i s) D := by
  classical
  suffices ∀ (S : Finset ι) (hS : S.Nonempty),
      ContinuousOn (fun s ↦ S.sup' hS fun i ↦ f i s) D from this Finset.univ Finset.univ_nonempty
  intro S hS; induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert i S hi ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simpa using hf i
    · rw [show (fun s ↦ (insert i S).sup' (Finset.insert_nonempty i S) fun j ↦ f j s) =
          fun s ↦ (f i s) ⊔ (S.sup' hSne fun j ↦ f j s) from
          funext fun s ↦ Finset.sup'_insert hSne fun j ↦ f j s]
      exact ContinuousOn.sup (hf i) (ih hSne)

/-- **Homogeneous $L^{2m}$ contraction**: any solution `u` to `u'(s) = -\mathscr{B}(s) u(s)` on
`[t₀, t₁]` with symmetric nonnegative `B` and nonnegative `W` satisfies
`∑_i u_i(t)^{2m} ≤ ∑_i u_i(t₀)^{2m}` for all `m ≥ 1` and `t ∈ [t₀, t₁]`. -/
theorem sum_pow_le_initial_of_hasDerivAt_nonlocalParabolic {B : ℝ → ι → ι → ℝ} {W u : ℝ → ι → ℝ}
    {t₀ t₁ : ℝ} (hB_symm : ∀ s ∈ Set.Icc t₀ t₁, ∀ i j, B s i j = B s j i)
    (hB_nonneg : ∀ s ∈ Set.Icc t₀ t₁, ∀ i j, 0 ≤ B s i j)
    (hW_nonneg : ∀ s ∈ Set.Icc t₀ t₁, ∀ i, 0 ≤ W s i)
    (hu : ∀ s ∈ Set.Icc t₀ t₁, ∀ i : ι,
      HasDerivAt (fun r ↦ u r i) (-nonlocalParabolicOp (B s) (W s) (u s) i) s)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    (∑ i : ι, u t i ^ (2 * m)) ≤ ∑ i : ι, u t₀ i ^ (2 * m) := by
  let E : ℝ → ℝ := fun s ↦ ∑ i : ι, u s i ^ (2 * m)
  have hE_d (s : ℝ) (hs : s ∈ Set.Icc t₀ t₁) : HasDerivAt E (-(2 * (m : ℝ)) *
      ∑ i : ι, u s i ^ (2 * m - 1) * nonlocalParabolicOp (B s) (W s) (u s) i) s := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hasDerivAt_pow (2 * m) (u s i)).comp s (hu s hs i)).congr_deriv ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  refine (antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
    (fun s hs ↦ (hE_d s hs).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]
        exact fun s hs ↦ (hE_d s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro s hs
        have hs' := Ioo_subset_Icc_self hs; rw [(hE_d s hs').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
          (sum_pow_mul_nonlocalParabolicOp_nonneg (hB_symm s hs') (hB_nonneg s hs')
            (hW_nonneg s hs') (u s) hm))) ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

private lemma upper_bound_of_hasDerivAt_nonlocalParabolic_inhom [Nonempty ι]
    {B : ℝ → ι → ι → ℝ} {W F w : ℝ → ι → ℝ} {t₀ t₁ t : ℝ}
    (hB_nonneg : ∀ s ∈ Set.Icc t₀ t₁, ∀ i j, 0 ≤ B s i j)
    (hW_nonneg : ∀ s ∈ Set.Icc t₀ t₁, ∀ i, 0 ≤ W s i)
    (hF_cont : ∀ i : ι, ContinuousOn (fun s ↦ F s i) (Set.Icc t₀ t₁))
    (hw : ∀ s ∈ Set.Icc t₀ t₁, ∀ i : ι,
      HasDerivAt (fun r ↦ w r i) (-nonlocalParabolicOp (B s) (W s) (w s) i + F s i) s)
    (ht : t ∈ Set.Icc t₀ t₁) (i : ι) :
    w t i ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |w t₀ j|) +
      ∫ s in t₀..t, (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |F s j|) := by
  set M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |w t₀ j|
  set g : ℝ → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |F s j|
  set G : ℝ → ℝ := fun s ↦ ∫ r in t₀..s, g r
  have hg_cont : ContinuousOn g (Set.Icc t₀ t) :=
    (continuousOn_sup'_fintype fun j ↦ (hF_cont j).abs).mono (Icc_subset_Icc_right ht.2)
  have hG_cont : ContinuousOn G (Set.Icc t₀ t) := by
    rw [← uIcc_of_le ht.1]
    exact intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [uIcc_of_le ht.1]; exact hg_cont.integrableOn_Icc)
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hg_nn (s : ℝ) : 0 ≤ g s :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |F s j|) (Finset.mem_univ j₀))
  have hM₀_nn : 0 ≤ M₀ :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |w t₀ j|) (Finset.mem_univ j₀))
  have hstep (ε : ℝ) (hε : 0 < ε) : w t i ≤ M₀ + G t + ε * (t - t₀ + 1) := by
    let h : ℝ → ι → ℝ := fun s j ↦ w s j - (M₀ + G s + ε * (s - t₀ + 1))
    let M : ℝ → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ h s j
    have hM_cont : ContinuousOn M (Set.Icc t₀ t) := continuousOn_sup'_fintype fun j ↦
      ContinuousOn.sub (fun s (hs : s ∈ Set.Icc t₀ t) ↦
        (hw s ⟨hs.1, hs.2.trans ht.2⟩ j).continuousAt.continuousWithinAt)
        ((continuousOn_const.add hG_cont).add (continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).add continuousOn_const)))
    obtain ⟨s, hs, hs_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) hM_cont
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ h s j)
    have hsk_le : h s k ≤ 0 := by
      by_contra hle; have hlt : 0 < h s k := lt_of_not_ge hle
      have hs_gt : t₀ < s := by
        rcases hs.1.eq_or_lt with rfl | hgt
        · have hw0 : w t₀ k ≤ M₀ :=
            (le_abs_self _).trans (Finset.le_sup' (fun j ↦ |w t₀ j|) (Finset.mem_univ k))
          have hG0 : G t₀ = 0 := intervalIntegral.integral_same
          dsimp only [h] at hlt; linarith
        · exact hgt
      have hIcc_mem : Set.Icc t₀ t ∈ 𝓝[≤] s :=
        Filter.mem_of_superset (Ioc_mem_nhdsLE hs_gt) fun r hr ↦ ⟨hr.1.le, hr.2.trans hs.2⟩
      have hG_d : HasDerivWithinAt G (g s) (Set.Iio s) s :=
        (intervalIntegral.integral_hasDerivWithinAt_right
          ((hg_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
          ⟨Set.Icc t₀ t, hIcc_mem, hg_cont.aestronglyMeasurable measurableSet_Icc⟩
          ((hg_cont s hs).mono_of_mem_nhdsWithin hIcc_mem)).mono Iio_subset_Iic_self
      have hlin : HasDerivWithinAt (fun r ↦ M₀ + G r + ε * (r - t₀ + 1)) (g s + ε)
          (Set.Iio s) s :=
        ((hG_d.const_add M₀).add ((((hasDerivAt_id' s).sub_const t₀).add_const 1).const_mul
          ε).hasDerivWithinAt).congr_deriv (by ring)
      have hd_nn : 0 ≤ -nonlocalParabolicOp (B s) (W s) (w s) k + F s k - (g s + ε) := by
        have hh_d := (hw s ⟨hs.1, hs.2.trans ht.2⟩ k).hasDerivWithinAt.sub hlin
        refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hh_d) ?_
        filter_upwards [Ico_mem_nhdsLT hs_gt] with r hr
        have hhr : h r k ≤ h s k := (Finset.le_sup' (fun j ↦ h r j) (Finset.mem_univ k)).trans
          ((hs_max ⟨hr.1, hr.2.le.trans hs.2⟩).trans_eq hk)
        rw [slope_def_field]
        exact div_nonneg_of_nonpos (sub_nonpos.mpr hhr) (sub_nonpos.mpr hr.2.le)
      have hwsk_pos : 0 < w s k := by
        dsimp only [h] at hlt
        linarith [intervalIntegral.integral_nonneg (μ := volume) hs.1 fun r _ ↦ hg_nn r,
          mul_pos hε (by linarith [hs.1] : 0 < s - t₀ + 1)]
      have hop_nn : 0 ≤ nonlocalParabolicOp (B s) (W s) (w s) k := by
        rw [nonlocalParabolicOp_def]
        refine add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (hB_nonneg s ⟨hs.1, hs.2.trans ht.2⟩ k j) (sub_nonneg.mpr ?_))
          (mul_nonneg (hW_nonneg s ⟨hs.1, hs.2.trans ht.2⟩ k) hwsk_pos.le)
        have hj := (Finset.le_sup' (fun l ↦ h s l) (Finset.mem_univ j)).trans_eq hk
        dsimp only [h] at hj; linarith
      linarith [(le_abs_self (F s k)).trans
        (Finset.le_sup' (fun j ↦ |F s j|) (Finset.mem_univ k))]
    have hti := (Finset.le_sup' (fun j ↦ h t j) (Finset.mem_univ i)).trans
      ((hs_max ⟨ht.1, le_rfl⟩).trans (hk.trans_le hsk_le))
    dsimp only [h] at hti; linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hden : 0 < t - t₀ + 1 := by linarith [ht.1]
  simpa only [div_mul_cancel₀ _ hden.ne'] using hstep (δ / (t - t₀ + 1)) (div_pos hδ hden)

/-- **Inhomogeneous Duhamel $L^\infty$ estimate**: if `w` solves
`w'(s) = -\mathscr{B}(s) w(s) + F(s)` on `[t₀, t₁]` with nonnegative `B`, nonnegative `W`, and
continuous `F`, then `|w_i(t)| ≤ max_j |w_j(t₀)| + ∫_{t₀}^t max_j |F_j(s)| ds`. -/
theorem sup_norm_le_of_hasDerivAt_nonlocalParabolic_inhom [Nonempty ι]
    {B : ℝ → ι → ι → ℝ} {W F w : ℝ → ι → ℝ} {t₀ t₁ : ℝ}
    (hB_nonneg : ∀ s ∈ Set.Icc t₀ t₁, ∀ i j, 0 ≤ B s i j)
    (hW_nonneg : ∀ s ∈ Set.Icc t₀ t₁, ∀ i, 0 ≤ W s i)
    (hF_cont : ∀ i : ι, ContinuousOn (fun s ↦ F s i) (Set.Icc t₀ t₁))
    (hw : ∀ s ∈ Set.Icc t₀ t₁, ∀ i : ι,
      HasDerivAt (fun r ↦ w r i) (-nonlocalParabolicOp (B s) (W s) (w s) i + F s i) s)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) (i : ι) :
    |w t i| ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |w t₀ j|) +
      ∫ s in t₀..t, (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |F s j|) := by
  refine abs_le.mpr ⟨?_,
    upper_bound_of_hasDerivAt_nonlocalParabolic_inhom hB_nonneg hW_nonneg hF_cont hw ht i⟩
  have hneg := upper_bound_of_hasDerivAt_nonlocalParabolic_inhom hB_nonneg hW_nonneg
    (F := fun s j ↦ -F s j) (w := fun s j ↦ -w s j) (fun j ↦ (hF_cont j).neg)
    (fun s hs j ↦ ((hw s hs j).neg).congr_deriv (by
      rw [show (fun k ↦ -w s k) = -w s from rfl, nonlocalParabolicOp_neg]; ring)) ht i
  simp only [abs_neg] at hneg; linarith

/-- **Homogeneous $L^\infty$ contraction**: any solution `u` to `u'(s) = -\mathscr{B}(s) u(s)` on
`[t₀, t₁]` with nonnegative `B` and nonnegative `W` satisfies `|u_i(t)| ≤ max_j |u_j(t₀)|` for all
`t ∈ [t₀, t₁]` and `i : ι`. -/
theorem sup_norm_le_initial_of_hasDerivAt_nonlocalParabolic [Nonempty ι]
    {B : ℝ → ι → ι → ℝ} {W u : ℝ → ι → ℝ} {t₀ t₁ : ℝ}
    (hB_nonneg : ∀ s ∈ Set.Icc t₀ t₁, ∀ i j, 0 ≤ B s i j)
    (hW_nonneg : ∀ s ∈ Set.Icc t₀ t₁, ∀ i, 0 ≤ W s i)
    (hu : ∀ s ∈ Set.Icc t₀ t₁, ∀ i : ι,
      HasDerivAt (fun r ↦ u r i) (-nonlocalParabolicOp (B s) (W s) (u s) i) s)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) (i : ι) :
    |u t i| ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |u t₀ j| := by
  have h := sup_norm_le_of_hasDerivAt_nonlocalParabolic_inhom hB_nonneg hW_nonneg
    (F := fun _ _ ↦ 0) (fun _ ↦ continuousOn_const)
    (fun s hs j ↦ by simpa only [add_zero] using hu s hs j) ht i
  simpa only [abs_zero, Finset.sup'_const, intervalIntegral.integral_zero, add_zero] using h

/-- **Propagator sup-norm contraction**: if `U` solves `∂_τ U(τ, s) = -\mathscr{B}(τ) U(τ, s)`
with `U(s, s) = I`, then `|(U(t, s) v)_i| ≤ max_j |v_j|` for `t₀ ≤ s ≤ t ≤ t₁`. -/
theorem propagator_sup_norm_le_of_hasDerivAt_nonlocalParabolic [Nonempty ι] [DecidableEq ι]
    {B : ℝ → ι → ι → ℝ} {W : ℝ → ι → ℝ} {U : ℝ → ℝ → ι → ι → ℝ} {t₀ t₁ s t : ℝ}
    (hs : s ∈ Set.Icc t₀ t₁) (hst : s ≤ t) (ht : t ≤ t₁)
    (hB_nonneg : ∀ τ ∈ Set.Icc t₀ t₁, ∀ i j, 0 ≤ B τ i j)
    (hW_nonneg : ∀ τ ∈ Set.Icc t₀ t₁, ∀ i, 0 ≤ W τ i)
    (hU_deriv : ∀ τ ∈ Set.Icc s t₁, ∀ i j : ι,
      HasDerivAt (fun r ↦ U r s i j) (-nonlocalParabolicOp (B τ) (W τ) (fun k ↦ U τ s k j) i) τ)
    (hU_init : ∀ i j : ι, U s s i j = if i = j then 1 else 0) (v : ι → ℝ) (i : ι) :
    |∑ j : ι, U t s i j * v j| ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |v j| := by
  let u : ℝ → ι → ℝ := fun τ k ↦ ∑ j : ι, U τ s k j * v j
  have hu_init (k : ι) : u s k = v k := by simp [u, hU_init]
  have hu_deriv (τ : ℝ) (hτ : τ ∈ Set.Icc s t₁) (k : ι) :
      HasDerivAt (fun r ↦ u r k) (-nonlocalParabolicOp (B τ) (W τ) (u τ) k) τ := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hU_deriv τ hτ k j).mul_const (v j)).congr_deriv ?_
    dsimp only [u]; rw [nonlocalParabolicOp_def]
    have h1 : (∑ j : ι, -nonlocalParabolicOp (B τ) (W τ) (fun l ↦ U τ s l j) k * v j) =
        -(∑ j : ι, (∑ l : ι, B τ k l * (U τ s k j - U τ s l j)) * v j +
          ∑ j : ι, W τ k * U τ s k j * v j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [nonlocalParabolicOp_def]; ring
    rw [h1]; congr 1; congr 1
    · trans ∑ j : ι, ∑ l : ι, B τ k l * (U τ s k j - U τ s l j) * v j
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa only [u, hu_init] using sup_norm_le_initial_of_hasDerivAt_nonlocalParabolic
    (fun τ hτ ↦ hB_nonneg τ ⟨hs.1.trans hτ.1, hτ.2⟩)
    (fun τ hτ ↦ hW_nonneg τ ⟨hs.1.trans hτ.1, hτ.2⟩) hu_deriv ⟨hst, ht⟩ i

/-- **Propagator row-$\ell^1$ contraction**: under the hypotheses of
`propagator_sup_norm_le_of_hasDerivAt_nonlocalParabolic`, `∑_j |U(t, s)_{ij}| ≤ 1`. -/
theorem propagator_row_l1_le_one_of_hasDerivAt_nonlocalParabolic [Nonempty ι] [DecidableEq ι]
    {B : ℝ → ι → ι → ℝ} {W : ℝ → ι → ℝ} {U : ℝ → ℝ → ι → ι → ℝ} {t₀ t₁ s t : ℝ}
    (hs : s ∈ Set.Icc t₀ t₁) (hst : s ≤ t) (ht : t ≤ t₁)
    (hB_nonneg : ∀ τ ∈ Set.Icc t₀ t₁, ∀ i j, 0 ≤ B τ i j)
    (hW_nonneg : ∀ τ ∈ Set.Icc t₀ t₁, ∀ i, 0 ≤ W τ i)
    (hU_deriv : ∀ τ ∈ Set.Icc s t₁, ∀ i j : ι,
      HasDerivAt (fun r ↦ U r s i j) (-nonlocalParabolicOp (B τ) (W τ) (fun k ↦ U τ s k j) i) τ)
    (hU_init : ∀ i j : ι, U s s i j = if i = j then 1 else 0) (i : ι) :
    (∑ j : ι, |U t s i j|) ≤ 1 := by
  let v : ι → ℝ := fun j ↦ if 0 ≤ U t s i j then 1 else -1
  have hv_abs (j : ι) : |v j| = 1 := by dsimp only [v]; split_ifs <;> norm_num
  have hsum_eq : (∑ j : ι, U t s i j * v j) = ∑ j : ι, |U t s i j| :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [v]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  have h := propagator_sup_norm_le_of_hasDerivAt_nonlocalParabolic hs hst ht hB_nonneg hW_nonneg
    hU_deriv hU_init v i
  rw [hsum_eq, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg (U t s i j))] at h
  simpa only [hv_abs, Finset.sup'_const] using h

end ParabolicContraction

/-! ### Regularized logarithm and global $C^2$ concavity -/

section RegularizedLog

/-- The $\varepsilon$-regularized logarithm: `Real.log x` for `x ≥ ε` and its quadratic Taylor
continuation at `ε` for `x < ε`. -/
def regLog (ε x : ℝ) : ℝ :=
  if ε ≤ x then Real.log x else Real.log ε + (x - ε) / ε - (x - ε) ^ 2 / (2 * ε ^ 2)

/-- Definitional unfolding of `regLog`. -/
theorem regLog_def (ε x : ℝ) : regLog ε x =
    if ε ≤ x then Real.log x else Real.log ε + (x - ε) / ε - (x - ε) ^ 2 / (2 * ε ^ 2) := (rfl)

@[simp, grind =]
theorem regLog_of_ge {ε x : ℝ} (h : ε ≤ x) : regLog ε x = Real.log x := by simp [regLog_def, h]

theorem regLog_of_le {ε x : ℝ} (h : x ≤ ε) :
    regLog ε x = Real.log ε + (x - ε) / ε - (x - ε) ^ 2 / (2 * ε ^ 2) := by
  rcases h.eq_or_lt with rfl | hlt <;> simp [regLog_def, not_le.mpr, *]

theorem regLog_self (ε : ℝ) : regLog ε ε = Real.log ε := regLog_of_ge le_rfl

/-- Exact first derivative of `regLog ε`. -/
def regLogDeriv (ε x : ℝ) : ℝ := if ε ≤ x then x⁻¹ else ε⁻¹ - (x - ε) / ε ^ 2

/-- Definitional unfolding of `regLogDeriv`. -/
theorem regLogDeriv_def (ε x : ℝ) :
    regLogDeriv ε x = if ε ≤ x then x⁻¹ else ε⁻¹ - (x - ε) / ε ^ 2 := (rfl)

@[simp, grind =]
theorem regLogDeriv_of_ge {ε x : ℝ} (h : ε ≤ x) : regLogDeriv ε x = x⁻¹ := by
  simp [regLogDeriv_def, h]

theorem regLogDeriv_of_le {ε x : ℝ} (h : x ≤ ε) : regLogDeriv ε x = ε⁻¹ - (x - ε) / ε ^ 2 := by
  rcases h.eq_or_lt with rfl | hlt <;> simp [regLogDeriv_def, not_le.mpr, *]

/-- Exact second derivative of `regLog ε`. -/
def regLogDeriv2 (ε x : ℝ) : ℝ := if ε ≤ x then -(x ^ 2)⁻¹ else -(ε ^ 2)⁻¹

/-- Definitional unfolding of `regLogDeriv2`. -/
theorem regLogDeriv2_def (ε x : ℝ) :
    regLogDeriv2 ε x = if ε ≤ x then -(x ^ 2)⁻¹ else -(ε ^ 2)⁻¹ := (rfl)

@[simp, grind =]
theorem regLogDeriv2_of_ge {ε x : ℝ} (h : ε ≤ x) : regLogDeriv2 ε x = -(x ^ 2)⁻¹ := by
  simp [regLogDeriv2_def, h]

theorem regLogDeriv2_of_le {ε x : ℝ} (h : x ≤ ε) : regLogDeriv2 ε x = -(ε ^ 2)⁻¹ := by
  rcases h.eq_or_lt with rfl | hlt <;> simp [regLogDeriv2_def, not_le.mpr, *]

private lemma hasDerivAt_piecewise_ge (ε : ℝ) (f g f' g' : ℝ → ℝ)
    (hf : ∀ y, ε ≤ y → HasDerivAt f (f' y) y) (hg : ∀ y, y ≤ ε → HasDerivAt g (g' y) y)
    (hval : f ε = g ε) (hder : f' ε = g' ε) (x : ℝ) :
    HasDerivAt (fun t ↦ if ε ≤ t then f t else g t) (if ε ≤ x then f' x else g' x) x := by
  rcases lt_trichotomy x ε with hlt | rfl | hgt
  · simp only [not_le.mpr hlt, ↓reduceIte]
    exact (hg x hlt.le).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hlt] with y hy; simp [not_le.mpr hy])
  · simp only [le_rfl, ↓reduceIte]
    have hl : HasDerivWithinAt (fun t ↦ if x ≤ t then f t else g t) (f' x) (Set.Iic x) x := by
      have h := (hg x le_rfl).hasDerivWithinAt (s := Set.Iic x); rw [← hder] at h
      exact h.congr (fun y hy ↦ by
        rcases (Set.mem_Iic.mp hy).eq_or_lt with rfl | hlt
        · simp [hval]
        · simp [not_le.mpr hlt]) (by simp [hval])
    have hr : HasDerivWithinAt (fun t ↦ if x ≤ t then f t else g t) (f' x) (Set.Ici x) x :=
      (hf x le_rfl).hasDerivWithinAt.congr
        (fun y hy ↦ by simp only [Set.mem_Ici.mp hy, ↓reduceIte]) (by simp)
    have hu := hl.union hr; rw [Set.Iic_union_Ici] at hu; exact hasDerivWithinAt_univ.mp hu
  · simp only [hgt.le, ↓reduceIte]
    exact (hf x hgt.le).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hgt] with y hy; simp [hy.le])

/-- **Global first derivative of `regLog ε`**: for `ε > 0` and all `x : ℝ`,
`HasDerivAt (regLog ε) (regLogDeriv ε x) x`. -/
theorem hasDerivAt_regLog {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (regLog ε) (regLogDeriv ε x) x := by
  rw [funext (regLog_def ε), regLogDeriv_def]
  refine hasDerivAt_piecewise_ge ε Real.log
    (fun t ↦ Real.log ε + (t - ε) / ε - (t - ε) ^ 2 / (2 * ε ^ 2))
    (fun t ↦ t⁻¹) (fun t ↦ ε⁻¹ - (t - ε) / ε ^ 2)
    (fun y hy ↦ Real.hasDerivAt_log (hε.trans_le hy).ne') (fun y _ ↦ ?_) (by simp) (by simp) x
  have h1 := ((hasDerivAt_id y).sub_const ε).div_const ε
  have h2 := ((hasDerivAt_pow 2 (y - ε)).comp y ((hasDerivAt_id y).sub_const ε)).div_const
    (2 * ε ^ 2)
  refine ((h1.const_add (Real.log ε)).sub h2).congr_deriv ?_; field_simp [hε.ne']; ring

/-- **Global second derivative of `regLog ε`**: for `ε > 0` and all `x : ℝ`,
`HasDerivAt (regLogDeriv ε) (regLogDeriv2 ε x) x`. -/
theorem hasDerivAt_regLogDeriv {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (regLogDeriv ε) (regLogDeriv2 ε x) x := by
  rw [funext (regLogDeriv_def ε), regLogDeriv2_def]
  exact hasDerivAt_piecewise_ge ε (fun t ↦ t⁻¹) (fun t ↦ ε⁻¹ - (t - ε) / ε ^ 2)
    (fun t ↦ -(t ^ 2)⁻¹) (fun _ ↦ -(ε ^ 2)⁻¹) (fun y hy ↦ hasDerivAt_inv (hε.trans_le hy).ne')
    (fun y _ ↦ ((((hasDerivAt_id y).sub_const ε).div_const (ε ^ 2)).const_sub ε⁻¹).congr_deriv
      (by ring)) (by simp) rfl x

/-- Global nonpositivity `regLogDeriv2 ε x ≤ 0` for all `x : ℝ`. -/
theorem regLogDeriv2_nonpos (ε x : ℝ) : regLogDeriv2 ε x ≤ 0 := by
  rw [regLogDeriv2_def]; split_ifs <;> simp [inv_nonneg, sq_nonneg]

/-- Global uniform lower bound `-(ε²)⁻¹ ≤ regLogDeriv2 ε x` for `ε > 0` and all `x : ℝ`. -/
theorem neg_inv_sq_le_regLogDeriv2 {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    -(ε ^ 2)⁻¹ ≤ regLogDeriv2 ε x := by
  rw [regLogDeriv2_def]; split_ifs with h
  · exact neg_le_neg (inv_anti₀ (pow_pos hε 2) (pow_le_pow_left₀ hε.le h 2))
  · exact le_rfl

/-- **Global concavity of `regLog ε`**: for every `ε > 0`, `regLog ε` is concave on `ℝ`. -/
theorem concaveOn_regLog {ε : ℝ} (hε : 0 < ε) : ConcaveOn ℝ Set.univ (regLog ε) := by
  have hderiv : deriv (regLog ε) = regLogDeriv ε := funext fun x ↦ (hasDerivAt_regLog hε x).deriv
  refine concaveOn_of_deriv2_nonpos convex_univ
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_regLog hε x).continuousAt).continuousOn
    (fun x _ ↦ (hasDerivAt_regLog hε x).differentiableAt.differentiableWithinAt)
    (by rw [hderiv]; exact fun x _ ↦
      (hasDerivAt_regLogDeriv hε x).differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hderiv]
  rw [(hasDerivAt_regLogDeriv hε x).deriv]; exact regLogDeriv2_nonpos ε x

/-- Strict dominance `Real.log x < regLog ε x` on `(0, ε)`. -/
theorem log_lt_regLog_of_pos_of_lt {ε x : ℝ} (hx : 0 < x) (h : x < ε) :
    Real.log x < regLog ε x := by
  have hε : 0 < ε := hx.trans h
  have hlt := (strictMonoOn_of_deriv_pos (convex_Icc x ε)
    ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc x ε) ↦ (hx.trans_le ht.1).ne').sub
      fun t _ ↦ (hasDerivAt_regLog hε t).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; intro t ht
        have ht_pos : 0 < t := hx.trans ht.1
        have hd : HasDerivAt (Real.log - regLog ε) ((t - ε) ^ 2 / (t * ε ^ 2)) t := by
          refine ((Real.hasDerivAt_log ht_pos.ne').sub (hasDerivAt_regLog hε t)).congr_deriv ?_
          rw [regLogDeriv_of_le ht.2.le]; field_simp [ht_pos.ne', hε.ne']; ring
        rw [hd.deriv]
        exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne))
          (mul_pos ht_pos (pow_pos hε 2)))) ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
  simp only [Pi.sub_apply, regLog_self, sub_self] at hlt; linarith

/-- For `0 < x < ε`, `regLog ε x` differs from `Real.log x`. -/
theorem regLog_ne_log_of_lt {ε x : ℝ} (hx : 0 < x) (h : x < ε) : regLog ε x ≠ Real.log x :=
  (log_lt_regLog_of_pos_of_lt hx h).ne'

end RegularizedLog

/-! ### Gaussian and localized $\beta$-ensemble Hamiltonian convexity -/

section BetaHamiltonianConvexity

/-- The Gaussian $\beta$-ensemble Hamiltonian `dysonLogGasEnergy (2 / N) 1 x`. -/
def gaussianBetaHamiltonian (N : ℕ) (x : Fin N → ℝ) : ℝ := dysonLogGasEnergy (2 / (N : ℝ)) 1 x

/-- Definitional unfolding of `gaussianBetaHamiltonian`. -/
theorem gaussianBetaHamiltonian_def (N : ℕ) (x : Fin N → ℝ) :
    gaussianBetaHamiltonian N x = dysonLogGasEnergy (2 / (N : ℝ)) 1 x := (rfl)

/-- Explicit sum representation of `gaussianBetaHamiltonian`. -/
theorem gaussianBetaHamiltonian_eq (N : ℕ) (x : Fin N → ℝ) : gaussianBetaHamiltonian N x =
    (1 / 4 : ℝ) * ∑ i : Fin N, x i ^ 2 -
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j| := by
  rw [gaussianBetaHamiltonian_def, dysonLogGasEnergy_def]; congr 1; ring_nf

@[simp, grind =]
theorem gaussianBetaHamiltonian_zero (N : ℕ) :
    gaussianBetaHamiltonian N (0 : Fin N → ℝ) = 0 := by simp [gaussianBetaHamiltonian_def]

@[simp, grind =]
theorem gaussianBetaHamiltonian_neg (N : ℕ) (x : Fin N → ℝ) :
    gaussianBetaHamiltonian N (-x) = gaussianBetaHamiltonian N x := by
  simp [gaussianBetaHamiltonian_def]

/-- The Hessian quadratic form of `gaussianBetaHamiltonian N` at `x` along direction `v`. -/
def gaussianBetaHessianQuad (N : ℕ) (x v : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, v i ^ 2 + (1 / (2 * (N : ℝ))) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (v i - v j) ^ 2 / (x i - x j) ^ 2

/-- Definitional unfolding of `gaussianBetaHessianQuad`. -/
theorem gaussianBetaHessianQuad_def (N : ℕ) (x v : Fin N → ℝ) : gaussianBetaHessianQuad N x v =
    (1 / 2 : ℝ) * ∑ i : Fin N, v i ^ 2 + (1 / (2 * (N : ℝ))) *
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (v i - v j) ^ 2 / (x i - x j) ^ 2 := (rfl)

@[simp, grind =]
theorem gaussianBetaHessianQuad_zero_right (N : ℕ) (x : Fin N → ℝ) :
    gaussianBetaHessianQuad N x 0 = 0 := by simp [gaussianBetaHessianQuad_def]

/-- Uniform Hessian lower bound
`\langle v, \nabla^2 \mathcal{H}_{\mathrm{Gauss}}(x) v \rangle ≥ (1 / 2) ∑_i v_i²`. -/
theorem gaussianBetaHessianQuad_ge (N : ℕ) (x v : Fin N → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin N, v i ^ 2 ≤ gaussianBetaHessianQuad N x v :=
  le_add_of_nonneg_right <| mul_nonneg (by positivity) <|
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

variable {κ : Type*}

/-- The external log-gas potential `V(x) - (2 / N) ∑_{k ∈ ext} log |x - γ_k|`. -/
def externalLogGasPotential (N : ℕ) (V : ℝ → ℝ) (ext : Finset κ) (γ : κ → ℝ) (x : ℝ) : ℝ :=
  V x - (2 / (N : ℝ)) * ∑ k ∈ ext, Real.log |x - γ k|

/-- Definitional unfolding of `externalLogGasPotential`. -/
theorem externalLogGasPotential_def (N : ℕ) (V : ℝ → ℝ) (ext : Finset κ) (γ : κ → ℝ) (x : ℝ) :
    externalLogGasPotential N V ext γ x = V x - (2 / (N : ℝ)) * ∑ k ∈ ext, Real.log |x - γ k| :=
  (rfl)

@[simp, grind =]
theorem externalLogGasPotential_empty (N : ℕ) (V : ℝ → ℝ) (γ : κ → ℝ) (x : ℝ) :
    externalLogGasPotential N V (∅ : Finset κ) γ x = V x := by simp [externalLogGasPotential_def]

/-- The localized $\beta$-ensemble Hamiltonian on `K` internal particles. -/
def localizedBetaHamiltonian (N K : ℕ) (V : ℝ → ℝ) (ext : Finset κ) (γ : κ → ℝ)
    (x : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin K, externalLogGasPotential N V ext γ (x i) -
    (1 / (2 * (N : ℝ))) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j|

/-- Definitional unfolding of `localizedBetaHamiltonian`. -/
theorem localizedBetaHamiltonian_def (N K : ℕ) (V : ℝ → ℝ) (ext : Finset κ) (γ : κ → ℝ)
    (x : Fin K → ℝ) : localizedBetaHamiltonian N K V ext γ x =
      (1 / 2 : ℝ) * ∑ i : Fin K, externalLogGasPotential N V ext γ (x i) -
        (1 / (2 * (N : ℝ))) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j| := (rfl)

/-- For empty external set and `V(y) = y² / 2`, `localizedBetaHamiltonian` equals
`gaussianBetaHamiltonian`. -/
theorem localizedBetaHamiltonian_empty_quadratic (N : ℕ) (γ : κ → ℝ) (x : Fin N → ℝ) :
    localizedBetaHamiltonian N N (fun y ↦ y ^ 2 / 2) (∅ : Finset κ) γ x =
      gaussianBetaHamiltonian N x := by
  rw [localizedBetaHamiltonian_def, gaussianBetaHamiltonian_eq]
  simp only [externalLogGasPotential_empty]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The Hessian quadratic form of `localizedBetaHamiltonian` at `x` along direction `v`. -/
def localizedBetaHessianQuad (N K : ℕ) (V'' : ℝ → ℝ) (ext : Finset κ) (γ : κ → ℝ)
    (x v : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin K, V'' (x i) * v i ^ 2 +
    (1 / (N : ℝ)) * ∑ i : Fin K, (∑ k ∈ ext, ((x i - γ k) ^ 2)⁻¹) * v i ^ 2 +
    (1 / (2 * (N : ℝ))) *
      ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (v i - v j) ^ 2 / (x i - x j) ^ 2

/-- Definitional unfolding of `localizedBetaHessianQuad`. -/
theorem localizedBetaHessianQuad_def (N K : ℕ) (V'' : ℝ → ℝ) (ext : Finset κ) (γ : κ → ℝ)
    (x v : Fin K → ℝ) : localizedBetaHessianQuad N K V'' ext γ x v =
      (1 / 2 : ℝ) * ∑ i : Fin K, V'' (x i) * v i ^ 2 +
        (1 / (N : ℝ)) * ∑ i : Fin K, (∑ k ∈ ext, ((x i - γ k) ^ 2)⁻¹) * v i ^ 2 +
        (1 / (2 * (N : ℝ))) *
          ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (v i - v j) ^ 2 / (x i - x j) ^ 2 := (rfl)

@[simp, grind =]
theorem localizedBetaHessianQuad_zero_right (N K : ℕ) (V'' : ℝ → ℝ) (ext : Finset κ) (γ : κ → ℝ)
    (x : Fin K → ℝ) : localizedBetaHessianQuad N K V'' ext γ x 0 = 0 := by
  simp [localizedBetaHessianQuad_def]

private lemma eventually_hasDerivAt_log_abs_affine {a b : ℝ} (ha : a ≠ 0) :
    ∀ᶠ s in nhds (0 : ℝ), HasDerivAt (fun r ↦ Real.log |a + r * b|) (b / (a + s * b)) s := by
  have hne : ∀ᶠ s in nhds (0 : ℝ), a + s * b ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually_ne (by simpa)
  filter_upwards [hne] with s hs
  rw [funext fun r ↦ Real.log_abs (a + r * b)]
  have haff : HasDerivAt (fun r ↦ a + r * b) b s := by
    simpa using ((hasDerivAt_id' s).mul_const b).const_add a
  refine ((Real.hasDerivAt_log hs).comp s haff).congr_deriv ?_; rw [div_eq_inv_mul, mul_comm]

private lemma hasDerivAt_div_affine_zero {a b : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun s ↦ b / (a + s * b)) (-(b ^ 2 / a ^ 2)) 0 := by
  have haff : HasDerivAt (fun s ↦ a + s * b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have hinv : HasDerivAt (fun s ↦ (a + s * b)⁻¹) (-(b / a ^ 2)) 0 :=
    ((hasDerivAt_inv (by simpa using ha : a + 0 * b ≠ 0)).comp 0 haff).congr_deriv (by simp; ring)
  exact ((hinv.const_mul b).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by rw [div_eq_mul_inv])).congr_deriv (by ring)

private lemma eventually_hasDerivAt_sum_log_pairs {N : ℕ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (v : Fin N → ℝ) :
    ∀ᶠ s in nhds (0 : ℝ), HasDerivAt (fun r ↦ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Real.log |(x i + r * v i) - (x j + r * v j)|)
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (v i - v j) / ((x i - x j) + s * (v i - v j))) s := by
  have hall : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun r ↦ Real.log |(x i - x j) + r * (v i - v j)|)
        ((v i - v j) / ((x i - x j) + s * (v i - v j))) s := by
    rw [Filter.eventually_all]; intro i
    exact (Finset.univ.erase i).eventually_all.mpr fun j hj ↦
      eventually_hasDerivAt_log_abs_affine (b := v i - v j)
        (sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hj)).symm)
  filter_upwards [hall] with s hs
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ.erase i) fun j hj ↦ hs i j hj).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring_nf)

/-- **Exact directional second derivative of `localizedBetaHamiltonian`**: at
`x ∈ dysonWeylChamber K` separated from `γ '' ext`, with `V` twice differentiable near each `x_i`,
the second directional derivative along `v` at `t = 0` equals
`localizedBetaHessianQuad N K V'' ext γ x v`. -/
theorem iteratedDeriv_two_localizedBetaHamiltonian {N K : ℕ} {V V' V'' : ℝ → ℝ}
    {ext : Finset κ} {γ : κ → ℝ} {x : Fin K → ℝ}
    (hx : x ∈ dysonWeylChamber K) (hsep : ∀ i : Fin K, ∀ k ∈ ext, x i ≠ γ k)
    (hV : ∀ i : Fin K, ∀ᶠ y in nhds (x i), HasDerivAt V (V' y) y)
    (hV' : ∀ i : Fin K, HasDerivAt V' (V'' (x i)) (x i)) (v : Fin K → ℝ) :
    iteratedDeriv 2 (fun t ↦ localizedBetaHamiltonian N K V ext γ fun i ↦ x i + t * v i) 0 =
      localizedBetaHessianQuad N K V'' ext γ x v := by
  have hx_inj := injective_of_mem_dysonWeylChamber hx
  let f : ℝ → ℝ := fun t ↦ localizedBetaHamiltonian N K V ext γ fun i ↦ x i + t * v i
  let f' : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * ∑ i : Fin K, (V' (x i + s * v i) * v i -
        (2 / (N : ℝ)) * ∑ k ∈ ext, v i / ((x i - γ k) + s * v i)) -
      (1 / (2 * (N : ℝ))) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        (v i - v j) / ((x i - x j) + s * (v i - v j))
  have hV_ev : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin K,
      HasDerivAt (fun r ↦ V (x i + r * v i)) (V' (x i + s * v i) * v i) s := by
    rw [Filter.eventually_all]; intro i
    have htend : Tendsto (fun r : ℝ ↦ x i + r * v i) (nhds 0) (nhds (x i)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 (x i) (by simp)
    filter_upwards [htend.eventually (hV i)] with s hs
    exact hs.comp s (by simpa using ((hasDerivAt_id' s).mul_const (v i)).const_add (x i))
  have hext_ev : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin K, ∀ k ∈ ext,
      HasDerivAt (fun r ↦ Real.log |(x i + r * v i) - γ k|) (v i / ((x i - γ k) + s * v i)) s := by
    rw [Filter.eventually_all]; intro i
    refine ext.eventually_all.mpr fun k hk ↦ ?_
    filter_upwards [eventually_hasDerivAt_log_abs_affine (b := v i)
      (sub_ne_zero.mpr (hsep i k hk))] with s hs
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring_nf)
  have hf_ev : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt f (f' s) s := by
    filter_upwards [hV_ev, hext_ev, eventually_hasDerivAt_sum_log_pairs hx_inj v] with
      s hVs hexts hpairs
    have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hVs i).sub ((HasDerivAt.fun_sum (u := ext) fun k hk ↦ hexts i k hk).const_mul
        (2 / (N : ℝ)))).const_mul (1 / 2 : ℝ)
    exact (h1.sub (hpairs.const_mul (1 / (2 * (N : ℝ))))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        simp only [f, localizedBetaHamiltonian_def, externalLogGasPotential_def, Pi.sub_apply])
  have hf'_d : HasDerivAt f' (localizedBetaHessianQuad N K V'' ext γ x v) 0 := by
    have hterm (i : Fin K) : HasDerivAt (fun s ↦ V' (x i + s * v i) * v i -
          (2 / (N : ℝ)) * ∑ k ∈ ext, v i / ((x i - γ k) + s * v i))
        (V'' (x i) * v i ^ 2 + (2 / (N : ℝ)) * (∑ k ∈ ext, ((x i - γ k) ^ 2)⁻¹) * v i ^ 2) 0 := by
      have hV1 : HasDerivAt (fun s ↦ V' (x i + s * v i) * v i) (V'' (x i) * v i ^ 2) 0 :=
        (((by simpa using hV' i : HasDerivAt V' (V'' (x i)) (x i + 0 * v i)).comp 0
          (by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i))).mul_const
          (v i)).congr_deriv (by ring)
      have hE1 : HasDerivAt (fun s ↦ (2 / (N : ℝ)) * ∑ k ∈ ext, v i / ((x i - γ k) + s * v i))
          (-((2 / (N : ℝ)) * (∑ k ∈ ext, ((x i - γ k) ^ 2)⁻¹) * v i ^ 2)) 0 := by
        refine ((HasDerivAt.fun_sum (u := ext) fun k hk ↦
          hasDerivAt_div_affine_zero (b := v i) (sub_ne_zero.mpr (hsep i k hk))).const_mul
            (2 / (N : ℝ))).congr_deriv ?_
        rw [Finset.sum_neg_distrib, mul_neg, neg_inj, mul_assoc, Finset.mul_sum, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring
      exact (hV1.sub hE1).congr_deriv (by ring)
    have hpairs_d : HasDerivAt (fun s ↦ ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
          (v i - v j) / ((x i - x j) + s * (v i - v j)))
        (-(∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (v i - v j) ^ 2 / (x i - x j) ^ 2)) 0 :=
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.fun_sum (u := Finset.univ.erase i) fun j hj ↦
          hasDerivAt_div_affine_zero (b := v i - v j)
            (sub_ne_zero.mpr (hx_inj.ne (Finset.ne_of_mem_erase hj)).symm)).congr_deriv
        (by simp only [Finset.sum_neg_distrib])
    refine (((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (1 / 2 : ℝ)).sub
      (hpairs_d.const_mul (1 / (2 * (N : ℝ))))).congr_deriv ?_
    rw [localizedBetaHessianQuad_def, Finset.sum_add_distrib, mul_add]
    have hc : (1 / 2 : ℝ) * ∑ i : Fin K, (2 / (N : ℝ)) *
          (∑ k ∈ ext, ((x i - γ k) ^ 2)⁻¹) * v i ^ 2 =
        (1 / (N : ℝ)) * ∑ i : Fin K, (∑ k ∈ ext, ((x i - γ k) ^ 2)⁻¹) * v i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hc]; ring
  have hdeq : deriv f =ᶠ[nhds 0] f' := hf_ev.mono fun _ hs ↦ hs.deriv
  change iteratedDeriv 2 f 0 = localizedBetaHessianQuad N K V'' ext γ x v
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdeq.deriv_eq, hf'_d.deriv]

/-- **Exact directional second derivative of `gaussianBetaHamiltonian`** on `dysonWeylChamber N`. -/
theorem iteratedDeriv_two_gaussianBetaHamiltonian {N : ℕ} {x : Fin N → ℝ}
    (hx : x ∈ dysonWeylChamber N) (v : Fin N → ℝ) :
    iteratedDeriv 2 (fun t ↦ gaussianBetaHamiltonian N fun i ↦ x i + t * v i) 0 =
      gaussianBetaHessianQuad N x v := by
  have hfun : (fun t ↦ gaussianBetaHamiltonian N fun i ↦ x i + t * v i) =
      fun t ↦ localizedBetaHamiltonian N N (fun y ↦ y ^ 2 / 2) (∅ : Finset Empty) Empty.elim
        fun i ↦ x i + t * v i :=
    funext fun _ ↦ (localizedBetaHamiltonian_empty_quadratic N Empty.elim _).symm
  rw [hfun, iteratedDeriv_two_localizedBetaHamiltonian (κ := Empty) (V' := fun y ↦ y)
    (V'' := fun _ ↦ 1) hx (by simp)
    (fun _ ↦ Eventually.of_forall fun y ↦ ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring))
    (fun i ↦ hasDerivAt_id' (x i)) v, localizedBetaHessianQuad_def, gaussianBetaHessianQuad_def]
  simp

/-- **External-particle lower bound on the localized Hamiltonian Hessian**: when `[NeZero K]` and
`V'' (x i) ≥ 0` for all `i`, `localizedBetaHessianQuad N K V'' ext γ x v` is at least
`(1 / N) * (min_i ∑_{k ∈ ext} (x_i - γ_k)⁻²) * ∑_i v_i²`. -/
theorem localizedBetaHessianQuad_ge {N K : ℕ} [NeZero K] {V'' : ℝ → ℝ}
    {ext : Finset κ} {γ : κ → ℝ} {x v : Fin K → ℝ} (hV'' : ∀ i : Fin K, 0 ≤ V'' (x i)) :
    (1 / (N : ℝ)) *
        (Finset.univ.inf' Finset.univ_nonempty fun i : Fin K ↦ ∑ k ∈ ext, ((x i - γ k) ^ 2)⁻¹) *
        (∑ i : Fin K, v i ^ 2) ≤
      localizedBetaHessianQuad N K V'' ext γ x v := by
  rw [localizedBetaHessianQuad_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin K, V'' (x i) * v i ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hV'' i) (sq_nonneg _))
  have h3 : 0 ≤ (1 / (2 * (N : ℝ))) *
      ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (v i - v j) ^ 2 / (x i - x j) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      div_nonneg (sq_nonneg _) (sq_nonneg _))
  have h2 : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin K ↦ ∑ k ∈ ext, ((x i - γ k) ^ 2)⁻¹) *
        (∑ i : Fin K, v i ^ 2) ≤
      ∑ i : Fin K, (∑ k ∈ ext, ((x i - γ k) ^ 2)⁻¹) * v i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun j : Fin K ↦ ∑ k ∈ ext, ((x j - γ k) ^ 2)⁻¹) (Finset.mem_univ i))
      (sq_nonneg _)
  rw [mul_assoc]; linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]

end BetaHamiltonianConvexity

/-! ### Pinsker observable bounds and Bakry--Émery exponential relaxation -/

section PinskerAndBakryEmery

variable {α : Type*} [MeasurableSpace α]

/-- **Sharp real-valued event Pinsker inequality**: for probability measures `μ, ν` with
`klDiv μ ν ≠ ⊤`, `|μ.real s - ν.real s| ≤ √((klDiv μ ν).toReal / 2)`. -/
theorem abs_measureReal_sub_le_sqrt_div_two_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := by
  have h := ENNReal.toReal_mono hfin
    (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) hs)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

/-- **Event Pinsker inequality** in `√(2 S)` normalization: for probability measures `μ, ν` with
`klDiv μ ν ≠ ⊤`, `μ.real s - ν.real s ≤ √(2 * (klDiv μ ν).toReal)`. -/
theorem measureReal_sub_le_sqrt_two_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) {s : Set α} (hs : MeasurableSet s) :
    μ.real s - ν.real s ≤ Real.sqrt (2 * (klDiv μ ν).toReal) :=
  (le_abs_self _).trans ((abs_measureReal_sub_le_sqrt_div_two_klDiv hfin hs).trans
    (Real.sqrt_le_sqrt (by linarith [ENNReal.toReal_nonneg (a := klDiv μ ν)])))

/-- **Total-variation Pinsker inequality** in real form: for probability measures `μ, ν` with
`klDiv μ ν ≠ ⊤`, `tvDist μ ν ≤ √(2 * (klDiv μ ν).toReal)`. -/
theorem tvDist_le_sqrt_two_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ⊤) :
    tvDist μ ν ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)
    (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν))
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  rw [← Real.sqrt_sq tvDist_nonneg]; exact Real.sqrt_le_sqrt h

/-- **$L^1$-density Pinsker inequality**: for an a.e.-nonnegative density `f` with `∫ f dν = 1`
and finite relative entropy `klDiv (ν.withDensity (ENNReal.ofReal ∘ f)) ν ≠ ⊤`,
`∫ |f - 1| dν ≤ √(2 * (klDiv (ν.withDensity (ENNReal.ofReal ∘ f)) ν).toReal)`. -/
theorem integral_abs_sub_one_le_sqrt_two_klDiv {ν : Measure α} [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf_nonneg : 0 ≤ᵐ[ν] f) (hf_int : Integrable f ν) (hf_one : ∫ x, f x ∂ν = 1)
    (hfin : klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) ν ≠ ⊤) :
    ∫ x, |f x - 1| ∂ν ≤
      Real.sqrt (2 * (klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) ν).toReal) := by
  let g : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hg_lint : ∫⁻ x, g x ∂ν = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg, hf_one, ENNReal.ofReal_one]
  have : IsProbabilityMeasure (ν.withDensity g) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hg_lint]⟩
  have hg_int : Integrable g ν :=
    ⟨hf_int.aemeasurable.ennreal_ofReal.aestronglyMeasurable, by simp [HasFiniteIntegral, hg_lint]⟩
  have htv : tvDist (ν.withDensity g) ν = ∫ x, |f x - 1| ∂ν := by
    rw [tvDist_withDensity_self_eq_integral hg_int]
    exact integral_congr_ae (hf_nonneg.mono fun _ hx ↦ by
      simp only [g, ENNReal.toReal_ofReal hx, abs_sub_comm])
  rw [← htv]; exact tvDist_le_sqrt_two_klDiv hfin

/-- **Bounded-observable Pinsker inequality**: for an a.e.-strongly-measurable observable `O` with
`|O| ≤ M` a.e. (`M ≥ 0`), `|∫ O * (f - 1) dν| ≤ M * √(2 * (klDiv ...).toReal)`. -/
theorem abs_integral_sub_one_le_of_klDiv {ν : Measure α} [IsProbabilityMeasure ν]
    {f O : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_nonneg : 0 ≤ᵐ[ν] f) (hf_int : Integrable f ν) (hf_one : ∫ x, f x ∂ν = 1)
    (hO_meas : AEStronglyMeasurable O ν) (hO_bound : ∀ᵐ x ∂ν, |O x| ≤ M)
    (hfin : klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) ν ≠ ⊤) :
    |∫ x, O x * (f x - 1) ∂ν| ≤
      M * Real.sqrt (2 * (klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) ν).toReal) := by
  have hsub : Integrable (fun x ↦ |f x - 1|) ν := (hf_int.sub (integrable_const (1 : ℝ))).abs
  have hle : ∀ᵐ x ∂ν, |O x * (f x - 1)| ≤ M * |f x - 1| := hO_bound.mono fun x hx ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hprod : Integrable (fun x ↦ |O x * (f x - 1)|) ν :=
    (hsub.const_mul M).mono' (continuous_abs.comp_aestronglyMeasurable
      (hO_meas.mul (hf_int.aestronglyMeasurable.sub (aestronglyMeasurable_const (b := (1 : ℝ))))))
      (hle.mono fun _ hx ↦ by rwa [Real.norm_eq_abs, abs_abs])
  calc |∫ x, O x * (f x - 1) ∂ν|
    _ ≤ ∫ x, |O x * (f x - 1)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |f x - 1| ∂ν := integral_mono_ae hprod (hsub.const_mul M) hle
    _ = M * ∫ x, |f x - 1| ∂ν := integral_const_mul M _
    _ ≤ M * Real.sqrt (2 * (klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) ν).toReal) :=
        mul_le_mul_of_nonneg_left
          (integral_abs_sub_one_le_sqrt_two_klDiv hf_nonneg hf_int hf_one hfin) hM

/-- **Differential exponential decay (Grönwall / Bakry--Émery)**: if `S'(s) ≤ -a * S(s)` on
`[t₀, t₁]`, then `S(t) ≤ exp(-a * (t - t₀)) * S(t₀)` for every `t ∈ [t₀, t₁]`. -/
theorem exp_decay_of_hasDerivAt_le_neg_mul {S S' : ℝ → ℝ} {a t₀ t₁ : ℝ}
    (hS : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt S (S' s) s)
    (hineq : ∀ s ∈ Set.Icc t₀ t₁, S' s ≤ -a * S s) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    S t ≤ Real.exp (-a * (t - t₀)) * S t₀ := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (a * (s - t₀)) * S s
  have hF_d (s : ℝ) (hs : s ∈ Set.Icc t₀ t₁) :
      HasDerivAt F (Real.exp (a * (s - t₀)) * (S' s + a * S s)) s := by
    have hexp : HasDerivAt (fun r ↦ Real.exp (a * (r - t₀))) (Real.exp (a * (s - t₀)) * a) s :=
      ((((hasDerivAt_id' s).sub_const t₀).const_mul a).exp).congr_deriv (by ring)
    exact (hexp.mul (hS s hs)).congr_deriv (by ring)
  have hFt : F t ≤ F t₀ := (antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
    (fun s hs ↦ (hF_d s hs).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]
        exact fun s hs ↦ (hF_d s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro s hs
        have hs' := Ioo_subset_Icc_self hs; rw [(hF_d s hs').deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hineq s hs'])))
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp only [F] at hFt; rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hFt
  calc S t = Real.exp (-a * (t - t₀)) * (Real.exp (a * (t - t₀)) * S t) := by
        rw [← mul_assoc, ← Real.exp_add, show -a * (t - t₀) + a * (t - t₀) = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ Real.exp (-a * (t - t₀)) * S t₀ := mul_le_mul_of_nonneg_left hFt (Real.exp_pos _).le

/-- **Bakry--Émery exponential entropy relaxation under LSI**: if `S'(s) ≤ -c * D(s)` and
`S(s) ≤ (2 / ϑ) * D(s)` on `[t₀, t₁]` with `c > 0` and `ϑ > 0`, then
`S(t) ≤ exp(-(c * ϑ / 2) * (t - t₀)) * S(t₀)` for all `t ∈ [t₀, t₁]`. -/
theorem bakryEmery_exp_decay_of_lsi {S S' D : ℝ → ℝ} {c ϑ t₀ t₁ : ℝ}
    (hc : 0 < c) (hϑ : 0 < ϑ)
    (hS : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt S (S' s) s)
    (hdiss : ∀ s ∈ Set.Icc t₀ t₁, S' s ≤ -c * D s)
    (hlsi : ∀ s ∈ Set.Icc t₀ t₁, S s ≤ (2 / ϑ) * D s) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    S t ≤ Real.exp (-(c * ϑ / 2) * (t - t₀)) * S t₀ := by
  refine exp_decay_of_hasDerivAt_le_neg_mul hS (fun s hs ↦ ?_) ht
  have hmul := mul_le_mul_of_nonneg_left (hlsi s hs) (by positivity : 0 ≤ ϑ / 2)
  have hcancel : (ϑ / 2) * ((2 / ϑ) * D s) = D s := by field_simp [hϑ.ne']
  linarith [mul_le_mul_of_nonneg_left (show (ϑ / 2) * S s ≤ D s by linarith) hc.le, hdiss s hs]

end PinskerAndBakryEmery

end ProbabilityTheory
