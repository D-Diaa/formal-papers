module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.SpectralDamping
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Arzelà–Ascoli Compactness of Damped Spectral Convolution Operators

Continuity in time and Arzelà–Ascoli relative compactness in $C([0, T], H)$ of bounded
$L^p((0, T); H)$ balls under the Da Prato–Zabczyk damped factorization operator
`ProbabilityTheory.factorizationOp` and the damped Burgers fractional-power convolution operator
`ProbabilityTheory.burgersConvOp` on real Hilbert spaces with diverging eigenvalues
$\lambda_k \to +\infty$, proved under standard Lean axioms, together with an infinite-dimensional
Dirichlet $\ell^2(\mathbb{N}, \mathbb{R})$ witness and a constant-spectrum sharpness counterexample
showing the necessity of $\lambda_k \to +\infty$.

## Main declarations

- `ProbabilityTheory.continuousOn_factorizationOp`: continuity of
  `t ↦ factorizationOp b ev hev η lam f t` on `[0, T]` when `ev k → ∞`, `1 < p`,
  `1 / p < η ≤ 1`, `0 < T`, `0 ≤ lam`, and `f ∈ L^p((0, T); H)`.
- `ProbabilityTheory.isCompact_closure_image_factorizationOp`: Arzelà–Ascoli relative compactness
  in `C(Icc 0 T, H)` of the image of an $L^p((0, T); H)$ ball of radius $R^{1/p}$ under
  `factorizationOp b ev hev η lam`.
- `ProbabilityTheory.continuousOn_burgersConvOp`,
  `ProbabilityTheory.isCompact_closure_image_burgersConvOp`: continuity on `[0, T]` and
  Arzelà–Ascoli relative compactness in `C(Icc 0 T, H)` of bounded $L^p((0, T); H)$ balls under
  `burgersConvOp b ev hev ϑ lam` for $\vartheta \in (0, 1)$ and $p > (1 - \vartheta)^{-1}$.
- `ProbabilityTheory.continuousOn_burgersConvOp_half`,
  `ProbabilityTheory.isCompact_closure_image_burgersConvOp_half`: specialization to the Burgers
  spatial gradient exponent $\vartheta = 1 / 2$ for $p > 2$.
- `ProbabilityTheory.witness_convolutionCompactness_l2`: infinite-dimensional witness on
  `lp (fun _ : ℕ ↦ ℝ) 2` with Dirichlet eigenvalues `((k + 1) * π) ^ 2` instantiating both
  `isCompact_closure_image_factorizationOp` ($\eta = 1 / 3$, $p = 4$) and
  `isCompact_closure_image_burgersConvOp` ($\vartheta = 3 / 4$, $p = 5$).
- `ProbabilityTheory.not_isCompact_closure_image_factorizationOp_const`,
  `ProbabilityTheory.witness_sharpness_const_spectrum_l2`: sharpness witness for constant spectrum
  $\lambda_k \equiv 1$ on `lp (fun _ : ℕ ↦ ℝ) 2`, where the images of the constant-in-time basis
  inputs $f_k(s) = b_k$ ($\int_0^1 \Vert f_k(s)\Vert^p\,\mathrm{d}s = 1$) under
  `factorizationOp b (fun _ ↦ 1) hev 1 0` have pairwise terminal distance
  $\sqrt{2}(1 - e^{-1}) > 0$ at $t = 1$ and non-compact closure in $C([0, 1], \ell^2)$.
-/

public section

noncomputable section

open Filter Topology MeasureTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Scalar Singular Convolution Hölder Estimates -/

section ScalarKernelBounds

private lemma integrableOn_rpow_Ioo_sub {α t₁ t₂ : ℝ} (hα : -1 < α) (h12 : t₁ ≤ t₂) :
    IntegrableOn (fun s ↦ (t₂ - s) ^ α) (Ioo t₁ t₂) volume ∧
      ∫ s in Ioo t₁ t₂, (t₂ - s) ^ α = (t₂ - t₁) ^ (α + 1) / (α + 1) := by
  have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t₂ - t₁) hα).comp_sub_left
    t₂).symm
  rw [sub_sub_cancel, sub_zero] at h1
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mp h1).mono_set Ioo_subset_Ioc_self,
    ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h12,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ α) t₂, sub_self,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

private lemma holder_rpow_Ioo_bound {a p T : ℝ} (hp : 1 < p) (ha : -(1 - 1 / p) < a)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) {g : ℝ → ℝ}
    (hg_nn : ∀ s ∈ Ioo 0 T, 0 ≤ g s)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_lp : IntegrableOn (fun s ↦ (g s) ^ p) (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ (t₂ - s) ^ a * g s) (Ioo t₁ t₂) volume ∧
      ∫ s in Ioo t₁ t₂, (t₂ - s) ^ a * g s ≤
        ((t₂ - t₁) ^ (a + 1 - 1 / p) / (a * (p / (p - 1)) + 1) ^ (1 - 1 / p)) *
          (∫ s in Ioo 0 T, (g s) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]; exact ⟨hp, by dsimp [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  have h1p : 1 - 1 / p = 1 / q := by dsimp [q]; field_simp [hp0.ne', hp1.ne']
  have haq : -1 < a * q := by
    have h1 : -(1 - 1 / p) * q = -1 := by rw [neg_mul, h1p, one_div, inv_mul_cancel₀ hq_pos.ne']
    nlinarith [mul_lt_mul_of_pos_right ha hq_pos]
  have haq_pos : 0 < a * q + 1 := by linarith
  have hsub : Ioo t₁ t₂ ⊆ Ioo 0 T := Ioo_subset_Ioo ht₁ ht₂
  let μ := volume.restrict (Ioo t₁ t₂)
  have hker := integrableOn_rpow_Ioo_sub haq h12
  have hint_prod : IntegrableOn (fun s ↦ (t₂ - s) ^ a * g s) (Ioo t₁ t₂) volume := by
    refine ⟨(Measurable.aestronglyMeasurable (by fun_prop)).mul (hg_meas.mono_set hsub), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (∫⁻ s, ‖(t₂ - s) ^ a * g s‖ₑ ∂μ) = ∫⁻ s, ‖(t₂ - s) ^ a‖ₑ * ‖g s‖ₑ ∂μ :=
      lintegral_congr fun s ↦ eNorm_mul _ _
    rw [heq]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm
      (f := fun s ↦ ‖(t₂ - s) ^ a‖ₑ) (g := fun s ↦ ‖g s‖ₑ)
      (Measurable.aemeasurable (by fun_prop)) (hg_meas.mono_set hsub).eNorm
    refine hhold.trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have hk := hker.1.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at hk
      refine (lintegral_congr_ae ?_).trans_lt hk |>.ne
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 ≤ t₂ - s := sub_nonneg.mpr hs.2.le
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg hts _),
        Real.eNorm_of_nonneg (Real.rpow_nonneg hts _), Real.rpow_mul hts,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hts _) hq_pos.le]
    · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have hgl := (hg_lp.mono_set hsub).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at hgl
      refine (lintegral_congr_ae ?_).trans_lt hgl |>.ne
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hgs : 0 ≤ g s := hg_nn s (hsub hs)
      rw [Real.eNorm_of_nonneg hgs, Real.eNorm_of_nonneg (Real.rpow_nonneg hgs _),
        ← ENNReal.ofReal_rpow_of_nonneg hgs hp0.le]
  refine ⟨hint_prod, ?_⟩
  rcases h12.eq_or_lt with rfl | h12_lt
  · rw [Ioo_self, setIntegral_empty, sub_self, Real.zero_rpow (by linarith : a + 1 - 1 / p ≠ 0),
      zero_div, zero_mul]
  · have hg_memLp : MemLp g (ENNReal.ofReal p) μ := by
      rw [← integrable_norm_rpow_iff (hg_meas.mono_set hsub) (by positivity) (by simp),
        ENNReal.toReal_ofReal hp0.le]
      exact (hg_lp.mono_set hsub).congr_fun (fun s hs ↦ by
        rw [Real.norm_of_nonneg (hg_nn s (hsub hs))]) measurableSet_Ioo
    have hk_memLp : MemLp (fun s ↦ (t₂ - s) ^ a) (ENNReal.ofReal q) μ := by
      rw [← integrable_norm_rpow_iff (Measurable.aestronglyMeasurable (by fun_prop))
        (by positivity) (by simp), ENNReal.toReal_ofReal hq_pos.le]
      exact hker.1.congr_fun (fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
          ← Real.rpow_mul (sub_nonneg.mpr hs.2.le)]) measurableSet_Ioo
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm (f := fun s ↦ (t₂ - s) ^ a) (g := g)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hg_nn s (hsub hs)) hk_memLp hg_memLp
    have hker_eq : (∫ s, ((t₂ - s) ^ a) ^ q ∂μ) = (t₂ - t₁) ^ (a * q + 1) / (a * q + 1) := by
      rw [← hker.2]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        (Real.rpow_mul (sub_nonneg.mpr hs.2.le) a q).symm
    have hmono : (∫ s in Ioo t₁ t₂, (g s) ^ p) ≤ ∫ s in Ioo 0 T, (g s) ^ p :=
      setIntegral_mono_set hg_lp
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ Real.rpow_nonneg (hg_nn s hs) _)
        (Filter.Eventually.of_forall hsub)
    have hexp_eq : (a * q + 1) * (1 / q) = a + 1 - 1 / p := by
      rw [mul_one_div, add_div, mul_div_cancel_right₀ _ hq_pos.ne', ← h1p]; ring
    rw [hker_eq, Real.div_rpow (Real.rpow_nonneg (sub_nonneg.mpr h12_lt.le) _) haq_pos.le,
      ← Real.rpow_mul (sub_nonneg.mpr h12_lt.le), hexp_eq, ← h1p] at hhold
    exact hhold.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        Real.rpow_nonneg (hg_nn s (hsub hs)) _) hmono (by positivity))
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h12_lt.le) _)
        (Real.rpow_nonneg haq_pos.le _)))

private lemma ae_eq_Ioo_union_Ioo {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    (Ioo 0 t₁ ∪ Ioo t₁ t₂ : Set ℝ) =ᵐ[volume] Ioo 0 t₂ := by
  rcases h12.eq_or_lt with rfl | h12_lt
  · simp
  rcases ht₁0.eq_or_lt with rfl | ht₁_pos
  · simp
  rw [MeasureTheory.ae_eq_set]
  have h1 : (Ioo 0 t₁ ∪ Ioo t₁ t₂) \ Ioo 0 t₂ = ∅ :=
    Set.sdiff_eq_empty.mpr (Set.union_subset (Ioo_subset_Ioo_right h12_lt.le)
      (Ioo_subset_Ioo_left ht₁_pos.le))
  have h2 : Ioo 0 t₂ \ (Ioo 0 t₁ ∪ Ioo t₁ t₂) ⊆ {t₁} := fun s hs ↦ by
    simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and_or, not_lt] at hs
    have hle1 : s ≤ t₁ := hs.2.2.elim id fun h ↦ by linarith [hs.1.2]
    have hge1 : t₁ ≤ s := hs.2.1.elim (fun h ↦ by linarith [hs.1.1]) id
    exact Set.mem_singleton_iff.mpr (le_antisymm hle1 hge1)
  exact ⟨by rw [h1, measure_empty], measure_mono_null h2 (measure_singleton t₁)⟩

private lemma rpow_sub_rpow_integral_bound {a p T : ℝ} (hp : 1 < p) (ha_lo : -(1 - 1 / p) < a)
    (ha_hi : a ≤ 0) {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (h12 : t₁ ≤ t₂)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_lp : IntegrableOn (fun s ↦ |g s| ^ p) (Ioo 0 T) volume) :
    ∫ s in Ioo 0 t₁, ((t₁ - s) ^ a - (t₂ - s) ^ a) * |g s| ≤
      (1 / (a * (p / (p - 1)) + 1) ^ (1 - 1 / p)) * (t₂ - t₁) ^ (a + 1 - 1 / p) *
        (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]; exact ⟨hp, by dsimp [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  have h1p : 1 - 1 / p = 1 / q := by dsimp [q]; field_simp [hp0.ne', hp1.ne']
  have hθ : 0 < a + 1 - 1 / p := by linarith
  have haq_pos : 0 < a * q + 1 := by
    have : (a + 1 - 1 / p) * q = a * q + 1 := by
      rw [add_sub_assoc, add_mul, h1p]; field_simp [hq_pos.ne']
    nlinarith
  have hq1 : 1 ≤ q := (one_le_div hp1).mpr (by linarith)
  let K₁ : ℝ := 1 / (a * q + 1) ^ (1 - 1 / p)
  rcases h12.eq_or_lt with rfl | h12_lt
  · rw [sub_self, Real.zero_rpow hθ.ne', mul_zero, zero_mul]
    simp
  rcases ht₁0.eq_or_lt with rfl | ht₁_pos
  · simp only [Ioo_self, setIntegral_empty]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr h12_lt.le) _))
      (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
        Real.rpow_nonneg (abs_nonneg (g s)) _) _)
  have ht₂0 : 0 ≤ t₂ := ht₁_pos.le.trans h12_lt.le
  let μ₁ := volume.restrict (Ioo 0 t₁)
  have hsub₁ : Ioo 0 t₁ ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht₁T
  have hk_int1 := integrableOn_rpow_Ioo_sub (by linarith : -1 < a * q) ht₁_pos.le
  have hk_int2 : IntegrableOn (fun s ↦ (t₂ - s) ^ (a * q)) (Ioo 0 t₁) volume :=
    (integrableOn_rpow_Ioo_sub (by linarith : -1 < a * q) ht₂0).1.mono_set
      (Ioo_subset_Ioo_right h12_lt.le)
  have hdisj : Disjoint (Ioo 0 t₁) (Ioo t₁ t₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2.le h2.1
  have hk_eval2 : ∫ s in Ioo 0 t₁, (t₂ - s) ^ (a * q) =
      (t₂ ^ (a * q + 1) - (t₂ - t₁) ^ (a * q + 1)) / (a * q + 1) := by
    have htot := (integrableOn_rpow_Ioo_sub (by linarith : -1 < a * q) ht₂0).2
    have htail2 := (integrableOn_rpow_Ioo_sub (by linarith : -1 < a * q) h12_lt.le).2
    have hsp2 : ∫ s in Ioo 0 t₂, (t₂ - s) ^ (a * q) =
        (∫ s in Ioo 0 t₁, (t₂ - s) ^ (a * q)) + (∫ s in Ioo t₁ t₂, (t₂ - s) ^ (a * q)) := by
      rw [← setIntegral_congr_set (ae_eq_Ioo_union_Ioo ht₁_pos.le h12_lt.le),
        setIntegral_union hdisj measurableSet_Ioo hk_int2
          ((integrableOn_rpow_Ioo_sub (by linarith : -1 < a * q) ht₂0).1.mono_set
            (Ioo_subset_Ioo_left ht₁_pos.le))]
    rw [sub_zero] at htot; rw [htot, htail2] at hsp2; rw [sub_div]; linarith
  have hpt_q : ∀ s ∈ Ioo 0 t₁,
      ((t₁ - s) ^ a - (t₂ - s) ^ a) ^ q ≤ (t₁ - s) ^ (a * q) - (t₂ - s) ^ (a * q) := fun s hs ↦ by
    have hx : 0 ≤ (t₂ - s) ^ a := Real.rpow_nonneg (by linarith [hs.2]) _
    have hy : 0 ≤ (t₁ - s) ^ a - (t₂ - s) ^ a :=
      sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith) ha_hi)
    have hsup : ((t₂ - s) ^ a) ^ q + ((t₁ - s) ^ a - (t₂ - s) ^ a) ^ q ≤
        ((t₂ - s) ^ a + ((t₁ - s) ^ a - (t₂ - s) ^ a)) ^ q := by
      have hleft := Real.rpow_le_rpow (by positivity)
        (Real.rpow_add_le_add_rpow (Real.rpow_nonneg hx q) (Real.rpow_nonneg hy q)
          (by positivity : 0 ≤ 1 / q) (by rw [one_div]; exact inv_le_one_of_one_le₀ hq1))
        hq_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hx, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hy, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hleft
      exact hleft
    rw [add_sub_cancel, ← Real.rpow_mul (sub_nonneg.mpr hs.2.le),
      ← Real.rpow_mul (by linarith [hs.2])] at hsup
    linarith
  have hdiff_int_sub : IntegrableOn (fun s ↦ (t₁ - s) ^ (a * q) - (t₂ - s) ^ (a * q))
      (Ioo 0 t₁) volume := hk_int1.1.sub hk_int2
  have hdiff_q_int :
      IntegrableOn (fun s ↦ ((t₁ - s) ^ a - (t₂ - s) ^ a) ^ q) (Ioo 0 t₁) volume :=
    hdiff_int_sub.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        have hnn : 0 ≤ (t₁ - s) ^ a - (t₂ - s) ^ a :=
          sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith) ha_hi)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]; exact hpt_q s hs)
  have hker_bound : ∫ s in Ioo 0 t₁, ((t₁ - s) ^ a - (t₂ - s) ^ a) ^ q ≤
      (t₂ - t₁) ^ (a * q + 1) / (a * q + 1) := by
    have h1 := setIntegral_mono_on hdiff_q_int hdiff_int_sub measurableSet_Ioo hpt_q
    rw [integral_sub hk_int1.1 hk_int2, hk_int1.2, sub_zero, hk_eval2] at h1
    have hmono2 : t₁ ^ (a * q + 1) ≤ t₂ ^ (a * q + 1) :=
      Real.rpow_le_rpow ht₁_pos.le h12_lt.le haq_pos.le
    exact h1.trans (by rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) haq_pos.le)
  have hk_memLp : MemLp (fun s ↦ (t₁ - s) ^ a - (t₂ - s) ^ a) (ENNReal.ofReal q) μ₁ := by
    rw [← integrable_norm_rpow_iff (Measurable.aestronglyMeasurable (by fun_prop))
      (by positivity) (by simp), ENNReal.toReal_ofReal hq_pos.le]
    exact hdiff_q_int.congr_fun (fun s hs ↦ by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith) ha_hi))]) measurableSet_Ioo
  have hg_abs_meas : AEStronglyMeasurable (fun s ↦ |g s|) μ₁ :=
    continuous_abs.comp_aestronglyMeasurable (hg_meas.mono_set hsub₁)
  have hg_memLp : MemLp (fun s ↦ |g s|) (ENNReal.ofReal p) μ₁ := by
    rw [← integrable_norm_rpow_iff hg_abs_meas (by positivity) (by simp),
      ENNReal.toReal_ofReal hp0.le]
    exact (hg_lp.mono_set hsub₁).congr_fun (fun s _ ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]) measurableSet_Ioo
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith) ha_hi))
    ((ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦ abs_nonneg (g s)) hk_memLp hg_memLp
  have hker_rpow : (∫ s, ((t₁ - s) ^ a - (t₂ - s) ^ a) ^ q ∂μ₁) ^ (1 / q) ≤
      K₁ * (t₂ - t₁) ^ (a + 1 - 1 / p) := by
    have hnn_int : 0 ≤ ∫ s in Ioo 0 t₁, ((t₁ - s) ^ a - (t₂ - s) ^ a) ^ q :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦ Real.rpow_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith) ha_hi)) _
    calc (∫ s, ((t₁ - s) ^ a - (t₂ - s) ^ a) ^ q ∂μ₁) ^ (1 / q)
        ≤ ((t₂ - t₁) ^ (a * q + 1) / (a * q + 1)) ^ (1 / q) :=
          Real.rpow_le_rpow hnn_int hker_bound (by positivity)
      _ = ((t₂ - t₁) ^ (a * q + 1)) ^ (1 / q) / (a * q + 1) ^ (1 - 1 / p) := by
          rw [Real.div_rpow (Real.rpow_nonneg (sub_nonneg.mpr h12_lt.le) _) haq_pos.le, h1p]
      _ = K₁ * (t₂ - t₁) ^ (a + 1 - 1 / p) := by
          rw [← Real.rpow_mul (sub_nonneg.mpr h12_lt.le), mul_one_div,
            show (a * q + 1) / q = a + 1 - 1 / p by
              rw [add_div, mul_div_cancel_right₀ _ hq_pos.ne', ← h1p]; ring]
          dsimp [K₁, q]; ring
  have hmono_g : (∫ s in Ioo 0 t₁, |g s| ^ p) ^ (1 / p) ≤
      (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
      Real.rpow_nonneg (abs_nonneg (g s)) _) (setIntegral_mono_set hg_lp
      ((ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦ Real.rpow_nonneg (abs_nonneg (g s)) _)
      (Filter.Eventually.of_forall hsub₁)) (by positivity)
  exact hhold.trans (mul_le_mul hker_rpow hmono_g (Real.rpow_nonneg
    (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ Real.rpow_nonneg (abs_nonneg (g s)) _) _)
    (by positivity))

private lemma scalar_conv_equicont_bound {a p T c : ℝ} (hp : 1 < p) (ha_lo : -(1 - 1 / p) < a)
    (ha_hi : a ≤ 0) (hT : 0 < T) (hc : 0 ≤ c) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, AEStronglyMeasurable g (volume.restrict (Ioo 0 T)) →
      IntegrableOn (fun s ↦ |g s| ^ p) (Ioo 0 T) volume →
      ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T, t₁ ≤ t₂ →
        |(∫ s in Ioo 0 t₂, (t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) * g s) -
          (∫ s in Ioo 0 t₁, (t₁ - s) ^ a * Real.exp (-c * (t₁ - s)) * g s)| ≤
        C * (t₂ - t₁) ^ (a + 1 - 1 / p) * (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp0 hp1
  have h1p : 1 - 1 / p = 1 / q := by dsimp [q]; field_simp [hp0.ne', hp1.ne']
  have hθ : 0 < a + 1 - 1 / p := by linarith
  have haq_pos : 0 < a * q + 1 := by
    have : (a + 1 - 1 / p) * q = a * q + 1 := by
      rw [add_sub_assoc, add_mul, h1p]; field_simp [hq_pos.ne']
    nlinarith
  let K₁ : ℝ := 1 / (a * q + 1) ^ (1 - 1 / p)
  have hK₁ : 0 < K₁ := by positivity
  let C : ℝ := 2 * K₁ + c * K₁ * T
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {g} hg_meas hg_lp t₁ ⟨ht₁0, ht₁T⟩ t₂ ⟨ht₂0, ht₂T⟩ h12 ↦ ?_⟩
  have hI_nn : 0 ≤ (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
      Real.rpow_nonneg (abs_nonneg (g s)) _) _
  have habs_int : ∀ t ∈ Icc (0 : ℝ) T,
      IntegrableOn (fun s ↦ (t - s) ^ a * |g s|) (Ioo 0 t) volume := fun t ⟨ht0, htT⟩ ↦
    (holder_rpow_Ioo_bound hp ha_lo le_rfl ht0 htT (fun s _ ↦ abs_nonneg (g s))
      (continuous_abs.comp_aestronglyMeasurable hg_meas) hg_lp).1
  have hkern_int : ∀ t ∈ Icc (0 : ℝ) T,
      IntegrableOn (fun s ↦ (t - s) ^ a * Real.exp (-c * (t - s)) * g s) (Ioo 0 t) volume :=
    fun t ht ↦ (habs_int t ht).mono'
      (((Measurable.aestronglyMeasurable (by fun_prop)).mul
        (Measurable.aestronglyMeasurable (by fun_prop))).mul
          (hg_meas.mono_set (Ioo_subset_Ioo_right ht.2)))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        have hts := sub_nonneg.mpr hs.2.le
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hts _),
          abs_of_pos (Real.exp_pos _), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith))) (Real.rpow_nonneg hts _))
  have hdisj : Disjoint (Ioo 0 t₁) (Ioo t₁ t₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2.le h2.1
  have hsplit : ∫ s in Ioo 0 t₂, (t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) * g s =
      (∫ s in Ioo 0 t₁, (t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) * g s) +
      (∫ s in Ioo t₁ t₂, (t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) * g s) := by
    rw [← setIntegral_congr_set (ae_eq_Ioo_union_Ioo ht₁0 h12),
      setIntegral_union hdisj measurableSet_Ioo
        ((hkern_int t₂ ⟨ht₂0, ht₂T⟩).mono_set (Ioo_subset_Ioo_right h12))
        ((hkern_int t₂ ⟨ht₂0, ht₂T⟩).mono_set (Ioo_subset_Ioo_left ht₁0))]
  rw [hsplit, add_sub_right_comm, ← integral_sub
    ((hkern_int t₂ ⟨ht₂0, ht₂T⟩).mono_set (Ioo_subset_Ioo_right h12)) (hkern_int t₁ ⟨ht₁0, ht₁T⟩)]
  have htail : |∫ s in Ioo t₁ t₂, (t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) * g s| ≤
      K₁ * (t₂ - t₁) ^ (a + 1 - 1 / p) * (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) := by
    refine (abs_integral_le_integral_abs.trans (setIntegral_mono_on
      ((hkern_int t₂ ⟨ht₂0, ht₂T⟩).mono_set (Ioo_subset_Ioo_left ht₁0)).abs
      ((habs_int t₂ ⟨ht₂0, ht₂T⟩).mono_set (Ioo_subset_Ioo_left ht₁0)) measurableSet_Ioo
      fun s hs ↦ ?_)).trans
      ((holder_rpow_Ioo_bound hp ha_lo ht₁0 h12 ht₂T (fun s _ ↦ abs_nonneg (g s))
        (continuous_abs.comp_aestronglyMeasurable hg_meas) hg_lp).2.trans_eq
        (by dsimp [K₁, q]; ring))
    have hts := sub_nonneg.mpr hs.2.le
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hts _), abs_of_pos (Real.exp_pos _),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith))) (Real.rpow_nonneg hts _)
  have hdiff_int : IntegrableOn (fun s ↦ ((t₁ - s) ^ a - (t₂ - s) ^ a) * |g s|)
      (Ioo 0 t₁) volume := by
    have hsub_i := (habs_int t₁ ⟨ht₁0, ht₁T⟩).sub
      ((habs_int t₂ ⟨ht₂0, ht₂T⟩).mono_set (Ioo_subset_Ioo_right h12))
    exact hsub_i.congr_fun (fun s _ ↦ by dsimp; ring) measurableSet_Ioo
  have hhead_dom : |∫ s in Ioo 0 t₁, ((t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) * g s -
        (t₁ - s) ^ a * Real.exp (-c * (t₁ - s)) * g s)| ≤
      (∫ s in Ioo 0 t₁, ((t₁ - s) ^ a - (t₂ - s) ^ a) * |g s|) +
      c * (t₂ - t₁) * ∫ s in Ioo 0 t₁, (t₁ - s) ^ a * |g s| := by
    rw [← integral_const_mul, ← integral_add hdiff_int ((habs_int t₁ ⟨ht₁0, ht₁T⟩).const_mul _)]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (((hkern_int t₂ ⟨ht₂0, ht₂T⟩).mono_set (Ioo_subset_Ioo_right h12)).sub
        (hkern_int t₁ ⟨ht₁0, ht₁T⟩)).abs
      (hdiff_int.add ((habs_int t₁ ⟨ht₁0, ht₁T⟩).const_mul _)) measurableSet_Ioo fun s hs ↦ ?_)
    have ht₁s : 0 < t₁ - s := sub_pos.mpr hs.2
    have hmono : (t₂ - s) ^ a ≤ (t₁ - s) ^ a :=
      Real.rpow_le_rpow_of_nonpos ht₁s (by linarith) ha_hi
    have hexp_diff : |Real.exp (-c * (t₂ - s)) - Real.exp (-c * (t₁ - s))| ≤ c * (t₂ - t₁) := by
      have hle : Real.exp (-c * (t₂ - s)) ≤ Real.exp (-c * (t₁ - s)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have hfac : Real.exp (-c * (t₁ - s)) - Real.exp (-c * (t₂ - s)) =
          Real.exp (-c * (t₁ - s)) * (1 - Real.exp (-(c * (t₂ - t₁)))) := by
        rw [mul_sub (Real.exp (-c * (t₁ - s))), mul_one, ← Real.exp_add]; congr 2; ring
      rw [hfac]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
        (Real.exp_le_one_iff.mpr (by nlinarith))).trans (by
        linarith [Real.add_one_le_exp (-(c * (t₂ - t₁)))])
    have hpt : |(t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) -
        (t₁ - s) ^ a * Real.exp (-c * (t₁ - s))| ≤
        ((t₁ - s) ^ a - (t₂ - s) ^ a) + c * (t₂ - t₁) * (t₁ - s) ^ a := by
      have hsp : (t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) -
          (t₁ - s) ^ a * Real.exp (-c * (t₁ - s)) =
          ((t₂ - s) ^ a - (t₁ - s) ^ a) * Real.exp (-c * (t₂ - s)) +
          (t₁ - s) ^ a * (Real.exp (-c * (t₂ - s)) - Real.exp (-c * (t₁ - s))) := by ring
      rw [hsp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos ht₁s _),
        abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
      exact add_le_add
        (mul_le_of_le_one_right (sub_nonneg.mpr hmono) (Real.exp_le_one_iff.mpr (by nlinarith)))
        ((mul_le_mul_of_nonneg_left hexp_diff (Real.rpow_nonneg ht₁s.le _)).trans_eq (mul_comm _ _))
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right hpt (abs_nonneg _)).trans_eq (by ring)
  have hterm1 : ∫ s in Ioo 0 t₁, ((t₁ - s) ^ a - (t₂ - s) ^ a) * |g s| ≤
      K₁ * (t₂ - t₁) ^ (a + 1 - 1 / p) * (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) :=
    rpow_sub_rpow_integral_bound hp ha_lo ha_hi ht₁0 ht₁T h12 hg_meas hg_lp
  have hterm2 : c * (t₂ - t₁) * ∫ s in Ioo 0 t₁, (t₁ - s) ^ a * |g s| ≤
      c * K₁ * T * (t₂ - t₁) ^ (a + 1 - 1 / p) * (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) := by
    have h0t := (holder_rpow_Ioo_bound hp ha_lo le_rfl ht₁0 ht₁T (fun s _ ↦ abs_nonneg (g s))
      (continuous_abs.comp_aestronglyMeasurable hg_meas) hg_lp).2
    rw [sub_zero] at h0t
    have hprod_le : (t₂ - t₁) * t₁ ^ (a + 1 - 1 / p) ≤ T * (t₂ - t₁) ^ (a + 1 - 1 / p) := by
      rcases h12.eq_or_lt with rfl | h12_lt
      · rw [sub_self, Real.zero_rpow hθ.ne', zero_mul, mul_zero]
      have h1m : 0 ≤ 1 - (a + 1 - 1 / p) := by linarith [show 0 < 1 / p by positivity]
      calc (t₂ - t₁) * t₁ ^ (a + 1 - 1 / p)
          = (t₂ - t₁) ^ (a + 1 - 1 / p) * ((t₂ - t₁) ^ (1 - (a + 1 - 1 / p)) *
              t₁ ^ (a + 1 - 1 / p)) := by
            rw [← mul_assoc, ← Real.rpow_add (sub_pos.mpr h12_lt), add_sub_cancel, Real.rpow_one]
        _ ≤ (t₂ - t₁) ^ (a + 1 - 1 / p) * (T ^ (1 - (a + 1 - 1 / p)) * T ^ (a + 1 - 1 / p)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul
              (Real.rpow_le_rpow (sub_nonneg.mpr h12) (by linarith) h1m)
              (Real.rpow_le_rpow ht₁0 ht₁T hθ.le) (Real.rpow_nonneg ht₁0 _) (by positivity))
              (Real.rpow_nonneg (sub_nonneg.mpr h12) _)
        _ = T * (t₂ - t₁) ^ (a + 1 - 1 / p) := by
            rw [← Real.rpow_add hT, sub_add_cancel, Real.rpow_one, mul_comm]
    calc c * (t₂ - t₁) * ∫ s in Ioo 0 t₁, (t₁ - s) ^ a * |g s|
        ≤ c * (t₂ - t₁) * (K₁ * t₁ ^ (a + 1 - 1 / p) * (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left (h0t.trans_eq (by dsimp [K₁, q]; ring))
            (mul_nonneg hc (sub_nonneg.mpr h12))
      _ = c * K₁ * ((t₂ - t₁) * t₁ ^ (a + 1 - 1 / p)) * (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) := by
          ring
      _ ≤ c * K₁ * (T * (t₂ - t₁) ^ (a + 1 - 1 / p)) * (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by positivity)) hI_nn
      _ = c * K₁ * T * (t₂ - t₁) ^ (a + 1 - 1 / p) * (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) := by
          ring
  calc |(∫ s in Ioo 0 t₁, ((t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) * g s -
            (t₁ - s) ^ a * Real.exp (-c * (t₁ - s)) * g s)) +
          (∫ s in Ioo t₁ t₂, (t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) * g s)|
      ≤ |∫ s in Ioo 0 t₁, ((t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) * g s -
            (t₁ - s) ^ a * Real.exp (-c * (t₁ - s)) * g s)| +
        |∫ s in Ioo t₁ t₂, (t₂ - s) ^ a * Real.exp (-c * (t₂ - s)) * g s| := abs_add_le _ _
    _ ≤ C * (t₂ - t₁) ^ (a + 1 - 1 / p) * (∫ s in Ioo 0 T, |g s| ^ p) ^ (1 / p) := by
        dsimp [C]; linarith

end ScalarKernelBounds

/-! ### 2. Mode Equicontinuity, Tail Bounds, and Integrability -/

section GalerkinAndIntegrability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma spectral_mode_equicont_bound (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) {a ν p T lam : ℝ} (hp : 1 < p) (hν0 : 0 ≤ ν) (ha_hi : a ≤ 0)
    (haν : -(1 - 1 / p) < a - ν) (hT : 0 < T) (hlam : 0 ≤ lam) (k : ℕ) :
    ∃ Ck > 0, ∀ {f : ℝ → H},
      AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
      IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume →
      ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T, t₁ ≤ t₂ →
        |(ev k) ^ ν * (∫ s in Ioo 0 t₂, (t₂ - s) ^ a * Real.exp (-(ev k + lam) * (t₂ - s)) *
            b.repr (f s) k) -
         (ev k) ^ ν * (∫ s in Ioo 0 t₁, (t₁ - s) ^ a * Real.exp (-(ev k + lam) * (t₁ - s)) *
            b.repr (f s) k)| ≤
        Ck * (t₂ - t₁) ^ (a + 1 - 1 / p) * (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨Ck, hCk, hbd⟩ := scalar_conv_equicont_bound (c := ev k + lam) hp (by linarith) ha_hi hT
    (add_nonneg (hev k) hlam)
  have hev_nn : 0 ≤ (ev k) ^ ν := Real.rpow_nonneg (hev k) ν
  refine ⟨((ev k) ^ ν + 1) * Ck, by positivity, fun {f} hf_meas hf_lp t₁ ht₁ t₂ ht₂ h12 ↦ ?_⟩
  have hgk_meas : AEStronglyMeasurable (fun s ↦ b.repr (f s) k) (volume.restrict (Ioo 0 T)) :=
    ((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable hf_meas).congr
      (Filter.Eventually.of_forall fun s ↦ by simp [innerSL_apply_apply, b.repr_apply_apply])
  have hgk_le : ∀ s, |b.repr (f s) k| ≤ ‖f s‖ := fun s ↦ by
    rw [b.repr_apply_apply]
    simpa [Real.norm_eq_abs, b.orthonormal.1 k] using norm_inner_le_norm (𝕜 := ℝ) (b k) (f s)
  have hgk_lp : IntegrableOn (fun s ↦ |b.repr (f s) k| ^ p) (Ioo 0 T) volume :=
    hf_lp.mono' ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable hgk_meas))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hgk_le s) hp0.le)
  have hint_le : (∫ s in Ioo 0 T, |b.repr (f s) k| ^ p) ^ (1 / p) ≤
      (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
      Real.rpow_nonneg (abs_nonneg (b.repr (f s) k)) _)
      (setIntegral_mono_on hgk_lp hf_lp measurableSet_Ioo
        fun s _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hgk_le s) hp0.le) (by positivity)
  rw [← mul_sub, abs_mul, abs_of_nonneg hev_nn]
  calc (ev k) ^ ν * |(∫ s in Ioo 0 t₂, (t₂ - s) ^ a * Real.exp (-(ev k + lam) * (t₂ - s)) *
          b.repr (f s) k) -
        (∫ s in Ioo 0 t₁, (t₁ - s) ^ a * Real.exp (-(ev k + lam) * (t₁ - s)) * b.repr (f s) k)|
      ≤ (ev k) ^ ν * (Ck * (t₂ - t₁) ^ (a + 1 - 1 / p) *
          (∫ s in Ioo 0 T, |b.repr (f s) k| ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (hbd hgk_meas hgk_lp t₁ ht₁ t₂ ht₂ h12) hev_nn
    _ ≤ (ev k) ^ ν * (Ck * (t₂ - t₁) ^ (a + 1 - 1 / p) *
          (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le
          (mul_nonneg hCk.le (Real.rpow_nonneg (sub_nonneg.mpr h12) _))) hev_nn
    _ ≤ ((ev k) ^ ν + 1) * Ck * (t₂ - t₁) ^ (a + 1 - 1 / p) *
          (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hCk.le)
          (Real.rpow_nonneg (sub_nonneg.mpr h12) _))
          (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
            Real.rpow_nonneg (norm_nonneg (f s)) _) _)

private lemma spectral_tail_uniform_small (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (htend : Tendsto ev atTop atTop) {a ν p T : ℝ} (hp : 1 < p) (haν : -(1 - 1 / p) < a - ν)
    (hT : 0 < T) (Op : (ℝ → H) → ℝ → H)
    (htail_bound : ∀ {f : ℝ → H}, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
      IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume →
      ∀ (N : ℕ) {μ : ℝ}, 0 < μ → (∀ k ≥ N, μ ≤ ev k) →
      ∀ {δ : ℝ}, 0 < δ → -(1 - 1 / p) < a - ν - δ → ∀ t ∈ Icc (0 : ℝ) T,
        ‖Op f t - b.galerkinProj N (Op f t)‖ ≤
          μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (ν + δ) *
          (T ^ (a - ν - δ + 1 - 1 / p) / ((a - ν - δ) * (p / (p - 1)) + 1) ^ (1 - 1 / p)) *
          (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p))
    {M_int ε : ℝ} (hM : 0 ≤ M_int) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {f : ℝ → H}, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
      IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume →
      (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) ≤ M_int →
      ∀ t ∈ Icc (0 : ℝ) T, ‖Op f t - b.galerkinProj N (Op f t)‖ < ε := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let δ : ℝ := (a - ν + (1 - 1 / p)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have haνδ : -(1 - 1 / p) < a - ν - δ := by dsimp [δ]; linarith
  let Ktail : ℝ := HilbertBasis.spectralSmoothingConst (ν + δ) *
    (T ^ (a - ν - δ + 1 - 1 / p) / ((a - ν - δ) * (p / (p - 1)) + 1) ^ (1 - 1 / p))
  have hKtail_nn : 0 ≤ Ktail := by
    dsimp [Ktail]
    have hq_pos : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
    have h1p : 1 - 1 / p = 1 / (p / (p - 1)) := by field_simp [hp0.ne', (sub_pos.mpr hp).ne']
    have haq_pos : 0 < (a - ν - δ) * (p / (p - 1)) + 1 := by
      have : -(1 - 1 / p) * (p / (p - 1)) = -1 := by
        rw [neg_mul, h1p, one_div, inv_mul_cancel₀ hq_pos.ne']
      nlinarith [mul_lt_mul_of_pos_right haνδ hq_pos]
    exact mul_nonneg (HilbertBasis.spectralSmoothingConst_nonneg _)
      (div_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg haq_pos.le _))
  let B_fac : ℝ := Ktail * M_int + 1
  have hB : 0 < B_fac := by have : 0 ≤ Ktail * M_int := mul_nonneg hKtail_nn hM; linarith
  let μ : ℝ := max 1 ((2 * B_fac / ε) ^ (1 / δ))
  have hμ : 0 < μ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htend μ)
  refine ⟨N, fun {f} hf_meas hf_lp hfM t ht ↦ ?_⟩
  have h1 := htail_bound hf_meas hf_lp N hμ hN hδ haνδ t ht
  have hμ_inv : μ ^ (-δ) ≤ ε / (2 * B_fac) := by
    have hge : (2 * B_fac / ε) ^ (1 / δ) ≤ μ := le_max_right _ _
    have hpos : 0 < (2 * B_fac / ε) ^ (1 / δ) := Real.rpow_pos_of_pos (div_pos (by linarith) hε) _
    have hle := Real.rpow_le_rpow_of_nonpos hpos hge (neg_nonpos.mpr hδ.le)
    rw [← Real.rpow_mul (div_pos (by linarith) hε).le,
      show 1 / δ * -δ = -1 by field_simp [hδ.ne'], Real.rpow_neg_one, inv_div] at hle
    exact hle
  calc ‖Op f t - b.galerkinProj N (Op f t)‖
      ≤ μ ^ (-δ) * Ktail * (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) := by
          simpa only [Ktail, mul_assoc] using h1
    _ ≤ (ε / (2 * B_fac)) * (Ktail * M_int) := by
          rw [mul_assoc]
          exact mul_le_mul hμ_inv (mul_le_mul_of_nonneg_left hfM hKtail_nn)
            (mul_nonneg hKtail_nn (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo
              fun s _ ↦ Real.rpow_nonneg (norm_nonneg (f s)) _) _)) (by positivity)
    _ < (ε / (2 * B_fac)) * B_fac :=
          mul_lt_mul_of_pos_left (by dsimp [B_fac]; linarith) (by positivity)
    _ = ε / 2 := by field_simp [hB.ne']
    _ < ε := half_lt_self hε

private lemma factorizationOp_integrableOn (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) {p η T lam : ℝ} (hp : 1 < p) (hη0 : 1 / p < η) (hlam : 0 ≤ lam)
    {f : ℝ → H} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    IntegrableOn (fun s ↦ (t - s) ^ (η - 1) •
      (Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s)))
      (Ioo 0 t) volume := by
  rcases ht with ⟨ht0, htT⟩
  have hdom_int := (holder_rpow_Ioo_bound hp (by linarith : -(1 - 1 / p) < η - 1) le_rfl ht0 htT
    (fun s _ ↦ norm_nonneg (f s)) hf_meas.norm hf_lp).1
  refine hdom_int.mono' ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  · refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N s ↦ (t - s) ^ (η - 1) •
      (Real.exp (-lam * (t - s)) • ∑ k ∈ Finset.range N,
        (Real.exp (-ev k * max (t - s) 0) * b.repr (f s) k) • b k))
      (fun N ↦ (Measurable.aestronglyMeasurable (by fun_prop)).smul
        ((Measurable.aestronglyMeasurable (by fun_prop)).smul
          (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
            ((Measurable.aestronglyMeasurable (by fun_prop)).mul
              (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable
                (hf_meas.mono_set (Ioo_subset_Ioo_right htT))).congr
                (Filter.Eventually.of_forall fun s ↦ by
                  simp [innerSL_apply_apply, b.repr_apply_apply]))).smul
              aestronglyMeasurable_const))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    refine (((b.tendsto_galerkinProj _).const_smul _).const_smul _).congr fun N ↦ ?_
    congr 2; rw [b.galerkinProj_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [b.repr_spectralSemigroupOp]
  · have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    have hexp : Real.exp (-lam * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsem : ‖b.spectralSemigroupOp ev hev (t - s) (f s)‖ ≤ ‖f s‖ := by
      calc ‖b.spectralSemigroupOp ev hev (t - s) (f s)‖
          ≤ ‖b.spectralSemigroupOp ev hev (t - s)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖f s‖ := mul_le_mul_of_nonneg_right
            (b.norm_spectralSemigroupOp_le_one ev hev (t - s)) (norm_nonneg (f s))
        _ = ‖f s‖ := one_mul _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) hexp).trans hsem)
      (Real.rpow_nonneg hts _)

private lemma burgersConvOp_integrableOn (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) {ϑ p T lam : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hp : 1 / (1 - ϑ) < p)
    (hlam : 0 ≤ lam) {f : ℝ → H} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    IntegrableOn (fun s ↦ if hs : s < t then
      Real.exp (-lam * (t - s)) •
        b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s) else 0)
      (Ioo 0 t) volume := by
  rcases ht with ⟨ht0, htT⟩
  have h1ϑ : 0 < 1 - ϑ := sub_pos.mpr hϑ.2
  have hp1 : 1 < p := ((one_lt_div h1ϑ).mpr (by linarith [hϑ.1])).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hϑ_cond : -(1 - 1 / p) < -ϑ := by
    have h1 : 1 / p < 1 - ϑ := (div_lt_iff₀ hp0).mpr (by
      have := (div_lt_iff₀ h1ϑ).mp hp; linarith)
    linarith
  have hdom_int := (holder_rpow_Ioo_bound hp1 hϑ_cond le_rfl ht0 htT
    (fun s _ ↦ norm_nonneg (f s)) hf_meas.norm hf_lp).1.const_mul ((ϑ / Real.exp 1) ^ ϑ)
  refine hdom_int.mono' ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  · refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N s ↦ Real.exp (-lam * (t - s)) •
      ∑ k ∈ Finset.range N, ((ev k) ^ ϑ * Real.exp (-ev k * (t - s)) * b.repr (f s) k) • b k)
      (fun N ↦ (Measurable.aestronglyMeasurable (by fun_prop)).smul
        (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          ((Measurable.aestronglyMeasurable (by fun_prop)).mul
            (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable
              (hf_meas.mono_set (Ioo_subset_Ioo_right htT))).congr
              (Filter.Eventually.of_forall fun s ↦ by
                simp [innerSL_apply_apply, b.repr_apply_apply]))).smul
            aestronglyMeasurable_const)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨_, hst⟩
    simp only [hst, ↓reduceDIte]
    refine ((b.tendsto_galerkinProj _).const_smul _).congr fun N ↦ ?_
    congr 1; rw [b.galerkinProj_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ.1.le (t - s) (sub_pos.mpr hst)]
  · simp only [hs.2, ↓reduceDIte, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hexp : Real.exp (-lam * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact ((mul_le_of_le_one_left (norm_nonneg _) hexp).trans
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_spectralWeightedSemigroup_le_exact b hev hϑ hts) (norm_nonneg _)))).trans_eq
      (by ring)

private lemma norm_sub_le_three {E : Type*} [SeminormedAddCommGroup E] (x y x' y' : E) :
    ‖x - y‖ ≤ ‖x - x'‖ + ‖x' - y'‖ + ‖y - y'‖ := by
  have h1 := norm_add_le (x - x') (x' - y)
  have h2 := norm_add_le (x' - y') (y' - y)
  rw [sub_add_sub_cancel] at h1 h2
  rw [norm_sub_rev y y']
  linarith

private lemma totallyBounded_galerkinSubspace_inter_closedBall (b : HilbertBasis ℕ ℝ H)
    (N : ℕ) (r : ℝ) :
    TotallyBounded ((b.galerkinSubspace N : Set H) ∩ Metric.closedBall (0 : H) r) := by
  have hcp : IsCompact (Metric.closedBall (0 : b.galerkinSubspace N) r) :=
    isCompact_closedBall _ _
  have him : (b.galerkinSubspace N).subtype ''
      Metric.closedBall (0 : b.galerkinSubspace N) r =
      (b.galerkinSubspace N : Set H) ∩ Metric.closedBall (0 : H) r := by
    ext x; constructor
    · rintro ⟨⟨y, hy⟩, hball, rfl⟩
      exact ⟨hy, by simpa [Metric.mem_closedBall] using hball⟩
    · rintro ⟨hx, hball⟩
      exact ⟨⟨x, hx⟩, by simpa [Metric.mem_closedBall] using hball, rfl⟩
  exact (him ▸ hcp.image (b.galerkinSubspace N).subtypeL.continuous).totallyBounded

end GalerkinAndIntegrability

/-! ### 3. Continuity and Arzelà–Ascoli Compactness of `factorizationOp` and `burgersConvOp` -/

section CompleteHilbertCompactness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma spectral_conv_compact_core (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) (htend : Tendsto ev atTop atTop) {a ν p T lam : ℝ}
    (hp : 1 < p) (hν0 : 0 ≤ ν) (ha_hi : a ≤ 0) (haν : -(1 - 1 / p) < a - ν)
    (hT : 0 < T) (hlam : 0 ≤ lam) (Op : (ℝ → H) → ℝ → H)
    (hgal_eq : ∀ {f : ℝ → H}, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
      IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume → ∀ (N : ℕ), ∀ t ∈ Icc (0 : ℝ) T,
      b.galerkinProj N (Op f t) = ∑ k ∈ Finset.range N,
        ((ev k) ^ ν * ∫ s in Ioo 0 t,
          (t - s) ^ a * Real.exp (-(ev k + lam) * (t - s)) * b.repr (f s) k) • b k)
    (htail_bound : ∀ {f : ℝ → H}, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
      IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume →
      ∀ (N : ℕ) {μ : ℝ}, 0 < μ → (∀ k ≥ N, μ ≤ ev k) →
      ∀ {δ : ℝ}, 0 < δ → -(1 - 1 / p) < a - ν - δ → ∀ t ∈ Icc (0 : ℝ) T,
        ‖Op f t - b.galerkinProj N (Op f t)‖ ≤
          μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (ν + δ) *
          (T ^ (a - ν - δ + 1 - 1 / p) / ((a - ν - δ) * (p / (p - 1)) + 1) ^ (1 - 1 / p)) *
          (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p)) :
    (∀ {f : ℝ → H}, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
      IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume → ContinuousOn (Op f) (Icc 0 T)) ∧
    (∀ {R : ℝ}, 0 < R → IsCompact (closure {γ : C(Icc (0 : ℝ) T, H) |
      ∃ f : ℝ → H, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) ∧
        IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume ∧
        (∫ s in Ioo 0 T, ‖f s‖ ^ p) ≤ R ∧ ∀ t : Icc (0 : ℝ) T, γ t = Op f t.1})) := by
  have hθ : 0 < a + 1 - 1 / p := by linarith
  choose Ck hCk_pos hCk_bd using
    spectral_mode_equicont_bound b hev hp hν0 ha_hi haν hT hlam
  have hgal_holder : ∀ (N : ℕ) {f : ℝ → H}, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
      IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume →
      ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
        ‖b.galerkinProj N (Op f t₂) - b.galerkinProj N (Op f t₁)‖ ≤
          (∑ k ∈ Finset.range N, Ck k) * |t₂ - t₁| ^ (a + 1 - 1 / p) *
            (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) := fun N {f} hf_meas hf_lp t₁ ht₁ t₂ ht₂ ↦ by
    have hstep : ∀ s₁ ∈ Icc (0 : ℝ) T, ∀ s₂ ∈ Icc (0 : ℝ) T, s₁ ≤ s₂ →
        ‖b.galerkinProj N (Op f s₂) - b.galerkinProj N (Op f s₁)‖ ≤
          (∑ k ∈ Finset.range N, Ck k) * (s₂ - s₁) ^ (a + 1 - 1 / p) *
            (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
      rw [hgal_eq hf_meas hf_lp N s₂ hs₂, hgal_eq hf_meas hf_lp N s₁ hs₁, ← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range N, (((ev k) ^ ν * ∫ s in Ioo 0 s₂, _) • b k -
              ((ev k) ^ ν * ∫ s in Ioo 0 s₁, _) • b k)‖
          ≤ ∑ k ∈ Finset.range N, ‖(((ev k) ^ ν * ∫ s in Ioo 0 s₂, _) -
              ((ev k) ^ ν * ∫ s in Ioo 0 s₁, _)) • b k‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by rw [sub_smul])
        _ ≤ ∑ k ∈ Finset.range N, Ck k * (s₂ - s₁) ^ (a + 1 - 1 / p) *
              (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 k, mul_one]
            exact hCk_bd k hf_meas hf_lp s₁ hs₁ s₂ hs₂ h12
        _ = (∑ k ∈ Finset.range N, Ck k) * (s₂ - s₁) ^ (a + 1 - 1 / p) *
              (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) := by simp_rw [← Finset.sum_mul]
    rcases le_total t₁ t₂ with h12 | h21
    · rw [abs_of_nonneg (sub_nonneg.mpr h12)]; exact hstep t₁ ht₁ t₂ ht₂ h12
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hstep t₂ ht₂ t₁ ht₁ h21
  have htail_small : ∀ {M_int ε : ℝ}, 0 ≤ M_int → 0 < ε → ∃ N : ℕ,
      ∀ {f : ℝ → H}, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
        IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume →
        (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) ≤ M_int →
        ∀ t ∈ Icc (0 : ℝ) T, ‖Op f t - b.galerkinProj N (Op f t)‖ < ε :=
    fun hM hε ↦ spectral_tail_uniform_small b htend hp haν hT Op htail_bound hM hε
  refine ⟨fun {f} hf_meas hf_lp ↦ ?_, fun {R} hR ↦ ?_⟩
  · rw [Metric.continuousOn_iff]
    intro t₁ ht₁ ε hε
    let I_f : ℝ := (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p)
    have hI_nn : 0 ≤ I_f := Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
      Real.rpow_nonneg (norm_nonneg (f s)) _) _
    obtain ⟨N, hN⟩ := htail_small hI_nn (show 0 < ε / 3 by linarith)
    let M : ℝ := (∑ k ∈ Finset.range N, Ck k) * I_f + 1
    have hM : 0 < M := by
      have : 0 ≤ (∑ k ∈ Finset.range N, Ck k) * I_f :=
        mul_nonneg (Finset.sum_nonneg fun k _ ↦ (hCk_pos k).le) hI_nn
      linarith
    refine ⟨((ε / 3) / M) ^ (1 / (a + 1 - 1 / p)),
      Real.rpow_pos_of_pos (div_pos (by linarith) hM) _, fun t₂ ht₂ hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    rw [Real.norm_eq_abs] at hdist
    have h1 := hN hf_meas hf_lp le_rfl t₂ ht₂
    have h3 := hN hf_meas hf_lp le_rfl t₁ ht₁
    have h2 : ‖b.galerkinProj N (Op f t₂) - b.galerkinProj N (Op f t₁)‖ < ε / 3 := by
      calc ‖b.galerkinProj N (Op f t₂) - b.galerkinProj N (Op f t₁)‖
          ≤ M * |t₂ - t₁| ^ (a + 1 - 1 / p) :=
            (hgal_holder N hf_meas hf_lp t₁ ht₁ t₂ ht₂).trans (by
              have : (∑ k ∈ Finset.range N, Ck k) * I_f ≤ M := by dsimp [M]; linarith
              dsimp [I_f] at this
              nlinarith [Real.rpow_nonneg (abs_nonneg (t₂ - t₁)) (a + 1 - 1 / p)])
        _ < M * (((ε / 3) / M) ^ (1 / (a + 1 - 1 / p))) ^ (a + 1 - 1 / p) :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _) hdist hθ) hM
        _ = ε / 3 := by
            rw [← Real.rpow_mul (div_pos (by linarith) hM).le, one_div_mul_cancel hθ.ne',
              Real.rpow_one, mul_div_cancel₀ _ hM.ne']
    linarith [norm_sub_le_three (Op f t₂) (Op f t₁)
      (b.galerkinProj N (Op f t₂)) (b.galerkinProj N (Op f t₁))]
  · refine ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded (D := Set.univ)
      dense_univ ?_ fun t _ ↦ ?_
    · intro t₁; rw [Metric.equicontinuousAt_iff]; intro ε hε
      obtain ⟨N, hN⟩ := htail_small (M_int := R ^ (1 / p)) (Real.rpow_nonneg hR.le _)
        (show 0 < ε / 3 by linarith)
      let M : ℝ := (∑ k ∈ Finset.range N, Ck k) * R ^ (1 / p) + 1
      have hM : 0 < M := by
        have : 0 ≤ (∑ k ∈ Finset.range N, Ck k) * R ^ (1 / p) :=
          mul_nonneg (Finset.sum_nonneg fun k _ ↦ (hCk_pos k).le) (Real.rpow_nonneg hR.le _)
        linarith
      refine ⟨((ε / 3) / M) ^ (1 / (a + 1 - 1 / p)),
        Real.rpow_pos_of_pos (div_pos (by linarith) hM) _, fun t₂ hdist ⟨γ, hγ⟩ ↦ ?_⟩
      obtain ⟨f, hf_meas, hf_lp, hfR, hγ_eq⟩ := hγ
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hfR_pow : (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) ≤ R ^ (1 / p) :=
        Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
          Real.rpow_nonneg (norm_nonneg (f s)) _) hfR (by positivity)
      rw [Subtype.dist_eq, Real.dist_eq] at hdist
      rw [dist_eq_norm, hγ_eq t₁, hγ_eq t₂]
      have h1 := hN hf_meas hf_lp hfR_pow t₁.1 t₁.2
      have h3 := hN hf_meas hf_lp hfR_pow t₂.1 t₂.2
      have h2 : ‖b.galerkinProj N (Op f t₁.1) - b.galerkinProj N (Op f t₂.1)‖ < ε / 3 := by
        calc ‖b.galerkinProj N (Op f t₁.1) - b.galerkinProj N (Op f t₂.1)‖
            ≤ (∑ k ∈ Finset.range N, Ck k) * |t₁.1 - t₂.1| ^ (a + 1 - 1 / p) *
                (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) :=
              hgal_holder N hf_meas hf_lp t₂.1 t₂.2 t₁.1 t₁.2
          _ ≤ M * |t₂.1 - t₁.1| ^ (a + 1 - 1 / p) := by
              rw [abs_sub_comm]
              have hle :
                  (∑ k ∈ Finset.range N, Ck k) * (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) ≤ M := by
                have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, Ck k :=
                  Finset.sum_nonneg fun k _ ↦ (hCk_pos k).le
                have := mul_le_mul_of_nonneg_left hfR_pow hsum_nn
                dsimp [M]; linarith
              nlinarith [Real.rpow_nonneg (abs_nonneg (t₂.1 - t₁.1)) (a + 1 - 1 / p)]
          _ < M * (((ε / 3) / M) ^ (1 / (a + 1 - 1 / p))) ^ (a + 1 - 1 / p) :=
              mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _) hdist hθ) hM
          _ = ε / 3 := by
              rw [← Real.rpow_mul (div_pos (by linarith) hM).le, one_div_mul_cancel hθ.ne',
                Real.rpow_one, mul_div_cancel₀ _ hM.ne']
      linarith [norm_sub_le_three (Op f t₁.1) (Op f t₂.1)
        (b.galerkinProj N (Op f t₁.1)) (b.galerkinProj N (Op f t₂.1))]
    · rw [Metric.totallyBounded_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := htail_small (M_int := R ^ (1 / p)) (Real.rpow_nonneg hR.le _)
        (half_pos hε)
      let M_pt : ℝ := (∑ k ∈ Finset.range N, Ck k) * T ^ (a + 1 - 1 / p) * R ^ (1 / p)
      let K_fin : Set H := (b.galerkinSubspace N : Set H) ∩ Metric.closedBall (0 : H) M_pt
      obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp
        (totallyBounded_galerkinSubspace_inter_closedBall b N M_pt) (ε / 2) (half_pos hε)
      refine ⟨F, hF_fin, ?_⟩
      rintro _ ⟨γ, ⟨f, hf_meas, hf_lp, hfR, hγ_eq⟩, rfl⟩
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hfR_pow : (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p) ≤ R ^ (1 / p) :=
        Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
          Real.rpow_nonneg (norm_nonneg (f s)) _) hfR (by positivity)
      have hgal0 : b.galerkinProj N (Op f 0) = 0 := by
        rw [hgal_eq hf_meas hf_lp N 0 ⟨le_rfl, hT.le⟩]; simp
      have hgal_mem : b.galerkinProj N (Op f t.1) ∈ K_fin := by
        refine ⟨b.galerkinProj_mem_galerkinSubspace N _, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h0 := hgal_holder N hf_meas hf_lp 0 ⟨le_rfl, hT.le⟩ t.1 t.2
        rw [hgal0, sub_zero, sub_zero, abs_of_nonneg t.2.1] at h0
        exact h0.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow t.2.1 t.2.2 hθ.le) (Finset.sum_nonneg fun k _ ↦ (hCk_pos k).le))
          hfR_pow (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
            Real.rpow_nonneg (norm_nonneg (f s)) _) _) (mul_nonneg
            (Finset.sum_nonneg fun k _ ↦ (hCk_pos k).le) (Real.rpow_nonneg hT.le _)))
      obtain ⟨y, hyF, hball⟩ := Set.mem_iUnion₂.mp (hF_cov hgal_mem)
      refine Set.mem_iUnion₂.mpr ⟨y, hyF, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
      dsimp only
      rw [hγ_eq t]
      have htail := hN hf_meas hf_lp hfR_pow t.1 t.2
      have htri : ‖Op f t.1 - y‖ ≤ ‖Op f t.1 - b.galerkinProj N (Op f t.1)‖ +
          ‖b.galerkinProj N (Op f t.1) - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (Op f t.1 - b.galerkinProj N (Op f t.1))
          (b.galerkinProj N (Op f t.1) - y)
      linarith

private lemma factorizationOp_galerkin_and_tail (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) {p η T lam : ℝ} (hp : 1 < p) (hη0 : 1 / p < η) (hlam : 0 ≤ lam)
    {f : ℝ → H} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    (∀ (N : ℕ), ∀ t ∈ Icc (0 : ℝ) T,
      b.galerkinProj N (factorizationOp b ev hev η lam f t) = ∑ k ∈ Finset.range N,
        ((ev k) ^ (0 : ℝ) * ∫ s in Ioo 0 t,
          (t - s) ^ (η - 1) * Real.exp (-(ev k + lam) * (t - s)) * b.repr (f s) k) • b k) ∧
    (∀ (N : ℕ) {μ : ℝ}, 0 < μ → (∀ k ≥ N, μ ≤ ev k) →
      ∀ {δ : ℝ}, 0 < δ → -(1 - 1 / p) < (η - 1) - 0 - δ → ∀ t ∈ Icc (0 : ℝ) T,
        ‖factorizationOp b ev hev η lam f t -
          b.galerkinProj N (factorizationOp b ev hev η lam f t)‖ ≤
          μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (0 + δ) *
          (T ^ ((η - 1) - 0 - δ + 1 - 1 / p) /
            (((η - 1) - 0 - δ) * (p / (p - 1)) + 1) ^ (1 - 1 / p)) *
          (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p)) := by
  have hint_fn : ∀ t ∈ Icc (0 : ℝ) T, IntegrableOn (fun s ↦ (t - s) ^ (η - 1) •
      (Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s)))
      (Ioo 0 t) volume := fun t ht ↦
    factorizationOp_integrableOn b hev hp hη0 hlam hf_meas hf_lp ht
  constructor
  · intro N t ht
    rw [factorizationOp_apply, b.galerkinProj_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • b k) ?_
    have hcomm := (innerSL ℝ (b k)).integral_comp_comm (hint_fn t ht)
    rw [Real.rpow_zero, one_mul, b.repr_apply_apply, ← innerSL_apply_apply ℝ (b k), ← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts := sub_nonneg.mpr hs.2.le
    have hexp_eq : Real.exp (-lam * (t - s)) * Real.exp (-ev k * max (t - s) 0) =
        Real.exp (-(ev k + lam) * (t - s)) := by
      rw [max_eq_left hts, ← Real.exp_add]; congr 1; ring
    simp only [innerSL_apply_apply, real_inner_smul_right]
    rw [← b.repr_apply_apply, b.repr_spectralSemigroupOp]
    calc (t - s) ^ (η - 1) * (Real.exp (-lam * (t - s)) *
            (Real.exp (-ev k * max (t - s) 0) * b.repr (f s) k))
        = (t - s) ^ (η - 1) * (Real.exp (-lam * (t - s)) * Real.exp (-ev k * max (t - s) 0)) *
            b.repr (f s) k := by ring
      _ = (t - s) ^ (η - 1) * Real.exp (-(ev k + lam) * (t - s)) * b.repr (f s) k := by
          rw [hexp_eq]
  · intro N μ hμ hge δ hδ hcond t ⟨ht0, htT⟩
    have hdiff_eq : factorizationOp b ev hev η lam f t -
        b.galerkinProj N (factorizationOp b ev hev η lam f t) =
        ∫ s in Ioo 0 t, (ContinuousLinearMap.id ℝ H - b.galerkinProj N)
          ((t - s) ^ (η - 1) • (Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev hev (t - s) (f s))) := by
      simpa [factorizationOp_apply, sub_apply] using
        ((ContinuousLinearMap.id ℝ H - b.galerkinProj N).integral_comp_comm
          (hint_fn t ⟨ht0, htT⟩)).symm
    rw [hdiff_eq]
    have hC_nn : 0 ≤ μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (0 + δ) :=
      mul_nonneg (Real.rpow_nonneg hμ.le _) (HilbertBasis.spectralSmoothingConst_nonneg _)
    have hdom_int := holder_rpow_Ioo_bound hp (by linarith : -(1 - 1 / p) < η - 1 - δ) le_rfl
      ht0 htT (fun s _ ↦ norm_nonneg (f s)) hf_meas.norm hf_lp
    have hpt : ∀ s ∈ Ioo 0 t,
        ‖(ContinuousLinearMap.id ℝ H - b.galerkinProj N)
          ((t - s) ^ (η - 1) • (Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev hev (t - s) (f s)))‖ ≤
        (μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (0 + δ)) *
          ((t - s) ^ (η - 1 - δ) * ‖f s‖) := fun s hs ↦ by
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _),
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hexp : Real.exp (-lam * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have htail_op : ‖(ContinuousLinearMap.id ℝ H - b.galerkinProj N)
          (b.spectralSemigroupOp ev hev (t - s) (f s))‖ ≤
          μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (0 + δ) * (t - s) ^ (-δ) * ‖f s‖ := by
        have hspec := b.norm_sub_galerkinProj_le_spectralNorm_two_mul hev N hμ hge hδ.le
          (b.inSpectralSpace_spectralSemigroupOp ev hev (by linarith) hts (f s))
        rw [b.spectralNorm_two_mul_spectralSemigroupOp_eq ev hev hδ.le hts (f s)] at hspec
        have hsm := b.norm_spectralWeightedSemigroup_le hev (c := 0) (fun k ↦ hev k) hδ.le hts
        simp only [zero_div, neg_zero, zero_mul, Real.exp_zero, mul_one] at hsm
        have h1 : ‖b.spectralWeightedSemigroup ev hev δ (t - s) hts (f s)‖ ≤
            HilbertBasis.spectralSmoothingConst δ * (t - s) ^ (-δ) * ‖f s‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hsm (norm_nonneg _))
        simpa [sub_apply, zero_add, mul_assoc] using
          hspec.trans (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hμ.le _))
      have hrpow_add : (t - s) ^ (η - 1) * (t - s) ^ (-δ) = (t - s) ^ (η - 1 - δ) :=
        (Real.rpow_add hts (η - 1) (-δ)).symm
      calc (t - s) ^ (η - 1) * (Real.exp (-lam * (t - s)) *
              ‖(ContinuousLinearMap.id ℝ H - b.galerkinProj N)
                (b.spectralSemigroupOp ev hev (t - s) (f s))‖)
          ≤ (t - s) ^ (η - 1) * (μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (0 + δ) *
              (t - s) ^ (-δ) * ‖f s‖) :=
            mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hexp).trans htail_op)
              (Real.rpow_nonneg hts.le _)
        _ = (μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (0 + δ)) *
              (((t - s) ^ (η - 1) * (t - s) ^ (-δ)) * ‖f s‖) := by ring
        _ = (μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (0 + δ)) *
              ((t - s) ^ (η - 1 - δ) * ‖f s‖) := by rw [hrpow_add]
    have hnorm_le := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      ((ContinuousLinearMap.id ℝ H - b.galerkinProj N).integrable_comp (hint_fn t ⟨ht0, htT⟩)).norm
      (hdom_int.1.const_mul _) measurableSet_Ioo hpt)
    rw [integral_const_mul] at hnorm_le
    have ht_le : t ^ (η - 1 - δ + 1 - 1 / p) ≤ T ^ (η - 1 - δ + 1 - 1 / p) :=
      Real.rpow_le_rpow ht0 htT (by linarith)
    refine hnorm_le.trans ((mul_le_mul_of_nonneg_left hdom_int.2 hC_nn).trans ?_)
    rw [sub_zero]
    have hq_pos : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
    have h1p : 1 - 1 / p = 1 / (p / (p - 1)) := by
      field_simp [(zero_lt_one.trans hp).ne', (sub_pos.mpr hp).ne']
    have haq_pos : 0 < (η - 1 - δ) * (p / (p - 1)) + 1 := by
      have : -(1 - 1 / p) * (p / (p - 1)) = -1 := by
        rw [neg_mul, h1p, one_div, inv_mul_cancel₀ hq_pos.ne']
      nlinarith [mul_lt_mul_of_pos_right (show -(1 - 1 / p) < η - 1 - δ by linarith) hq_pos]
    simpa only [sub_zero, mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht_le
        (Real.rpow_nonneg haq_pos.le _)) (Real.rpow_nonneg
          (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ Real.rpow_nonneg (norm_nonneg (f s)) _)
          _))
      hC_nn

/-- Continuity of `t ↦ factorizationOp b ev hev η lam f t` on `[0, T]` when `ev k → ∞`, `1 < p`,
`1 / p < η ≤ 1`, `0 < T`, `0 ≤ lam`, and `f ∈ L^p((0, T); H)`. -/
theorem continuousOn_factorizationOp (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    (htend : Tendsto ev atTop atTop) {p η T lam : ℝ} (hp : 1 < p) (hη0 : 1 / p < η)
    (hη1 : η ≤ 1) (hT : 0 < T) (hlam : 0 ≤ lam) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    ContinuousOn (factorizationOp b ev hev η lam f) (Icc 0 T) :=
  (spectral_conv_compact_core b hev htend (a := η - 1) (ν := 0) hp le_rfl (by linarith)
    (by linarith) hT hlam (factorizationOp b ev hev η lam)
    (fun hm hl ↦ (factorizationOp_galerkin_and_tail b hev hp hη0 hlam hm hl).1)
    (fun hm hl ↦ (factorizationOp_galerkin_and_tail b hev hp hη0 hlam hm hl).2)).1 hf_meas hf_lp

/-- Arzelà–Ascoli relative compactness in `C([0, T], H)` of the image of an $L^p((0, T); H)$ ball
under `factorizationOp b ev hev η lam` (for `ev k → ∞`, `1 < p`, `1 / p < η ≤ 1`, `0 < T`,
`0 ≤ lam`, `0 < R`). -/
theorem isCompact_closure_image_factorizationOp (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) (htend : Tendsto ev atTop atTop) {p η T lam R : ℝ}
    (hp : 1 < p) (hη0 : 1 / p < η) (hη1 : η ≤ 1) (hT : 0 < T) (hlam : 0 ≤ lam) (hR : 0 < R) :
    IsCompact (closure {γ : C(Icc (0 : ℝ) T, H) |
      ∃ f : ℝ → H, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) ∧
        IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume ∧
        (∫ s in Ioo 0 T, ‖f s‖ ^ p) ≤ R ∧
        ∀ t : Icc (0 : ℝ) T, γ t = factorizationOp b ev hev η lam f t.1}) :=
  (spectral_conv_compact_core b hev htend (a := η - 1) (ν := 0) hp le_rfl (by linarith)
    (by linarith) hT hlam (factorizationOp b ev hev η lam)
    (fun hm hl ↦ (factorizationOp_galerkin_and_tail b hev hp hη0 hlam hm hl).1)
    (fun hm hl ↦ (factorizationOp_galerkin_and_tail b hev hp hη0 hlam hm hl).2)).2 hR

private lemma burgersConvOp_galerkin_and_tail (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) {ϑ p T lam : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hp : 1 / (1 - ϑ) < p)
    (hlam : 0 ≤ lam) {f : ℝ → H} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    (∀ (N : ℕ), ∀ t ∈ Icc (0 : ℝ) T,
      b.galerkinProj N (burgersConvOp b ev hev ϑ lam f t) = ∑ k ∈ Finset.range N,
        ((ev k) ^ ϑ * ∫ s in Ioo 0 t,
          (t - s) ^ (0 : ℝ) * Real.exp (-(ev k + lam) * (t - s)) * b.repr (f s) k) • b k) ∧
    (∀ (N : ℕ) {μ : ℝ}, 0 < μ → (∀ k ≥ N, μ ≤ ev k) →
      ∀ {δ : ℝ}, 0 < δ → -(1 - 1 / p) < (0 : ℝ) - ϑ - δ → ∀ t ∈ Icc (0 : ℝ) T,
        ‖burgersConvOp b ev hev ϑ lam f t -
          b.galerkinProj N (burgersConvOp b ev hev ϑ lam f t)‖ ≤
          μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (ϑ + δ) *
          (T ^ ((0 : ℝ) - ϑ - δ + 1 - 1 / p) /
            (((0 : ℝ) - ϑ - δ) * (p / (p - 1)) + 1) ^ (1 - 1 / p)) *
          (∫ s in Ioo 0 T, ‖f s‖ ^ p) ^ (1 / p)) := by
  have h1ϑ : 0 < 1 - ϑ := sub_pos.mpr hϑ.2
  have hp1 : 1 < p := ((one_lt_div h1ϑ).mpr (by linarith [hϑ.1])).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hint_fn : ∀ t ∈ Icc (0 : ℝ) T, IntegrableOn (fun s ↦ if hs : s < t then
      Real.exp (-lam * (t - s)) •
        b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s) else 0)
      (Ioo 0 t) volume := fun t ht ↦
    burgersConvOp_integrableOn b hev hϑ hp hlam hf_meas hf_lp ht
  constructor
  · intro N t ht
    rw [burgersConvOp_apply, b.galerkinProj_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • b k) ?_
    have hcomm := (innerSL ℝ (b k)).integral_comp_comm (hint_fn t ht)
    rw [b.repr_apply_apply, ← innerSL_apply_apply ℝ (b k), ← hcomm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hexp_eq : Real.exp (-lam * (t - s)) * Real.exp (-ev k * (t - s)) =
        Real.exp (-(ev k + lam) * (t - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hs.2, ↓reduceDIte, Real.rpow_zero, one_mul, innerSL_apply_apply,
      real_inner_smul_right]
    rw [← b.repr_apply_apply, b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ.1.le (t - s)
      (sub_pos.mpr hs.2)]
    calc Real.exp (-lam * (t - s)) * ((ev k) ^ ϑ * Real.exp (-ev k * (t - s)) * b.repr (f s) k)
        = (ev k) ^ ϑ * (Real.exp (-lam * (t - s)) * Real.exp (-ev k * (t - s))) *
            b.repr (f s) k := by ring
      _ = (ev k) ^ ϑ * (Real.exp (-(ev k + lam) * (t - s)) * b.repr (f s) k) := by
          rw [hexp_eq]; ring
  · intro N μ hμ hge δ hδ hcond t ⟨ht0, htT⟩
    have hϑδ_nn : 0 ≤ ϑ + δ := add_nonneg hϑ.1.le hδ.le
    have hdiff_eq : burgersConvOp b ev hev ϑ lam f t -
        b.galerkinProj N (burgersConvOp b ev hev ϑ lam f t) =
        ∫ s in Ioo 0 t, (ContinuousLinearMap.id ℝ H - b.galerkinProj N)
          (if hs : s < t then Real.exp (-lam * (t - s)) •
            b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s) else 0) := by
      simpa [burgersConvOp_apply, sub_apply] using
        ((ContinuousLinearMap.id ℝ H - b.galerkinProj N).integral_comp_comm
          (hint_fn t ⟨ht0, htT⟩)).symm
    rw [hdiff_eq]
    have hC_nn : 0 ≤ μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (ϑ + δ) :=
      mul_nonneg (Real.rpow_nonneg hμ.le _) (HilbertBasis.spectralSmoothingConst_nonneg _)
    have hdom_int := holder_rpow_Ioo_bound hp1 (by linarith : -(1 - 1 / p) < -(ϑ + δ)) le_rfl
      ht0 htT (fun s _ ↦ norm_nonneg (f s)) hf_meas.norm hf_lp
    have hmult_le : ∀ k, |(if k < N then (0 : ℝ) else (ev k) ^ (-δ))| ≤ μ ^ (-δ) := fun k ↦ by
      split_ifs with hk
      · simp [Real.rpow_nonneg hμ.le]
      · rw [abs_of_nonneg (Real.rpow_nonneg (hev k) _)]
        exact Real.rpow_le_rpow_of_nonpos hμ (hge k (Nat.le_of_not_lt hk)) (neg_nonpos.mpr hδ.le)
    let multBd : ∃ C, ∀ k, |(if k < N then (0 : ℝ) else (ev k) ^ (-δ))| ≤ C := ⟨μ ^ (-δ), hmult_le⟩
    have hpt : ∀ s ∈ Ioo 0 t,
        ‖(ContinuousLinearMap.id ℝ H - b.galerkinProj N) (if hs : s < t then
          Real.exp (-lam * (t - s)) •
            b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s) else 0)‖ ≤
        (μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (ϑ + δ)) *
          ((t - s) ^ (-(ϑ + δ)) * ‖f s‖) := fun s hs ↦ by
      have hts : 0 < t - s := sub_pos.mpr hs.2
      simp only [hs.2, ↓reduceDIte, map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have htail_op : ‖(ContinuousLinearMap.id ℝ H - b.galerkinProj N)
          (b.spectralWeightedSemigroup ev hev ϑ (t - s) hts (f s))‖ ≤
          μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (ϑ + δ) * (t - s) ^ (-(ϑ + δ)) *
            ‖f s‖ := by
        have hcomp : (ContinuousLinearMap.id ℝ H - b.galerkinProj N)
            (b.spectralWeightedSemigroup ev hev ϑ (t - s) hts (f s)) =
            (b.spectralMultiplier (fun k ↦ if k < N then 0 else (ev k) ^ (-δ)) multBd)
              (b.spectralWeightedSemigroup ev hev (ϑ + δ) (t - s) hts (f s)) := by
          apply b.repr.injective; ext k
          have hlhs : (b.repr ((ContinuousLinearMap.id ℝ H - b.galerkinProj N)
              (b.spectralWeightedSemigroup ev hev ϑ (t - s) hts (f s)))) k =
              b.repr (b.spectralWeightedSemigroup ev hev ϑ (t - s) hts (f s)) k -
              b.repr (b.galerkinProj N
                (b.spectralWeightedSemigroup ev hev ϑ (t - s) hts (f s))) k := by
            simp [sub_apply]
          rw [hlhs, b.repr_galerkinProj, b.repr_spectralMultiplier,
            b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ.1.le (t - s) hts,
            b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑδ_nn (t - s) hts]
          by_cases hk : k < N
          · simp [hk]
          · have hevk : 0 < ev k := hμ.trans_le (hge k (Nat.le_of_not_lt hk))
            have hrp : (ev k) ^ ϑ = (ev k) ^ (-δ) * (ev k) ^ (ϑ + δ) := by
              rw [← Real.rpow_add hevk]; congr 1; ring
            simp only [hk, ↓reduceIte, zero_mul, sub_zero]
            rw [hrp]; ring
        rw [hcomp]
        have hm_norm : ‖b.spectralMultiplier (fun k ↦ if k < N then 0 else (ev k) ^ (-δ)) multBd‖ ≤
            μ ^ (-δ) := b.norm_spectralMultiplier_le _ _ (Real.rpow_nonneg hμ.le _) hmult_le
        have hsm := b.norm_spectralWeightedSemigroup_le hev (c := 0) (fun k ↦ hev k) hϑδ_nn hts
        simp only [zero_div, neg_zero, zero_mul, Real.exp_zero, mul_one] at hsm
        calc ‖b.spectralMultiplier (fun k ↦ if k < N then 0 else (ev k) ^ (-δ)) multBd
                (b.spectralWeightedSemigroup ev hev (ϑ + δ) (t - s) hts (f s))‖
            ≤ μ ^ (-δ) * ‖b.spectralWeightedSemigroup ev hev (ϑ + δ) (t - s) hts (f s)‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hm_norm
                (norm_nonneg _))
          _ ≤ μ ^ (-δ) * (HilbertBasis.spectralSmoothingConst (ϑ + δ) * (t - s) ^ (-(ϑ + δ)) *
                ‖f s‖) := mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hsm (norm_nonneg _))) (Real.rpow_nonneg hμ.le _)
          _ = μ ^ (-δ) * HilbertBasis.spectralSmoothingConst (ϑ + δ) * (t - s) ^ (-(ϑ + δ)) *
                ‖f s‖ := by ring
      exact ((mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))).trans
        htail_op).trans_eq (by ring)
    have hnorm_le := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      ((ContinuousLinearMap.id ℝ H - b.galerkinProj N).integrable_comp (hint_fn t ⟨ht0, htT⟩)).norm
      (hdom_int.1.const_mul _) measurableSet_Ioo hpt)
    rw [integral_const_mul] at hnorm_le
    have ht_le : t ^ (-(ϑ + δ) + 1 - 1 / p) ≤ T ^ (-(ϑ + δ) + 1 - 1 / p) :=
      Real.rpow_le_rpow ht0 htT (by linarith)
    refine hnorm_le.trans ((mul_le_mul_of_nonneg_left hdom_int.2 hC_nn).trans ?_)
    rw [sub_zero]
    have hq_pos : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp1)
    have h1p : 1 - 1 / p = 1 / (p / (p - 1)) := by field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
    have haq_pos : 0 < -(ϑ + δ) * (p / (p - 1)) + 1 := by
      have : -(1 - 1 / p) * (p / (p - 1)) = -1 := by
        rw [neg_mul, h1p, one_div, inv_mul_cancel₀ hq_pos.ne']
      nlinarith [mul_lt_mul_of_pos_right (show -(1 - 1 / p) < -(ϑ + δ) by linarith) hq_pos]
    have heq_e : (0 : ℝ) - ϑ - δ = -(ϑ + δ) := by ring
    rw [heq_e]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht_le
        (Real.rpow_nonneg haq_pos.le _)) (Real.rpow_nonneg
          (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ Real.rpow_nonneg (norm_nonneg (f s)) _)
          _))
      hC_nn

/-- Continuity of `t ↦ burgersConvOp b ev hev ϑ lam f t` on `[0, T]` when `ev k → ∞`,
`ϑ ∈ (0, 1)`, `1 / (1 - ϑ) < p`, `0 < T`, `0 ≤ lam`, and `f ∈ L^p((0, T); H)`. -/
theorem continuousOn_burgersConvOp (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    (htend : Tendsto ev atTop atTop) {ϑ p T lam : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1)
    (hp : 1 / (1 - ϑ) < p) (hT : 0 < T) (hlam : 0 ≤ lam) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    ContinuousOn (burgersConvOp b ev hev ϑ lam f) (Icc 0 T) := by
  have h1ϑ : 0 < 1 - ϑ := sub_pos.mpr hϑ.2
  have hp1 : 1 < p := ((one_lt_div h1ϑ).mpr (by linarith [hϑ.1])).trans hp
  have hϑ_cond : -(1 - 1 / p) < (0 : ℝ) - ϑ := by
    have h1 : 1 / p < 1 - ϑ := (div_lt_iff₀ (zero_lt_one.trans hp1)).mpr
      (by have := (div_lt_iff₀ h1ϑ).mp hp; linarith)
    linarith
  exact (spectral_conv_compact_core b hev htend (a := 0) (ν := ϑ) hp1 hϑ.1.le le_rfl hϑ_cond
    hT hlam (burgersConvOp b ev hev ϑ lam)
    (fun hm hl ↦ (burgersConvOp_galerkin_and_tail b hev hϑ hp hlam hm hl).1)
    (fun hm hl ↦ (burgersConvOp_galerkin_and_tail b hev hϑ hp hlam hm hl).2)).1 hf_meas hf_lp

/-- Arzelà–Ascoli relative compactness in `C([0, T], H)` of the image of an $L^p((0, T); H)$ ball
under `burgersConvOp b ev hev ϑ lam` (for `ev k → ∞`, `ϑ ∈ (0, 1)`, `1 / (1 - ϑ) < p`, `0 < T`,
`0 ≤ lam`, `0 < R`). -/
theorem isCompact_closure_image_burgersConvOp (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) (htend : Tendsto ev atTop atTop) {ϑ p T lam R : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hp : 1 / (1 - ϑ) < p) (hT : 0 < T) (hlam : 0 ≤ lam) (hR : 0 < R) :
    IsCompact (closure {γ : C(Icc (0 : ℝ) T, H) |
      ∃ f : ℝ → H, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) ∧
        IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume ∧
        (∫ s in Ioo 0 T, ‖f s‖ ^ p) ≤ R ∧
        ∀ t : Icc (0 : ℝ) T, γ t = burgersConvOp b ev hev ϑ lam f t.1}) := by
  have h1ϑ : 0 < 1 - ϑ := sub_pos.mpr hϑ.2
  have hp1 : 1 < p := ((one_lt_div h1ϑ).mpr (by linarith [hϑ.1])).trans hp
  have hϑ_cond : -(1 - 1 / p) < (0 : ℝ) - ϑ := by
    have h1 : 1 / p < 1 - ϑ := (div_lt_iff₀ (zero_lt_one.trans hp1)).mpr
      (by have := (div_lt_iff₀ h1ϑ).mp hp; linarith)
    linarith
  exact (spectral_conv_compact_core b hev htend (a := 0) (ν := ϑ) hp1 hϑ.1.le le_rfl hϑ_cond
    hT hlam (burgersConvOp b ev hev ϑ lam)
    (fun hm hl ↦ (burgersConvOp_galerkin_and_tail b hev hϑ hp hlam hm hl).1)
    (fun hm hl ↦ (burgersConvOp_galerkin_and_tail b hev hϑ hp hlam hm hl).2)).2 hR

/-- Continuity of `t ↦ burgersConvOp b ev hev (1 / 2) lam f t` on `[0, T]` in the stochastic
Burgers gradient exponent `ϑ = 1 / 2` when `ev k → ∞`, `2 < p`, `0 < T`, `0 ≤ lam`, and
`f ∈ L^p((0, T); H)`. -/
theorem continuousOn_burgersConvOp_half (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) (htend : Tendsto ev atTop atTop) {p T lam : ℝ} (hp : 2 < p)
    (hT : 0 < T) (hlam : 0 ≤ lam) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    ContinuousOn (burgersConvOp b ev hev (1 / 2) lam f) (Icc 0 T) :=
  continuousOn_burgersConvOp b hev htend ⟨by norm_num, by norm_num⟩ (by norm_num; exact hp)
    hT hlam hf_meas hf_lp

/-- Arzelà–Ascoli relative compactness in `C([0, T], H)` of the image of an $L^p((0, T); H)$ ball
under `burgersConvOp b ev hev (1 / 2) lam` in the Burgers gradient exponent `ϑ = 1 / 2`
(for `ev k → ∞`, `2 < p`, `0 < T`, `0 ≤ lam`, `0 < R`). -/
theorem isCompact_closure_image_burgersConvOp_half (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) (htend : Tendsto ev atTop atTop) {p T lam R : ℝ}
    (hp : 2 < p) (hT : 0 < T) (hlam : 0 ≤ lam) (hR : 0 < R) :
    IsCompact (closure {γ : C(Icc (0 : ℝ) T, H) |
      ∃ f : ℝ → H, AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) ∧
        IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume ∧
        (∫ s in Ioo 0 T, ‖f s‖ ^ p) ≤ R ∧
        ∀ t : Icc (0 : ℝ) T, γ t = burgersConvOp b ev hev (1 / 2) lam f t.1}) :=
  isCompact_closure_image_burgersConvOp b hev htend ⟨by norm_num, by norm_num⟩
    (by norm_num; exact hp) hT hlam hR

end CompleteHilbertCompactness

/-! ### 4. Infinite-Dimensional Dirichlet Witness and Constant-Spectrum Sharpness -/

section Witnesses

private lemma integral_Ioo_zero_one_norm_basis_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) (p : ℝ) (k : ℕ) :
    IntegrableOn (fun _ : ℝ ↦ ‖b k‖ ^ p) (Ioo 0 1) volume ∧
      (∫ _ in Ioo (0 : ℝ) 1, ‖b k‖ ^ p) = 1 := by
  have hnorm : ‖b k‖ ^ p = 1 := by rw [b.orthonormal.1 k, Real.one_rpow]
  simp only [hnorm]
  exact ⟨integrableOn_const (by simp), by simp [Measure.real, Real.volume_Ioo]⟩

private lemma factorizationOp_const_ev_basis_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H)
    (hev : ∀ _ : ℕ, (0 : ℝ) ≤ 1) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    factorizationOp b (fun _ ↦ 1) hev 1 0 (fun _ ↦ b k) t = (1 - Real.exp (-t)) • b k := by
  rw [factorizationOp_apply]
  have hcongr : EqOn
      (fun s : ℝ ↦ (t - s) ^ ((1 : ℝ) - 1) •
        (Real.exp (-0 * (t - s)) • b.spectralSemigroupOp (fun _ ↦ 1) hev (t - s) (b k)))
      (fun s : ℝ ↦ Real.exp (-(t - s)) • b k) (Ioo 0 t) := fun s hs ↦ by
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    dsimp only
    rw [sub_self, Real.rpow_zero, one_smul, neg_zero, zero_mul, Real.exp_zero, one_smul,
      b.spectralSemigroupOp_apply_basis, max_eq_left hts, neg_one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_smul_const]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (-u)) t, sub_self, sub_zero]
  have hneg := intervalIntegral.integral_comp_neg (fun u ↦ Real.exp u) (a := 0) (b := t)
  rw [neg_zero] at hneg
  rw [hneg, integral_exp, Real.exp_zero]

private lemma norm_basis_sub_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {j k : ℕ} (hjk : j ≠ k) :
    ‖b j - b k‖ = Real.sqrt 2 := by
  have hsq : ‖b j - b k‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, b.orthonormal.1 j, b.orthonormal.1 k, b.orthonormal.2 hjk]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Infinite-dimensional Dirichlet Laplacian witness on $\ell^2(\mathbb{N}, \mathbb{R})$: with
standard orthonormal basis `b` and eigenvalues $\lambda_k = ((k + 1)\pi)^2$, the space is not
finite-dimensional and the images of the unit $L^p((0, 1); \ell^2)$ balls under both
`factorizationOp` ($\eta = 1 / 3$, $p = 4$) and `burgersConvOp` ($\vartheta = 3 / 4$, $p = 5$) are
nonempty and have compact closures in $C([0, 1], \ell^2(\mathbb{N}, \mathbb{R}))$. -/
theorem witness_convolutionCompactness_l2 :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
    let ev : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
    ∃ (hev : ∀ k, 0 ≤ ev k),
      ¬ FiniteDimensional ℝ H ∧
      HasSpectralSummabilityGap ev (Real.pi ^ 2) (1 / 2) ∧
      ({γ : C(Icc (0 : ℝ) 1, H) |
        ∃ f : ℝ → H, AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) ∧
          IntegrableOn (fun s ↦ ‖f s‖ ^ (4 : ℝ)) (Ioo 0 1) volume ∧
          (∫ s in Ioo 0 1, ‖f s‖ ^ (4 : ℝ)) ≤ 1 ∧
          ∀ t : Icc (0 : ℝ) 1, γ t = factorizationOp b ev hev (1 / 3) 0 f t.1}).Nonempty ∧
      IsCompact (closure {γ : C(Icc (0 : ℝ) 1, H) |
        ∃ f : ℝ → H, AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) ∧
          IntegrableOn (fun s ↦ ‖f s‖ ^ (4 : ℝ)) (Ioo 0 1) volume ∧
          (∫ s in Ioo 0 1, ‖f s‖ ^ (4 : ℝ)) ≤ 1 ∧
          ∀ t : Icc (0 : ℝ) 1, γ t = factorizationOp b ev hev (1 / 3) 0 f t.1}) ∧
      ({γ : C(Icc (0 : ℝ) 1, H) |
        ∃ f : ℝ → H, AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) ∧
          IntegrableOn (fun s ↦ ‖f s‖ ^ (5 : ℝ)) (Ioo 0 1) volume ∧
          (∫ s in Ioo 0 1, ‖f s‖ ^ (5 : ℝ)) ≤ 1 ∧
          ∀ t : Icc (0 : ℝ) 1, γ t = burgersConvOp b ev hev (3 / 4) 0 f t.1}).Nonempty ∧
      IsCompact (closure {γ : C(Icc (0 : ℝ) 1, H) |
        ∃ f : ℝ → H, AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) ∧
          IntegrableOn (fun s ↦ ‖f s‖ ^ (5 : ℝ)) (Ioo 0 1) volume ∧
          (∫ s in Ioo 0 1, ‖f s‖ ^ (5 : ℝ)) ≤ 1 ∧
          ∀ t : Icc (0 : ℝ) 1, γ t = burgersConvOp b ev hev (3 / 4) 0 f t.1}) := by
  intro H b ev
  have hgap := hasSpectralSummabilityGap_dirichletLaplacian
  have hev : ∀ k, 0 ≤ ev k := hgap.nonneg_at
  refine ⟨hev, ?_, hgap, ?_, ?_, ?_, ?_⟩
  · intro hfin
    have : Finite ℕ := b.orthonormal.linearIndependent.finite
    exact not_finite ℕ
  · have hb4 := integral_Ioo_zero_one_norm_basis_rpow b 4 0
    have hcont := continuousOn_factorizationOp b hev hgap.tendsto_atTop (p := 4) (η := 1 / 3)
      (T := 1) (lam := 0) (by norm_num) (by norm_num) (by norm_num) zero_lt_one le_rfl
      (f := fun _ ↦ b 0) aestronglyMeasurable_const hb4.1
    exact ⟨⟨fun t ↦ factorizationOp b ev hev (1 / 3) 0 (fun _ ↦ b 0) t.1,
      hcont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
      fun _ ↦ b 0, aestronglyMeasurable_const, hb4.1, hb4.2.le, fun _ ↦ rfl⟩
  · exact isCompact_closure_image_factorizationOp b hev hgap.tendsto_atTop
      (by norm_num) (by norm_num) (by norm_num) zero_lt_one le_rfl zero_lt_one
  · have hb5 := integral_Ioo_zero_one_norm_basis_rpow b 5 0
    have hcont := continuousOn_burgersConvOp b hev hgap.tendsto_atTop (ϑ := 3 / 4) (p := 5)
      (T := 1) (lam := 0) ⟨by norm_num, by norm_num⟩ (by norm_num) zero_lt_one le_rfl
      (f := fun _ ↦ b 0) aestronglyMeasurable_const hb5.1
    exact ⟨⟨fun t ↦ burgersConvOp b ev hev (3 / 4) 0 (fun _ ↦ b 0) t.1,
      hcont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
      fun _ ↦ b 0, aestronglyMeasurable_const, hb5.1, hb5.2.le, fun _ ↦ rfl⟩
  · exact isCompact_closure_image_burgersConvOp b hev hgap.tendsto_atTop
      ⟨by norm_num, by norm_num⟩ (by norm_num) zero_lt_one le_rfl zero_lt_one

/-- Sharpness of eigenvalue divergence `Tendsto ev atTop atTop` for
`isCompact_closure_image_factorizationOp`: for constant spectrum `ev k = 1` on any complete real
Hilbert space `H` with countable Hilbert basis `b : HilbertBasis ℕ ℝ H` and any `p : ℝ`, the
constant-in-time basis inputs `f_k(s) = b k` satisfy `∫ s in Ioo 0 1, ‖f_k s‖ ^ p = 1`, map under
`factorizationOp b (fun _ ↦ 1) hev 1 0` to continuous trajectories `γ k` in the unit-ball image
set whose values at `t = 1` satisfy `‖γ j 1 - γ k 1‖ = √2 * (1 - e⁻¹) > 0` for `j ≠ k`, and
therefore the closure of the unit-ball image set in `C(Icc 0 1, H)` is not compact. -/
theorem not_isCompact_closure_image_factorizationOp_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H)
    (hev : ∀ _ : ℕ, (0 : ℝ) ≤ 1) (p : ℝ) :
    let S : Set C(Icc (0 : ℝ) 1, H) := {γ |
      ∃ f : ℝ → H, AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) ∧
        IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 1) volume ∧
        (∫ s in Ioo 0 1, ‖f s‖ ^ p) ≤ 1 ∧
        ∀ t : Icc (0 : ℝ) 1, γ t = factorizationOp b (fun _ ↦ 1) hev 1 0 f t.1}
    let t₁ : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    (0 < Real.sqrt 2 * (1 - Real.exp (-1))) ∧
    (∃ γ : ℕ → C(Icc (0 : ℝ) 1, H), (∀ k, γ k ∈ S) ∧
      ∀ {j k : ℕ}, j ≠ k → ‖γ j t₁ - γ k t₁‖ = Real.sqrt 2 * (1 - Real.exp (-1))) ∧
    ¬ IsCompact (closure S) := by
  intro S t₁
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1e_pos : 0 < 1 - Real.exp (-1 : ℝ) := sub_pos.mpr hexp_lt
  have hδ_pos : 0 < Real.sqrt 2 * (1 - Real.exp (-1 : ℝ)) :=
    mul_pos (Real.sqrt_pos.mpr zero_lt_two) h1e_pos
  let γ : ℕ → C(Icc (0 : ℝ) 1, H) := fun k ↦
    ⟨fun t ↦ (1 - Real.exp (-t.1)) • b k,
      (continuous_const.sub (Real.continuous_exp.comp continuous_subtype_val.neg)).smul
        continuous_const⟩
  have hγ_mem : ∀ k, γ k ∈ S := fun k ↦ by
    have hbp := integral_Ioo_zero_one_norm_basis_rpow b p k
    refine ⟨fun _ ↦ b k, aestronglyMeasurable_const, hbp.1, hbp.2.le, fun t ↦ ?_⟩
    exact (factorizationOp_const_ev_basis_eq b hev k t.2.1).symm
  have hγ_dist : ∀ {j k : ℕ}, j ≠ k →
      ‖γ j t₁ - γ k t₁‖ = Real.sqrt 2 * (1 - Real.exp (-1)) := fun {j k} hjk ↦ by
    change ‖(1 - Real.exp (-1 : ℝ)) • b j - (1 - Real.exp (-1 : ℝ)) • b k‖ = _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg h1e_pos.le, norm_basis_sub_basis b hjk, mul_comm]
  refine ⟨hδ_pos, ⟨γ, hγ_mem, hγ_dist⟩, fun hcomp ↦ ?_⟩
  let δ : ℝ := Real.sqrt 2 * (1 - Real.exp (-1))
  have heval_tb : TotallyBounded ((fun φ : C(Icc (0 : ℝ) 1, H) ↦ φ t₁) '' closure S) :=
    (hcomp.image (continuous_eval_const t₁)).totallyBounded
  obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp heval_tb (δ / 2) (half_pos hδ_pos)
  have hmem_cov : ∀ k : ℕ, ∃ y, y ∈ F ∧ γ k t₁ ∈ Metric.ball y (δ / 2) := fun k ↦ by
    have hin : γ k t₁ ∈ (fun φ : C(Icc (0 : ℝ) 1, H) ↦ φ t₁) '' closure S :=
      ⟨γ k, subset_closure (hγ_mem k), rfl⟩
    rcases Set.mem_iUnion₂.mp (hF_cov hin) with ⟨y, hyF, hyb⟩
    exact ⟨y, hyF, hyb⟩
  choose c hcF hc_ball using hmem_cov
  have : Finite F := hF_fin
  obtain ⟨j, k, hjk, hceq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦ (⟨c n, hcF n⟩ : F)
  have hceq_val : c j = c k := congrArg Subtype.val hceq
  have hbj : dist (γ j t₁) (c k) < δ / 2 := by rw [← hceq_val]; exact Metric.mem_ball.mp (hc_ball j)
  have hbk : dist (c k) (γ k t₁) < δ / 2 := by
    rw [dist_comm]; exact Metric.mem_ball.mp (hc_ball k)
  have htri : dist (γ j t₁) (γ k t₁) < δ :=
    (dist_triangle (γ j t₁) (c k) (γ k t₁)).trans_lt (by linarith)
  rw [dist_eq_norm, hγ_dist hjk] at htri
  exact lt_irrefl δ htri

/-- Explicit $\ell^2(\mathbb{N}, \mathbb{R})$ sharpness witness at $\eta = 1$, $\lambda = 0$,
$T = 1$, $R = 1$ for every $p > 1$: when the spectrum is constant ($\lambda_k \equiv 1$), all
hypotheses of `isCompact_closure_image_factorizationOp` hold except `Tendsto ev atTop atTop`, the
unit-ball image trajectories of $f_k(s) = b_k$ have pairwise distance
$\sqrt{2}(1 - e^{-1}) > 0$ at $t = 1$, and the closure of the image in
$C([0, 1], \ell^2(\mathbb{N}, \mathbb{R}))$ fails to be compact. -/
theorem witness_sharpness_const_spectrum_l2 {p : ℝ} (hp : 1 < p) :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
    let hev : ∀ _ : ℕ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
    let S : Set C(Icc (0 : ℝ) 1, H) := {γ |
      ∃ f : ℝ → H, AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) ∧
        IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 1) volume ∧
        (∫ s in Ioo 0 1, ‖f s‖ ^ p) ≤ 1 ∧
        ∀ t : Icc (0 : ℝ) 1, γ t = factorizationOp b (fun _ ↦ 1) hev 1 0 f t.1}
    let t₁ : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    (1 / p < (1 : ℝ)) ∧
    ¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop atTop ∧
    (∃ γ : ℕ → C(Icc (0 : ℝ) 1, H), (∀ k, γ k ∈ S) ∧
      ∀ {j k : ℕ}, j ≠ k → ‖γ j t₁ - γ k t₁‖ = Real.sqrt 2 * (1 - Real.exp (-1))) ∧
    ¬ IsCompact (closure S) := by
  intro H b hev S t₁
  have hsharp := not_isCompact_closure_image_factorizationOp_const b hev p
  refine ⟨div_lt_one (zero_lt_one.trans hp) |>.mpr hp, fun ht ↦ ?_, hsharp.2.1, hsharp.2.2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp ht 2)
  linarith [hN N le_rfl]

end Witnesses

end ProbabilityTheory

end
