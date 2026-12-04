module

public import PaperLib.Probability.Queueing.SubexponentialLindley

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Renewal.LocalBound

/-!
# Cycle-Maximum Tail Asymptotics for Strongly Subexponential Lindley Queues

This module completes the Asmussen (1998) and Foss–Zachary (2003) cycle-maximum tail asymptotics
for negative-drift Lindley random walks with strongly subexponential increments, together with the
resulting strict tail-equivalence and a concrete shifted-Pareto witness:

1. **Exact cycle-maximum tail asymptotic**: for every probability measure $\mu_Z$ with finite
   negative mean and strongly subexponential CDF $H \in \mathcal{S}^*$, letting
   $\mu = \mathbb{E}[\tau] \in [1, \infty)$ denote the mean regenerative cycle length,
   $\mathbb{P}(M_\tau > x) / (\mu (1 - H(x))) \to 1$ as $x \to +\infty$.
2. **Strict tail-equivalence**: the power CDF $x \mapsto F_{M_\tau}(x)^{\mu^{-1}}$ is strictly
   tail-equivalent to $H = F_{\mu_Z}$.
3. **Concrete shifted-Pareto witness**: for $\mu_Z = \mathrm{law}(Y - 3)$ with
   $Y \sim \mathrm{Pareto}(1, 2)$ (mean $-1 < 0$), $F_{\mu_Z} \in \mathcal{S}^*$, stationary tail
   dominance holds, and the cycle-maximum tail asymptotic holds.

## Main declarations

* `ProbabilityTheory.tendsto_measureReal_lindleyWalkCycleMax_div`,
  `ProbabilityTheory.isStrictlyTailEquivalent_rpow_cdf_lindleyWalkCycleMax`.
* `ProbabilityTheory.isStrongSubexponential_cdf_shiftedPareto`,
  `ProbabilityTheory.tendsto_one_sub_cdf_div_lindleyStationary_shiftedPareto`,
  `ProbabilityTheory.tendsto_measureReal_lindleyWalkCycleMax_div_shiftedPareto`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Renewal and Exit-Level Decomposition Bounds -/

section CycleMaxUpperBound

/-- Discretized local-renewal bound: for an antitone nonnegative bounded function `g : ℝ → ℝ` and
a probability measure `ν` on `ℝ≥0` with `ν {0} < 1`, the renewal integral over `[0, y)` is bounded
by `ν.renewalMeasure (Iic 1) * (g z + ∫ t in Ioc 0 y, g (z + t))`. -/
private lemma setLIntegral_renewalMeasure_le_local {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]
    (hν : ν {0} < 1) {g : ℝ → ℝ} (hg_ant : Antitone g) (hg_nn : ∀ t, 0 ≤ g t)
    (hg_le1 : ∀ t, g t ≤ 1) {y : ℝ} (hy : 0 < y) (z : ℝ) :
    (∫⁻ w in Iio (Real.toNNReal y), ENNReal.ofReal (g (z + (w : ℝ))) ∂ν.renewalMeasure).toReal ≤
      (ν.renewalMeasure (Iic 1)).toReal * (g z + ∫ t in Ioc 0 y, g (z + t)) := by
  let U := ν.renewalMeasure
  let C : ℝ≥0∞ := U (Iic 1)
  have hC_ne : C ≠ ⊤ := (ν.renewalMeasure_Iic_lt_top hν 1).ne
  have hg_meas : Measurable g := hg_ant.measurable
  have hg_int (a b : ℝ) : IntegrableOn (fun t ↦ g (z + t)) (Ioc a b) volume :=
    Integrable.of_bound (hg_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hg_nn _)]; exact hg_le1 _)
  let N : ℕ := Nat.floor y
  have hcover : Iio (Real.toNNReal y) ⊆ ⋃ k ∈ Finset.range (N + 1), Icc (k : ℝ≥0) (k + 1) := by
    intro w hw
    have hwy : (w : ℝ) < y := Real.lt_toNNReal_iff_coe_lt.mp hw
    have hk_le : Nat.floor (w : ℝ) ≤ N := Nat.floor_mono hwy.le
    refine mem_iUnion₂.mpr ⟨Nat.floor (w : ℝ), Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_⟩
    exact ⟨NNReal.coe_le_coe.mp (by simpa using Nat.floor_le w.coe_nonneg),
      NNReal.coe_le_coe.mp (by simpa using (Nat.lt_floor_add_one (w : ℝ)).le)⟩
  have hstep (k : ℕ) :
      ∫⁻ w in Icc (k : ℝ≥0) (k + 1), ENNReal.ofReal (g (z + (w : ℝ))) ∂U ≤
        C * ENNReal.ofReal (g (z + k)) := by
    calc ∫⁻ w in Icc (k : ℝ≥0) (k + 1), ENNReal.ofReal (g (z + (w : ℝ))) ∂U
        ≤ ∫⁻ _ in Icc (k : ℝ≥0) (k + 1), ENNReal.ofReal (g (z + k)) ∂U :=
          setLIntegral_mono' measurableSet_Icc fun w hw ↦
            ENNReal.ofReal_le_ofReal (hg_ant (by
              have hkw : (k : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw.1
              linarith))
      _ = ENNReal.ofReal (g (z + k)) * U (Icc (k : ℝ≥0) (k + 1)) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (g (z + k)) * C :=
          mul_le_mul_right (ν.renewalMeasure_Icc_add_le k 1) _
      _ = C * ENNReal.ofReal (g (z + k)) := mul_comm _ _
  have hsum_enn :
      ∫⁻ w in Iio (Real.toNNReal y), ENNReal.ofReal (g (z + (w : ℝ))) ∂U ≤
        C * ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (g (z + k)) := by
    have hfin_union : ∀ S : Finset ℕ,
        ∫⁻ w in ⋃ k ∈ S, Icc (k : ℝ≥0) (k + 1), ENNReal.ofReal (g (z + (w : ℝ))) ∂U ≤
          ∑ k ∈ S, ∫⁻ w in Icc (k : ℝ≥0) (k + 1), ENNReal.ofReal (g (z + (w : ℝ))) ∂U := by
      classical
      intro S; induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
    calc ∫⁻ w in Iio (Real.toNNReal y), ENNReal.ofReal (g (z + (w : ℝ))) ∂U
        ≤ ∫⁻ w in ⋃ k ∈ Finset.range (N + 1), Icc (k : ℝ≥0) (k + 1),
            ENNReal.ofReal (g (z + (w : ℝ))) ∂U := lintegral_mono_set hcover
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            ∫⁻ w in Icc (k : ℝ≥0) (k + 1), ENNReal.ofReal (g (z + (w : ℝ))) ∂U :=
          hfin_union (Finset.range (N + 1))
      _ ≤ ∑ k ∈ Finset.range (N + 1), C * ENNReal.ofReal (g (z + k)) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = C * ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (g (z + k)) :=
          (Finset.mul_sum _ _ _).symm
  have hsum_ne : C * ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (g (z + k)) ≠ ⊤ :=
    ENNReal.mul_ne_top hC_ne (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top)
  have hreal := ENNReal.toReal_mono hsum_ne hsum_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top] at hreal
  have hsum_real : (∑ k ∈ Finset.range (N + 1), (ENNReal.ofReal (g (z + k))).toReal) ≤
      g z + ∫ t in Ioc 0 y, g (z + t) := by
    simp_rw [ENNReal.toReal_ofReal (hg_nn _)]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero, add_comm]
    refine add_le_add_right ?_ _
    have hsplit : ∑ k ∈ Finset.range N, g (z + ((k + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.range N, ∫ t in Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), g (z + t) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hconst : ∫ _ in Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), g (z + ((k + 1 : ℕ) : ℝ)) =
          g (z + ((k + 1 : ℕ) : ℝ)) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring,
          ENNReal.toReal_ofReal zero_le_one, one_smul]
      exact hconst ▸ setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        (hg_int _ _) measurableSet_Ioc fun t ht ↦ hg_ant (by linarith [ht.2])
    have htel : ∀ M : ℕ, (∑ k ∈ Finset.range M, ∫ t in Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), g (z + t)) =
        ∫ t in Ioc (0 : ℝ) (M : ℝ), g (z + t) := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
          measurableSet_Ioc (hg_int 0 M) (hg_int M ((M + 1 : ℕ) : ℝ)),
          Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg M) (by push_cast; linarith)]
    refine hsplit.trans ((htel N).le.trans ?_)
    exact setIntegral_mono_set (hg_int 0 y) (Eventually.of_forall fun _ ↦ hg_nn _)
      (Eventually.of_forall (Ioc_subset_Ioc_right (Nat.floor_le hy.le)))
  exact hreal.trans (mul_le_mul_of_nonneg_left hsum_real ENNReal.toReal_nonneg)

/-- Layercake integration-by-parts bound for the shifted renewal kernel
`u ↦ g (x - u) + ∫ t in Ioc 0 u, g (x - u + t)` integrated over `Ioc A (x - A)` against a
finite measure `ρ` on `ℝ`. -/
private lemma integral_exit_kernel_le {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {g : ℝ → ℝ} (hg_ant : Antitone g) (hg_nn : ∀ t, 0 ≤ g t) (hg_le1 : ∀ t, g t ≤ 1)
    {A x : ℝ} (hA : 0 < A) :
    ∫ u in Ioc A (x - A), (g (x - u) + ∫ t in Ioc 0 u, g (x - u + t)) ∂ρ ≤
      A * g (x - A) * ρ.real (Ioc A (x - A)) +
        (∫ t in Ioc A (x - A), g (x - t) * ρ.real (Ioc t (x - A))) +
          ∫ u in Ioc A (x - A), g (x - u) ∂ρ := by
  have hg_meas : Measurable g := hg_ant.measurable
  have hshift_eq (u : ℝ) : ∫ t in Ioc 0 u, g (x - u + t) = ∫ s in Ioc (x - u) x, g s := by
    have hmp := measurePreserving_add_left volume (x - u)
    have hemb := (MeasurableEquiv.addLeft (x - u)).measurableEmbedding
    have hpre : (fun t : ℝ ↦ x - u + t) ⁻¹' Ioc (x - u) x = Ioc 0 u := by
      ext t; simp only [mem_preimage, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    exact hpre ▸ hmp.setIntegral_preimage_emb hemb g (Ioc (x - u) x)
  have hg_int (a b : ℝ) : IntegrableOn g (Ioc a b) volume :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (hg_nn s)]; exact hg_le1 s)
  have hpsi_split {u : ℝ} (hu : u ∈ Ioc A (x - A)) :
      ∫ s in Ioc (x - u) x, g s =
        (∫ s in Ioc (x - A) x, g s) + ∫ t in Ioc A u, g (x - t) := by
    have h1 : ∫ s in Ioc (x - u) x, g s =
        (∫ s in Ioc (x - u) (x - A), g s) + ∫ s in Ioc (x - A) x, g s := by
      rw [← Ioc_union_Ioc_eq_Ioc (by linarith [hu.1]) (by linarith : x - A ≤ x),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hg_int _ _) (hg_int _ _)]
    have h2 : ∫ s in Ioc (x - u) (x - A), g s = ∫ t in Ioc A u, g (x - t) := by
      rw [← intervalIntegral.integral_of_le (by linarith [hu.1] : x - u ≤ x - A),
        ← intervalIntegral.integral_of_le hu.1.le]
      simp [intervalIntegral.integral_comp_sub_left]
    linarith
  have hconst_le : ∫ s in Ioc (x - A) x, g s ≤ A * g (x - A) := by
    have hc : ∫ _ in Ioc (x - A) x, g (x - A) = A * g (x - A) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_sub_cancel,
        ENNReal.toReal_ofReal hA.le, smul_eq_mul]
    exact hc ▸ setIntegral_mono_on (hg_int _ _)
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioc fun s hs ↦ hg_ant hs.1.le
  have h1_int : IntegrableOn (fun u ↦ g (x - u)) (Ioc A (x - A)) ρ :=
    Integrable.of_bound (hg_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hg_nn _)]; exact hg_le1 _)
  have h2_meas : Measurable (fun u ↦ ∫ t in Ioc 0 u, g (x - u + t)) := by
    have heq : (fun u ↦ ∫ t in Ioc 0 u, g (x - u + t)) =
        fun u ↦ ∫ s in Ioc (x - u) x, g s := funext hshift_eq
    rw [heq]
    have hmono : Monotone (fun u ↦ ∫ s in Ioc (x - u) x, g s) := by
      intro u₁ u₂ hu; dsimp only
      by_cases h1 : x - u₁ < x
      · exact setIntegral_mono_set (hg_int (x - u₂) x) (Eventually.of_forall hg_nn)
          (Eventually.of_forall (Ioc_subset_Ioc_left (by linarith)))
      · rw [Ioc_eq_empty h1, setIntegral_empty]
        exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hg_nn _
    exact hmono.measurable
  have h2_int : IntegrableOn (fun u ↦ ∫ t in Ioc 0 u, g (x - u + t)) (Ioc A (x - A)) ρ := by
    refine Integrable.of_bound h2_meas.aestronglyMeasurable (max 0 (x - A)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hg_nn _)]
    have hle : ∫ t in Ioc 0 u, g (x - u + t) ≤ ∫ _ in Ioc 0 u, (1 : ℝ) :=
      setIntegral_mono_on
        (Integrable.of_bound
          (hg_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable 1
          (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hg_nn _)]; exact hg_le1 _))
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioc fun t _ ↦ hg_le1 _
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (hA.trans hu.1).le] at hle
    exact hle.trans (hu.2.trans (le_max_right 0 _))
  have hfub : ∫ u in Ioc A (x - A), (∫ t in Ioc A u, g (x - t)) ∂ρ =
      ∫ t in Ioc A (x - A), g (x - t) * ρ.real (Ioc t (x - A)) := by
    let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
    have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
    let F (u t : ℝ) : ℝ := S.indicator (fun p ↦ g (x - p.2)) (u, t)
    have hF_meas : Measurable (Function.uncurry F) :=
      (hg_meas.comp (measurable_const.sub measurable_snd)).indicator hS
    have hF_int : Integrable (Function.uncurry F)
        ((ρ.restrict (Ioc A (x - A))).prod (volume.restrict (Ioc A (x - A)))) := by
      have : IsFiniteMeasure (volume.restrict (Ioc A (x - A))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun ⟨u, t⟩ ↦ ?_)
      change ‖S.indicator (fun p : ℝ × ℝ ↦ g (x - p.2)) (u, t)‖ ≤ 1
      by_cases hp : (u, t) ∈ S
      · rw [indicator_of_mem hp, Real.norm_of_nonneg (hg_nn _)]
        exact hg_le1 _
      · rw [indicator_of_notMem hp, norm_zero]
        exact zero_le_one
    have hswap := integral_integral_swap hF_int
    have hlhs : ∫ u in Ioc A (x - A), (∫ t in Ioc A (x - A), F u t) ∂ρ =
        ∫ u in Ioc A (x - A), (∫ t in Ioc A u, g (x - t)) ∂ρ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := A) (b := u))]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Ioo A u
      · have ht1 : t ∈ Ioc A (x - A) := ⟨ht.1, ht.2.le.trans hu.2⟩
        rw [indicator_of_mem ht1, indicator_of_mem ht]
        exact indicator_of_mem (show (u, t) ∈ S from ht.2) _
      · rw [indicator_of_notMem ht]
        by_cases ht1 : t ∈ Ioc A (x - A)
        · rw [indicator_of_mem ht1]
          exact indicator_of_notMem (fun hlt ↦ ht ⟨ht1.1, hlt⟩) _
        · rw [indicator_of_notMem ht1]
    have hrhs : ∫ t in Ioc A (x - A), (∫ u in Ioc A (x - A), F u t ∂ρ) =
        ∫ t in Ioc A (x - A), g (x - t) * ρ.real (Ioc t (x - A)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hset : ∫ u in Ioc A (x - A), F u t ∂ρ =
          ∫ u in Ioc t (x - A), g (x - t) ∂ρ := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        by_cases hu : u ∈ Ioc t (x - A)
        · have hu1 : u ∈ Ioc A (x - A) := ⟨ht.1.trans hu.1, hu.2⟩
          rw [indicator_of_mem hu1, indicator_of_mem hu]
          exact indicator_of_mem (show (u, t) ∈ S from hu.1) _
        · rw [indicator_of_notMem hu]
          by_cases hu1 : u ∈ Ioc A (x - A)
          · rw [indicator_of_mem hu1]
            exact indicator_of_notMem (fun hlt ↦ hu ⟨hlt, hu1.2⟩) _
          · rw [indicator_of_notMem hu1]
      rw [hset, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hlhs, ← hrhs]
    exact hswap
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ∫ s in Ioc (x - A) x, g s) (Ioc A (x - A)) ρ :=
    integrableOn_const (measure_ne_top ρ _)
  have hinner_int : IntegrableOn (fun u ↦ ∫ t in Ioc A u, g (x - t)) (Ioc A (x - A)) ρ := by
    have heq : EqOn (fun u ↦ ∫ t in Ioc A u, g (x - t))
        (fun u ↦ (∫ t in Ioc 0 u, g (x - u + t)) - ∫ s in Ioc (x - A) x, g s) (Ioc A (x - A)) := by
      intro u hu; dsimp only; rw [hshift_eq u, hpsi_split hu]; ring
    exact (h2_int.sub hconst_int).congr_fun heq.symm measurableSet_Ioc
  rw [integral_add h1_int h2_int]
  have h2_eq : ∫ u in Ioc A (x - A), (∫ t in Ioc 0 u, g (x - u + t)) ∂ρ =
      (∫ s in Ioc (x - A) x, g s) * ρ.real (Ioc A (x - A)) +
        ∫ t in Ioc A (x - A), g (x - t) * ρ.real (Ioc t (x - A)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hshift_eq u, hpsi_split hu],
      integral_add hconst_int hinner_int, setIntegral_const, smul_eq_mul, mul_comm, hfub]
  rw [h2_eq]
  have hmul : (∫ s in Ioc (x - A) x, g s) * ρ.real (Ioc A (x - A)) ≤
      A * g (x - A) * ρ.real (Ioc A (x - A)) :=
    mul_le_mul_of_nonneg_right hconst_le measureReal_nonneg
  calc (∫ u in Ioc A (x - A), g (x - u) ∂ρ) +
        ((∫ s in Ioc (x - A) x, g s) * ρ.real (Ioc A (x - A)) +
          ∫ t in Ioc A (x - A), g (x - t) * ρ.real (Ioc t (x - A)))
      ≤ (∫ u in Ioc A (x - A), g (x - u) ∂ρ) +
        (A * g (x - A) * ρ.real (Ioc A (x - A)) +
          ∫ t in Ioc A (x - A), g (x - t) * ρ.real (Ioc t (x - A))) :=
        add_le_add_right (add_le_add_left hmul _) _
    _ = A * g (x - A) * ρ.real (Ioc A (x - A)) +
        (∫ t in Ioc A (x - A), g (x - t) * ρ.real (Ioc t (x - A))) +
          ∫ u in Ioc A (x - A), g (x - u) ∂ρ := by ring

/-- Discretized Fubini bound for `∫ u in Ioc a b, f (x - u) ∂ρ` when `f` is antitone, nonnegative,
and bounded by `1`: sliding by a unit window `(u, u + 1)` turns the `ρ`-integral into a Lebesgue
integral against `ρ.real (Ioi (t - 1))`. -/
private lemma setIntegral_antitone_sub_le_sliding {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {f : ℝ → ℝ} (hf_ant : Antitone f) (hf_nn : ∀ t, 0 ≤ f t) (hf_le1 : ∀ t, f t ≤ 1)
    {x a b : ℝ} :
    ∫ u in Ioc a b, f (x - u) ∂ρ ≤
      ∫ t in Ioc a (b + 1), f (x - t) * ρ.real (Ioi (t - 1)) := by
  have hf_meas : Measurable f := hf_ant.measurable
  have hf_int_vol (c d : ℝ) : IntegrableOn (fun t ↦ f (x - t)) (Ioc c d) volume :=
    Integrable.of_bound (hf_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hf_nn _)]; exact hf_le1 _)
  have hf_int_ρ : IntegrableOn (fun u ↦ f (x - u)) (Ioc a b) ρ :=
    Integrable.of_bound (hf_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hf_nn _)]; exact hf_le1 _)
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < p.1 + 1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))
  let F (u t : ℝ) : ℝ := S.indicator (fun p ↦ f (x - p.2)) (u, t)
  have hF_meas : Measurable (Function.uncurry F) :=
    (hf_meas.comp (measurable_const.sub measurable_snd)).indicator hS
  have hF_int : Integrable (Function.uncurry F)
      ((ρ.restrict (Ioc a b)).prod (volume.restrict (Ioc a (b + 1)))) := by
    have : IsFiniteMeasure (volume.restrict (Ioc a (b + 1))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun ⟨u, t⟩ ↦ ?_)
    change ‖S.indicator (fun p : ℝ × ℝ ↦ f (x - p.2)) (u, t)‖ ≤ 1
    by_cases hp : (u, t) ∈ S
    · rw [indicator_of_mem hp, Real.norm_of_nonneg (hf_nn _)]
      exact hf_le1 _
    · rw [indicator_of_notMem hp, norm_zero]
      exact zero_le_one
  have hpt : ∀ u ∈ Ioc a b, f (x - u) ≤ ∫ t in Ioc a (b + 1), F u t := by
    intro u hu
    have hset : ∫ t in Ioc a (b + 1), F u t = ∫ t in Ioo u (u + 1), f (x - t) := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Ioo u (u + 1)
      · have ht1 : t ∈ Ioc a (b + 1) := ⟨hu.1.trans ht.1, by linarith [ht.2, hu.2]⟩
        rw [indicator_of_mem ht1, indicator_of_mem ht]
        exact indicator_of_mem (show (u, t) ∈ S from ht) _
      · rw [indicator_of_notMem ht]
        by_cases ht1 : t ∈ Ioc a (b + 1)
        · rw [indicator_of_mem ht1]
          exact indicator_of_notMem (show (u, t) ∉ S from fun hmem ↦ ht hmem) _
        · rw [indicator_of_notMem ht1]
    rw [hset, setIntegral_congr_set (Ioo_ae_eq_Ioc (a := u) (b := u + 1))]
    have hconst : ∫ _ in Ioc u (u + 1), f (x - u) = f (x - u) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
        ENNReal.toReal_ofReal zero_le_one, one_smul]
    exact hconst ▸ setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (hf_int_vol u (u + 1)) measurableSet_Ioc fun t ht ↦ hf_ant (by linarith [ht.1])
  have hle1 : ∫ u in Ioc a b, f (x - u) ∂ρ ≤
      ∫ u in Ioc a b, (∫ t in Ioc a (b + 1), F u t) ∂ρ :=
    setIntegral_mono_on hf_int_ρ hF_int.integral_prod_left measurableSet_Ioc hpt
  rw [integral_integral_swap hF_int] at hle1
  refine hle1.trans (setIntegral_mono_on hF_int.integral_prod_right ?_ measurableSet_Ioc
    fun t _ ↦ ?_)
  · refine Integrable.of_bound
      ((hf_meas.comp (measurable_const.sub measurable_id)).mul
        ((Antitone.measurable fun t₁ t₂ h₁₂ ↦ measureReal_mono (Ioi_subset_Ioi (by linarith)))
          : Measurable (fun t : ℝ ↦ ρ.real (Ioi (t - 1))))).aestronglyMeasurable
      (ρ.real univ) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn _) measureReal_nonneg)]
    exact (mul_le_mul_of_nonneg_right (hf_le1 _) measureReal_nonneg).trans
      (by rw [one_mul]; exact measureReal_mono (subset_univ _))
  · have hbound : ∫ u in Ioc a b, F u t ∂ρ ≤ ∫ _ in Ioi (t - 1), f (x - t) ∂ρ := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
      refine integral_mono_of_nonneg (ae_of_all _ fun u ↦ ?_)
        ((integrableOn_const (measure_ne_top ρ _)).integrable_indicator measurableSet_Ioi)
        (ae_of_all _ fun u ↦ ?_)
      · change 0 ≤ (Ioc a b).indicator (fun u ↦ F u t) u
        by_cases hu : u ∈ Ioc a b
        · rw [indicator_of_mem hu]
          by_cases hS' : (u, t) ∈ S
          · rw [show F u t = f (x - t) from indicator_of_mem hS' _]; exact hf_nn _
          · rw [show F u t = 0 from indicator_of_notMem hS' _]
        · rw [indicator_of_notMem hu]
      · change (Ioc a b).indicator (fun u ↦ F u t) u ≤ (Ioi (t - 1)).indicator (fun _ ↦ f (x - t)) u
        by_cases hu : u ∈ Ioc a b
        · rw [indicator_of_mem hu]
          by_cases hS' : (u, t) ∈ S
          · rw [show F u t = f (x - t) from indicator_of_mem hS' _]
            have hu_gt : t - 1 < u := by linarith [hS'.2]
            rw [indicator_of_mem (show u ∈ Ioi (t - 1) from hu_gt)]
          · rw [show F u t = 0 from indicator_of_notMem hS' _]
            by_cases hu' : u ∈ Ioi (t - 1)
            · rw [indicator_of_mem hu']; exact hf_nn _
            · rw [indicator_of_notMem hu']
        · rw [indicator_of_notMem hu]
          by_cases hu' : u ∈ Ioi (t - 1)
          · rw [indicator_of_mem hu']; exact hf_nn _
          · rw [indicator_of_notMem hu']
    exact hbound.trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])

/-- Strong Markov / block-independence bound on the intermediate exit event
`A < S_{σ_A} ≤ x - A` and `M_τ > x`: for `0 < A` and `2 * A < x`, the probability of
exiting `[0, A]` into `(A, x - A]` and subsequently crossing `x` before hitting `(-∞, 0]` is
bounded by the integral of the renewal kernel against the defective exit-level measure
`ρ_A(B) = ∑_m P(firstExitAboveEvent A m ∩ {S_{m+1} ∈ B})`. -/
private lemma measureReal_intermediate_exit_le {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) {A x : ℝ} (hA : 0 < A) (hAx : 2 * A < x) :
    let P := walkStepLaw μZ
    let ν := Measure.map lindleyFirstLadderDrop P
    let C_U := (ν.renewalMeasure (Iic 1)).toReal
    let g := fun z : ℝ ↦ P.real {ω | z < lindleyWalkCycleMax ω}
    let ρ : Measure ℝ := Measure.sum fun m : ℕ ↦
      (P.restrict (firstExitAboveEvent A m)).map (walkPartialSum (m + 1))
    P.real ({ω | x < lindleyWalkCycleMax ω} \
        ⋃ m : ℕ, (firstExitAboveEvent A m ∩ {ω | x - A < walkPartialSum (m + 1) ω})) ≤
      C_U * ∫ u in Ioc A (x - A), (g (x - u) + ∫ t in Ioc 0 u, g (x - u + t)) ∂ρ := by
  intro P ν C_U g ρ
  have hν_lt : ν {0} < 1 := map_lindleyFirstLadderDrop_singleton_zero_lt_one hneg
  have hg_ant : Antitone g := fun _ _ h₁₂ ↦ measureReal_mono fun _ h ↦ lt_of_le_of_lt h₁₂ h
  have hg_nn : ∀ t, 0 ≤ g t := fun _ ↦ measureReal_nonneg
  have hg_le1 : ∀ t, g t ≤ 1 := fun _ ↦
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hg_meas : Measurable g := hg_ant.measurable
  let B_m (m K : ℕ) : Set WalkStepSpace :=
    firstExitAboveEvent A m ∩ {ω | walkPartialSum (m + 1) ω ≤ x - A} ∩
      {ω | (shift ℝ)^[m + 1] ω ∈
        walkCrossBeforeNegWithin K (walkPartialSum (m + 1) ω) (x - walkPartialSum (m + 1) ω)}
  have hcover : ({ω | x < lindleyWalkCycleMax ω} \
      ⋃ m : ℕ, (firstExitAboveEvent A m ∩ {ω | x - A < walkPartialSum (m + 1) ω})) ≤ᵐ[P]
        ⋃ m : ℕ, ⋃ K : ℕ, B_m m K := by
    filter_upwards [ae_lindleyFirstReturnWalk_ne_top hint hneg] with ω hfin ⟨hx_gt0, hnot_big⟩
    have hx_gt : x < lindleyWalkCycleMax ω := hx_gt0
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hlen : lindleyWalkCycleLen ω = d := by rw [lindleyWalkCycleLen_def, ← hd]; rfl
    have hM_eq : lindleyWalkCycleMax ω = lindleyWindowMax (fun j ω ↦ walkPartialSum j ω) 0 d ω := by
      rw [lindleyWalkCycleMax_def, hlen]
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hM_eq, hd0, lindleyWindowMax_def, dite_eq_right (lt_irrefl 0)] at hx_gt
      linarith
    have hx_sup : x < (Finset.Ico 0 d).sup' (Finset.nonempty_Ico.mpr hd_pos)
        (fun j ↦ walkPartialSum j ω) := by
      rwa [hM_eq, lindleyWindowMax_def, dite_eq_left hd_pos] at hx_gt
    have hex_j : ∃ j ∈ Finset.Ico 0 d, x < walkPartialSum j ω := by
      by_contra hno; push Not at hno
      exact hx_sup.not_ge (Finset.sup'_le _ _ hno)
    obtain ⟨j_max, hj_mem, hj_gt⟩ := hex_j
    have hj_lt_d : j_max < d := (Finset.mem_Ico.mp hj_mem).2
    have hA_lt_x : A < x := by linarith
    have hex_A : ∃ j : ℕ, 1 ≤ j ∧ j < d ∧ A < walkPartialSum j ω := by
      refine ⟨j_max, ?_, hj_lt_d, hA_lt_x.trans hj_gt⟩
      by_contra h0
      have hj0 : j_max = 0 := by omega
      rw [hj0, walkPartialSum_zero] at hj_gt; linarith
    classical
    let s := Nat.find hex_A
    have hs := Nat.find_spec hex_A
    have hs_min : ∀ j < s, ¬ (1 ≤ j ∧ j < d ∧ A < walkPartialSum j ω) :=
      fun j hj ↦ Nat.find_min hex_A hj
    let m := s - 1
    have hm1 : m + 1 = s := Nat.sub_add_cancel hs.1
    have hm_lt_tau : (m : WithTop ℕ) < lindleyFirstReturnWalk ω := by
      have hm_lt : m < d := by have := hs.2.1; dsimp only [m]; omega
      rw [← hd]; exact WithTop.coe_lt_coe.mpr hm_lt
    have hm_first : ω ∈ firstExitAboveEvent A m := by
      rw [firstExitAboveEvent_def]
      refine ⟨hm_lt_tau, fun j hj ↦ ?_, hm1 ▸ hs.2.2⟩
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      by_contra hgt
      exact hs_min j (by omega) ⟨hj1, by omega, not_le.mp hgt⟩
    have hm_le : walkPartialSum (m + 1) ω ≤ x - A := by
      by_contra hgt
      exact hnot_big (mem_iUnion.mpr ⟨m, hm_first, not_le.mp hgt⟩)
    have hsm_lt_j : s < j_max := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
      · have hj_le_m : j_max ≤ m := by omega
        have hj1 : 1 ≤ j_max := by
          by_contra h0; have : j_max = 0 := by omega
          rw [this, walkPartialSum_zero] at hj_gt; linarith
        have h1 : walkPartialSum j_max ω ≤ A :=
          (firstExitAboveEvent_def A m ▸ hm_first).2.1 j_max (Finset.mem_Icc.mpr ⟨hj1, hj_le_m⟩)
        linarith
      · rw [heq, ← hm1] at hj_gt; linarith
    let k := j_max - (m + 1)
    have hk_pos : 1 ≤ k := by omega
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨k, ⟨hm_first, hm_le⟩, ?_⟩⟩
    change (shift ℝ)^[m + 1] ω ∈ walkCrossBeforeNegWithin k _ _
    rw [walkCrossBeforeNegWithin_def]
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩, fun i hi ↦ ?_, ?_⟩
    · obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
      have hpos_i : 0 < walkPartialSum (m + 1 + i) ω := by
        have hlt_tau : ((m + 1 + i : ℕ) : WithTop ℕ) < lindleyFirstReturnWalk ω := by
          have hmi_lt : m + 1 + i < d := by dsimp only [k] at hik; omega
          rw [← hd]; exact WithTop.coe_lt_coe.mpr hmi_lt
        exact lt_lindleyFirstReturnWalk_iff.mp hlt_tau (m + 1 + i)
          (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [walkPartialSum_add_shift_iterate] at hpos_i
      linarith
    · have hj_eq : m + 1 + k = j_max := by omega
      have hgt2 : x < walkPartialSum (m + 1 + k) ω := hj_eq.symm ▸ hj_gt
      rw [walkPartialSum_add_shift_iterate] at hgt2
      linarith
  let ψ_K (K : ℕ) (u : ℝ) : ℝ≥0∞ :=
    (Ioc A (x - A)).indicator (fun u ↦ P (walkCrossBeforeNegWithin K u (x - u))) u
  have hBm_le (m K : ℕ) : P (B_m m K) ≤
      ∫⁻ u in Ioc A (x - A),
        (∫⁻ w in Iio (Real.toNNReal u), ENNReal.ofReal (g (x - u + (w : ℝ))) ∂ν.renewalMeasure)
          ∂((P.restrict (firstExitAboveEvent A m)).map (walkPartialSum (m + 1))) := by
    let S_K : Set (ℝ × WalkStepSpace) :=
      {q | q.1 ∈ Ioc A (x - A) ∧ q.2 ∈ walkCrossBeforeNegWithin K q.1 (x - q.1)}
    have hS_meas : MeasurableSet S_K := by
      rw [show S_K = {q : ℝ × WalkStepSpace | q.1 ∈ Ioc A (x - A)} ∩ ⋃ k ∈ Finset.Icc 1 K,
          ((⋂ i ∈ Finset.Icc 1 k, {q : ℝ × WalkStepSpace | -q.1 < walkPartialSum i q.2}) ∩
            {q : ℝ × WalkStepSpace | x - q.1 < walkPartialSum k q.2}) by
        ext q; simp only [S_K, walkCrossBeforeNegWithin_def, mem_ofPred_eq, mem_inter_iff,
          mem_iUnion, mem_iInter, exists_prop]]
      exact (measurable_fst measurableSet_Ioc).inter
        (Finset.measurableSet_biUnion _ fun k _ ↦
          (Finset.measurableSet_biInter _ fun i _ ↦
            measurableSet_lt measurable_fst.neg
              ((measurable_walkPartialSum i).comp measurable_snd)).inter
            (measurableSet_lt (measurable_const.sub measurable_fst)
              ((measurable_walkPartialSum k).comp measurable_snd)))
    have hψK_eq (u : ℝ) : ψ_K K u = ∫⁻ w, S_K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, w) ∂P := by
      by_cases hu : u ∈ Ioc A (x - A)
      · rw [show ψ_K K u = P (walkCrossBeforeNegWithin K u (x - u)) from indicator_of_mem hu _,
          show (fun w ↦ S_K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, w)) =
            (walkCrossBeforeNegWithin K u (x - u)).indicator (fun _ ↦ 1) by
              ext w; by_cases hw : w ∈ walkCrossBeforeNegWithin K u (x - u)
              · rw [indicator_of_mem hw, indicator_of_mem (show (u, w) ∈ S_K from ⟨hu, hw⟩)]
              · rw [indicator_of_notMem hw,
                  indicator_of_notMem (show (u, w) ∉ S_K from fun h ↦ hw h.2)],
          lintegral_indicator (measurableSet_walkCrossBeforeNegWithin K u (x - u)),
          lintegral_const, Measure.restrict_apply_univ, one_mul]
      · rw [show ψ_K K u = 0 from indicator_of_notMem hu _,
          show (fun w ↦ S_K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, w)) = fun _ ↦ 0 by
            ext w; exact indicator_of_notMem (show (u, w) ∉ S_K from fun h ↦ hu h.1) _,
          lintegral_zero]
    have hψK_meas : Measurable (ψ_K K) := (funext hψK_eq).symm ▸
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS_meas).lintegral_prod_right'
    let E_m := firstExitAboveEvent A m
    let indE : WalkStepSpace → ℝ≥0∞ := E_m.indicator fun _ ↦ 1
    let X_m (ω : WalkStepSpace) : ℝ≥0∞ × ℝ := (indE ω, walkPartialSum (m + 1) ω)
    have hXm_blk : Measurable[blockSigma (fun k (ω : WalkStepSpace) ↦ ω k) (Iio (m + 1))] X_m :=
      (measurable_const.indicator (measurableSet_blockSigma_firstExitAboveEvent A m)).prodMk
        (measurable_blockSigma_walkPartialSum le_rfl)
    have hXm_meas : Measurable X_m :=
      hXm_blk.mono (blockSigma_le (Iio (m + 1)) fun k _ ↦ measurable_pi_apply k) le_rfl
    have hprod_eq := (indepFun_iff_map_prod_eq_prod_map_map hXm_meas.aemeasurable
      (measurable_shift.iterate (m + 1)).aemeasurable).mp (ProbabilityTheory.indep_of_indep_of_le
        (indep_blockSigma_of_disjoint (iIndepFun_eval_walkStepLaw μZ) measurable_pi_apply
          (Iio_disjoint_Ici le_rfl))
        hXm_blk.comap_le (measurable_blockSigma_Ici_shift_iterate (m + 1)).comap_le)
    let T_set : Set ((ℝ≥0∞ × ℝ) × WalkStepSpace) :=
      {q | q.1.1 = 1} ∩ ((fun q : (ℝ≥0∞ × ℝ) × WalkStepSpace ↦ (q.1.2, q.2)) ⁻¹' S_K)
    have hT_meas : MeasurableSet T_set :=
      ((measurable_fst.comp measurable_fst) (.singleton 1)).inter
        (((measurable_snd.comp measurable_fst).prodMk measurable_snd) hS_meas)
    let Ψ : (ℝ≥0∞ × ℝ) × WalkStepSpace → ℝ≥0∞ := T_set.indicator fun _ ↦ 1
    have hΨ_meas : Measurable Ψ := measurable_const.indicator hT_meas
    have hBm_pre : B_m m K = (fun ω ↦ (X_m ω, (shift ℝ)^[m + 1] ω)) ⁻¹' T_set := by
      ext ω; simp only [B_m, T_set, X_m, indE, E_m, S_K, mem_ofPred_eq, mem_preimage, mem_inter_iff]
      by_cases hω : ω ∈ firstExitAboveEvent A m
      · have hA_lt : A < walkPartialSum (m + 1) ω := (firstExitAboveEvent_def A m ▸ hω).2.2
        have hind1 : (firstExitAboveEvent A m).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 :=
          indicator_of_mem hω _
        simp only [hω, true_and, hind1, mem_Ioc, hA_lt]
      · simp [hω]
    have hBm_eq : P (B_m m K) = ∫⁻ u, ψ_K K u ∂((P.restrict E_m).map (walkPartialSum (m + 1))) := by
      calc P (B_m m K)
          = ∫⁻ ω, (B_m m K).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := by
            rw [lintegral_indicator (hBm_pre ▸ (hXm_meas.prodMk (measurable_shift.iterate (m + 1)))
              hT_meas), lintegral_const, Measure.restrict_apply_univ, one_mul]
        _ = ∫⁻ ω, Ψ (X_m ω, (shift ℝ)^[m + 1] ω) ∂P := lintegral_congr fun ω ↦ by rw [hBm_pre]; rfl
        _ = ∫⁻ q, Ψ q ∂(P.map (fun ω ↦ (X_m ω, (shift ℝ)^[m + 1] ω))) :=
            (lintegral_map hΨ_meas (hXm_meas.prodMk (measurable_shift.iterate (m + 1)))).symm
        _ = ∫⁻ p, ∫⁻ w, Ψ (p, w) ∂P ∂(P.map X_m) := by
            rw [hprod_eq, (measurePreserving_shift_iterate_walkStepLaw μZ (m + 1)).map_eq,
              lintegral_prod Ψ hΨ_meas.aemeasurable]
        _ = ∫⁻ ω, (∫⁻ w, Ψ (X_m ω, w) ∂P) ∂P := lintegral_map hΨ_meas.lintegral_prod_right' hXm_meas
        _ = ∫⁻ ω in E_m, ψ_K K (walkPartialSum (m + 1) ω) ∂P := by
            rw [← lintegral_indicator (measurableSet_firstExitAboveEvent A m)]
            refine lintegral_congr fun ω ↦ ?_
            by_cases hω : ω ∈ E_m
            · rw [indicator_of_mem hω, hψK_eq]
              refine lintegral_congr fun w ↦ ?_
              have hind1 : indE ω = 1 := indicator_of_mem hω _
              by_cases hw : (walkPartialSum (m + 1) ω, w) ∈ S_K
              · rw [show Ψ (X_m ω, w) = 1 from
                  indicator_of_mem (show (X_m ω, w) ∈ T_set from ⟨hind1, hw⟩) _,
                  indicator_of_mem hw]
              · rw [show Ψ (X_m ω, w) = 0 from
                  indicator_of_notMem (show (X_m ω, w) ∉ T_set from fun h ↦ hw h.2) _,
                  indicator_of_notMem hw]
            · rw [indicator_of_notMem hω]
              have hind0 : indE ω = 0 := indicator_of_notMem hω _
              simp [show (fun w ↦ Ψ (X_m ω, w)) = fun _ ↦ 0 by ext w; simp [Ψ, T_set, X_m, hind0]]
        _ = ∫⁻ u, ψ_K K u ∂((P.restrict E_m).map (walkPartialSum (m + 1))) :=
            (lintegral_map hψK_meas (measurable_walkPartialSum (m + 1))).symm
    rw [hBm_eq, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun u ↦ ?_
    by_cases hu : u ∈ Ioc A (x - A)
    · rw [show ψ_K K u = P (walkCrossBeforeNegWithin K u (x - u)) from indicator_of_mem hu _,
        indicator_of_mem hu]
      refine (measure_walkCrossBeforeNegWithin_le_renewal hint hneg K
        (hA.trans hu.1) (x - u)).trans_eq ?_
      refine setLIntegral_congr_fun measurableSet_Iio fun w _ ↦ ?_
      exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    · rw [show ψ_K K u = 0 from indicator_of_notMem hu _, indicator_of_notMem hu]
  have hBm_mono (m : ℕ) : Monotone (B_m m) := by
    intro K₁ K₂ hK ω ⟨h1, h2⟩
    have h2' : (shift ℝ)^[m + 1] ω ∈
        walkCrossBeforeNegWithin K₁ (walkPartialSum (m + 1) ω) (x - walkPartialSum (m + 1) ω) := h2
    rw [walkCrossBeforeNegWithin_def] at h2'
    obtain ⟨k, hk_Icc, hneg_k, hgt_k⟩ := h2'
    refine ⟨h1, ?_⟩
    change (shift ℝ)^[m + 1] ω ∈
      walkCrossBeforeNegWithin K₂ (walkPartialSum (m + 1) ω) (x - walkPartialSum (m + 1) ω)
    rw [walkCrossBeforeNegWithin_def]
    exact ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk_Icc).1,
      (Finset.mem_Icc.mp hk_Icc).2.trans hK⟩, hneg_k, hgt_k⟩
  have hBm_union_le (m : ℕ) : P (⋃ K : ℕ, B_m m K) ≤
      ∫⁻ u in Ioc A (x - A),
        (∫⁻ w in Iio (Real.toNNReal u), ENNReal.ofReal (g (x - u + (w : ℝ))) ∂ν.renewalMeasure)
          ∂((P.restrict (firstExitAboveEvent A m)).map (walkPartialSum (m + 1))) :=
    le_of_tendsto (tendsto_measure_iUnion_atTop (μ := P) (hBm_mono m))
      (Eventually.of_forall fun K ↦ hBm_le m K)
  have hρ_finite : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [show ρ univ = ∑' m : ℕ, P (firstExitAboveEvent A m) by
      simp only [ρ, Measure.sum_apply _ MeasurableSet.univ]
      refine tsum_congr fun m ↦ ?_
      rw [Measure.map_apply (measurable_walkPartialSum (m + 1)) MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]]
    rw [← measure_iUnion (pairwise_disjoint_firstExitAboveEvent A)
      (measurableSet_firstExitAboveEvent A)]
    exact measure_lt_top P _
  have hrhs_meas : Measurable (fun u : ℝ ↦
      C_U * (g (x - u) + ∫ t in Ioc 0 u, g (x - u + t))) := by
    have hshift_eq (u : ℝ) : ∫ t in Ioc 0 u, g (x - u + t) = ∫ s in Ioc (x - u) x, g s := by
      have hmp := measurePreserving_add_left volume (x - u)
      have hemb := (MeasurableEquiv.addLeft (x - u)).measurableEmbedding
      have hpre : (fun t : ℝ ↦ x - u + t) ⁻¹' Ioc (x - u) x = Ioc 0 u := by
        ext t; simp only [mem_preimage, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      exact hpre ▸ hmp.setIntegral_preimage_emb hemb g (Ioc (x - u) x)
    have hmono : Monotone (fun u ↦ ∫ t in Ioc 0 u, g (x - u + t)) := by
      intro u₁ u₂ hu; dsimp only
      rw [hshift_eq u₁, hshift_eq u₂]
      by_cases h1 : x - u₁ < x
      · exact setIntegral_mono_set
          (Integrable.of_bound hg_meas.aestronglyMeasurable 1
            (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (hg_nn s)]; exact hg_le1 s))
          (Eventually.of_forall hg_nn) (Eventually.of_forall (Ioc_subset_Ioc_left (by linarith)))
      · rw [Ioc_eq_empty h1, setIntegral_empty]
        exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hg_nn _
    exact measurable_const.mul
      ((hg_meas.comp (measurable_const.sub measurable_id)).add hmono.measurable)
  have hrhs_int : IntegrableOn (fun u : ℝ ↦
      C_U * (g (x - u) + ∫ t in Ioc 0 u, g (x - u + t))) (Ioc A (x - A)) ρ := by
    refine Integrable.of_bound hrhs_meas.aestronglyMeasurable (C_U * (1 + max 0 (x - A))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hnn_int : 0 ≤ ∫ t in Ioc 0 u, g (x - u + t) :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hg_nn _
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (add_nonneg (hg_nn _) hnn_int))]
    have hle_int : ∫ t in Ioc 0 u, g (x - u + t) ≤ max 0 (x - A) := by
      have h1 : ∫ t in Ioc 0 u, g (x - u + t) ≤ ∫ _ in Ioc 0 u, (1 : ℝ) :=
        setIntegral_mono_on
          (Integrable.of_bound
            (hg_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
            1 (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hg_nn _)]; exact hg_le1 _))
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioc fun _ _ ↦ hg_le1 _
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal (hA.trans hu.1).le] at h1
      exact h1.trans (hu.2.trans (le_max_right 0 _))
    exact mul_le_mul_of_nonneg_left (add_le_add (hg_le1 _) hle_int) ENNReal.toReal_nonneg
  have htot_enn : P ({ω | x < lindleyWalkCycleMax ω} \
      ⋃ m : ℕ, (firstExitAboveEvent A m ∩ {ω | x - A < walkPartialSum (m + 1) ω})) ≤
        ∫⁻ u in Ioc A (x - A),
          ENNReal.ofReal (C_U * (g (x - u) + ∫ t in Ioc 0 u, g (x - u + t))) ∂ρ := by
    calc P ({ω | x < lindleyWalkCycleMax ω} \
            ⋃ m : ℕ, (firstExitAboveEvent A m ∩ {ω | x - A < walkPartialSum (m + 1) ω}))
        ≤ P (⋃ m : ℕ, ⋃ K : ℕ, B_m m K) := measure_mono_ae hcover
      _ ≤ ∑' m : ℕ, P (⋃ K : ℕ, B_m m K) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ∫⁻ u in Ioc A (x - A),
            (∫⁻ w in Iio (Real.toNNReal u),
              ENNReal.ofReal (g (x - u + (w : ℝ))) ∂ν.renewalMeasure)
            ∂((P.restrict (firstExitAboveEvent A m)).map (walkPartialSum (m + 1))) :=
          tsum_le_tsum hBm_union_le
      _ ≤ ∑' m : ℕ, ∫⁻ u in Ioc A (x - A),
            ENNReal.ofReal (C_U * (g (x - u) + ∫ t in Ioc 0 u, g (x - u + t)))
            ∂((P.restrict (firstExitAboveEvent A m)).map (walkPartialSum (m + 1))) := by
          refine tsum_le_tsum fun m ↦ setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
          have hfin_u : (∫⁻ w in Iio (Real.toNNReal u),
              ENNReal.ofReal (g (x - u + (w : ℝ))) ∂ν.renewalMeasure) ≠ ⊤ := by
            refine ne_top_of_le_ne_top (ν.renewalMeasure_Iic_lt_top hν_lt (Real.toNNReal u)).ne ?_
            calc ∫⁻ w in Iio (Real.toNNReal u),
                  ENNReal.ofReal (g (x - u + (w : ℝ))) ∂ν.renewalMeasure
                ≤ ∫⁻ _ in Iic (Real.toNNReal u), (1 : ℝ≥0∞) ∂ν.renewalMeasure := by
                  refine (lintegral_mono_set Iio_subset_Iic_self).trans ?_
                  exact setLIntegral_mono' measurableSet_Iic fun w _ ↦
                    (ENNReal.ofReal_le_ofReal (hg_le1 _)).trans_eq ENNReal.ofReal_one
              _ = ν.renewalMeasure (Iic (Real.toNNReal u)) := by rw [setLIntegral_const, one_mul]
          rw [← ENNReal.ofReal_toReal hfin_u]
          exact ENNReal.ofReal_le_ofReal
            (setLIntegral_renewalMeasure_le_local hν_lt hg_ant hg_nn hg_le1 (hA.trans hu.1) (x - u))
      _ = ∫⁻ u in Ioc A (x - A),
            ENNReal.ofReal (C_U * (g (x - u) + ∫ t in Ioc 0 u, g (x - u + t))) ∂ρ := by
          rw [← lintegral_indicator measurableSet_Ioc, lintegral_sum_measure]
          refine tsum_congr fun m ↦ (lintegral_indicator measurableSet_Ioc _).symm
  have hreal := ENNReal.toReal_mono hrhs_int.lintegral_lt_top.ne htot_enn
  rw [← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun u ↦ mul_nonneg ENNReal.toReal_nonneg
      (add_nonneg (hg_nn _) (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hg_nn _)))
    hrhs_int.aestronglyMeasurable, integral_const_mul] at hreal
  exact hreal

/-- Core Foss–Zachary / Asmussen master inequality: if `g(s) ≤ M * (1 - H s)` on `[A, x]`
for some `M ≥ 0`, `A ≥ 1`, and `4 * A < x`, then `g(x)` is bounded by the direct big-jump term
plus an `M`-linear remainder controlled by `(1 + 2 * A) * g A`, `1 - H (A - 1)`, and the middle
convolution of `1 - H`. -/
private lemma measureReal_lindleyWalkCycleMax_le_linear_step {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    {A x M : ℝ} (hA : 1 ≤ A) (hAx : 4 * A < x) (hM : 0 ≤ M)
    (hdom : ∀ s ∈ Icc A x,
      (walkStepLaw μZ).real {ω | s < lindleyWalkCycleMax ω} ≤ M * (1 - cdf μZ s)) :
    let P := walkStepLaw μZ
    let μ := ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂P
    let ν := Measure.map lindleyFirstLadderDrop P
    let C_U := (ν.renewalMeasure (Iic 1)).toReal
    let H := cdf μZ
    let g := fun z : ℝ ↦ P.real {ω | z < lindleyWalkCycleMax ω}
    g x ≤ μ * (1 - H (x - 2 * A)) +
      C_U * M * ((1 + 2 * A) * g A * (1 - H (x - 2 * A - 1)) +
        μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) +
        μ * (∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s))) +
        μ * (∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s)))) := by
  intro P μ ν C_U H g
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have h2Ax : 2 * A < x := by linarith
  have hC_nn : 0 ≤ C_U := ENNReal.toReal_nonneg
  have hμ_nn : 0 ≤ μ := zero_le_one.trans (one_le_integral_lindleyWalkCycleLen hint hneg)
  have hg_ant : Antitone g := fun _ _ h₁₂ ↦ measureReal_mono fun _ h ↦ lt_of_le_of_lt h₁₂ h
  have hg_nn : ∀ t, 0 ≤ g t := fun _ ↦ measureReal_nonneg
  have hg_le1 : ∀ t, g t ≤ 1 := fun _ ↦
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hg_meas : Measurable g := hg_ant.measurable
  have hH_ant : Antitone (fun t ↦ 1 - H t) := fun _ _ h₁₂ ↦ by
    linarith [(isCdf_cdf μZ).monotone h₁₂]
  have hH_nn : ∀ t, 0 ≤ 1 - H t := fun t ↦ sub_nonneg.mpr ((isCdf_cdf μZ).le_one t)
  have hH_le1 : ∀ t, 1 - H t ≤ 1 := fun t ↦ by linarith [(isCdf_cdf μZ).nonneg t]
  have hH_meas : Measurable (fun t ↦ 1 - H t) := hH_ant.measurable
  let E_big : Set WalkStepSpace :=
    ⋃ m : ℕ, (firstExitAboveEvent A m ∩ {ω | x - A < walkPartialSum (m + 1) ω})
  let ρ : Measure ℝ := Measure.sum fun m : ℕ ↦
    (P.restrict (firstExitAboveEvent A m)).map (walkPartialSum (m + 1))
  have hρ_finite : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [show ρ univ = ∑' m : ℕ, P (firstExitAboveEvent A m) by
      simp only [ρ, Measure.sum_apply _ MeasurableSet.univ]
      refine tsum_congr fun m ↦ ?_
      rw [Measure.map_apply (measurable_walkPartialSum (m + 1)) MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]]
    rw [← measure_iUnion (pairwise_disjoint_firstExitAboveEvent A)
      (measurableSet_firstExitAboveEvent A)]
    exact measure_lt_top P _
  have hρ_Ioi_eq (t : ℝ) : ρ (Ioi t) =
      P (⋃ m : ℕ, (firstExitAboveEvent A m ∩ {ω | t < walkPartialSum (m + 1) ω})) := by
    rw [measure_iUnion (fun _ _ hne ↦ (pairwise_disjoint_firstExitAboveEvent A hne).mono
        inter_subset_left inter_subset_left) fun m ↦ (measurableSet_firstExitAboveEvent A m).inter
        (measurableSet_lt measurable_const (measurable_walkPartialSum (m + 1)))]
    simp only [ρ, Measure.sum_apply _ measurableSet_Ioi]
    refine tsum_congr fun m ↦ ?_
    rw [Measure.map_apply (measurable_walkPartialSum (m + 1)) measurableSet_Ioi,
      Measure.restrict_apply ((measurable_walkPartialSum (m + 1)) measurableSet_Ioi),
      inter_comm]; rfl
  have hρ_le_gA (s : Set ℝ) : ρ.real s ≤ g A := by
    refine (measureReal_mono (subset_univ s)).trans ?_
    rw [Measure.real, show ρ univ = P (⋃ m : ℕ, firstExitAboveEvent A m) by
      rw [measure_iUnion (pairwise_disjoint_firstExitAboveEvent A)
        (measurableSet_firstExitAboveEvent A)]
      simp only [ρ, Measure.sum_apply _ MeasurableSet.univ]
      refine tsum_congr fun m ↦ ?_
      rw [Measure.map_apply (measurable_walkPartialSum (m + 1)) MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]]
    exact ENNReal.toReal_mono (measure_ne_top P _)
      (measure_iUnion_firstExitAboveEvent_le hint hneg hA0.le)
  have hρ_tail_Ioi (t : ℝ) : ρ.real (Ioi t) ≤ μ * (1 - H (t - A)) := by
    rw [Measure.real, hρ_Ioi_eq t]
    exact measureReal_iUnion_firstExitAboveEvent_gt_le hint hneg hA0.le t
  have hρ_tail_Ioc (t : ℝ) : ρ.real (Ioc t (x - A)) ≤ μ * (1 - H (t - A)) :=
    (measureReal_mono Ioc_subset_Ioi_self).trans (hρ_tail_Ioi t)
  have hsplit_g : g x ≤ μ * (1 - H (x - 2 * A)) +
      C_U * ∫ u in Ioc A (x - A), (g (x - u) + ∫ t in Ioc 0 u, g (x - u + t)) ∂ρ := by
    have hsub : {ω | x < lindleyWalkCycleMax ω} ⊆
        E_big ∪ ({ω | x < lindleyWalkCycleMax ω} \ E_big) := fun ω hω ↦ by
      by_cases h : ω ∈ E_big
      · exact Or.inl h
      · exact Or.inr ⟨hω, h⟩
    have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le E_big _)
    have h2 : P.real E_big ≤ μ * (1 - H (x - 2 * A)) := by
      simpa only [show x - A - A = x - 2 * A by ring] using
        measureReal_iUnion_firstExitAboveEvent_gt_le hint hneg hA0.le (x - A)
    have h3 := measureReal_intermediate_exit_le hint hneg hA0 h2Ax
    linarith
  have hibp := integral_exit_kernel_le (ρ := ρ) (x := x) hg_ant hg_nn hg_le1 hA0
  have hterm1 : A * g (x - A) * ρ.real (Ioc A (x - A)) ≤
      M * (A * g A * (1 - H (x - 2 * A - 1))) := by
    have h1 : g (x - A) ≤ M * (1 - H (x - 2 * A - 1)) :=
      (hdom (x - A) ⟨by linarith, by linarith⟩).trans
        (mul_le_mul_of_nonneg_left (hH_ant (by linarith)) hM)
    have hnn1 : 0 ≤ A * (M * (1 - H (x - 2 * A - 1))) :=
      mul_nonneg hA0.le (mul_nonneg hM (hH_nn _))
    calc A * g (x - A) * ρ.real (Ioc A (x - A))
        ≤ A * (M * (1 - H (x - 2 * A - 1))) * g A :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hA0.le) (hρ_le_gA _)
            measureReal_nonneg hnn1
      _ = M * (A * g A * (1 - H (x - 2 * A - 1))) := by ring
  have hint_t (a b : ℝ) :
      IntegrableOn (fun t ↦ g (x - t) * ρ.real (Ioc t (x - A))) (Ioc a b) volume := by
    have hmeas_ρ : Measurable (fun t : ℝ ↦ ρ.real (Ioc t (x - A))) :=
      Antitone.measurable fun t₁ t₂ h₁₂ ↦ measureReal_mono (Ioc_subset_Ioc_left h₁₂)
    refine Integrable.of_bound
      ((hg_meas.comp (measurable_const.sub measurable_id)).mul hmeas_ρ).aestronglyMeasurable
      (ρ.real univ) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn _) measureReal_nonneg)]
    exact (mul_le_mul_of_nonneg_right (hg_le1 _) measureReal_nonneg).trans
      (by rw [one_mul]; exact measureReal_mono (subset_univ _))
  have hterm2 : ∫ t in Ioc A (x - A), g (x - t) * ρ.real (Ioc t (x - A)) ≤
      M * (A * g A * (1 - H (x - 2 * A - 1)) +
        μ * ∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s))) := by
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith : A ≤ 2 * A) (by linarith : 2 * A ≤ x - A),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint_t _ _) (hint_t _ _)]
    have h2a : ∫ t in Ioc A (2 * A), g (x - t) * ρ.real (Ioc t (x - A)) ≤
        M * (A * g A * (1 - H (x - 2 * A - 1))) := by
      have hc : ∫ _ in Ioc A (2 * A), (M * (1 - H (x - 2 * A - 1)) * g A) =
          M * (A * g A * (1 - H (x - 2 * A - 1))) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, show 2 * A - A = A by ring,
          ENNReal.toReal_ofReal hA0.le, smul_eq_mul]; ring
      refine hc ▸ setIntegral_mono_on (hint_t _ _)
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioc fun t ht ↦ ?_
      have hg_le : g (x - t) ≤ M * (1 - H (x - 2 * A - 1)) :=
        (hdom (x - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans
          (mul_le_mul_of_nonneg_left (hH_ant (by linarith [ht.2])) hM)
      exact mul_le_mul hg_le (hρ_le_gA _) measureReal_nonneg (mul_nonneg hM (hH_nn _))
    have h2b : ∫ t in Ioc (2 * A) (x - A), g (x - t) * ρ.real (Ioc t (x - A)) ≤
        M * (μ * ∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s))) := by
      have hsub_int : IntegrableOn (fun t ↦ (M * μ) * ((1 - H (t - A)) * (1 - H (x - t))))
          (Ioc (2 * A) (x - A)) volume := by
        refine (Integrable.of_bound
          (((hH_meas.comp (measurable_id.sub measurable_const)).mul
            (hH_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) 1
          (ae_of_all _ fun t ↦ by
            change ‖(1 - H (t - A)) * (1 - H (x - t))‖ ≤ 1
            rw [Real.norm_of_nonneg (mul_nonneg (hH_nn _) (hH_nn _))]
            nlinarith [hH_nn (t - A), hH_nn (x - t), hH_le1 (t - A), hH_le1 (x - t)])).const_mul _
      have hle : ∫ t in Ioc (2 * A) (x - A), g (x - t) * ρ.real (Ioc t (x - A)) ≤
          ∫ t in Ioc (2 * A) (x - A), (M * μ) * ((1 - H (t - A)) * (1 - H (x - t))) := by
        refine setIntegral_mono_on (hint_t _ _) hsub_int measurableSet_Ioc fun t ht ↦ ?_
        have h1 : g (x - t) ≤ M * (1 - H (x - t)) :=
          hdom (x - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have h3 := mul_le_mul h1 (hρ_tail_Ioc t) measureReal_nonneg (mul_nonneg hM (hH_nn _))
        linarith
      rw [integral_const_mul] at hle
      have hshift : ∫ t in Ioc (2 * A) (x - A), (1 - H (t - A)) * (1 - H (x - t)) =
          ∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s)) := by
        have hmp := measurePreserving_add_right volume A
        have hemb := (MeasurableEquiv.addRight A).measurableEmbedding
        have hpre : (fun s : ℝ ↦ s + A) ⁻¹' Ioc (2 * A) (x - A) = Ioc A (x - A - A) := by
          ext s; simp only [mem_preimage, mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        rw [← hmp.setIntegral_preimage_emb hemb (fun t ↦ (1 - H (t - A)) * (1 - H (x - t)))
          (Ioc (2 * A) (x - A)), hpre]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          rw [add_sub_cancel_right, show x - (s + A) = x - A - s by ring]
      rw [hshift, mul_assoc] at hle
      exact hle
    linarith
  have hg_int_ρ (a b : ℝ) : IntegrableOn (fun u ↦ g (x - u)) (Ioc a b) ρ :=
    Integrable.of_bound (hg_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hg_nn _)]; exact hg_le1 _)
  have hterm3 : ∫ u in Ioc A (x - A), g (x - u) ∂ρ ≤
      M * (g A * (1 - H (x - 2 * A - 1)) + μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) +
        μ * ∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s))) := by
    have hA_le_cut : A ≤ 2 * A + 1 := by linarith
    have hcut_le : 2 * A + 1 ≤ x - A := by linarith
    rw [← Ioc_union_Ioc_eq_Ioc hA_le_cut hcut_le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_int_ρ _ _) (hg_int_ρ _ _)]
    have h3a : ∫ u in Ioc A (2 * A + 1), g (x - u) ∂ρ ≤ M * (g A * (1 - H (x - 2 * A - 1))) := by
      have hle : ∫ u in Ioc A (2 * A + 1), g (x - u) ∂ρ ≤
          ∫ _ in Ioc A (2 * A + 1), (M * (1 - H (x - 2 * A - 1))) ∂ρ :=
        setIntegral_mono_on (hg_int_ρ _ _) (integrableOn_const (measure_ne_top ρ _))
          measurableSet_Ioc fun u hu ↦
            (hdom (x - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).trans
              (mul_le_mul_of_nonneg_left (hH_ant (by linarith [hu.2])) hM)
      rw [setIntegral_const, smul_eq_mul] at hle
      calc ∫ u in Ioc A (2 * A + 1), g (x - u) ∂ρ
          ≤ ρ.real (Ioc A (2 * A + 1)) * (M * (1 - H (x - 2 * A - 1))) := hle
        _ ≤ g A * (M * (1 - H (x - 2 * A - 1))) :=
            mul_le_mul_of_nonneg_right (hρ_le_gA _) (mul_nonneg hM (hH_nn _))
        _ = M * (g A * (1 - H (x - 2 * A - 1))) := by ring
    have h3b : ∫ u in Ioc (2 * A + 1) (x - A), g (x - u) ∂ρ ≤
        M * (μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) +
          μ * ∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s))) := by
      have hH_int_ρ : IntegrableOn (fun u ↦ M * (1 - H (x - u))) (Ioc (2 * A + 1) (x - A)) ρ :=
        (Integrable.of_bound
          (hH_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1
          (ae_of_all _ fun u ↦ by
            change ‖1 - H (x - u)‖ ≤ 1
            rw [Real.norm_of_nonneg (hH_nn _)]; exact hH_le1 _)).const_mul M
      have hdom_ρ : ∫ u in Ioc (2 * A + 1) (x - A), g (x - u) ∂ρ ≤
          M * ∫ u in Ioc (2 * A + 1) (x - A), (1 - H (x - u)) ∂ρ := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hg_int_ρ _ _) hH_int_ρ measurableSet_Ioc fun u hu ↦
          hdom (x - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hslid := setIntegral_antitone_sub_le_sliding (ρ := ρ) (x := x)
        (a := 2 * A + 1) (b := x - A) hH_ant hH_nn hH_le1
      have hint_slid (a b : ℝ) :
          IntegrableOn (fun t ↦ (1 - H (x - t)) * ρ.real (Ioi (t - 1))) (Ioc a b) volume := by
        have hmeas_ρ : Measurable (fun t : ℝ ↦ ρ.real (Ioi (t - 1))) :=
          Antitone.measurable fun t₁ t₂ h₁₂ ↦ measureReal_mono (Ioi_subset_Ioi (by linarith))
        refine Integrable.of_bound
          ((hH_meas.comp (measurable_const.sub measurable_id)).mul hmeas_ρ).aestronglyMeasurable
          (ρ.real univ) (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hH_nn _) measureReal_nonneg)]
        exact (mul_le_mul_of_nonneg_right (hH_le1 _) measureReal_nonneg).trans
          (by rw [one_mul]; exact measureReal_mono (subset_univ _))
      have hslid_split :
          ∫ t in Ioc (2 * A + 1) (x - A + 1), (1 - H (x - t)) * ρ.real (Ioi (t - 1)) =
            (∫ t in Ioc (2 * A + 1) (x - A), (1 - H (x - t)) * ρ.real (Ioi (t - 1))) +
              ∫ t in Ioc (x - A) (x - A + 1), (1 - H (x - t)) * ρ.real (Ioi (t - 1)) := by
        rw [← Ioc_union_Ioc_eq_Ioc hcut_le (by linarith : x - A ≤ x - A + 1),
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint_slid _ _) (hint_slid _ _)]
      have hpart1 : ∫ t in Ioc (2 * A + 1) (x - A), (1 - H (x - t)) * ρ.real (Ioi (t - 1)) ≤
          μ * ∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s)) := by
        have hconv_int : IntegrableOn (fun t ↦ μ * ((1 - H (t - 1 - A)) * (1 - H (x - t))))
            (Ioc (2 * A + 1) (x - A)) volume :=
          (Integrable.of_bound
            ((hH_meas.comp ((measurable_id.sub measurable_const).sub measurable_const)).mul
              (hH_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable 1
            (ae_of_all _ fun t ↦ by
              change ‖(1 - H (t - 1 - A)) * (1 - H (x - t))‖ ≤ 1
              rw [Real.norm_of_nonneg (mul_nonneg (hH_nn _) (hH_nn _))]
              nlinarith [hH_nn (t - 1 - A), hH_nn (x - t),
                hH_le1 (t - 1 - A), hH_le1 (x - t)])).const_mul _
        have hle := setIntegral_mono_on (hint_slid _ _) hconv_int measurableSet_Ioc fun t _ ↦ by
          have h2 := mul_le_mul_of_nonneg_left (hρ_tail_Ioi (t - 1)) (hH_nn (x - t))
          linarith
        rw [integral_const_mul] at hle
        have hshift : ∫ t in Ioc (2 * A + 1) (x - A), (1 - H (t - 1 - A)) * (1 - H (x - t)) =
            ∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s)) := by
          have hmp := measurePreserving_add_right volume (A + 1)
          have hemb := (MeasurableEquiv.addRight (A + 1)).measurableEmbedding
          have hpre : (fun s : ℝ ↦ s + (A + 1)) ⁻¹' Ioc (2 * A + 1) (x - A) =
              Ioc A ((x - A - 1) - A) := by
            ext s; simp only [mem_preimage, mem_Ioc]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
          rw [← hmp.setIntegral_preimage_emb hemb
            (fun t ↦ (1 - H (t - 1 - A)) * (1 - H (x - t))) (Ioc (2 * A + 1) (x - A)), hpre]
          exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
            rw [show s + (A + 1) - 1 - A = s by ring,
              show x - (s + (A + 1)) = (x - A - 1) - s by ring]
        rwa [hshift] at hle
      have hpart2 : ∫ t in Ioc (x - A) (x - A + 1), (1 - H (x - t)) * ρ.real (Ioi (t - 1)) ≤
          μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) := by
        have hc : ∫ _ in Ioc (x - A) (x - A + 1),
            ((1 - H (A - 1)) * (μ * (1 - H (x - 2 * A - 1)))) =
            μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
            ENNReal.toReal_ofReal zero_le_one, one_smul]; ring
        refine hc ▸ setIntegral_mono_on (hint_slid _ _)
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioc fun t ht ↦ ?_
        have h1 : 1 - H (x - t) ≤ 1 - H (A - 1) := hH_ant (by linarith [ht.2])
        have h2 : ρ.real (Ioi (t - 1)) ≤ μ * (1 - H (x - 2 * A - 1)) :=
          (hρ_tail_Ioi (t - 1)).trans
            (mul_le_mul_of_nonneg_left (hH_ant (by linarith [ht.1])) hμ_nn)
        exact mul_le_mul h1 h2 measureReal_nonneg (hH_nn _)
      have hsum3 : ∫ u in Ioc (2 * A + 1) (x - A), (1 - H (x - u)) ∂ρ ≤
          μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) +
            μ * ∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s)) := by
        linarith
      exact hdom_ρ.trans (mul_le_mul_of_nonneg_left hsum3 hM)
    linarith
  have hcomb : ∫ u in Ioc A (x - A), (g (x - u) + ∫ t in Ioc 0 u, g (x - u + t)) ∂ρ ≤
      M * ((1 + 2 * A) * g A * (1 - H (x - 2 * A - 1)) +
        μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) +
        μ * (∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s))) +
        μ * (∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s)))) := by
    calc ∫ u in Ioc A (x - A), (g (x - u) + ∫ t in Ioc 0 u, g (x - u + t)) ∂ρ
        ≤ A * g (x - A) * ρ.real (Ioc A (x - A)) +
            (∫ t in Ioc A (x - A), g (x - t) * ρ.real (Ioc t (x - A))) +
            ∫ u in Ioc A (x - A), g (x - u) ∂ρ := hibp
      _ ≤ M * (A * g A * (1 - H (x - 2 * A - 1))) +
            M * (A * g A * (1 - H (x - 2 * A - 1)) +
              μ * ∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s))) +
            M * (g A * (1 - H (x - 2 * A - 1)) + μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) +
              μ * ∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s))) :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = M * ((1 + 2 * A) * g A * (1 - H (x - 2 * A - 1)) +
            μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) +
            μ * (∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s))) +
            μ * (∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s)))) := by
          ring
  have hmul := mul_le_mul_of_nonneg_left hcomb hC_nn
  linarith

/-- Quantitative asymptotic contraction step: under `IsStrongSubexponential (cdf μZ)` and negative
drift, for any `δ > 0`, there exist `A ≥ 1` and `x₀ > 4 * A` such that whenever
`g(s) ≤ M * (1 - H s)` on `[A, x]` (`x ≥ x₀`, `M ≥ 0`), we have
`g(x) ≤ (μ + δ) * (1 - H x) + δ * M * (1 - H x)`. -/
private lemma exists_linear_contraction_step {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hS : IsStrongSubexponential (cdf μZ)) {δ : ℝ} (hδ : 0 < δ) :
    let P := walkStepLaw μZ
    let μ := ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂P
    let H := cdf μZ
    let g := fun z : ℝ ↦ P.real {ω | z < lindleyWalkCycleMax ω}
    ∃ A ≥ (1 : ℝ), ∃ x₀ > 4 * A, ∀ x ≥ x₀, ∀ M ≥ (0 : ℝ),
      (∀ s ∈ Icc A x, g s ≤ M * (1 - H s)) →
        g x ≤ (μ + δ) * (1 - H x) + δ * M * (1 - H x) := by
  intro P μ H g
  have hlong := hS.isLongTailed
  have hInf : HasInfiniteRightEndpoint H := (isStrongSubexponential_iff.mp hS).2.1
  have hμ_pos : 0 < μ := zero_lt_one.trans_le (one_le_integral_lindleyWalkCycleLen hint hneg)
  let ν := Measure.map lindleyFirstLadderDrop P
  let C_U := (ν.renewalMeasure (Iic 1)).toReal
  have hC_nn : 0 ≤ C_U := ENNReal.toReal_nonneg
  let C₁ : ℝ := C_U + 1
  have hC₁_pos : 0 < C₁ := by linarith
  have hg_ant : Antitone g := fun _ _ h₁₂ ↦ measureReal_mono fun _ h ↦ lt_of_le_of_lt h₁₂ h
  have hg_nn : ∀ z, 0 ≤ g z := fun _ ↦ measureReal_nonneg
  have hH_nn : ∀ t, 0 ≤ 1 - H t := fun t ↦ sub_nonneg.mpr ((isCdf_cdf μZ).le_one t)
  have hAg_lim : Tendsto (fun A : ℝ ↦ A * g A) atTop (𝓝 0) :=
    tendsto_mul_zero_of_antitone_integrableOn hg_ant hg_nn
      (integrableOn_measureReal_lt_lindleyWalkCycleMax hint hneg)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAg_lim
      (Eventually.of_forall hg_nn) ((eventually_ge_atTop (1 : ℝ)).mono fun A hA ↦ ?_)
    nlinarith [hg_nn A]
  have hH_lim : Tendsto (fun A : ℝ ↦ 1 - H (A - 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_cdf_atTop μZ).comp (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_id))
    rw [sub_self] at h1
    exact h1.congr fun A ↦ by simp only [Function.comp_apply, id_eq, sub_eq_add_neg]; rfl
  have hmid_eps : 0 < δ / (8 * C₁ * μ) := by positivity
  obtain ⟨A₁, hA₁_pos, hA₁_mid⟩ := hS.tendsto_convolution_middle_zero hmid_eps
  have hcomb_lim : Tendsto (fun A : ℝ ↦ (1 + 2 * A) * g A) atTop (𝓝 0) := by
    have h := hg_lim.add (hAg_lim.const_mul 2)
    rw [mul_zero, add_zero] at h
    exact h.congr fun A ↦ by ring
  obtain ⟨A, hA1, hA_ge_A1, hAg_small, hHA_small⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop A₁).and
      ((hcomb_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ / (8 * C₁)))).and
        (hH_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ / (8 * C₁ * μ))))))).exists
  have hlt_long := (isLongTailed_iff_pos_sub.mp hlong).2.2
  have hlong_2A : Tendsto (fun x : ℝ ↦ (1 - H (x - 2 * A)) / (1 - H x)) atTop (𝓝 1) :=
    hlt_long (2 * A) (by linarith)
  have hlong_2A1 : Tendsto (fun x : ℝ ↦ (1 - H (x - (2 * A + 1))) / (1 - H x)) atTop (𝓝 1) :=
    hlt_long (2 * A + 1) (by linarith)
  have hlong_A : Tendsto (fun x : ℝ ↦ (1 - H (x - A)) / (1 - H x)) atTop (𝓝 1) :=
    hlt_long A (by linarith)
  have hlong_A1 : Tendsto (fun x : ℝ ↦ (1 - H (x - (A + 1))) / (1 - H x)) atTop (𝓝 1) :=
    hlt_long (A + 1) (by linarith)
  have hmid_shift1 : ∀ᶠ x : ℝ in atTop,
      (∫ s in Ioc A₁ ((x - A) - A₁), (1 - H s) * (1 - H ((x - A) - s))) / (1 - H (x - A)) <
        δ / (8 * C₁ * μ) :=
    (tendsto_atTop_add_const_right _ (-A) tendsto_id).eventually hA₁_mid
  have hmid_shift2 : ∀ᶠ x : ℝ in atTop,
      (∫ s in Ioc A₁ ((x - A - 1) - A₁), (1 - H s) * (1 - H ((x - A - 1) - s))) /
        (1 - H (x - A - 1)) < δ / (8 * C₁ * μ) :=
    ((tendsto_atTop_add_const_right _ (-(A + 1)) tendsto_id).eventually hA₁_mid).mono fun x hx ↦ by
      have heq : id x + -(A + 1) = x - A - 1 := by simp only [id_eq]; ring
      simpa only [heq] using hx
  have hev_all : ∀ᶠ x : ℝ in atTop,
      4 * A < x ∧
      (1 - H (x - 2 * A)) / (1 - H x) < 1 + δ / μ ∧
      (1 - H (x - (2 * A + 1))) / (1 - H x) < 2 ∧
      (1 - H (x - A)) / (1 - H x) < 2 ∧
      (1 - H (x - (A + 1))) / (1 - H x) < 2 ∧
      (∫ s in Ioc A₁ ((x - A) - A₁), (1 - H s) * (1 - H ((x - A) - s))) / (1 - H (x - A)) <
        δ / (8 * C₁ * μ) ∧
      (∫ s in Ioc A₁ ((x - A - 1) - A₁), (1 - H s) * (1 - H ((x - A - 1) - s))) /
        (1 - H (x - A - 1)) < δ / (8 * C₁ * μ) :=
    (eventually_gt_atTop (4 * A)).and <|
      (hlong_2A.eventually (Iio_mem_nhds (by linarith [div_pos hδ hμ_pos]))).and <|
      (hlong_2A1.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and <|
      (hlong_A.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and <|
      (hlong_A1.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and <|
      hmid_shift1.and hmid_shift2
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hev_all
  refine ⟨A, hA1, max x₁ (4 * A + 1), by linarith [le_max_right x₁ (4 * A + 1)],
    fun x hx M hM hdom ↦ ?_⟩
  obtain ⟨h4Ax, hr_2A, hr_2A1, hr_A, hr_A1, hm1, hm2⟩ := hx₁ x ((le_max_left x₁ _).trans hx)
  have h1x : 0 < 1 - H x := hInf.one_sub_pos x
  have h1xA : 0 < 1 - H (x - A) := hInf.one_sub_pos (x - A)
  have h1xA1 : 0 < 1 - H (x - A - 1) := hInf.one_sub_pos (x - A - 1)
  have hstep := measureReal_lindleyWalkCycleMax_le_linear_step hint hneg hA1 h4Ax hM hdom
  have hH_meas : Measurable (fun t ↦ 1 - H t) :=
    (Antitone.measurable fun _ _ h₁₂ ↦ by linarith [(isCdf_cdf μZ).monotone h₁₂])
  have hint_conv (X a b : ℝ) :
      IntegrableOn (fun s ↦ (1 - H s) * (1 - H (X - s))) (Ioc a b) volume :=
    Integrable.of_bound
      (hH_meas.mul (hH_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable 1
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hH_nn _) (hH_nn _))]
        nlinarith [hH_nn s, hH_nn (X - s), (isCdf_cdf μZ).nonneg s, (isCdf_cdf μZ).nonneg (X - s)])
  have hmid1_le : ∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s)) ≤
      (δ / (4 * C₁ * μ)) * (1 - H x) := by
    have hsub : Ioc A (x - A - A) ⊆ Ioc A₁ ((x - A) - A₁) :=
      Ioc_subset_Ioc hA_ge_A1 (by linarith)
    have hmono := setIntegral_mono_set (hint_conv (x - A) A₁ ((x - A) - A₁))
      (Eventually.of_forall fun _ ↦ mul_nonneg (hH_nn _) (hH_nn _)) (Eventually.of_forall hsub)
    have h1 := (div_lt_iff₀ h1xA).mp hm1
    have h2 : 1 - H (x - A) < 2 * (1 - H x) := (div_lt_iff₀ h1x).mp hr_A
    calc ∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s))
        ≤ (δ / (8 * C₁ * μ)) * (1 - H (x - A)) := hmono.trans h1.le
      _ ≤ (δ / (8 * C₁ * μ)) * (2 * (1 - H x)) :=
          mul_le_mul_of_nonneg_left h2.le (by positivity)
      _ = (δ / (4 * C₁ * μ)) * (1 - H x) := by
          field_simp [hC₁_pos.ne', hμ_pos.ne']; ring
  have hmid2_le : ∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s)) ≤
      (δ / (4 * C₁ * μ)) * (1 - H x) := by
    have hsub : Ioc A ((x - A - 1) - A) ⊆ Ioc A₁ ((x - A - 1) - A₁) :=
      Ioc_subset_Ioc hA_ge_A1 (by linarith)
    have hmono := setIntegral_mono_set (hint_conv (x - A - 1) A₁ ((x - A - 1) - A₁))
      (Eventually.of_forall fun _ ↦ mul_nonneg (hH_nn _) (hH_nn _)) (Eventually.of_forall hsub)
    have h1 := (div_lt_iff₀ h1xA1).mp hm2
    have h2 : 1 - H (x - A - 1) < 2 * (1 - H x) := by
      have hr' : (1 - H (x - A - 1)) / (1 - H x) < 2 := by
        simpa only [show x - (A + 1) = x - A - 1 by ring] using hr_A1
      exact (div_lt_iff₀ h1x).mp hr'
    calc ∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s))
        ≤ (δ / (8 * C₁ * μ)) * (1 - H (x - A - 1)) := hmono.trans h1.le
      _ ≤ (δ / (8 * C₁ * μ)) * (2 * (1 - H x)) :=
          mul_le_mul_of_nonneg_left h2.le (by positivity)
      _ = (δ / (4 * C₁ * μ)) * (1 - H x) := by
          field_simp [hC₁_pos.ne', hμ_pos.ne']; ring
  have hbig_le : μ * (1 - H (x - 2 * A)) ≤ (μ + δ) * (1 - H x) := by
    have h1 : 1 - H (x - 2 * A) < (1 + δ / μ) * (1 - H x) := (div_lt_iff₀ h1x).mp hr_2A
    have h2 := mul_le_mul_of_nonneg_left h1.le hμ_pos.le
    calc μ * (1 - H (x - 2 * A))
        ≤ μ * ((1 + δ / μ) * (1 - H x)) := h2
      _ = (μ + δ) * (1 - H x) := by field_simp [hμ_pos.ne']
  have h2A1_le : 1 - H (x - 2 * A - 1) ≤ 2 * (1 - H x) := by
    have hr' : (1 - H (x - 2 * A - 1)) / (1 - H x) < 2 := by
      simpa only [show x - (2 * A + 1) = x - 2 * A - 1 by ring] using hr_2A1
    exact ((div_lt_iff₀ h1x).mp hr').le
  have ht1 : (1 + 2 * A) * g A * (1 - H (x - 2 * A - 1)) ≤ (δ / (4 * C₁)) * (1 - H x) := by
    calc (1 + 2 * A) * g A * (1 - H (x - 2 * A - 1))
        ≤ (δ / (8 * C₁)) * (2 * (1 - H x)) :=
          mul_le_mul hAg_small.le h2A1_le (hH_nn _) (by positivity)
      _ = (δ / (4 * C₁)) * (1 - H x) := by field_simp [hC₁_pos.ne']; ring
  have ht2 : μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) ≤ (δ / (4 * C₁)) * (1 - H x) := by
    have h1 : μ * (1 - H (A - 1)) ≤ δ / (8 * C₁) := by
      have h := mul_le_mul_of_nonneg_left hHA_small.le hμ_pos.le
      calc μ * (1 - H (A - 1)) ≤ μ * (δ / (8 * C₁ * μ)) := h
        _ = δ / (8 * C₁) := by field_simp [hμ_pos.ne']
    calc μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1))
        ≤ (δ / (8 * C₁)) * (2 * (1 - H x)) :=
          mul_le_mul h1 h2A1_le (hH_nn _) (by positivity)
      _ = (δ / (4 * C₁)) * (1 - H x) := by field_simp [hC₁_pos.ne']; ring
  have ht3 : μ * (∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s))) ≤
      (δ / (4 * C₁)) * (1 - H x) := by
    have h := mul_le_mul_of_nonneg_left hmid1_le hμ_pos.le
    calc μ * (∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s)))
        ≤ μ * ((δ / (4 * C₁ * μ)) * (1 - H x)) := h
      _ = (δ / (4 * C₁)) * (1 - H x) := by field_simp [hμ_pos.ne']
  have ht4 : μ * (∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s))) ≤
      (δ / (4 * C₁)) * (1 - H x) := by
    have h := mul_le_mul_of_nonneg_left hmid2_le hμ_pos.le
    calc μ * (∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s)))
        ≤ μ * ((δ / (4 * C₁ * μ)) * (1 - H x)) := h
      _ = (δ / (4 * C₁)) * (1 - H x) := by field_simp [hμ_pos.ne']
  have hsum4 :
      (1 + 2 * A) * g A * (1 - H (x - 2 * A - 1)) +
        μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) +
        μ * (∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s))) +
        μ * (∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s))) ≤
      (δ / C₁) * (1 - H x) := by
    have h4eq : (δ / (4 * C₁)) * (1 - H x) + (δ / (4 * C₁)) * (1 - H x) +
        (δ / (4 * C₁)) * (1 - H x) + (δ / (4 * C₁)) * (1 - H x) = (δ / C₁) * (1 - H x) := by
      field_simp [hC₁_pos.ne']; ring
    linarith
  have hrem_le : C_U * M * ((1 + 2 * A) * g A * (1 - H (x - 2 * A - 1)) +
      μ * (1 - H (A - 1)) * (1 - H (x - 2 * A - 1)) +
      μ * (∫ s in Ioc A (x - A - A), (1 - H s) * (1 - H (x - A - s))) +
      μ * (∫ s in Ioc A ((x - A - 1) - A), (1 - H s) * (1 - H ((x - A - 1) - s)))) ≤
      δ * M * (1 - H x) := by
    have hCU_div : C_U * (δ / C₁) ≤ δ := by
      have h1 : C_U ≤ C₁ := by linarith
      calc C_U * (δ / C₁) ≤ C₁ * (δ / C₁) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = δ := mul_div_cancel₀ δ hC₁_pos.ne'
    calc C_U * M * _ ≤ C_U * M * ((δ / C₁) * (1 - H x)) :=
          mul_le_mul_of_nonneg_left hsum4 (mul_nonneg hC_nn hM)
      _ = (C_U * (δ / C₁)) * (M * (1 - H x)) := by ring
      _ ≤ δ * (M * (1 - H x)) :=
          mul_le_mul_of_nonneg_right hCU_div (mul_nonneg hM h1x.le)
      _ = δ * M * (1 - H x) := by ring
  linarith

/-- Uniform `O(1 - cdf μZ x)` bootstrap bound for `lindleyWalkCycleMax` under
`IsStrongSubexponential (cdf μZ)` and negative drift. -/
private lemma exists_uniform_cycleMax_ratio_bound {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hS : IsStrongSubexponential (cdf μZ)) :
    ∃ C > (0 : ℝ), ∀ s : ℝ,
      (walkStepLaw μZ).real {ω | s < lindleyWalkCycleMax ω} ≤ C * (1 - cdf μZ s) := by
  let P := walkStepLaw μZ
  let μ := ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂P
  let H := cdf μZ
  let g := fun z : ℝ ↦ P.real {ω | z < lindleyWalkCycleMax ω}
  have hg_le1 : ∀ t, g t ≤ 1 := fun _ ↦
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hInf : HasInfiniteRightEndpoint H := (isStrongSubexponential_iff.mp hS).2.1
  have hμ_pos : 0 < μ := zero_lt_one.trans_le (one_le_integral_lindleyWalkCycleLen hint hneg)
  obtain ⟨A, hA1, x₀, hx₀, hstep⟩ := exists_linear_contraction_step hint hneg hS
    (δ := (1 / 2 : ℝ)) (by norm_num)
  let C : ℝ := max (1 / (1 - H x₀)) (2 * (μ + 1 / 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have h1x₀ : 0 < 1 - H x₀ := hInf.one_sub_pos x₀
  have hbound_ge (x : ℝ) (hx : x₀ ≤ x) : g x ≤ C * (1 - H x) := by
    let S_set : Set ℝ := (fun t ↦ g t / (1 - H t)) '' Icc A x
    have hS_ne : S_set.Nonempty := ⟨g x / (1 - H x), x, ⟨by linarith, le_rfl⟩, rfl⟩
    have hS_bdd : BddAbove S_set := by
      refine ⟨1 / (1 - H x), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have h1t : 1 - H x ≤ 1 - H t := by linarith [(isCdf_cdf μZ).monotone ht.2]
      calc g t / (1 - H t) ≤ 1 / (1 - H t) :=
            div_le_div_of_nonneg_right (hg_le1 t) (hInf.one_sub_pos t).le
        _ ≤ 1 / (1 - H x) := one_div_le_one_div_of_le (hInf.one_sub_pos x) h1t
    let M : ℝ := sSup S_set
    have hM_nn : 0 ≤ M := by
      have hmem : g x / (1 - H x) ∈ S_set := ⟨x, ⟨by linarith, le_rfl⟩, rfl⟩
      exact (div_nonneg measureReal_nonneg (hInf.one_sub_pos x).le).trans (le_csSup hS_bdd hmem)
    have hdom_M : ∀ s ∈ Icc A x, g s ≤ M * (1 - H s) := fun s hs ↦ by
      have hle : g s / (1 - H s) ≤ M := le_csSup hS_bdd ⟨s, hs, rfl⟩
      exact (div_le_iff₀ (hInf.one_sub_pos s)).mp hle
    have hM_le_C : M ≤ C := by
      have hM_self : M ≤ max (1 / (1 - H x₀)) ((μ + 1 / 2) + (1 / 2) * M) := by
        refine csSup_le hS_ne ?_
        rintro _ ⟨t, ht, rfl⟩
        rcases le_or_gt t x₀ with htx | hxt
        · refine le_trans ?_ (le_max_left _ _)
          have h1t : 1 - H x₀ ≤ 1 - H t := by linarith [(isCdf_cdf μZ).monotone htx]
          calc g t / (1 - H t) ≤ 1 / (1 - H t) :=
                div_le_div_of_nonneg_right (hg_le1 t) (hInf.one_sub_pos t).le
            _ ≤ 1 / (1 - H x₀) := one_div_le_one_div_of_le h1x₀ h1t
        · refine le_trans ?_ (le_max_right _ _)
          have hsub : ∀ s ∈ Icc A t, g s ≤ M * (1 - H s) :=
            fun s hs ↦ hdom_M s ⟨hs.1, hs.2.trans ht.2⟩
          have hgt := hstep t hxt.le M hM_nn hsub
          refine (div_le_iff₀ (hInf.one_sub_pos t)).mpr ?_
          linarith
      rcases le_max_iff.mp hM_self with h1 | h2
      · exact h1.trans (le_max_left _ _)
      · exact (show M ≤ 2 * (μ + 1 / 2) by linarith).trans (le_max_right _ _)
    exact (hdom_M x ⟨by linarith, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_right hM_le_C (hInf.one_sub_pos x).le)
  refine ⟨C, hC_pos, fun s ↦ ?_⟩
  rcases le_or_gt x₀ s with hs | hs
  · exact hbound_ge s hs
  · have h1s : 1 - H x₀ ≤ 1 - H s := by linarith [(isCdf_cdf μZ).monotone hs.le]
    have h1_le : (1 : ℝ) ≤ (1 / (1 - H x₀)) * (1 - H s) := by
      rw [one_div_mul_eq_div, one_le_div h1x₀]; exact h1s
    exact (hg_le1 s).trans
      (h1_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hInf.one_sub_pos s).le))

/-- **Asymptotic upper bound for `lindleyWalkCycleMax`**: under negative drift and strong
subexponentiality `IsStrongSubexponential (cdf μZ)`, for every `ε > 0`, eventually
`(walkStepLaw μZ).real {ω | x < lindleyWalkCycleMax ω} ≤ (1 + ε) * μ * (1 - cdf μZ x)`. -/
private lemma eventually_measureReal_lindleyWalkCycleMax_le {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hS : IsStrongSubexponential (cdf μZ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop,
      (walkStepLaw μZ).real {ω | x < lindleyWalkCycleMax ω} ≤
        (1 + ε) * (∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂walkStepLaw μZ) * (1 - cdf μZ x) := by
  let P := walkStepLaw μZ
  let μ := ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂P
  let H := cdf μZ
  have hμ_pos : 0 < μ := zero_lt_one.trans_le (one_le_integral_lindleyWalkCycleLen hint hneg)
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_uniform_cycleMax_ratio_bound hint hneg hS
  let δ : ℝ := ε * μ / (1 + C)
  have hδ : 0 < δ := by positivity
  obtain ⟨A, _, x₀, _, hstep⟩ := exists_linear_contraction_step hint hneg hS hδ
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have h1 := hstep x hx C hC_pos.le (fun s _ ↦ hC_bound s)
  have hcoeff : (μ + δ) + δ * C = (1 + ε) * μ := by
    dsimp only [δ]; field_simp [(show 1 + C ≠ 0 by linarith)]; ring
  calc P.real {ω | x < lindleyWalkCycleMax ω}
      ≤ (μ + δ) * (1 - H x) + δ * C * (1 - H x) := h1
    _ = ((μ + δ) + δ * C) * (1 - H x) := by ring
    _ = (1 + ε) * μ * (1 - H x) := by rw [hcoeff]

end CycleMaxUpperBound

/-! ### 2. Asmussen / Foss–Zachary Cycle-Maximum Tail Asymptotics and Tail Equivalence -/

section CycleMaxMainTheorems

/-- **Asmussen / Foss–Zachary cycle-maximum tail asymptotic**: for any negative-drift increment
probability measure `μZ` with strongly subexponential CDF, the cycle-maximum tail satisfies
`P(M_τ > x) / (μ * (1 - cdf μZ x)) → 1` as `x → +∞`, where `μ = ∫ τ ∂walkStepLaw μZ`. -/
theorem tendsto_measureReal_lindleyWalkCycleMax_div {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hS : IsStrongSubexponential (cdf μZ)) :
    Tendsto (fun x : ℝ ↦ (walkStepLaw μZ).real {ω | x < lindleyWalkCycleMax ω} /
        ((∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂walkStepLaw μZ) * (1 - cdf μZ x)))
      atTop (𝓝 1) := by
  let P := walkStepLaw μZ
  let μ := ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂P
  have hμ_pos : 0 < μ := zero_lt_one.trans_le (one_le_integral_lindleyWalkCycleLen hint hneg)
  have hInf : HasInfiniteRightEndpoint (cdf μZ) := (isStrongSubexponential_iff.mp hS).2.1
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_le_measureReal_lindleyWalkCycleMax hint hneg hInf (half_pos hε),
    eventually_measureReal_lindleyWalkCycleMax_le hint hneg hS (half_pos hε)] with x hlb hub
  have hden : 0 < μ * (1 - cdf μZ x) := mul_pos hμ_pos (hInf.one_sub_pos x)
  have h1 : 1 - ε / 2 ≤ P.real {ω | x < lindleyWalkCycleMax ω} / (μ * (1 - cdf μZ x)) := by
    rw [le_div_iff₀ hden]; linarith
  have h2 : P.real {ω | x < lindleyWalkCycleMax ω} / (μ * (1 - cdf μZ x)) ≤ 1 + ε / 2 := by
    rw [div_le_iff₀ hden]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Strict tail-equivalence for the power CDF of `lindleyWalkCycleMax`**: under negative drift
and strong subexponentiality `IsStrongSubexponential (cdf μZ)`, the power CDF
`x ↦ (cdf ((walkStepLaw μZ).map lindleyWalkCycleMax) x) ^ μ⁻¹` (with `μ = ∫ τ ∂walkStepLaw μZ`)
is strictly tail-equivalent to `cdf μZ`. -/
theorem isStrictlyTailEquivalent_rpow_cdf_lindleyWalkCycleMax {μZ : Measure ℝ}
    [IsProbabilityMeasure μZ] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hS : IsStrongSubexponential (cdf μZ)) :
    IsStrictlyTailEquivalent
      (fun x ↦ (cdf ((walkStepLaw μZ).map lindleyWalkCycleMax) x) ^
        (∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂walkStepLaw μZ)⁻¹)
      (cdf μZ) := by
  let P := walkStepLaw μZ
  let μ := ∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂P
  let νM : Measure ℝ := P.map lindleyWalkCycleMax
  have hprob_M : IsProbabilityMeasure νM :=
    (Measure.isProbabilityMeasure_map_iff measurable_lindleyWalkCycleMax.aemeasurable).mpr
      inferInstance
  have hμ_pos : 0 < μ := zero_lt_one.trans_le (one_le_integral_lindleyWalkCycleLen hint hneg)
  have hInf_H : HasInfiniteRightEndpoint (cdf μZ) := (isStrongSubexponential_iff.mp hS).2.1
  have hsurv_M (x : ℝ) : 1 - cdf νM x = P.real {ω | x < lindleyWalkCycleMax ω} := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      map_measureReal_apply measurable_lindleyWalkCycleMax measurableSet_Ioi]; rfl
  have hratio := tendsto_measureReal_lindleyWalkCycleMax_div hint hneg hS
  have hInf_M : HasInfiniteRightEndpoint (cdf νM) := by
    rw [hasInfiniteRightEndpoint_iff]
    intro x
    obtain ⟨y, hyx, hy⟩ := ((eventually_ge_atTop x).and
      (hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))).exists
    have hpos_y : 0 < P.real {ω | y < lindleyWalkCycleMax ω} := by
      have hden : 0 < μ * (1 - cdf μZ y) := mul_pos hμ_pos (hInf_H.one_sub_pos y)
      have hgt := (lt_div_iff₀ hden).mp hy
      linarith
    have hpos_x : 0 < 1 - cdf νM x := by
      rw [hsurv_M x]
      exact hpos_y.trans_le (measureReal_mono fun _ h ↦ lt_of_le_of_lt hyx h)
    linarith
  have hEnd_pow : cdfRightEndpoint (fun x ↦ (cdf νM x) ^ μ⁻¹) = ⊤ := by
    rw [cdfRightEndpoint_rpow (isCdf_cdf νM) (inv_pos.mpr hμ_pos),
      (isCdf_cdf νM).cdfRightEndpoint_eq_top_iff.mpr hInf_M]
  have hEnd_H : cdfRightEndpoint (cdf μZ) = ⊤ :=
    (isCdf_cdf μZ).cdfRightEndpoint_eq_top_iff.mpr hInf_H
  refine isStrictlyTailEquivalent_iff.mpr ⟨hEnd_pow.trans hEnd_H.symm, ?_⟩
  rw [cdfRightEndpointLeftFilter_of_eq_top hEnd_pow]
  have hderiv : HasDerivAt (fun u : ℝ ↦ u ^ μ⁻¹) μ⁻¹ 1 := by
    simpa [one_rpow] using (hasDerivAt_id (1 : ℝ)).rpow_const (p := μ⁻¹) (Or.inl one_ne_zero)
  have hslope : Tendsto (fun u : ℝ ↦ (1 - u ^ μ⁻¹) / (1 - u)) (𝓝[≠] (1 : ℝ)) (𝓝 μ⁻¹) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine h1.congr' (eventually_nhdsWithin_of_forall fun u (hu : u ≠ 1) ↦ ?_)
    simp only [slope, vsub_eq_sub, one_rpow, smul_eq_mul, inv_mul_eq_div]
    have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu
    have hne' : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
    field_simp [hne, hne']; ring
  have hcdf_nhds : Tendsto (fun x : ℝ ↦ cdf νM x) atTop (𝓝[≠] (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_cdf_atTop νM)
      (Eventually.of_forall fun x ↦ (hasInfiniteRightEndpoint_iff.mp hInf_M x).ne)
  have hpow_ratio : Tendsto (fun x : ℝ ↦ (1 - (cdf νM x) ^ μ⁻¹) / (1 - cdf νM x)) atTop (𝓝 μ⁻¹) :=
    hslope.comp hcdf_nhds
  have hprod : Tendsto (fun x : ℝ ↦ ((1 - (cdf νM x) ^ μ⁻¹) / (1 - cdf νM x)) *
      (P.real {ω | x < lindleyWalkCycleMax ω} / (μ * (1 - cdf μZ x)))) atTop (𝓝 (μ⁻¹ * 1)) :=
    hpow_ratio.mul hratio
  have hrecip : Tendsto (fun x : ℝ ↦ (1 - (cdf νM x) ^ μ⁻¹) / (1 - cdf μZ x)) atTop (𝓝 1) := by
    have hmul := hprod.const_mul μ
    rw [mul_one, mul_inv_cancel₀ hμ_pos.ne'] at hmul
    refine hmul.congr fun x ↦ ?_
    have h1M : 1 - cdf νM x ≠ 0 := (hInf_M.one_sub_pos x).ne'
    have h1H : 1 - cdf μZ x ≠ 0 := (hInf_H.one_sub_pos x).ne'
    rw [← hsurv_M x]
    field_simp [hμ_pos.ne', h1M, h1H]
  simpa only [inv_one, inv_div] using hrecip.inv₀ one_ne_zero

end CycleMaxMainTheorems

/-! ### 3. Concrete Shifted-Pareto Witness -/

section ShiftedParetoWitness

/-- The shifted Pareto law `μ_Z = law(Y - 3)` with `Y ~ Pareto(1, 2)` is strongly subexponential. -/
theorem isStrongSubexponential_cdf_shiftedPareto :
    IsStrongSubexponential (cdf ((paretoMeasure 1 2).map (fun y : ℝ ↦ y - 3))) := by
  have hprob : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure one_pos two_pos
  have hmeas : Measurable (fun y : ℝ ↦ y - 3) := measurable_id.sub measurable_const
  have hshift : cdf ((paretoMeasure 1 2).map (fun y : ℝ ↦ y - 3)) =
      fun x : ℝ ↦ cdf (paretoMeasure 1 2) (x + 3) := by
    ext x
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic]
    congr 1; ext y; simp only [mem_preimage, mem_Iic]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hshift]
  exact (isStrongSubexponential_cdf_paretoMeasure one_pos (by norm_num : (1 : ℝ) < 2)).shift 3

/-- Helper: integrability and mean `-1` of the shifted Pareto increment law
`(paretoMeasure 1 2).map (· - 3)`. -/
private lemma integrable_and_integral_shiftedPareto :
    let μZ := (paretoMeasure 1 2).map (fun y : ℝ ↦ y - 3)
    IsProbabilityMeasure μZ ∧ Integrable id μZ ∧ ∫ z, z ∂μZ = -1 := by
  intro μZ
  have hprobP : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure one_pos two_pos
  have hmeas : Measurable (fun y : ℝ ↦ y - 3) := measurable_id.sub measurable_const
  have hprob : IsProbabilityMeasure μZ := inferInstance
  have hint_P : Integrable id (paretoMeasure 1 2) :=
    (integrable_id_paretoMeasure_iff one_pos two_pos).mpr (by norm_num)
  have hint_sub : Integrable (fun y : ℝ ↦ y - 3) (paretoMeasure 1 2) :=
    hint_P.sub (integrable_const (3 : ℝ))
  have hint : Integrable id μZ :=
    (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).mpr hint_sub
  have hmean : ∫ z, z ∂μZ = -1 := by
    have hmap := integral_map hmeas.aemeasurable (aestronglyMeasurable_id (μ := μZ))
    simp only [id_eq] at hmap
    rw [hmap, integral_sub (f := fun y : ℝ ↦ y) hint_P (integrable_const (3 : ℝ)),
      integral_id_paretoMeasure one_pos (by norm_num), integral_const, probReal_univ, one_smul]
    norm_num
  exact ⟨hprob, hint, hmean⟩

/-- Concrete stationary tail-dominance witness: for shifted Pareto increments
`(paretoMeasure 1 2).map (· - 3)` (mean `-1 < 0`), the increment tail is negligible relative to
the stationary Lindley tail. -/
theorem tendsto_one_sub_cdf_div_lindleyStationary_shiftedPareto :
    let μZ := (paretoMeasure 1 2).map (fun y : ℝ ↦ y - 3)
    Tendsto (fun x ↦ (1 - cdf μZ x) / (1 - cdf (lindleyStationaryMeasure μZ) x))
      atTop (𝓝 0) := by
  intro μZ
  obtain ⟨hprob, hint, hmean⟩ := integrable_and_integral_shiftedPareto
  exact tendsto_one_sub_cdf_div_one_sub_cdf_lindleyStationaryMeasure_zero hint (by linarith)
    isStrongSubexponential_cdf_shiftedPareto.isLongTailed

/-- Concrete cycle-maximum tail-asymptotic witness: for shifted Pareto increments
`(paretoMeasure 1 2).map (· - 3)` (mean `-1 < 0`),
`P(M_τ > x) / (E[τ] * (1 - cdf μZ x)) → 1` as `x → +∞`. -/
theorem tendsto_measureReal_lindleyWalkCycleMax_div_shiftedPareto :
    let μZ := (paretoMeasure 1 2).map (fun y : ℝ ↦ y - 3)
    Tendsto (fun x : ℝ ↦ (walkStepLaw μZ).real {ω | x < lindleyWalkCycleMax ω} /
        ((∫ ω, (lindleyWalkCycleLen ω : ℝ) ∂walkStepLaw μZ) * (1 - cdf μZ x)))
      atTop (𝓝 1) := by
  intro μZ
  obtain ⟨hprob, hint, hmean⟩ := integrable_and_integral_shiftedPareto
  exact tendsto_measureReal_lindleyWalkCycleMax_div hint (by linarith)
    isStrongSubexponential_cdf_shiftedPareto

end ShiftedParetoWitness

end ProbabilityTheory

end
