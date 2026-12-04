module

public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.EmpiricalProcess.Bousquet
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Kiefer's Law of the Iterated Logarithm for Uniform-Cube Empirical Discrepancy

Kiefer's upper and lower laws of the iterated logarithm (`limsup = 1` for $d \ge 1$) and
almost-sure vanishing normalized discrepancy for i.i.d. uniform sequences on $[0, 1]^d$ under
`ProbabilityTheory.uniformCubeSeqMeasure d`.

## Main declarations

- `ProbabilityTheory.ae_eventually_linfExtremeDiscrepancy_div_le`,
  `ProbabilityTheory.ae_eventually_linfStarDiscrepancy_div_le`,
  `ProbabilityTheory.ae_tendsto_linfExtremeDiscrepancy_div_nhds_zero`,
  `ProbabilityTheory.ae_tendsto_linfStarDiscrepancy_div_nhds_zero`:
  Kiefer upper LIL and almost-sure vanishing discrepancy for all $d \in \mathbb{N}$.
- `ProbabilityTheory.ae_frequently_linfStarDiscrepancy_div_ge`,
  `ProbabilityTheory.ae_limsup_linfStarDiscrepancy_eq_one`,
  `ProbabilityTheory.ae_limsup_linfExtremeDiscrepancy_eq_one`:
  matching lower LIL and exact $\limsup = 1$ for $d \ge 1$.
- `ProbabilityTheory.exists_nontrivial_kiefer_lil_witness`:
  `[Nontrivial]` $d = 1$ witness for Kiefer's LIL.
-/

@[expose] public section

open Filter MeasureTheory NumberTheory.Discrepancy Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Kiefer Upper Law of the Iterated Logarithm and Vanishing Discrepancy -/

private noncomputable def ratBoxCentered (d : ℕ) (p : RatAxisBoxIdx d) (z : Fin d → ℝ) : ℝ :=
  (axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)).indicator (1 : (Fin d → ℝ) → ℝ) z -
    volume.real (axisBox (ratVecCast p.1.1) (ratVecCast p.1.2))

private lemma measurable_ratBoxCentered (d : ℕ) (p : RatAxisBoxIdx d) :
    Measurable (ratBoxCentered d p) :=
  (measurable_const.indicator
    (measurableSet_axisBox (ratVecCast p.1.1) (ratVecCast p.1.2))).sub measurable_const

private lemma abs_ratBoxCentered_le_one (d : ℕ) (p : RatAxisBoxIdx d) (z : Fin d → ℝ) :
    |ratBoxCentered d p z| ≤ 1 := by
  obtain ⟨hx, hy, hxy⟩ := ratAxisBoxIdx_mem_Icc p
  have hv0 : 0 ≤ volume.real (axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)) := measureReal_nonneg
  have hv1 : volume.real (axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)) ≤ 1 := by
    rw [volume_real_axisBox hxy]
    exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hxy i)) fun i _ ↦ by
      have h1 : 0 ≤ ratVecCast p.1.1 i := hx.1 i
      have h2 : ratVecCast p.1.2 i ≤ 1 := hy.2 i; linarith
  dsimp only [ratBoxCentered]; by_cases hz : z ∈ axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)
  · simp only [hz, Set.indicator_of_mem, Pi.one_apply, abs_le]; constructor <;> linarith
  · simp [hz, abs_of_nonneg hv0, hv1]

private lemma integral_ratBoxCentered (d : ℕ) (p : RatAxisBoxIdx d) :
    ∫ z, ratBoxCentered d p z ∂(uniformCubeMeasure d) = 0 := by
  obtain ⟨hx, hy, hxy⟩ := ratAxisBoxIdx_mem_Icc p
  have hB : MeasurableSet (axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)) :=
    measurableSet_axisBox _ _
  have hind_int : Integrable ((axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)).indicator
      (1 : (Fin d → ℝ) → ℝ)) (uniformCubeMeasure d) := (integrable_const (1 : ℝ)).indicator hB
  dsimp only [ratBoxCentered]
  rw [integral_sub hind_int (integrable_const _),
    integral_indicator_one hB, integral_const, probReal_univ, one_smul,
    uniformCubeMeasure_real_axisBox hx hy hxy, volume_real_axisBox hxy, sub_self]

private lemma integral_sq_ratBoxCentered_le (d : ℕ) (p : RatAxisBoxIdx d) :
    ∫ z, (ratBoxCentered d p z) ^ 2 ∂(uniformCubeMeasure d) ≤ 1 / 4 := by
  obtain ⟨hx, hy, hxy⟩ := ratAxisBoxIdx_mem_Icc p
  let v : ℝ := volume.real (axisBox (ratVecCast p.1.1) (ratVecCast p.1.2))
  have hB : MeasurableSet (axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)) :=
    measurableSet_axisBox _ _
  have hind_int : Integrable ((axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)).indicator
      (1 : (Fin d → ℝ) → ℝ)) (uniformCubeMeasure d) := (integrable_const (1 : ℝ)).indicator hB
  have hsq_eq : (fun z ↦ (ratBoxCentered d p z) ^ 2) = fun z ↦ (1 - 2 * v) * (axisBox
      (ratVecCast p.1.1) (ratVecCast p.1.2)).indicator (1 : (Fin d → ℝ) → ℝ) z + v ^ 2 := by
    ext z; dsimp only [ratBoxCentered, v]
    by_cases hz : z ∈ axisBox (ratVecCast p.1.1) (ratVecCast p.1.2) <;> simp [hz]; ring
  rw [hsq_eq, integral_add (hind_int.const_mul _)
    (integrable_const _), integral_const_mul, integral_indicator_one hB, integral_const,
    probReal_univ, one_smul, uniformCubeMeasure_real_axisBox hx hy hxy, ← volume_real_axisBox hxy]
  change (1 - 2 * v) * v + v ^ 2 ≤ 1 / 4; nlinarith [sq_nonneg (v - 1 / 2)]

private lemma sum_Ico_ratBoxCentered_eq {d : ℕ} (p : RatAxisBoxIdx d) (ω : ℕ → Fin d → ℝ)
    (k N : ℕ) :
    ∑ i ∈ Finset.Ico k N, ratBoxCentered d p (ω (i + 1)) =
      localDiscrepancy (fun j : Fin (N - k) ↦ ω (k + j.val + 1))
        (axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)) := by
  rw [localDiscrepancy_def, cast_pointCount_eq_sum_indicator, Fin.sum_univ_eq_sum_range (fun x ↦
    (axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)).indicator 1 (ω (k + x + 1))),
    Finset.sum_Ico_eq_sum_range]
  simp only [ratBoxCentered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, add_assoc]

private lemma abs_sum_range_ratBoxCentered_le_linf {d : ℕ} (p : RatAxisBoxIdx d)
    (ω : ℕ → Fin d → ℝ) (j : ℕ) :
    |∑ i ∈ Finset.range j, ratBoxCentered d p (ω (i + 1))| ≤
      linfExtremeDiscrepancy (fun k : Fin j ↦ ω (k.val + 1)) := by
  rw [← Nat.Ico_zero_eq_range, sum_Ico_ratBoxCentered_eq p ω 0 j]
  obtain ⟨hx, hy, hxy⟩ := ratAxisBoxIdx_mem_Icc p
  simpa using abs_localDiscrepancy_le_linfExtremeDiscrepancy (fun k : Fin j ↦ ω (k.val + 1))
    hx hy hxy

private lemma measureReal_linfExtremeDiscrepancy_ge_le_bousquet (d a N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let Z : (ℕ → Fin d → ℝ) → ℝ := fun ω ↦
      linfExtremeDiscrepancy (fun k : Fin N ↦ ω (a + k.val + 1))
    let E : ℝ := ∫ ω, Z ω ∂(uniformCubeSeqMeasure d)
    (uniformCubeSeqMeasure d).real {ω | E + t ≤ Z ω} ≤
      Real.exp (-(t ^ 2 / (2 * ((N : ℝ) / 4 + 2 * E) + (2 / 3) * t))) := by
  intro Z E; let X : Fin N → (ℕ → Fin d → ℝ) → (Fin d → ℝ) := fun k ω ↦ ω (a + k.val + 1)
  have hind : iIndepFun X (uniformCubeSeqMeasure d) :=
    (iIndepFun_eval_uniformCubeSeqMeasure d).precomp fun _ _ h ↦ Fin.ext (by omega)
  have hmean : ∀ (p : RatAxisBoxIdx d) (k : Fin N),
      ∫ ω, ratBoxCentered d p (X k ω) ∂(uniformCubeSeqMeasure d) = 0 := fun p k ↦ by
    have hmp := measurePreserving_eval_uniformCubeSeqMeasure d (a + k.val + 1)
    change ∫ ω, ratBoxCentered d p (ω (a + k.val + 1)) ∂(uniformCubeSeqMeasure d) = 0
    rw [← integral_map hmp.measurable.aemeasurable
      (measurable_ratBoxCentered d p).aestronglyMeasurable, hmp.map_eq, integral_ratBoxCentered]
  have hbous := measureReal_iSup_abs_sum_ge_le_bousquet
    (fun k ↦ measurable_pi_apply (a + k.val + 1)) hind (measurable_ratBoxCentered d)
    zero_le_one (abs_ratBoxCentered_le_one d) hmean ht
  have hZ_eq : ∀ ω, (⨆ p : RatAxisBoxIdx d, |∑ k : Fin N, ratBoxCentered d p (X k ω)|) =
      Z ω := fun ω ↦ by
    dsimp only [Z]; rw [linfExtremeDiscrepancy_eq_iSup_rat]; refine iSup_congr fun p ↦ ?_
    rw [localDiscrepancy_def, cast_pointCount_eq_sum_indicator]
    simp only [ratBoxCentered, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
  have hσ_term : ∀ p : RatAxisBoxIdx d,
      ∑ k : Fin N, ∫ ω, (ratBoxCentered d p (X k ω)) ^ 2 ∂(uniformCubeSeqMeasure d) ≤
        (N : ℝ) / 4 := fun p ↦ (Finset.sum_le_sum fun k _ ↦ by
    have hmp := measurePreserving_eval_uniformCubeSeqMeasure d (a + k.val + 1)
    change ∫ ω, (ratBoxCentered d p (ω (a + k.val + 1))) ^ 2 ∂(uniformCubeSeqMeasure d) ≤ 1 / 4
    rw [← integral_map hmp.measurable.aemeasurable
      ((measurable_ratBoxCentered d p).pow_const 2).aestronglyMeasurable, hmp.map_eq]
    exact integral_sq_ratBoxCentered_le d p).trans_eq (by simp [div_eq_mul_inv])
  have hσ_le := ciSup_le hσ_term
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ linfExtremeDiscrepancy_nonneg _
  have hσ_nn : 0 ≤ ⨆ p : RatAxisBoxIdx d,
      ∑ k : Fin N, ∫ ω, (ratBoxCentered d p (X k ω)) ^ 2 ∂(uniformCubeSeqMeasure d) :=
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
      (le_ciSup ⟨(N : ℝ) / 4, by rintro _ ⟨p, rfl⟩; exact hσ_term p⟩ default)
  dsimp only at hbous; simp_rw [hZ_eq] at hbous
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  exact hbous.trans (Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) (by linarith [(hE_nn : 0 ≤ E)]))))

private noncomputable def ratBoxFinProj {d : ℕ} (e : ℕ → RatAxisBoxIdx d) (m : ℕ)
    (z : Fin d → ℝ) (q : Fin (m + 1)) : ℝ :=
  ratBoxCentered d (e q.val) z

private lemma ottaviani_ratBoxCentered_fin {d N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hEC : ∀ a M : ℕ, ∫ ω, linfExtremeDiscrepancy (fun k : Fin M ↦ ω (a + k.val + 1))
      ∂(uniformCubeSeqMeasure d) ≤ C * Real.sqrt (M : ℝ))
    (e : ℕ → RatAxisBoxIdx d) (β : ℝ) (m : ℕ) :
    (3 / 4 : ℝ) * (uniformCubeSeqMeasure d).real
        {ω : ℕ → Fin d → ℝ | ∃ j ≤ N, 4 * C * Real.sqrt (N : ℝ) + β ≤
          ‖∑ i ∈ Finset.range j, ratBoxFinProj e m (ω (i + 1))‖} ≤
      (uniformCubeSeqMeasure d).real
        {ω : ℕ → Fin d → ℝ | β ≤ linfExtremeDiscrepancy (fun k : Fin N ↦ ω (k.val + 1))} := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hα_pos : 0 < 4 * C * Real.sqrt (N : ℝ) := by positivity
  have hF_meas : Measurable (ratBoxFinProj e m) :=
    measurable_pi_iff.mpr fun q ↦ measurable_ratBoxCentered d (e q.val)
  have hY_ind : iIndepFun (fun i ω ↦ ratBoxFinProj e m (ω (i + 1))) (uniformCubeSeqMeasure d) :=
    ((iIndepFun_eval_uniformCubeSeqMeasure d).precomp Nat.succ_injective).comp
      (fun _ z ↦ ratBoxFinProj e m z) fun _ ↦ hF_meas
  have htail : ∀ k ≤ N, (uniformCubeSeqMeasure d).real {ω : ℕ → Fin d → ℝ |
      4 * C * Real.sqrt (N : ℝ) ≤ ‖∑ i ∈ Finset.Ico k N, ratBoxFinProj e m (ω (i + 1))‖} ≤
      1 / 4 := fun k _ ↦ by
    let Zk : (ℕ → Fin d → ℝ) → ℝ := fun ω ↦
      linfExtremeDiscrepancy (fun j : Fin (N - k) ↦ ω (k + j.val + 1))
    have hsub_k : {ω : ℕ → Fin d → ℝ | 4 * C * Real.sqrt (N : ℝ) ≤
          ‖∑ i ∈ Finset.Ico k N, ratBoxFinProj e m (ω (i + 1))‖} ⊆
        {ω | 4 * C * √(N : ℝ) ≤ Zk ω} := fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans (by
      rw [pi_norm_le_iff_of_nonneg (linfExtremeDiscrepancy_nonneg _)]; intro q
      rw [Real.norm_eq_abs, Finset.sum_apply]; dsimp only [ratBoxFinProj, Zk]
      rw [sum_Ico_ratBoxCentered_eq (e q.val) ω k N]
      obtain ⟨hx', hy', hxy'⟩ := ratAxisBoxIdx_mem_Icc (e q.val)
      exact abs_localDiscrepancy_le_linfExtremeDiscrepancy _ hx' hy' hxy')
    calc _ ≤ (uniformCubeSeqMeasure d).real {ω | 4 * C * Real.sqrt (N : ℝ) ≤ Zk ω} :=
          measureReal_mono hsub_k
      _ ≤ (∫ ω, Zk ω ∂(uniformCubeSeqMeasure d)) / (4 * C * Real.sqrt (N : ℝ)) :=
          (le_div_iff₀' hα_pos).mpr (mul_meas_ge_le_integral_of_nonneg
            (ae_of_all _ fun _ ↦ linfExtremeDiscrepancy_nonneg _)
            (integrable_window_linfExtremeDiscrepancy d k (N - k)) _)
      _ ≤ (C * Real.sqrt ((N - k : ℕ) : ℝ)) / (4 * C * Real.sqrt (N : ℝ)) :=
          div_le_div_of_nonneg_right (hEC k (N - k)) hα_pos.le
      _ ≤ (C * Real.sqrt (N : ℝ)) / (4 * C * Real.sqrt (N : ℝ)) := by
          gcongr; exact_mod_cast Nat.sub_le N k
      _ = 1 / 4 := by field_simp [hC.ne', (Real.sqrt_pos.mpr hN_pos).ne']
  have hott := measureReal_exists_add_le_norm_sum_range_le_of_tail_le
    (fun i ↦ (hF_meas.comp (measurable_pi_apply (i + 1))).aemeasurable) hY_ind N htail (β := β)
  dsimp only [Function.comp_apply] at hott
  have hsub_N : {ω : ℕ → Fin d → ℝ | β ≤ ‖∑ i ∈ Finset.range N, ratBoxFinProj e m (ω (i + 1))‖} ⊆
      {ω : ℕ → Fin d → ℝ | β ≤ linfExtremeDiscrepancy (fun k : Fin N ↦ ω (k.val + 1))} :=
    fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).trans (by
      rw [pi_norm_le_iff_of_nonneg (linfExtremeDiscrepancy_nonneg _)]; intro q
      rw [Real.norm_eq_abs, Finset.sum_apply]; exact abs_sum_range_ratBoxCentered_le_linf _ ω N)
  linarith [hott.trans (measureReal_mono hsub_N)]

private lemma ottaviani_linfExtremeDiscrepancy {d N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hEC : ∀ a M : ℕ, ∫ ω, linfExtremeDiscrepancy (fun k : Fin M ↦ ω (a + k.val + 1))
      ∂(uniformCubeSeqMeasure d) ≤ C * Real.sqrt (M : ℝ)) (β : ℝ) :
    let μ := uniformCubeSeqMeasure d; let α : ℝ := 4 * C * Real.sqrt (N : ℝ)
    (3 / 4 : ℝ) * μ.real {ω | ∃ j ≤ N, α + β <
        linfExtremeDiscrepancy (fun k : Fin j ↦ ω (k.val + 1))} ≤
      μ.real {ω | β ≤ linfExtremeDiscrepancy (fun k : Fin N ↦ ω (k.val + 1))} := by
  intro μ α; obtain ⟨e, he⟩ := exists_surjective_nat (RatAxisBoxIdx d)
  let A : ℕ → Set (ℕ → Fin d → ℝ) := fun m ↦
    {ω | ∃ j ≤ N, α + β ≤ ‖∑ i ∈ Finset.range j, ratBoxFinProj e m (ω (i + 1))‖}
  have hA_mono : Monotone A := fun m₁ m₂ hm ω ⟨j, hj, hle⟩ ↦ ⟨j, hj, hle.trans <| by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro q
    simpa only [Finset.sum_apply, ratBoxFinProj] using norm_le_pi_norm
      (∑ i ∈ Finset.range j, ratBoxFinProj e m₂ (ω (i + 1))) ⟨q.val, by omega⟩⟩
  have hsub : {ω | ∃ j ≤ N, α + β <
      linfExtremeDiscrepancy (fun k : Fin j ↦ ω (k.val + 1))} ⊆ ⋃ m, A m := by
    intro ω ⟨j, hj, hlt⟩
    have h_eq : (⨆ p : RatAxisBoxIdx d, |∑ i ∈ Finset.range j, ratBoxCentered d p (ω (i + 1))|) =
        linfExtremeDiscrepancy (fun k : Fin j ↦ ω (k.val + 1)) := by
      rw [linfExtremeDiscrepancy_eq_iSup_rat]; exact iSup_congr fun p ↦ by
        rw [← Nat.Ico_zero_eq_range, sum_Ico_ratBoxCentered_eq p ω 0 j]; simp [zero_add]
    have hbdd : BddAbove (range fun p : RatAxisBoxIdx d ↦
        |∑ i ∈ Finset.range j, ratBoxCentered d p (ω (i + 1))|) :=
      ⟨linfExtremeDiscrepancy (fun k : Fin j ↦ ω (k.val + 1)),
        by rintro _ ⟨p, rfl⟩; exact abs_sum_range_ratBoxCentered_le_linf p ω j⟩
    obtain ⟨p, hp⟩ := (lt_ciSup_iff hbdd).mp (by rwa [h_eq]); obtain ⟨m, rfl⟩ := he p
    refine mem_iUnion.mpr ⟨m, j, hj, hp.le.trans ?_⟩
    simpa [Finset.sum_apply, Real.norm_eq_abs, ratBoxFinProj] using norm_le_pi_norm
      (∑ i ∈ Finset.range j, ratBoxFinProj e m (ω (i + 1))) ⟨m, Nat.lt_succ_self m⟩
  have hμ_lim : Tendsto (fun m ↦ μ.real (A m)) atTop (nhds (μ.real (⋃ m, A m))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hA_mono)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)).trans
    (le_of_tendsto (hμ_lim.const_mul (3 / 4 : ℝ)) (Eventually.of_forall
      (ottaviani_ratBoxCentered_fin hN hC hEC e β)))

private lemma sqrt_mul_div_eq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.sqrt (a * b / 2) / a = Real.sqrt (b / (2 * a)) := by
  rw [div_eq_iff ha.ne', show a * b / 2 = b / (2 * a) * a ^ 2 by field_simp [ha.ne'],
    Real.sqrt_mul (div_nonneg hb (by positivity)), Real.sqrt_sq ha.le]

private lemma one_lt_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) : 1 < Real.log (n : ℝ) :=
  (Real.one_lt_exp_iff.mpr zero_lt_one).trans ((Real.lt_log_iff_exp_lt
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))).mp (one_lt_log_log_of_sixteen_le hn))

private lemma kiefer_upper_alpha_le {C δ : ℝ} (hδ : 0 < δ) {nk : ℕ} (hnk : 16 ≤ nk)
    (hll : 512 * C ^ 2 / δ ^ 2 ≤ Real.log (Real.log (nk : ℝ))) :
    4 * C * Real.sqrt (nk : ℝ) ≤
      (δ / 4) * Real.sqrt ((nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2) := by
  have hnk_pos : (0 : ℝ) < (nk : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_nn : 0 ≤ Real.log (Real.log (nk : ℝ)) :=
    (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnk)).le
  have h1 : 512 * C ^ 2 ≤ δ ^ 2 * Real.log (Real.log (nk : ℝ)) := by
    simpa [mul_div_cancel₀ _ (sq_pos_of_pos hδ).ne']
      using mul_le_mul_of_nonneg_left hll (sq_nonneg δ)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hnk_pos.le, mul_pow,
    Real.sq_sqrt (div_nonneg (mul_nonneg hnk_pos.le hll_nn) zero_le_two)]; nlinarith

private lemma kiefer_upper_block_prob_le (d : ℕ) {C δ : ℝ} (hC : 0 < C)
    (hEC : ∀ a M : ℕ, ∫ ω, linfExtremeDiscrepancy (fun k : Fin M ↦ ω (a + k.val + 1))
      ∂(uniformCubeSeqMeasure d) ≤ C * Real.sqrt (M : ℝ))
    (hδ : 0 < δ) {k nk : ℕ} (hk : 1 ≤ k) (hnk16 : 16 ≤ nk)
    (hll_C : 512 * C ^ 2 / δ ^ 2 ≤ Real.log (Real.log (nk : ℝ)))
    (h_sd : 4 * C / Real.sqrt (nk : ℝ) ≤ δ / 16)
    (h_bd : (2 / 3 : ℝ) * (1 + δ) *
      Real.sqrt (Real.log (Real.log (nk : ℝ)) / (2 * (nk : ℝ))) ≤ δ / 16)
    (hnk_ge : (1 + δ) ^ k ≤ (nk : ℝ)) :
    let α := 4 * C * Real.sqrt (nk : ℝ)
    let β := (1 + δ) * Real.sqrt ((nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2)
    (uniformCubeSeqMeasure d).real {ω | ∃ j ≤ nk, α + β <
        linfExtremeDiscrepancy (fun i : Fin j ↦ ω (i.val + 1))} ≤
      (4 / 3 : ℝ) * (Real.log (1 + δ)) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
  intro α β
  have hnk_pos : (0 : ℝ) < (nk : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (nk : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnk16)
  have h_ott : (uniformCubeSeqMeasure d).real {ω | ∃ j ≤ nk, α + β <
        linfExtremeDiscrepancy (fun i : Fin j ↦ ω (i.val + 1))} ≤
      (4 / 3 : ℝ) * (uniformCubeSeqMeasure d).real {ω : ℕ → Fin d → ℝ |
        β ≤ linfExtremeDiscrepancy (fun i : Fin nk ↦ ω (i.val + 1))} := by
    have h := ottaviani_linfExtremeDiscrepancy (by omega : 1 ≤ nk) hC hEC β
    dsimp only [α] at h ⊢; linarith
  let E_val : ℝ :=
    ∫ ω, linfExtremeDiscrepancy (fun i : Fin nk ↦ ω (i.val + 1)) ∂(uniformCubeSeqMeasure d)
  have hE_nn : 0 ≤ E_val := integral_nonneg fun _ ↦ linfExtremeDiscrepancy_nonneg _
  have hE_le_C : E_val ≤ C * Real.sqrt (nk : ℝ) := by simpa [E_val] using hEC 0 nk
  have hE_le_δ : E_val ≤ (δ / 4) * Real.sqrt ((nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2) :=
    hE_le_C.trans ((by dsimp only [α]; nlinarith [Real.sqrt_nonneg (nk : ℝ)] :
      C * Real.sqrt (nk : ℝ) ≤ α).trans (kiefer_upper_alpha_le hδ hnk16 hll_C))
  let t : ℝ := β - E_val
  have ht_ge : (1 + 3 * δ / 4) * Real.sqrt ((nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2) ≤ t := by
    dsimp only [t, β]; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have hbous' : (uniformCubeSeqMeasure d).real {ω : ℕ → Fin d → ℝ |
        β ≤ linfExtremeDiscrepancy (fun i : Fin nk ↦ ω (i.val + 1))} ≤
      Real.exp (-(t ^ 2 / (2 * ((nk : ℝ) / 4 + 2 * E_val) + (2 / 3) * t))) := by
    have hset : {ω : ℕ → Fin d → ℝ |
          E_val + t ≤ linfExtremeDiscrepancy (fun i : Fin nk ↦ ω (i.val + 1))} =
        {ω | β ≤ linfExtremeDiscrepancy (fun i : Fin nk ↦ ω (i.val + 1))} := by
      ext ω; simp only [Set.mem_ofPred_eq, t, add_sub_cancel]
    simpa [E_val, hset] using measureReal_linfExtremeDiscrepancy_ge_le_bousquet d 0 nk ht_pos.le
  have h_den_le :
      2 * ((nk : ℝ) / 4 + 2 * E_val) + (2 / 3) * t ≤ (1 + δ / 4) * ((nk : ℝ) / 2) := by
    have h1 : 4 * E_val ≤ (δ / 16) * (nk : ℝ) := by
      have hm := (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hnk_pos).ne') ▸
        mul_le_mul_of_nonneg_right h_sd (Real.sqrt_nonneg (nk : ℝ))
      nlinarith [mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (nk : ℝ)),
        Real.mul_self_sqrt hnk_pos.le, hE_le_C]
    have h2 : (2 / 3) * t ≤ (δ / 16) * (nk : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h_bd hnk_pos.le
      rw [mul_assoc, mul_assoc, ((div_eq_iff hnk_pos.ne').mp
        (sqrt_mul_div_eq hnk_pos hll_pos.le)).symm] at hm
      have htb : t ≤ β := by dsimp only [t]; linarith
      dsimp only [β] at htb; nlinarith
    linarith
  have h_num : (1 + δ) * (1 + δ / 4) * ((nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2) ≤ t ^ 2 := by
    have ht_sq : (1 + 3 * δ / 4) ^ 2 * ((nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2) ≤ t ^ 2 := by
      rw [← Real.sq_sqrt (show 0 ≤ (nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2 by positivity),
        ← mul_pow]; exact pow_le_pow_left₀ (by positivity) ht_ge 2
    nlinarith [sq_nonneg δ, (show 0 ≤ (nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2 by positivity)]
  have h_exp_arg : (1 + δ) * Real.log (Real.log (nk : ℝ)) ≤
      t ^ 2 / (2 * ((nk : ℝ) / 4 + 2 * E_val) + (2 / 3) * t) := calc
    _ = ((1 + δ) * (1 + δ / 4) * ((nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2)) /
          ((1 + δ / 4) * ((nk : ℝ) / 2)) := by
        field_simp [hnk_pos.ne', (show (1 + δ / 4 : ℝ) ≠ 0 by positivity)]
    _ ≤ t ^ 2 / ((1 + δ / 4) * ((nk : ℝ) / 2)) := div_le_div_of_nonneg_right h_num (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) h_den_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog_r_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have h_exp_le : Real.exp (-(t ^ 2 / (2 * ((nk : ℝ) / 4 + 2 * E_val) + (2 / 3) * t))) ≤
      (Real.log (1 + δ)) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := calc
    _ ≤ Real.exp (-(1 + δ) * Real.log (Real.log (nk : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.log (nk : ℝ)) ^ (-(1 + δ)) := by
        rw [Real.rpow_def_of_pos (lt_trans zero_lt_one (one_lt_log_of_sixteen_le hnk16))]
        congr 1; ring
    _ ≤ ((k : ℝ) * Real.log (1 + δ)) ^ (-(1 + δ)) := Real.rpow_le_rpow_of_nonpos
        (mul_pos hk_pos hlog_r_pos) ((Real.log_pow (1 + δ) k).symm.trans_le
        (Real.log_le_log (pow_pos (by linarith) k) hnk_ge)) (by linarith)
    _ = (Real.log (1 + δ)) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
        rw [Real.mul_rpow hk_pos.le hlog_r_pos.le, mul_comm]
  exact h_ott.trans ((mul_le_mul_of_nonneg_left (hbous'.trans h_exp_le) (by norm_num)).trans_eq
    (by ring))

private lemma kiefer_upper_geom_scale_le {δ : ℝ} (hδ : 0 < δ) {k nprev n nk : ℕ}
    (hk3 : 3 ≤ k) (hprev16 : 16 ≤ nprev) (hnk16 : 16 ≤ nk) (hprev_le : nprev ≤ n)
    (hprev_ge : (1 + δ) ^ (k - 1) ≤ (nprev : ℝ)) (hnk_lt : (nk : ℝ) < (1 + δ) ^ k + 1)
    (hdr : 1 ≤ δ * (1 + δ) ^ k) (h_ll_log2 : Real.log 2 / δ ≤ Real.log (Real.log (nprev : ℝ))) :
    Real.sqrt ((nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2) ≤
      (1 + δ) ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / 2) := by
  let r : ℝ := 1 + δ; have hr : 1 < r := by linarith
  have hlog_r_pos : 0 < Real.log r := Real.log_pos hr
  have hnk_le_rk1 : (nk : ℝ) ≤ r ^ (k + 1) := by
    have : r ^ (k + 1) = r ^ k + δ * r ^ k := by rw [pow_succ]; dsimp only [r]; ring
    linarith
  have hnk_le_r2 : (nk : ℝ) ≤ r ^ 2 * (nprev : ℝ) :=
    hnk_le_rk1.trans ((by rw [← pow_add, show 2 + (k - 1) = k + 1 by omega] :
      r ^ (k + 1) = r ^ 2 * r ^ (k - 1)).symm ▸ mul_le_mul_of_nonneg_left hprev_ge (by positivity))
  have hll_le : Real.log (Real.log (nk : ℝ)) ≤ r * Real.log (Real.log (nprev : ℝ)) := by
    have hk_nat : (k : ℝ) + 1 ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
      have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have h_log_le : Real.log (nk : ℝ) ≤ 2 * Real.log (nprev : ℝ) := calc
      Real.log (nk : ℝ) ≤ Real.log (r ^ (k + 1)) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) hnk_le_rk1
      _ = ((k : ℝ) + 1) * Real.log r := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * ((k - 1 : ℕ) : ℝ) * Real.log r := mul_le_mul_of_nonneg_right hk_nat hlog_r_pos.le
      _ = 2 * Real.log (r ^ (k - 1)) := by rw [Real.log_pow]; ring
      _ ≤ 2 * Real.log (nprev : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hprev_ge) (by norm_num)
    have h_log2_le : Real.log 2 ≤ δ * Real.log (Real.log (nprev : ℝ)) := by
      simpa [mul_div_cancel₀ _ hδ.ne'] using mul_le_mul_of_nonneg_left h_ll_log2 hδ.le
    calc Real.log (Real.log (nk : ℝ)) ≤ Real.log (2 * Real.log (nprev : ℝ)) :=
          Real.log_le_log (lt_trans zero_lt_one (one_lt_log_of_sixteen_le hnk16)) h_log_le
      _ = Real.log 2 + Real.log (Real.log (nprev : ℝ)) := Real.log_mul (by norm_num)
          (lt_trans zero_lt_one (one_lt_log_of_sixteen_le hprev16)).ne'
      _ ≤ r * Real.log (Real.log (nprev : ℝ)) := by dsimp only [r]; linarith
  have hll_p := (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hprev16)).le
  have h_prod_le : (nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2 ≤
      r ^ 4 * ((nprev : ℝ) * Real.log (Real.log (nprev : ℝ)) / 2) := by
    have hll_k := (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnk16)).le
    calc _ ≤ (r ^ 2 * (nprev : ℝ)) * (r * Real.log (Real.log (nprev : ℝ))) / 2 := by gcongr
      _ = r ^ 3 * ((nprev : ℝ) * Real.log (Real.log (nprev : ℝ)) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le (by norm_num)) (by positivity)
  have h_mono_n : (nprev : ℝ) * Real.log (Real.log (nprev : ℝ)) / 2 ≤
      (n : ℝ) * Real.log (Real.log (n : ℝ)) / 2 := by
    have hlog_p := lt_trans zero_lt_one (one_lt_log_of_sixteen_le hprev16)
    have hll_mono := Real.log_le_log (by linarith)
      (Real.log_le_log (by positivity) (by exact_mod_cast hprev_le : (nprev : ℝ) ≤ n))
    gcongr
  calc Real.sqrt ((nk : ℝ) * Real.log (Real.log (nk : ℝ)) / 2)
      ≤ Real.sqrt ((r ^ 2) ^ 2 * ((n : ℝ) * Real.log (Real.log (n : ℝ)) / 2)) := by
        convert Real.sqrt_le_sqrt
          (h_prod_le.trans (mul_le_mul_of_nonneg_left h_mono_n (by positivity))) using 2; ring
    _ = r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma ae_eventually_linfExtremeDiscrepancy_div_le_of_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∀ᶠ N : ℕ in atTop,
      linfExtremeDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ) ≤
        (1 + ε) * Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) := by
  let μ := uniformCubeSeqMeasure d
  obtain ⟨C, hC_pos, hEC⟩ := exists_integral_linfExtremeDiscrepancy_le_sqrt d
  let δ : ℝ := min (ε / 10) (1 / 10); have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hr : 1 < 1 + δ := by linarith
  let nSeq : ℕ → ℕ := fun k ↦ Nat.ceil ((1 + δ) ^ k)
  have hn_mono : Monotone nSeq := fun _ _ hkl ↦ Nat.ceil_mono (pow_le_pow_right₀ hr.le hkl)
  have hn_cast_top : Tendsto (fun k ↦ (nSeq k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_ceil _) (tendsto_pow_atTop_atTop_of_one_lt hr)
  have hn_top : Tendsto nSeq atTop atTop := tendsto_natCast_atTop_iff.mp hn_cast_top
  let α : ℕ → ℝ := fun k ↦ 4 * C * Real.sqrt (nSeq k : ℝ)
  let β : ℕ → ℝ := fun k ↦
    (1 + δ) * Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) / 2)
  let E : ℕ → Set (ℕ → Fin d → ℝ) := fun k ↦
    {ω | ∃ j ≤ nSeq k, α k + β k < linfExtremeDiscrepancy (fun i : Fin j ↦ ω (i.val + 1))}
  have h_ll_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq k : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hn_cast_top
  have h_sqrt_top : Tendsto (fun k : ℕ ↦ Real.sqrt (nSeq k : ℝ)) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (hn_cast_top.eventually_ge_atTop (max b 0 ^ 2)).mono fun _ hk ↦
      (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hk)
  have h_beta_div : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) * (1 + δ) *
      Real.sqrt (Real.log (Real.log (nSeq k : ℝ)) / (2 * (nSeq k : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one).comp hn_top
    have h0 : Tendsto (fun k ↦ Real.log (Real.log (nSeq k : ℝ)) / (2 * (nSeq k : ℝ)))
        atTop (𝓝 0) := by simpa using (h1.const_mul (1 / 2 : ℝ)).congr fun k ↦ by ring
    simpa [Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp h0).const_mul ((2 / 3 : ℝ) * (1 + δ))
  have h_ev : ∀ᶠ k : ℕ in atTop, 3 ≤ k ∧ 16 ≤ nSeq (k - 1) ∧ 16 ≤ nSeq k ∧
      1 ≤ δ * (1 + δ) ^ k ∧ Real.log 2 / δ ≤ Real.log (Real.log (nSeq (k - 1) : ℝ)) ∧
      512 * C ^ 2 / δ ^ 2 ≤ Real.log (Real.log (nSeq k : ℝ)) ∧
      4 * C / Real.sqrt (nSeq k : ℝ) ≤ δ / 16 ∧ (2 / 3 : ℝ) * (1 + δ) *
        Real.sqrt (Real.log (Real.log (nSeq k : ℝ)) / (2 * (nSeq k : ℝ))) ≤ δ / 16 :=
    (eventually_ge_atTop 3).and <| ((hn_top.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop
      16).and <| (hn_top.eventually_ge_atTop 16).and <| (((tendsto_pow_atTop_atTop_of_one_lt
      hr).const_mul_atTop hδ_pos).eventually_ge_atTop 1).and <| ((h_ll_top.comp
      (tendsto_sub_atTop_nat 1)).eventually_ge_atTop (Real.log 2 / δ)).and <|
      (h_ll_top.eventually_ge_atTop (512 * C ^ 2 / δ ^ 2)).and <|
      ((tendsto_const_nhds.div_atTop h_sqrt_top).eventually (Iic_mem_nhds (by positivity))).and <|
      (h_beta_div.eventually (Iic_mem_nhds (by positivity)))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h_ev
  have h_sum_E : Summable (fun k ↦ μ.real (E k)) := by
    have hp := ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)).comp_injective
      (add_left_injective K₀)).mul_left ((4 / 3 : ℝ) * (Real.log (1 + δ)) ^ (-(1 + δ)))
    refine (summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ ?_) hp)
    obtain ⟨_, _, hnk16, _, _, h_ll_C, h_sd, h_bd⟩ := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    refine (kiefer_upper_block_prob_le d hC_pos hEC hδ_pos (by omega) hnk16 h_ll_C h_sd h_bd
      (Nat.le_ceil _)).trans_eq ?_
    simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg (k + K₀))]
  have h_ae_notMem : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E k := ae_eventually_notMem (by
    simpa only [(funext fun _ ↦ ofReal_measureReal :
      (fun k ↦ ENNReal.ofReal (μ.real (E k))) = fun k ↦ μ (E k))] using
      h_sum_E.tsum_ofReal_ne_top)
  filter_upwards [h_ae_notMem] with ω hω
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω; rw [eventually_atTop]
  refine ⟨max (nSeq (max K₀ K₁) + 1) 16, fun n hn ↦ ?_⟩
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hnK : nSeq (max K₀ K₁) + 1 ≤ n := (le_max_left _ _).trans hn
  have hex : ∃ k : ℕ, n ≤ nSeq k := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hn_top.eventually_ge_atTop n); exact ⟨k, hk k le_rfl⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_spec : n ≤ nSeq k := Nat.find_spec hex
  have hk_gt : max K₀ K₁ < k := by
    by_contra hle; have := hk_spec.trans (hn_mono (not_lt.mp hle)); omega
  have hk_pred_lt : nSeq (k - 1) < n := lt_of_not_ge (Nat.find_min hex (show k - 1 < k by omega))
  have h_not_in := hK₁ k ((le_max_right K₀ K₁).trans hk_gt.le)
  simp only [E, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h_not_in
  obtain ⟨hk3, hnprev16, hnk16, hdr, h_ll_log2, h_ll_C, _, _⟩ :=
    hK₀ k ((le_max_left K₀ K₁).trans hk_gt.le)
  have h_sqrt_nk_le := kiefer_upper_geom_scale_le hδ_pos hk3 hnprev16 hnk16 hk_pred_lt.le
    (Nat.le_ceil _) (Nat.ceil_lt_add_one (pow_nonneg (by positivity) k)) hdr h_ll_log2
  have h_factor_le : (1 + 5 * δ / 4) * (1 + δ) ^ 2 ≤ 1 + ε := by
    have : δ ≤ ε / 10 := min_le_left _ _; have : δ ≤ 1 / 10 := min_le_right _ _; nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_tot : linfExtremeDiscrepancy (fun i : Fin n ↦ ω (i.val + 1)) ≤
      (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / 2) := calc
    _ ≤ α k + β k := h_not_in n hk_spec
    _ ≤ (1 + 5 * δ / 4) * Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) / 2) := by
        have := kiefer_upper_alpha_le hδ_pos hnk16 h_ll_C; dsimp only [α, β] at *; linarith
    _ ≤ ((1 + 5 * δ / 4) * (1 + δ) ^ 2) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / 2) := by nlinarith [h_sqrt_nk_le]
    _ ≤ (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_right h_factor_le (Real.sqrt_nonneg _)
  calc linfExtremeDiscrepancy (fun i : Fin n ↦ ω (i.val + 1)) / (n : ℝ)
      ≤ ((1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / 2)) / (n : ℝ) :=
        div_le_div_of_nonneg_right h_tot hn_pos.le
    _ = (1 + ε) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) := by
        rw [mul_div_assoc, sqrt_mul_div_eq hn_pos
          (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hn16)).le]

/-- **Kiefer upper law of the iterated logarithm for $L_\infty$ extreme discrepancy**: for every
dimension $d \in \mathbb{N}$ and `uniformCubeSeqMeasure d`-almost every $\omega$, for all
$\varepsilon > 0$ eventually $D_N(\omega) \le (1 + \varepsilon)\sqrt{\frac{\log\log N}{2N}}$. -/
theorem ae_eventually_linfExtremeDiscrepancy_div_le (d : ℕ) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      linfExtremeDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ) ≤
        (1 + ε) * Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) := by
  have h_nat : ∀ m : ℕ, ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∀ᶠ N : ℕ in atTop,
      linfExtremeDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ) ≤
        (1 + 1 / ((m : ℝ) + 1)) * Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) :=
    fun m ↦ ae_eventually_linfExtremeDiscrepancy_div_le_of_pos d (by positivity)
  filter_upwards [ae_all_iff.mpr h_nat] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine (hω m).mono fun N hN ↦ hN.trans (mul_le_mul_of_nonneg_right
    (by linarith [(by simpa using hm : 1 / ((m : ℝ) + 1) < ε)]) (Real.sqrt_nonneg _))

/-- **Kiefer upper law of the iterated logarithm for $L_\infty$ star discrepancy**: for every
dimension $d \in \mathbb{N}$ and `uniformCubeSeqMeasure d`-almost every $\omega$, for all
$\varepsilon > 0$ eventually $D_N^*(\omega) \le (1 + \varepsilon)\sqrt{\frac{\log\log N}{2N}}$. -/
theorem ae_eventually_linfStarDiscrepancy_div_le (d : ℕ) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      linfStarDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ) ≤
        (1 + ε) * Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) := by
  filter_upwards [ae_eventually_linfExtremeDiscrepancy_div_le d] with ω hω ε hε
  exact (hω ε hε).mono fun N hN ↦ le_trans
    (div_le_div_of_nonneg_right (linfStarDiscrepancy_le_extreme _) (Nat.cast_nonneg N)) hN

/-- **Almost-sure vanishing of normalized $L_\infty$ extreme discrepancy** under
`uniformCubeSeqMeasure d`. -/
theorem ae_tendsto_linfExtremeDiscrepancy_div_nhds_zero (d : ℕ) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d,
      Tendsto (fun N : ℕ ↦ linfExtremeDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ))
        atTop (𝓝 0) := by
  have h0 : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
      (tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one).const_mul (1 / 2 : ℝ)
  have hlim : Tendsto (fun N : ℕ ↦
      (1 + 1 : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ)))) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp h0).const_mul (1 + 1 : ℝ)
  filter_upwards [ae_eventually_linfExtremeDiscrepancy_div_le d] with ω hω
  exact squeeze_zero'
    (Eventually.of_forall fun N ↦ div_nonneg (linfExtremeDiscrepancy_nonneg _) (Nat.cast_nonneg N))
    (hω 1 zero_lt_one) hlim

/-- **Almost-sure vanishing of normalized $L_\infty$ star discrepancy** under
`uniformCubeSeqMeasure d`. -/
theorem ae_tendsto_linfStarDiscrepancy_div_nhds_zero (d : ℕ) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d,
      Tendsto (fun N : ℕ ↦ linfStarDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ))
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_linfExtremeDiscrepancy_div_nhds_zero d] with ω hω
  exact squeeze_zero'
    (Eventually.of_forall fun N ↦ div_nonneg (linfStarDiscrepancy_nonneg _) (Nat.cast_nonneg N))
    (Eventually.of_forall fun N ↦
      div_le_div_of_nonneg_right (linfStarDiscrepancy_le_extreme _) (Nat.cast_nonneg N)) hω

/-! ### 2. Matching Lower Law of the Iterated Logarithm and Exact $\limsup$ -/

private lemma one_sub_ge_exp_neg_sub_two_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by nlinarith [sq_nonneg x]
  have h2 : 1 + x + 2 * x ^ 2 ≤ Real.exp (x + 2 * x ^ 2) := by
    linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
  rw [show -x - 2 * x ^ 2 = -(x + 2 * x ^ 2) by ring, Real.exp_neg]
  exact (inv_anti₀ (by positivity) h2).trans ((inv_le_iff_one_le_mul₀ (by positivity)).mpr h1)

private lemma centralBinom_div_four_pow_ge (m : ℕ) :
    1 / Real.sqrt (4 * (m : ℝ) + 1) ≤ (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec : (Nat.centralBinom (m + 1) : ℝ) =
        (2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * (Nat.centralBinom m : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.succ_mul_centralBinom_succ m)
      push_cast at h; rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; linarith
    have hstep : 1 / Real.sqrt (4 * ((m + 1 : ℕ) : ℝ) + 1) ≤
        ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * (1 / Real.sqrt (4 * (m : ℝ) + 1)) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      refine le_of_sq_le_sq ?_ (by positivity)
      simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) + 1),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) + 1)]
      push_cast; nlinarith
    calc 1 / Real.sqrt (4 * ((m + 1 : ℕ) : ℝ) + 1)
        ≤ ((2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * ((Nat.centralBinom m : ℝ) / 4 ^ m) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))
      _ = (Nat.centralBinom (m + 1) : ℝ) / 4 ^ (m + 1) := by rw [hrec, pow_succ]; field_simp; ring

private lemma choose_two_mul_add_ge {m j : ℕ} (hm : 1 ≤ m) (hj : 4 * j ≤ m) :
    Real.exp (-((j : ℝ) ^ 2 / (m : ℝ)) - 8 * (j : ℝ) ^ 3 / (m : ℝ) ^ 2) /
        Real.sqrt (4 * (m : ℝ) + 1) ≤ ((2 * m).choose (m + j) : ℝ) / (4 : ℝ) ^ m := by
  induction j with
  | zero => simpa [Nat.centralBinom_eq_two_mul_choose] using centralBinom_div_four_pow_ge m
  | succ j ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hrec : ((2 * m).choose (m + (j + 1)) : ℝ) =
        (((m : ℝ) - j) / ((m : ℝ) + j + 1)) * ((2 * m).choose (m + j) : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq (2 * m) (m + j))
      rw [show 2 * m - (m + j) = m - j by omega] at h
      push_cast [Nat.cast_sub (by omega : j ≤ m)] at h
      rw [← Nat.add_assoc, div_mul_eq_mul_div, eq_div_iff (by positivity)]; linarith
    let x : ℝ := (2 * (j : ℝ) + 1) / (m : ℝ)
    have hratio : Real.exp (-x - 2 * x ^ 2) ≤ ((m : ℝ) - j) / ((m : ℝ) + j + 1) := by
      refine (one_sub_ge_exp_neg_sub_two_sq (by dsimp [x]; positivity) (by
        dsimp [x]; rw [div_le_iff₀ hm_pos]
        linarith [(by exact_mod_cast hj : 4 * ((j : ℝ) + 1) ≤ m)])).trans ?_
      rw [show (1 : ℝ) - x = ((m : ℝ) - (2 * j + 1)) / m by dsimp [x]; field_simp]
      rw [div_le_div_iff₀ hm_pos (by positivity)]; nlinarith
    have hexp : Real.exp (-(((j + 1 : ℕ) : ℝ) ^ 2 / m) - 8 * ((j + 1 : ℕ) : ℝ) ^ 3 / m ^ 2) ≤
        Real.exp (-((j : ℝ) ^ 2 / m) - 8 * (j : ℝ) ^ 3 / m ^ 2) * Real.exp (-x - 2 * x ^ 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; dsimp [x]; push_cast
      have hpos : 0 ≤ (16 * (j : ℝ) ^ 2 + 16 * (j : ℝ) + 6) / (m : ℝ) ^ 2 := by positivity
      have hlin : -(((j : ℝ) + 1) ^ 2 / m) - 8 * ((j : ℝ) + 1) ^ 3 / m ^ 2 =
          (-((j : ℝ) ^ 2 / m) - 8 * (j : ℝ) ^ 3 / m ^ 2) +
            (-((2 * (j : ℝ) + 1) / m) - 2 * ((2 * (j : ℝ) + 1) / m) ^ 2) -
            (16 * (j : ℝ) ^ 2 + 16 * (j : ℝ) + 6) / (m : ℝ) ^ 2 := by field_simp; ring
      linarith
    calc _ ≤ (Real.exp (-((j : ℝ) ^ 2 / m) - 8 * (j : ℝ) ^ 3 / m ^ 2) / Real.sqrt (4 * m + 1)) *
            Real.exp (-x - 2 * x ^ 2) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)
      _ ≤ (((2 * m).choose (m + j) : ℝ) / 4 ^ m) * (((m : ℝ) - j) / ((m : ℝ) + j + 1)) :=
          mul_le_mul (ih (by omega)) hratio (Real.exp_pos _).le (by positivity)
      _ = ((2 * m).choose (m + (j + 1)) : ℝ) / 4 ^ m := by rw [hrec]; ring

private lemma pi_rademacher_sum_ge_of_choose (m j₀ s₀ : ℕ) :
    ∑ j ∈ Finset.Ico j₀ (j₀ + s₀), ((2 * m).choose (m + j) : ℝ) / (4 : ℝ) ^ m ≤
      (Measure.pi fun _ : Fin (2 * m) ↦ TauCeti.Probability.rademacherMeasure).real
        {x : Fin (2 * m) → ℝ | 2 * (j₀ : ℝ) ≤ ∑ i, x i} := by
  classical
  let μπ := Measure.pi fun _ : Fin (2 * m) ↦ TauCeti.Probability.rademacherMeasure
  let sgn : Finset (Fin (2 * m)) → Fin (2 * m) → ℝ := fun s i ↦ if i ∈ s then 1 else -1
  have hsgn_inj : Function.Injective sgn := fun s₁ s₂ h ↦ by
    ext i; have hi := congrFun h i
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp [sgn, h1, h2] at hi ⊢ <;> norm_num at hi
  let B : ℕ → Finset (Fin (2 * m) → ℝ) := fun j ↦ (Finset.univ.powersetCard (m + j)).image sgn
  let T : Finset (Fin (2 * m) → ℝ) := (Finset.Ico j₀ (j₀ + s₀)).biUnion B
  have hT_disj : (Finset.Ico j₀ (j₀ + s₀) : Set ℕ).PairwiseDisjoint B := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_image.mp hx₂; obtain rfl := hsgn_inj heq
      have c1 := (Finset.mem_powersetCard.mp hs₁).2
      have c2 := (Finset.mem_powersetCard.mp hs₂).2; exact hne (by omega)
  have hT_sub : (T : Set (Fin (2 * m) → ℝ)) ⊆ {x | 2 * (j₀ : ℝ) ≤ ∑ i, x i} := by
    intro x hx; obtain ⟨j, hj, hxB⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hxB
    have hcard : s.card = m + j := (Finset.mem_powersetCard.mp hs).2
    have h1 : ∑ i : Fin (2 * m), sgn s i = (s.card : ℝ) - ((Finset.univ \ s).card : ℝ) := by
      simp [sgn, Finset.sum_ite,
        show Finset.univ.filter (· ∉ s) = Finset.univ \ s by ext; simp]
      ring
    have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
    rw [Finset.card_univ, Fintype.card_fin] at hsub
    have hc : ((Finset.univ \ s).card : ℝ) = 2 * (m : ℝ) - (s.card : ℝ) := by
      have h' := congrArg (Nat.cast (R := ℝ)) hsub; push_cast at h'; linarith
    have hj_ge : (j₀ : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
    simp only [Set.mem_ofPred_eq]; rw [h1, hc, hcard]; push_cast; linarith
  have hT_meas : μπ.real (T : Set (Fin (2 * m) → ℝ)) = (T.card : ℝ) / (4 : ℝ) ^ m := by
    have h_sing : ∀ x ∈ T, μπ {x} = ((4 : ℝ≥0∞) ^ m)⁻¹ := fun x hx ↦ by
      obtain ⟨j, _, hxB⟩ := Finset.mem_biUnion.mp hx; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hxB
      rw [Measure.pi_singleton]; simp only [sgn]
      have hterm : ∀ i : Fin (2 * m), TauCeti.Probability.rademacherMeasure
          {if i ∈ s then (1 : ℝ) else -1} = (2 : ℝ≥0∞)⁻¹ := fun i ↦ by
        by_cases hi : i ∈ s <;> simp [hi, TauCeti.Probability.rademacherMeasure_singleton]
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.inv_pow, pow_mul, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
    rw [measureReal_def, ← sum_measure_singleton (μ := μπ), Finset.sum_congr rfl h_sing,
      Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv]
  have hT_card : T.card = ∑ j ∈ Finset.Ico j₀ (j₀ + s₀), (2 * m).choose (m + j) := by
    rw [Finset.card_biUnion hT_disj]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_image_of_injective _ hsgn_inj, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  calc _ = (T.card : ℝ) / (4 : ℝ) ^ m := by rw [hT_card, Nat.cast_sum, Finset.sum_div]
    _ = μπ.real (T : Set (Fin (2 * m) → ℝ)) := hT_meas.symm
    _ ≤ μπ.real {x | 2 * (j₀ : ℝ) ≤ ∑ i, x i} := measureReal_mono hT_sub

private noncomputable def halfCubeBox {d : ℕ} (hd : 1 ≤ d) : Set (Fin d → ℝ) :=
  axisBox 0 (Function.update 1 ⟨0, hd⟩ (1 / 2))

private lemma halfCubeBox_end_mem_Icc {d : ℕ} (hd : 1 ≤ d) :
    Function.update (1 : Fin d → ℝ) ⟨0, hd⟩ (1 / 2) ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i = ⟨0, hd⟩ <;> simp [hi]
  · by_cases hi : i = ⟨0, hd⟩ <;> simp [hi]; norm_num

private noncomputable def halfCubeRad {d : ℕ} (hd : 1 ≤ d) (i : ℕ) (ω : ℕ → Fin d → ℝ) : ℝ :=
  2 * (halfCubeBox hd).indicator (1 : (Fin d → ℝ) → ℝ) (ω (i + 1)) - 1

private lemma measurable_halfCubeRad {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    Measurable (halfCubeRad hd i) :=
  (measurable_const.mul ((measurable_const.indicator
    (measurableSet_axisBox _ _)).comp (measurable_pi_apply (i + 1)))).sub measurable_const

private lemma measurePreserving_halfCubeRad_coord {d : ℕ} (hd : 1 ≤ d) :
    MeasurePreserving (fun z : Fin d → ℝ ↦
        2 * (halfCubeBox hd).indicator (1 : (Fin d → ℝ) → ℝ) z - 1)
      (uniformCubeMeasure d) TauCeti.Probability.rademacherMeasure := by
  let g : (Fin d → ℝ) → ℝ := fun z ↦ 2 * (halfCubeBox hd).indicator (1 : (Fin d → ℝ) → ℝ) z - 1
  have hg : Measurable g :=
    (measurable_const.mul (measurable_const.indicator (measurableSet_axisBox _ _))).sub
      measurable_const
  refine ⟨hg, ?_⟩; rw [TauCeti.Probability.rademacherMeasure_eq]; ext s hs
  rw [Measure.map_apply hg hs, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  have hB : MeasurableSet (halfCubeBox hd) := measurableSet_axisBox _ _
  have hreal : (uniformCubeMeasure d).real (halfCubeBox hd) = 1 / 2 := by
    rw [halfCubeBox, uniformCubeMeasure_real_axisBox_zero (halfCubeBox_end_mem_Icc hd),
      Finset.prod_eq_single ⟨0, hd⟩ (fun i _ hi ↦ by simp [hi]) (by simp), Function.update_self]
  have hhalf : uniformCubeMeasure d (halfCubeBox hd) = 2⁻¹ := by
    rw [← ofReal_measureReal (h := measure_ne_top _ _), hreal, one_div,
      ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
  have hcompl : uniformCubeMeasure d (halfCubeBox hd)ᶜ = 2⁻¹ := by
    rw [measure_compl hB (measure_ne_top _ _), measure_univ, hhalf]
    exact ENNReal.inv_two_add_inv_two ▸ ENNReal.add_sub_cancel_left (by simp)
  have hge1 : ∀ z, g z = 1 ↔ z ∈ halfCubeBox hd := fun z ↦ by
    by_cases hz : z ∈ halfCubeBox hd <;> simp [g, hz] <;> norm_num
  have hge_neg1 : ∀ z, g z = -1 ↔ z ∉ halfCubeBox hd := fun z ↦ by
    by_cases hz : z ∈ halfCubeBox hd <;> simp [g, hz]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hneg : (-1 : ℝ) ∈ s
  · have hpre : g ⁻¹' s = Set.univ := by
      ext z; by_cases hz : z ∈ halfCubeBox hd
      · simp [(hge1 z).mpr hz, h1]
      · simp [(hge_neg1 z).mpr hz, hneg]
    simp [hpre, h1, hneg, ENNReal.inv_two_add_inv_two]
  · have hpre : g ⁻¹' s = halfCubeBox hd := by
      ext z; by_cases hz : z ∈ halfCubeBox hd
      · simp [(hge1 z).mpr hz, h1, hz]
      · simp [(hge_neg1 z).mpr hz, hneg, hz]
    simp [hpre, h1, hneg, hhalf]
  · have hpre : g ⁻¹' s = (halfCubeBox hd)ᶜ := by
      ext z; by_cases hz : z ∈ halfCubeBox hd
      · simp [(hge1 z).mpr hz, h1, hz]
      · simp [(hge_neg1 z).mpr hz, hneg, hz]
    simp [hpre, h1, hneg, hcompl]
  · have hpre : g ⁻¹' s = ∅ := by
      ext z; by_cases hz : z ∈ halfCubeBox hd
      · simp [(hge1 z).mpr hz, h1]
      · simp [(hge_neg1 z).mpr hz, hneg]
    simp [hpre, h1, hneg]

private lemma rademacher_tail_sum_ge {m N j₀ s₀ : ℕ} {ε : ℝ} (hm1 : 1 ≤ m) (hN16 : 16 ≤ N)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hj_bound : (j₀ : ℝ) + (s₀ : ℝ) ≤
      (1 - ε / 5) * Real.sqrt ((m : ℝ) * Real.log (Real.log (N : ℝ))))
    (hs_ge : Real.sqrt (m : ℝ) ≤ (s₀ : ℝ))
    (h64 : 64 * ((Real.log (Real.log (N : ℝ))) ^ 3 / (m : ℝ)) ≤ 1) :
    Real.exp (-1) / Real.sqrt 5 * (Real.log (N : ℝ)) ^ (-(1 - ε / 3)) ≤
      ∑ j ∈ Finset.Ico j₀ (j₀ + s₀), ((2 * m).choose (m + j) : ℝ) / (4 : ℝ) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hN16)
  have hll1 : 1 ≤ Real.log (Real.log (N : ℝ)) := (one_lt_log_log_of_sixteen_le hN16).le
  have h64_m : 64 * (Real.log (Real.log (N : ℝ))) ^ 3 ≤ m :=
    (div_le_one hm_pos).mp (by simpa [mul_div_assoc'] using h64)
  have h16_m : 16 * Real.log (Real.log (N : ℝ)) ≤ m := by
    nlinarith [sq_nonneg (Real.log (Real.log (N : ℝ)) - 1), hll1]
  have hj_4 : ∀ j ∈ Finset.Ico j₀ (j₀ + s₀), 4 * j ≤ m := fun j hj ↦ by
    have hjr : (j : ℝ) ≤ (1 - ε / 5) * Real.sqrt ((m : ℝ) * Real.log (Real.log (N : ℝ))) :=
      (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le).trans (by push_cast; exact hj_bound)
    have hsq : (4 * (j : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hjr 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hm_pos.le hll_pos.le)] at h1
      nlinarith [mul_nonneg hm_pos.le hll_pos.le, show (1 - ε / 5) ^ 2 ≤ 1 by nlinarith]
    exact_mod_cast le_of_sq_le_sq hsq (Nat.cast_nonneg _)
  have hterm : ∀ j ∈ Finset.Ico j₀ (j₀ + s₀),
      Real.exp (-1) / Real.sqrt (5 * (m : ℝ)) * (Real.log (N : ℝ)) ^ (-(1 - ε / 3)) ≤
        ((2 * m).choose (m + j) : ℝ) / (4 : ℝ) ^ m := fun j hj ↦ by
    have hjr : (j : ℝ) ≤ (1 - ε / 5) * Real.sqrt ((m : ℝ) * Real.log (Real.log (N : ℝ))) :=
      (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le).trans (by push_cast; exact hj_bound)
    have hsq_j : (j : ℝ) ^ 2 / (m : ℝ) ≤ (1 - ε / 3) * Real.log (Real.log (N : ℝ)) := by
      rw [div_le_iff₀ hm_pos]
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hjr 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hm_pos.le hll_pos.le)] at h1
      have hcoef : (1 - ε / 5) ^ 2 ≤ 1 - ε / 3 := by nlinarith
      nlinarith [mul_nonneg hm_pos.le hll_pos.le]
    have hcub_j : 8 * (j : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ 1 := by
      have hj_sr : (j : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.log (Real.log (N : ℝ))) :=
        hjr.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith))
      have hsq : (8 * (j : ℝ) ^ 3 / (m : ℝ) ^ 2) ^ 2 ≤ 1 ^ 2 := by
        have hj6 : (j : ℝ) ^ 6 ≤ ((m : ℝ) * Real.log (Real.log (N : ℝ))) ^ 3 := by
          calc (j : ℝ) ^ 6 = ((j : ℝ) ^ 2) ^ 3 := by ring
            _ ≤ (Real.sqrt ((m : ℝ) * Real.log (Real.log (N : ℝ))) ^ 2) ^ 3 :=
                pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hj_sr 2) 3
            _ = ((m : ℝ) * Real.log (Real.log (N : ℝ))) ^ 3 := by
                rw [Real.sq_sqrt (mul_nonneg hm_pos.le hll_pos.le)]
        rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, one_pow, div_le_one (by positivity),
          show (8 : ℝ) ^ 2 * (j : ℝ) ^ (3 * 2) = 64 * (j : ℝ) ^ 6 by norm_num,
          show (m : ℝ) ^ (2 * 2) = (m : ℝ) ^ 4 by norm_num]
        calc (64 : ℝ) * (j : ℝ) ^ 6
            ≤ 64 * ((m : ℝ) * Real.log (Real.log (N : ℝ))) ^ 3 := by gcongr
          _ = (m : ℝ) ^ 3 * (64 * (Real.log (Real.log (N : ℝ))) ^ 3) := by ring
          _ ≤ (m : ℝ) ^ 3 * (m : ℝ) := by gcongr
          _ = (m : ℝ) ^ 4 := by ring
      exact le_of_sq_le_sq hsq zero_le_one
    have hexp_ge : Real.exp (-1) * (Real.log (N : ℝ)) ^ (-(1 - ε / 3)) ≤
        Real.exp (-((j : ℝ) ^ 2 / (m : ℝ)) - 8 * (j : ℝ) ^ 3 / (m : ℝ) ^ 2) := by
      rw [Real.rpow_def_of_pos (lt_trans zero_lt_one (one_lt_log_of_sixteen_le hN16)),
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-1) / Real.sqrt (5 * (m : ℝ)) * (Real.log (N : ℝ)) ^ (-(1 - ε / 3))
        = (Real.exp (-1) * (Real.log (N : ℝ)) ^ (-(1 - ε / 3))) /
            Real.sqrt (5 * (m : ℝ)) := by ring
      _ ≤ Real.exp (-((j : ℝ) ^ 2 / (m : ℝ)) - 8 * (j : ℝ) ^ 3 / (m : ℝ) ^ 2) /
            Real.sqrt (4 * (m : ℝ) + 1) :=
          div_le_div₀ (by positivity) hexp_ge (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by linarith [(by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]))
      _ ≤ ((2 * m).choose (m + j) : ℝ) / (4 : ℝ) ^ m := choose_two_mul_add_ge hm1 (hj_4 j hj)
  calc Real.exp (-1) / Real.sqrt 5 * (Real.log (N : ℝ)) ^ (-(1 - ε / 3))
      = (Real.sqrt (m : ℝ) * (Real.exp (-1) / Real.sqrt (5 * (m : ℝ)))) *
          (Real.log (N : ℝ)) ^ (-(1 - ε / 3)) := by
        rw [Real.sqrt_mul (by norm_num), ← mul_div_assoc,
          mul_comm (Real.sqrt (m : ℝ)) (Real.exp (-1)),
          mul_div_mul_right _ _ (Real.sqrt_pos.mpr hm_pos).ne']
    _ ≤ (s₀ : ℝ) *
          (Real.exp (-1) / Real.sqrt (5 * (m : ℝ)) * (Real.log (N : ℝ)) ^ (-(1 - ε / 3))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hs_ge (by positivity)
    _ = ∑ _j ∈ Finset.Ico j₀ (j₀ + s₀),
          Real.exp (-1) / Real.sqrt (5 * (m : ℝ)) * (Real.log (N : ℝ)) ^ (-(1 - ε / 3)) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hterm

private lemma iIndepFun_halfCubeRad {d : ℕ} (hd : 1 ≤ d) :
    iIndepFun (halfCubeRad hd) (uniformCubeSeqMeasure d) :=
  ((iIndepFun_eval_uniformCubeSeqMeasure d).precomp Nat.succ_injective).comp
    (fun _ z ↦ 2 * (halfCubeBox hd).indicator (1 : (Fin d → ℝ) → ℝ) z - 1)
    fun _ ↦ (measurePreserving_halfCubeRad_coord hd).measurable

private lemma ae_eventually_halfCubeRad_lil {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∀ᶠ N : ℕ in atTop,
      |∑ i ∈ Finset.range N, halfCubeRad hd i ω| ≤
        Real.sqrt 2 * 1 * (1 + 1 / 4) * Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ))) := by
  let μ := uniformCubeSeqMeasure d
  have hmp_g := measurePreserving_halfCubeRad_coord hd
  have hmean : ∀ i, ∫ ω, halfCubeRad hd i ω ∂μ = 0 := fun i ↦ by
    have hmp := hmp_g.comp (measurePreserving_eval_uniformCubeSeqMeasure d (i + 1))
    change ∫ ω, id (((fun z ↦ 2 * (halfCubeBox hd).indicator (1 : (Fin d → ℝ) → ℝ) z - 1) ∘
      fun ω ↦ ω (i + 1)) ω) ∂μ = 0
    rw [← integral_map (hmp_g.measurable.comp (measurable_pi_apply (i + 1))).aemeasurable
      aestronglyMeasurable_id, hmp.map_eq, TauCeti.Probability.integral_rademacherMeasure]
    simp
  have hbdd : ∀ i, ∀ᵐ ω ∂μ, |halfCubeRad hd i ω| ≤ 1 := fun i ↦ ae_of_all _ fun ω ↦ by
    by_cases hz : ω (i + 1) ∈ halfCubeBox hd <;> simp [halfCubeRad, hz]; norm_num
  have hvar : ∀ i, ∫ ω, (halfCubeRad hd i ω) ^ 2 ∂μ ≤ (1 : ℝ) ^ 2 := fun i ↦
    (integral_mono (Integrable.of_bound
      ((measurable_halfCubeRad hd i).pow_const 2).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        by_cases hz : ω (i + 1) ∈ halfCubeBox hd <;> simp [halfCubeRad, hz]; norm_num))
      (integrable_const 1) (fun ω ↦ by
        by_cases hz : ω (i + 1) ∈ halfCubeBox hd <;> simp [halfCubeRad, hz]; norm_num)).trans_eq
      (by simp)
  exact (iIndepFun_halfCubeRad hd).ae_eventually_abs_sum_range_le_of_abs_le
    (fun i ↦ (measurable_halfCubeRad hd i).aemeasurable) hmean hbdd hvar zero_le_one
    (by norm_num : (0 : ℝ) < 1 / 4)

private lemma rademacher_block_half_split {B : ℕ} (hB4 : 4 ≤ B) (hBe : Even B) {n : ℕ}
    (hn : 2 ≤ n) :
    let Nseq := B ^ n
    let Mseq := B ^ (n - 1)
    let mseq := (Nseq - Mseq) / 2
    2 * mseq = Nseq - Mseq ∧ Mseq ≤ Nseq ∧ 1 ≤ mseq ∧ (Nseq : ℝ) / 4 ≤ (mseq : ℝ) := by
  intro Nseq Mseq mseq
  have hpow : Nseq = B * Mseq := by
    dsimp [Nseq, Mseq]; rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hMe : Even Mseq := Even.pow_of_ne_zero hBe (by omega)
  obtain ⟨k, hk⟩ := hMe
  have hsub : Nseq - Mseq = 2 * ((B - 1) * k) := by
    rw [hpow, hk, show k + k = 2 * k by ring]
    calc B * (2 * k) - 2 * k = B * (2 * k) - 1 * (2 * k) := by rw [one_mul]
      _ = (B - 1) * (2 * k) := (Nat.sub_mul B 1 (2 * k)).symm
      _ = 2 * ((B - 1) * k) := by ring
  have h1 : 1 ≤ Mseq := Nat.one_le_pow _ _ (by omega)
  have hle : Mseq ≤ Nseq := by rw [hpow]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h2m : 2 * mseq = Nseq - Mseq := by dsimp [mseq]; omega
  have hm1 : 1 ≤ mseq := by
    have h2_le : 2 ≤ Nseq - Mseq := by
      have h12 : 2 * Mseq ≤ B * Mseq := Nat.mul_le_mul_right Mseq (by omega)
      omega
    dsimp [mseq]; omega
  have hm_ge : (Nseq : ℝ) / 4 ≤ (mseq : ℝ) := by
    have hM_le : (Mseq : ℝ) ≤ (Nseq : ℝ) / 4 := by
      have : (Nseq : ℝ) = (B : ℝ) * (Mseq : ℝ) := by exact_mod_cast hpow
      have hBr : (4 : ℝ) ≤ B := by exact_mod_cast hB4
      nlinarith
    have : 2 * (mseq : ℝ) = (Nseq : ℝ) - (Mseq : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) h2m
      rw [Nat.cast_sub hle] at this; push_cast at this; exact this
    linarith
  exact ⟨h2m, hle, hm1, hm_ge⟩

private lemma eventually_rademacher_block_bounds {B : ℕ} (hB16 : 16 ≤ B) (hBe : Even B)
    {ε : ℝ} (hε : 0 < ε) :
    let Nseq : ℕ → ℕ := fun n ↦ B ^ n
    let mseq : ℕ → ℕ := fun n ↦ (B ^ n - B ^ (n - 1)) / 2
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      (1 - ε / 4) + 1 / Real.sqrt (Real.log (Real.log (Nseq n : ℝ))) +
        2 / Real.sqrt ((mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ))) ≤ 1 - ε / 5 ∧
      64 * ((Real.log (Real.log (Nseq n : ℝ))) ^ 3 / (mseq n : ℝ)) ≤ 1 := by
  intro Nseq mseq
  have hB4 : 4 ≤ B := by omega
  have hN_top : Tendsto Nseq atTop atTop :=
    tendsto_natCast_atTop_iff.mp
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < B)))
  have hN16_all : ∀ n ≥ 2, 16 ≤ Nseq n := fun n hn ↦
    le_trans (by norm_num) ((Nat.pow_le_pow_left hB4 2).trans (Nat.pow_le_pow_right (by omega) hn))
  have hm_ge_halfN : ∀ n ≥ 2, (Nseq n : ℝ) / 4 ≤ (mseq n : ℝ) := fun n hn ↦
    (rademacher_block_half_split hB4 hBe hn).2.2.2
  have hm_top : Tendsto (fun n ↦ (mseq n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop 2 |>.mono fun n hn ↦ hm_ge_halfN n hn)
      ((tendsto_natCast_atTop_iff.mpr hN_top).atTop_div_const (by norm_num : (0 : ℝ) < 4))
  have h_ll_N : Tendsto (fun n ↦ Real.log (Real.log (Nseq n : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp (tendsto_natCast_atTop_iff.mpr hN_top)
  have h_ll3_N : Tendsto (fun n ↦ (Real.log (Real.log (Nseq n : ℝ))) ^ 3 / (mseq n : ℝ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (Real.log (Real.log (Nseq n : ℝ)) / (Nseq n : ℝ) ^ (3⁻¹ : ℝ)) ^ 3)
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_log_log_div_rpow_atTop 1
        (by norm_num : (0 : ℝ) < 3⁻¹)).comp hN_top).pow 3
    refine squeeze_zero' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_) (by simpa [mul_zero] using h0.const_mul 4)
    · have := hm_ge_halfN n hn
      have hll := (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le (hN16_all n hn))).le
      positivity
    · have hm_ge := hm_ge_halfN n hn
      have hNp : (0 : ℝ) < Nseq n := by dsimp [Nseq]; positivity
      have hm_pos' : (0 : ℝ) < mseq n := by linarith
      have hpow3 : ((Nseq n : ℝ) ^ (3⁻¹ : ℝ)) ^ 3 = (Nseq n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]; norm_num
      have hll : 0 ≤ Real.log (Real.log (Nseq n : ℝ)) :=
        (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le (hN16_all n hn))).le
      rw [div_pow, hpow3, mul_div_assoc', div_le_div_iff₀ hm_pos' hNp]
      nlinarith [hm_ge, pow_nonneg hll 3]
  have h_inv_ll : Tendsto (fun n ↦ 1 / Real.sqrt (Real.log (Real.log (Nseq n : ℝ)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop.mpr fun b ↦
      (h_ll_N.eventually_ge_atTop (max b 0 ^ 2)).mono fun _ h ↦
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le h))
  have h_inv_m_ll : Tendsto
      (fun n ↦ 2 / Real.sqrt ((mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop.mpr fun b ↦
      ((hm_top.atTop_mul_atTop₀ h_ll_N).eventually_ge_atTop (max b 0 ^ 2)).mono fun _ h ↦
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le h))
  have hsum_t : Tendsto (fun n ↦ (1 - ε / 4) + 1 / Real.sqrt (Real.log (Real.log (Nseq n : ℝ))) +
      2 / Real.sqrt ((mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)))) atTop (𝓝 (1 - ε / 4)) := by
    simpa using (tendsto_const_nhds.add h_inv_ll).add h_inv_m_ll
  exact (eventually_ge_atTop 2).and <|
    (hsum_t.eventually (Iic_mem_nhds (by linarith))).and <|
    ((h_ll3_N.const_mul 64).eventually (Iic_mem_nhds (by norm_num : (64 : ℝ) * 0 < 1)))

private lemma not_summable_halfCubeRad_block_event {d : ℕ} (hd : 1 ≤ d) {B : ℕ} (hB16 : 16 ≤ B)
    (hBe : Even B) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let Nseq : ℕ → ℕ := fun n ↦ B ^ n
    let Mseq : ℕ → ℕ := fun n ↦ B ^ (n - 1)
    let mseq : ℕ → ℕ := fun n ↦ (Nseq n - Mseq n) / 2
    let j₀ : ℕ → ℕ := fun n ↦
      Nat.ceil ((1 - ε / 4) * Real.sqrt ((mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ))))
    let E : ℕ → Set (ℕ → Fin d → ℝ) := fun n ↦ if 2 ≤ n then
      {ω | 2 * (j₀ n : ℝ) ≤ ∑ i ∈ Finset.Ico (Mseq n) (Nseq n), halfCubeRad hd i ω} else ∅
    ¬ Summable (fun n ↦ (uniformCubeSeqMeasure d).real (E n)) := by
  intro Nseq Mseq mseq j₀ E
  let μ := uniformCubeSeqMeasure d
  have hB4 : 4 ≤ B := by omega
  have hN16_all : ∀ n ≥ 2, 16 ≤ Nseq n := fun n hn ↦
    le_trans (by norm_num) ((Nat.pow_le_pow_left hB4 2).trans (Nat.pow_le_pow_right (by omega) hn))
  let s₀ : ℕ → ℕ := fun n ↦ Nat.ceil (Real.sqrt (mseq n : ℝ))
  have h_ev := eventually_rademacher_block_bounds hB16 hBe hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h_ev
  let c : ℝ := Real.exp (-1) / Real.sqrt 5 * (Real.log (B : ℝ)) ^ (-(1 - ε / 3))
  have hc_pos : 0 < c := by
    have : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
    have := Real.log_pos this; positivity
  have hdiv_rpow : ¬ Summable (fun n : ℕ ↦ c * (n : ℝ) ^ (-(1 - ε / 3))) := fun hs ↦ by
    have hs' : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 - ε / 3))⁻¹) :=
      (hs.div_const c).congr fun n ↦ by
        rw [mul_div_cancel_left₀ _ hc_pos.ne', Real.rpow_neg (Nat.cast_nonneg n)]
    have h1 := Real.summable_nat_rpow_inv.mp hs'
    linarith
  refine fun hs ↦ hdiv_rpow ((summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le
    (fun _ ↦ by positivity) (fun n ↦ ?_) ((summable_nat_add_iff K₀).mpr hs)))
  obtain ⟨hn2, hη_le, h64_le⟩ := hK₀ (n + K₀) (Nat.le_add_left K₀ n)
  obtain ⟨h2m, _, hm1, _⟩ := rademacher_block_half_split hB4 hBe hn2
  have hmp_blk := (MeasureTheory.measurePreserving_pi
    (fun _ : Fin (2 * mseq (n + K₀)) ↦ uniformCubeMeasure d)
    (fun _ ↦ TauCeti.Probability.rademacherMeasure)
    (fun _ ↦ measurePreserving_halfCubeRad_coord hd)).comp
    (measurePreserving_comp_uniformCubeSeqMeasure d (fun k₁ k₂
      (h : Mseq (n + K₀) + k₁.val + 1 = Mseq (n + K₀) + k₂.val + 1) ↦ Fin.ext (by omega) :
      Function.Injective fun k : Fin (2 * mseq (n + K₀)) ↦ Mseq (n + K₀) + k.val + 1))
  have hE_eq : μ.real (E (n + K₀)) =
      (Measure.pi fun _ : Fin (2 * mseq (n + K₀)) ↦ TauCeti.Probability.rademacherMeasure).real
        {x : Fin (2 * mseq (n + K₀)) → ℝ | 2 * (j₀ (n + K₀) : ℝ) ≤ ∑ i, x i} := by
    let S_rad : Set (Fin (2 * mseq (n + K₀)) → ℝ) :=
      {x | 2 * (j₀ (n + K₀) : ℝ) ≤ ∑ i, x i}
    have hS_meas : MeasurableSet S_rad :=
      measurableSet_le measurable_const
        (Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_pi_apply _)
    have hpre : ((fun a i ↦ 2 * (halfCubeBox hd).indicator (1 : (Fin d → ℝ) → ℝ) (a i) - 1) ∘
          fun ω (k : Fin (2 * mseq (n + K₀))) ↦ ω (Mseq (n + K₀) + k.val + 1)) ⁻¹' S_rad =
        E (n + K₀) := by
      ext ω; simp only [E, S_rad, hn2, ↓reduceIte, Set.mem_preimage, Set.mem_ofPred_eq,
        Function.comp_apply, halfCubeRad]
      rw [Finset.sum_Ico_eq_sum_range, ← h2m, ← Fin.sum_univ_eq_sum_range]
    dsimp only [μ]; rw [← hpre]; exact hmp_blk.measureReal_preimage hS_meas.nullMeasurableSet
  have hm_pos : (0 : ℝ) < mseq (n + K₀) := Nat.cast_pos.mpr hm1
  have hll_pos : 0 < Real.log (Real.log (Nseq (n + K₀) : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le (hN16_all _ hn2))
  have hj_bound : (j₀ (n + K₀) : ℝ) + (s₀ (n + K₀) : ℝ) ≤
      (1 - ε / 5) *
        Real.sqrt ((mseq (n + K₀) : ℝ) * Real.log (Real.log (Nseq (n + K₀) : ℝ))) := by
    have hjc := Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ 1 - ε / 4)
      (Real.sqrt_nonneg ((mseq (n + K₀) : ℝ) * Real.log (Real.log (Nseq (n + K₀) : ℝ)))))
    have hsc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (mseq (n + K₀) : ℝ))
    have hsr_pos :
        0 < Real.sqrt ((mseq (n + K₀) : ℝ) * Real.log (Real.log (Nseq (n + K₀) : ℝ))) :=
      Real.sqrt_pos.mpr (mul_pos hm_pos hll_pos)
    have hmul_sr := mul_le_mul_of_nonneg_right hη_le hsr_pos.le
    have h_inv_cancel : (1 / Real.sqrt (Real.log (Real.log (Nseq (n + K₀) : ℝ)))) *
        Real.sqrt ((mseq (n + K₀) : ℝ) * Real.log (Real.log (Nseq (n + K₀) : ℝ))) =
        Real.sqrt (mseq (n + K₀) : ℝ) := by
      rw [Real.sqrt_mul hm_pos.le, one_div, mul_left_comm,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hll_pos).ne', mul_one]
    rw [add_mul, add_mul, div_mul_cancel₀ _ hsr_pos.ne', h_inv_cancel] at hmul_sr
    dsimp only [j₀, s₀] at *; linarith
  have hlogN : (Real.log (Nseq (n + K₀) : ℝ)) ^ (-(1 - ε / 3)) =
      (Real.log (B : ℝ)) ^ (-(1 - ε / 3)) * ((n + K₀ : ℕ) : ℝ) ^ (-(1 - ε / 3)) := by
    have hBr : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
    rw [show (Nseq (n + K₀) : ℝ) = (B : ℝ) ^ (n + K₀) by dsimp [Nseq]; push_cast; rfl,
      Real.log_pow, Real.mul_rpow (Nat.cast_nonneg _) (Real.log_pos hBr).le, mul_comm]
  calc c * ((n + K₀ : ℕ) : ℝ) ^ (-(1 - ε / 3))
      = Real.exp (-1) / Real.sqrt 5 * (Real.log (Nseq (n + K₀) : ℝ)) ^ (-(1 - ε / 3)) := by
        rw [hlogN]; dsimp [c]; ring
    _ ≤ ∑ j ∈ Finset.Ico (j₀ (n + K₀)) (j₀ (n + K₀) + s₀ (n + K₀)),
          ((2 * mseq (n + K₀)).choose (mseq (n + K₀) + j) : ℝ) / (4 : ℝ) ^ mseq (n + K₀) :=
        rademacher_tail_sum_ge hm1 (hN16_all _ hn2) hε hε1 hj_bound (Nat.le_ceil _) h64_le
    _ ≤ μ.real (E (n + K₀)) :=
        hE_eq ▸ pi_rademacher_sum_ge_of_choose (mseq (n + K₀)) (j₀ (n + K₀)) (s₀ (n + K₀))

private lemma ae_frequently_halfCubeRad_block_ge {d : ℕ} (hd : 1 ≤ d) {B : ℕ} (hB16 : 16 ≤ B)
    (hBe : Even B) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let Nseq : ℕ → ℕ := fun n ↦ B ^ n
    let Mseq : ℕ → ℕ := fun n ↦ B ^ (n - 1)
    let mseq : ℕ → ℕ := fun n ↦ (Nseq n - Mseq n) / 2
    let j₀ : ℕ → ℕ := fun n ↦
      Nat.ceil ((1 - ε / 4) * Real.sqrt ((mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ))))
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∃ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 2 * (j₀ n : ℝ) ≤ ∑ i ∈ Finset.Ico (Mseq n) (Nseq n), halfCubeRad hd i ω := by
  intro Nseq Mseq mseq j₀
  let μ := uniformCubeSeqMeasure d
  let E : ℕ → Set (ℕ → Fin d → ℝ) := fun n ↦ if 2 ≤ n then
    {ω | 2 * (j₀ n : ℝ) ≤ ∑ i ∈ Finset.Ico (Mseq n) (Nseq n), halfCubeRad hd i ω} else ∅
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ by
    dsimp only [E]; split_ifs
    · exact measurableSet_le measurable_const
        (Finset.measurable_sum _ fun i _ ↦ measurable_halfCubeRad hd i)
    · exact MeasurableSet.empty
  have hE_ind : Pairwise fun n₁ n₂ ↦ IndepSet (E n₁) (E n₂) μ := fun n₁ n₂ hne ↦ by
    dsimp only [E]; split_ifs with h1 h2
    · have hdisj : Disjoint (Finset.Ico (Mseq n₁) (Nseq n₁) : Set ℕ)
          (Finset.Ico (Mseq n₂) (Nseq n₂) : Set ℕ) :=
        Set.disjoint_iff.mpr fun i ⟨hi1, hi2⟩ ↦ by
          simp only [Finset.mem_coe, Finset.mem_Ico] at hi1 hi2
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have : Nseq n₁ ≤ Mseq n₂ := Nat.pow_le_pow_right (by omega) (by omega); omega
          · have : Nseq n₂ ≤ Mseq n₁ := Nat.pow_le_pow_right (by omega) (by omega); omega
      have hU : Measurable[TauCeti.Probability.blockSigma (halfCubeRad hd)
          (Finset.Ico (Mseq n₁) (Nseq n₁) : Set ℕ)]
          (fun ω ↦ ∑ i ∈ Finset.Ico (Mseq n₁) (Nseq n₁), halfCubeRad hd i ω) :=
        Finset.measurable_sum _ fun i hi ↦ TauCeti.Probability.measurable_blockSigma_of_mem hi
      have hV : Measurable[TauCeti.Probability.blockSigma (halfCubeRad hd)
          (Finset.Ico (Mseq n₂) (Nseq n₂) : Set ℕ)]
          (fun ω ↦ ∑ i ∈ Finset.Ico (Mseq n₂) (Nseq n₂), halfCubeRad hd i ω) :=
        Finset.measurable_sum _ fun i hi ↦ TauCeti.Probability.measurable_blockSigma_of_mem hi
      have hind_fun := TauCeti.Probability.indepFun_of_measurable_blockSigma
        ((iIndepFun_halfCubeRad hd).precomp Subtype.coe_injective)
        (fun i _ ↦ measurable_halfCubeRad hd i) hdisj hU hV
      exact (indepFun_iff_indepSet_preimage
        (Finset.measurable_sum _ fun i _ ↦ measurable_halfCubeRad hd i)
        (Finset.measurable_sum _ fun i _ ↦ measurable_halfCubeRad hd i)).mp
        hind_fun _ _ measurableSet_Ici measurableSet_Ici
    · exact indepSet_empty_right _
    · exact indepSet_empty_left _
    · exact indepSet_empty_left _
  have hnot_sum := not_summable_halfCubeRad_block_event hd hB16 hBe hε hε1
  have hm1 : μ (limsup E atTop) = 1 := by
    rw [← ofReal_measureReal (h := measure_ne_top _ _),
      measureReal_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_ind hnot_sum,
      ENNReal.ofReal_one]
  have h_lim_meas : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas _
  have hnull : μ (limsup E atTop)ᶜ = 0 := by
    rw [measure_compl h_lim_meas (measure_ne_top _ _), measure_univ, hm1, tsub_self]
  have h_set : {ω | ¬ ∃ᶠ n in atTop, ω ∈ E n} = (limsup E atTop)ᶜ := by
    ext ω; simp [Filter.limsup_eq_iInf_iSup_of_nat, frequently_atTop]
  have hae_freq : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ E n := ae_iff.mpr (h_set ▸ hnull)
  filter_upwards [hae_freq] with ω hfreq
  rw [frequently_atTop] at hfreq ⊢
  intro K
  obtain ⟨n, hn, hmem⟩ := hfreq (max K 2)
  refine ⟨n, (le_max_left K 2).trans hn, ?_⟩
  have hn2 : 2 ≤ n := (le_max_right K 2).trans hn
  simpa [E, hn2] using hmem

private lemma ae_frequently_linfStarDiscrepancy_div_ge_of_pos {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∃ᶠ N : ℕ in atTop,
      (1 - ε) * Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) ≤
        linfStarDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ) := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ae_of_all _ fun ω ↦ (eventually_ge_atTop 16).frequently.mono fun N _ ↦ ?_
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε1) (Real.sqrt_nonneg _)).trans
      (div_nonneg (linfStarDiscrepancy_nonneg _) (Nat.cast_nonneg _))
  let B : ℕ := 2 * (Nat.ceil (64 / ε ^ 2) + 2)
  have hBe : Even B := ⟨Nat.ceil (64 / ε ^ 2) + 2, by dsimp [B]; ring⟩
  have hB16 : 16 ≤ B := by
    have h64 : (64 : ℝ) ≤ 64 / ε ^ 2 := (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by nlinarith)
    have hceil : (64 : ℝ) ≤ (Nat.ceil (64 / ε ^ 2) : ℝ) := h64.trans (Nat.le_ceil _)
    have hBr : (16 : ℝ) ≤ B := by dsimp [B]; push_cast; linarith
    exact_mod_cast hBr
  have hB4 : 4 ≤ B := by omega
  have hB_inv : 1 / (B : ℝ) ≤ ε ^ 2 / 64 := by
    have h1 : 64 / ε ^ 2 ≤ (B : ℝ) := by
      have hc := Nat.le_ceil (64 / ε ^ 2); dsimp [B]; push_cast; linarith
    rw [one_div_le (by positivity) (by positivity), one_div_div]; exact h1
  let Nseq : ℕ → ℕ := fun n ↦ B ^ n
  let Mseq : ℕ → ℕ := fun n ↦ B ^ (n - 1)
  let mseq : ℕ → ℕ := fun n ↦ (Nseq n - Mseq n) / 2
  let η : ℝ := ε / 4
  let j₀ : ℕ → ℕ := fun n ↦
    Nat.ceil ((1 - η) * Real.sqrt ((mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ))))
  have hB_half : (1 - η) * Real.sqrt (1 - 1 / (B : ℝ)) - Real.sqrt (2 / (B : ℝ)) ≥ 1 - ε := by
    have hsq1 : (1 - ε / 4) ^ 2 ≤ 1 - 1 / (B : ℝ) := by nlinarith [hB_inv]
    have h1 : 1 - ε / 4 ≤ Real.sqrt (1 - 1 / (B : ℝ)) :=
      le_of_sq_le_sq (hsq1.trans_eq (Real.sq_sqrt (by linarith)).symm) (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (2 / (B : ℝ)) ≤ ε / 4 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Real.sq_sqrt (by positivity), show (2 : ℝ) / B = 2 * (1 / B) by ring]
      nlinarith [hB_inv]
    dsimp [η]; nlinarith
  filter_upwards [ae_frequently_halfCubeRad_block_ge hd hB16 hBe hε hε1,
    ae_eventually_halfCubeRad_lil hd] with ω hfreq hrad
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hrad
  rw [frequently_atTop] at hfreq ⊢; intro K₀
  obtain ⟨n, hn_ge, hn2, hn_mem⟩ := hfreq (max (K₀ + 2) (K₁ + 2))
  have hMn_ge : K₁ ≤ Mseq n := by
    have := (Nat.lt_pow_self (a := B) (n := n - 1) (by omega)).le; dsimp [Mseq]; omega
  have hN_ge : K₀ ≤ Nseq n := by
    have := (Nat.lt_pow_self (a := B) (n := n) (by omega)).le; dsimp [Nseq]; omega
  refine ⟨Nseq n, hN_ge, ?_⟩
  have hN_pos : (0 : ℝ) < Nseq n := by dsimp [Nseq]; positivity
  have hpow_nat : Nseq n = B * Mseq n := by
    dsimp [Nseq, Mseq]; rw [← pow_succ', show n - 1 + 1 = n by omega]
  obtain ⟨h2m, hMN, _, hmN_ge⟩ := rademacher_block_half_split hB4 hBe hn2
  have hmN_eq : (mseq n : ℝ) = ((1 - 1 / (B : ℝ)) / 2) * (Nseq n : ℝ) := by
    have h1 : 2 * (mseq n : ℝ) = (Nseq n : ℝ) - (Mseq n : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) h2m
      rw [Nat.cast_sub hMN, Nat.cast_mul, Nat.cast_ofNat] at this; exact this
    have h2 : (Nseq n : ℝ) = (B : ℝ) * (Mseq n : ℝ) := by exact_mod_cast hpow_nat
    have hBp : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    field_simp; nlinarith
  have hM_le : |∑ i ∈ Finset.range (Mseq n), halfCubeRad hd i ω| ≤
      2 * Real.sqrt ((Mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ))) := by
    have hM16 : 16 ≤ Mseq n := hB16.trans (Nat.le_self_pow (by omega) B)
    have hMN_le : (Mseq n : ℝ) ≤ Nseq n := by exact_mod_cast hMN
    have hll_mono : Real.log (Real.log (Mseq n : ℝ)) ≤ Real.log (Real.log (Nseq n : ℝ)) :=
      Real.log_le_log (lt_trans zero_lt_one (one_lt_log_of_sixteen_le hM16))
        (Real.log_le_log (by positivity) hMN_le)
    have hsq2 : Real.sqrt 2 * 1 * (1 + 1 / 4 : ℝ) ≤ 2 := by
      have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; linarith
    exact (hK₁ (Mseq n) hMn_ge).trans (mul_le_mul hsq2
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hll_mono (Nat.cast_nonneg _)))
      (Real.sqrt_nonneg _) zero_le_two)
  have hsum_split : ∑ i ∈ Finset.range (Nseq n), halfCubeRad hd i ω =
      ∑ i ∈ Finset.range (Mseq n), halfCubeRad hd i ω +
        ∑ i ∈ Finset.Ico (Mseq n) (Nseq n), halfCubeRad hd i ω := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.sum_Ico_consecutive (fun i ↦ halfCubeRad hd i ω) (Nat.zero_le _) hMN).symm
  have hdisc_ge : (1 / 2 : ℝ) * |∑ i ∈ Finset.range (Nseq n), halfCubeRad hd i ω| ≤
      linfStarDiscrepancy (fun k : Fin (Nseq n) ↦ ω (k.val + 1)) := by
    have hloc : ∑ i ∈ Finset.range (Nseq n), halfCubeRad hd i ω =
        2 * localDiscrepancy (fun k : Fin (Nseq n) ↦ ω (k.val + 1)) (halfCubeBox hd) := by
      rw [localDiscrepancy_def, cast_pointCount_eq_sum_indicator, Fin.sum_univ_eq_sum_range
        (fun k ↦ (halfCubeBox hd).indicator 1 (ω (k + 1)))]
      have hvol : volume.real (halfCubeBox hd) = 1 / 2 := by
        rw [halfCubeBox, volume_real_axisBox_zero (fun i ↦ (halfCubeBox_end_mem_Icc hd).1 i),
          Finset.prod_eq_single ⟨0, hd⟩ (fun i _ hi ↦ by simp [hi]) (by simp), Function.update_self]
      simp only [halfCubeRad, hvol, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]; ring
    rw [hloc, abs_mul, abs_of_pos zero_lt_two, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
    exact abs_localDiscrepancy_le_linfStarDiscrepancy _ (halfCubeBox_end_mem_Icc hd)
  have htri : (∑ i ∈ Finset.Ico (Mseq n) (Nseq n), halfCubeRad hd i ω) -
      |∑ i ∈ Finset.range (Mseq n), halfCubeRad hd i ω| ≤
      |∑ i ∈ Finset.range (Nseq n), halfCubeRad hd i ω| := by
    have h1 := abs_sub_le (∑ i ∈ Finset.range (Nseq n), halfCubeRad hd i ω)
      0 (∑ i ∈ Finset.range (Mseq n), halfCubeRad hd i ω)
    rw [sub_zero, zero_sub, abs_neg, hsum_split, add_sub_cancel_left] at h1
    rw [← hsum_split] at h1
    linarith [le_abs_self (∑ i ∈ Finset.Ico (Mseq n) (Nseq n), halfCubeRad hd i ω)]
  have hj_le : (1 - η) * Real.sqrt ((mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ))) ≤
      (j₀ n : ℝ) := Nat.le_ceil _
  have hM_eq_invB : (Mseq n : ℝ) = (1 / (B : ℝ)) * (Nseq n : ℝ) := by
    have h2 : (Nseq n : ℝ) = (B : ℝ) * (Mseq n : ℝ) := by exact_mod_cast hpow_nat
    have hBp : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    field_simp; linarith
  have hN16 : 16 ≤ Nseq n :=
    le_trans (by norm_num) ((Nat.pow_le_pow_left hB4 2).trans (Nat.pow_le_pow_right (by omega) hn2))
  have hll_nn : 0 ≤ Real.log (Real.log (Nseq n : ℝ)) :=
    (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hN16)).le
  have hB_ge4 : (4 : ℝ) ≤ B := by exact_mod_cast hB4
  have h1B_nn : 0 ≤ 1 - 1 / (B : ℝ) := by
    have : 1 / (B : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hB_ge4
    linarith
  have hs1 : Real.sqrt ((mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ))) =
      Real.sqrt (1 - 1 / (B : ℝ)) *
        Real.sqrt ((Nseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)) / 2) := by
    rw [show (mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)) =
        (1 - 1 / (B : ℝ)) * ((Nseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)) / 2) by
      rw [hmN_eq]; ring]
    rw [Real.sqrt_mul h1B_nn]
  have hs2 : Real.sqrt ((Mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ))) =
      Real.sqrt (2 / (B : ℝ)) *
        Real.sqrt ((Nseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)) / 2) := by
    rw [show (Mseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)) =
        (2 / (B : ℝ)) * ((Nseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)) / 2) by
      rw [hM_eq_invB]; ring]
    rw [Real.sqrt_mul (by positivity)]
  have htot : (1 - ε) * Real.sqrt ((Nseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)) / 2) ≤
      linfStarDiscrepancy (fun k : Fin (Nseq n) ↦ ω (k.val + 1)) := by
    have h1 := mul_le_mul_of_nonneg_right hB_half
      (Real.sqrt_nonneg ((Nseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)) / 2))
    rw [sub_mul ((1 - η) * Real.sqrt (1 - 1 / (B : ℝ))), mul_assoc (1 - η), ← hs1, ← hs2] at h1
    rw [sub_mul (1 : ℝ) ε]
    linarith
  calc (1 - ε) * Real.sqrt (Real.log (Real.log (Nseq n : ℝ)) / (2 * (Nseq n : ℝ)))
      = ((1 - ε) * Real.sqrt ((Nseq n : ℝ) * Real.log (Real.log (Nseq n : ℝ)) / 2)) /
          (Nseq n : ℝ) := by
        rw [mul_div_assoc, sqrt_mul_div_eq hN_pos hll_nn]
    _ ≤ linfStarDiscrepancy (fun k : Fin (Nseq n) ↦ ω (k.val + 1)) / (Nseq n : ℝ) :=
        div_le_div_of_nonneg_right htot hN_pos.le

/-- **Kiefer lower law of the iterated logarithm for $L_\infty$ star discrepancy**: for every
dimension $d \ge 1$ and `uniformCubeSeqMeasure d`-almost every $\omega$, for all $\varepsilon > 0$
frequently $(1 - \varepsilon)\sqrt{\frac{\log\log N}{2N}} \le D_N^*(\omega)$. -/
theorem ae_frequently_linfStarDiscrepancy_div_ge {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∀ ε > 0, ∃ᶠ N : ℕ in atTop,
      (1 - ε) * Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) ≤
        linfStarDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ) := by
  have h_nat : ∀ m : ℕ, ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∃ᶠ N : ℕ in atTop,
      (1 - 1 / ((m : ℝ) + 1)) * Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) ≤
        linfStarDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ) :=
    fun m ↦ ae_frequently_linfStarDiscrepancy_div_ge_of_pos hd (by positivity)
  filter_upwards [ae_all_iff.mpr h_nat] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (hω m).mono fun N hN ↦ le_trans (mul_le_mul_of_nonneg_right
    (by linarith [(by simpa using hm : 1 / ((m : ℝ) + 1) < ε)]) (Real.sqrt_nonneg _)) hN

private lemma limsup_eq_one_of_ae_bounds {f : ℕ → ℝ} (hf_nn : ∀ N, 0 ≤ f N)
    (h_up : ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      f N ≤ (1 + ε) * Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))))
    (h_lo : ∀ ε > 0, ∃ᶠ N : ℕ in atTop,
      (1 - ε) * Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) ≤ f N) :
    Filter.limsup (fun N : ℕ ↦ f N * Real.sqrt (2 * (N : ℝ) / Real.log (Real.log (N : ℝ))))
      atTop = 1 := by
  let u : ℕ → ℝ := fun N ↦ f N * Real.sqrt (2 * (N : ℝ) / Real.log (Real.log (N : ℝ)))
  have hmul_one : ∀ N : ℕ, 16 ≤ N →
      Real.sqrt (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) *
        Real.sqrt (2 * (N : ℝ) / Real.log (Real.log (N : ℝ))) = 1 := fun N hN16 ↦ by
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hN16)
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [← Real.sqrt_mul (by positivity),
      show (Real.log (Real.log (N : ℝ)) / (2 * (N : ℝ))) *
          (2 * (N : ℝ) / Real.log (Real.log (N : ℝ))) = 1 by
        field_simp [hll_pos.ne', hN.ne'],
      Real.sqrt_one]
  have h_ev : ∀ ε > 0, ∀ᶠ N in atTop, u N ≤ 1 + ε := fun ε hε ↦ by
    filter_upwards [h_up ε hε, eventually_ge_atTop 16] with N hN hN16
    have h := mul_le_mul_of_nonneg_right hN
      (Real.sqrt_nonneg (2 * (N : ℝ) / Real.log (Real.log (N : ℝ))))
    rw [mul_assoc, hmul_one N hN16, mul_one] at h; exact h
  have h_freq : ∀ ε > 0, ∃ᶠ N in atTop, 1 - ε ≤ u N := fun ε hε ↦
    ((h_lo ε hε).and_eventually (eventually_ge_atTop 16)).mono fun N ⟨hN, hN16⟩ ↦ by
      have h := mul_le_mul_of_nonneg_right hN
        (Real.sqrt_nonneg (2 * (N : ℝ) / Real.log (Real.log (N : ℝ))))
      rw [mul_assoc, hmul_one N hN16, mul_one] at h; exact h
  have h_cobdd : atTop.IsCoboundedUnder (· ≤ ·) u :=
    ⟨0, fun a ha ↦ by
      obtain ⟨N, hN⟩ := (eventually_map.mp ha).exists
      exact (mul_nonneg (hf_nn N) (Real.sqrt_nonneg _)).trans hN⟩
  have h_bdd : atTop.IsBoundedUnder (· ≤ ·) u :=
    ⟨2, eventually_map.mpr ((h_ev 1 zero_lt_one).mono fun _ h ↦ by linarith)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le h_cobdd (h_ev ε hε)) ?_
  refine le_limsup_of_le h_bdd fun b hb ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, h1, h2⟩ := ((h_freq ε hε).and_eventually hb).exists; linarith

/-- **Exact Kiefer $\limsup = 1$ for $L_\infty$ star discrepancy** when $d \ge 1$. -/
theorem ae_limsup_linfStarDiscrepancy_eq_one {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d,
      Filter.limsup (fun N : ℕ ↦
        (linfStarDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ)) *
          Real.sqrt (2 * (N : ℝ) / Real.log (Real.log (N : ℝ)))) atTop = 1 := by
  filter_upwards [ae_eventually_linfStarDiscrepancy_div_le d,
    ae_frequently_linfStarDiscrepancy_div_ge hd] with ω hup hlo
  exact limsup_eq_one_of_ae_bounds
    (fun N ↦ div_nonneg (linfStarDiscrepancy_nonneg _) (Nat.cast_nonneg _)) hup hlo

/-- **Exact Kiefer $\limsup = 1$ for $L_\infty$ extreme discrepancy** when $d \ge 1$. -/
theorem ae_limsup_linfExtremeDiscrepancy_eq_one {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d,
      Filter.limsup (fun N : ℕ ↦
        (linfExtremeDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ)) *
          Real.sqrt (2 * (N : ℝ) / Real.log (Real.log (N : ℝ)))) atTop = 1 := by
  filter_upwards [ae_eventually_linfExtremeDiscrepancy_div_le d,
    ae_frequently_linfStarDiscrepancy_div_ge hd] with ω hup hlo
  exact limsup_eq_one_of_ae_bounds
    (fun N ↦ div_nonneg (linfExtremeDiscrepancy_nonneg _) (Nat.cast_nonneg _)) hup
    fun ε hε ↦ (hlo ε hε).mono fun N hN ↦ hN.trans
      (div_le_div_of_nonneg_right (linfStarDiscrepancy_le_extreme _) (Nat.cast_nonneg _))

/-- **Non-vacuity witness** for Kiefer's LIL in dimension $d = 1$ with `Nontrivial (Fin 1 → ℝ)`:
the canonical sequence measure `uniformCubeSeqMeasure 1` is a probability measure for which both
normalized star and extreme discrepancies achieve exact $\limsup = 1$ almost surely. -/
theorem exists_nontrivial_kiefer_lil_witness :
    ∃ (μ : Measure (ℕ → Fin 1 → ℝ)), Nontrivial (Fin 1 → ℝ) ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ ω ∂μ, Filter.limsup (fun N : ℕ ↦
        (linfStarDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ)) *
          Real.sqrt (2 * (N : ℝ) / Real.log (Real.log (N : ℝ)))) atTop = 1) ∧
      (∀ᵐ ω ∂μ, Filter.limsup (fun N : ℕ ↦
        (linfExtremeDiscrepancy (fun k : Fin N ↦ ω (k.val + 1)) / (N : ℝ)) *
          Real.sqrt (2 * (N : ℝ) / Real.log (Real.log (N : ℝ)))) atTop = 1) :=
  ⟨uniformCubeSeqMeasure 1, inferInstance, inferInstance,
    ae_limsup_linfStarDiscrepancy_eq_one le_rfl,
    ae_limsup_linfExtremeDiscrepancy_eq_one le_rfl⟩

end ProbabilityTheory
