module

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import PaperLib.Probability.Martingale.HardySpace.Basic
public import PaperLib.Probability.Martingale.HardySpace.DavisDecomposition
public import PaperLib.Probability.Martingale.HardySpace.Inequalities
public import PaperLib.Probability.Martingale.HardySpace.PredictableEmbeddings

import PaperLib.Probability.Martingale.Transform.Basic
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Lower Discrete BDG and Full-Range Predictable Embeddings

This module completes the lower discrete Burkholder–Davis–Gundy inequalities ($1 \le p < \infty$)
and full-range predictable embeddings ($0 < p < \infty$) for discrete-time real-valued martingales
on a filtered finite measure space $(\Omega, \mathcal{F}, \mu)$ with
$(\mathcal{F}_n)_{n \in \mathbb{N}}$ in Lean with standard axioms:

1. **Lower discrete BDG** ($1 \le p < \infty$):
   - `MeasureTheory.Martingale.eMartingaleHardySNorm_le_eMartingaleHardyMaxNorm`
     ($M_0 = 0$ a.e.), via Davis's maximal decomposition ($1 \le p < 2$), orthogonality ($p = 2$),
     and Burkholder–Gundy good-$\lambda$ tail/layer-cake bounds ($2 < p < \infty$);
   - `MeasureTheory.Martingale.eMartingaleHardySNorm_le_two_mul_eMartingaleHardyMaxNorm`
     (general $M_0$);
   - `MeasureTheory.Martingale.eMartingaleHardysNorm_le_eMartingaleHardyMaxNorm`
     ($H_p^s \hookrightarrow H_p^*$ for $2 \le p < \infty$).
2. **Full-range predictable embeddings** ($0 < p < \infty$):
   - $\mathcal{Q}_p \hookrightarrow H_p^*$
     (`MeasureTheory.Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardyQNorm`),
   - $\mathcal{Q}_p \hookrightarrow H_p^s$
     (`MeasureTheory.Martingale.eMartingaleHardysNorm_le_eMartingaleHardyQNorm`),
   - $\mathcal{P}_p \hookrightarrow H_p^S$
     (`MeasureTheory.Martingale.eMartingaleHardySNorm_le_eMartingaleHardyPNorm`),
   - $\mathcal{P}_p \hookrightarrow H_p^s$
     (`MeasureTheory.Martingale.eMartingaleHardysNorm_le_eMartingaleHardyPNorm`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Layer-cake, Young, and pathwise quadratic-variation helpers -/

section Helpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma lintegral_iSup_rpow_eq {u : ℕ → Ω → ℝ≥0∞} {U : Ω → ℝ≥0∞}
    (hu_meas : ∀ n, Measurable (u n)) (hu_mono : ∀ ω, Monotone (fun n ↦ u n ω))
    (hU : ∀ ω, U ω = ⨆ n, u n ω) {p : ℝ} (hp0 : 0 < p) :
    ∫⁻ ω, U ω ^ p ∂μ = ⨆ N : ℕ, ∫⁻ ω, u N ω ^ p ∂μ := by
  rw [show (fun ω ↦ U ω ^ p) = fun ω ↦ ⨆ N : ℕ, u N ω ^ p from funext fun ω ↦ by
    rw [hU ω, ENNReal.iSup_rpow_of_nonneg hp0.le]]
  exact lintegral_iSup (fun N ↦ (hu_meas N).pow_const p)
    fun _ _ hmn ω ↦ ENNReal.rpow_le_rpow (hu_mono ω hmn) hp0.le

private lemma martingale_sub_zero_local [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) : Martingale (fun n ω ↦ M n ω - M 0 ω) ℱ μ :=
  hM.sub ⟨fun n ↦ (hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n)), fun s _ _ ↦
    (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le s))) (hM.integrable 0)).eventuallyEq⟩

private lemma stronglyMeasurable_partialSups_fn_local {g : ℕ → Ω → ℝ}
    (hg : ∀ n, StronglyMeasurable[ℱ n] (g n)) (N : ℕ) :
    StronglyMeasurable[ℱ N] (partialSups g N) := by
  let _ : MeasurableSpace Ω := ℱ N; rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (fun _ h1 _ h2 ↦ h1.sup h2)
    fun k hk ↦ (hg k).mono (ℱ.mono (Finset.mem_Iic.mp hk))

private lemma sqrt_qv_le_mul_partialSups (M' : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    Real.sqrt (quadraticVariation M' N ω) ≤
      (2 * Real.sqrt N) * partialSups (fun k ω' ↦ |M' k ω'|) N ω := by
  set U := partialSups (fun k ω' ↦ |M' k ω'|) N ω
  have hU_nn : 0 ≤ U :=
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M' k ω'|) (Nat.zero_le N) ω)
  rw [← Real.sqrt_sq (mul_nonneg (by positivity) hU_nn),
    show ((2 * Real.sqrt N) * U) ^ 2 = (N : ℝ) * (2 * U) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring]
  refine Real.sqrt_le_sqrt ?_
  rw [quadraticVariation_def]
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hk1 : |M' (k + 1) ω| ≤ U :=
    le_partialSups_of_le (fun j ω' ↦ |M' j ω'|) (Finset.mem_range.mp hk) ω
  have hk0 : |M' k ω| ≤ U :=
    le_partialSups_of_le (fun j ω' ↦ |M' j ω'|) (Nat.le_of_lt (Finset.mem_range.mp hk)) ω
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2

private lemma lintegral_meas_lt_mul_scale {f : Ω → ℝ} {c p : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_meas : Measurable f) :
    ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {ω | c * t < f ω} * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal ((1 / c) ^ p) * ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ := by
  have heq := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun ω ↦ f ω / c)
    (.of_forall fun ω ↦ div_nonneg (hf_nn ω) hc.le) (hf_meas.div_const c).aemeasurable hp
  simp_rw [show ∀ t : ℝ, {ω | t < f ω / c} = {ω | c * t < f ω} from fun t ↦ by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [lt_div_iff₀ hc, mul_comm]] at heq
  rw [← heq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ω ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (hf_nn ω)]
    congr 2; ring

private lemma young_sq_rpow_sub_two_local {p C u v : ℝ} (hp : 2 < p) (hC : 0 < C)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    C * (v ^ 2 * u ^ (p - 2)) ≤ C ^ (p / 2) * (2 : ℝ) ^ (p - 2) * v ^ p + (1 / 4) * u ^ p := by
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := sub_pos.mpr hp
  set a : ℝ := C * (4 : ℝ) ^ ((p - 2) / p) * v ^ 2
  set b : ℝ := (4 : ℝ) ^ (-((p - 2) / p)) * u ^ (p - 2)
  have hconj : (p / 2).HolderConjugate (p / (p - 2)) :=
    Real.holderConjugate_iff.mpr ⟨by linarith, by field_simp [hp0.ne', hpm2.ne']; ring⟩
  have hy := Real.young_inequality_of_nonneg (by positivity : 0 ≤ a) (by positivity : 0 ≤ b) hconj
  have hab : a * b = C * (v ^ 2 * u ^ (p - 2)) := by
    have h4 : (4 : ℝ) ^ ((p - 2) / p) * (4 : ℝ) ^ (-((p - 2) / p)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
    dsimp only [a, b]; linear_combination C * (v ^ 2 * u ^ (p - 2)) * h4
  have ha_pow : a ^ (p / 2) / (p / 2) ≤ C ^ (p / 2) * (2 : ℝ) ^ (p - 2) * v ^ p :=
    (div_le_self (by positivity) (by linarith)).trans (le_of_eq (by
      dsimp only [a]
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow hC.le (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (p - 2) / p * (p / 2) = (p - 2) / 2 by field_simp [hp0.ne'],
        show (4 : ℝ) ^ ((p - 2) / 2) = (2 : ℝ) ^ (p - 2) by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; congr 1; ring,
        ← Real.rpow_natCast v 2, ← Real.rpow_mul hv,
        show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]))
  have hb_pow : b ^ (p / (p - 2)) / (p / (p - 2)) ≤ (1 / 4) * u ^ p :=
    (div_le_self (by positivity) ((one_le_div hpm2).mpr (by linarith))).trans (le_of_eq (by
      dsimp only [b]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show -((p - 2) / p) * (p / (p - 2)) = -1 by field_simp [hp0.ne', hpm2.ne'],
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_one,
        ← Real.rpow_mul hu, show (p - 2) * (p / (p - 2)) = p by field_simp [hpm2.ne']]
      ring))
  linarith

end Helpers

/-! ### 2. Lower discrete BDG ($1 \le p < \infty$) and full-range embeddings -/

section LowerBDG

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- Explicit constant $c_p^{\mathrm{low}}$ for the lower discrete Burkholder–Davis–Gundy
inequality $\|S(M)\|_p \le c_p^{\mathrm{low}}\, \|M^*\|_p$ ($1 \le p < \infty$). -/
@[expose] def discreteLowerBdgConst (p : ℝ) : ℝ :=
  if p < 1 then 1
  else if p < 2 then 4 + 4 * p + (1 + 2 / (2 - p)) ^ (1 / p) * (13 + 4 * p)
  else if p = 2 then 1
  else (2 * ((4 * (2 : ℝ) ^ ((p + 1) / 2)) ^ p +
    (2 ^ (p + 1) * (p / (p - 2))) ^ (p / 2) * (2 : ℝ) ^ (p - 2))) ^ (1 / p)

theorem discreteLowerBdgConst_def (p : ℝ) :
    discreteLowerBdgConst p =
      if p < 1 then 1
      else if p < 2 then 4 + 4 * p + (1 + 2 / (2 - p)) ^ (1 / p) * (13 + 4 * p)
      else if p = 2 then 1
      else (2 * ((4 * (2 : ℝ) ^ ((p + 1) / 2)) ^ p +
        (2 ^ (p + 1) * (p / (p - 2))) ^ (p / 2) * (2 : ℝ) ^ (p - 2))) ^ (1 / p) := rfl

@[simp, grind =]
theorem discreteLowerBdgConst_two : discreteLowerBdgConst 2 = 1 := by
  simp [discreteLowerBdgConst_def]

theorem discreteLowerBdgConst_pos (p : ℝ) : 0 < discreteLowerBdgConst p := by
  rw [discreteLowerBdgConst_def]; split_ifs with h1 h2 h3
  · norm_num
  · have : 0 < 2 - p := sub_pos.mpr h2
    have : 0 < p := by linarith [not_lt.mp h1]
    positivity
  · norm_num
  · have : 0 < p - 2 := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3))
    have : 0 < p := by linarith
    positivity

private lemma bdg_lower_gt_two_tail [IsFiniteMeasure μ] {M' : ℕ → Ω → ℝ}
    (hM' : Martingale M' ℱ μ) (N : ℕ)
    (hU_L2 : MemLp (partialSups (fun k ω ↦ |M' k ω|) N) 2 μ)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    μ {ω | 2 * t < Real.sqrt (quadraticVariation M' N ω)} ≤
      μ {ω | δ * t < partialSups (fun k ω' ↦ |M' k ω'|) N ω} +
        ENNReal.ofReal (2 * δ ^ 2) * μ {ω | t < Real.sqrt (quadraticVariation M' N ω)} +
        ENNReal.ofReal (2 / t ^ 2) * ∫⁻ ω in {ω | t < Real.sqrt (quadraticVariation M' N ω)},
          ENNReal.ofReal (partialSups (fun k ω' ↦ |M' k ω'|) N ω ^ 2) ∂μ := by
  let U : Ω → ℝ := partialSups (fun k ω' ↦ |M' k ω'|) N
  let V : Ω → ℝ := fun ω ↦ Real.sqrt (quadraticVariation M' N ω)
  let A : ℕ → Set Ω := fun k ↦
    {ω | t < Real.sqrt (quadraticVariation M' k ω) ∧
      partialSups (fun j ω' ↦ |M' j ω'|) k ω ≤ δ * t}
  let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
    | 0 => 0
    | k + 1 => if k < N then (A k).indicator 1 ω else 0
  let Y := MeasureTheory.martingaleTransform H M'
  have hU_sm : StronglyMeasurable U := (stronglyMeasurable_partialSups_fn_local (fun k ↦
    continuous_abs.comp_stronglyMeasurable (hM'.stronglyAdapted k)) N).mono (ℱ.le N)
  have hV_sm : StronglyMeasurable V := Real.continuous_sqrt.comp_stronglyMeasurable
    ((hM'.stronglyAdapted.quadraticVariation N).mono (ℱ.le N))
  have hH_sm : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)) := fun k ↦ by
    dsimp only [H]; split_ifs
    · have hA_eq : A k = {ω | t < Real.sqrt (quadraticVariation M' k ω)} ∩
          {ω | partialSups (fun j ω' ↦ |M' j ω'|) k ω ≤ δ * t} := rfl
      rw [hA_eq]
      refine stronglyMeasurable_const.indicator (MeasurableSet.inter ?_ ?_)
      · exact measurableSet_lt measurable_const (Real.continuous_sqrt.comp_stronglyMeasurable
          (hM'.stronglyAdapted.quadraticVariation k)).measurable
      · exact measurableSet_le (stronglyMeasurable_partialSups_fn_local (fun j ↦
          continuous_abs.comp_stronglyMeasurable (hM'.stronglyAdapted j)) k).measurable
          measurable_const
    · exact stronglyMeasurable_const
  have hH_bdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1 := fun k ↦ .of_forall fun ω ↦ by
    dsimp only [H]; split_ifs <;> [by_cases h : ω ∈ A k <;> simp [h]; simp]
  have hY_mg : Martingale Y ℱ μ := hM'.martingaleTransform_of_bdd (R := fun _ ↦ 1) hH_sm hH_bdd
  have hY0 : ∀ ω, Y 0 ω = 0 := fun ω ↦ martingaleTransform_zero H M' ω
  have hM'_L2 : ∀ n ≤ N, MemLp (M' n) 2 μ := fun n hn ↦
    hU_L2.mono' ((hM'.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact le_partialSups_of_le (fun k ω' ↦ |M' k ω'|) hn ω)
  have hY_L2 : ∀ n, MemLp (Y n) 2 μ := fun n ↦ by
    have hbd : ∀ ω, |Y n ω| ≤ ∑ k ∈ Finset.range (min n N), (|M' (k + 1) ω| + |M' k ω|) :=
      fun ω ↦ by
      change |MeasureTheory.martingaleTransform H M' n ω| ≤ _
      rw [MeasureTheory.martingaleTransform_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k ↦ k < N)]
      have hflt : (Finset.range n).filter (fun k ↦ k < N) = Finset.range (min n N) := by
        ext k; simp [lt_min_iff]
      have hzero : ∑ k ∈ (Finset.range n).filter (fun k ↦ ¬ k < N),
          |H (k + 1) ω • (M' (k + 1) ω - M' k ω)| = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [H, (Finset.mem_filter.mp hk).2]
      rw [hflt, hzero, add_zero]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkN : k < N := (Finset.mem_range.mp hk).trans_le (min_le_right _ _)
      dsimp only [H]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hkN h, smul_eq_mul, abs_mul]
      have hH1 : |(A k).indicator (1 : Ω → ℝ) ω| ≤ 1 := by
        by_cases h : ω ∈ A k <;> simp [h]
      exact (mul_le_of_le_one_left (abs_nonneg _) hH1).trans (abs_sub _ _)
    have hsum_L2 : MemLp (fun ω ↦ ∑ k ∈ Finset.range (min n N),
        (|M' (k + 1) ω| + |M' k ω|)) 2 μ := by
      refine memLp_finsetSum (f := fun k ω ↦ |M' (k + 1) ω| + |M' k ω|) _ fun k hk ↦ ?_
      have h1 := (hM'_L2 (k + 1) (Nat.succ_le_of_lt ((Finset.mem_range.mp hk).trans_le
        (min_le_right _ _)))).norm.add
        (hM'_L2 k ((Finset.mem_range.mp hk).trans_le (min_le_right _ _)).le).norm
      simpa only [Pi.add_def, Real.norm_eq_abs] using h1
    exact hsum_L2.mono' ((hY_mg.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbd ω)
  have hY_pt : ∀ ω, Y N ω ^ 2 ≤
      {ω' | t < V ω'}.indicator (fun ω' ↦ 2 * U ω' ^ 2 + 2 * δ ^ 2 * t ^ 2) ω := fun ω ↦ by
    let K := (Finset.range N).filter (fun k ↦ ω ∈ A k)
    have hY_sum : Y N ω = ∑ k ∈ K, (M' (k + 1) ω - M' k ω) := by
      change MeasureTheory.martingaleTransform H M' N ω = _
      rw [MeasureTheory.martingaleTransform_def,
        ← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k ↦ ω ∈ A k)]
      have hzero : ∑ k ∈ (Finset.range N).filter (fun k ↦ ¬ ω ∈ A k),
          H (k + 1) ω • (M' (k + 1) ω - M' k ω) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' := Finset.mem_filter.mp hk
          simp [H, Finset.mem_range.mp hk'.1, hk'.2]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_filter.mp hk
        simp [H, Finset.mem_range.mp hk'.1, hk'.2]
    by_cases hK : K.Nonempty
    · set m := K.min' hK
      set L := K.max' hK
      have hm_mem : m ∈ K := Finset.min'_mem K hK
      have hL_mem : L ∈ K := Finset.max'_mem K hK
      have hm_A : ω ∈ A m := (Finset.mem_filter.mp hm_mem).2
      have hL_A : ω ∈ A L := (Finset.mem_filter.mp hL_mem).2
      have hL_lt : L < N := Finset.mem_range.mp (Finset.mem_filter.mp hL_mem).1
      have hm_le_L : m ≤ L := Finset.min'_le K L hL_mem
      have hK_Ico : K = Finset.Ico m (L + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
          Nat.lt_succ_iff, K]
        refine ⟨fun hj ↦ ⟨Finset.min'_le K j (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hj.1, hj.2⟩),
          Finset.le_max' K j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, hj.2⟩)⟩,
          fun ⟨hmj, hjL⟩ ↦ ?_⟩
        refine ⟨hjL.trans_lt hL_lt, ?_⟩
        have hqv_mono : quadraticVariation M' m ω ≤ quadraticVariation M' j ω := by
          rw [quadraticVariation_def, quadraticVariation_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmj)
            fun _ _ _ ↦ sq_nonneg _
        have hsup_mono : partialSups (fun i ω' ↦ |M' i ω'|) j ω ≤
            partialSups (fun i ω' ↦ |M' i ω'|) L ω :=
          partialSups_monotone (fun i ω' ↦ |M' i ω'|) hjL ω
        exact ⟨hm_A.1.trans_le (Real.sqrt_le_sqrt hqv_mono), hsup_mono.trans hL_A.2⟩
      have hV_gt : t < V ω := hm_A.1.trans_le (Real.sqrt_le_sqrt (by
        rw [quadraticVariation_def, quadraticVariation_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (hm_le_L.trans hL_lt.le)) fun _ _ _ ↦ sq_nonneg _))
      have hYN_eq : Y N ω = M' (L + 1) ω - M' m ω := by
        have hsub : ∑ k ∈ Finset.range (L + 1 - m), (M' (m + k + 1) ω - M' (m + k) ω) =
            ∑ k ∈ Finset.range (L + 1 - m), (M' (m + (k + 1)) ω - M' (m + k) ω) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [add_assoc]
        rw [hY_sum, hK_Ico, Finset.sum_Ico_eq_sum_range, hsub,
          Finset.sum_range_sub (fun j ↦ M' (m + j) ω) (L + 1 - m)]
        congr 1; congr 1; omega
      have hMm : |M' m ω| ≤ δ * t :=
        (le_partialSups_of_le (fun j ω' ↦ |M' j ω'|) le_rfl ω).trans hm_A.2
      have hML : |M' (L + 1) ω| ≤ U ω :=
        le_partialSups_of_le (fun j ω' ↦ |M' j ω'|) (Nat.succ_le_of_lt hL_lt) ω
      have hY_abs : |Y N ω| ≤ U ω + δ * t := by
        rw [hYN_eq]; exact (abs_sub _ _).trans (add_le_add hML hMm)
      rw [Set.indicator_of_mem hV_gt, ← sq_abs (Y N ω)]
      have hsq : |Y N ω| ^ 2 ≤ (U ω + δ * t) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hY_abs 2
      have h2sq : (U ω + δ * t) ^ 2 ≤ 2 * U ω ^ 2 + 2 * δ ^ 2 * t ^ 2 := by
        nlinarith [sq_nonneg (U ω - δ * t)]
      exact hsq.trans h2sq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hK, Finset.sum_empty] at hY_sum
      rw [hY_sum, zero_pow two_ne_zero]
      by_cases hV : t < V ω
      · rw [Set.indicator_of_mem hV]; positivity
      · rw [Set.indicator_of_notMem hV]
  have hsub : {ω | 2 * t < V ω} ⊆
      {ω | δ * t < U ω} ∪ {ω | t ^ 2 < quadraticVariation Y N ω} := fun ω hω ↦ by
    by_cases hU : δ * t < U ω
    · exact Or.inl hU
    · right; have hUle : U ω ≤ δ * t := not_lt.mp hU
      let S := (Finset.Iic N).filter (fun k ↦ t < Real.sqrt (quadraticVariation M' k ω))
      have hS_ne : S.Nonempty := ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl,
        by linarith [show t < V ω by linarith [mem_ofPred_eq ▸ hω]]⟩⟩
      set m := S.min' hS_ne
      have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
      have hm_le : m ≤ N := Finset.mem_Iic.mp (Finset.mem_filter.mp hm_mem).1
      have hm_gt : t < Real.sqrt (quadraticVariation M' m ω) := (Finset.mem_filter.mp hm_mem).2
      have hm_pos : 0 < m := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0
        rw [h0, quadraticVariation_zero, Real.sqrt_zero] at hm_gt; linarith
      have hm1_le : Real.sqrt (quadraticVariation M' (m - 1) ω) ≤ t := by
        by_contra! hgt
        have hm1_mem : m - 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr ((Nat.sub_le m 1).trans hm_le), hgt⟩
        have := Finset.min'_le S (m - 1) hm1_mem; omega
      have hqv_m1 : quadraticVariation M' (m - 1) ω ≤ t ^ 2 := by
        rw [← Real.sqrt_sq ht.le] at hm1_le; exact (Real.sqrt_le_sqrt_iff (sq_nonneg t)).mp hm1_le
      have hdm : |M' m ω - M' (m - 1) ω| ≤ 2 * (δ * t) := by
        have h1 : |M' m ω| ≤ U ω := le_partialSups_of_le (fun j ω' ↦ |M' j ω'|) hm_le ω
        have h2 : |M' (m - 1) ω| ≤ U ω :=
          le_partialSups_of_le (fun j ω' ↦ |M' j ω'|) ((Nat.sub_le m 1).trans hm_le) ω
        exact (abs_sub _ _).trans (by linarith)
      have hqv_m : quadraticVariation M' m ω ≤ 2 * t ^ 2 := by
        have hsucc : quadraticVariation M' m ω =
            quadraticVariation M' (m - 1) ω + ‖M' m ω - M' (m - 1) ω‖ ^ 2 := by
          have hm1_add : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
          conv_lhs => rw [← hm1_add, quadraticVariation_def, Finset.sum_range_succ,
            ← quadraticVariation_def]
          rw [hm1_add]
        have hdm2 : ‖M' m ω - M' (m - 1) ω‖ ^ 2 ≤ t ^ 2 := by
          rw [Real.norm_eq_abs]
          have h4d : (2 * (δ * t)) ^ 2 ≤ t ^ 2 := by
            have : 4 * δ ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg t]
          exact (pow_le_pow_left₀ (abs_nonneg _) hdm 2).trans h4d
        linarith
      have hqv_N : 4 * t ^ 2 < quadraticVariation M' N ω := by
        have hlt2 : 2 * t < Real.sqrt (quadraticVariation M' N ω) := hω
        have h1 := pow_lt_pow_left₀ hlt2 (by positivity) two_ne_zero
        rw [Real.sq_sqrt (quadraticVariation_nonneg M' N ω)] at h1
        linarith
      have hIco : Finset.Ico m N ⊆ (Finset.range N).filter (fun k ↦ ω ∈ A k) := fun k hk ↦ by
        have hmk := (Finset.mem_Ico.mp hk).1
        have hkN := (Finset.mem_Ico.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, ?_, ?_⟩
        · exact hm_gt.trans_le (Real.sqrt_le_sqrt (by
            rw [quadraticVariation_def, quadraticVariation_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk)
              fun _ _ _ ↦ sq_nonneg _))
        · exact (partialSups_monotone (fun j ω' ↦ |M' j ω'|) hkN.le ω).trans hUle
      have hqv_Y : 2 * t ^ 2 < quadraticVariation Y N ω := by
        have hIco_eq : ∑ k ∈ Finset.Ico m N, ‖M' (k + 1) ω - M' k ω‖ ^ 2 =
            quadraticVariation M' N ω - quadraticVariation M' m ω := by
          rw [quadraticVariation_def, quadraticVariation_def,
            ← Finset.sum_range_add_sum_Ico (fun k ↦ ‖M' (k + 1) ω - M' k ω‖ ^ 2) hm_le]
          ring
        have hsum_le : ∑ k ∈ Finset.Ico m N, ‖M' (k + 1) ω - M' k ω‖ ^ 2 ≤
            quadraticVariation Y N ω := by
          rw [quadraticVariation_def]
          calc ∑ k ∈ Finset.Ico m N, ‖M' (k + 1) ω - M' k ω‖ ^ 2
              = ∑ k ∈ Finset.Ico m N, ‖Y (k + 1) ω - Y k ω‖ ^ 2 :=
                Finset.sum_congr rfl fun k hk ↦ by
                  have hkA := (Finset.mem_filter.mp (hIco hk)).2
                  have hkN := (Finset.mem_Ico.mp hk).2
                  rw [martingaleTransform_sub_prev]; simp [H, hkN, hkA]
            _ ≤ ∑ k ∈ Finset.range N, ‖Y (k + 1) ω - Y k ω‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
                  fun _ _ _ ↦ sq_nonneg _
        linarith
      exact mem_ofPred_eq ▸ (by linarith [sq_pos_of_pos ht] : t ^ 2 < quadraticVariation Y N ω)
  have hpyth := hY_mg.integral_norm_sq_eq_add_quadraticVariation hY_L2 N
  simp only [hY0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, zero_add, Real.norm_eq_abs, sq_abs] at hpyth
  have hY2_int : Integrable (fun ω ↦ Y N ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (hY_L2 N).integrable_sq
  have hqvY_int : Integrable (quadraticVariation Y N) μ := by
    have hbd : ∀ ω, quadraticVariation Y N ω ≤
        ∑ k ∈ Finset.range N, (‖Y (k + 1) ω‖ + ‖Y k ω‖) ^ 2 := fun ω ↦ by
      rw [quadraticVariation_def]
      exact Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    have hsum_int : Integrable (fun ω ↦
        ∑ k ∈ Finset.range N, (‖Y (k + 1) ω‖ + ‖Y k ω‖) ^ 2) μ := by
      rw [show (fun ω ↦ ∑ k ∈ Finset.range N, (‖Y (k + 1) ω‖ + ‖Y k ω‖) ^ 2) =
        ∑ k ∈ Finset.range N, fun ω ↦ (‖Y (k + 1) ω‖ + ‖Y k ω‖) ^ 2 by ext ω; simp]
      exact integrable_finsetSum' _ fun k _ ↦
        ((hY_L2 (k + 1)).norm.add (hY_L2 k).norm).integrable_sq
    exact hsum_int.mono' (((hY_mg.stronglyAdapted.quadraticVariation N).mono
      (ℱ.le N)).aestronglyMeasurable) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (quadraticVariation_nonneg Y N ω)]; exact hbd ω)
  have hmk : ENNReal.ofReal (t ^ 2) * μ {ω | t ^ 2 < quadraticVariation Y N ω} ≤
      ENNReal.ofReal (∫ ω, Y N ω ^ 2 ∂μ) := by
    rw [hpyth, ofReal_integral_eq_lintegral_ofReal hqvY_int
      (.of_forall fun ω ↦ quadraticVariation_nonneg Y N ω), ← setLIntegral_const]
    exact (setLIntegral_mono' (measurableSet_lt measurable_const
      ((hY_mg.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).measurable)
      fun ω hω ↦ ENNReal.ofReal_le_ofReal (le_of_lt hω)).trans (setLIntegral_le_lintegral _ _)
  have hRHS_int : ENNReal.ofReal (∫ ω, Y N ω ^ 2 ∂μ) ≤
      ENNReal.ofReal (2 * δ ^ 2 * t ^ 2) * μ {ω | t < V ω} +
        2 * ∫⁻ ω in {ω | t < V ω}, ENNReal.ofReal (U ω ^ 2) ∂μ := by
    have hV_mset : MeasurableSet {ω | t < V ω} := measurableSet_lt measurable_const hV_sm.measurable
    rw [ofReal_integral_eq_lintegral_ofReal hY2_int (.of_forall fun _ ↦ sq_nonneg _)]
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hY_pt ω)).trans ?_
    have heq_ind : (fun ω ↦ ENNReal.ofReal ({ω' | t < V ω'}.indicator
          (fun ω' ↦ 2 * U ω' ^ 2 + 2 * δ ^ 2 * t ^ 2) ω)) =
        {ω' | t < V ω'}.indicator (fun ω' ↦
          ENNReal.ofReal (2 * δ ^ 2 * t ^ 2) + 2 * ENNReal.ofReal (U ω' ^ 2)) := by
      ext ω; by_cases h : t < V ω
      · have h' : ω ∈ {ω' | t < V ω'} := h
        rw [Set.indicator_of_mem h', Set.indicator_of_mem h',
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          show ENNReal.ofReal 2 = 2 by norm_num, add_comm]
      · simp [h]
    rw [heq_ind, lintegral_indicator hV_mset, lintegral_add_left measurable_const,
      setLIntegral_const, lintegral_const_mul _ (hU_sm.measurable.pow_const 2).ennreal_ofReal]
  have hcheb : μ {ω | t ^ 2 < quadraticVariation Y N ω} ≤
      ENNReal.ofReal (2 * δ ^ 2) * μ {ω | t < V ω} +
        ENNReal.ofReal (2 / t ^ 2) * ∫⁻ ω in {ω | t < V ω}, ENNReal.ofReal (U ω ^ 2) ∂μ := by
    have hmul := mul_le_mul_right (hmk.trans hRHS_int) (ENNReal.ofReal (t ^ 2)⁻¹)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg t)),
      inv_mul_cancel₀ (sq_pos_of_pos ht).ne', ENNReal.ofReal_one, one_mul, mul_add,
      ← mul_assoc, mul_comm (ENNReal.ofReal (t ^ 2)⁻¹) (ENNReal.ofReal (2 * δ ^ 2 * t ^ 2)),
      ← ENNReal.ofReal_mul (by positivity),
      show (2 * δ ^ 2 * t ^ 2) * (t ^ 2)⁻¹ = 2 * δ ^ 2 by field_simp [ht.ne'],
      mul_left_comm (ENNReal.ofReal (t ^ 2)⁻¹) 2,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← mul_assoc (ENNReal.ofReal 2), ← ENNReal.ofReal_mul zero_le_two, ← div_eq_mul_inv] at hmul
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [add_assoc]; gcongr))

private lemma bdg_lower_gt_two [IsFiniteMeasure μ] {M' : ℕ → Ω → ℝ}
    (hM' : Martingale M' ℱ μ) (N : ℕ) {p : ℝ} (hp : 2 < p)
    (hU_Lp : MemLp (partialSups (fun k ω ↦ |M' k ω|) N) (ENNReal.ofReal p) μ) :
    ∫ ω, Real.sqrt (quadraticVariation M' N ω) ^ p ∂μ ≤
      discreteLowerBdgConst p ^ p *
        ∫ ω, partialSups (fun k ω' ↦ |M' k ω'|) N ω ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := sub_pos.mpr hp
  let U : Ω → ℝ := partialSups (fun k ω' ↦ |M' k ω'|) N
  let V : Ω → ℝ := fun ω ↦ Real.sqrt (quadraticVariation M' N ω)
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦
    (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M' k ω'|) (Nat.zero_le N) ω)
  have hV_nn : ∀ ω, 0 ≤ V ω := fun _ ↦ Real.sqrt_nonneg _
  have hU_sm : StronglyMeasurable U := (stronglyMeasurable_partialSups_fn_local (fun k ↦
    continuous_abs.comp_stronglyMeasurable (hM'.stronglyAdapted k)) N).mono (ℱ.le N)
  have hV_sm : StronglyMeasurable V := Real.continuous_sqrt.comp_stronglyMeasurable
    ((hM'.stronglyAdapted.quadraticVariation N).mono (ℱ.le N))
  have hU_L2 : MemLp U 2 μ := hU_Lp.mono_exponent (by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp.le)
  have hV_le_U : ∀ ω, V ω ≤ (2 * Real.sqrt N) * U ω := sqrt_qv_le_mul_partialSups M' N
  have hV_Lp : MemLp V (ENNReal.ofReal p) μ :=
    (hU_Lp.const_mul (2 * Real.sqrt N)).mono' hV_sm.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hV_nn ω)]; exact hV_le_U ω)
  have hU_int : Integrable (fun ω ↦ U ω ^ p) μ := by
    have h1 := (integrable_norm_rpow_iff hU_sm.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr hU_Lp
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hU_nn ω)])
  have hV_int : Integrable (fun ω ↦ V ω ^ p) μ := by
    have h1 := (integrable_norm_rpow_iff hV_sm.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr hV_Lp
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hV_nn ω)])
  set δ : ℝ := (1 / 2) * (2 : ℝ) ^ (-((p + 1) / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ (-((p + 1) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    dsimp only [δ]; linarith
  set LU := ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ
  set LV := ∫⁻ ω, ENNReal.ofReal (V ω ^ p) ∂μ
  set L3 := ∫⁻ ω, ENNReal.ofReal (U ω ^ 2 * V ω ^ (p - 2)) ∂μ
  have hT3 : ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
      (ENNReal.ofReal (2 / t ^ 2) * ∫⁻ ω in {ω | t < V ω}, ENNReal.ofReal (U ω ^ 2) ∂μ) *
        ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal (2 * p / (p - 2)) * L3 := by
    have hswap : (∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (2 / t ^ 2) *
          ∫⁻ ω in {ω | t < V ω}, ENNReal.ofReal (U ω ^ 2) ∂μ) *
          ENNReal.ofReal (t ^ (p - 1))) =
        ∫⁻ ω, ENNReal.ofReal (U ω ^ 2) *
          (∫⁻ t in Ioi (0 : ℝ), {t' : ℝ | t' < V ω}.indicator
            (fun t' ↦ ENNReal.ofReal (2 * t' ^ (p - 3))) t) ∂μ := by
      have hind : ∀ t : ℝ, 0 < t →
          (ENNReal.ofReal (2 / t ^ 2) * ∫⁻ ω in {ω | t < V ω}, ENNReal.ofReal (U ω ^ 2) ∂μ) *
            ENNReal.ofReal (t ^ (p - 1)) =
          ∫⁻ ω, {t' : ℝ | t' < V ω}.indicator
            (fun t' ↦ ENNReal.ofReal (2 * t' ^ (p - 3))) t * ENNReal.ofReal (U ω ^ 2) ∂μ :=
        fun t ht ↦ by
        have hpow : (2 / t ^ 2) * t ^ (p - 1) = 2 * t ^ (p - 3) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le, mul_assoc,
            ← Real.rpow_add ht]; ring_nf
        rw [mul_comm (ENNReal.ofReal (2 / t ^ 2)), mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), hpow, mul_comm,
          ← lintegral_indicator (measurableSet_lt measurable_const hV_sm.measurable),
          ← lintegral_const_mul _ ((hU_sm.measurable.pow_const 2).ennreal_ofReal.indicator
            (measurableSet_lt measurable_const hV_sm.measurable))]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : t < V ω <;> simp [hω]
      rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hind t (mem_Ioi.mp ht)]
      have hmeas_prod : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦
          {t' : ℝ | t' < V ω}.indicator (fun t' ↦ ENNReal.ofReal (2 * t' ^ (p - 3))) t *
            ENNReal.ofReal (U ω ^ 2)) := by
        have hset : MeasurableSet {q : ℝ × Ω | q.1 < V q.2} :=
          measurableSet_lt measurable_fst (hV_sm.measurable.comp measurable_snd)
        have hfn : (Function.uncurry fun (t : ℝ) (ω : Ω) ↦
            {t' : ℝ | t' < V ω}.indicator (fun t' ↦ ENNReal.ofReal (2 * t' ^ (p - 3))) t *
              ENNReal.ofReal (U ω ^ 2)) =
            fun q : ℝ × Ω ↦ {q' : ℝ × Ω | q'.1 < V q'.2}.indicator
              (fun q' ↦ ENNReal.ofReal (2 * q'.1 ^ (p - 3))) q *
              ENNReal.ofReal (U q.2 ^ 2) := by
          ext ⟨t, ω⟩; simp [Set.indicator]
        rw [hfn]
        exact (((measurable_fst.pow_const _).const_mul _).ennreal_ofReal.indicator hset).mul
          ((hU_sm.measurable.comp measurable_snd).pow_const 2).ennreal_ofReal
      rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
      refine lintegral_congr fun ω ↦ ?_
      have hmeas_t : Measurable (fun t : ℝ ↦ {t' : ℝ | t' < V ω}.indicator
          (fun t' ↦ ENNReal.ofReal (2 * t' ^ (p - 3))) t) :=
        (((measurable_id : Measurable (fun t : ℝ ↦ t)).pow_const _).const_mul
          _).ennreal_ofReal.indicator (measurableSet_lt measurable_id measurable_const)
      rw [← lintegral_const_mul'' _ hmeas_t.aemeasurable]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
    rw [hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    have hinner : ∫⁻ t in Ioi (0 : ℝ), {t' : ℝ | t' < V ω}.indicator
          (fun t' ↦ ENNReal.ofReal (2 * t' ^ (p - 3))) t =
        ENNReal.ofReal (2 / (p - 2) * V ω ^ (p - 2)) := by
      rcases eq_or_lt_of_le (hV_nn ω) with hv0 | hv_pos
      · rw [← hv0, show (∫⁻ t in Ioi (0 : ℝ), {t' : ℝ | t' < 0}.indicator
              (fun t' ↦ ENNReal.ofReal (2 * t' ^ (p - 3))) t) = 0 from by
            rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)
              fun t ht ↦ by simp [not_lt.mpr (mem_Ioi.mp ht).le], lintegral_zero],
          Real.zero_rpow hpm2.ne', mul_zero, ENNReal.ofReal_zero]
      · rw [show (∫⁻ t in Ioi (0 : ℝ), {t' : ℝ | t' < V ω}.indicator
              (fun t' ↦ ENNReal.ofReal (2 * t' ^ (p - 3))) t) =
            ∫⁻ t in Ioc (0 : ℝ) (V ω), ENNReal.ofReal (2 * t ^ (p - 3)) from by
            rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioo,
              ← lintegral_indicator measurableSet_Ioi]
            exact lintegral_congr fun t ↦ by
              by_cases ht0 : 0 < t <;> by_cases htV : t < V ω <;> simp [ht0, htV],
          ← ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 3)).const_mul _).1
            (by filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
                exact mul_nonneg zero_le_two (Real.rpow_nonneg ht.1.le _)),
          ← intervalIntegral.integral_of_le hv_pos.le, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : -1 < p - 3)), show p - 3 + 1 = p - 2 by ring,
          Real.zero_rpow hpm2.ne', sub_zero]
        congr 1; ring
    rw [hinner, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hp0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hm1 : AEMeasurable (fun t : ℝ ↦ μ {ω | δ * t < U ω} * ENNReal.ofReal (t ^ (p - 1)))
      (volume.restrict (Ioi 0)) :=
    ((Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦
        (mul_le_mul_of_nonneg_left hst hδ_pos.le).trans_lt h).mul
      (measurable_id.pow_const _).ennreal_ofReal).aemeasurable
  have hm2 : AEMeasurable (fun t : ℝ ↦
      (ENNReal.ofReal (2 * δ ^ 2) * μ {ω | t < V ω}) * ENNReal.ofReal (t ^ (p - 1)))
      (volume.restrict (Ioi 0)) :=
    ((measurable_const.mul (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦
        hst.trans_lt h)).mul (measurable_id.pow_const _).ennreal_ofReal).aemeasurable
  have hlint : ENNReal.ofReal ((1 / 2) ^ p) * LV ≤ ENNReal.ofReal ((1 / δ) ^ p) * LU +
      ENNReal.ofReal (2 * δ ^ 2) * LV + ENNReal.ofReal (2 * p / (p - 2)) * L3 := by
    rw [← lintegral_meas_lt_mul_scale two_pos hp0 hV_nn hV_sm.measurable,
      ← lintegral_meas_lt_mul_scale hδ_pos hp0 hU_nn hU_sm.measurable, ← hT3]
    have hT2 : ENNReal.ofReal (2 * δ ^ 2) * LV = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal (2 * δ ^ 2) * μ {ω | t < V ω}) * ENNReal.ofReal (t ^ (p - 1)) := by
      dsimp only [LV]
      rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall hV_nn)
          hV_sm.measurable.aemeasurable hp0, ← mul_assoc, mul_comm (ENNReal.ofReal (2 * δ ^ 2)),
        mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 2 with t; ring
    have hm12 : AEMeasurable (fun t : ℝ ↦ μ {ω | δ * t < U ω} * ENNReal.ofReal (t ^ (p - 1)) +
        (ENNReal.ofReal (2 * δ ^ 2) * μ {ω | t < V ω}) * ENNReal.ofReal (t ^ (p - 1)))
        (volume.restrict (Ioi 0)) := hm1.add hm2
    rw [hT2, ← mul_add, ← mul_add]; gcongr
    rw [← lintegral_add_left' hm1, ← lintegral_add_left' hm12]
    exact setLIntegral_mono' measurableSet_Ioi fun t ht ↦ by
      have := bdg_lower_gt_two_tail hM' N hU_L2 (mem_Ioi.mp ht) hδ_pos hδ_half
      rw [← add_mul, ← add_mul]; gcongr
  set C3 : ℝ := 2 ^ (p + 1) * (p / (p - 2))
  have hC3_pos : 0 < C3 := by positivity
  have hmul2p : LV ≤ ENNReal.ofReal ((4 * (2 : ℝ) ^ ((p + 1) / 2)) ^ p) * LU +
      ENNReal.ofReal (1 / 4) * LV + ENNReal.ofReal C3 * L3 := by
    have hstep := mul_le_mul_right hlint (ENNReal.ofReal ((2 : ℝ) ^ p))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.one_rpow, ENNReal.ofReal_one, one_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at hstep
    have h2d2 : (2 : ℝ) ^ p * (2 * δ ^ 2) = 1 / 4 := by
      dsimp only [δ]
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-((p + 1) / 2))) 2,
        ← Real.rpow_mul zero_le_two, show -((p + 1) / 2) * (2 : ℕ) = -(p + 1) by norm_num,
        Real.rpow_neg zero_le_two, Real.rpow_add two_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos two_pos p).ne']; ring
    have h2d1 : (2 : ℝ) ^ p * (1 / δ) ^ p = (4 * (2 : ℝ) ^ ((p + 1) / 2)) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1
      dsimp only [δ]; rw [Real.rpow_neg zero_le_two]; field_simp; ring
    have h2c : (2 : ℝ) ^ p * (2 * p / (p - 2)) = C3 := by
      dsimp only [C3]; rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    rwa [h2d2, h2d1, h2c] at hstep
  have hterm3 : ENNReal.ofReal C3 * L3 ≤
      ENNReal.ofReal (C3 ^ (p / 2) * (2 : ℝ) ^ (p - 2)) * LU + ENNReal.ofReal (1 / 4) * LV := by
    have hmU : AEMeasurable (fun ω ↦ ENNReal.ofReal (C3 ^ (p / 2) * (2 : ℝ) ^ (p - 2)) *
        ENNReal.ofReal (U ω ^ p)) μ :=
      (measurable_const.mul (hU_sm.measurable.pow_const p).ennreal_ofReal).aemeasurable
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hmU]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul hC3_pos.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.rpow_nonneg (hU_nn ω) p))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (hV_nn ω) p))]
    exact ENNReal.ofReal_le_ofReal
      (young_sq_rpow_sub_two_local hp hC3_pos (hV_nn ω) (hU_nn ω))
  have hfin : LV ≤ ENNReal.ofReal ((4 * (2 : ℝ) ^ ((p + 1) / 2)) ^ p) * LU +
      ENNReal.ofReal (1 / 4) * LV +
      (ENNReal.ofReal (C3 ^ (p / 2) * (2 : ℝ) ^ (p - 2)) * LU + ENNReal.ofReal (1 / 4) * LV) :=
    hmul2p.trans (by gcongr)
  set IU : ℝ := ∫ ω, U ω ^ p ∂μ
  set IV : ℝ := ∫ ω, V ω ^ p ∂μ
  have hIU_nn : 0 ≤ IU := integral_nonneg fun ω ↦ Real.rpow_nonneg (hU_nn ω) p
  have hIV_nn : 0 ≤ IV := integral_nonneg fun ω ↦ Real.rpow_nonneg (hV_nn ω) p
  have hLU : LU = ENNReal.ofReal IU :=
    (ofReal_integral_eq_lintegral_ofReal hU_int
      (.of_forall fun ω ↦ Real.rpow_nonneg (hU_nn ω) p)).symm
  have hLV : LV = ENNReal.ofReal IV :=
    (ofReal_integral_eq_lintegral_ofReal hV_int
      (.of_forall fun ω ↦ Real.rpow_nonneg (hV_nn ω) p)).symm
  rw [hLU, hLV, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hfin
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
  have hconst_pow : discreteLowerBdgConst p ^ p =
      2 * ((4 * (2 : ℝ) ^ ((p + 1) / 2)) ^ p + C3 ^ (p / 2) * (2 : ℝ) ^ (p - 2)) := by
    rw [discreteLowerBdgConst_def,
      ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr (by linarith : 1 ≤ p) h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hp.le h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hp.ne' h).elim), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [hconst_pow]; change IV ≤ _; linarith

/-- **Lower discrete Burkholder–Davis–Gundy inequality** ($1 \le p < \infty$):
for every martingale `M` with `M 0 =ᵐ[μ] 0`,
$\|S(M)\|_p \le c_p^{\mathrm{low}}\, \|M^*\|_p$. -/
theorem Martingale.eMartingaleHardySNorm_le_eMartingaleHardyMaxNorm [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 1 ≤ p) :
    eMartingaleHardySNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (discreteLowerBdgConst p) *
        eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rcases lt_trichotomy p 2 with hlt | rfl | hgt
  · let h := davisMaxDecompBig M ℱ μ
    let g := davisMaxDecompPred M ℱ μ
    have hh_mg : Martingale h ℱ μ := martingale_davisMaxDecompBig hM
    have hg_mg : Martingale g ℱ μ := martingale_davisMaxDecompPred hM
    have hadd : martingaleQuadVar M ≤ᵐ[μ] martingaleQuadVar h + martingaleQuadVar g :=
      hM0.mono fun ω _ ↦ by
        rw [Pi.add_apply, martingaleQuadVar_def, martingaleQuadVar_def, martingaleQuadVar_def]
        refine iSup_le fun n ↦ (le_trans ?_ (add_le_add
          (martingaleQuadVarUpTo_le_martingaleQuadVar h n ω)
          (martingaleQuadVarUpTo_le_martingaleQuadVar g n ω)))
        have hsum_eq : ∀ k, M k ω - M 0 ω = h k ω + g k ω := fun k ↦
          (davisMaxDecompBig_add_davisMaxDecompPred M ℱ μ k ω).symm
        have hM'_S : martingaleQuadVarUpTo M n ω =
            martingaleQuadVarUpTo (fun k ω' ↦ h k ω' + g k ω') n ω := by
          rw [martingaleQuadVarUpTo_def, martingaleQuadVarUpTo_def, quadraticVariation_def,
            quadraticVariation_def]
          congr 2; exact Finset.sum_congr rfl fun k _ ↦ by
            have hk1 := hsum_eq (k + 1); have hk0 := hsum_eq k
            rw [show (h (k + 1) ω + g (k + 1) ω) - (h k ω + g k ω) =
              M (k + 1) ω - M k ω by linarith]
        rw [hM'_S]
        exact martingaleQuadVarUpTo_add_le h g n ω
    have hS_tri : eMartingaleHardySNorm M (ENNReal.ofReal p) μ ≤
        eMartingaleHardySNorm h (ENNReal.ofReal p) μ +
          eMartingaleHardySNorm g (ENNReal.ofReal p) μ := by
      have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
      rw [eMartingaleHardySNorm_def, eMartingaleHardySNorm_def, eMartingaleHardySNorm_def]
      calc eLpNorm (martingaleQuadVar M) (ENNReal.ofReal p) μ
          ≤ eLpNorm (martingaleQuadVar h + martingaleQuadVar g) (ENNReal.ofReal p) μ :=
            eLpNorm_mono_eNorm_ae hM.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar
              (hadd.mono fun ω hω ↦ by rwa [eNorm_eq_self, eNorm_eq_self])
        _ ≤ eLpNorm (martingaleQuadVar h) (ENNReal.ofReal p) μ +
              eLpNorm (martingaleQuadVar g) (ENNReal.ofReal p) μ := eLpNorm_add_le hp_one
    have hh_le : eMartingaleHardySNorm h (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (4 + 4 * p) * eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ :=
      (eMartingaleHardySNorm_le_eMartingaleGarsiaNorm hh_mg.stronglyAdapted _).trans
        (hM.eMartingaleGarsiaNorm_davisMaxDecompBig_le hp)
    have hg_le : eMartingaleHardySNorm g (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal ((1 + 2 / (2 - p)) ^ (1 / p)) *
          (ENNReal.ofReal (13 + 4 * p) * eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ) := by
      have hg0 : g 0 =ᵐ[μ] 0 := .of_forall fun ω ↦ davisMaxDecompPred_zero M ℱ μ ω
      have h1 := hg_mg.eMartingaleHardySNorm_le_eMartingaleHardyPNorm_of_le_two hg0 hp0 hlt.le
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at h1
      have hpow : ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p) =
          ENNReal.ofReal ((1 + 2 / (2 - p)) ^ (1 / p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by have : 0 < 2 - p := sub_pos.mpr hlt; positivity)
          (one_div_nonneg.mpr hp0.le)]
      rw [hpow] at h1
      exact h1.trans (by have := hM.eMartingaleHardyPNorm_davisMaxDecompPred_le hp; gcongr)
    refine hS_tri.trans ((add_le_add hh_le hg_le).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
      ← ENNReal.ofReal_add (by positivity) (by positivity), discreteLowerBdgConst_def,
      ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hp h).elim),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
  · rw [discreteLowerBdgConst_two, ENNReal.ofReal_one, one_mul]
    rcases eq_top_or_lt_top (eMartingaleHardyMaxNorm M (ENNReal.ofReal 2) μ) with htop | hlt_top
    · rw [htop]; exact le_top
    have hMstar_sq : ∫⁻ ω, martingaleMaximal M ω ^ (2 : ℝ) ∂μ < ⊤ := by
      have h1 := ENNReal.rpow_lt_top_of_nonneg zero_le_two hlt_top.ne
      rw [eMartingaleHardyMaxNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
        ENNReal.ofReal_ne_top hM.stronglyAdapted.aestronglyMeasurable_martingaleMaximal,
        ENNReal.toReal_ofReal zero_le_two] at h1
      simp_rw [eNorm_eq_self] at h1
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at h1
    have hS_sup : ∫⁻ ω, martingaleQuadVar M ω ^ (2 : ℝ) ∂μ =
        ⨆ N : ℕ, ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ (2 : ℝ) ∂μ :=
      lintegral_iSup_rpow_eq
        (fun N ↦ (hM.stronglyAdapted.measurable_martingaleQuadVarUpTo N).mono (ℱ.le N) le_rfl)
        (monotone_martingaleQuadVarUpTo M) (martingaleQuadVar_def M) two_pos
    have hN_le : ∀ N : ℕ, ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ (2 : ℝ) ∂μ ≤
        ∫⁻ ω, martingaleMaximal M ω ^ (2 : ℝ) ∂μ := fun N ↦ by
      have hM_L2 : ∀ n, MemLp (M n) 2 μ := fun n ↦ by
        refine (memLp_two_iff_integrable_sq
          ((hM.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable).mpr ?_
        refine ⟨(((hM.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable.pow 2), ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        simp_rw [eNorm_pow, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
        exact (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
          (le_martingaleMaximal M n ω) zero_le_two).trans_lt hMstar_sq
      have hpyth := hM.integral_norm_sq_eq_add_quadraticVariation hM_L2 N
      have hM0_sq : ∫ ω, ‖M 0 ω‖ ^ 2 ∂μ = 0 :=
        integral_eq_zero_of_ae (hM0.mono fun ω hω ↦ by simp [hω])
      rw [hM0_sq, zero_add] at hpyth
      have hqv_int : Integrable (quadraticVariation M N) μ := by
        have hbd : ∀ ω, quadraticVariation M N ω ≤
            ∑ k ∈ Finset.range N, (‖M (k + 1) ω‖ + ‖M k ω‖) ^ 2 := fun ω ↦ by
          rw [quadraticVariation_def]
          exact Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        have hsum_int : Integrable (fun ω ↦
            ∑ k ∈ Finset.range N, (‖M (k + 1) ω‖ + ‖M k ω‖) ^ 2) μ := by
          rw [show (fun ω ↦ ∑ k ∈ Finset.range N, (‖M (k + 1) ω‖ + ‖M k ω‖) ^ 2) =
            ∑ k ∈ Finset.range N, fun ω ↦ (‖M (k + 1) ω‖ + ‖M k ω‖) ^ 2 by ext ω; simp]
          exact integrable_finsetSum' _ fun k _ ↦ ((hM_L2 (k + 1)).norm.add
            (hM_L2 k).norm).integrable_sq
        exact hsum_int.mono' (((hM.stronglyAdapted.quadraticVariation N).mono
          (ℱ.le N)).aestronglyMeasurable) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (quadraticVariation_nonneg M N ω)]; exact hbd ω)
      rw [show ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ (2 : ℝ) ∂μ =
          ENNReal.ofReal (∫ ω, quadraticVariation M N ω ∂μ) from by
        rw [ofReal_integral_eq_lintegral_ofReal hqv_int
          (.of_forall fun ω ↦ quadraticVariation_nonneg M N ω)]
        exact lintegral_congr fun ω ↦ martingaleQuadVarUpTo_sq M N ω, ← hpyth,
        ofReal_integral_eq_lintegral_ofReal (hM_L2 N).norm.integrable_sq
          (.of_forall fun ω ↦ sq_nonneg _)]
      have heq : ∫⁻ ω, ENNReal.ofReal (‖M N ω‖ ^ 2) ∂μ =
          ∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂μ := lintegral_congr fun ω ↦ by
        rw [ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, ← Real.eNorm_eq_ofReal_abs,
          ← ENNReal.rpow_natCast, Nat.cast_ofNat]
      rw [heq]
      exact lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (le_martingaleMaximal M N ω) zero_le_two
    rw [eMartingaleHardySNorm_def, eMartingaleHardyMaxNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hM.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hM.stronglyAdapted.aestronglyMeasurable_martingaleMaximal,
      ENNReal.toReal_ofReal zero_le_two]
    simp only [eNorm_eq_self]; rw [hS_sup]
    exact ENNReal.rpow_le_rpow (iSup_le hN_le) (by norm_num)
  · rcases eq_top_or_lt_top (eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ) with htop | hlt_top
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (discreteLowerBdgConst_pos p)).ne']
      exact le_top
    have hMstar_p : ∫⁻ ω, martingaleMaximal M ω ^ p ∂μ < ⊤ := by
      have h1 := ENNReal.rpow_lt_top_of_nonneg hp0.le hlt_top.ne
      rw [eMartingaleHardyMaxNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
        ENNReal.ofReal_ne_top hM.stronglyAdapted.aestronglyMeasurable_martingaleMaximal,
        ENNReal.toReal_ofReal hp0.le] at h1
      simp_rw [eNorm_eq_self] at h1
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
    have hS_sup : ∫⁻ ω, martingaleQuadVar M ω ^ p ∂μ =
        ⨆ N : ℕ, ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ p ∂μ :=
      lintegral_iSup_rpow_eq
        (fun N ↦ (hM.stronglyAdapted.measurable_martingaleQuadVarUpTo N).mono (ℱ.le N) le_rfl)
        (monotone_martingaleQuadVarUpTo M) (martingaleQuadVar_def M) hp0
    have hN_le : ∀ N : ℕ, ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ p ∂μ ≤
        ENNReal.ofReal (discreteLowerBdgConst p ^ p) *
          ∫⁻ ω, martingaleMaximal M ω ^ p ∂μ := fun N ↦ by
      let H0 : ℕ → Ω → ℝ := fun n _ ↦ match n with
        | 0 => 0
        | k + 1 => if k < N then 1 else 0
      let M' := MeasureTheory.martingaleTransform H0 (fun n ω ↦ M n ω - M 0 ω)
      have hH0_sm : ∀ k, StronglyMeasurable[ℱ k] (H0 (k + 1)) := fun k ↦ by
        dsimp only [H0]; split_ifs <;> exact stronglyMeasurable_const
      have hH0_bdd : ∀ k, ∀ᵐ ω ∂μ, |H0 (k + 1) ω| ≤ 1 := fun k ↦ .of_forall fun ω ↦ by
        dsimp only [H0]; split_ifs <;> norm_num
      have hM'_mg : Martingale M' ℱ μ :=
        (martingale_sub_zero_local hM).martingaleTransform_of_bdd (R := fun _ ↦ 1) hH0_sm hH0_bdd
      have hM'_eq : ∀ n ω, M' n ω = M (min n N) ω - M 0 ω := fun n ω ↦ by
        change MeasureTheory.martingaleTransform H0 (fun j ω' ↦ M j ω' - M 0 ω') n ω = _
        rw [MeasureTheory.martingaleTransform_def,
          ← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k ↦ k < N)]
        have hflt : (Finset.range n).filter (fun k ↦ k < N) = Finset.range (min n N) := by
          ext k; simp [lt_min_iff]
        have hzero : ∑ k ∈ (Finset.range n).filter (fun k ↦ ¬ k < N),
            H0 (k + 1) ω • ((M (k + 1) ω - M 0 ω) - (M k ω - M 0 ω)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [H0, (Finset.mem_filter.mp hk).2]
        have hsum : ∑ k ∈ Finset.range (min n N),
              H0 (k + 1) ω • ((M (k + 1) ω - M 0 ω) - (M k ω - M 0 ω)) =
            ∑ k ∈ Finset.range (min n N), ((M (k + 1) ω - M 0 ω) - (M k ω - M 0 ω)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkN : k < N := (Finset.mem_range.mp hk).trans_le (min_le_right _ _)
            simp [H0, hkN]
        rw [hflt, hzero, add_zero, hsum, Finset.sum_range_sub (fun j ↦ M j ω - M 0 ω) (min n N)]
        simp
      let U : Ω → ℝ := partialSups (fun k ω ↦ |M' k ω|) N
      have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦
        (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M' k ω'|) (Nat.zero_le N) ω)
      have hU_sm : StronglyMeasurable U := (stronglyMeasurable_partialSups_fn_local (fun k ↦
        continuous_abs.comp_stronglyMeasurable (hM'_mg.stronglyAdapted k)) N).mono (ℱ.le N)
      have hU_le_max : (fun ω ↦ ENNReal.ofReal (U ω)) ≤ᵐ[μ] martingaleMaximal M :=
        hM0.mono fun ω hω0 ↦ by
          have h0 : M 0 ω = 0 := hω0
          dsimp only [U]
          rw [← martingaleMaximalUpTo_eq_ofReal_partialSups, martingaleMaximalUpTo_def]
          refine iSup₂_le fun k hk ↦ ?_
          rw [hM'_eq k ω, h0, sub_zero, min_eq_left hk]
          exact le_martingaleMaximal M k ω
      have hU_Lp : MemLp U (ENNReal.ofReal p) μ := by
        refine (integrable_norm_rpow_iff hU_sm.aestronglyMeasurable hp_ne0
          ENNReal.ofReal_ne_top).mp ⟨(hU_sm.measurable.norm.pow_const _).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, ENNReal.toReal_ofReal hp0.le]
        exact (lintegral_mono_ae (hU_le_max.mono fun ω hω ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            Real.norm_of_nonneg (hU_nn ω), ← ENNReal.ofReal_rpow_of_nonneg (hU_nn ω) hp0.le]
          exact ENNReal.rpow_le_rpow hω hp0.le)).trans_lt hMstar_p
      have hbdg := bdg_lower_gt_two hM'_mg N hgt hU_Lp
      have hqv_eq : ∀ ω, quadraticVariation M' N ω = quadraticVariation M N ω := fun ω ↦ by
        rw [quadraticVariation_def, quadraticVariation_def]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hk1 : k + 1 ≤ N := Finset.mem_range.mp hk
          rw [hM'_eq (k + 1) ω, hM'_eq k ω, min_eq_left hk1,
            min_eq_left (Nat.le_of_lt (Finset.mem_range.mp hk)), sub_sub_sub_cancel_right]
      have hV_int : Integrable (fun ω ↦ Real.sqrt (quadraticVariation M' N ω) ^ p) μ := by
        have hV_Lp := (hU_Lp.const_mul (2 * Real.sqrt N)).mono'
          (Real.continuous_sqrt.comp_stronglyMeasurable
            ((hM'_mg.stronglyAdapted.quadraticVariation N).mono (ℱ.le N))).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact sqrt_qv_le_mul_partialSups M' N ω)
        have h1 := (integrable_norm_rpow_iff hV_Lp.aestronglyMeasurable hp_ne0
          ENNReal.ofReal_ne_top).mpr hV_Lp
        rw [ENNReal.toReal_ofReal hp0.le] at h1
        exact h1.congr (.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)])
      have hU_int : Integrable (fun ω ↦ U ω ^ p) μ := by
        have h1 := (integrable_norm_rpow_iff hU_sm.aestronglyMeasurable hp_ne0
          ENNReal.ofReal_ne_top).mpr hU_Lp
        rw [ENNReal.toReal_ofReal hp0.le] at h1
        exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hU_nn ω)])
      calc ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ p ∂μ
          = ENNReal.ofReal (∫ ω, Real.sqrt (quadraticVariation M' N ω) ^ p ∂μ) := by
            rw [ofReal_integral_eq_lintegral_ofReal hV_int
              (.of_forall fun ω ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) p)]
            exact lintegral_congr fun ω ↦ by
              rw [martingaleQuadVarUpTo_def, ← hqv_eq ω,
                ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp0.le]
        _ ≤ ENNReal.ofReal (discreteLowerBdgConst p ^ p * ∫ ω, U ω ^ p ∂μ) :=
            ENNReal.ofReal_le_ofReal hbdg
        _ = ENNReal.ofReal (discreteLowerBdgConst p ^ p) * ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (discreteLowerBdgConst_pos p).le _),
              ofReal_integral_eq_lintegral_ofReal hU_int
                (.of_forall fun ω ↦ Real.rpow_nonneg (hU_nn ω) p)]
        _ ≤ ENNReal.ofReal (discreteLowerBdgConst p ^ p) * ∫⁻ ω, martingaleMaximal M ω ^ p ∂μ := by
            refine mul_le_mul_right (lintegral_mono_ae (hU_le_max.mono fun ω hω ↦ ?_)) _
            rw [← ENNReal.ofReal_rpow_of_nonneg (hU_nn ω) hp0.le]
            exact ENNReal.rpow_le_rpow hω hp0.le
    rw [eMartingaleHardySNorm_def, eMartingaleHardyMaxNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hM.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hM.stronglyAdapted.aestronglyMeasurable_martingaleMaximal,
      ENNReal.toReal_ofReal hp0.le]
    simp only [eNorm_eq_self]; rw [hS_sup]
    refine (ENNReal.rpow_le_rpow (iSup_le hN_le) (one_div_nonneg.mpr hp0.le)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (discreteLowerBdgConst_pos p).le _)
        (one_div_nonneg.mpr hp0.le),
      ← Real.rpow_mul (discreteLowerBdgConst_pos p).le, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- General initial-value discrete lower BDG inequality ($1 \le p < \infty$):
$\|S(M)\|_p \le 2\, c_p^{\mathrm{low}}\, \|M^*\|_p$. -/
theorem Martingale.eMartingaleHardySNorm_le_two_mul_eMartingaleHardyMaxNorm [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 ≤ p) :
    eMartingaleHardySNorm M (ENNReal.ofReal p) μ ≤
      2 * ENNReal.ofReal (discreteLowerBdgConst p) *
        eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ := by
  let M' : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
  have hM'_S : martingaleQuadVar M = martingaleQuadVar M' := funext fun ω ↦ by
    simp [martingaleQuadVar_def, martingaleQuadVarUpTo_def, quadraticVariation_def, M',
      sub_sub_sub_cancel_right]
  have hM'_max : eMartingaleHardyMaxNorm M' (ENNReal.ofReal p) μ ≤
      2 * eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ := by
    rw [eMartingaleHardyMaxNorm_def, eMartingaleHardyMaxNorm_def,
      ← eLpNorm_const_mul_ennreal hM.stronglyAdapted.aestronglyMeasurable_martingaleMaximal]
    refine eLpNorm_mono_eNorm
      (martingale_sub_zero_local hM).stronglyAdapted.aestronglyMeasurable_martingaleMaximal
      fun ω ↦ ?_
    rw [eNorm_eq_self, eNorm_eq_self]
    refine iSup_le fun n ↦ (eNorm_sub_le).trans ?_
    rw [two_mul]; exact add_le_add (le_martingaleMaximal M n ω) (le_martingaleMaximal M 0 ω)
  have h1 := (martingale_sub_zero_local hM).eMartingaleHardySNorm_le_eMartingaleHardyMaxNorm
    (.of_forall fun ω ↦ by simp) hp
  rw [eMartingaleHardySNorm_def, ← hM'_S, ← eMartingaleHardySNorm_def] at h1
  refine h1.trans ((mul_le_mul_right hM'_max _).trans_eq ?_)
  ring

/-- Lower $H_p^s$ maximal bound ($2 \le p < \infty$): for every martingale `M` with
`M 0 =ᵐ[μ] 0`, $\|s(M)\|_p \le (p / 2)^{1/2}\, c_p^{\mathrm{low}}\, \|M^*\|_p$. -/
theorem Martingale.eMartingaleHardysNorm_le_eMartingaleHardyMaxNorm [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 2 ≤ p) :
    eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal (p / 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal (discreteLowerBdgConst p) *
        eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ := by
  have h1 := eMartingaleHardysNorm_le_eMartingaleHardySNorm_of_two_le hM.stronglyAdapted hp (μ := μ)
  have h2 := hM.eMartingaleHardySNorm_le_eMartingaleHardyMaxNorm hM0 (by linarith)
  refine (h1.trans (by gcongr)).trans_eq (mul_assoc _ _ _).symm

/-- **Full-range predictable embedding $\mathcal{Q}_p \hookrightarrow H_p^*$** ($0 < p < \infty$):
for every martingale `M` with `M 0 =ᵐ[μ] 0`,
$\|M^*\|_p \lesssim_p \|M\|_{\mathcal{Q}_p}$. -/
theorem Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardyQNorm [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ≤
      (if p < 2 then ENNReal.ofReal (1 + 8 / (2 - p)) ^ (1 / p)
        else ENNReal.ofReal (discreteBdgConst p) ^ (1 / p)) *
        eMartingaleHardyQNorm M ℱ μ (ENNReal.ofReal p) := by
  split_ifs with hlt
  · have h1 := hM.eMartingaleHardyMaxNorm_le_eMartingaleHardyQNorm_of_le_two hM0 hp0 hlt.le
    simpa only [hlt, ite_true] using h1
  · have hp1 : 1 ≤ p := by linarith [not_lt.mp hlt]
    have h1 := hM.eMartingaleHardyMaxNorm_le_eMartingaleHardySNorm hM0 hp1
    have hQ := eMartingaleHardySNorm_le_eMartingaleHardyQNorm hM.stronglyAdapted
      (ENNReal.ofReal p) (μ := μ)
    exact h1.trans (by gcongr)

/-- **Full-range predictable embedding $\mathcal{Q}_p \hookrightarrow H_p^s$** ($0 < p < \infty$):
for every martingale `M`,
$\|s(M)\|_p \lesssim_p \|M\|_{\mathcal{Q}_p}$. -/
theorem Martingale.eMartingaleHardysNorm_le_eMartingaleHardyQNorm [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) ≤
      (if p < 2 then ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p)
        else ENNReal.ofReal (p / 2) ^ (1 / 2 : ℝ)) *
        eMartingaleHardyQNorm M ℱ μ (ENNReal.ofReal p) := by
  split_ifs with hlt
  · have h1 := hM.eMartingaleHardysNorm_le_eMartingaleHardyQNorm_of_le_two hp0 hlt.le
    simpa only [hlt, ite_true] using h1
  · have hp2 : 2 ≤ p := not_lt.mp hlt
    have h1 :=
      eMartingaleHardysNorm_le_eMartingaleHardySNorm_of_two_le hM.stronglyAdapted hp2 (μ := μ)
    have hQ := eMartingaleHardySNorm_le_eMartingaleHardyQNorm hM.stronglyAdapted
      (ENNReal.ofReal p) (μ := μ)
    exact h1.trans (by gcongr)

/-- **Full-range predictable embedding $\mathcal{P}_p \hookrightarrow H_p^S$** ($0 < p < \infty$):
for every martingale `M` with `M 0 =ᵐ[μ] 0`,
$\|S(M)\|_p \lesssim_p \|M\|_{\mathcal{P}_p}$. -/
theorem Martingale.eMartingaleHardySNorm_le_eMartingaleHardyPNorm [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardySNorm M (ENNReal.ofReal p) μ ≤
      (if p < 2 then ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p)
        else ENNReal.ofReal (discreteLowerBdgConst p)) *
        eMartingaleHardyPNorm M ℱ μ (ENNReal.ofReal p) := by
  split_ifs with hlt
  · have h1 := hM.eMartingaleHardySNorm_le_eMartingaleHardyPNorm_of_le_two hM0 hp0 hlt.le
    simpa only [hlt, ite_true] using h1
  · have hp1 : 1 ≤ p := by linarith [not_lt.mp hlt]
    have h1 := hM.eMartingaleHardySNorm_le_eMartingaleHardyMaxNorm hM0 hp1
    have hP := eMartingaleHardyMaxNorm_le_eMartingaleHardyPNorm hM.stronglyAdapted hM0
      (ENNReal.ofReal p) (μ := μ)
    exact h1.trans (by gcongr)

/-- **Full-range predictable embedding $\mathcal{P}_p \hookrightarrow H_p^s$** ($0 < p < \infty$):
for every martingale `M` with `M 0 =ᵐ[μ] 0`,
$\|s(M)\|_p \lesssim_p \|M\|_{\mathcal{P}_p}$. -/
theorem Martingale.eMartingaleHardysNorm_le_eMartingaleHardyPNorm [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp0 : 0 < p) :
    eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) ≤
      (if p < 2 then ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p)
        else ENNReal.ofReal (p / 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal (discreteLowerBdgConst p)) *
        eMartingaleHardyPNorm M ℱ μ (ENNReal.ofReal p) := by
  split_ifs with hlt
  · have h1 := hM.eMartingaleHardysNorm_le_eMartingaleHardyPNorm_of_le_two hM0 hp0 hlt.le
    simpa only [hlt, ite_true] using h1
  · have hp2 : 2 ≤ p := not_lt.mp hlt
    have h1 := hM.eMartingaleHardysNorm_le_eMartingaleHardyMaxNorm hM0 hp2
    have hP := eMartingaleHardyMaxNorm_le_eMartingaleHardyPNorm hM.stronglyAdapted hM0
      (ENNReal.ofReal p) (μ := μ)
    exact h1.trans (by gcongr)

end LowerBDG

end MeasureTheory
