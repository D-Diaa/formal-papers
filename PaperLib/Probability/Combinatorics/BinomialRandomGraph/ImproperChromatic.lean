module

public import PaperLib.Combinatorics.SimpleGraph.GlobalImproperColoring
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Concentration.BernoulliRate

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DenseChromatic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeConcentration
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.ImproperTilt
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.ImproperWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Cast

/-!
# Kang–McDiarmid Improper Chromatic-Number Asymptotics for Dense Binomial Random Graphs

Proves the Kang–McDiarmid theorem
(`PaperLib.SimpleGraph.kangMcDiarmid_binomialRandom_improperChromaticNumber_aux`) establishing
asymptotic concentration of `(G.improperChromaticNumber (t n)).toNat` around
`n / (ProbabilityTheory.kappaRoot p τ * log n)` under `G(Fin n, p)` for fixed `p ∈ (0, 1)`,
`τ ≥ 0`, and `t n / log n → τ`.

## References
- R. J. Kang and C. McDiarmid, Combin. Probab. Comput. **19**(1) (2010), 87–98, Theorem 2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

namespace PaperLib.SimpleGraph

/-! ### 1. Elementary Asymptotic, Measure, and Binomial Helpers -/

section Helpers

private lemma log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)

private lemma k_mul_two_pow_le_exp_two_mul (k' : ℕ) :
    (k' : ℝ) * (2 : ℝ) ^ k' ≤ Real.exp (2 * (k' : ℝ)) := by
  have h1 : (k' : ℝ) ≤ Real.exp (k' : ℝ) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h2 : (2 : ℝ) ^ k' ≤ Real.exp (k' : ℝ) := by
    rw [← Real.exp_log zero_lt_two, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (Nat.cast_nonneg k') log_two_le_one)
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

private lemma measureReal_biUnion_finset_le_prob {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  rw [measureReal_def]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
    (measure_biUnion_finset_le s f)).trans_eq ?_
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

private lemma probReal_eq_one_sub_compl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {E : Set α} (hE : MeasurableSet E) :
    μ.real E = 1 - μ.real Eᶜ := by
  have hsum : μ.real E + μ.real Eᶜ = 1 := by
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top μ E) (measure_ne_top μ Eᶜ),
      measure_add_measure_compl hE, measure_univ, ENNReal.toReal_one]
  linarith

private lemma toNat_improperChromaticNumber_le_chromaticNumber {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) (t : ℕ) :
    (G.improperChromaticNumber t).toNat ≤ G.chromaticNumber.toNat := by
  have hg := G.globalImproperColorable_toNat_globalImproperChromaticNumber (le_refl (0 : ℝ))
  rw [_root_.SimpleGraph.globalImproperChromaticNumber_zero_eq_chromaticNumber,
    _root_.SimpleGraph.globalImproperColorable_zero_iff_colorable] at hg
  obtain ⟨C⟩ := hg
  refine _root_.SimpleGraph.toNat_improperChromaticNumber_le_iff.mpr
    ⟨C, (_root_.SimpleGraph.isImproperColoring_def G t C).mpr fun v ↦ ⟨Set.toFinite _, ?_⟩⟩
  have hemp : G.monoNeighborSet C v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hw ↦
      C.valid (_root_.SimpleGraph.mem_monoNeighborSet_iff.mp hw).1
        (_root_.SimpleGraph.mem_monoNeighborSet_iff.mp hw).2.symm
  simp [hemp]

private lemma continuousAt_bernoulliKL_of_mem_Ioo {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousAt (bernoulliKL p) x := by
  have hcomp : ContinuousOn (fun y : ℝ ↦ (p, y)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hcont : ContinuousOn (bernoulliKL p) (Set.Icc (0 : ℝ) 1) :=
    ProbabilityTheory.continuousOn_bernoulliKL.comp hcomp fun _ hy ↦ ⟨⟨hp0, hp1⟩, hy⟩
  exact hcont.continuousAt (Icc_mem_nhds hx0 hx1)

private lemma pow_div_factorial_le_exp_aux {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ m / (m.factorial : ℝ) ≤ Real.exp x := by
  calc x ^ m / (m.factorial : ℝ)
      ≤ ∑ k ∈ Finset.range (m + 1), x ^ k / (k.factorial : ℝ) :=
        Finset.single_le_sum (f := fun k : ℕ ↦ x ^ k / (k.factorial : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    _ ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx (m + 1)

private lemma div_pow_le_choose_aux {m k : ℕ} (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (m.choose k : ℝ) := by
  induction k generalizing m with
  | zero => simp
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hm1 : 1 ≤ m := by omega
      have hjm : j ≤ m - 1 := by omega
      have hih := ih hjm
      have hstep_nat : (j + 1) * m.choose (j + 1) = m * (m - 1).choose j := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hm_sub : m' + 1 - 1 = m' := by omega
        rw [hm_sub]
        refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j) ?_
        have hsucc_df : ∀ a b : ℕ, (a + 1).descFactorial (b + 1) =
            (a + 1) * a.descFactorial b := by
          intro a b
          induction b with
          | zero => simp
          | succ b ihb =>
            rw [Nat.descFactorial_succ, ihb, Nat.descFactorial_succ,
              show a + 1 - (b + 1) = a - b by omega]
            ring
        calc j.factorial * ((j + 1) * (m' + 1).choose (j + 1))
            = (j + 1).factorial * (m' + 1).choose (j + 1) := by rw [Nat.factorial_succ]; ring
          _ = (m' + 1).descFactorial (j + 1) := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
          _ = (m' + 1) * m'.descFactorial j := hsucc_df m' j
          _ = (m' + 1) * (j.factorial * m'.choose j) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
          _ = j.factorial * ((m' + 1) * m'.choose j) := by ring
      have hstep_r : ((j + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) =
          (m : ℝ) * ((m - 1).choose j : ℝ) := by exact_mod_cast hstep_nat
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      have hfrac : (m : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (j : ℝ) := by
        rw [div_le_div_iff₀ hj1_pos hj_pos, Nat.cast_sub hm1, Nat.cast_one]
        have hmr : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        push_cast at hmr ⊢
        linarith
      rw [pow_succ']
      calc ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) * ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ j
          ≤ ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) * (((m - 1 : ℕ) : ℝ) / (j : ℝ)) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfrac j) (by positivity)
        _ ≤ ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) * ((m - 1).choose j : ℝ) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (m.choose (j + 1) : ℝ) := by
            rw [div_mul_eq_mul_div, ← hstep_r, mul_div_cancel_left₀ _ hj1_pos.ne']

/-! ### 2. Upper Bound on `improperChromaticNumber` for `τ = 0` and `τ > 0` -/

private lemma tendsto_improperChromaticNumber_upper_zero (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (t : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦
        (G(Fin n, p)).real
          {G : _root_.SimpleGraph (Fin n) |
            ((G.improperChromaticNumber (t n)).toNat : ℝ) ≤
              (1 + ε) * ((n : ℝ) /
                (ProbabilityTheory.kappaRoot (p : ℝ) 0 * Real.log (n : ℝ)))})
      Filter.atTop (nhds 1) := by
  let c₀ : ℝ := (1 - (p : ℝ)) / 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith
  have hc₁ : c₀ < 1 := by dsimp [c₀]; linarith
  have hp_ub : (p : ℝ) ≤ 1 - c₀ := by dsimp [c₀]; linarith
  let ε₁ : ℝ := min (ε / 4) (1 / 4)
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁1 : ε₁ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hε₁_le : ε₁ ≤ ε / 4 := min_le_left _ _
  obtain ⟨N₁, hN₁⟩ := exists_dense_binomialRandom_chromaticNumber_upper_tail hc₀ hc₁ hε₁0 hε₁1
  let b : ℝ := -Real.log (1 - (p : ℝ))
  have hb_pos : 0 < b := neg_pos.mpr (Real.log_neg (sub_pos.mpr hp1) (by linarith))
  have hκ0 : ProbabilityTheory.kappaRoot (p : ℝ) 0 = 2 / b :=
    ProbabilityTheory.kappaRoot_zero hp0 hp1
  let lp : ℝ := -Real.log (p : ℝ)
  have hlp_pos : 0 < lp := neg_pos.mpr (Real.log_neg hp0 hp1)
  have hL_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbad_zero : Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : _root_.SimpleGraph (Fin n) |
          (1 + ε) * ((n : ℝ) / (ProbabilityTheory.kappaRoot (p : ℝ) 0 * Real.log (n : ℝ))) <
            ((G.improperChromaticNumber (t n)).toNat : ℝ)})
      atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hinv_n
    filter_upwards [eventually_ge_atTop (max N₁ 4),
      hL_top.eventually_gt_atTop
        (max 2 (max (p : ℝ)⁻¹ (max (2 * lp) ((1 + ε) * lp / (3 * ε / 4)))))] with n hn hL_big
    have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    set L := Real.log (n : ℝ)
    have hL2 : 2 < L := (le_max_left _ _).trans_lt hL_big
    have hL_pos : 0 < L := by linarith
    have hL_pinv : (p : ℝ)⁻¹ < L :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL_big
    have hL_2lp : 2 * lp < L :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL_big
    have hL_eps : (1 + ε) * lp / (3 * ε / 4) < L :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL_big
    have hp_lo : L⁻¹ ^ 4 ≤ (p : ℝ) := by
      have hinv_lt : L⁻¹ < (p : ℝ) := (inv_lt_comm₀ hp0 hL_pos).mp hL_pinv
      have hinv_le1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      calc L⁻¹ ^ 4 ≤ L⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) hinv_le1 (by decide)
        _ = L⁻¹ := pow_one _
        _ ≤ (p : ℝ) := hinv_lt.le
    have hlog_np : Real.log ((n : ℝ) * (p : ℝ)) = L - lp := by
      dsimp [lp]; rw [Real.log_mul hn_pos.ne' hp0.ne']; ring
    have hlog_np_pos : 0 < Real.log ((n : ℝ) * (p : ℝ)) := by rw [hlog_np]; linarith
    have hscale_le : (1 + ε₁) * ((n : ℝ) * b / (2 * Real.log ((n : ℝ) * (p : ℝ)))) ≤
        (1 + ε) * ((n : ℝ) / (ProbabilityTheory.kappaRoot (p : ℝ) 0 * L)) := by
      rw [hκ0]
      have hrew : (n : ℝ) / (2 / b * L) = (n : ℝ) * b / (2 * L) := by
        field_simp [hb_pos.ne', hL_pos.ne']
      rw [hrew]
      have hdiv_le : (1 + ε₁) / Real.log ((n : ℝ) * (p : ℝ)) ≤ (1 + ε) / L := by
        rw [div_le_div_iff₀ hlog_np_pos hL_pos, hlog_np]
        have hm := (div_lt_iff₀ (by positivity : 0 < 3 * ε / 4)).mp hL_eps
        have hgap : (3 * ε / 4) * L ≤ (ε - ε₁) * L :=
          mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
        linarith
      calc (1 + ε₁) * ((n : ℝ) * b / (2 * Real.log ((n : ℝ) * (p : ℝ))))
          = ((n : ℝ) * b / 2) * ((1 + ε₁) / Real.log ((n : ℝ) * (p : ℝ))) := by ring
        _ ≤ ((n : ℝ) * b / 2) * ((1 + ε) / L) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (1 + ε) * ((n : ℝ) * b / (2 * L)) := by ring
    have hsub : {G : _root_.SimpleGraph (Fin n) |
        (1 + ε) * ((n : ℝ) / (ProbabilityTheory.kappaRoot (p : ℝ) 0 * L)) <
          ((G.improperChromaticNumber (t n)).toNat : ℝ)} ⊆
        {G : _root_.SimpleGraph (Fin n) |
          (1 + ε₁) * ((n : ℝ) * (-Real.log (1 - (p : ℝ))) /
            (2 * Real.log ((n : ℝ) * (p : ℝ)))) < (G.chromaticNumber.toNat : ℝ)} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      have hle_chr : ((G.improperChromaticNumber (t n)).toNat : ℝ) ≤
          (G.chromaticNumber.toNat : ℝ) := by
        exact_mod_cast toNat_improperChromaticNumber_le_chromaticNumber G (t n)
      exact hscale_le.trans_lt (hG.trans_le hle_chr)
    exact (measureReal_mono (μ := G(Fin n, p)) hsub (measure_ne_top _ _)).trans
      (hN₁ n hn_N₁ p hp_lo hp_ub)
  have hlim1 : Tendsto
      (fun n : ℕ ↦ 1 - (G(Fin n, p)).real
        {G : _root_.SimpleGraph (Fin n) |
          (1 + ε) * ((n : ℝ) / (ProbabilityTheory.kappaRoot (p : ℝ) 0 * Real.log (n : ℝ))) <
            ((G.improperChromaticNumber (t n)).toNat : ℝ)})
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hbad_zero
  refine hlim1.congr fun n ↦ ?_
  symm
  have hcompl : {G : _root_.SimpleGraph (Fin n) |
      ((G.improperChromaticNumber (t n)).toNat : ℝ) ≤
        (1 + ε) * ((n : ℝ) /
          (ProbabilityTheory.kappaRoot (p : ℝ) 0 * Real.log (n : ℝ)))}ᶜ =
      {G : _root_.SimpleGraph (Fin n) |
        (1 + ε) * ((n : ℝ) / (ProbabilityTheory.kappaRoot (p : ℝ) 0 * Real.log (n : ℝ))) <
          ((G.improperChromaticNumber (t n)).toNat : ℝ)} := by
    ext G; simp [not_le]
  rw [← hcompl]
  exact probReal_eq_one_sub_compl (G(Fin n, p)) (Set.toFinite _).measurableSet

private lemma improper_regime1_bound {n m₀ k' : ℕ} {p_min α₀ κ₁ L δ_m : ℝ}
    (hn_pos : 0 < (n : ℝ)) (hp_min_pos : 0 < p_min) (hlog_pinv_nn : 0 ≤ Real.log (p_min⁻¹))
    (hα₀_pos : 0 < α₀) (hκ₁_pos : 0 < κ₁) (hL_pos : 0 < L) (hexpL : Real.exp L = (n : ℝ))
    (hα₀_pinv : α₀ * κ₁ * Real.log (p_min⁻¹) ≤ 1 / 8)
    (hk'_le_κL : (k' : ℝ) ≤ κ₁ * L) (hm₀_lb : (n : ℝ) / (2 * L ^ 2) ≤ (m₀ : ℝ))
    (hδ_m_pos : 0 < δ_m)
    (hT4 : 64 * κ₁ ^ 7 * (Nat.factorial 14 : ℝ) * (8 / 5) ^ 14 +
      (2 * |Real.log (2 * κ₁)| + 4) / δ_m < L) :
    (k' : ℝ) * (((2 * (k' : ℝ) ^ 2 / (m₀ : ℝ)) * p_min⁻¹ ^ ⌊α₀ * (k' : ℝ)⌋₊) ^ 3) ≤
      1 / (n : ℝ) ^ 2 := by
  have hpinv_pow : p_min⁻¹ ^ ⌊α₀ * (k' : ℝ)⌋₊ ≤ Real.exp (L / 8) := by
    have hfl_le : (⌊α₀ * (k' : ℝ)⌋₊ : ℝ) ≤ α₀ * κ₁ * L := by
      have h1 : (⌊α₀ * (k' : ℝ)⌋₊ : ℝ) ≤ α₀ * (k' : ℝ) := Nat.floor_le (by positivity)
      have h2 : α₀ * (k' : ℝ) ≤ α₀ * (κ₁ * L) :=
        mul_le_mul_of_nonneg_left hk'_le_κL hα₀_pos.le
      linarith [show α₀ * (κ₁ * L) = α₀ * κ₁ * L by ring]
    rw [← Real.exp_log (inv_pos.mpr hp_min_pos), ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right hfl_le hlog_pinv_nn
    linarith [show α₀ * κ₁ * L * Real.log (p_min⁻¹) =
      L * (α₀ * κ₁ * Real.log (p_min⁻¹)) by ring,
      mul_le_mul_of_nonneg_left hα₀_pinv hL_pos.le]
  have hrat_m : 2 * (k' : ℝ) ^ 2 / (m₀ : ℝ) ≤ 4 * κ₁ ^ 2 * L ^ 4 * Real.exp (-L) := by
    calc 2 * (k' : ℝ) ^ 2 / (m₀ : ℝ)
        ≤ 2 * (κ₁ * L) ^ 2 / ((n : ℝ) / (2 * L ^ 2)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk'_le_κL 2) zero_le_two)
            (by positivity) hm₀_lb
      _ = 4 * κ₁ ^ 2 * L ^ 4 * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne', hL_pos.ne']; ring
      _ = 4 * κ₁ ^ 2 * L ^ 4 * Real.exp (-L) := by rw [Real.exp_neg, hexpL]
  let r_I := (2 * (k' : ℝ) ^ 2 / (m₀ : ℝ)) * p_min⁻¹ ^ ⌊α₀ * (k' : ℝ)⌋₊
  have hr_I_ub : r_I ≤ 4 * κ₁ ^ 2 * L ^ 4 * Real.exp (-7 * L / 8) := by
    calc r_I ≤ (4 * κ₁ ^ 2 * L ^ 4 * Real.exp (-L)) * Real.exp (L / 8) :=
          mul_le_mul hrat_m hpinv_pow (by positivity) (by positivity)
      _ = 4 * κ₁ ^ 2 * L ^ 4 * Real.exp (-7 * L / 8) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hcube_ub : (k' : ℝ) * r_I ^ 3 ≤ (64 * κ₁ ^ 7 * L ^ 13) * Real.exp (-21 * L / 8) := by
    calc (k' : ℝ) * r_I ^ 3
        ≤ (κ₁ * L) * (4 * κ₁ ^ 2 * L ^ 4 * Real.exp (-7 * L / 8)) ^ 3 :=
          mul_le_mul hk'_le_κL
            (pow_le_pow_left₀ (by dsimp [r_I]; positivity) hr_I_ub 3)
            (by dsimp [r_I]; positivity) (by positivity)
      _ = (64 * κ₁ ^ 7 * L ^ 13) * (Real.exp (-7 * L / 8)) ^ 3 := by rw [mul_pow]; ring
      _ = (64 * κ₁ ^ 7 * L ^ 13) * Real.exp (-21 * L / 8) := by
          rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hpoly_le_exp : 64 * κ₁ ^ 7 * L ^ 13 ≤ Real.exp (5 * L / 8) := by
    have h14 := pow_div_factorial_le_exp_aux (by positivity : 0 ≤ 5 * L / 8) 14
    have hL_big14 : 64 * κ₁ ^ 7 * (Nat.factorial 14 : ℝ) * (8 / 5) ^ 14 < L := by
      have : 0 ≤ (2 * |Real.log (2 * κ₁)| + 4) / δ_m := by positivity
      linarith
    have hle_t : 64 * κ₁ ^ 7 * L ^ 13 ≤ (5 * L / 8) ^ 14 / (Nat.factorial 14 : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 14))]
      have hid : (5 * L / 8) ^ 14 = L * L ^ 13 * (5 / 8) ^ 14 := by ring
      rw [hid]
      have hm := mul_le_mul_of_nonneg_right hL_big14.le
        (show 0 ≤ L ^ 13 * (5 / 8 : ℝ) ^ 14 by positivity)
      have hcan : (64 * κ₁ ^ 7 * (Nat.factorial 14 : ℝ) * (8 / 5) ^ 14) *
          (L ^ 13 * (5 / 8) ^ 14) =
          64 * κ₁ ^ 7 * L ^ 13 * (Nat.factorial 14 : ℝ) := by ring
      linarith
    exact hle_t.trans h14
  calc (k' : ℝ) * r_I ^ 3
      ≤ Real.exp (5 * L / 8) * Real.exp (-21 * L / 8) :=
        hcube_ub.trans (mul_le_mul_of_nonneg_right hpoly_le_exp (by positivity))
    _ = Real.exp (-2 * L) := by rw [← Real.exp_add]; congr 1; ring
    _ = 1 / (n : ℝ) ^ 2 := by
        have : -2 * L = -(2 * L) := by ring
        rw [this, Real.exp_neg, show (2 : ℝ) * L = (2 : ℕ) * L by norm_num,
          Real.exp_nat_mul, hexpL, one_div]

private lemma improper_regime2_bound {n k' : ℕ} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {q α₀ γ₀ η₂ κ₁ L c_gap c_actual c_R2 b_p μ_lo : ℝ}
    (hn_pos : 0 < (n : ℝ)) (hk'_pos : 0 < (k' : ℝ))
    (hq0 : 0 < q) (hα₀_pos : 0 < α₀) (hγ₀_pos : 0 < γ₀) (hγ₀_le : γ₀ ≤ 1 / 8) (hη₂_pos : 0 < η₂)
    (hq'_lt_p : q + 2 * η₂ / γ₀ < (p : ℝ))
    (hκ₁_pos : 0 < κ₁) (hL_pos : 0 < L) (hexpL : Real.exp L = (n : ℝ))
    (hk'_gt_sub1 : κ₁ * L - 1 < (k' : ℝ)) (hk'_ge_half : (κ₁ / 2) * L ≤ (k' : ℝ))
    (hc_gap_pos : 0 < c_gap) (hc_gap_lt_act : c_gap < c_actual) (hc_act_pos : 0 < c_actual)
    (hc_R2_def : c_R2 = c_gap * α₀ ^ 2 / 4) (hc_R2_pos : 0 < c_R2)
    (hkl_q_eq : (κ₁ / 2) * bernoulliKL (p : ℝ) q = 1 - c_actual)
    (hkl_shift_lb : bernoulliKL (p : ℝ) q - c_R2 / κ₁ ≤ bernoulliKL (p : ℝ) (q + 2 * η₂ / γ₀))
    (hkl_shift_ub : bernoulliKL (p : ℝ) (q + 2 * η₂ / γ₀) ≤ b_p)
    (hb_p_pos : 0 < b_p)
    (hT6 : (8 * (2 + b_p) / (c_gap * α₀ ^ 2)) + (16 / (c_gap * α₀ ^ 2 * κ₁)) < L)
    (hμ_lo_ge : Real.exp ((k' : ℝ) * L * (c_actual - c_R2 / 2)) ≤ μ_lo) :
    ∀ ℓ ∈ Finset.Icc (⌊α₀ * (k' : ℝ)⌋₊ + 1) ⌊(1 - γ₀) * (k' : ℝ)⌋₊,
      (2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ) *
        Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) *
          bernoulliKL (p : ℝ) (q + 2 * η₂ / γ₀))) ≤
      (1 / ((k' : ℝ) * (n : ℝ) ^ 2)) * μ_lo := by
  intro ℓ hℓ
  obtain ⟨hℓ_lo_nat, hℓ_hi_nat⟩ := Finset.mem_Icc.mp hℓ
  have hℓ_lo : α₀ * (k' : ℝ) ≤ (ℓ : ℝ) :=
    (Nat.lt_floor_add_one (α₀ * (k' : ℝ))).le.trans (by exact_mod_cast hℓ_lo_nat)
  have hℓ_hi : (ℓ : ℝ) ≤ (1 - γ₀) * (k' : ℝ) :=
    (show (ℓ : ℝ) ≤ (⌊(1 - γ₀) * (k' : ℝ)⌋₊ : ℝ) by exact_mod_cast hℓ_hi_nat).trans
      (Nat.floor_le (mul_nonneg (by linarith) hk'_pos.le))
  have hℓ_lt_k_r : (ℓ : ℝ) < (k' : ℝ) :=
    hℓ_hi.trans_lt (mul_lt_of_lt_one_left hk'_pos (by linarith))
  have hℓ_lt_k : ℓ < k' := Nat.cast_lt.mp hℓ_lt_k_r
  have hch_lt : ℓ.choose 2 < k'.choose 2 := by
    have h1 : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd]
    have h2 : 2 * k'.choose 2 = k' * (k' - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k').two_dvd]
    have hlt : ℓ * (ℓ - 1) < k' * (k' - 1) :=
      Nat.mul_lt_mul_of_lt_of_le hℓ_lt_k (by omega) (by omega)
    omega
  let x : ℝ := (ℓ : ℝ) / (k' : ℝ)
  have hx_lo : α₀ ≤ x := (le_div_iff₀ hk'_pos).mpr hℓ_lo
  have hx_hi : x ≤ 1 := (div_le_one hk'_pos).mpr hℓ_lt_k_r.le
  have hx_k : (ℓ : ℝ) = x * (k' : ℝ) := by dsimp [x]; rw [div_mul_cancel₀ _ hk'_pos.ne']
  have h1x2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith only [hα₀_pos, hx_lo, hx_hi]
  have hch_diff_lb : (1 - x ^ 2) * (k' : ℝ) * (κ₁ / 2) * L - (k' : ℝ) ≤
      ((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hch_lt.le, Nat.cast_choose_two, Nat.cast_choose_two, hx_k]
    have hid : (k' : ℝ) * ((k' : ℝ) - 1) / 2 - (x * (k' : ℝ)) * (x * (k' : ℝ) - 1) / 2 =
        ((1 - x ^ 2) * (k' : ℝ) ^ 2 - (1 - x) * (k' : ℝ)) / 2 := by ring
    rw [hid]
    have h1 : (1 - x) * (k' : ℝ) ≤ (k' : ℝ) :=
      mul_le_of_le_one_left hk'_pos.le (by linarith [hα₀_pos, hx_lo])
    have hk_sq_lb : (k' : ℝ) * κ₁ * L - (k' : ℝ) ≤ (k' : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hk'_gt_sub1.le hk'_pos.le
      linarith [show (k' : ℝ) * (κ₁ * L - 1) = (k' : ℝ) * κ₁ * L - (k' : ℝ) by ring, sq (k' : ℝ)]
    have hm2 := mul_le_mul_of_nonneg_left hk_sq_lb h1x2_nn
    have h2 : (1 - x ^ 2) * (k' : ℝ) ≤ (k' : ℝ) :=
      mul_le_of_le_one_left hk'_pos.le (sub_le_self 1 (sq_nonneg x))
    linarith
  set KL' := bernoulliKL (p : ℝ) (q + 2 * η₂ / γ₀)
  have hKL'_nn : 0 ≤ KL' :=
    ProbabilityTheory.bernoulliKL_nonneg hp0 hp1 (by positivity) (hq'_lt_p.le.trans hp1.le)
  have hKL'_prod_lb :
      (1 - x ^ 2) * (k' : ℝ) * L * (1 - c_actual - c_R2 / 2) - (k' : ℝ) * b_p ≤
      ((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) * KL' := by
    have hstep1 := mul_le_mul_of_nonneg_right hch_diff_lb hKL'_nn
    have hκKL_lb : 1 - c_actual - c_R2 / 2 ≤ (κ₁ / 2) * KL' := by
      have hm := mul_le_mul_of_nonneg_left hkl_shift_lb (half_pos hκ₁_pos).le
      have hcan : (κ₁ / 2) * (c_R2 / κ₁) = c_R2 / 2 := by field_simp [hκ₁_pos.ne']
      linarith [hkl_q_eq]
    have hstep2 := mul_le_mul_of_nonneg_left hκKL_lb
      (mul_nonneg (mul_nonneg h1x2_nn hk'_pos.le) hL_pos.le)
    have hstep3 : (k' : ℝ) * KL' ≤ (k' : ℝ) * b_p :=
      mul_le_mul_of_nonneg_left hkl_shift_ub hk'_pos.le
    linarith [show ((1 - x ^ 2) * (k' : ℝ) * (κ₁ / 2) * L - (k' : ℝ)) * KL' =
      ((1 - x ^ 2) * (k' : ℝ) * L) * ((κ₁ / 2) * KL') - (k' : ℝ) * KL' by ring]
  have hgoal_mul : (k' : ℝ) * (n : ℝ) ^ 2 *
      ((2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ) *
        Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) * KL'))) ≤ μ_lo := by
    have hk2_exp := k_mul_two_pow_le_exp_two_mul k'
    have hn_pow_exp : (n : ℝ) ^ 2 * (n : ℝ) ^ (k' - ℓ) =
        Real.exp (2 * L + (1 - x) * (k' : ℝ) * L) := by
      rw [← hexpL, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [Nat.cast_sub hℓ_lt_k.le, hx_k]; push_cast; ring
    refine (?_ : (k' : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ) *
        Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) * KL'))) ≤
      Real.exp ((k' : ℝ) * L * (c_actual - c_R2 / 2))).trans hμ_lo_ge
    calc (k' : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ) *
          Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) * KL')))
        = ((k' : ℝ) * (2 : ℝ) ^ k') * ((n : ℝ) ^ 2 * (n : ℝ) ^ (k' - ℓ)) *
            Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) * KL')) := by ring
      _ ≤ Real.exp (2 * (k' : ℝ)) * Real.exp (2 * L + (1 - x) * (k' : ℝ) * L) *
            Real.exp (-((1 - x ^ 2) * (k' : ℝ) * L * (1 - c_actual - c_R2 / 2) -
              (k' : ℝ) * b_p)) := by
          rw [hn_pow_exp]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hk2_exp (by positivity))
            (Real.exp_le_exp.mpr (neg_le_neg hKL'_prod_lb)) (by positivity) (by positivity)
      _ = Real.exp ((k' : ℝ) * L *
            ((1 - x) - (1 - x ^ 2) * (1 - c_actual - c_R2 / 2)) +
          (2 + b_p) * (k' : ℝ) + 2 * L) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((k' : ℝ) * L * (c_actual - c_R2 / 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have hpoly_id : ((1 - x) - (1 - x ^ 2) * (1 - c_actual - c_R2 / 2)) -
              (c_actual - c_R2 / 2) =
              -x * (1 - x) - c_actual * x ^ 2 + (2 - x ^ 2) * (c_R2 / 2) := by ring
          have hquad_ub : ((1 - x) - (1 - x ^ 2) * (1 - c_actual - c_R2 / 2)) -
              (c_actual - c_R2 / 2) ≤ -(3 / 4) * (c_gap * α₀ ^ 2) := by
            rw [hpoly_id]
            have ht1 : -x * (1 - x) ≤ 0 := by nlinarith only [hα₀_pos, hx_lo, hx_hi]
            have ht2 : c_gap * α₀ ^ 2 ≤ c_actual * x ^ 2 :=
              mul_le_mul hc_gap_lt_act.le (pow_le_pow_left₀ hα₀_pos.le hx_lo 2)
                (sq_nonneg _) hc_act_pos.le
            have ht3 : (2 - x ^ 2) * (c_R2 / 2) ≤ c_R2 := by nlinarith only [sq_nonneg x, hc_R2_pos]
            linarith [hc_R2_def]
          obtain ⟨K, hK_def⟩ : ∃ z : ℝ, z = c_gap * α₀ ^ 2 * (k' : ℝ) * L := ⟨_, rfl⟩
          have hK_pos : 0 < K := by rw [hK_def]; positivity
          have hm_quad : (k' : ℝ) * L *
              ((1 - x) - (1 - x ^ 2) * (1 - c_actual - c_R2 / 2)) -
              (k' : ℝ) * L * (c_actual - c_R2 / 2) ≤ -(3 / 4) * K := by
            have hm := mul_le_mul_of_nonneg_left hquad_ub (mul_nonneg hk'_pos.le hL_pos.le)
            rw [hK_def]
            linarith [show (k' : ℝ) * L *
                (((1 - x) - (1 - x ^ 2) * (1 - c_actual - c_R2 / 2)) - (c_actual - c_R2 / 2)) =
              (k' : ℝ) * L * ((1 - x) - (1 - x ^ 2) * (1 - c_actual - c_R2 / 2)) -
                (k' : ℝ) * L * (c_actual - c_R2 / 2) by ring,
              show (k' : ℝ) * L * (-(3 / 4) * (c_gap * α₀ ^ 2)) =
                -(3 / 4) * (c_gap * α₀ ^ 2 * (k' : ℝ) * L) by ring]
          have herr1 : (2 + b_p) * (k' : ℝ) ≤ (3 / 8) * K := by
            have h1 : 8 * (2 + b_p) / (c_gap * α₀ ^ 2) < L := by
              have : 0 ≤ 16 / (c_gap * α₀ ^ 2 * κ₁) := by positivity
              linarith
            have hm := (div_lt_iff₀ (by positivity : 0 < c_gap * α₀ ^ 2)).mp h1
            have hm2 := mul_le_mul_of_nonneg_right hm.le hk'_pos.le
            have hK_eq : L * (c_gap * α₀ ^ 2) * (k' : ℝ) = K := by rw [hK_def]; ring
            linarith [hK_pos, show 8 * (2 + b_p) * (k' : ℝ) = 8 * ((2 + b_p) * (k' : ℝ)) by ring]
          have herr2 : 2 * L ≤ (3 / 8) * K := by
            have h1 : 16 / (c_gap * α₀ ^ 2 * κ₁) < L := by
              have : 0 ≤ 8 * (2 + b_p) / (c_gap * α₀ ^ 2) := by positivity
              linarith
            have hm := (div_lt_iff₀ (by positivity : 0 < c_gap * α₀ ^ 2 * κ₁)).mp h1
            have hm2 := mul_le_mul_of_nonneg_left hk'_ge_half
              (show 0 ≤ (3 / 8) * c_gap * α₀ ^ 2 * L by positivity)
            rw [hK_def]
            nlinarith only [hm, hm2, hL_pos]
          linarith
  calc (2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ) *
        Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) * KL'))
      = (1 / ((k' : ℝ) * (n : ℝ) ^ 2)) *
          ((k' : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ) *
            Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) * KL')))) := by
        field_simp [hk'_pos.ne', hn_pos.ne']
    _ ≤ (1 / ((k' : ℝ) * (n : ℝ) ^ 2)) * μ_lo :=
        mul_le_mul_of_nonneg_left hgoal_mul (by positivity)

private lemma improper_regime3_bound {n k' : ℕ}
    {α₀ γ₀ κ₁ L c_gap c_actual c_R2 b_p μ_lo : ℝ}
    (hn_pos : 0 < (n : ℝ)) (hk'_pos : 0 < (k' : ℝ))
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 4)
    (hγ₀_pos : 0 < γ₀) (hγ₀_le_gap : γ₀ ≤ c_gap / 8)
    (hκ₁_pos : 0 < κ₁) (hL_pos : 0 < L) (hexpL : Real.exp L = (n : ℝ))
    (hk'_ge_half : (κ₁ / 2) * L ≤ (k' : ℝ))
    (hc_gap_pos : 0 < c_gap) (hc_gap_lt_act : c_gap < c_actual)
    (hc_R2_pos : 0 < c_R2) (hc_R2_le : c_R2 ≤ c_gap / 64) (hb_p_pos : 0 < b_p)
    (hT5 : 64 / (c_gap * κ₁) + 16 / (c_R2 * κ₁) < L)
    (hT6 : (8 * (2 + b_p) / (c_gap * α₀ ^ 2)) + (16 / (c_gap * α₀ ^ 2 * κ₁)) < L)
    (hμ_lo_ge : Real.exp ((k' : ℝ) * L * (c_actual - c_R2 / 2)) ≤ μ_lo) :
    (k' : ℝ) * ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊) ≤ (1 / (n : ℝ) ^ 2) * μ_lo := by
  have hk2_exp := k_mul_two_pow_le_exp_two_mul k'
  have hceil_ub : (⌈γ₀ * (k' : ℝ)⌉₊ : ℝ) ≤ γ₀ * (k' : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hn_ceil_exp : (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊ ≤ Real.exp (γ₀ * (k' : ℝ) * L + L) := by
    rw [← hexpL, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right hceil_ub hL_pos.le
    linarith
  have hgoal_mul : (n : ℝ) ^ 2 *
      ((k' : ℝ) * ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊)) ≤ μ_lo := by
    have hn2 : (n : ℝ) ^ 2 = Real.exp (2 * L) := by
      rw [← hexpL, ← Real.exp_nat_mul]; push_cast; rfl
    refine (?_ : (n : ℝ) ^ 2 * ((k' : ℝ) * ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊)) ≤
      Real.exp ((k' : ℝ) * L * (c_actual - c_R2 / 2))).trans hμ_lo_ge
    calc (n : ℝ) ^ 2 * ((k' : ℝ) * ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊))
        = (n : ℝ) ^ 2 * ((k' : ℝ) * (2 : ℝ) ^ k') * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊ := by ring
      _ ≤ Real.exp (2 * L) * Real.exp (2 * (k' : ℝ)) * Real.exp (γ₀ * (k' : ℝ) * L + L) := by
          rw [hn2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hk2_exp (by positivity))
            hn_ceil_exp (by positivity) (by positivity)
      _ = Real.exp (γ₀ * (k' : ℝ) * L + 2 * (k' : ℝ) + 3 * L) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((k' : ℝ) * L * (c_actual - c_R2 / 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have hgap_coeff : 3 * c_gap / 4 ≤ (c_actual - c_R2 / 2) - γ₀ := by
            linarith [hc_gap_lt_act, hc_R2_le, hγ₀_le_gap]
          have h1 : 64 / (c_gap * κ₁) < L := by
            have : 0 ≤ 16 / (c_R2 * κ₁) := by positivity
            linarith
          have hm1 := (div_lt_iff₀ (mul_pos hc_gap_pos hκ₁_pos)).mp h1
          have hk_big : 16 / c_gap < (k' : ℝ) := by
            rw [div_lt_iff₀ hc_gap_pos]
            have hm2 := mul_le_mul_of_nonneg_left hk'_ge_half hc_gap_pos.le
            nlinarith only [hm1, hm2]
          have hL_big_g : 16 / c_gap < L := by
            have h2 : 8 * (2 + b_p) / (c_gap * α₀ ^ 2) < L := by
              have : 0 ≤ 16 / (c_gap * α₀ ^ 2 * κ₁) := by positivity
              linarith
            have hm2 := (div_lt_iff₀ (by positivity : 0 < c_gap * α₀ ^ 2)).mp h2
            rw [div_lt_iff₀ hc_gap_pos]
            have hα_sq : α₀ ^ 2 ≤ 1 := (pow_le_pow_left₀ hα₀_pos.le hα₀_le 2).trans (by norm_num)
            have hm3 := mul_le_mul_of_nonneg_left hα_sq (mul_nonneg hL_pos.le hc_gap_pos.le)
            linarith [hb_p_pos, show (L * c_gap) * α₀ ^ 2 = L * (c_gap * α₀ ^ 2) by ring,
              show (L * c_gap) * 1 = L * c_gap by ring]
          have hm_c := mul_le_mul_of_nonneg_left hgap_coeff (mul_nonneg hk'_pos.le hL_pos.le)
          have hp1_l := (div_lt_iff₀ hc_gap_pos).mp hL_big_g
          have hp2_k := (div_lt_iff₀ hc_gap_pos).mp hk_big
          have hm_l := mul_lt_mul_of_pos_right hp1_l hk'_pos
          have hm_k := mul_lt_mul_of_pos_right hp2_k hL_pos
          linarith [hm_c, show L * c_gap * (k' : ℝ) = (k' : ℝ) * L * c_gap by ring,
            show (k' : ℝ) * c_gap * L = (k' : ℝ) * L * c_gap by ring,
            show (k' : ℝ) * L * (3 * c_gap / 4) = (3 / 4) * ((k' : ℝ) * L * c_gap) by ring,
            show (k' : ℝ) * L * ((c_actual - c_R2 / 2) - γ₀) =
              (k' : ℝ) * L * (c_actual - c_R2 / 2) - γ₀ * (k' : ℝ) * L by ring]
  calc (k' : ℝ) * ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊)
      = (1 / (n : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 * ((k' : ℝ) * ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊))) := by
        field_simp [hn_pos.ne']
    _ ≤ (1 / (n : ℝ) ^ 2) * μ_lo :=
        mul_le_mul_of_nonneg_left hgoal_mul (by positivity)

private lemma improper_deg_and_bal_tails {k' tn : ℕ}
    {L τ q η α₀ η₂ κ₁ δ κ_star ε' c_deg c_bal : ℝ}
    (hk'1 : 1 ≤ k') (hk'_ge4 : 4 ≤ k')
    (hL_pos : 0 < L) (hτ_pos : 0 < τ) (hq0 : 0 < q) (hη0 : 0 < η)
    (hα₀_pos : 0 < α₀) (hη₂_pos : 0 < η₂) (hκ₁_pos : 0 < κ₁)
    (hδ_pos : 0 < δ) (hκ_pos : 0 < κ_star) (hε'0 : 0 < ε')
    (hq_eq : q = (1 - η) * (τ / κ₁))
    (hc_deg_def : c_deg = q * (κ₁ / 2) * (η / 2) ^ 2 / 3) (hc_deg_pos : 0 < c_deg)
    (hc_bal_def : c_bal = α₀ ^ 2 * η₂ ^ 2 / (12 * q)) (hc_bal_pos : 0 < c_bal)
    (hκL_gt8 : 8 < κ₁ * L) (hk'_le_κL : (k' : ℝ) ≤ κ₁ * L)
    (hk'_gt_sub1 : κ₁ * L - 1 < (k' : ℝ)) (hk'_ge_half : (κ₁ / 2) * L ≤ (k' : ℝ))
    (ht_gt : (1 - η / 2) * τ < (tn : ℝ) / L)
    (hT2 : 8 / κ₁ + 4 / (α₀ * κ₁) + 2 / (δ * κ₁) + 2 * κ_star / ε' < L)
    (hT3 : (2 / c_deg) * (Real.log (8 * κ₁ / c_deg + 1) + 2) +
      (4 / κ₁) * (4 / c_bal + 8) < L) :
    ((1 + η / 2) * (q * ((k' - 1 : ℕ) : ℝ)) ≤ (tn : ℝ)) ∧
    ((k' : ℝ) * Real.exp (-(q * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3) ≤ 1 / 4) ∧
    ((2 : ℝ) ^ k' *
      (2 * Real.exp (-((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) * η₂ ^ 2 / (3 * q))) ≤ 1 / 4) := by
  have hdeg_mean : (1 + η / 2) * (q * ((k' - 1 : ℕ) : ℝ)) ≤ (tn : ℝ) := by
    have hk_sub : ((k' - 1 : ℕ) : ℝ) ≤ κ₁ * L := by
      rw [Nat.cast_sub hk'1, Nat.cast_one]; linarith
    have hprod_le : (1 + η / 2) * (q * ((k' - 1 : ℕ) : ℝ)) ≤ (1 - η / 2) * τ * L := by
      calc (1 + η / 2) * (q * ((k' - 1 : ℕ) : ℝ))
          ≤ (1 + η / 2) * (q * (κ₁ * L)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_sub hq0.le) (by positivity)
        _ = ((1 + η / 2) * (1 - η)) * τ * L * (κ₁ * κ₁⁻¹) := by
            rw [hq_eq]; simp only [div_eq_mul_inv]; ring
        _ = ((1 + η / 2) * (1 - η)) * τ * L := by
            rw [mul_inv_cancel₀ hκ₁_pos.ne', mul_one]
        _ ≤ (1 - η / 2) * τ * L := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ hτ_pos.le) hL_pos.le
            nlinarith only [sq_nonneg η, hη0]
    have ht_mul : (1 - η / 2) * τ * L < (tn : ℝ) := (lt_div_iff₀ hL_pos).mp ht_gt
    exact hprod_le.trans ht_mul.le
  have hdeg_tail : (k' : ℝ) *
      Real.exp (-(q * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3) ≤ 1 / 4 := by
    have hk1_lb : (κ₁ / 2) * L ≤ ((k' - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk'1, Nat.cast_one]; linarith
    have hexp_ge : c_deg * L ≤ (q * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3 := by
      rw [hc_deg_def]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1_lb hq0.le)
        (show 0 ≤ (η / 2) ^ 2 / 3 by positivity)
      linarith [show (q * ((κ₁ / 2) * L)) * ((η / 2) ^ 2 / 3) =
        q * (κ₁ / 2) * (η / 2) ^ 2 / 3 * L by ring]
    have hL_lin : L ≤ (2 / c_deg) * Real.exp ((c_deg / 2) * L) := by
      have h1 := Real.add_one_le_exp ((c_deg / 2) * L)
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / c_deg by positivity)
      have hid : (2 / c_deg) * ((c_deg / 2) * L + 1) = L + 2 / c_deg := by
        calc (2 / c_deg) * ((c_deg / 2) * L + 1)
            = (c_deg * c_deg⁻¹) * L + 2 / c_deg := by simp only [div_eq_mul_inv]; ring
          _ = L + 2 / c_deg := by rw [mul_inv_cancel₀ hc_deg_pos.ne', one_mul]
      linarith [show 0 ≤ 2 / c_deg by positivity]
    have hhalf_big : Real.log (8 * κ₁ / c_deg + 1) < (c_deg / 2) * L := by
      have h1 : (2 / c_deg) * (Real.log (8 * κ₁ / c_deg + 1) + 2) < L := by
        have : 0 ≤ (4 / κ₁) * (4 / c_bal + 8) := by positivity
        linarith
      have hm := mul_lt_mul_of_pos_left h1 (half_pos hc_deg_pos)
      have hcan : (c_deg / 2) * ((2 / c_deg) * (Real.log (8 * κ₁ / c_deg + 1) + 2)) =
          Real.log (8 * κ₁ / c_deg + 1) + 2 := by
        calc (c_deg / 2) * ((2 / c_deg) * (Real.log (8 * κ₁ / c_deg + 1) + 2))
            = (c_deg * c_deg⁻¹) * (Real.log (8 * κ₁ / c_deg + 1) + 2) := by
              simp only [div_eq_mul_inv]; ring
          _ = Real.log (8 * κ₁ / c_deg + 1) + 2 := by
              rw [mul_inv_cancel₀ hc_deg_pos.ne', one_mul]
      linarith
    calc (k' : ℝ) * Real.exp (-(q * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3)
        ≤ (κ₁ * L) * Real.exp (-(c_deg * L)) :=
          mul_le_mul hk'_le_κL
            (Real.exp_le_exp.mpr (by linarith [show -(q * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3 =
              -((q * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3) by ring]))
            (by positivity) (by positivity)
      _ ≤ (κ₁ * ((2 / c_deg) * Real.exp ((c_deg / 2) * L))) * Real.exp (-(c_deg * L)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_lin hκ₁_pos.le) (by positivity)
      _ = (2 * κ₁ / c_deg) * Real.exp (-((c_deg / 2) * L)) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add]
          have : (c_deg / 2) * L + -(c_deg * L) = -((c_deg / 2) * L) := by ring
          rw [this]; ring
      _ ≤ 1 / 4 := by
          have hexp_gt : 8 * κ₁ / c_deg + 1 < Real.exp ((c_deg / 2) * L) := by
            rw [← Real.exp_log (by positivity : 0 < 8 * κ₁ / c_deg + 1)]
            exact Real.exp_lt_exp.mpr hhalf_big
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          linarith [show 8 * κ₁ / c_deg = 4 * (2 * κ₁ / c_deg) by ring]
  have hbal_tail : (2 : ℝ) ^ k' *
      (2 * Real.exp (-((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) * η₂ ^ 2 / (3 * q))) ≤ 1 / 4 := by
    set m_α := ⌈α₀ * (k' : ℝ)⌉₊
    have hαk_gt2 : 2 < α₀ * (k' : ℝ) := by
      have h1 : 4 / (α₀ * κ₁) < L := by
        have : 0 ≤ 8 / κ₁ + 2 / (δ * κ₁) + 2 * κ_star / ε' := by positivity
        linarith
      have hm := (div_lt_iff₀ (mul_pos hα₀_pos hκ₁_pos)).mp h1
      nlinarith only [hm, hk'_ge_half, hα₀_pos]
    have hm_α_ge : α₀ * (k' : ℝ) ≤ (m_α : ℝ) := Nat.le_ceil _
    have hm_α_gt2 : 2 < (m_α : ℝ) := hαk_gt2.trans_le hm_α_ge
    have hch_ge : (α₀ ^ 2 / 4) * (k' : ℝ) ^ 2 ≤ (m_α.choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      have h1 : (m_α : ℝ) / 2 ≤ (m_α : ℝ) - 1 := by linarith
      have h2 : (m_α : ℝ) ^ 2 / 4 ≤ (m_α : ℝ) * ((m_α : ℝ) - 1) / 2 := by
        have hm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m_α)
        linarith
      have h3 : (α₀ * (k' : ℝ)) ^ 2 ≤ (m_α : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_α_ge 2
      linarith [show (α₀ * (k' : ℝ)) ^ 2 / 4 = (α₀ ^ 2 / 4) * (k' : ℝ) ^ 2 by ring]
    have h2pow_le : (2 : ℝ) ^ k' * 2 ≤ Real.exp (2 * (k' : ℝ)) := by
      have h1 : (2 : ℝ) ^ k' * 2 = Real.exp (((k' + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log zero_lt_two, pow_succ]
      rw [h1]
      refine Real.exp_le_exp.mpr ?_
      have hk1_r : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'1
      push_cast
      nlinarith only [hk1_r, log_two_le_one]
    have hk_big_bal : 4 / c_bal + 4 < (k' : ℝ) := by
      have h1 : (4 / κ₁) * (4 / c_bal + 8) < L := by
        have hlog_nn : 0 ≤ Real.log (8 * κ₁ / c_deg + 1) :=
          Real.log_nonneg (by
            linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hκ₁_pos) hc_deg_pos])
        have : 0 ≤ (2 / c_deg) * (Real.log (8 * κ₁ / c_deg + 1) + 2) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      have hm := mul_lt_mul_of_pos_left h1 (half_pos hκ₁_pos)
      have hcan : (κ₁ / 2) * ((4 / κ₁) * (4 / c_bal + 8)) = 2 * (4 / c_bal + 8) := by
        calc (κ₁ / 2) * ((4 / κ₁) * (4 / c_bal + 8))
            = (κ₁ * κ₁⁻¹) * (2 * (4 / c_bal + 8)) := by simp only [div_eq_mul_inv]; ring
          _ = 2 * (4 / c_bal + 8) := by rw [mul_inv_cancel₀ hκ₁_pos.ne', one_mul]
      have : 0 < 4 / c_bal := by positivity
      linarith
    calc (2 : ℝ) ^ k' * (2 * Real.exp (-(m_α.choose 2 : ℝ) * η₂ ^ 2 / (3 * q)))
        = ((2 : ℝ) ^ k' * 2) * Real.exp (-((m_α.choose 2 : ℝ) * (η₂ ^ 2 / (3 * q)))) := by
          rw [← mul_assoc]; congr 1; congr 1; simp only [div_eq_mul_inv]; ring
      _ ≤ Real.exp (2 * (k' : ℝ)) * Real.exp (-(c_bal * (k' : ℝ) ^ 2)) := by
          refine mul_le_mul h2pow_le (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
          have hm := mul_le_mul_of_nonneg_right hch_ge
            (show 0 ≤ η₂ ^ 2 / (3 * q) by positivity)
          rw [hc_bal_def]
          linarith [show (α₀ ^ 2 / 4) * (k' : ℝ) ^ 2 * (η₂ ^ 2 / (3 * q)) =
            (α₀ ^ 2 * η₂ ^ 2 / (12 * q)) * (k' : ℝ) ^ 2 by ring]
      _ = Real.exp ((k' : ℝ) * (2 - c_bal * (k' : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-4) := by
          refine Real.exp_le_exp.mpr ?_
          have hcb : 4 < c_bal * (k' : ℝ) := by
            have hm := mul_lt_mul_of_pos_left hk_big_bal hc_bal_pos
            have hcan : c_bal * (4 / c_bal + 4) = 4 + 4 * c_bal := by
              calc c_bal * (4 / c_bal + 4)
                  = 4 * (c_bal * c_bal⁻¹) + 4 * c_bal := by simp only [div_eq_mul_inv]; ring
                _ = 4 + 4 * c_bal := by rw [mul_inv_cancel₀ hc_bal_pos.ne', mul_one]
            linarith
          have hk_ge4_r : (4 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_ge4
          nlinarith only [hcb, hk_ge4_r]
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 4) (by norm_num)]
          linarith [Real.add_one_le_exp (4 : ℝ)]
  exact ⟨hdeg_mean, hdeg_tail, hbal_tail⟩

private lemma improper_mu_lo_ge {n m₀ k' : ℕ} (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {q η₂ κ₁ L c_gap c_actual c_R2 δ_m : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hη₂_pos : 0 < η₂)
    (htilt_nn : 0 ≤ tiltLogLip (p : ℝ) q)
    (hκ₁_pos : 0 < κ₁) (hL_pos : 0 < L) (hexpL : Real.exp L = (n : ℝ))
    (hk'_pos : 0 < (k' : ℝ)) (hk'_le_κL : (k' : ℝ) ≤ κ₁ * L)
    (hk'_ge_half : (κ₁ / 2) * L ≤ (k' : ℝ)) (hkm₀ : k' ≤ m₀)
    (hm₀_lb : (n : ℝ) / (2 * L ^ 2) ≤ (m₀ : ℝ))
    (hc_gap_pos : 0 < c_gap) (hc_R2_pos : 0 < c_R2)
    (hδ_m_def : δ_m = c_R2 / 8) (hδ_m_pos : 0 < δ_m)
    (hkl_q_eq : (κ₁ / 2) * bernoulliKL (p : ℝ) q = 1 - c_actual)
    (htilt_prod_le : (κ₁ / 2) * (tiltLogLip (p : ℝ) q * η₂) ≤ c_R2 / 4)
    (hlogL_lt : Real.log L / L < δ_m / 6)
    (hT1 : 20 < L)
    (hT4 : 64 * κ₁ ^ 7 * (Nat.factorial 14 : ℝ) * (8 / 5) ^ 14 +
      (2 * |Real.log (2 * κ₁)| + 4) / δ_m < L)
    (hT5 : 64 / (c_gap * κ₁) + 16 / (c_R2 * κ₁) < L) :
    Real.exp ((k' : ℝ) * L * (c_actual - c_R2 / 2)) ≤
      (m₀.choose k' : ℝ) * ((1 / 2 : ℝ) *
        Real.exp (-(k'.choose 2 : ℝ) *
          (bernoulliKL (p : ℝ) q + tiltLogLip (p : ℝ) q * η₂))) := by
  have hm_div_k : Real.exp ((1 - δ_m) * L) ≤ (m₀ : ℝ) / (k' : ℝ) := by
    have hrat : (n : ℝ) / (2 * κ₁ * L ^ 3) ≤ (m₀ : ℝ) / (k' : ℝ) := by
      calc (n : ℝ) / (2 * κ₁ * L ^ 3)
          = ((n : ℝ) / (2 * L ^ 2)) / (κ₁ * L) := by rw [div_div]; congr 1; ring
        _ ≤ (m₀ : ℝ) / (k' : ℝ) :=
            div_le_div₀ (by positivity) hm₀_lb hk'_pos hk'_le_κL
    refine (?_ : Real.exp ((1 - δ_m) * L) ≤ (n : ℝ) / (2 * κ₁ * L ^ 3)).trans hrat
    have hexp_rhs : (n : ℝ) / (2 * κ₁ * L ^ 3) =
        Real.exp (L - Real.log (2 * κ₁) - 3 * Real.log L) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, hexpL,
        Real.exp_neg, Real.exp_log (by positivity), Real.exp_neg,
        show (3 : ℝ) * Real.log L = (3 : ℕ) * Real.log L by norm_num,
        Real.exp_nat_mul, Real.exp_log hL_pos, div_eq_mul_inv, mul_inv, ← mul_assoc]
    rw [hexp_rhs]
    refine Real.exp_le_exp.mpr ?_
    have hlog1 : Real.log (2 * κ₁) ≤ (δ_m / 2) * L := by
      have h1 : (2 * |Real.log (2 * κ₁)| + 4) / δ_m < L := by
        have : 0 ≤ 64 * κ₁ ^ 7 * (Nat.factorial 14 : ℝ) * (8 / 5) ^ 14 := by positivity
        linarith
      have hm := (div_lt_iff₀ hδ_m_pos).mp h1
      linarith [le_abs_self (Real.log (2 * κ₁))]
    have hlog2 : 3 * Real.log L ≤ (δ_m / 2) * L := by
      have hm := (div_lt_iff₀ hL_pos).mp hlogL_lt
      linarith
    linarith
  have hchoose_ge : Real.exp ((1 - δ_m) * (k' : ℝ) * L) ≤ (m₀.choose k' : ℝ) := by
    calc Real.exp ((1 - δ_m) * (k' : ℝ) * L)
        = (Real.exp ((1 - δ_m) * L)) ^ k' := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ((m₀ : ℝ) / (k' : ℝ)) ^ k' :=
          pow_le_pow_left₀ (by positivity) hm_div_k k'
      _ ≤ (m₀.choose k' : ℝ) := div_pow_le_choose_aux hkm₀
  have hkl_tilt_ub : (k'.choose 2 : ℝ) *
      (bernoulliKL (p : ℝ) q + tiltLogLip (p : ℝ) q * η₂) ≤
      (k' : ℝ) * L * (1 - c_actual + c_R2 / 4) := by
    have hch_ub : (k'.choose 2 : ℝ) ≤ (k' : ℝ) * L * (κ₁ / 2) := by
      rw [Nat.cast_choose_two]
      have hk1_ub : (k' : ℝ) - 1 ≤ κ₁ * L := by linarith
      have hm := mul_le_mul_of_nonneg_left hk1_ub hk'_pos.le
      linarith
    have hrate_nn : 0 ≤ bernoulliKL (p : ℝ) q + tiltLogLip (p : ℝ) q * η₂ :=
      add_nonneg (ProbabilityTheory.bernoulliKL_nonneg hp0 hp1 hq0.le hq1.le)
        (mul_nonneg htilt_nn hη₂_pos.le)
    calc (k'.choose 2 : ℝ) * (bernoulliKL (p : ℝ) q + tiltLogLip (p : ℝ) q * η₂)
        ≤ ((k' : ℝ) * L * (κ₁ / 2)) *
            (bernoulliKL (p : ℝ) q + tiltLogLip (p : ℝ) q * η₂) :=
          mul_le_mul_of_nonneg_right hch_ub hrate_nn
      _ = ((k' : ℝ) * L) * ((κ₁ / 2) * bernoulliKL (p : ℝ) q +
            (κ₁ / 2) * (tiltLogLip (p : ℝ) q * η₂)) := by ring
      _ ≤ ((k' : ℝ) * L) * (1 - c_actual + c_R2 / 4) := by
          rw [hkl_q_eq]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hhalf_exp : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  have hlog2_small : Real.log 2 ≤ (c_R2 / 8) * (k' : ℝ) * L := by
    have h1 : 16 / (c_R2 * κ₁) < L := by
      have : 0 ≤ 64 / (c_gap * κ₁) := by positivity
      linarith
    have hm := (div_lt_iff₀ (mul_pos hc_R2_pos hκ₁_pos)).mp h1
    have hkL_ge : (κ₁ / 2) * L ^ 2 ≤ (k' : ℝ) * L := by
      have hm2 := mul_le_mul_of_nonneg_right hk'_ge_half hL_pos.le
      linarith [show (κ₁ / 2) * L * L = (κ₁ / 2) * L ^ 2 by ring]
    have hL1 : 1 ≤ L := by linarith
    have hm_c := mul_le_mul_of_nonneg_left hkL_ge hc_R2_pos.le
    nlinarith only [hm, hm_c, hL1, log_two_le_one]
  rw [← hhalf_exp]
  calc Real.exp ((k' : ℝ) * L * (c_actual - c_R2 / 2))
      ≤ Real.exp ((1 - δ_m) * (k' : ℝ) * L) *
          (Real.exp (-Real.log 2) *
            Real.exp (-(k'.choose 2 : ℝ) *
              (bernoulliKL (p : ℝ) q + tiltLogLip (p : ℝ) q * η₂))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [hδ_m_def]
        have hid : (1 - c_R2 / 8) * (k' : ℝ) * L - (c_R2 / 8) * (k' : ℝ) * L -
            (k' : ℝ) * L * (1 - c_actual + c_R2 / 4) =
            (k' : ℝ) * L * (c_actual - c_R2 / 2) := by ring
        linarith [show -(k'.choose 2 : ℝ) *
            (bernoulliKL (p : ℝ) q + tiltLogLip (p : ℝ) q * η₂) =
          -((k'.choose 2 : ℝ) *
            (bernoulliKL (p : ℝ) q + tiltLogLip (p : ℝ) q * η₂)) by ring]
    _ ≤ (m₀.choose k' : ℝ) *
          (Real.exp (-Real.log 2) *
            Real.exp (-(k'.choose 2 : ℝ) *
              (bernoulliKL (p : ℝ) q + tiltLogLip (p : ℝ) q * η₂))) :=
        mul_le_mul_of_nonneg_right hchoose_ge (by positivity)

private lemma improper_tail_finish {n m₀ k' tn : ℕ} (p q_ui : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q_ui : ℝ)) (hqp : (q_ui : ℝ) < (p : ℝ))
    {ε' δ κ_star κ₁ L c_gap c_actual c_R2 p_min C_corr η α₀ γ₀ η₂ μ_lo : ℝ}
    (hn1 : 1 ≤ n) (hn_pos : 0 < (n : ℝ))
    (hk'1 : 1 ≤ k') (hk'_ge4 : 4 ≤ k') (hk'_pos : 0 < (k' : ℝ))
    (hm₀_1 : 1 ≤ m₀) (h2k_le_m₀ : 2 * k' ≤ m₀) (hm₀_le_n : m₀ ≤ n)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 4) (hδ_pos : 0 < δ) (hδ_le_ε : δ ≤ ε' / 8)
    (hκ_pos : 0 < κ_star) (hκ₁_pos : 0 < κ₁) (hκ₁_def : κ₁ = (1 - δ) * κ_star)
    (hL_pos : 0 < L) (hT1 : 20 < L) (hexpL : Real.exp L = (n : ℝ))
    (hL14_lt_n : L ^ 14 < (n : ℝ))
    (hk'_le_κL : (k' : ℝ) ≤ κ₁ * L) (hk'_gt_sub1 : κ₁ * L - 1 < (k' : ℝ))
    (hk'_ge_half : (κ₁ / 2) * L ≤ (k' : ℝ))
    (hm₀_lb : (n : ℝ) / (2 * L ^ 2) ≤ (m₀ : ℝ))
    (hm₀_ub : (m₀ : ℝ) ≤ (n : ℝ) / L ^ 2)
    (hc_gap_pos : 0 < c_gap) (hc_gap_lt_act : c_gap < c_actual)
    (hc_R2_pos : 0 < c_R2) (hc_R2_le : c_R2 ≤ c_gap / 64)
    (hp_min_def : p_min = min (p : ℝ) (1 - (p : ℝ)))
    (hC_corr_def : C_corr = 4 / p_min + 3) (hC_corr_pos : 0 < C_corr)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 4)
    (hγ₀_pos : 0 < γ₀) (hγ₀_le : γ₀ ≤ 1 / 8)
    (hη₂_pos : 0 < η₂) (hη₂_le : η₂ ≤ (q_ui : ℝ))
    (hq'_lt_p : (q_ui : ℝ) + 2 * η₂ / γ₀ < (p : ℝ))
    (hT2 : 8 / κ₁ + 4 / (α₀ * κ₁) + 2 / (δ * κ₁) + 2 * κ_star / ε' < L)
    (hT5 : 64 / (c_gap * κ₁) + 16 / (c_R2 * κ₁) < L)
    (hT7 : 128 * C_corr ^ 2 * κ₁ ^ 8 + 4 * κ₁ < L)
    (hμ_lo_eq : μ_lo = (m₀.choose k' : ℝ) * ((1 / 2 : ℝ) *
      Real.exp (-(k'.choose 2 : ℝ) *
        (bernoulliKL (p : ℝ) (q_ui : ℝ) + tiltLogLip (p : ℝ) (q_ui : ℝ) * η₂))))
    (hμ_lo_ge : Real.exp ((k' : ℝ) * L * (c_actual - c_R2 / 2)) ≤ μ_lo)
    (hdeg_mean : (1 + η / 2) * ((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) ≤ (tn : ℝ))
    (hdeg_tail : (k' : ℝ) *
      Real.exp (-((q_ui : ℝ) * ((k' - 1 : ℕ) : ℝ)) * (η / 2) ^ 2 / 3) ≤ 1 / 4)
    (hbal_tail : (2 : ℝ) ^ k' *
      (2 * Real.exp (-((⌈α₀ * (k' : ℝ)⌉₊).choose 2 : ℝ) * η₂ ^ 2 / (3 * (q_ui : ℝ)))) ≤ 1 / 4)
    (hR1 : (k' : ℝ) * (((2 * (k' : ℝ) ^ 2 / (m₀ : ℝ)) *
      p_min⁻¹ ^ ⌊α₀ * (k' : ℝ)⌋₊) ^ 3) ≤ 1 / (n : ℝ) ^ 2)
    (hR2 : ∀ ℓ ∈ Finset.Icc (⌊α₀ * (k' : ℝ)⌋₊ + 1) ⌊(1 - γ₀) * (k' : ℝ)⌋₊,
      (2 : ℝ) ^ k' * (n : ℝ) ^ (k' - ℓ) *
        Real.exp (-(((k'.choose 2 - ℓ.choose 2 : ℕ) : ℝ) *
          bernoulliKL (p : ℝ) ((q_ui : ℝ) + 2 * η₂ / γ₀))) ≤
      (1 / ((k' : ℝ) * (n : ℝ) ^ 2)) * μ_lo)
    (hR3 : (k' : ℝ) * ((2 : ℝ) ^ k' * (n : ℝ) ^ ⌈γ₀ * (k' : ℝ)⌉₊) ≤
      (1 / (n : ℝ) ^ 2) * μ_lo) :
    (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
      (1 + ε') * ((n : ℝ) / (κ_star * L)) <
        ((G.improperChromaticNumber tn).toNat : ℝ)} ≤ 1 / (n : ℝ) := by
  have hμ_big : (m₀ : ℝ) ^ 2 / (k' : ℝ) ^ 4 ≤ μ_lo := by
    have hlhs : (m₀ : ℝ) ^ 2 / (k' : ℝ) ^ 4 ≤ Real.exp (2 * L) := by
      have hm_le : (m₀ : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m₀) (by exact_mod_cast hm₀_le_n) 2
      have hk4 : (1 : ℝ) ≤ (k' : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hk'1)
      calc (m₀ : ℝ) ^ 2 / (k' : ℝ) ^ 4 ≤ (m₀ : ℝ) ^ 2 / 1 :=
            div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hk4
        _ ≤ (n : ℝ) ^ 2 := by linarith
        _ = Real.exp (2 * L) := by rw [← hexpL, ← Real.exp_nat_mul]; push_cast; rfl
    refine hlhs.trans ((Real.exp_le_exp.mpr ?_).trans hμ_lo_ge)
    have h1 : 64 / (c_gap * κ₁) < L := by
      have : 0 ≤ 16 / (c_R2 * κ₁) := by positivity
      linarith
    have hm1 := (div_lt_iff₀ (mul_pos hc_gap_pos hκ₁_pos)).mp h1
    have hact : c_gap / 2 ≤ c_actual - c_R2 / 2 := by
      linarith [hc_gap_lt_act, hc_R2_le, hc_gap_pos]
    have hm2 := mul_le_mul_of_nonneg_left hact (mul_nonneg hk'_pos.le hL_pos.le)
    have hm3 := mul_le_mul_of_nonneg_right hk'_ge_half (mul_pos (half_pos hc_gap_pos) hL_pos).le
    nlinarith only [hm1, hm2, hm3, hL_pos]
  have hMcd_rate : 2 * (n : ℝ) ≤
      (m₀ : ℝ) ^ 2 / (16 * C_corr ^ 2 * (k' : ℝ) ^ 8) := by
    have hm_sq : (n : ℝ) ^ 2 / (4 * L ^ 4) ≤ (m₀ : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hm₀_lb 2
      linarith [show ((n : ℝ) / (2 * L ^ 2)) ^ 2 = (n : ℝ) ^ 2 / (4 * L ^ 4) by ring]
    have hk8 : (k' : ℝ) ^ 8 ≤ κ₁ ^ 8 * L ^ 8 := by
      have h := pow_le_pow_left₀ (by positivity) hk'_le_κL 8
      linarith [show (κ₁ * L) ^ 8 = κ₁ ^ 8 * L ^ 8 by ring]
    calc 2 * (n : ℝ)
        ≤ (n : ℝ) ^ 2 / (64 * C_corr ^ 2 * κ₁ ^ 8 * L ^ 12) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 128 * C_corr ^ 2 * κ₁ ^ 8 < L := by
            have : 0 ≤ 4 * κ₁ := by positivity
            linarith
          have hL2 : L ≤ L ^ 2 := by nlinarith only [hT1]
          have hm : 128 * C_corr ^ 2 * κ₁ ^ 8 * L ^ 12 ≤ L ^ 14 := by
            calc 128 * C_corr ^ 2 * κ₁ ^ 8 * L ^ 12 ≤ L ^ 2 * L ^ 12 :=
                  mul_le_mul_of_nonneg_right (h1.le.trans hL2) (by positivity)
              _ = L ^ 14 := by ring
          have hm_n := mul_le_mul_of_nonneg_left (hm.trans hL14_lt_n.le) hn_pos.le
          linarith [sq (n : ℝ), show 2 * (n : ℝ) * (64 * C_corr ^ 2 * κ₁ ^ 8 * L ^ 12) =
            (n : ℝ) * (128 * C_corr ^ 2 * κ₁ ^ 8 * L ^ 12) by ring]
      _ = ((n : ℝ) ^ 2 / (4 * L ^ 4)) / (16 * C_corr ^ 2 * (κ₁ ^ 8 * L ^ 8)) := by
          rw [div_div]; congr 1; ring
      _ ≤ (m₀ : ℝ) ^ 2 / (16 * C_corr ^ 2 * (k' : ℝ) ^ 8) :=
          div_le_div₀ (sq_nonneg _) hm_sq
            (by positivity) (mul_le_mul_of_nonneg_left hk8 (by positivity))
  have hcol_target : ((n / k' + m₀ : ℕ) : ℝ) ≤
      (1 + ε') * ((n : ℝ) / (κ_star * L)) := by
    have hdiv_le : ((n / k' : ℕ) : ℝ) ≤ (n : ℝ) / (k' : ℝ) := by
      rw [le_div_iff₀ hk'_pos]
      exact_mod_cast Nat.div_mul_le_self n k'
    have hk_ge_δ : (1 - ε' / 4) * (κ_star * L) ≤ (k' : ℝ) := by
      have h1 : 2 / (δ * κ₁) < L := by
        have : 0 ≤ 8 / κ₁ + 4 / (α₀ * κ₁) + 2 * κ_star / ε' := by positivity
        linarith
      have hm1 := (div_lt_iff₀ (mul_pos hδ_pos hκ₁_pos)).mp h1
      have hsub1 : (1 - δ) * (κ₁ * L) ≤ κ₁ * L - 1 := by
        linarith [hm1, show (1 - δ) * (κ₁ * L) = κ₁ * L - L * (δ * κ₁) by ring]
      have hsq : 1 - ε' / 4 ≤ (1 - δ) * (1 - δ) := by
        nlinarith only [sq_nonneg δ, hδ_le_ε]
      calc (1 - ε' / 4) * (κ_star * L)
          ≤ ((1 - δ) * (1 - δ)) * (κ_star * L) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (1 - δ) * (κ₁ * L) := by rw [hκ₁_def]; ring
        _ ≤ (k' : ℝ) := hsub1.trans hk'_gt_sub1.le
    have h1_part : (n : ℝ) / (k' : ℝ) ≤ (1 + ε' / 2) * ((n : ℝ) / (κ_star * L)) := by
      calc (n : ℝ) / (k' : ℝ)
          ≤ (n : ℝ) / ((1 - ε' / 4) * (κ_star * L)) :=
            div_le_div_of_nonneg_left hn_pos.le
              (mul_pos (by linarith) (mul_pos hκ_pos hL_pos)) hk_ge_δ
        _ = (1 / (1 - ε' / 4)) * ((n : ℝ) / (κ_star * L)) := by
            rw [div_mul_div_comm, one_mul]
        _ ≤ (1 + ε' / 2) * ((n : ℝ) / (κ_star * L)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by linarith)]
            nlinarith only [hε'0, hε'1]
    have hm₀_part : (m₀ : ℝ) ≤ (ε' / 2) * ((n : ℝ) / (κ_star * L)) := by
      have h1 : 2 * κ_star / ε' < L := by
        have : 0 ≤ 8 / κ₁ + 4 / (α₀ * κ₁) + 2 / (δ * κ₁) := by positivity
        linarith
      have hm := (div_lt_iff₀ hε'0).mp h1
      have hdiv : (n : ℝ) / L ^ 2 ≤ (ε' / 2) * ((n : ℝ) / (κ_star * L)) := by
        rw [div_le_iff₀ (by positivity)]
        calc (n : ℝ) ≤ (n : ℝ) * ((ε' / 2) * L / κ_star) :=
              le_mul_of_one_le_right hn_pos.le
                ((one_le_div hκ_pos).mpr
                  (by linarith [hm, show (ε' / 2) * L = (1 / 2) * (L * ε') by ring]))
          _ = (ε' / 2) * ((n : ℝ) * κ_star⁻¹) * ((L⁻¹ * L) * L) := by
              rw [inv_mul_cancel₀ hL_pos.ne', one_mul]; simp only [div_eq_mul_inv]; ring
          _ = (ε' / 2) * ((n : ℝ) / (κ_star * L)) * L ^ 2 := by
              rw [div_eq_mul_inv (n : ℝ) (κ_star * L), mul_inv]; ring
      exact hm₀_ub.trans hdiv
    push_cast
    linarith [show (1 + ε' / 2) * ((n : ℝ) / (κ_star * L)) +
      (ε' / 2) * ((n : ℝ) / (κ_star * L)) =
      (1 + ε') * ((n : ℝ) / (κ_star * L)) by ring]
  let wins : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m₀
  have hsub_fail : {G : _root_.SimpleGraph (Fin n) |
      (1 + ε') * ((n : ℝ) / (κ_star * L)) <
        ((G.improperChromaticNumber tn).toNat : ℝ)} ⊆
      ⋃ W ∈ wins, {G : _root_.SimpleGraph (Fin n) |
        ∀ K ∈ W.powersetCard k', ¬ G.IsLocalStableSet tn (K : Set (Fin n))} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hG ⊢
    by_contra! hall
    have hgreed := improperChromaticNumber_toNat_le_of_forall_powersetCard_localStable
      G hk'1 hm₀_1 fun W hWc ↦ by
        obtain ⟨K, hKWp, hKloc⟩ :=
          hall W (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ W, hWc⟩)
        exact ⟨K, (Finset.mem_powersetCard.mp hKWp).1,
          (Finset.mem_powersetCard.mp hKWp).2, hKloc⟩
    rw [Fintype.card_fin] at hgreed
    have hcr : ((G.improperChromaticNumber tn).toNat : ℝ) ≤
        ((n / k' + m₀ : ℕ) : ℝ) := by exact_mod_cast hgreed
    linarith [hcr.trans hcol_target]
  have hwin_bound : ∀ W ∈ wins,
      (G(Fin n, p)).real {G : _root_.SimpleGraph (Fin n) |
        ∀ K ∈ W.powersetCard k', ¬ G.IsLocalStableSet tn (K : Set (Fin n))} ≤
        Real.exp (-2 * (n : ℝ)) := fun W hW ↦
    improper_window_localStable_bound hn1 hk'_ge4 h2k_le_m₀ hm₀_le_n p q_ui
      hp0 hp1 hq0 hqp (Finset.mem_powersetCard.mp hW).2 hη0 hη1 hα₀_pos hα₀_le
      hγ₀_pos hγ₀_le hη₂_pos hη₂_le hq'_lt_p hdeg_mean hdeg_tail hbal_tail
      (hp_min_def ▸ hR1) (hμ_lo_eq ▸ hR2) (hμ_lo_eq ▸ hR3) (hμ_lo_eq ▸ hμ_big)
      (by rw [hC_corr_def, hp_min_def] at hMcd_rate; exact hMcd_rate)
  calc (G(Fin n, p)).real {G | (1 + ε') * ((n : ℝ) / (κ_star * L)) <
        ((G.improperChromaticNumber tn).toNat : ℝ)}
      ≤ ∑ _W ∈ wins, Real.exp (-2 * (n : ℝ)) :=
        (measureReal_mono (μ := G(Fin n, p)) hsub_fail (measure_ne_top _ _)).trans
          ((measureReal_biUnion_finset_le_prob (G(Fin n, p)) _ _).trans
            (Finset.sum_le_sum hwin_bound))
    _ = (n.choose m₀ : ℝ) * Real.exp (-2 * (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
    _ ≤ (2 ^ n : ℝ) * Real.exp (-2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow n m₀) (by positivity)
    _ ≤ Real.exp ((n : ℝ) * Real.log 2) * Real.exp (-(n : ℝ) * Real.log 2 - L) := by
        have hpow2 : (2 ^ n : ℝ) = Real.exp ((n : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
        rw [hpow2]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hLn : L ≤ (n : ℝ) := by linarith [Real.add_one_le_exp L, hexpL]
        nlinarith only [hLn, hn_pos, log_two_le_one]
    _ = 1 / (n : ℝ) := by
        rw [← Real.exp_add]
        have : (n : ℝ) * Real.log 2 + (-(n : ℝ) * Real.log 2 - L) = -L := by ring
        rw [this, Real.exp_neg, hexpL, one_div]

private lemma tendsto_improperChromaticNumber_upper_pos (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {τ : ℝ} (hτ_pos : 0 < τ)
    (t : ℕ → ℕ) (ht : Filter.Tendsto (fun n ↦ (t n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds τ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦
        (G(Fin n, p)).real
          {G : _root_.SimpleGraph (Fin n) |
            ((G.improperChromaticNumber (t n)).toNat : ℝ) ≤
              (1 + ε) * ((n : ℝ) /
                (ProbabilityTheory.kappaRoot (p : ℝ) τ * Real.log (n : ℝ)))})
      Filter.atTop (nhds 1) := by
  obtain ⟨ε', hε'_def⟩ : ∃ x : ℝ, x = min ε (1 / 4) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε'_def]; exact lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 4 := by rw [hε'_def]; exact min_le_right _ _
  have hε'_le : ε' ≤ ε := by rw [hε'_def]; exact min_le_left _ _
  set κ_star := ProbabilityTheory.kappaRoot (p : ℝ) τ
  have hκ_gt : τ / (p : ℝ) < κ_star := ProbabilityTheory.kappaRoot_gt hp0 hp1 hτ_pos.le
  have hτp_pos : 0 < τ / (p : ℝ) := div_pos hτ_pos hp0
  have hκ_pos : 0 < κ_star := hτp_pos.trans hκ_gt
  have hrat_lt1 : (τ / (p : ℝ)) / κ_star < 1 := (div_lt_one hκ_pos).mpr hκ_gt
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = min (ε' / 8) ((1 - (τ / (p : ℝ)) / κ_star) / 2) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact lt_min (by positivity) (by linarith)
  have hδ_le_ε : δ ≤ ε' / 8 := by rw [hδ_def]; exact min_le_left _ _
  have hδ_le_gap : δ ≤ (1 - (τ / (p : ℝ)) / κ_star) / 2 := by rw [hδ_def]; exact min_le_right _ _
  have h1δ_pos : 0 < 1 - δ := by linarith
  obtain ⟨κ₁, hκ₁_def⟩ : ∃ x : ℝ, x = (1 - δ) * κ_star := ⟨_, rfl⟩
  have hκ₁_pos : 0 < κ₁ := by rw [hκ₁_def]; positivity
  have hκ₁_lt : κ₁ < κ_star := by rw [hκ₁_def]; nlinarith only [hδ_pos, hκ_pos]
  have hκ₁_gt : τ / (p : ℝ) < κ₁ := by
    have hlt : (τ / (p : ℝ)) / κ_star < 1 - δ := by linarith
    rw [hκ₁_def]
    exact (div_lt_iff₀ hκ_pos).mp hlt
  have hsub_kl : (κ₁ / 2) * bernoulliKL (p : ℝ) (τ / κ₁) < 1 :=
    (ProbabilityTheory.lt_kappaRoot_iff hp0 hp1 hτ_pos.le hκ₁_gt).mp hκ₁_lt
  obtain ⟨c_gap, hc_gap_def⟩ : ∃ x : ℝ,
      x = (1 - (κ₁ / 2) * bernoulliKL (p : ℝ) (τ / κ₁)) / 2 := ⟨_, rfl⟩
  have hc_gap_pos : 0 < c_gap := by rw [hc_gap_def]; linarith
  let x₀ : ℝ := τ / κ₁
  have hx₀_pos : 0 < x₀ := div_pos hτ_pos hκ₁_pos
  have hx₀_lt_p : x₀ < (p : ℝ) :=
    (div_lt_iff₀ hκ₁_pos).mpr (by linarith [(div_lt_iff₀ hp0).mp hκ₁_gt])
  have hx₀_lt1 : x₀ < 1 := hx₀_lt_p.trans hp1
  obtain ⟨δ_q, hδ_q_pos, hδ_q_cont⟩ := Metric.continuousAt_iff.mp
    (continuousAt_bernoulliKL_of_mem_Ioo hp0 hp1 hx₀_pos hx₀_lt1)
    (c_gap / κ₁) (div_pos hc_gap_pos hκ₁_pos)
  obtain ⟨η, hη_def⟩ : ∃ x : ℝ, x = min (1 / 2) (δ_q / (2 * x₀)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη_def]; exact lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := by rw [hη_def]; exact min_le_left _ _
  have hη1 : η ≤ 1 := hη_half.trans (by norm_num)
  obtain ⟨q, hq_def⟩ : ∃ x : ℝ, x = (1 - η) * x₀ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq_def]; exact mul_pos (by linarith) hx₀_pos
  have hqx₀ : q < x₀ := by rw [hq_def]; nlinarith only [hη0, hx₀_pos]
  have hqp : q < (p : ℝ) := hqx₀.trans hx₀_lt_p
  have hq1 : q < 1 := hqp.trans hp1
  let q_ui : unitInterval := ⟨q, hq0.le, hq1.le⟩
  have hq_coe : (q_ui : ℝ) = q := rfl
  have hkl_q_ub : (κ₁ / 2) * bernoulliKL (p : ℝ) q < 1 - c_gap := by
    have hdist : dist q x₀ < δ_q := by
      rw [Real.dist_eq, hq_def, show (1 - η) * x₀ - x₀ = -(η * x₀) by ring, abs_neg,
        abs_of_pos (mul_pos hη0 hx₀_pos)]
      have hle : η ≤ δ_q / (2 * x₀) := by rw [hη_def]; exact min_le_right _ _
      have hm := (le_div_iff₀ (mul_pos zero_lt_two hx₀_pos)).mp hle
      linarith
    have hkl_lt : bernoulliKL (p : ℝ) q - bernoulliKL (p : ℝ) x₀ < c_gap / κ₁ :=
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hδ_q_cont hdist)
    have hm := mul_lt_mul_of_pos_left hkl_lt (half_pos hκ₁_pos)
    have hcan : (κ₁ / 2) * (c_gap / κ₁) = c_gap / 2 := by field_simp [hκ₁_pos.ne']
    have hx₀_eq : (κ₁ / 2) * bernoulliKL (p : ℝ) x₀ = 1 - 2 * c_gap := by
      dsimp [x₀]; rw [hc_gap_def]; ring
    linarith
  obtain ⟨c_actual, hc_actual_def⟩ : ∃ x : ℝ, x = 1 - (κ₁ / 2) * bernoulliKL (p : ℝ) q := ⟨_, rfl⟩
  have hc_gap_lt_act : c_gap < c_actual := by rw [hc_actual_def]; linarith
  have hc_act_pos : 0 < c_actual := hc_gap_pos.trans hc_gap_lt_act
  have hkl_q_eq : (κ₁ / 2) * bernoulliKL (p : ℝ) q = 1 - c_actual := by
    rw [hc_actual_def]; ring
  obtain ⟨p_min, hp_min_def⟩ : ∃ x : ℝ, x = min (p : ℝ) (1 - (p : ℝ)) := ⟨_, rfl⟩
  have hp_min_pos : 0 < p_min := by rw [hp_min_def]; exact lt_min hp0 (sub_pos.mpr hp1)
  have hp_min_le_half : p_min ≤ 1 / 2 := by
    rw [hp_min_def]
    rcases le_total (p : ℝ) (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hinv_ge1 : 1 ≤ p_min⁻¹ := (one_le_inv₀ hp_min_pos).mpr (hp_min_le_half.trans (by norm_num))
  have hlog_pinv_nn : 0 ≤ Real.log (p_min⁻¹) := Real.log_nonneg hinv_ge1
  obtain ⟨α₀, hα₀_def⟩ : ∃ x : ℝ,
      x = min (1 / 4) (1 / (8 * κ₁ * (Real.log (p_min⁻¹) + 1))) := ⟨_, rfl⟩
  have hα₀_pos : 0 < α₀ := by rw [hα₀_def]; exact lt_min (by norm_num) (by positivity)
  have hα₀_le : α₀ ≤ 1 / 4 := by rw [hα₀_def]; exact min_le_left _ _
  have hα₀_pinv : α₀ * κ₁ * Real.log (p_min⁻¹) ≤ 1 / 8 := by
    have hle : α₀ ≤ 1 / (8 * κ₁ * (Real.log (p_min⁻¹) + 1)) := by
      rw [hα₀_def]; exact min_le_right _ _
    have hm := (le_div_iff₀ (by positivity : 0 < 8 * κ₁ * (Real.log (p_min⁻¹) + 1))).mp hle
    nlinarith only [hm, hα₀_pos, hκ₁_pos]
  obtain ⟨γ₀, hγ₀_def⟩ : ∃ x : ℝ, x = min (1 / 16) (c_gap / 8) := ⟨_, rfl⟩
  have hγ₀_pos : 0 < γ₀ := by rw [hγ₀_def]; exact lt_min (by norm_num) (by positivity)
  have hγ₀_le16 : γ₀ ≤ 1 / 16 := by rw [hγ₀_def]; exact min_le_left _ _
  have hγ₀_le : γ₀ ≤ 1 / 8 := hγ₀_le16.trans (by norm_num)
  have hγ₀_le_gap : γ₀ ≤ c_gap / 8 := by rw [hγ₀_def]; exact min_le_right _ _
  obtain ⟨c_R2, hc_R2_def⟩ : ∃ x : ℝ, x = c_gap * α₀ ^ 2 / 4 := ⟨_, rfl⟩
  have hc_R2_pos : 0 < c_R2 := by rw [hc_R2_def]; positivity
  have hc_R2_le : c_R2 ≤ c_gap / 64 := by
    rw [hc_R2_def]
    have hsq : α₀ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hα₀_pos.le hα₀_le 2
    linarith [mul_le_mul_of_nonneg_left hsq hc_gap_pos.le]
  obtain ⟨δ_KL, hδ_KL_pos, hδ_KL_cont⟩ := Metric.continuousAt_iff.mp
    (continuousAt_bernoulliKL_of_mem_Ioo hp0 hp1 hq0 hq1)
    (c_R2 / κ₁) (div_pos hc_R2_pos hκ₁_pos)
  have htilt_nn : 0 ≤ tiltLogLip (p : ℝ) q := tiltLogLip_nonneg (p : ℝ) q
  obtain ⟨η₂, hη₂_def⟩ : ∃ x : ℝ,
      x = min (q / 2)
        (min (γ₀ * ((p : ℝ) - q) / 4)
          (min (γ₀ * δ_KL / 4)
            (c_R2 / (2 * κ₁ * (tiltLogLip (p : ℝ) q + 1))))) := ⟨_, rfl⟩
  have hη₂_pos : 0 < η₂ := by
    rw [hη₂_def]
    exact lt_min (by positivity) (lt_min (by linarith [mul_pos hγ₀_pos (sub_pos.mpr hqp)])
      (lt_min (by positivity) (by positivity)))
  have hη₂_le_q2 : η₂ ≤ q / 2 := by rw [hη₂_def]; exact min_le_left _ _
  have hη₂_le : η₂ ≤ q := hη₂_le_q2.trans (by linarith)
  have hq'_lt_p : q + 2 * η₂ / γ₀ < (p : ℝ) := by
    have hle : η₂ ≤ γ₀ * ((p : ℝ) - q) / 4 := by
      rw [hη₂_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hdiv : 2 * η₂ / γ₀ ≤ ((p : ℝ) - q) / 2 := by
      rw [div_le_iff₀ hγ₀_pos]; linarith
    linarith
  have hkl_shift_lb : bernoulliKL (p : ℝ) q - c_R2 / κ₁ ≤
      bernoulliKL (p : ℝ) (q + 2 * η₂ / γ₀) := by
    have hle : η₂ ≤ γ₀ * δ_KL / 4 := by
      rw [hη₂_def]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdiv : 2 * η₂ / γ₀ ≤ δ_KL / 2 := by rw [div_le_iff₀ hγ₀_pos]; linarith
    have hdist : dist (q + 2 * η₂ / γ₀) q < δ_KL := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have habs := hδ_KL_cont hdist
    rw [Real.dist_eq] at habs
    linarith [(abs_lt.mp habs).1]
  have htilt_prod_le : (κ₁ / 2) * (tiltLogLip (p : ℝ) q * η₂) ≤ c_R2 / 4 := by
    have hle : η₂ ≤ c_R2 / (2 * κ₁ * (tiltLogLip (p : ℝ) q + 1)) := by
      rw [hη₂_def]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * κ₁ * (tiltLogLip (p : ℝ) q + 1))).mp hle
    nlinarith only [hm, hκ₁_pos, hη₂_pos]
  let b_p : ℝ := -Real.log (1 - (p : ℝ))
  have hb_p_pos : 0 < b_p := neg_pos.mpr (Real.log_neg (sub_pos.mpr hp1) (by linarith))
  have hkl_shift_ub : bernoulliKL (p : ℝ) (q + 2 * η₂ / γ₀) ≤ b_p := by
    have h0 := ProbabilityTheory.bernoulliKL_zero (sub_pos.mpr hp1)
    have hanti := (ProbabilityTheory.strictAntiOn_bernoulliKL hp0 hp1).antitoneOn
      ⟨le_rfl, hp0.le⟩ ⟨by positivity, hq'_lt_p.le⟩ (by positivity)
    rwa [h0] at hanti
  let δ_m : ℝ := c_R2 / 8
  have hδ_m_pos : 0 < δ_m := by dsimp [δ_m]; positivity
  obtain ⟨C_corr, hC_corr_def⟩ : ∃ x : ℝ, x = 4 / p_min + 3 := ⟨_, rfl⟩
  have hC_corr_pos : 0 < C_corr := by rw [hC_corr_def]; positivity
  have hL_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogL_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) := by
    have hbase := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL_top
    exact hbase.congr fun _ ↦ by simp
  have hpow14_div : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 14 / (n : ℝ))
      atTop (𝓝 0) := by
    have hbase := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 14 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    exact hbase.congr fun _ ↦ by simp
  obtain ⟨c_deg, hc_deg_def⟩ : ∃ x : ℝ, x = q * (κ₁ / 2) * (η / 2) ^ 2 / 3 := ⟨_, rfl⟩
  have hc_deg_pos : 0 < c_deg := by rw [hc_deg_def]; positivity
  obtain ⟨c_bal, hc_bal_def⟩ : ∃ x : ℝ, x = α₀ ^ 2 * η₂ ^ 2 / (12 * q) := ⟨_, rfl⟩
  have hc_bal_pos : 0 < c_bal := by rw [hc_bal_def]; positivity
  obtain ⟨T_all, hT_all_def⟩ : ∃ x : ℝ, x = max 20
    (max (8 / κ₁ + 4 / (α₀ * κ₁) + 2 / (δ * κ₁) + 2 * κ_star / ε')
      (max ((2 / c_deg) * (Real.log (8 * κ₁ / c_deg + 1) + 2) + (4 / κ₁) * (4 / c_bal + 8))
        (max (64 * κ₁ ^ 7 * (Nat.factorial 14 : ℝ) * (8 / 5) ^ 14 +
            (2 * |Real.log (2 * κ₁)| + 4) / δ_m)
          (max (64 / (c_gap * κ₁) + 16 / (c_R2 * κ₁))
            (max ((8 * (2 + b_p) / (c_gap * α₀ ^ 2)) +
                (16 / (c_gap * α₀ ^ 2 * κ₁)))
              (128 * C_corr ^ 2 * κ₁ ^ 8 + 4 * κ₁)))))) := ⟨_, rfl⟩
  have hbad_zero : Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : _root_.SimpleGraph (Fin n) |
          (1 + ε') * ((n : ℝ) / (κ_star * Real.log (n : ℝ))) <
            ((G.improperChromaticNumber (t n)).toNat : ℝ)})
      atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hinv_n
    filter_upwards [eventually_ge_atTop 16,
      hL_top.eventually_gt_atTop T_all,
      hlogL_div.eventually (Iio_mem_nhds (by positivity : 0 < δ_m / 6)),
      hpow14_div.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      ht.eventually (Ioi_mem_nhds (show (1 - η / 2) * τ < τ by nlinarith only [hη0, hτ_pos]))] with
      n hn16 hL_T hlogL_lt hpow14_lt ht_gt
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    set L := Real.log (n : ℝ)
    rw [hT_all_def] at hL_T
    have hT1 : 20 < L := (le_max_left _ _).trans_lt hL_T
    have hT2 : 8 / κ₁ + 4 / (α₀ * κ₁) + 2 / (δ * κ₁) + 2 * κ_star / ε' < L :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL_T
    have hT3 : (2 / c_deg) * (Real.log (8 * κ₁ / c_deg + 1) + 2) +
        (4 / κ₁) * (4 / c_bal + 8) < L :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL_T
    have hT4 : 64 * κ₁ ^ 7 * (Nat.factorial 14 : ℝ) * (8 / 5) ^ 14 +
        (2 * |Real.log (2 * κ₁)| + 4) / δ_m < L :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt hL_T
    have hT5 : 64 / (c_gap * κ₁) + 16 / (c_R2 * κ₁) < L :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans_lt hL_T
    have hT6 : (8 * (2 + b_p) / (c_gap * α₀ ^ 2)) + (16 / (c_gap * α₀ ^ 2 * κ₁)) < L :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans_lt hL_T
    have hT7 : 128 * C_corr ^ 2 * κ₁ ^ 8 + 4 * κ₁ < L :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans_lt hL_T
    clear hT_all_def hL_T
    have hL_pos : 0 < L := by linarith
    have hexpL : Real.exp L = (n : ℝ) := Real.exp_log hn_pos
    have hL14_lt_n : L ^ 14 < (n : ℝ) := (div_lt_one hn_pos).mp hpow14_lt
    let m₀ : ℕ := ⌊(n : ℝ) / L ^ 2⌋₊
    let k' : ℕ := ⌊κ₁ * L⌋₊
    have hκL_gt8 : 8 < κ₁ * L := by
      have h1 : 8 / κ₁ < L := by
        have : 0 ≤ 4 / (α₀ * κ₁) + 2 / (δ * κ₁) + 2 * κ_star / ε' := by positivity
        linarith
      linarith [(div_lt_iff₀ hκ₁_pos).mp h1, mul_comm L κ₁]
    have hk'_le_κL : (k' : ℝ) ≤ κ₁ * L := Nat.floor_le (by positivity)
    have hk'_gt_sub1 : κ₁ * L - 1 < (k' : ℝ) := by
      have := Nat.lt_floor_add_one (κ₁ * L)
      dsimp [k']; linarith
    have hk'_ge_half : (κ₁ / 2) * L ≤ (k' : ℝ) := by linarith
    have hk'_ge4 : 4 ≤ k' := Nat.le_floor (by push_cast; linarith)
    have hk'1 : 1 ≤ k' := by omega
    have hk'_pos : (0 : ℝ) < k' := Nat.cast_pos.mpr hk'1
    have hm₀_ub : (m₀ : ℝ) ≤ (n : ℝ) / L ^ 2 := Nat.floor_le (by positivity)
    have hm₀_gt_sub1 : (n : ℝ) / L ^ 2 - 1 < (m₀ : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) / L ^ 2)
      dsimp [m₀]; linarith
    have hnL2_big : L ^ 12 < (n : ℝ) / L ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      calc L ^ 12 * L ^ 2 = L ^ 14 := by ring
        _ < (n : ℝ) := hL14_lt_n
    have hL12_ge4 : 4 ≤ L ^ 12 := by
      calc (4 : ℝ) ≤ 20 ^ 1 := by norm_num
        _ ≤ L ^ 1 := pow_le_pow_left₀ (by norm_num) hT1.le 1
        _ ≤ L ^ 12 := pow_le_pow_right₀ (by linarith) (by decide)
    have hm₀_lb : (n : ℝ) / (2 * L ^ 2) ≤ (m₀ : ℝ) := by
      have h2 : 2 ≤ (n : ℝ) / L ^ 2 := by linarith
      have hhalf : (n : ℝ) / (2 * L ^ 2) = ((n : ℝ) / L ^ 2) / 2 := by ring
      linarith
    have hm₀_1 : 1 ≤ m₀ := Nat.le_floor (by push_cast; linarith)
    have hm₀_le_n : m₀ ≤ n := by
      have hle : (n : ℝ) / L ^ 2 ≤ (n : ℝ) :=
        div_le_self hn_pos.le (one_le_pow₀ (by linarith))
      exact (Nat.cast_le (α := ℝ)).mp (hm₀_ub.trans hle)
    have h2k_le_m₀ : 2 * k' ≤ m₀ := by
      have hL2_ge : 2 * κ₁ * L + 2 ≤ L ^ 12 := by
        have h1 : 4 * κ₁ < L := by
          have : 0 ≤ 128 * C_corr ^ 2 * κ₁ ^ 8 := by positivity
          linarith
        have hsq : 2 * κ₁ * L + 2 ≤ L ^ 2 := by nlinarith only [h1, hT1, hL_pos]
        have hp2 : L ^ 2 ≤ L ^ 12 := pow_le_pow_right₀ (by linarith) (by decide)
        linarith
      have hr : (2 * k' : ℝ) ≤ (m₀ : ℝ) := by linarith
      exact_mod_cast hr
    obtain ⟨hdeg_mean, hdeg_tail, hbal_tail⟩ := improper_deg_and_bal_tails hk'1 hk'_ge4
      hL_pos hτ_pos hq0 hη0 hα₀_pos hη₂_pos hκ₁_pos hδ_pos hκ_pos hε'0 hq_def
      hc_deg_def hc_deg_pos hc_bal_def hc_bal_pos hκL_gt8 hk'_le_κL hk'_gt_sub1
      hk'_ge_half ht_gt hT2 hT3
    have hR1 := improper_regime1_bound hn_pos hp_min_pos hlog_pinv_nn hα₀_pos hκ₁_pos hL_pos
      hexpL hα₀_pinv hk'_le_κL hm₀_lb hδ_m_pos hT4
    obtain ⟨π_lo, hπ_lo_def⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) *
      Real.exp (-(k'.choose 2 : ℝ) *
        (bernoulliKL (p : ℝ) q + tiltLogLip (p : ℝ) q * η₂)) := ⟨_, rfl⟩
    obtain ⟨μ_lo, hμ_lo_def⟩ : ∃ x : ℝ, x = (m₀.choose k' : ℝ) * π_lo := ⟨_, rfl⟩
    have hμ_lo_ge : Real.exp ((k' : ℝ) * L * (c_actual - c_R2 / 2)) ≤ μ_lo := by
      rw [hμ_lo_def, hπ_lo_def]
      exact improper_mu_lo_ge p hp0 hp1 hq0 hq1 hη₂_pos htilt_nn hκ₁_pos hL_pos hexpL
        hk'_pos hk'_le_κL hk'_ge_half (by omega) hm₀_lb hc_gap_pos hc_R2_pos rfl hδ_m_pos
        hkl_q_eq htilt_prod_le hlogL_lt hT1 hT4 hT5
    clear hT3 hT4
    have hR2 := improper_regime2_bound p hp0 hp1 hn_pos hk'_pos hq0 hα₀_pos hγ₀_pos hγ₀_le
      hη₂_pos hq'_lt_p hκ₁_pos hL_pos hexpL hk'_gt_sub1 hk'_ge_half hc_gap_pos hc_gap_lt_act
      hc_act_pos hc_R2_def hc_R2_pos hkl_q_eq hkl_shift_lb hkl_shift_ub hb_p_pos hT6 hμ_lo_ge
    have hR3 := improper_regime3_bound hn_pos hk'_pos hα₀_pos hα₀_le hγ₀_pos hγ₀_le_gap
      hκ₁_pos hL_pos hexpL hk'_ge_half hc_gap_pos hc_gap_lt_act hc_R2_pos hc_R2_le hb_p_pos
      hT5 hT6 hμ_lo_ge
    exact improper_tail_finish p q_ui hp0 hp1 hq0 hqp hn1 hn_pos hk'1 hk'_ge4 hk'_pos
      hm₀_1 h2k_le_m₀ hm₀_le_n hε'0 hε'1 hδ_pos hδ_le_ε hκ_pos hκ₁_pos hκ₁_def
      hL_pos hT1 hexpL hL14_lt_n hk'_le_κL hk'_gt_sub1 hk'_ge_half hm₀_lb hm₀_ub
      hc_gap_pos hc_gap_lt_act hc_R2_pos hc_R2_le hp_min_def hC_corr_def hC_corr_pos
      hη0 hη1 hα₀_pos hα₀_le hγ₀_pos hγ₀_le hη₂_pos hη₂_le hq'_lt_p hT2 hT5 hT7
      (hπ_lo_def ▸ hμ_lo_def) hμ_lo_ge hdeg_mean hdeg_tail hbal_tail hR1 hR2 hR3
  have hbad_ε : Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : _root_.SimpleGraph (Fin n) |
          (1 + ε) * ((n : ℝ) / (κ_star * Real.log (n : ℝ))) <
            ((G.improperChromaticNumber (t n)).toNat : ℝ)})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbad_zero
    filter_upwards [hL_top.eventually_gt_atTop 1] with n hL1
    have hL_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hL1
    refine measureReal_mono (μ := G(Fin n, p)) (fun G hG ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hG ⊢
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_lt hG
  have hlim1 : Tendsto
      (fun n : ℕ ↦ 1 - (G(Fin n, p)).real
        {G : _root_.SimpleGraph (Fin n) |
          (1 + ε) * ((n : ℝ) / (κ_star * Real.log (n : ℝ))) <
            ((G.improperChromaticNumber (t n)).toNat : ℝ)})
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hbad_ε
  refine hlim1.congr fun n ↦ ?_
  symm
  have hcompl : {G : _root_.SimpleGraph (Fin n) |
      ((G.improperChromaticNumber (t n)).toNat : ℝ) ≤
        (1 + ε) * ((n : ℝ) / (κ_star * Real.log (n : ℝ)))}ᶜ =
      {G : _root_.SimpleGraph (Fin n) |
        (1 + ε) * ((n : ℝ) / (κ_star * Real.log (n : ℝ))) <
          ((G.improperChromaticNumber (t n)).toNat : ℝ)} := by
    ext G; simp [not_le]
  rw [← hcompl]
  exact probReal_eq_one_sub_compl (G(Fin n, p)) (Set.toFinite _).measurableSet

end Helpers

/-! ### 4. Main Kang–McDiarmid Theorem -/

/-- **Kang–McDiarmid asymptotic for the `t`-improper chromatic number of `G(n, p)`**: for fixed
`p ∈ (0, 1)`, `τ ≥ 0`, and `t : ℕ → ℕ` with `t n / log n → τ`, the `G(Fin n, p)`-probability
that `G.improperChromaticNumber (t n)` lies within
`(1 ± ε) * (n / (kappaRoot p τ * log n))` converges to `1` for every `ε > 0`. -/
theorem kangMcDiarmid_binomialRandom_improperChromaticNumber_aux :
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
    ∀ {τ : ℝ}, 0 ≤ τ →
    ∀ (t : ℕ → ℕ),
      Filter.Tendsto (fun n ↦ (t n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds τ) →
      ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun n ↦
          (G(Fin n, p)).real
            {G : _root_.SimpleGraph (Fin n) |
              (1 - ε) * ((n : ℝ) /
                (ProbabilityTheory.kappaRoot (p : ℝ) τ * Real.log (n : ℝ))) ≤
                ((G.improperChromaticNumber (t n)).toNat : ℝ) ∧
              ((G.improperChromaticNumber (t n)).toNat : ℝ) ≤
                (1 + ε) * ((n : ℝ) /
                (ProbabilityTheory.kappaRoot (p : ℝ) τ * Real.log (n : ℝ)))})
        Filter.atTop (nhds 1) := by
  intro p hp0 hp1 τ hτ t ht ε hε
  have hlo := tendsto_improperChromaticNumber_lower p hp0 hp1 hτ t ht hε
  have hhi : Filter.Tendsto
      (fun n ↦
        (G(Fin n, p)).real
          {G : _root_.SimpleGraph (Fin n) |
            ((G.improperChromaticNumber (t n)).toNat : ℝ) ≤
              (1 + ε) * ((n : ℝ) /
                (ProbabilityTheory.kappaRoot (p : ℝ) τ * Real.log (n : ℝ)))})
      Filter.atTop (nhds 1) := by
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · exact tendsto_improperChromaticNumber_upper_zero p hp0 hp1 t hε
    · exact tendsto_improperChromaticNumber_upper_pos p hp0 hp1 hτ_pos t ht hε
  let E_lo : ∀ n, Set (_root_.SimpleGraph (Fin n)) := fun n ↦
    {G | (1 - ε) * ((n : ℝ) /
      (ProbabilityTheory.kappaRoot (p : ℝ) τ * Real.log (n : ℝ))) ≤
      ((G.improperChromaticNumber (t n)).toNat : ℝ)}
  let E_hi : ∀ n, Set (_root_.SimpleGraph (Fin n)) := fun n ↦
    {G | ((G.improperChromaticNumber (t n)).toNat : ℝ) ≤
      (1 + ε) * ((n : ℝ) /
        (ProbabilityTheory.kappaRoot (p : ℝ) τ * Real.log (n : ℝ)))}
  have hlo_c : Tendsto (fun n ↦ (G(Fin n, p)).real (E_lo n)ᶜ) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hlo
    rw [sub_self] at h1
    refine h1.congr fun n ↦ ?_
    have heq := probReal_eq_one_sub_compl (G(Fin n, p)) (Set.toFinite (E_lo n)).measurableSet
    linarith
  have hhi_c : Tendsto (fun n ↦ (G(Fin n, p)).real (E_hi n)ᶜ) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hhi
    rw [sub_self] at h1
    refine h1.congr fun n ↦ ?_
    have heq := probReal_eq_one_sub_compl (G(Fin n, p)) (Set.toFinite (E_hi n)).measurableSet
    linarith
  have hbad_both : Tendsto (fun n ↦ (G(Fin n, p)).real (E_lo n ∩ E_hi n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using hlo_c.add hhi_c)
    rw [Set.compl_inter]
    exact measureReal_union_le _ _
  have hgood := (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_both
  rw [sub_zero] at hgood
  refine hgood.congr fun n ↦ ?_
  symm
  exact probReal_eq_one_sub_compl (G(Fin n, p))
    (Set.toFinite (E_lo n ∩ E_hi n)).measurableSet

end PaperLib.SimpleGraph
