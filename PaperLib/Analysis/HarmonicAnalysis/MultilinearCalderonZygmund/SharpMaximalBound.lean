module

public import PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund.Cotlar

import PaperLib.Analysis.Interpolation.MultilinearWeighted
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# LOPTT Pointwise Sharp Maximal Bound and Unweighted `L^p` Tail Integrability

Under standard Lean axioms, ingredients for Lerner–Ombrosi–Pérez–Torres–Trujillo (LOPTT) sharp
maximal domination
and unweighted `L^P` integrability of multilinear Calderón–Zygmund operators:

1. **Pointwise `δ`-sharp maximal domination** (`0 < δ < (m : ℝ)⁻¹`): for any `m`-linear
   Calderón–Zygmund operator `T` with constants `(A, B)`, any `f_j ∈ L_c^∞(E)`, and any Euclidean
   ball `ball c₀ R` containing `x`,
   `⨅ c : ℂ, (⨍⁻ z in ball c₀ R, ‖T f z - c‖ₑ ^ δ ∂volume) ^ δ⁻¹ ≤
     C * (A + B) * TauCeti.multilinearMaximalFunction volume f x`,
   together with the corresponding supremum-over-balls (`M_δ^♯`) bound.
2. **Unweighted `L^P` & `δ`-maximal `L^P` finiteness on `L_c^∞` inputs**: for `0 < δ < P`
   (and in particular `0 < δ < (m : ℝ)⁻¹` since `P = (∑ j, (p j)⁻¹)⁻¹ > 1 / m`),
   `eLpNorm (T f) (ENNReal.ofReal P) volume < ∞` and
   `eLpNorm (fun x ↦ (TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ δ) x) ^ δ⁻¹)
     (ENNReal.ofReal P) volume < ∞`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace MeasureTheory

section SharpMaximalAndLpFiniteness

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **LOPTT pointwise sharp maximal domination on a ball** (`0 < δ < (m : ℝ)⁻¹`): for every
`m`-linear Calderón–Zygmund operator `T` with constants `(A, B)`, every `f_j ∈ L_c^∞(E)`, and
every ball `ball c₀ R` containing `x`, there is an explicit constant `c_B : ℂ` (depending on
`T`, `K`, `f`, `c₀`, `R`) with `(⨍⁻ z in ball c₀ R, ‖T f z - c_B‖ₑ ^ δ) ^ δ⁻¹ ≤
C * (A + B) * multilinearMaximalFunction volume f x`. -/
theorem IsMultilinearCalderonZygmundOp.exists_rpow_setLAverage_ball_sub_const_le [Nontrivial E]
    (hm : 0 < m) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {q : Fin m → ℝ} (hq : ∀ j, 1 < q j)
    {δ : ℝ} (hδ : 0 < δ) (hδm : δ < (m : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ (A B : ℝ≥0) (T : (Fin m → E → ℂ) → E → ℂ)
      (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ),
      IsMultilinearCalderonZygmundOp T K A B ε₀ q →
      ∀ (f : Fin m → E → ℂ), (∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E)) →
      ∀ (x c₀ : E) {R : ℝ}, x ∈ ball c₀ R →
        ∃ c_B : ℂ, (⨍⁻ z in ball c₀ R, ‖T f z - c_B‖ₑ ^ δ ∂volume) ^ δ⁻¹ ≤
          (C : ℝ≥0∞) * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x := by
  set n := Module.finrank ℝ E
  set p : ℝ := (m * n : ℝ) + ε₀
  obtain ⟨C_kol, hC_kol⟩ :=
    IsMultilinearCalderonZygmundOp.exists_rpow_setLAverage_ball_enorm_rpow_le
      (E := E) hm ε₀ hq hδ hδm
  set C_rad : ℝ≥0∞ :=
    ENNReal.ofReal ((m : ℝ) * (4 : ℝ) ^ p) *
      ((volume : Measure E) (ball (0 : E) 1) ^ m *
        (1 + ∑' k : ℕ, ENNReal.ofReal
          ((2 : ℝ) ^ (((k + 1 : ℕ) * m * n : ℕ) : ℝ) * (1 + (2 : ℝ) ^ k) ^ (-p))))
  set C_off : ℝ≥0∞ := (2 ^ m : ℝ≥0∞) * C_rad
  set C_loc : ℝ≥0∞ := (C_kol : ℝ≥0∞) * ENNReal.ofReal ((5 : ℝ) ^ (m * n))
  set K_δ : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 + δ⁻¹)
  set C_tot : ℝ≥0∞ := K_δ * (C_loc + C_off)
  have hC_rad_lt : C_rad < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (TauCeti.radialDecay_const_lt_top (volume : Measure E) (by dsimp [p]; linarith))
  have hC_tot_lt : C_tot < ∞ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by finiteness))
      (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top,
         ENNReal.mul_lt_top (by finiteness) hC_rad_lt⟩)
  refine ⟨C_tot.toNNReal + 1, fun A B T K hT f hf x c₀ {R} hx ↦ ?_⟩
  have hC_ge : C_tot ≤ ((C_tot.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hC_tot_lt.ne]; exact le_self_add
  have hR_pos : 0 < R := pos_of_mem_ball hx
  let U : Set E := ball c₀ (5 * R)
  have hU_meas : MeasurableSet U := isOpen_ball.measurableSet
  let f₁ : Fin m → E → ℂ := fun j ↦ U.indicator (f j)
  let f₂ : Fin m → E → ℂ := fun j ↦ Uᶜ.indicator (f j)
  have hf₁_bcs : ∀ j, f₁ j ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
    fun j ↦ indicator_mem_boundedCompactSupportSubmodule (hf j) hU_meas
  have hf₂_bcs : ∀ j, f₂ j ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
    fun j ↦ indicator_mem_boundedCompactSupportSubmodule (hf j) hU_meas.compl
  let f_σ : (Fin m → Bool) → Fin m → E → ℂ := fun σ j ↦ if σ j then f₁ j else f₂ j
  have hfσ_bcs : ∀ σ j, f_σ σ j ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
    fun σ j ↦ by dsimp [f_σ]; split_ifs; exacts [hf₁_bcs j, hf₂_bcs j]
  have hfσ_le : ∀ σ j u, ‖f_σ σ j u‖ₑ ≤ ‖f j u‖ₑ := fun σ j u ↦ by
    dsimp [f_σ, f₁, f₂]; split_ifs
    · by_cases hu : u ∈ U
      · simp [indicator_of_mem hu]
      · simp [indicator_of_notMem hu]
    · by_cases hu : u ∈ Uᶜ
      · simp [indicator_of_mem hu]
      · simp [indicator_of_notMem hu]
  let c_B : ℂ := ∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
    multilinearTruncatedCZ K (2 * R) (f_σ σ) c₀
  refine ⟨c_B, ?_⟩
  have hB_pos : (volume : Measure E) (ball c₀ R) ≠ 0 :=
    (Metric.measure_ball_pos volume c₀ hR_pos).ne'
  have hB_top : (volume : Measure E) (ball c₀ R) ≠ ∞ := measure_ball_lt_top.ne
  -- Pointwise bound on `‖T f z - c_B‖ₑ` for a.e. `z ∈ ball c₀ R`
  have hpt_ae : ∀ᵐ z : E ∂volume, z ∈ ball c₀ R →
      ‖T f z - c_B‖ₑ ≤ ‖T f₁ z‖ₑ +
        C_off * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x := by
    have hσ_ae : ∀ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
        ∀ᵐ z : E ∂volume, z ∈ ball c₀ R →
          T (f_σ σ) z = multilinearTruncatedCZ K (2 * R) (f_σ σ) z := by
      intro σ hσ
      have hex_f : ∃ j₀ : Fin m, σ j₀ = false := by
        by_contra hall; push Not at hall
        exact Finset.ne_of_mem_erase hσ (funext fun k ↦ Bool.eq_false_iff.not_left.mp (hall k))
      obtain ⟨j₀, hj₀⟩ := hex_f
      refine hT.ae_eq_multilinearTruncatedCZ_of_vanish_ball (hfσ_bcs σ) (R₀ := R) (R₁ := 5 * R)
        (by positivity) (by linarith) (j₀ := j₀) fun u hu ↦ ?_
      simp [f_σ, hj₀, f₂, indicator_of_notMem (show u ∉ Uᶜ from not_not.mpr hu)]
    have hf_sum : f = fun j ↦ f₁ j + f₂ j := funext fun j ↦ funext fun u ↦ by
      dsimp [f₁, f₂]
      by_cases hu : u ∈ U
      · rw [indicator_of_mem hu, indicator_of_notMem (notMem_compl_iff.mpr hu), add_zero]
      · rw [indicator_of_notMem hu, indicator_of_mem (mem_compl hu), zero_add]
    have hbool : T f =ᵐ[volume] fun z ↦ ∑ σ : Fin m → Bool, T (f_σ σ) z := by
      conv_lhs => rw [hf_sum]
      exact hT.ae_eq_sum_bool hf₁_bcs hf₂_bcs
    filter_upwards [hbool, (ae_ball_iff (Finset.countable_toSet _)).mpr hσ_ae] with z hz_bool hz_eq
      hzB
    have hdiff_eq : T f z - c_B = T f₁ z +
        ∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
          (multilinearTruncatedCZ K (2 * R) (f_σ σ) z -
            multilinearTruncatedCZ K (2 * R) (f_σ σ) c₀) := by
      rw [hz_bool, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ true))]
      have htop_eq : T (f_σ (fun _ ↦ true)) z = T f₁ z := rfl
      have hsum_eq : ∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true), T (f_σ σ) z =
          ∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
            multilinearTruncatedCZ K (2 * R) (f_σ σ) z :=
        Finset.sum_congr rfl fun σ hσ ↦ hz_eq σ hσ hzB
      rw [htop_eq, hsum_eq, Finset.sum_sub_distrib]; dsimp [c_B]; ring
    have hsum_bound :
        ‖∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
          (multilinearTruncatedCZ K (2 * R) (f_σ σ) z -
            multilinearTruncatedCZ K (2 * R) (f_σ σ) c₀)‖ₑ ≤
          C_off * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x := by
      calc ‖∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
              (multilinearTruncatedCZ K (2 * R) (f_σ σ) z -
                multilinearTruncatedCZ K (2 * R) (f_σ σ) c₀)‖ₑ
          ≤ ∑ σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
              ‖multilinearTruncatedCZ K (2 * R) (f_σ σ) z -
                multilinearTruncatedCZ K (2 * R) (f_σ σ) c₀‖ₑ :=
            eNorm_sum_le _ _
        _ ≤ ∑ _σ ∈ Finset.univ.erase (fun _ : Fin m ↦ true),
              C_rad * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x := by
            refine Finset.sum_le_sum fun σ hσ ↦ ?_
            have hex_f : ∃ j₀ : Fin m, σ j₀ = false := by
              by_contra hall; push Not at hall
              exact Finset.ne_of_mem_erase hσ
                (funext fun k ↦ Bool.eq_false_iff.not_left.mp (hall k))
            obtain ⟨j₀, hj₀⟩ := hex_f
            have hxz : ‖x - c₀‖ ≤ R := by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hx).le
            have hzc : ‖z - c₀‖ ≤ R := by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hzB).le
            rw [← eNorm_neg, neg_sub]
            exact enorm_sub_multilinearTruncatedCZ_le_multilinearMaximalFunction hT.2.1 hf
              (hfσ_bcs σ) (hfσ_le σ) (c₀ := c₀) (R₀ := R) (R₁ := 5 * R) (δ := R)
              hR_pos (by linarith) hxz (mem_ball_self hR_pos) hzB
              (by rw [norm_sub_rev]; exact hzc) (by linarith) (j₀ := j₀)
              (fun u hu ↦ by
                simp [f_σ, hj₀, f₂, indicator_of_notMem (show u ∉ Uᶜ from not_not.mpr hu)])
        _ ≤ C_off * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
            refine mul_le_mul_left (mul_le_mul_left ?_ _) _
            have hcard : (Finset.univ.erase (fun _ : Fin m ↦ true)).card ≤ 2 ^ m :=
              (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by simp)
            exact mul_le_mul_left (by exact_mod_cast hcard) _
    rw [hdiff_eq]
    exact (eNorm_add_le _ _).trans (add_le_add le_rfl hsum_bound)
  -- Local term `(⨍⁻ z in ball c₀ R, ‖T f₁ z‖ₑ ^ δ) ^ δ⁻¹ ≤ C_loc * (A + B) * M f x`
  have hloc_bound : (⨍⁻ z in ball c₀ R, ‖T f₁ z‖ₑ ^ δ ∂volume) ^ δ⁻¹ ≤
      C_loc * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x := by
    have hkol := hC_kol A B T K hT f₁ hf₁_bcs c₀ hR_pos
    have hvol_ratio : (volume : Measure E) U / (volume : Measure E) (ball c₀ R) =
        ENNReal.ofReal ((5 : ℝ) ^ n) := by
      rw [Measure.addHaar_ball_of_pos (volume : Measure E) c₀ (by positivity),
        Measure.addHaar_ball_of_pos (volume : Measure E) c₀ hR_pos,
        mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc,
        ENNReal.mul_div_cancel_right (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (Metric.measure_ball_pos volume (0 : E) one_pos).ne')
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)]
    have hprod_f1_le : (∏ j : Fin m, ((volume (ball c₀ R))⁻¹ * ∫⁻ y, ‖f₁ j y‖ₑ ∂volume)) ≤
        ENNReal.ofReal ((5 : ℝ) ^ (m * n)) * TauCeti.multilinearMaximalFunction volume f x := by
      have hxU : x ∈ U := mem_ball.mpr ((mem_ball.mp hx).trans (by linarith))
      have hU_pos : (volume : Measure E) U ≠ 0 :=
        (Metric.measure_ball_pos volume c₀ (by positivity)).ne'
      have hU_top : (volume : Measure E) U ≠ ∞ := measure_ball_lt_top.ne
      have hstep_j : ∀ j : Fin m, (volume (ball c₀ R))⁻¹ * ∫⁻ y, ‖f₁ j y‖ₑ ∂volume =
          ENNReal.ofReal ((5 : ℝ) ^ n) * ⨍⁻ y in U, ‖f j y‖ₑ ∂volume := fun j ↦ by
        have hint_eq : ∫⁻ y, ‖f₁ j y‖ₑ ∂volume = ∫⁻ y in U, ‖f j y‖ₑ ∂volume := by
          rw [← lintegral_indicator hU_meas]
          exact lintegral_congr fun u ↦ by by_cases hu : u ∈ U <;> simp [f₁, hu]
        rw [hint_eq, ← hvol_ratio, setLAverage_eq, div_eq_mul_inv, div_eq_mul_inv]
        calc (volume (ball c₀ R))⁻¹ * ∫⁻ y in U, ‖f j y‖ₑ ∂volume
            = (volume U * (volume U)⁻¹) * (volume (ball c₀ R))⁻¹ *
                ∫⁻ y in U, ‖f j y‖ₑ ∂volume := by
              rw [ENNReal.mul_inv_cancel hU_pos hU_top, one_mul]
          _ = volume U * (volume (ball c₀ R))⁻¹ *
                ((∫⁻ y in U, ‖f j y‖ₑ ∂volume) * (volume U)⁻¹) := by ring
      simp_rw [hstep_j, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm n m]
      gcongr
      exact TauCeti.prod_setLAverage_le_multilinearMaximalFunction volume f hxU
    calc (⨍⁻ z in ball c₀ R, ‖T f₁ z‖ₑ ^ δ ∂volume) ^ δ⁻¹
        ≤ (C_kol : ℝ≥0∞) * ((A : ℝ≥0∞) + B) *
            ∏ j : Fin m, ((volume (ball c₀ R))⁻¹ * ∫⁻ y, ‖f₁ j y‖ₑ ∂volume) := hkol
      _ ≤ (C_kol : ℝ≥0∞) * ((A : ℝ≥0∞) + B) *
            (ENNReal.ofReal ((5 : ℝ) ^ (m * n)) *
              TauCeti.multilinearMaximalFunction volume f x) := by gcongr
      _ = C_loc * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x := by
          dsimp [C_loc]; ring
  -- Average over `ball c₀ R`
  have hB_ne0 : NeZero ((volume : Measure E).restrict (ball c₀ R)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hB_pos⟩
  have hB_fin : IsFiniteMeasure ((volume : Measure E).restrict (ball c₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set M_off : ℝ≥0∞ := C_off * (A : ℝ≥0∞) * TauCeti.multilinearMaximalFunction volume f x
  have havg_le : ⨍⁻ z in ball c₀ R, ‖T f z - c_B‖ₑ ^ δ ∂volume ≤
      (2 : ℝ≥0∞) ^ δ * ((⨍⁻ z in ball c₀ R, ‖T f₁ z‖ₑ ^ δ ∂volume) + M_off ^ δ) := by
    have hae_rpow : ∀ᵐ z : E ∂(volume.restrict (ball c₀ R)),
        ‖T f z - c_B‖ₑ ^ δ ≤ (2 : ℝ≥0∞) ^ δ * (‖T f₁ z‖ₑ ^ δ + M_off ^ δ) := by
      filter_upwards [ae_restrict_of_ae hpt_ae, ae_restrict_mem isOpen_ball.measurableSet] with
        z hz hzB
      exact (ENNReal.rpow_le_rpow (hz hzB) hδ.le).trans
        (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hδ.le)
    refine (laverage_mono_ae hae_rpow).trans_eq ?_
    rw [TauCeti.laverage_const_mul (ENNReal.rpow_ne_top_of_nonneg hδ.le (by finiteness)),
      setLAverage_eq, lintegral_add_right (fun z ↦ ‖T f₁ z‖ₑ ^ δ) measurable_const,
      ENNReal.add_div, ← setLAverage_eq, ← setLAverage_eq,
      laverage_const (volume.restrict (ball c₀ R)) (M_off ^ δ)]
  have hA_le : (A : ℝ≥0∞) ≤ (A : ℝ≥0∞) + B := le_self_add
  have hM_off_le :
      M_off ≤ C_off * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x := by
    dsimp [M_off]; gcongr
  calc (⨍⁻ z in ball c₀ R, ‖T f z - c_B‖ₑ ^ δ ∂volume) ^ δ⁻¹
      ≤ ((2 : ℝ≥0∞) ^ δ * ((⨍⁻ z in ball c₀ R, ‖T f₁ z‖ₑ ^ δ ∂volume) + M_off ^ δ)) ^ δ⁻¹ :=
        ENNReal.rpow_le_rpow havg_le (inv_nonneg.mpr hδ.le)
    _ = 2 * ((⨍⁻ z in ball c₀ R, ‖T f₁ z‖ₑ ^ δ ∂volume) + M_off ^ δ) ^ δ⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hδ.le), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hδ.ne', ENNReal.rpow_one]
    _ ≤ 2 * ((2 : ℝ≥0∞) ^ δ⁻¹ * ((⨍⁻ z in ball c₀ R, ‖T f₁ z‖ₑ ^ δ ∂volume) ^ δ⁻¹ +
          (M_off ^ δ) ^ δ⁻¹)) := by
        gcongr; exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ (inv_nonneg.mpr hδ.le)
    _ = K_δ * ((⨍⁻ z in ball c₀ R, ‖T f₁ z‖ₑ ^ δ ∂volume) ^ δ⁻¹ + M_off) := by
        dsimp [K_δ]
        rw [← mul_assoc, ENNReal.rpow_add _ _ two_ne_zero (by finiteness), ENNReal.rpow_one,
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hδ.ne', ENNReal.rpow_one]
    _ ≤ K_δ * (C_loc * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x +
          C_off * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x) := by
        exact mul_le_mul_right (add_le_add hloc_bound hM_off_le) K_δ
    _ = C_tot * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x := by
        dsimp [C_tot]; ring
    _ ≤ _ := by gcongr

/-- **Pointwise `δ`-sharp maximal bound** (`0 < δ < (m : ℝ)⁻¹`): for every `x : E`,
`⨆ (c₀ : E) (R : ℝ) (_ : x ∈ ball c₀ R), ⨅ c : ℂ, (⨍⁻ z in ball c₀ R, ‖T f z - c‖ₑ ^ δ) ^ δ⁻¹ ≤
C * (A + B) * TauCeti.multilinearMaximalFunction volume f x`. -/
theorem IsMultilinearCalderonZygmundOp.exists_sharpMaximal_le [Nontrivial E]
    (hm : 0 < m) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {q : Fin m → ℝ} (hq : ∀ j, 1 < q j)
    {δ : ℝ} (hδ : 0 < δ) (hδm : δ < (m : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ (A B : ℝ≥0) (T : (Fin m → E → ℂ) → E → ℂ)
      (K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ),
      IsMultilinearCalderonZygmundOp T K A B ε₀ q →
      ∀ (f : Fin m → E → ℂ), (∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E)) →
      ∀ x : E,
        (⨆ (c₀ : E) (R : ℝ) (_ : x ∈ ball c₀ R),
          ⨅ c : ℂ, (⨍⁻ z in ball c₀ R, ‖T f z - c‖ₑ ^ δ ∂volume) ^ δ⁻¹) ≤
          (C : ℝ≥0∞) * ((A : ℝ≥0∞) + B) * TauCeti.multilinearMaximalFunction volume f x := by
  obtain ⟨C, hC⟩ :=
    IsMultilinearCalderonZygmundOp.exists_rpow_setLAverage_ball_sub_const_le (E := E) hm hε₀ hq hδ
      hδm
  refine ⟨C, fun A B T K hT f hf x ↦ iSup₂_le fun c₀ R ↦ iSup_le fun hx ↦ ?_⟩
  obtain ⟨c_B, hcB⟩ := hC A B T K hT f hf x c₀ hx
  exact (iInf_le _ c_B).trans hcB

/-- **Unweighted `L^P` membership and finiteness** of `T f` on bounded compactly supported
inputs `f_j ∈ L_c^∞(E)`, where `P = (∑ j, (q j)⁻¹)⁻¹` is the target exponent of
`IsMultilinearCalderonZygmundOp T K A B ε₀ q`. -/
theorem IsMultilinearCalderonZygmundOp.memLp_apply
    {T : (Fin m → E → ℂ) → E → ℂ} {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ}
    (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    {f : Fin m → E → ℂ} (hf : ∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E)) :
    MemLp (T f) (ENNReal.ofReal (∑ j : Fin m, (q j)⁻¹)⁻¹) volume := by
  have hq : ∀ j, 1 < q j := hT.2.2.1
  have hlt : eLpNorm (T f) (ENNReal.ofReal (∑ j : Fin m, (q j)⁻¹)⁻¹) volume < ∞ := by
    refine (hT.2.2.2.2.2.2.2 f hf).trans_lt ?_
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.prod_lt_top fun j _ ↦ ?_)
    exact (memLp_of_mem_boundedCompactSupportSubmodule (volume : Measure E) (hf j)
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans (hq j))).ne').eLpNorm_lt_top
  exact hlt

/-- **Unweighted `L^P` finiteness of the `δ`-maximal function `M_δ(T f)`** on bounded compactly
supported inputs (`0 < δ < P = (∑ j, (q j)⁻¹)⁻¹`), via Hardy–Littlewood maximal boundedness on
`L^{P / δ}(volume)`. -/
theorem IsMultilinearCalderonZygmundOp.eLpNorm_rpow_uncenteredMaximalFunction_lt_top
    {T : (Fin m → E → ℂ) → E → ℂ} {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ}
    (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    {f : Fin m → E → ℂ} (hf : ∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E))
    {δ : ℝ} (hδ : 0 < δ) (hδP : δ < (∑ j : Fin m, (q j)⁻¹)⁻¹) :
    eLpNorm (fun x ↦
        (TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ δ) x) ^ δ⁻¹)
      (ENNReal.ofReal (∑ j : Fin m, (q j)⁻¹)⁻¹) volume < ∞ := by
  set P : ℝ := (∑ j : Fin m, (q j)⁻¹)⁻¹
  have hP_pos : 0 < P := hδ.trans hδP
  have hP_ne0 : ENNReal.ofReal P ≠ 0 := (ENNReal.ofReal_pos.mpr hP_pos).ne'
  have hP_ne_top : ENNReal.ofReal P ≠ ∞ := ENNReal.ofReal_ne_top
  have hTf_lp : MemLp (T f) (ENNReal.ofReal P) volume := hT.memLp_apply hf
  have hTf_lt : eLpNorm (T f) (ENNReal.ofReal P) volume < ∞ := hTf_lp.eLpNorm_lt_top
  let g : E → ℝ≥0∞ := fun y ↦ ‖T f y‖ₑ ^ δ
  have hg_meas : AEMeasurable (fun y ↦ ‖g y‖ₑ) volume := by
    simpa only [eNorm_eq_self] using (hT.2.2.2.1 f hf).aemeasurable.eNorm.pow_const δ
  set q_exp : ℝ := P / δ
  have hq_gt1 : 1 < q_exp := (one_lt_div hδ).mpr hδP
  have hq_pos : 0 < q_exp := zero_lt_one.trans hq_gt1
  have hq_ne0 : ENNReal.ofReal q_exp ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hq_ne_top : ENNReal.ofReal q_exp ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_gt1_enn : 1 < ENNReal.ofReal q_exp := ENNReal.one_lt_ofReal.mpr hq_gt1
  have hg_lp : eLpNorm g (ENNReal.ofReal q_exp) volume < ∞ := by
    have hpow := eLpNorm_eNorm_rpow (T f) (μ := (volume : Measure E)) (p := ENNReal.ofReal q_exp)
      (hT.2.2.2.1 f hf) hδ
    have hmul_eq : ENNReal.ofReal q_exp * ENNReal.ofReal δ = ENNReal.ofReal P := by
      rw [← ENNReal.ofReal_mul hq_pos.le, div_mul_cancel₀ P hδ.ne']
    rw [hmul_eq] at hpow
    have h_eq : eLpNorm g (ENNReal.ofReal q_exp) volume =
        eLpNorm (‖T f ·‖ₑ ^ δ) (ENNReal.ofReal q_exp) volume := rfl
    rw [h_eq, hpow]
    exact ENNReal.rpow_lt_top_of_nonneg hδ.le hTf_lt.ne
  have hM_centered : eLpNorm (TauCeti.maximalFunction volume g) (ENNReal.ofReal q_exp) volume < ∞ :=
    TauCeti.eLpNorm_maximalFunction_lt_top volume hg_meas hg_lp.ne hq_gt1_enn
  have hM_unc_le : ∀ x : E,
      TauCeti.uncenteredMaximalFunction volume g x ≤
        2 ^ Module.finrank ℝ E * TauCeti.maximalFunction volume g x :=
    fun x ↦ TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction volume g x
  have hM_unc_lt :
      eLpNorm (TauCeti.uncenteredMaximalFunction volume g) (ENNReal.ofReal q_exp) volume < ∞ := by
    have hmeas_unc : AEStronglyMeasurable (TauCeti.uncenteredMaximalFunction volume g) volume :=
      (TauCeti.measurable_uncenteredMaximalFunction volume g).aestronglyMeasurable
    have hle : eLpNorm (TauCeti.uncenteredMaximalFunction volume g) (ENNReal.ofReal q_exp) volume ≤
        (2 ^ Module.finrank ℝ E : ℝ≥0∞) *
          eLpNorm (TauCeti.maximalFunction volume g) (ENNReal.ofReal q_exp) volume := by
      calc eLpNorm (TauCeti.uncenteredMaximalFunction volume g) (ENNReal.ofReal q_exp) volume
          ≤ eLpNorm (fun x ↦
              ((2 ^ Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞) *
                TauCeti.maximalFunction volume g x) (ENNReal.ofReal q_exp) volume :=
            eLpNorm_mono_eNorm hmeas_unc fun x ↦ by
              simpa only [eNorm_eq_self, ENNReal.coe_pow, ENNReal.coe_ofNat] using hM_unc_le x
        _ = (2 ^ Module.finrank ℝ E : ℝ≥0∞) *
              eLpNorm (TauCeti.maximalFunction volume g) (ENNReal.ofReal q_exp) volume := by
            have hsmul := eLpNorm_const_mul_ennreal (c := (2 ^ Module.finrank ℝ E : ℝ≥0))
              (f := TauCeti.maximalFunction volume g) (p := ENNReal.ofReal q_exp) (μ := volume)
              (TauCeti.measurable_maximalFunction volume g).aestronglyMeasurable
            simpa only [ENNReal.coe_pow, ENNReal.coe_ofNat] using hsmul
    exact hle.trans_lt (ENNReal.mul_lt_top (by finiteness) hM_centered)
  -- Take `δ⁻¹`-th power back from `L^{P / δ}` to `L^P`
  have hmeas_final : AEStronglyMeasurable
      (fun x ↦ (TauCeti.uncenteredMaximalFunction volume g x) ^ δ⁻¹) volume :=
    ((TauCeti.measurable_uncenteredMaximalFunction volume g).pow_const δ⁻¹).aestronglyMeasurable
  have hmeas_unc : AEStronglyMeasurable (TauCeti.uncenteredMaximalFunction volume g) volume :=
    (TauCeti.measurable_uncenteredMaximalFunction volume g).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP_ne0 hP_ne_top hmeas_final,
    ENNReal.toReal_ofReal hP_pos.le, one_div]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_ne_top hmeas_unc,
    ENNReal.toReal_ofReal hq_pos.le, one_div] at hM_unc_lt
  have hint_lt : ∫⁻ x, ‖TauCeti.uncenteredMaximalFunction volume g x‖ₑ ^ q_exp ∂volume < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hq_pos)).mp hM_unc_lt
  have hint_eq : (∫⁻ x, ‖(TauCeti.uncenteredMaximalFunction volume g x) ^ δ⁻¹‖ₑ ^ P ∂volume) =
      ∫⁻ x, ‖TauCeti.uncenteredMaximalFunction volume g x‖ₑ ^ q_exp ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    simp only [eNorm_eq_self]
    rw [← ENNReal.rpow_mul, inv_mul_eq_div]
  rw [hint_eq]
  exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hP_pos.le) hint_lt.ne

/-- Corollary: for `0 < δ < (m : ℝ)⁻¹` and `1 < q j`, we automatically have
`δ < (∑ j, (q j)⁻¹)⁻¹`, so `M_δ(T f) ∈ L^P(volume)` for all `f_j ∈ L_c^∞(E)`. -/
theorem IsMultilinearCalderonZygmundOp.eLpNorm_rpow_uncenteredMaximalFunction_lt_top_of_lt_inv
    (hm : 0 < m)
    {T : (Fin m → E → ℂ) → E → ℂ} {K : PiLp 2 (fun _ : Fin m ↦ E) → ℂ}
    {A B : ℝ≥0} {ε₀ : ℝ} {q : Fin m → ℝ}
    (hT : IsMultilinearCalderonZygmundOp T K A B ε₀ q)
    {f : Fin m → E → ℂ} (hf : ∀ j, f j ∈ boundedCompactSupportSubmodule (volume : Measure E))
    {δ : ℝ} (hδ : 0 < δ) (hδm : δ < (m : ℝ)⁻¹) :
    eLpNorm (fun x ↦
        (TauCeti.uncenteredMaximalFunction volume (fun y ↦ ‖T f y‖ₑ ^ δ) x) ^ δ⁻¹)
      (ENNReal.ofReal (∑ j : Fin m, (q j)⁻¹)⁻¹) volume < ∞ := by
  have hsum_pos : 0 < ∑ j : Fin m, (q j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (zero_lt_one.trans (hT.2.2.1 j)))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ j : Fin m, (q j)⁻¹ < m := by
    calc ∑ j : Fin m, (q j)⁻¹
        < ∑ _ : Fin m, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty
          ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j _ ↦ inv_lt_one_of_one_lt₀ (hT.2.2.1 j)
      _ = m := by simp
  have hminv_lt : (m : ℝ)⁻¹ < (∑ j : Fin m, (q j)⁻¹)⁻¹ :=
    (inv_lt_inv₀ (Nat.cast_pos.mpr hm) hsum_pos).mpr hsum_lt
  exact hT.eLpNorm_rpow_uncenteredMaximalFunction_lt_top hf hδ (hδm.trans hminv_lt)

end SharpMaximalAndLpFiniteness

end MeasureTheory
