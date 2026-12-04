module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussKernel
public import PaperLib.Dynamics.NilfactorGowers.ContPolyDecay
public import PaperLib.Dynamics.NilfactorGowers.MajorArcApprox

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Unified Vector-Valued $L^p(\ell^2)$ Bounds for Probability-Measure Convolutions

Unified vector-valued $L^p(\ell^2)$ bounds (`eLpNorm_sq_convAvgAdj_le_of_convMax`,
`eLpNorm_sq_convAvg_le_of_convMax_gt_two`, `eLpNorm_sq_convAvg_le_of_convMax_lt_two`)
for arbitrary families of probability-measure convolution averages, specialized to
`contPolyAvg` and `anisoGaussAvg`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

open MeasureTheory.ContinuousPolyVar MeasureTheory.IonescuWainger MeasureTheory.MajorArcApprox
  PaperLib.Dynamics.NilfactorGowers

namespace MeasureTheory.ContPolyCurve

public section

/-! ### 2. Unified Vector-Valued $L^p(\ell^2)$ Bounds for Probability-Measure Convolutions -/

/-- Forward convolution average against a measure $\nu$ on $\mathbb{R}^d$. -/
noncomputable def convAvg {d : ℕ} (ν : Measure (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ y : Fin d → ℝ, F (x + y) ∂ν

/-- Adjoint (reflected) convolution average against a measure $\nu$ on $\mathbb{R}^d$. -/
noncomputable def convAvgAdj {d : ℕ} (ν : Measure (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ y : Fin d → ℝ, F (x - y) ∂ν

/-- Maximal operator for a family of convolution measures $\nu_k$ on $\mathbb{R}^d$. -/
noncomputable def convMax {d : ℕ} (ν : ℕ → Measure (Fin d → ℝ))
    (w : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ∫⁻ y : Fin d → ℝ, w (x + y) ∂(ν k)

@[simp]
theorem convAvg_zero {d : ℕ} (ν : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    convAvg ν (0 : (Fin d → ℝ) → ℂ) x = 0 := by simp [convAvg]

@[simp]
theorem convAvgAdj_zero {d : ℕ} (ν : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    convAvgAdj ν (0 : (Fin d → ℝ) → ℂ) x = 0 := by simp [convAvgAdj]

@[simp]
theorem convMax_zero {d : ℕ} (ν : ℕ → Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    convMax ν (0 : (Fin d → ℝ) → ℝ≥0∞) x = 0 := by simp [convMax]

theorem measurable_convAvg {d : ℕ} (ν : Measure (Fin d → ℝ)) [SFinite ν]
    {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) : Measurable (convAvg ν F) := by
  have hm : StronglyMeasurable (Function.uncurry fun (x y : Fin d → ℝ) ↦ F (x + y)) :=
    (hF.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  exact hm.integral_prod_right.measurable

theorem measurable_convAvgAdj {d : ℕ} (ν : Measure (Fin d → ℝ)) [SFinite ν]
    {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) : Measurable (convAvgAdj ν F) := by
  have hm : StronglyMeasurable (Function.uncurry fun (x y : Fin d → ℝ) ↦ F (x - y)) :=
    (hF.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact hm.integral_prod_right.measurable

theorem measurable_convMax {d : ℕ} (ν : ℕ → Measure (Fin d → ℝ)) [∀ k, SFinite (ν k)]
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : Measurable w) : Measurable (convMax ν w) :=
  Measurable.iSup fun _ ↦
    Measurable.lintegral_prod_right' (hw.comp (measurable_fst.add measurable_snd))

private lemma enorm_convAvgAdj_rpow_le {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 1 ≤ r) {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) (x : Fin d → ℝ) :
    ‖convAvgAdj ν F x‖ₑ ^ r ≤ ∫⁻ y : Fin d → ℝ, ‖F (x - y)‖ₑ ^ r ∂ν := by
  have h1 : ‖convAvgAdj ν F x‖ₑ ≤ ∫⁻ y : Fin d → ℝ, ‖F (x - y)‖ₑ ∂ν :=
    eNorm_integral_le_lintegral_eNorm _
  have hmeas : Measurable fun y : Fin d → ℝ ↦ ‖F (x - y)‖ₑ :=
    hF.eNorm.comp (measurable_const.sub measurable_id)
  have hjens : (∫⁻ y : Fin d → ℝ, ‖F (x - y)‖ₑ ∂ν) ^ r ≤
      ∫⁻ y : Fin d → ℝ, ‖F (x - y)‖ₑ ^ r ∂ν := by
    rcases eq_or_lt_of_le hr with rfl | hgt
    · simp
    · set r' : ℝ := r / (r - 1)
      have hr_conj : r.HolderConjugate r' := by
        rw [Real.holderConjugate_iff]
        refine ⟨hgt, ?_⟩
        dsimp only [r']
        have hsub : r - 1 ≠ 0 := by linarith
        field_simp [hgt.ne', hsub]; ring
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hr_conj hmeas.aemeasurable
        (aemeasurable_const : AEMeasurable (fun _ : Fin d → ℝ ↦ (1 : ℝ≥0∞)) ν)
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hhold
      have hpow := ENNReal.rpow_le_rpow hhold (by linarith : 0 ≤ r)
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one] at hpow
  exact (ENNReal.rpow_le_rpow h1 (by linarith)).trans hjens

private lemma lintegral_enorm_convAvg_rpow_le {d : ℕ} (ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p) {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) :
    ∫⁻ x : Fin d → ℝ, ‖convAvg ν F x‖ₑ ^ p ≤ ∫⁻ x : Fin d → ℝ, ‖F x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ x : Fin d → ℝ, ‖convAvg ν F x‖ₑ ^ p ≤ ∫⁻ y : Fin d → ℝ, ‖F (x + y)‖ₑ ^ p ∂ν := by
    intro x
    have h1 : ‖convAvg ν F x‖ₑ ≤ ∫⁻ y : Fin d → ℝ, ‖F (x + y)‖ₑ ∂ν :=
      eNorm_integral_le_lintegral_eNorm _
    rcases eq_or_lt_of_le hp with rfl | hgt
    · simpa using h1
    · set p' : ℝ := p / (p - 1)
      have hp_conj : p.HolderConjugate p' := by
        rw [Real.holderConjugate_iff]
        refine ⟨hgt, ?_⟩
        dsimp only [p']
        have hsub : p - 1 ≠ 0 := by linarith
        field_simp [hp0.ne', hsub]; ring
      have hmeas : Measurable fun y : Fin d → ℝ ↦ ‖F (x + y)‖ₑ :=
        hF.eNorm.comp (measurable_const.add measurable_id)
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp_conj hmeas.aemeasurable
        (aemeasurable_const : AEMeasurable (fun _ : Fin d → ℝ ↦ (1 : ℝ≥0∞)) ν)
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hhold
      have hpow := ENNReal.rpow_le_rpow (h1.trans hhold) hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  calc ∫⁻ x : Fin d → ℝ, ‖convAvg ν F x‖ₑ ^ p
      ≤ ∫⁻ x : Fin d → ℝ, ∫⁻ y : Fin d → ℝ, ‖F (x + y)‖ₑ ^ p ∂ν := lintegral_mono hpt
    _ = ∫⁻ y : Fin d → ℝ, (∫⁻ x : Fin d → ℝ, ‖F (x + y)‖ₑ ^ p) ∂ν :=
        lintegral_lintegral_swap ((hF.eNorm.pow_const p).comp
          (measurable_fst.add measurable_snd)).aemeasurable
    _ = ∫⁻ _ : Fin d → ℝ, (∫⁻ u : Fin d → ℝ, ‖F u‖ₑ ^ p) ∂ν := by
        refine lintegral_congr fun y ↦ lintegral_add_right_eq_self (fun u ↦ ‖F u‖ₑ ^ p) y
    _ = ∫⁻ u : Fin d → ℝ, ‖F u‖ₑ ^ p := by simp

private lemma lintegral_enorm_convAvgAdj_rpow_le {d : ℕ} (ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p) {F : (Fin d → ℝ) → ℂ} (hF : Measurable F) :
    ∫⁻ x : Fin d → ℝ, ‖convAvgAdj ν F x‖ₑ ^ p ≤ ∫⁻ x : Fin d → ℝ, ‖F x‖ₑ ^ p := by
  calc ∫⁻ x : Fin d → ℝ, ‖convAvgAdj ν F x‖ₑ ^ p
      ≤ ∫⁻ x : Fin d → ℝ, ∫⁻ y : Fin d → ℝ, ‖F (x - y)‖ₑ ^ p ∂ν :=
        lintegral_mono fun x ↦ enorm_convAvgAdj_rpow_le ν hp hF x
    _ = ∫⁻ y : Fin d → ℝ, (∫⁻ x : Fin d → ℝ, ‖F (x - y)‖ₑ ^ p) ∂ν :=
        lintegral_lintegral_swap ((hF.eNorm.pow_const p).comp
          (measurable_fst.sub measurable_snd)).aemeasurable
    _ = ∫⁻ _ : Fin d → ℝ, (∫⁻ u : Fin d → ℝ, ‖F u‖ₑ ^ p) ∂ν := by
        refine lintegral_congr fun y ↦ lintegral_sub_right_eq_self (fun u ↦ ‖F u‖ₑ ^ p) y
    _ = ∫⁻ u : Fin d → ℝ, ‖F u‖ₑ ^ p := by simp

/-- Vector-valued $L^q(\ell^2)$ bound ($2 < q < \infty$) for adjoint convolution averages
`convAvgAdj (ν k)` from the $L^{q/(q-2)}$ maximal bound on `convMax ν`. -/
theorem eLpNorm_sq_convAvgAdj_le_of_convMax {d : ℕ} (ν : ℕ → Measure (Fin d → ℝ))
    [∀ k, IsProbabilityMeasure (ν k)] {q : ℝ} (hq : 2 < q) {Cmax : ℝ≥0}
    (hmax : ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (convMax ν w) (ENNReal.ofReal (q / (q - 2))) volume ≤
        (Cmax : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal (q / (q - 2))) volume)
    {K : ℕ} (h : Fin K → (Fin d → ℝ) → ℂ) (hh_m : ∀ k, Measurable (h k))
    (hh_Lp : ∀ k, MemLp (h k) (ENNReal.ofReal q) volume) :
    eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖convAvgAdj (ν k.1) (h k) x‖ ^ 2))
        (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (Real.sqrt (Cmax : ℝ)) *
        eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖h k x‖ ^ 2)) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  set r : ℝ := q / 2
  set r' : ℝ := q / (q - 2)
  have hr1 : 1 < r := by dsimp only [r]; linarith
  have hr0 : 0 < r := by linarith
  have hr'0 : 0 < r' := div_pos hq0 (by linarith)
  have hconj : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr1, ?_⟩
    dsimp only [r, r']
    have hsub : q - 2 ≠ 0 := by linarith
    field_simp [hq0.ne', hsub]; ring
  set U : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ ∑ k : Fin K, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ (2 : ℝ)
  set H : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ ∑ k : Fin K, ‖h k x‖ₑ ^ (2 : ℝ)
  have hU_m : Measurable U :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_convAvgAdj (ν k.1) (hh_m k)).eNorm.pow_const 2
  have hH_m : Measurable H :=
    Finset.measurable_sum _ fun k _ ↦ (hh_m k).eNorm.pow_const 2
  have hU_fin : ∫⁻ x : Fin d → ℝ, U x ^ r < ⊤ := by
    have hpt : ∀ x : Fin d → ℝ, U x ^ r ≤
        (K : ℝ≥0∞) ^ r * ∑ k : Fin K, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ q := fun x ↦ by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp [U, ENNReal.zero_rpow_of_pos hr0]
      · have hle : U x ≤ (K : ℝ≥0∞) *
            ⨆ k : Fin K, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ (2 : ℝ) := by
          calc U x ≤ ∑ _k : Fin K, ⨆ j : Fin K, ‖convAvgAdj (ν j.1) (h j) x‖ₑ ^ (2 : ℝ) :=
                Finset.sum_le_sum fun k _ ↦ le_iSup (fun j : Fin K ↦
                  ‖convAvgAdj (ν j.1) (h j) x‖ₑ ^ (2 : ℝ)) k
            _ = (K : ℝ≥0∞) * ⨆ j : Fin K, ‖convAvgAdj (ν j.1) (h j) x‖ₑ ^ (2 : ℝ) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        calc U x ^ r
            ≤ ((K : ℝ≥0∞) * ⨆ k : Fin K, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ (2 : ℝ)) ^ r :=
              ENNReal.rpow_le_rpow hle hr0.le
          _ = (K : ℝ≥0∞) ^ r * (⨆ k : Fin K, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ (2 : ℝ)) ^ r :=
              ENNReal.mul_rpow_of_nonneg _ _ hr0.le
          _ ≤ (K : ℝ≥0∞) ^ r * ∑ k : Fin K, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ q := by
              gcongr
              have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
              obtain ⟨k₀, hk₀⟩ := Finite.exists_max
                (fun k : Fin K ↦ ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ (2 : ℝ))
              have hsup : (⨆ k : Fin K, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ (2 : ℝ)) =
                  ‖convAvgAdj (ν k₀.1) (h k₀) x‖ₑ ^ (2 : ℝ) :=
                ciSup_eq_of_forall_le_of_forall_lt_exists_gt hk₀ fun _ hw ↦ ⟨k₀, hw⟩
              rw [hsup, ← ENNReal.rpow_mul, show (2 : ℝ) * r = q by dsimp only [r]; ring]
              exact Finset.single_le_sum (f := fun k : Fin K ↦ ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ q)
                (fun _ _ ↦ zero_le) (Finset.mem_univ k₀)
    calc ∫⁻ x : Fin d → ℝ, U x ^ r
        ≤ ∫⁻ x : Fin d → ℝ, (K : ℝ≥0∞) ^ r * ∑ k : Fin K, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ q :=
          lintegral_mono hpt
      _ = (K : ℝ≥0∞) ^ r * ∑ k : Fin K, ∫⁻ x : Fin d → ℝ, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ q := by
          rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hr0.le (ENNReal.natCast_ne_top K)),
            lintegral_finsetSum _ fun k _ ↦
              (measurable_convAvgAdj (ν k.1) (hh_m k)).eNorm.pow_const q]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg hr0.le (ENNReal.natCast_ne_top K))
            (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_)
          have hle := lintegral_enorm_convAvgAdj_rpow_le (ν k.1)
            (by linarith : (1 : ℝ) ≤ q) (hh_m k)
          have hlt := (hh_Lp k).eLpNorm_lt_top
          rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
            (hh_m k).aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
            ENNReal.toReal_ofReal hq0.le] at hlt
          exact lt_of_le_of_lt hle ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq0)).mp hlt)
  set W : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ U x ^ (r - 1)
  have hW_m : Measurable W := hU_m.pow_const (r - 1)
  have hWr' : ∀ x : Fin d → ℝ, W x ^ r' = U x ^ r := fun x ↦ by
    dsimp only [W]; rw [← ENNReal.rpow_mul]; congr 1
    dsimp only [r, r']
    have hsub : q - 2 ≠ 0 := by linarith
    field_simp [hsub]
  have hUW : ∀ x : Fin d → ℝ, U x ^ r = U x * W x := fun x ↦ by
    dsimp only [W]
    conv_lhs =>
      rw [show r = 1 + (r - 1) by ring,
        ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
  have hmax_W : (∫⁻ x : Fin d → ℝ, convMax ν W x ^ r') ^ (1 / r') ≤
      (Cmax : ℝ≥0∞) * (∫⁻ x : Fin d → ℝ, U x ^ r) ^ (1 / r') := by
    have hm := hmax W hW_m
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hr'0).ne' ENNReal.ofReal_ne_top
        (measurable_convMax ν hW_m).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hr'0).ne' ENNReal.ofReal_ne_top
        hW_m.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hr'0.le] at hm
    simpa only [eNorm_eq_self, hWr'] using hm
  have hmain : ∫⁻ x : Fin d → ℝ, U x ^ r ≤
      (Cmax : ℝ≥0∞) * (∫⁻ u : Fin d → ℝ, H u ^ r) ^ (1 / r) *
        (∫⁻ u : Fin d → ℝ, U u ^ r) ^ (1 / r') := by
    have hstep1 : ∫⁻ x : Fin d → ℝ, U x ^ r ≤
        ∑ k : Fin K, ∫⁻ x : Fin d → ℝ,
          (∫⁻ y : Fin d → ℝ, ‖h k (x - y)‖ₑ ^ (2 : ℝ) ∂(ν k.1)) * W x := by
      simp_rw [hUW]
      calc ∫⁻ x : Fin d → ℝ, U x * W x
          = ∫⁻ x : Fin d → ℝ, ∑ k : Fin K, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ (2 : ℝ) * W x := by
            refine lintegral_congr fun x ↦ ?_; simp [U, Finset.sum_mul]
        _ = ∑ k : Fin K, ∫⁻ x : Fin d → ℝ, ‖convAvgAdj (ν k.1) (h k) x‖ₑ ^ (2 : ℝ) * W x :=
            lintegral_finsetSum _ fun k _ ↦
              ((measurable_convAvgAdj (ν k.1) (hh_m k)).eNorm.pow_const 2).mul hW_m
        _ ≤ ∑ k : Fin K, ∫⁻ x : Fin d → ℝ,
              (∫⁻ y : Fin d → ℝ, ‖h k (x - y)‖ₑ ^ (2 : ℝ) ∂(ν k.1)) * W x :=
            Finset.sum_le_sum fun k _ ↦ lintegral_mono fun x ↦
              mul_le_mul_left (enorm_convAvgAdj_rpow_le (ν k.1) (by norm_num) (hh_m k) x) _
    have hstep2 : ∀ k : Fin K,
        ∫⁻ x : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, ‖h k (x - y)‖ₑ ^ (2 : ℝ) ∂(ν k.1)) * W x =
        ∫⁻ u : Fin d → ℝ, ‖h k u‖ₑ ^ (2 : ℝ) * (∫⁻ y : Fin d → ℝ, W (u + y) ∂(ν k.1)) := by
      intro k
      have hm1 : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          ‖h k (p.1 - p.2)‖ₑ ^ (2 : ℝ) * W p.1 :=
        ((hh_m k).eNorm.pow_const 2 |>.comp (measurable_fst.sub measurable_snd)).mul
          (hW_m.comp measurable_fst)
      have hm2 : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          ‖h k p.1‖ₑ ^ (2 : ℝ) * W (p.1 + p.2) :=
        (((hh_m k).eNorm.pow_const 2).comp measurable_fst).mul
          (hW_m.comp (measurable_fst.add measurable_snd))
      calc ∫⁻ x : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, ‖h k (x - y)‖ₑ ^ (2 : ℝ) ∂(ν k.1)) * W x
          = ∫⁻ x : Fin d → ℝ, ∫⁻ y : Fin d → ℝ, ‖h k (x - y)‖ₑ ^ (2 : ℝ) * W x ∂(ν k.1) := by
            refine lintegral_congr fun x ↦
              (lintegral_mul_const _ (((hh_m k).eNorm.pow_const 2).comp
                (measurable_const.sub measurable_id))).symm
        _ = ∫⁻ y : Fin d → ℝ, (∫⁻ x : Fin d → ℝ, ‖h k (x - y)‖ₑ ^ (2 : ℝ) * W x) ∂(ν k.1) :=
            lintegral_lintegral_swap hm1.aemeasurable
        _ = ∫⁻ y : Fin d → ℝ, (∫⁻ u : Fin d → ℝ, ‖h k u‖ₑ ^ (2 : ℝ) * W (u + y)) ∂(ν k.1) := by
            refine lintegral_congr fun y ↦ ?_
            rw [← lintegral_add_right_eq_self
              (fun x : Fin d → ℝ ↦ ‖h k (x - y)‖ₑ ^ (2 : ℝ) * W x) y]
            exact lintegral_congr fun u ↦ by simp [add_sub_cancel_right]
        _ = ∫⁻ u : Fin d → ℝ, ∫⁻ y : Fin d → ℝ, ‖h k u‖ₑ ^ (2 : ℝ) * W (u + y) ∂(ν k.1) :=
            (lintegral_lintegral_swap hm2.aemeasurable).symm
        _ = ∫⁻ u : Fin d → ℝ, ‖h k u‖ₑ ^ (2 : ℝ) * (∫⁻ y : Fin d → ℝ, W (u + y) ∂(ν k.1)) := by
            refine lintegral_congr fun u ↦
              lintegral_const_mul _ (hW_m.comp (measurable_const.add measurable_id))
    calc ∫⁻ x : Fin d → ℝ, U x ^ r
        ≤ ∑ k : Fin K, ∫⁻ u : Fin d → ℝ,
            ‖h k u‖ₑ ^ (2 : ℝ) * (∫⁻ y : Fin d → ℝ, W (u + y) ∂(ν k.1)) := by
          simpa only [hstep2] using hstep1
      _ ≤ ∑ k : Fin K, ∫⁻ u : Fin d → ℝ, ‖h k u‖ₑ ^ (2 : ℝ) * convMax ν W u :=
          Finset.sum_le_sum fun k _ ↦ lintegral_mono fun u ↦
            mul_le_mul_right (le_iSup (fun j : ℕ ↦ ∫⁻ y : Fin d → ℝ, W (u + y) ∂(ν j)) k.1) _
      _ = ∫⁻ u : Fin d → ℝ, H u * convMax ν W u := by
          rw [← lintegral_finsetSum
            (f := fun (k : Fin K) (u : Fin d → ℝ) ↦ ‖h k u‖ₑ ^ (2 : ℝ) * convMax ν W u)
            _ fun k _ ↦ ((hh_m k).eNorm.pow_const 2).mul (measurable_convMax ν hW_m)]
          exact lintegral_congr fun u ↦ by simp [H, Finset.sum_mul]
      _ ≤ (∫⁻ u : Fin d → ℝ, H u ^ r) ^ (1 / r) *
            (∫⁻ u : Fin d → ℝ, convMax ν W u ^ r') ^ (1 / r') :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hH_m.aemeasurable
            (measurable_convMax ν hW_m).aemeasurable
      _ ≤ (∫⁻ u : Fin d → ℝ, H u ^ r) ^ (1 / r) *
            ((Cmax : ℝ≥0∞) * (∫⁻ u : Fin d → ℝ, U u ^ r) ^ (1 / r')) :=
          mul_le_mul_right hmax_W _
      _ = (Cmax : ℝ≥0∞) * (∫⁻ u : Fin d → ℝ, H u ^ r) ^ (1 / r) *
            (∫⁻ u : Fin d → ℝ, U u ^ r) ^ (1 / r') := by ring
  have hUr_le : (∫⁻ x : Fin d → ℝ, U x ^ r) ^ (1 / r) ≤
      (Cmax : ℝ≥0∞) * (∫⁻ u : Fin d → ℝ, H u ^ r) ^ (1 / r) := by
    set A : ℝ≥0∞ := ∫⁻ x : Fin d → ℝ, U x ^ r
    rcases eq_or_ne A 0 with hA0 | hA0
    · rw [hA0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0)]; exact zero_le
    · have hA_r'0 : A ^ (1 / r') ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hU_fin.ne).ne'
      have hA_r't : A ^ (1 / r') ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hU_fin.ne
      have hsplit : A = A ^ (1 / r) * A ^ (1 / r') := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          one_div, one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
      conv_lhs at hmain => rw [hsplit]
      exact (ENNReal.mul_le_mul_iff_left hA_r'0 hA_r't).mp hmain
  have hsq_eq : ∀ {g : Fin K → (Fin d → ℝ) → ℂ} (hg : ∀ k, Measurable (g k)),
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖g k x‖ ^ 2)) (ENNReal.ofReal q) volume =
        ((∫⁻ x : Fin d → ℝ, (∑ k : Fin K, ‖g k x‖ₑ ^ (2 : ℝ)) ^ r) ^ (1 / r)) ^ (1 / 2 : ℝ) := by
    intro g hg
    have hm : Measurable fun x : Fin d → ℝ ↦ Real.sqrt (∑ k : Fin K, ‖g k x‖ ^ 2) :=
      Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun k _ ↦ (hg k).norm.pow_const 2)
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      hm.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq0.le,
      ← ENNReal.rpow_mul,
      show (1 / r) * (1 / 2 : ℝ) = 1 / q by dsimp only [r]; field_simp [hq0.ne']]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (p := (1 / 2 : ℝ))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity),
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * q = r by dsimp only [r]; ring,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rw [hsq_eq fun k ↦ measurable_convAvgAdj (ν k.1) (hh_m k), hsq_eq hh_m]
  calc ((∫⁻ x : Fin d → ℝ, U x ^ r) ^ (1 / r)) ^ (1 / 2 : ℝ)
      ≤ ((Cmax : ℝ≥0∞) * (∫⁻ u : Fin d → ℝ, H u ^ r) ^ (1 / r)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hUr_le (by positivity)
    _ = ENNReal.ofReal (Real.sqrt (Cmax : ℝ)) *
          ((∫⁻ u : Fin d → ℝ, H u ^ r) ^ (1 / r)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (p := (1 / 2 : ℝ)) Cmax.coe_nonneg (by positivity),
          ENNReal.ofReal_coe_nnreal]

/-- Vector-valued $L^q(\ell^2)$ bound ($2 < q < \infty$) for forward convolution averages
`convAvg (ν k)` from the $L^{q/(q-2)}$ maximal bound on `convMax ν`. -/
theorem eLpNorm_sq_convAvg_le_of_convMax_gt_two {d : ℕ} (ν : ℕ → Measure (Fin d → ℝ))
    [∀ k, IsProbabilityMeasure (ν k)] {q : ℝ} (hq : 2 < q) {Cmax : ℝ≥0}
    (hmax : ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (convMax ν w) (ENNReal.ofReal (q / (q - 2))) volume ≤
        (Cmax : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal (q / (q - 2))) volume)
    {K : ℕ} (g : Fin K → (Fin d → ℝ) → ℂ) (hg_m : ∀ k, Measurable (g k))
    (hg_Lp : ∀ k, MemLp (g k) (ENNReal.ofReal q) volume) :
    eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ ^ 2))
        (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (Real.sqrt (Cmax : ℝ)) *
        eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖g k x‖ ^ 2)) (ENNReal.ofReal q) volume := by
  let νn : ℕ → Measure (Fin d → ℝ) := fun k ↦ Measure.map Neg.neg (ν k)
  have hprob : ∀ k, IsProbabilityMeasure (νn k) := fun k ↦
    ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmax_n : ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (convMax νn w) (ENNReal.ofReal (q / (q - 2))) volume ≤
        (Cmax : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal (q / (q - 2))) volume := fun w hw ↦ by
    have hcomp : convMax νn w = (convMax ν (w ∘ Neg.neg)) ∘ Neg.neg := by
      ext x
      simp only [convMax, Function.comp_apply, νn]
      refine iSup_congr fun k ↦ ?_
      rw [lintegral_map (f := fun y ↦ w (x + y))
        (hw.comp (measurable_const.add measurable_id)) measurable_neg]
      refine lintegral_congr fun y ↦ ?_
      have hneg : -(-x + y) = x + -y := by abel
      rw [hneg]
    have hmp : MeasurePreserving (Neg.neg : (Fin d → ℝ) → (Fin d → ℝ)) volume volume :=
      Measure.measurePreserving_neg volume
    rw [hcomp, eLpNorm_comp_measurePreserving
      (measurable_convMax ν (hw.comp measurable_neg)).aestronglyMeasurable hmp]
    refine (hmax (w ∘ Neg.neg) (hw.comp measurable_neg)).trans_eq ?_
    rw [eLpNorm_comp_measurePreserving hw.aestronglyMeasurable hmp]
  have havg_eq : ∀ (k : Fin K) (x : Fin d → ℝ),
      convAvgAdj (νn k.1) (g k) x = convAvg (ν k.1) (g k) x := fun k x ↦ by
    simp only [convAvgAdj, convAvg, νn]
    rw [integral_map (f := fun y ↦ g k (x - y)) measurable_neg.aemeasurable
      ((hg_m k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [sub_neg_eq_add]
  have hbd := @eLpNorm_sq_convAvgAdj_le_of_convMax d νn hprob q hq Cmax hmax_n K g hg_m hg_Lp
  simpa only [havg_eq] using hbd

/-- Vector-valued $L^{p_0}(\ell^2)$ bound ($1 < p_0 < 2$) for forward convolution averages
`convAvg (ν k)` from the $L^{p_0/(2 - p_0)}$ maximal bound on `convMax ν`, proved via
explicit dualizer + adjoint bound `eLpNorm_sq_convAvgAdj_le_of_convMax`. -/
theorem eLpNorm_sq_convAvg_le_of_convMax_lt_two {d : ℕ} (ν : ℕ → Measure (Fin d → ℝ))
    [∀ k, IsProbabilityMeasure (ν k)] {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀2 : p₀ < 2) {Cmax : ℝ≥0}
    (hmax : ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (convMax ν w) (ENNReal.ofReal (p₀ / (2 - p₀))) volume ≤
        (Cmax : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal (p₀ / (2 - p₀))) volume)
    {K : ℕ} (g : Fin K → (Fin d → ℝ) → ℂ) (hg_m : ∀ k, Measurable (g k))
    (hg_Lp : ∀ k, MemLp (g k) (ENNReal.ofReal p₀) volume) :
    eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ ^ 2))
        (ENNReal.ofReal p₀) volume ≤
      ENNReal.ofReal (Real.sqrt (Cmax : ℝ)) *
        eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖g k x‖ ^ 2)) (ENNReal.ofReal p₀) volume := by
  have hp₀0 : 0 < p₀ := by linarith
  set q : ℝ := p₀ / (p₀ - 1)
  have hq2 : 2 < q := by
    dsimp only [q]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hq0 : 0 < q := by linarith
  have hconj : p₀.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp₀1, ?_⟩
    dsimp only [q]
    have hsub : p₀ - 1 ≠ 0 := by linarith
    field_simp [hp₀0.ne', hsub]; ring
  have hq_sub : q / (q - 2) = p₀ / (2 - p₀) := by
    dsimp only [q]
    have h1 : p₀ - 1 ≠ 0 := by linarith
    have h3 : p₀ / (p₀ - 1) - 2 = (2 - p₀) / (p₀ - 1) := by field_simp [h1]; ring
    rw [h3, div_div_div_cancel_right₀ h1]
  have hmax_q : ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (convMax ν w) (ENNReal.ofReal (q / (q - 2))) volume ≤
        (Cmax : ℝ≥0∞) * eLpNorm w (ENNReal.ofReal (q / (q - 2))) volume := by
    rw [hq_sub]; exact hmax
  set V : (Fin d → ℝ) → ℝ := fun x ↦ Real.sqrt (∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ ^ 2)
  set G : (Fin d → ℝ) → ℝ := fun x ↦ Real.sqrt (∑ k : Fin K, ‖g k x‖ ^ 2)
  have hV_nn : ∀ x, 0 ≤ V x := fun _ ↦ Real.sqrt_nonneg _
  have hG_nn : ∀ x, 0 ≤ G x := fun _ ↦ Real.sqrt_nonneg _
  have hV_m : Measurable V := Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun k _ ↦ (measurable_convAvg (ν k.1) (hg_m k)).norm.pow_const 2)
  have hG_m : Measurable G := Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun k _ ↦ (hg_m k).norm.pow_const 2)
  have hV_fin : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀ < ⊤ := by
    have hpt : ∀ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀ ≤
        (K : ℝ≥0∞) ^ p₀ * ∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ₑ ^ p₀ := fun x ↦ by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp [V, ENNReal.zero_rpow_of_pos hp₀0]
      · have hle : V x ≤ ∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ := by
          calc V x ≤ Real.sqrt ((∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖) ^ 2) :=
                Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
            _ = ∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ :=
                Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        have hle_e : ENNReal.ofReal (V x) ≤
            (K : ℝ≥0∞) * ⨆ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ₑ := by
          calc ENNReal.ofReal (V x)
              ≤ ∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ₑ := by
                have hsum : ∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ₑ =
                    ENNReal.ofReal (∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖) := by
                  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
                  simp_rw [ofReal_norm]
                rw [hsum]; exact ENNReal.ofReal_le_ofReal hle
            _ ≤ ∑ _k : Fin K, ⨆ j : Fin K, ‖convAvg (ν j.1) (g j) x‖ₑ :=
                Finset.sum_le_sum fun k _ ↦
                  le_iSup (fun j : Fin K ↦ ‖convAvg (ν j.1) (g j) x‖ₑ) k
            _ = (K : ℝ≥0∞) * ⨆ j : Fin K, ‖convAvg (ν j.1) (g j) x‖ₑ := by
                simp [Finset.sum_const, nsmul_eq_mul]
        calc ENNReal.ofReal (V x) ^ p₀
            ≤ ((K : ℝ≥0∞) * ⨆ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ₑ) ^ p₀ :=
              ENNReal.rpow_le_rpow hle_e hp₀0.le
          _ = (K : ℝ≥0∞) ^ p₀ * (⨆ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ₑ) ^ p₀ :=
              ENNReal.mul_rpow_of_nonneg _ _ hp₀0.le
          _ ≤ (K : ℝ≥0∞) ^ p₀ * ∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ₑ ^ p₀ := by
              gcongr
              have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
              obtain ⟨k₀, hk₀⟩ := Finite.exists_max
                (fun k : Fin K ↦ ‖convAvg (ν k.1) (g k) x‖ₑ)
              have hsup : (⨆ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ₑ) =
                  ‖convAvg (ν k₀.1) (g k₀) x‖ₑ :=
                ciSup_eq_of_forall_le_of_forall_lt_exists_gt hk₀ fun _ hw ↦ ⟨k₀, hw⟩
              rw [hsup]
              exact Finset.single_le_sum (f := fun k : Fin K ↦ ‖convAvg (ν k.1) (g k) x‖ₑ ^ p₀)
                (fun _ _ ↦ zero_le) (Finset.mem_univ k₀)
    calc ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀
        ≤ ∫⁻ x : Fin d → ℝ, (K : ℝ≥0∞) ^ p₀ * ∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ₑ ^ p₀ :=
          lintegral_mono hpt
      _ = (K : ℝ≥0∞) ^ p₀ * ∑ k : Fin K, ∫⁻ x : Fin d → ℝ, ‖convAvg (ν k.1) (g k) x‖ₑ ^ p₀ := by
          rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hp₀0.le (ENNReal.natCast_ne_top K)),
            lintegral_finsetSum _ fun k _ ↦
              (measurable_convAvg (ν k.1) (hg_m k)).eNorm.pow_const p₀]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg hp₀0.le (ENNReal.natCast_ne_top K))
            (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_)
          have hle := lintegral_enorm_convAvg_rpow_le (ν k.1) hp₀1.le (hg_m k)
          have hlt := (hg_Lp k).eLpNorm_lt_top
          rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp₀0).ne' ENNReal.ofReal_ne_top
            (hg_m k).aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
            ENNReal.toReal_ofReal hp₀0.le] at hlt
          exact lt_of_le_of_lt hle ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp₀0)).mp hlt)
  let h : Fin K → (Fin d → ℝ) → ℂ := fun k x ↦
    if V x = 0 then 0 else ((V x ^ (p₀ - 2) : ℝ) : ℂ) * star (convAvg (ν k.1) (g k) x)
  have hh_m : ∀ k, Measurable (h k) := fun k ↦ by
    refine Measurable.ite (measurableSet_eq_fun hV_m measurable_const) measurable_const ?_
    exact (Complex.continuous_ofReal.measurable.comp (hV_m.pow_const (p₀ - 2))).mul
      (continuous_star.measurable.comp (measurable_convAvg (ν k.1) (hg_m k)))
  have hH_sq : ∀ x : Fin d → ℝ, Real.sqrt (∑ k : Fin K, ‖h k x‖ ^ 2) = V x ^ (p₀ - 1) := fun x ↦ by
    by_cases hV0 : V x = 0
    · simp only [h, hV0, ↓reduceIte, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
        Real.sqrt_zero, Real.zero_rpow (by linarith : p₀ - 1 ≠ 0)]
    · have hVp : 0 < V x := lt_of_le_of_ne (hV_nn x) (Ne.symm hV0)
      have hsum : ∑ k : Fin K, ‖h k x‖ ^ 2 = (V x ^ (p₀ - 1)) ^ 2 := by
        calc ∑ k : Fin K, ‖h k x‖ ^ 2
            = ∑ k : Fin K, (V x ^ (p₀ - 2)) ^ 2 * ‖convAvg (ν k.1) (g k) x‖ ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [h, hV0, ↓reduceIte, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.rpow_nonneg hVp.le _), norm_star, mul_pow]
          _ = (V x ^ (p₀ - 2)) ^ 2 * ∑ k : Fin K, ‖convAvg (ν k.1) (g k) x‖ ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ = (V x ^ (p₀ - 2)) ^ 2 * V x ^ 2 := by
              rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          _ = (V x ^ (p₀ - 1)) ^ 2 := by
              rw [← mul_pow, ← Real.rpow_add_one hVp.ne']; congr 2; ring
      rw [hsum, Real.sqrt_sq (Real.rpow_nonneg hVp.le _)]
  have hh_Lp : ∀ k : Fin K, MemLp (h k) (ENNReal.ofReal q) volume := fun k ↦ by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      (hh_m k).aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (lt_top_iff_ne_top.mp ?_)
    have hle : ∀ x : Fin d → ℝ, ‖h k x‖ₑ ^ q ≤ ENNReal.ofReal (V x) ^ p₀ := fun x ↦ by
      have h1 : ‖h k x‖ ≤ V x ^ (p₀ - 1) := by
        rw [← hH_sq x]
        calc ‖h k x‖ = Real.sqrt (‖h k x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (∑ j : Fin K, ‖h j x‖ ^ 2) :=
              Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin K ↦ ‖h j x‖ ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
        ENNReal.ofReal_rpow_of_nonneg (hV_nn x) hp₀0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖h k x‖ ^ q ≤ (V x ^ (p₀ - 1)) ^ q := Real.rpow_le_rpow (norm_nonneg _) h1 hq0.le
        _ = V x ^ p₀ := by
            rw [← Real.rpow_mul (hV_nn x)]; congr 1
            dsimp only [q]
            have hsub : p₀ - 1 ≠ 0 := by linarith
            field_simp [hsub]
    exact lt_of_le_of_lt (lintegral_mono hle) hV_fin
  have hH_norm : eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin K, ‖h k x‖ ^ 2)) (ENNReal.ofReal q) volume =
      (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀) ^ (1 / q) := by
    have hm : Measurable fun x : Fin d → ℝ ↦ Real.sqrt (∑ k : Fin K, ‖h k x‖ ^ 2) :=
      Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun k _ ↦ (hh_m k).norm.pow_const 2)
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      hm.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq0.le]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [hH_sq x, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (hV_nn x) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hV_nn x) _) hq0.le,
      ← Real.rpow_mul (hV_nn x), ENNReal.ofReal_rpow_of_nonneg (hV_nn x) hp₀0.le]
    congr 2; dsimp only [q]
    have hsub : p₀ - 1 ≠ 0 := by linarith
    field_simp [hsub]
  have hadj_bd := eLpNorm_sq_convAvgAdj_le_of_convMax ν hq2 hmax_q h hh_m hh_Lp
  rw [hH_norm] at hadj_bd
  have hV_pair : ∀ x : Fin d → ℝ,
      ((V x ^ p₀ : ℝ) : ℂ) = ∑ k : Fin K, convAvg (ν k.1) (g k) x * h k x := fun x ↦ by
    by_cases hV0 : V x = 0
    · simp only [h, hV0, ↓reduceIte, mul_zero, Finset.sum_const_zero,
        Real.zero_rpow hp₀0.ne', Complex.ofReal_zero]
    · have hVp : 0 < V x := lt_of_le_of_ne (hV_nn x) (Ne.symm hV0)
      have hterm : ∀ k : Fin K, convAvg (ν k.1) (g k) x * h k x =
          ((V x ^ (p₀ - 2) : ℝ) : ℂ) * ((‖convAvg (ν k.1) (g k) x‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
        simp only [h, hV0, ↓reduceIte]
        have hmul : convAvg (ν k.1) (g k) x * star (convAvg (ν k.1) (g k) x) =
            ((‖convAvg (ν k.1) (g k) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        calc convAvg (ν k.1) (g k) x *
              (((V x ^ (p₀ - 2) : ℝ) : ℂ) * star (convAvg (ν k.1) (g k) x))
            = ((V x ^ (p₀ - 2) : ℝ) : ℂ) *
                (convAvg (ν k.1) (g k) x * star (convAvg (ν k.1) (g k) x)) := by ring
          _ = _ := by rw [hmul]
      simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
      congr 1
      rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      change V x ^ p₀ = V x ^ (p₀ - 2) * V x ^ (2 : ℕ)
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_add hVp, sub_add_cancel]
  have hprod_int : ∀ k : Fin K, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      g k (p.1 + p.2) * h k p.1) (volume.prod (ν k.1)) := fun k ↦ by
    have hm : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ g k (p.1 + p.2) * h k p.1 :=
      ((hg_m k).comp (measurable_fst.add measurable_snd)).mul ((hh_m k).comp measurable_fst)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm.aemeasurable]
    have hinner : ∀ y : Fin d → ℝ, ∫⁻ x : Fin d → ℝ, ‖g k (x + y) * h k x‖ₑ ≤
        (∫⁻ u : Fin d → ℝ, ‖g k u‖ₑ ^ p₀) ^ (1 / p₀) *
          (∫⁻ u : Fin d → ℝ, ‖h k u‖ₑ ^ q) ^ (1 / q) := fun y ↦ by
      simp_rw [eNorm_mul]
      calc ∫⁻ x : Fin d → ℝ, ‖g k (x + y)‖ₑ * ‖h k x‖ₑ
          ≤ (∫⁻ x : Fin d → ℝ, ‖g k (x + y)‖ₑ ^ p₀) ^ (1 / p₀) *
              (∫⁻ x : Fin d → ℝ, ‖h k x‖ₑ ^ q) ^ (1 / q) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
              ((hg_m k).eNorm.comp (measurable_id.add measurable_const)).aemeasurable
              (hh_m k).eNorm.aemeasurable
        _ = (∫⁻ u : Fin d → ℝ, ‖g k u‖ₑ ^ p₀) ^ (1 / p₀) *
              (∫⁻ u : Fin d → ℝ, ‖h k u‖ₑ ^ q) ^ (1 / q) := by
            rw [lintegral_add_right_eq_self (fun u ↦ ‖g k u‖ₑ ^ p₀) y]
    calc ∫⁻ y : Fin d → ℝ, (∫⁻ x : Fin d → ℝ, ‖g k (x + y) * h k x‖ₑ) ∂(ν k.1)
        ≤ ∫⁻ _ : Fin d → ℝ, ((∫⁻ u : Fin d → ℝ, ‖g k u‖ₑ ^ p₀) ^ (1 / p₀) *
            (∫⁻ u : Fin d → ℝ, ‖h k u‖ₑ ^ q) ^ (1 / q)) ∂(ν k.1) := lintegral_mono hinner
      _ = (∫⁻ u : Fin d → ℝ, ‖g k u‖ₑ ^ p₀) ^ (1 / p₀) *
            (∫⁻ u : Fin d → ℝ, ‖h k u‖ₑ ^ q) ^ (1 / q) := by simp
      _ < ⊤ := by
          have h1 := (hg_Lp k).eLpNorm_lt_top
          have h2 := (hh_Lp k).eLpNorm_lt_top
          rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp₀0).ne' ENNReal.ofReal_ne_top
            (hg_m k).aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
            ENNReal.toReal_ofReal hp₀0.le] at h1
          rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
            (hh_m k).aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
            ENNReal.toReal_ofReal hq0.le] at h2
          exact ENNReal.mul_lt_top h1 h2
  have hfubini : ∀ k : Fin K,
      ∫ x : Fin d → ℝ, convAvg (ν k.1) (g k) x * h k x =
        ∫ u : Fin d → ℝ, g k u * convAvgAdj (ν k.1) (h k) u := fun k ↦ by
    have hprod_adj : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        g k p.1 * h k (p.1 - p.2)) (volume.prod (ν k.1)) := by
      have hm : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ g k p.1 * h k (p.1 - p.2) :=
        ((hg_m k).comp measurable_fst).mul ((hh_m k).comp (measurable_fst.sub measurable_snd))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm.aemeasurable]
      have hsame : ∀ y : Fin d → ℝ,
          ∫⁻ u : Fin d → ℝ, ‖g k u * h k (u - y)‖ₑ =
          ∫⁻ x : Fin d → ℝ, ‖g k (x + y) * h k x‖ₑ := fun y ↦ by
        rw [← lintegral_add_right_eq_self (fun u : Fin d → ℝ ↦ ‖g k u * h k (u - y)‖ₑ) y]
        exact lintegral_congr fun x ↦ by rw [add_sub_cancel_right]
      simp_rw [hsame]
      have hsym := lintegral_prod_symm (μ := volume) (ν := ν k.1)
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ‖g k (p.1 + p.2) * h k p.1‖ₑ)
        (((hg_m k).comp (measurable_fst.add measurable_snd)).mul
          ((hh_m k).comp measurable_fst)).eNorm.aemeasurable
      exact hsym.symm.trans_lt (hprod_int k).2
    calc ∫ x : Fin d → ℝ, convAvg (ν k.1) (g k) x * h k x
        = ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, g k (x + y) * h k x ∂(ν k.1) :=
          integral_congr_ae (ae_of_all _ fun x ↦ (integral_mul_const _ _).symm)
      _ = ∫ y : Fin d → ℝ, (∫ x : Fin d → ℝ, g k (x + y) * h k x) ∂(ν k.1) :=
          integral_integral_swap (hprod_int k)
      _ = ∫ y : Fin d → ℝ, (∫ u : Fin d → ℝ, g k u * h k (u - y)) ∂(ν k.1) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [← integral_add_right_eq_self (fun u : Fin d → ℝ ↦ g k u * h k (u - y)) y]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [add_sub_cancel_right])
      _ = ∫ u : Fin d → ℝ, ∫ y : Fin d → ℝ, g k u * h k (u - y) ∂(ν k.1) :=
          (integral_integral_swap hprod_adj).symm
      _ = ∫ u : Fin d → ℝ, g k u * convAvgAdj (ν k.1) (h k) u :=
          integral_congr_ae (ae_of_all _ fun u ↦ integral_const_mul _ _)
  have hint_term : ∀ k : Fin K, Integrable (fun x : Fin d → ℝ ↦
      convAvg (ν k.1) (g k) x * h k x) volume := fun k ↦ by
    have hint1 := (hprod_int k).integral_prod_left
    refine hint1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; exact integral_mul_const _ _
  have hint_adj : ∀ k : Fin K, Integrable (fun u : Fin d → ℝ ↦
      g k u * convAvgAdj (ν k.1) (h k) u) volume := fun k ↦ by
    have hm : Measurable fun u : Fin d → ℝ ↦ g k u * convAvgAdj (ν k.1) (h k) u :=
      (hg_m k).mul (measurable_convAvgAdj (ν k.1) (hh_m k))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [eNorm_mul]
    calc ∫⁻ u : Fin d → ℝ, ‖g k u‖ₑ * ‖convAvgAdj (ν k.1) (h k) u‖ₑ
        ≤ (∫⁻ u : Fin d → ℝ, ‖g k u‖ₑ ^ p₀) ^ (1 / p₀) *
            (∫⁻ u : Fin d → ℝ, ‖convAvgAdj (ν k.1) (h k) u‖ₑ ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj (hg_m k).eNorm.aemeasurable
            (measurable_convAvgAdj (ν k.1) (hh_m k)).eNorm.aemeasurable
      _ ≤ (∫⁻ u : Fin d → ℝ, ‖g k u‖ₑ ^ p₀) ^ (1 / p₀) *
            (∫⁻ u : Fin d → ℝ, ‖h k u‖ₑ ^ q) ^ (1 / q) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow
            (lintegral_enorm_convAvgAdj_rpow_le (ν k.1) (by linarith) (hh_m k)) (by positivity)) _
      _ < ⊤ := by
          have h1 := (hg_Lp k).eLpNorm_lt_top
          have h2 := (hh_Lp k).eLpNorm_lt_top
          rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp₀0).ne' ENNReal.ofReal_ne_top
            (hg_m k).aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
            ENNReal.toReal_ofReal hp₀0.le] at h1
          rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
            (hh_m k).aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
            ENNReal.toReal_ofReal hq0.le] at h2
          exact ENNReal.mul_lt_top h1 h2
  have hVp_int : Integrable (fun x : Fin d → ℝ ↦ V x ^ p₀) volume := by
    refine ⟨(hV_m.pow_const p₀).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∀ x : Fin d → ℝ, ‖V x ^ p₀‖ₑ = ENNReal.ofReal (V x) ^ p₀ := fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (hV_nn x) _),
        ENNReal.ofReal_rpow_of_nonneg (hV_nn x) hp₀0.le]
    simpa only [heq] using hV_fin
  have hmain : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀ ≤
      ENNReal.ofReal (Real.sqrt (Cmax : ℝ)) *
        (∫⁻ u : Fin d → ℝ, ENNReal.ofReal (G u) ^ p₀) ^ (1 / p₀) *
        (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀) ^ (1 / q) := by
    have hlhs_eq : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀ =
        ‖∫ x : Fin d → ℝ, ((V x ^ p₀ : ℝ) : ℂ)‖ₑ := by
      rw [show (∫ x : Fin d → ℝ, ((V x ^ p₀ : ℝ) : ℂ)) =
          ((∫ x : Fin d → ℝ, V x ^ p₀ : ℝ) : ℂ) from integral_ofReal,
        ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hV_nn x) _),
        ofReal_integral_eq_lintegral_ofReal hVp_int
          (ae_of_all _ fun x ↦ Real.rpow_nonneg (hV_nn x) _)]
      refine lintegral_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hV_nn x) hp₀0.le
    set Aadj : (Fin d → ℝ) → ℝ := fun u ↦
      Real.sqrt (∑ k : Fin K, ‖convAvgAdj (ν k.1) (h k) u‖ ^ 2)
    have hAadj_m : Measurable Aadj := Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦ (measurable_convAvgAdj (ν k.1) (hh_m k)).norm.pow_const 2)
    have hcs : ∀ u : Fin d → ℝ,
        ‖∑ k : Fin K, g k u * convAvgAdj (ν k.1) (h k) u‖ₑ ≤
          ENNReal.ofReal (G u) * ENNReal.ofReal (Aadj u) := fun u ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (hG_nn u)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖∑ k : Fin K, g k u * convAvgAdj (ν k.1) (h k) u‖
          ≤ ∑ k : Fin K, ‖g k u‖ * ‖convAvgAdj (ν k.1) (h k) u‖ := by
            simpa only [norm_mul] using
              norm_sum_le (Finset.univ : Finset (Fin K))
                (fun k ↦ g k u * convAvgAdj (ν k.1) (h k) u)
        _ ≤ G u * Aadj u := by
            have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
              (fun k ↦ ‖g k u‖) (fun k ↦ ‖convAvgAdj (ν k.1) (h k) u‖)
            calc ∑ k : Fin K, ‖g k u‖ * ‖convAvgAdj (ν k.1) (h k) u‖
                = Real.sqrt ((∑ k : Fin K, ‖g k u‖ * ‖convAvgAdj (ν k.1) (h k) u‖) ^ 2) :=
                  (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
                    mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
              _ ≤ Real.sqrt ((∑ k : Fin K, ‖g k u‖ ^ 2) *
                    ∑ k : Fin K, ‖convAvgAdj (ν k.1) (h k) u‖ ^ 2) := Real.sqrt_le_sqrt hsq
              _ = G u * Aadj u := Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    have hAadj_eLp : (∫⁻ u : Fin d → ℝ, ENNReal.ofReal (Aadj u) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal (Real.sqrt (Cmax : ℝ)) *
          (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀) ^ (1 / q) := by
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
        hAadj_m.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
        ENNReal.toReal_ofReal hq0.le] at hadj_bd
      refine le_trans (le_of_eq ?_) hadj_bd
      congr 1; refine lintegral_congr fun u ↦ ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hint_sum : ∀ {F : Fin K → (Fin d → ℝ) → ℂ}, (∀ k, Integrable (F k) volume) →
        ∫ x : Fin d → ℝ, ∑ k : Fin K, F k x = ∑ k : Fin K, ∫ x : Fin d → ℝ, F k x := by
      intro F hF
      have hgen : ∀ s : Finset (Fin K),
          Integrable (fun x : Fin d → ℝ ↦ ∑ k ∈ s, F k x) volume ∧
          ∫ x : Fin d → ℝ, ∑ k ∈ s, F k x = ∑ k ∈ s, ∫ x : Fin d → ℝ, F k x := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          simp only [Finset.sum_insert has]
          exact ⟨(hF a).add ih.1, by rw [integral_add (hF a) ih.1, ih.2]⟩
      exact (hgen Finset.univ).2
    calc ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀
        = ‖∫ x : Fin d → ℝ, ∑ k : Fin K, convAvg (ν k.1) (g k) x * h k x‖ₑ := by
          rw [hlhs_eq]; congr 1; exact integral_congr_ae (ae_of_all _ hV_pair)
      _ = ‖∑ k : Fin K, ∫ x : Fin d → ℝ, convAvg (ν k.1) (g k) x * h k x‖ₑ := by
          rw [hint_sum hint_term]
      _ = ‖∑ k : Fin K, ∫ u : Fin d → ℝ, g k u * convAvgAdj (ν k.1) (h k) u‖ₑ := by
          simp_rw [hfubini]
      _ = ‖∫ u : Fin d → ℝ, ∑ k : Fin K, g k u * convAvgAdj (ν k.1) (h k) u‖ₑ := by
          rw [← hint_sum hint_adj]
      _ ≤ ∫⁻ u : Fin d → ℝ, ‖∑ k : Fin K, g k u * convAvgAdj (ν k.1) (h k) u‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (G u) * ENNReal.ofReal (Aadj u) := lintegral_mono hcs
      _ ≤ (∫⁻ u : Fin d → ℝ, ENNReal.ofReal (G u) ^ p₀) ^ (1 / p₀) *
            (∫⁻ u : Fin d → ℝ, ENNReal.ofReal (Aadj u) ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
            hG_m.ennreal_ofReal.aemeasurable hAadj_m.ennreal_ofReal.aemeasurable
      _ ≤ (∫⁻ u : Fin d → ℝ, ENNReal.ofReal (G u) ^ p₀) ^ (1 / p₀) *
            (ENNReal.ofReal (Real.sqrt (Cmax : ℝ)) *
              (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀) ^ (1 / q)) :=
          mul_le_mul_right hAadj_eLp _
      _ = ENNReal.ofReal (Real.sqrt (Cmax : ℝ)) *
            (∫⁻ u : Fin d → ℝ, ENNReal.ofReal (G u) ^ p₀) ^ (1 / p₀) *
            (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀) ^ (1 / q) := by ring
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp₀0).ne' ENNReal.ofReal_ne_top
      hV_m.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp₀0).ne' ENNReal.ofReal_ne_top
      hG_m.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp₀0.le]
  have hVe : ∀ x, ‖V x‖ₑ = ENNReal.ofReal (V x) := fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (hV_nn x)]
  have hGe : ∀ x, ‖G x‖ₑ = ENNReal.ofReal (G x) := fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (hG_nn x)]
  simp_rw [hVe, hGe]
  set A : ℝ≥0∞ := ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (V x) ^ p₀
  rcases eq_or_ne A 0 with hA0 | hA0
  · rw [hA0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp₀0)]; exact zero_le
  · have hAq0 : A ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hV_fin.ne).ne'
    have hAqt : A ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hV_fin.ne
    have hsplit : A = A ^ (1 / p₀) * A ^ (1 / q) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        one_div, one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
    conv_lhs at hmain => rw [hsplit]
    exact (ENNReal.mul_le_mul_iff_left hAq0 hAqt).mp hmain

/-! ### 3. Specializations to `contPolyAvg` and `anisoGaussAvg` -/

/-- The pushforward probability measure on $\mathbb{R}^d$ for the dyadic polynomial curve
average `contPolyAvg d (2^k)`. -/
noncomputable def contPolyMeasure (d k : ℕ) : Measure (Fin d → ℝ) :=
  Measure.map (fun s : ℝ ↦ fun j : Fin d ↦ ((2 : ℝ) ^ k * s) ^ (j.1 + 1))
    (volume.restrict (Ioc (0 : ℝ) 1))

/-- The probability measure on $\mathbb{R}^d$ with density `anisoGaussKernel d k`. -/
noncomputable def anisoGaussMeasure (d k : ℕ) : Measure (Fin d → ℝ) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (anisoGaussKernel d k y)

theorem isProbabilityMeasure_contPolyMeasure (d k : ℕ) :
    IsProbabilityMeasure (contPolyMeasure d k) := by
  have hm : Measurable fun s : ℝ ↦ fun j : Fin d ↦ ((2 : ℝ) ^ k * s) ^ (j.1 + 1) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_const.mul measurable_id).pow_const (j.1 + 1)
  refine ⟨?_⟩
  rw [contPolyMeasure, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

theorem isProbabilityMeasure_anisoGaussMeasure (d k : ℕ) :
    IsProbabilityMeasure (anisoGaussMeasure d k) := by
  refine ⟨?_⟩
  rw [anisoGaussMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := lintegral_enorm_anisoGaussKernelZ d (k : ℤ)
  simpa only [anisoGaussKernel_eq_anisoGaussKernelZ, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d (k : ℤ) _)] using h

theorem convAvg_contPolyMeasure {d k : ℕ} {F : (Fin d → ℝ) → ℂ} (hF : Measurable F)
    (x : Fin d → ℝ) :
    convAvg (contPolyMeasure d k) F x = contPolyAvg d ((2 : ℝ) ^ k) F x := by
  have hm : Measurable fun s : ℝ ↦ fun j : Fin d ↦ ((2 : ℝ) ^ k * s) ^ (j.1 + 1) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_const.mul measurable_id).pow_const (j.1 + 1)
  rw [convAvg, contPolyMeasure,
    integral_map (f := fun y ↦ F (x + y)) hm.aemeasurable
      (hF.comp (measurable_const.add measurable_id)).aestronglyMeasurable,
    contPolyAvg_apply, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rfl

theorem convMax_contPolyMeasure {d : ℕ} {w : (Fin d → ℝ) → ℝ≥0∞} (hw : Measurable w)
    (x : Fin d → ℝ) :
    convMax (contPolyMeasure d) w x = contPolyMaximal d w x := by
  rw [convMax, contPolyMaximal_apply]
  refine iSup_congr fun k ↦ ?_
  have hm : Measurable fun s : ℝ ↦ fun j : Fin d ↦ ((2 : ℝ) ^ k * s) ^ (j.1 + 1) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_const.mul measurable_id).pow_const (j.1 + 1)
  rw [contPolyMeasure,
    lintegral_map (f := fun y ↦ w (x + y)) (hw.comp (measurable_const.add measurable_id)) hm]
  rfl

theorem convAvg_anisoGaussMeasure {d k : ℕ} {F : (Fin d → ℝ) → ℂ} (x : Fin d → ℝ) :
    convAvg (anisoGaussMeasure d k) F x = anisoGaussAvg d k F x := by
  have hkm : Measurable fun y : Fin d → ℝ ↦ ENNReal.ofReal (anisoGaussKernel d k y) := by
    simp_rw [anisoGaussKernel_eq_anisoGaussKernelZ]
    exact (continuous_anisoGaussKernelZ d (k : ℤ)).measurable.ennreal_ofReal
  rw [convAvg, anisoGaussMeasure, integral_withDensity_eq_integral_toReal_smul hkm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), anisoGaussAvg_eq_anisoGaussAvgZ]
  change ∫ y : Fin d → ℝ, (ENNReal.ofReal (anisoGaussKernel d k y)).toReal • F (x + y) =
    ∫ y : Fin d → ℝ, (anisoGaussKernelZ d (k : ℤ) y : ℂ) * F (x + y)
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [anisoGaussKernel_eq_anisoGaussKernelZ,
    ENNReal.toReal_ofReal (anisoGaussKernelZ_nonneg d (k : ℤ) y), Complex.real_smul]

theorem convMax_anisoGaussMeasure {d : ℕ} {w : (Fin d → ℝ) → ℝ≥0∞} (hw : Measurable w)
    (x : Fin d → ℝ) :
    convMax (anisoGaussMeasure d) w x = anisoGaussMaximal d w x := by
  rw [convMax, anisoGaussMaximal_apply]
  refine iSup_congr fun k ↦ ?_
  have hkm : Measurable fun y : Fin d → ℝ ↦ ENNReal.ofReal (anisoGaussKernel d k y) := by
    simp_rw [anisoGaussKernel_eq_anisoGaussKernelZ]
    exact (continuous_anisoGaussKernelZ d (k : ℤ)).measurable.ennreal_ofReal
  rw [anisoGaussMeasure,
    lintegral_withDensity_eq_lintegral_mul (g := fun y ↦ w (x + y)) _ hkm
      (hw.comp (measurable_const.add measurable_id))]
  rfl

end

end MeasureTheory.ContPolyCurve
