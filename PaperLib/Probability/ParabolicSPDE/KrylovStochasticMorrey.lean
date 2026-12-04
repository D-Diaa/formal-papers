module

public import PaperLib.Probability.ParabolicSPDE.KrylovParabolicMorrey
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Parabolic Morrey–Slobodeckij Finiteness

Proves integrability of the singular parabolic weight `(√τ + ‖h‖)^{-(d + 2 - ε)}` over
`(0, min 1 T] × closedBall 0 1` in every dimension `d : ℕ` (including `d = 0`), and deduces a.s.
uniform boundedness and space-time `α`-Hölder continuity of a space-time continuous random field
from an `L^p` parabolic increment modulus of order `s` under Krylov's supercritical condition
`3 * α < s - (d + 2) / p`.

## Main declarations

* `ae_hasFiniteSpaceTimeHolder_of_parabolic_modulus`: stochastic finiteness theorem deducing a.s.
  uniform boundedness and space-time `α`-Hölder continuity from an `L^p` space-time modulus bound
  of order `s` when `3 * α < s - (d + 2) / p`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter TauCeti
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Singular parabolic weight integrability and stochastic finiteness -/

section StochasticFiniteness

/-- Space-time singular weight `(√τ + ‖h‖)^{-(d + 2 - ε)}` is integrable over
`(0, min 1 T] × closedBall 0 1` for every `d : ℕ` and `0 < ε ≤ 1`. -/
private theorem lintegral_parabolic_weight_lt_top (d : ℕ) {T : ℝ≥0} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T),
      ∫⁻ h in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-((d : ℝ) + 2 - ε)) ∂volume ∂nnvolume <
      ⊤ := by
  let E := EuclideanSpace ℝ (Fin d)
  by_cases hd : d = 0
  · subst hd
    have hV : volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) < ⊤ :=
      measure_closedBall_lt_top
    have hτ_int : ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T),
        (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 2)) ∂nnvolume < ⊤ := by
      rw [lintegral_nnvolume_Ioc_coe (min 1 T)
        (ENNReal.measurable_ofReal.pow_const (-(1 - ε / 2)))]
      exact lintegral_Ioc_rpow_neg_lt_top (min 1 T).2 (by linarith)
    have heq : (∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T),
        ∫⁻ h in closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1,
          (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-(((0 : ℕ) : ℝ) + 2 - ε))
          ∂volume ∂nnvolume) =
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) *
          ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T),
            (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 2)) ∂nnvolume := by
      rw [← lintegral_const_mul' _ _ hV.ne]
      refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      have hτ_pos : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ.1
      have hconst : ∀ h : EuclideanSpace ℝ (Fin 0),
          (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-(((0 : ℕ) : ℝ) + 2 - ε)) =
            (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 2)) := fun h ↦ by
        have hh0 : h = 0 := Subsingleton.elim h 0
        rw [hh0, norm_zero, add_zero, ENNReal.ofReal_rpow_of_pos (Real.sqrt_pos.mpr hτ_pos),
          ENNReal.ofReal_rpow_of_pos hτ_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hτ_pos.le]
        congr 2; push_cast; ring
      simp_rw [hconst, setLIntegral_const, mul_comm]
    rw [heq]
    exact ENNReal.mul_lt_top hV hτ_int
  · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let e_t : ℝ := 2 - ε / 2
    let e_x : ℝ := 1 - ε / (2 * (d : ℝ))
    have he_t0 : 0 < e_t := by dsimp only [e_t]; linarith
    have he_x0 : 0 < e_x := by
      dsimp only [e_x]
      have h1 : ε / (2 * (d : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
        nlinarith
      linarith
    have he_x_lt1 : e_x < 1 := by
      dsimp only [e_x]; linarith [show 0 < ε / (2 * (d : ℝ)) by positivity]
    have hsum : e_t + (d : ℝ) * e_x = (d : ℝ) + 2 - ε := by
      dsimp only [e_t, e_x]; field_simp [hd_pos.ne']; ring
    have hpt : ∀ τ ∈ Ioc (0 : ℝ≥0) (min 1 T), ∀ h ∈ closedBall (0 : E) 1,
        (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-((d : ℝ) + 2 - ε)) ≤
        (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 4)) *
          ∏ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x) := by
      intro τ hτ h hh
      have hτ_pos : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ.1
      have hst_pos : 0 < Real.sqrt (τ : ℝ) := Real.sqrt_pos.mpr hτ_pos
      have hr_pos : 0 < Real.sqrt (τ : ℝ) + ‖h‖ :=
        add_pos_of_pos_of_nonneg hst_pos (norm_nonneg h)
      have hcoord_le : ∀ i : Fin d, |h.ofLp i| ≤ ‖h‖ := fun i ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
      by_cases hzero : ∃ i : Fin d, h.ofLp i = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        have hfac_top : (ENNReal.ofReal |h.ofLp i₀|) ^ (-e_x) = ⊤ := by
          rw [hi₀, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]
        have hfac_ne0 : ∀ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x) ≠ 0 := fun i ↦ by
          by_cases hi : h.ofLp i = 0
          · rw [hi, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]
            exact ENNReal.top_ne_zero
          · rw [ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hi)]
            exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hi) _)).ne'
        have hprod_top : ∏ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x) = ⊤ := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hfac_top,
            ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_ne0 j)]
        have hτ_ne0 : (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 4)) ≠ 0 := by
          rw [ENNReal.ofReal_rpow_of_pos hτ_pos]
          exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hτ_pos _)).ne'
        rw [hprod_top, ENNReal.mul_top hτ_ne0]
        exact le_top
      · push Not at hzero
        have hprod_real : ∏ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x) =
            ENNReal.ofReal (∏ i : Fin d, |h.ofLp i| ^ (-e_x)) := by
          have h1 : ∀ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x) =
              ENNReal.ofReal (|h.ofLp i| ^ (-e_x)) := fun i ↦
            ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (hzero i))
          simp_rw [h1]
          rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
        rw [hprod_real, ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_rpow_of_pos hτ_pos,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hτ_pos.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hτ_eq : (τ : ℝ) ^ (-(1 - ε / 4)) = (Real.sqrt (τ : ℝ)) ^ (-e_t) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ_pos.le]
          congr 1; dsimp only [e_t]; ring
        rw [hτ_eq]
        have hbase_t : (Real.sqrt (τ : ℝ)) ^ e_t ≤ (Real.sqrt (τ : ℝ) + ‖h‖) ^ e_t :=
          Real.rpow_le_rpow hst_pos.le (le_add_of_nonneg_right (norm_nonneg h)) he_t0.le
        have hprod_le : ∀ s : Finset (Fin d),
            ∏ i ∈ s, |h.ofLp i| ^ e_x ≤ ∏ _i ∈ s, (Real.sqrt (τ : ℝ) + ‖h‖) ^ e_x := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih =>
            rw [Finset.prod_cons, Finset.prod_cons]
            exact mul_le_mul
              (Real.rpow_le_rpow (abs_nonneg _)
                ((hcoord_le a).trans (le_add_of_nonneg_left hst_pos.le)) he_x0.le)
              ih (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg hr_pos.le _)
        have hbase_x : ∏ i : Fin d, |h.ofLp i| ^ e_x ≤
            (Real.sqrt (τ : ℝ) + ‖h‖) ^ ((d : ℝ) * e_x) := by
          calc ∏ i : Fin d, |h.ofLp i| ^ e_x
              ≤ ∏ _i : Fin d, (Real.sqrt (τ : ℝ) + ‖h‖) ^ e_x := hprod_le Finset.univ
            _ = ((Real.sqrt (τ : ℝ) + ‖h‖) ^ e_x) ^ d := by simp
            _ = (Real.sqrt (τ : ℝ) + ‖h‖) ^ ((d : ℝ) * e_x) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, mul_comm]
        have hmul_le : (Real.sqrt (τ : ℝ)) ^ e_t * (∏ i : Fin d, |h.ofLp i| ^ e_x) ≤
            (Real.sqrt (τ : ℝ) + ‖h‖) ^ ((d : ℝ) + 2 - ε) := by
          rw [← hsum, Real.rpow_add hr_pos]
          exact mul_le_mul hbase_t hbase_x
            (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg hr_pos.le _)
        have hlhs_pos : 0 < (Real.sqrt (τ : ℝ)) ^ e_t * (∏ i : Fin d, |h.ofLp i| ^ e_x) :=
          mul_pos (Real.rpow_pos_of_pos hst_pos _)
            (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (hzero i)) _)
        have hinv := inv_anti₀ hlhs_pos hmul_le
        rw [← Real.rpow_neg hr_pos.le] at hinv
        refine hinv.trans_eq ?_
        rw [mul_inv, ← Real.rpow_neg hst_pos.le, ← Finset.prod_inv_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ (Real.rpow_neg (abs_nonneg _) e_x).symm
    have hτ_int : ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T),
        (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 4)) ∂nnvolume < ⊤ := by
      rw [lintegral_nnvolume_Ioc_coe (min 1 T)
        (ENNReal.measurable_ofReal.pow_const (-(1 - ε / 4)))]
      exact lintegral_Ioc_rpow_neg_lt_top (min 1 T).2 (by linarith)
    have hx_int : ∫⁻ h in closedBall (0 : E) 1,
        (∏ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x)) ∂volume < ⊤ := by
      let g : ℝ → ℝ≥0∞ := (Icc (-1 : ℝ) 1).indicator (fun u ↦ (ENNReal.ofReal |u|) ^ (-e_x))
      have hg_meas : Measurable g :=
        ((ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const (-e_x)).indicator
          measurableSet_Icc
      have hdom : (∫⁻ h in closedBall (0 : E) 1,
          (∏ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x)) ∂volume) ≤
          ∫⁻ h : E, ∏ i : Fin d, g (h.ofLp i) ∂volume := by
        rw [← lintegral_indicator measurableSet_closedBall]
        refine lintegral_mono fun h ↦ ?_
        by_cases hh : h ∈ closedBall (0 : E) 1
        · rw [indicator_of_mem hh]
          refine le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
          have hi : h.ofLp i ∈ Icc (-1 : ℝ) 1 := by
            have habs : |h.ofLp i| ≤ 1 := by
              have h1 := PiLp.norm_apply_le h i
              have h2 : ‖h‖ ≤ 1 := mem_closedBall_zero_iff.mp hh
              simpa [Real.norm_eq_abs] using h1.trans h2
            exact abs_le.mp habs
          simp [g, indicator_of_mem hi]
        · rw [indicator_of_notMem hh]; exact zero_le (a := _)
      have heq_pi : (∫⁻ h : E, ∏ i : Fin d, g (h.ofLp i) ∂volume) =
          ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, g (x i) ∂volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).lintegral_comp_emb
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
          (fun x : Fin d → ℝ ↦ ∏ i : Fin d, g (x i))
      have h1d : ∫⁻ u : ℝ, g u ∂volume < ⊤ := by
        rw [lintegral_indicator measurableSet_Icc]
        exact lintegral_Icc_abs_rpow_neg_lt_top he_x_lt1
      calc ∫⁻ h in closedBall (0 : E) 1,
            (∏ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x)) ∂volume
          ≤ ∫⁻ h : E, ∏ i : Fin d, g (h.ofLp i) ∂volume := hdom
        _ = ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, g (x i) ∂volume := heq_pi
        _ = ∏ _i : Fin d, ∫⁻ u : ℝ, g u ∂volume :=
            lintegral_fin_nat_prod_volume (fun _ ↦ g) (fun _ ↦ hg_meas)
        _ < ⊤ := ENNReal.prod_lt_top fun _ _ ↦ h1d
    calc ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T),
          ∫⁻ h in closedBall (0 : E) 1,
            (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-((d : ℝ) + 2 - ε)) ∂volume ∂nnvolume
        ≤ ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T),
            ∫⁻ h in closedBall (0 : E) 1,
              (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 4)) *
                (∏ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x)) ∂volume ∂nnvolume :=
          setLIntegral_mono' measurableSet_Ioc fun τ hτ ↦
            setLIntegral_mono' measurableSet_closedBall fun h hh ↦ hpt τ hτ h hh
      _ = (∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T),
            (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 4)) ∂nnvolume) *
          (∫⁻ h in closedBall (0 : E) 1,
            (∏ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x)) ∂volume) := by
          have hstep : ∀ τ ∈ Ioc (0 : ℝ≥0) (min 1 T),
              (∫⁻ h in closedBall (0 : E) 1,
                (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 4)) *
                  (∏ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x)) ∂volume) =
              (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 4)) *
                (∫⁻ h in closedBall (0 : E) 1,
                  (∏ i : Fin d, (ENNReal.ofReal |h.ofLp i|) ^ (-e_x)) ∂volume) := fun τ hτ ↦ by
            have hne : (ENNReal.ofReal (τ : ℝ)) ^ (-(1 - ε / 4)) ≠ ⊤ := by
              rw [ENNReal.ofReal_rpow_of_pos (NNReal.coe_pos.mpr hτ.1)]
              exact ENNReal.ofReal_ne_top
            exact lintegral_const_mul' _ _ hne
          rw [setLIntegral_congr_fun measurableSet_Ioc hstep, lintegral_mul_const' _ _ hx_int.ne]
      _ < ⊤ := ENNReal.mul_lt_top hτ_int hx_int

/-- Joint measurability of the weighted space-time increment integral appearing inside
`parabolicSlobodeckij`. -/
private theorem measurable_parabolicSlobodeckij_integrand
    {d : ℕ} {T : ℝ≥0} {p q : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : StronglyMeasurable
      (fun u : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ v u.1 u.2.1 u.2.2)) :
    Measurable (fun u : Ω × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) ↦
      (ENNReal.ofReal (Real.sqrt (u.2.1 : ℝ) + ‖u.2.2‖)) ^ (-q) *
        ∫⁻ t in Ioc (0 : ℝ≥0) (T - u.2.1), ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖v (t + u.2.1) u.1 (x + u.2.2) - v t u.1 x‖ₑ ^ p ∂volume ∂nnvolume) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hwt : Measurable (fun u : Ω × (ℝ≥0 × E) ↦
      (ENNReal.ofReal (Real.sqrt (u.2.1 : ℝ) + ‖u.2.2‖)) ^ (-q)) :=
    (ENNReal.measurable_ofReal.comp
      ((Real.continuous_sqrt.measurable.comp
        (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_snd))).add
        (continuous_norm.measurable.comp (measurable_snd.comp measurable_snd)))).pow_const (-q)
  have hdiff_m : Measurable (fun z : ((Ω × (ℝ≥0 × E)) × ℝ≥0) × E ↦
      ‖v (z.1.2 + z.1.1.2.1) z.1.1.1 (z.2 + z.1.1.2.2) -
        v z.1.2 z.1.1.1 z.2‖ₑ ^ p) :=
    (((hm.measurable.comp
      (((measurable_snd.comp measurable_fst).add
        (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).prodMk
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.add (measurable_snd.comp
            (measurable_snd.comp (measurable_fst.comp measurable_fst))))))).sub
      (hm.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            measurable_snd)))).eNorm).pow_const p
  have hinner_x : Measurable (fun z : (Ω × (ℝ≥0 × E)) × ℝ≥0 ↦
      ∫⁻ x : E, ‖v (z.2 + z.1.2.1) z.1.1 (x + z.1.2.2) - v z.2 z.1.1 x‖ₑ ^ p ∂volume) :=
    hdiff_m.lintegral_prod_right'
  have hset : MeasurableSet {z : (Ω × (ℝ≥0 × E)) × ℝ≥0 |
      z.2 ∈ Ioc (0 : ℝ≥0) (T - z.1.2.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        (measurable_const.sub (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  have hinner_t : Measurable (fun u : Ω × (ℝ≥0 × E) ↦
      ∫⁻ t in Ioc (0 : ℝ≥0) (T - u.2.1), ∫⁻ x : E,
        ‖v (t + u.2.1) u.1 (x + u.2.2) - v t u.1 x‖ₑ ^ p ∂volume ∂nnvolume) := by
    have heq : (fun u : Ω × (ℝ≥0 × E) ↦
        ∫⁻ t in Ioc (0 : ℝ≥0) (T - u.2.1), ∫⁻ x : E,
          ‖v (t + u.2.1) u.1 (x + u.2.2) - v t u.1 x‖ₑ ^ p ∂volume ∂nnvolume) =
        fun u : Ω × (ℝ≥0 × E) ↦
          ∫⁻ t, {z : (Ω × (ℝ≥0 × E)) × ℝ≥0 | z.2 ∈ Ioc (0 : ℝ≥0) (T - z.1.2.1)}.indicator
            (fun z ↦ ∫⁻ x : E,
              ‖v (z.2 + z.1.2.1) z.1.1 (x + z.1.2.2) - v z.2 z.1.1 x‖ₑ ^ p ∂volume)
            (u, t) ∂nnvolume := by
      ext u
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Ioc (0 : ℝ≥0) (T - u.2.1)
      · simp only [Set.indicator, Set.mem_ofPred_eq, ht, ↓reduceIte]
      · simp only [Set.indicator, Set.mem_ofPred_eq, ht, ↓reduceIte]
    rw [heq]
    exact (hinner_x.indicator hset).lintegral_prod_right'
  exact hwt.mul hinner_t

/-- **Stochastic parabolic Sobolev–Hölder embedding**: if `v` is jointly strongly measurable, a.s.
space-time continuous, lies in `L^p(Ω × (0, T] × ℝ^d)`, and satisfies an `L^p` space-time modulus
bound of order `s` with `3 * α < s - (d + 2) / p`, then `v` is a.s. uniformly bounded and
space-time `α`-Hölder continuous on `[0, T] × ℝ^d`. -/
theorem ae_hasFiniteSpaceTimeHolder_of_parabolic_modulus
    (d : ℕ) {p s : ℝ} {T α : ℝ≥0}
    (hp : 1 ≤ p) (hT : 0 < T) (hα : (0 : ℝ) < α)
    (hcrit : 3 * (α : ℝ) < s - ((d : ℝ) + 2) / p)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [SigmaFinite P]
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : StronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ v q.1 q.2.1 q.2.2))
    (hv_Lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖v t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) < ⊤)
    (hmod : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ τ ∈ Ioc (0 : ℝ≥0) (min 1 T),
        ∀ h ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ‖v (t + τ) ω (x + h) - v t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ≤
          C * (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (p * s))
    (hv_cont : ∀ᵐ ω ∂P, Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ v z.1 ω z.2)) :
    ∀ᵐ ω ∂P,
      (∃ M : ℝ, ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), z.1 ≤ T → |v z.1 ω z.2| ≤ M) ∧
      (∃ L : ℝ, ∀ z₁ z₂ : ℝ≥0 × EuclideanSpace ℝ (Fin d), z₁.1 ≤ T → z₂.1 ≤ T →
        |v z₁.1 ω z₁.2 - v z₂.1 ω z₂.2| ≤ L * (dist z₁.1 z₂.1 + dist z₁.2 z₂.2) ^ (α : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let γ : ℝ := ((d : ℝ) + 2) / p + 2 * (α : ℝ)
  have hsγ : 0 < s - γ := by dsimp only [γ]; linarith
  let ε : ℝ := min (p * (s - γ)) 1
  have hε0 : 0 < ε := lt_min (mul_pos hp0 hsγ) zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hε_le : ε ≤ p * (s - γ) := min_le_left _ _
  obtain ⟨C, hC_ne, hC⟩ := hmod
  let q : ℝ := p * γ + (d : ℝ) + 2
  let G : Ω → ℝ≥0 × E → ℝ≥0∞ := fun ω r ↦
    (ENNReal.ofReal (Real.sqrt (r.1 : ℝ) + ‖r.2‖)) ^ (-q) *
      ∫⁻ t in Ioc (0 : ℝ≥0) (T - r.1), ∫⁻ x : E,
        ‖v (t + r.1) ω (x + r.2) - v t ω x‖ₑ ^ p ∂volume ∂nnvolume
  have hG_meas : Measurable (Function.uncurry G) :=
    measurable_parabolicSlobodeckij_integrand (T := T) (p := p) (q := q) hm
  let μ : Measure (ℝ≥0 × E) := (nnvolume.restrict (Ioc (0 : ℝ≥0) (min 1 T))).prod
    (volume.restrict (closedBall (0 : E) 1))
  have hJ_eq : ∀ ω, parabolicSlobodeckij T p γ (fun z ↦ v z.1 ω z.2) = ∫⁻ r, G ω r ∂μ := by
    intro ω
    rw [parabolicSlobodeckij_def]
    exact (lintegral_prod (G ω)
      (show Measurable (G ω) from
        hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
  have hJ_int : (∫⁻ ω, parabolicSlobodeckij T p γ (fun z ↦ v z.1 ω z.2) ∂P) < ⊤ := by
    have hswap : (∫⁻ ω, parabolicSlobodeckij T p γ (fun z ↦ v z.1 ω z.2) ∂P) =
        ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T), ∫⁻ h in closedBall (0 : E) 1,
          (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-q) *
            (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
              ‖v (t + τ) ω (x + h) - v t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P)
          ∂volume ∂nnvolume := by
      have hL : (∫⁻ ω, parabolicSlobodeckij T p γ (fun z ↦ v z.1 ω z.2) ∂P) =
          ∫⁻ ω, ∫⁻ r, G ω r ∂μ ∂P := lintegral_congr hJ_eq
      have hG_swap : Measurable (fun u : (ℝ≥0 × E) × Ω ↦ G u.2 u.1) :=
        hG_meas.comp measurable_swap
      rw [hL, lintegral_lintegral_swap hG_meas.aemeasurable,
        lintegral_prod (fun r : ℝ≥0 × E ↦ ∫⁻ ω, G ω r ∂P)
          hG_swap.lintegral_prod_right'.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      refine setLIntegral_congr_fun measurableSet_closedBall fun h _ ↦ ?_
      have hr_pos : 0 < Real.sqrt (τ : ℝ) + ‖h‖ :=
        add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hτ.1)) (norm_nonneg h)
      have hw_ne : (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-q) ≠ ⊤ := by
        rw [ENNReal.ofReal_rpow_of_pos hr_pos]; exact ENNReal.ofReal_ne_top
      exact lintegral_const_mul' _ _ hw_ne
    rw [hswap]
    let K : ℝ≥0∞ := C * ENNReal.ofReal ((2 : ℝ) ^ (p * (s - γ) - ε))
    have hK_ne : K ≠ ⊤ := ENNReal.mul_ne_top hC_ne ENNReal.ofReal_ne_top
    calc ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T), ∫⁻ h in closedBall (0 : E) 1,
          (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-q) *
            (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E,
              ‖v (t + τ) ω (x + h) - v t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P)
          ∂volume ∂nnvolume
        ≤ ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T), ∫⁻ h in closedBall (0 : E) 1,
            K * (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-((d : ℝ) + 2 - ε))
            ∂volume ∂nnvolume := by
          refine setLIntegral_mono' measurableSet_Ioc fun τ hτ ↦
            setLIntegral_mono' measurableSet_closedBall fun h hh ↦ ?_
          have hr_pos : 0 < Real.sqrt (τ : ℝ) + ‖h‖ :=
            add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hτ.1)) (norm_nonneg h)
          have hr_le2 : Real.sqrt (τ : ℝ) + ‖h‖ ≤ 2 := by
            have h1 : Real.sqrt (τ : ℝ) ≤ 1 := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt (by exact_mod_cast (hτ.2.trans (min_le_left 1 T)))
            have h2 : ‖h‖ ≤ 1 := mem_closedBall_zero_iff.mp hh
            linarith
          refine (mul_le_mul_of_nonneg_left (hC τ hτ h hh) (zero_le (a := _))).trans ?_
          rw [mul_left_comm, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (zero_le (a := _))
          rw [ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_rpow_of_pos hr_pos,
            ENNReal.ofReal_rpow_of_pos hr_pos,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.rpow_add hr_pos,
            show -q + p * s = (p * (s - γ) - ε) + (-((d : ℝ) + 2 - ε)) by dsimp only [q]; ring,
            Real.rpow_add hr_pos]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hr_pos.le hr_le2 (sub_nonneg.mpr hε_le))
            (Real.rpow_nonneg hr_pos.le _)
      _ = K * ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T), ∫⁻ h in closedBall (0 : E) 1,
            (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-((d : ℝ) + 2 - ε))
            ∂volume ∂nnvolume := by
          simp_rw [lintegral_const_mul' _ _ hK_ne]
      _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hK_ne)
          (lintegral_parabolic_weight_lt_top d hε0 hε1)
  have hLp_ae : ∀ᵐ ω ∂P,
      (∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ‖v t ω x‖ₑ ^ p ∂volume ∂nnvolume) < ⊤ :=
    ae_lt_top' (by
      have h1 : Measurable (fun z : (Ω × ℝ≥0) × E ↦ ‖v z.1.2 z.1.1 z.2‖ₑ ^ p) :=
        (hm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const p
      exact h1.lintegral_prod_right'.lintegral_prod_right'.aemeasurable) hv_Lp.ne
  have hJ_ae : ∀ᵐ ω ∂P, parabolicSlobodeckij T p γ (fun z ↦ v z.1 ω z.2) < ⊤ :=
    ae_lt_top' (by
      have hfun : (fun ω ↦ parabolicSlobodeckij T p γ (fun z ↦ v z.1 ω z.2)) =
          fun ω ↦ ∫⁻ r, G ω r ∂μ := funext hJ_eq
      rw [hfun]
      exact hG_meas.lintegral_prod_right'.aemeasurable) hJ_int.ne
  filter_upwards [hv_cont, hLp_ae, hJ_ae] with ω hω_cont hω_Lp hω_J
  exact hasFiniteSpaceTimeHolder_of_parabolicSlobodeckij_lt_top d hp hT hα hω_cont hω_Lp hω_J

end StochasticFiniteness

end ProbabilityTheory
