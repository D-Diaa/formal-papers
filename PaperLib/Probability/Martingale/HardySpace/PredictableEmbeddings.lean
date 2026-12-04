module

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import PaperLib.Probability.Martingale.HardySpace.Basic
public import PaperLib.Probability.Martingale.HardySpace.Inequalities

import PaperLib.Probability.Martingale.Transform.Basic
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Sub-Quadratic Predictable Embeddings for Martingale Hardy Spaces

This module establishes the sub-quadratic predictable embeddings ($0 < p \le 2$) for discrete-time
real-valued martingales on a filtered finite measure space $(\Omega, \mathcal{F}, \mu)$ with
$(\mathcal{F}_n)_{n \in \mathbb{N}}$ in Lean with standard axioms, using predictable stopping of
martingale transforms, $L^2$ Doob/Pythagorean identities, and layer-cake integration:

1. $\mathcal{Q}_p \hookrightarrow H_p^*$:
   `MeasureTheory.Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardyQNorm_of_le_two`.
2. $\mathcal{Q}_p \hookrightarrow H_p^s$:
   `MeasureTheory.Martingale.eMartingaleHardysNorm_le_eMartingaleHardyQNorm_of_le_two`.
3. $\mathcal{P}_p \hookrightarrow H_p^S$:
   `MeasureTheory.Martingale.eMartingaleHardySNorm_le_eMartingaleHardyPNorm_of_le_two`.
4. $\mathcal{P}_p \hookrightarrow H_p^s$:
   `MeasureTheory.Martingale.eMartingaleHardysNorm_le_eMartingaleHardyPNorm_of_le_two`.

## Main declarations

* `MeasureTheory.Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardyQNorm_of_le_two`,
  `MeasureTheory.Martingale.eMartingaleHardysNorm_le_eMartingaleHardyQNorm_of_le_two`,
  `MeasureTheory.Martingale.eMartingaleHardySNorm_le_eMartingaleHardyPNorm_of_le_two`,
  `MeasureTheory.Martingale.eMartingaleHardysNorm_le_eMartingaleHardyPNorm_of_le_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Layer-cake tail-bound and stopping infrastructure -/

section Helpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma le_mul_iInf₂ {ι : Type*} {p : ι → Prop} {f : ι → ℝ≥0∞} {a c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) (h : ∀ i, p i → a ≤ c * f i) :
    a ≤ c * ⨅ i, ⨅ (_ : p i), f i := by
  rw [mul_comm c, ← ENNReal.div_le_iff_le_mul (.inl hc0) (.inl hc_top)]
  exact le_iInf₂ fun i hi ↦ (ENNReal.div_le_iff_le_mul (.inl hc0) (.inl hc_top)).mpr
    ((h i hi).trans_eq (mul_comm c _))

private lemma le_mul_iInf₂_ofReal_rpow {ι : Type*} {P : ι → Prop} {f : ι → ℝ≥0∞}
    {a : ℝ≥0∞} {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (h : ∀ i, P i → a ≤ ENNReal.ofReal c ^ (1 / p) * f i) :
    a ≤ ENNReal.ofReal c ^ (1 / p) * ⨅ i, ⨅ (_ : P i), f i :=
  le_mul_iInf₂ (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_ne_top).ne'
    (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp.le) ENNReal.ofReal_ne_top) h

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

private lemma lintegral_min_sq_le_of_lt_two_unit {p v : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hv : 0 ≤ v) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 3)) *
        min (ENNReal.ofReal v ^ 2) (ENNReal.ofReal t ^ 2) ≤
      ENNReal.ofReal (2 / (2 - p) * v ^ p) := by
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  rcases eq_or_lt_of_le hv with rfl | hv_pos; · simp [Real.zero_rpow hp0.ne']
  let g : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (p * t ^ (p - 3)) * min (ENNReal.ofReal v ^ 2) (ENNReal.ofReal t ^ 2)
  change ∫⁻ t in Ioi (0 : ℝ), g t ≤ _
  rw [(Ioc_union_Ioi_eq_Ioi hv_pos.le).symm,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have h1 : ∫⁻ t in Ioc (0 : ℝ) v, g t = ENNReal.ofReal (v ^ p) := by
    rw [show ∫⁻ t in Ioc (0 : ℝ) v, g t =
          ∫⁻ t in Ioc (0 : ℝ) v, ENNReal.ofReal (p * t ^ (p - 1)) from
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          dsimp only [g]; have ht0 : 0 < t := ht.1
          rw [min_eq_right (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal ht.2) 2),
            ← ENNReal.ofReal_pow ht0.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; have hpow : t ^ (p - 3) * t ^ 2 = t ^ (p - 1) := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; congr 1; norm_num; ring
          linear_combination p * hpow,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul _).1
        (by filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
            exact mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)),
      ← intervalIntegral.integral_of_le hv_pos.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)), show p - 1 + 1 = p by ring,
      Real.zero_rpow hp0.ne', sub_zero]
    congr 1; field_simp [hp0.ne']
  have h2 : ∫⁻ t in Ioi v, g t = ENNReal.ofReal (p / (2 - p) * v ^ p) := by
    rw [show ∫⁻ t in Ioi v, g t =
          ∫⁻ t in Ioi v, ENNReal.ofReal (p * v ^ 2 * t ^ (p - 3)) from
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          dsimp only [g]; have ht0 : 0 < t := hv_pos.trans (mem_Ioi.mp ht)
          rw [min_eq_left (pow_le_pow_left₀ (zero_le : 0 ≤ ENNReal.ofReal v)
            (ENNReal.ofReal_le_ofReal (mem_Ioi.mp ht).le) 2), ← ENNReal.ofReal_pow hv,
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hv_pos).const_mul _)
        (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
            exact mul_nonneg (by positivity) (Real.rpow_nonneg (hv_pos.trans ht).le _)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hv_pos]
    congr 1; have hpow : v ^ 2 * v ^ (p - 3 + 1) = v ^ p := by
      rw [← Real.rpow_natCast v 2, ← Real.rpow_add hv_pos]; congr 1; norm_num; ring
    rw [show p * v ^ 2 * (-v ^ (p - 3 + 1) / (p - 3 + 1)) =
      p / (2 - p) * (v ^ 2 * v ^ (p - 3 + 1)) by
        rw [show p - 3 + 1 = -(2 - p) by ring]; field_simp [h2p.ne'], hpow]
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); field_simp [h2p.ne']; ring

private lemma lintegral_rpow_le_of_tail_min_sq [IsFiniteMeasure μ] {U V : Ω → ℝ≥0∞}
    (hU_meas : Measurable U) (hV_meas : Measurable V) (hV_ae : ∀ᵐ ω ∂μ, V ω < ⊤)
    {p c : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hc : 0 ≤ c)
    (htail : ∀ x : ℝ, 0 < x → μ {ω | ENNReal.ofReal x < U ω} ≤
      μ {ω | ENNReal.ofReal x < V ω} +
        ENNReal.ofReal (c / x ^ 2) * ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) :
    ∫⁻ ω, U ω ^ p ∂μ ≤ ENNReal.ofReal (1 + 2 * c / (2 - p)) * ∫⁻ ω, V ω ^ p ∂μ := by
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  let Vr : Ω → ℝ := fun ω ↦ (V ω).toReal
  have hVr_meas : Measurable Vr := ENNReal.measurable_toReal.comp hV_meas
  have hVr_nn : ∀ ω, 0 ≤ Vr ω := fun _ ↦ ENNReal.toReal_nonneg
  have hVcake :=
    lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall hVr_nn) hVr_meas.aemeasurable hp0
  have hV_eq_lint : ∫⁻ ω, ENNReal.ofReal (Vr ω ^ p) ∂μ = ∫⁻ ω, V ω ^ p ∂μ := lintegral_congr_ae
    (hV_ae.mono fun ω hω ↦ by
      dsimp only [Vr]; rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal hω.ne])
  have htonelli : ENNReal.ofReal p * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (c / x ^ 2) *
        (∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) * ENNReal.ofReal (x ^ (p - 1)) ≤
      ENNReal.ofReal (2 * c / (2 - p)) * ∫⁻ ω, V ω ^ p ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint_eq : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal p * (ENNReal.ofReal (c / x ^ 2) *
          (∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) * ENNReal.ofReal (x ^ (p - 1)))) =
        ENNReal.ofReal c * ∫⁻ x in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (p * x ^ (p - 3)) *
          min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hpow : p * ((c / x ^ 2) * x ^ (p - 1)) = c * (p * x ^ (p - 3)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx0.le, mul_assoc,
          ← Real.rpow_add hx0]; ring_nf
      rw [show ENNReal.ofReal p * (ENNReal.ofReal (c / x ^ 2) *
            (∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) * ENNReal.ofReal (x ^ (p - 1))) =
          ENNReal.ofReal c * (ENNReal.ofReal (p * x ^ (p - 3)) *
            ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) by
        rw [mul_assoc (ENNReal.ofReal (c / x ^ 2)), mul_comm (∫⁻ _, _ ∂μ),
          ← mul_assoc (ENNReal.ofReal (c / x ^ 2)), ← ENNReal.ofReal_mul (by positivity),
          ← mul_assoc (ENNReal.ofReal p), ← ENNReal.ofReal_mul hp0.le, hpow,
          ENNReal.ofReal_mul hc, mul_assoc],
        ← lintegral_const_mul'' _ ((hV_meas.pow_const 2).min measurable_const).aemeasurable]
    have hinner : ∫⁻ ω, (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p * x ^ (p - 3)) *
          min (V ω ^ 2) (ENNReal.ofReal x ^ 2)) ∂μ ≤
        ENNReal.ofReal (2 / (2 - p)) * ∫⁻ ω, V ω ^ p ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (hV_ae.mono fun ω hω ↦ ?_)
      have heq : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p * x ^ (p - 3)) *
            min (V ω ^ 2) (ENNReal.ofReal x ^ 2)) =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p * x ^ (p - 3)) *
            min (ENNReal.ofReal (Vr ω) ^ 2) (ENNReal.ofReal x ^ 2) := by
        simp_rw [Vr, ENNReal.ofReal_toReal hω.ne]
      rw [heq]
      refine (lintegral_min_sq_le_of_lt_two_unit hp0 hp2 (hVr_nn ω)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (hVr_nn ω) hp0.le, ENNReal.ofReal_toReal hω.ne]
    rw [hint_eq, lintegral_lintegral_swap ((((measurable_id.pow_const _).const_mul
        _).ennreal_ofReal.comp measurable_fst).mul (((hV_meas.pow_const 2).comp
        measurable_snd).min ((measurable_id.ennreal_ofReal.pow_const 2).comp
        measurable_fst))).aemeasurable]
    refine (mul_le_mul_right hinner _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc, show c * (2 / (2 - p)) = 2 * c / (2 - p) by ring]
  have hm1 : AEMeasurable (fun x : ℝ ↦ μ {ω | x < Vr ω} * ENNReal.ofReal (x ^ (p - 1)))
      (volume.restrict (Ioi 0)) :=
    ((Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ hst.trans_lt h).mul
      (measurable_id.pow_const _).ennreal_ofReal).aemeasurable
  have hK_bound : ∀ K : ℕ,
      ∫⁻ ω, min (U ω) (K : ℝ≥0∞) ^ p ∂μ ≤
        ENNReal.ofReal (1 + 2 * c / (2 - p)) * ∫⁻ ω, V ω ^ p ∂μ := fun K ↦ by
    let UK : Ω → ℝ≥0∞ := fun ω ↦ min (U ω) (K : ℝ≥0∞)
    let Ur : Ω → ℝ := fun ω ↦ (UK ω).toReal
    have hUK_lt : ∀ ω, UK ω < ⊤ := fun ω ↦
      (min_le_right _ _).trans_lt (ENNReal.natCast_lt_top K)
    have hUr_meas : Measurable Ur := ENNReal.measurable_toReal.comp (hU_meas.min measurable_const)
    have hUr_nn : ∀ ω, 0 ≤ Ur ω := fun _ ↦ ENNReal.toReal_nonneg
    have hUcake :=
      lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall hUr_nn) hUr_meas.aemeasurable hp0
    rw [show ∫⁻ ω, UK ω ^ p ∂μ = ∫⁻ ω, ENNReal.ofReal (Ur ω ^ p) ∂μ from
        lintegral_congr fun ω ↦ by
          dsimp only [Ur]
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
            ENNReal.ofReal_toReal (hUK_lt ω).ne],
      hUcake]
    have htailK : ∀ x : ℝ, 0 < x → μ {ω | x < Ur ω} ≤ μ {ω | x < Vr ω} +
        ENNReal.ofReal (c / x ^ 2) * ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ :=
      fun x hx ↦ by
      have hUr_sub : {ω | x < Ur ω} ⊆ {ω | ENNReal.ofReal x < U ω} := fun ω hω ↦ by
        have h1 : ENNReal.ofReal x < UK ω :=
          (ENNReal.ofReal_lt_iff_lt_toReal hx.le (hUK_lt ω).ne).mpr hω
        exact h1.trans_le (min_le_left _ _)
      have hV_set : μ {ω | ENNReal.ofReal x < V ω} = μ {ω | x < Vr ω} := measure_congr
        (hV_ae.mono fun ω hω ↦ by
          simpa [Vr] using ENNReal.ofReal_lt_iff_lt_toReal hx.le hω.ne)
      exact (measure_mono hUr_sub).trans ((htail x hx).trans_eq (by rw [hV_set]))
    calc ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < Ur ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (μ {ω | t < Vr ω} * ENNReal.ofReal (t ^ (p - 1)) + (ENNReal.ofReal (c / t ^ 2) *
              ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal t ^ 2) ∂μ) * ENNReal.ofReal (t ^ (p - 1))) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_) _
          have := htailK x (mem_Ioi.mp hx); rw [← add_mul]; gcongr
      _ = ENNReal.ofReal p *
              (∫⁻ x in Ioi (0 : ℝ), μ {ω | x < Vr ω} * ENNReal.ofReal (x ^ (p - 1))) +
            ENNReal.ofReal p * (∫⁻ x in Ioi (0 : ℝ), (ENNReal.ofReal (c / x ^ 2) *
              ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) * ENNReal.ofReal (x ^ (p - 1))) := by
          have := lintegral_add_left' hm1 (fun x ↦ (ENNReal.ofReal (c / x ^ 2) *
            ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) * ENNReal.ofReal (x ^ (p - 1)))
          simpa only [mul_add] using congrArg (ENNReal.ofReal p * ·) this
      _ ≤ ∫⁻ ω, V ω ^ p ∂μ + ENNReal.ofReal (2 * c / (2 - p)) * ∫⁻ ω, V ω ^ p ∂μ :=
          add_le_add (by rw [← hV_eq_lint, hVcake]) htonelli
      _ = ENNReal.ofReal (1 + 2 * c / (2 - p)) * ∫⁻ ω, V ω ^ p ∂μ := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  have hU_sup : (fun ω ↦ U ω ^ p) = fun ω ↦ ⨆ K : ℕ, min (U ω) (K : ℝ≥0∞) ^ p :=
    funext fun ω ↦ by
      rw [← ENNReal.iSup_rpow_of_nonneg hp0.le]; congr 1
      rcases eq_top_or_lt_top (U ω) with htop | hlt
      · simp only [htop, min_top_left]; symm; rw [eq_top_iff]; refine le_of_forall_lt fun r hr ↦ ?_
        obtain ⟨K, hK⟩ := exists_nat_gt r.toReal
        have hKpos : (0 : ℝ) < K := by linarith [ENNReal.toReal_nonneg (a := r)]
        refine lt_of_lt_of_le ?_ (le_iSup (fun n : ℕ ↦ (n : ℝ≥0∞)) K)
        rw [← ENNReal.ofReal_toReal hr.ne, show (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) by simp]
        exact (ENNReal.ofReal_lt_ofReal_iff hKpos).mpr hK
      · obtain ⟨K, hK⟩ := exists_nat_ge (U ω).toReal
        exact le_antisymm (le_iSup_of_le K (le_min le_rfl (by
          rw [← ENNReal.ofReal_toReal hlt.ne, show (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) by simp]
          exact ENNReal.ofReal_le_ofReal hK))) (iSup_le fun _ ↦ min_le_left _ _)
  rw [hU_sup, lintegral_iSup (fun K ↦ (hU_meas.min measurable_const).pow_const p)
    fun _ _ hmn ω ↦ ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr hmn)) hp0.le]
  exact iSup_le hK_bound

private lemma eLpNorm_le_of_tail_min_sq [IsFiniteMeasure μ] {u : ℕ → Ω → ℝ≥0∞}
    {U_inf V : Ω → ℝ≥0∞} (hu_meas : ∀ N, Measurable (u N))
    (hu_mono : ∀ ω, Monotone (fun N ↦ u N ω)) (hU_sup : ∀ ω, U_inf ω = ⨆ N, u N ω)
    (hU_sm : AEStronglyMeasurable U_inf μ) (hV_meas : Measurable V)
    {p c : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hc : 0 ≤ c)
    (htail : (∀ᵐ ω ∂μ, V ω < ⊤) → ∀ N : ℕ, ∀ x : ℝ, 0 < x →
      μ {ω | ENNReal.ofReal x < u N ω} ≤ μ {ω | ENNReal.ofReal x < V ω} +
        ENNReal.ofReal (c / x ^ 2) * ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) :
    eLpNorm U_inf (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (1 + 2 * c / (2 - p)) ^ (1 / p) * eLpNorm V (ENNReal.ofReal p) μ := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rcases eq_top_or_lt_top (eLpNorm V (ENNReal.ofReal p) μ) with htop | hlt_top
  · rw [htop, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr
      (by have : 0 < 2 - p := sub_pos.mpr hp2; positivity)) ENNReal.ofReal_ne_top).ne']
    exact le_top
  have hV_lt : ∫⁻ ω, V ω ^ p ∂μ < ⊤ := by
    have h1 := ENNReal.rpow_lt_top_of_nonneg hp0.le hlt_top.ne
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hV_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h1
    simp_rw [eNorm_eq_self] at h1
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
  have hV_ae : ∀ᵐ ω ∂μ, V ω < ⊤ :=
    (ae_lt_top (hV_meas.pow_const p) hV_lt.ne).mono fun ω hω ↦ by
      by_contra! htop_ω; rw [top_le_iff] at htop_ω
      rw [htop_ω, ENNReal.top_rpow_of_pos hp0] at hω; exact lt_irrefl ⊤ hω
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hU_sm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hV_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  rw [lintegral_iSup_rpow_eq hu_meas hu_mono hU_sup hp0]
  refine (ENNReal.rpow_le_rpow (iSup_le fun N ↦ lintegral_rpow_le_of_tail_min_sq (hu_meas N)
    hV_meas hV_ae hp0 hp2 hc (htail hV_ae N)) (one_div_nonneg.mpr hp0.le)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)]

private lemma tail_le_of_sq_integral_le_min {U Y V : Ω → ℝ≥0∞} (hY_meas : Measurable Y)
    {x : ℝ} (hx : 0 < x) (hY2 : ∫⁻ ω, Y ω ^ (2 : ℝ) ∂μ ≤
      ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ)
    (hsub : {ω | ENNReal.ofReal x < U ω} ≤ᵐ[μ]
      ({ω | ENNReal.ofReal x < V ω} ∪ {ω | ENNReal.ofReal x < Y ω} : Set Ω)) :
    μ {ω | ENNReal.ofReal x < U ω} ≤ μ {ω | ENNReal.ofReal x < V ω} +
      ENNReal.ofReal (1 / x ^ 2) * ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
  have hmarkov : ENNReal.ofReal (x ^ 2) * μ {ω | ENNReal.ofReal x < Y ω} ≤
      ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
    refine le_trans ?_ hY2
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' (measurableSet_lt measurable_const hY_meas) fun ω hω ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [ENNReal.ofReal_pow hx.le, ← ENNReal.rpow_natCast (ENNReal.ofReal x) 2, Nat.cast_ofNat]
    exact ENNReal.rpow_le_rpow (le_of_lt hω) zero_le_two
  have hcheb : μ {ω | ENNReal.ofReal x < Y ω} ≤
      ENNReal.ofReal (1 / x ^ 2) * ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
    have hmul := mul_le_mul_right hmarkov (ENNReal.ofReal (x ^ 2)⁻¹)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg x)),
      inv_mul_cancel₀ (sq_pos_of_pos hx).ne', ENNReal.ofReal_one, one_mul,
      inv_eq_one_div] at hmul
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (by gcongr))

private lemma filter_range_antitone_eq_range_succ {A : ℕ → Set Ω}
    (hA : ∀ ⦃j k⦄, j ≤ k → A k ⊆ A j) (m : ℕ) (ω : Ω)
    [DecidablePred (fun k ↦ ω ∈ A k)]
    (hK : ((Finset.range m).filter (fun k ↦ ω ∈ A k)).Nonempty) :
    (Finset.range m).filter (fun k ↦ ω ∈ A k) =
      Finset.range (((Finset.range m).filter (fun k ↦ ω ∈ A k)).max' hK + 1) := by
  set K := (Finset.range m).filter (fun k ↦ ω ∈ A k)
  set kstar := K.max' hK
  have hkstar_mem : kstar ∈ K := Finset.max'_mem K hK
  have hkstar_lt : kstar < m := (Finset.mem_filter.mp hkstar_mem).1 |> Finset.mem_range.mp
  have hkstar_A : ω ∈ A kstar := (Finset.mem_filter.mp hkstar_mem).2
  ext j; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun hj ↦ Finset.le_max' K j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, hj.2⟩),
    fun hj ↦ ⟨hj.trans_lt hkstar_lt, hA hj hkstar_A⟩⟩

end Helpers

/-! ### 2. Predictable stopping setup and $0 < p \le 2$ embeddings -/

section PredEmbeddingsLeTwo

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma predStop_setup [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {ϱ : ℕ → Ω → ℝ≥0∞} (hϱ_pred : IsPredictableControl ℱ ϱ) (N : ℕ) {x : ℝ} (_hx : 0 < x) :
    let M' : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
    let A : ℕ → Set Ω := fun k ↦ {ω | ϱ k ω ≤ ENNReal.ofReal x}
    let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
      | 0 => 0
      | k + 1 => if k < N then (A k).indicator 1 ω else 0
    let Y := MeasureTheory.martingaleTransform H M'
    Martingale Y ℱ μ ∧ (∀ ω, Y 0 ω = 0) ∧
      (∀ ω, predictableControlLim ϱ ω ≤ ENNReal.ofReal x →
        (∀ k ≤ N, Y k ω = M' k ω) ∧
          partialSups (fun k ω' ↦ |Y k ω'|) N ω = partialSups (fun k ω' ↦ |M' k ω'|) N ω ∧
          martingaleQuadVarUpTo Y N ω = martingaleQuadVarUpTo M N ω) ∧
      (∀ᵐ ω ∂μ, predictableControlLim ϱ ω ≤ ENNReal.ofReal x →
        martingaleCondQuadVarUpTo Y ℱ μ N ω = martingaleCondQuadVarUpTo M ℱ μ N ω) := by
  intro M' A H Y
  have hM' : Martingale M' ℱ μ := martingale_sub_zero_local hM
  have hH_sm : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)) := fun k ↦ by
    dsimp only [H]; split_ifs
    · exact stronglyMeasurable_const.indicator
        (measurableSet_le (hϱ_pred.1 k) measurable_const)
    · exact stronglyMeasurable_const
  have hH_bdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1 := fun k ↦ .of_forall fun ω ↦ by
    dsimp only [H]; split_ifs <;> [by_cases h : ω ∈ A k <;> simp [h]; simp]
  have hY_mg : Martingale Y ℱ μ := hM'.martingaleTransform_of_bdd (R := fun _ ↦ 1) hH_sm hH_bdd
  have hY0 : ∀ ω, Y 0 ω = 0 := fun ω ↦ martingaleTransform_zero H M' ω
  have h_on : ∀ ω, predictableControlLim ϱ ω ≤ ENNReal.ofReal x →
      (∀ k ≤ N, Y k ω = M' k ω) ∧
        partialSups (fun k ω' ↦ |Y k ω'|) N ω = partialSups (fun k ω' ↦ |M' k ω'|) N ω ∧
        martingaleQuadVarUpTo Y N ω = martingaleQuadVarUpTo M N ω := fun ω hVx ↦ by
    have hA_all : ∀ k, ω ∈ A k := fun k ↦
      (le_iSup (fun j ↦ ϱ j ω) k).trans (by rwa [← predictableControlLim_def])
    have hY_eq : ∀ k ≤ N, Y k ω = M' k ω := fun k hk ↦ by
      change MeasureTheory.martingaleTransform H M' k ω = M' k ω
      have hsum : ∑ j ∈ Finset.range k, H (j + 1) ω • (M' (j + 1) ω - M' j ω) =
          ∑ j ∈ Finset.range k, (M' (j + 1) ω - M' j ω) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjN : j < N := (Finset.mem_range.mp hj).trans_le hk
          simp [H, hjN, hA_all j]
      rw [MeasureTheory.martingaleTransform_def, hsum, Finset.sum_range_sub (fun j ↦ M' j ω) k]
      simp [M']
    have hsup : partialSups (fun k ω' ↦ |Y k ω'|) N ω =
        partialSups (fun k ω' ↦ |M' k ω'|) N ω := by
      simp only [Pi.partialSups_apply, partialSups_apply]
      exact Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦
        congrArg (|·|) (hY_eq k (Finset.mem_Iic.mp hk))
    have hqv : martingaleQuadVarUpTo Y N ω = martingaleQuadVarUpTo M N ω := by
      rw [martingaleQuadVarUpTo_def, martingaleQuadVarUpTo_def, quadraticVariation_def,
        quadraticVariation_def]
      congr 2; exact Finset.sum_congr rfl fun k hk ↦ by
        have hk1 : k + 1 ≤ N := Finset.mem_range.mp hk
        rw [hY_eq (k + 1) hk1, hY_eq k (Nat.le_of_lt (Finset.mem_range.mp hk))]
        simp [M', sub_sub_sub_cancel_right]
    exact ⟨hY_eq, hsup, hqv⟩
  have hcond_step : ∀ k ∈ Finset.range N,
      extCondExp (ℱ k) μ (fun ω' ↦ ‖Y (k + 1) ω' - Y k ω'‖ₑ ^ 2) =ᵐ[μ]
        (A k).indicator (extCondExp (ℱ k) μ
          (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ₑ ^ 2)) := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    have hinc_Y : (fun ω' ↦ ‖Y (k + 1) ω' - Y k ω'‖ₑ ^ 2) =
        (A k).indicator (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ₑ ^ 2) := by
      ext ω'; rw [martingaleTransform_sub_prev]; dsimp only [H]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hkN h]
      by_cases hω' : ω' ∈ A k <;> simp [hω', smul_eq_mul, M', sub_sub_sub_cancel_right]
    rw [hinc_Y]; exact extCondExp_indicator_ae_eq (ℱ k)
      ((((hM.stronglyAdapted (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hM.stronglyAdapted k).mono (ℱ.le k))).eNorm.pow_const 2).aemeasurable
      (measurableSet_le (hϱ_pred.1 k) measurable_const)
  have hs_ae : ∀ᵐ ω ∂μ, predictableControlLim ϱ ω ≤ ENNReal.ofReal x →
      martingaleCondQuadVarUpTo Y ℱ μ N ω = martingaleCondQuadVarUpTo M ℱ μ N ω := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr hcond_step]
      with ω hω hVx
    have hA_all : ∀ k, ω ∈ A k := fun k ↦
      (le_iSup (fun j ↦ ϱ j ω) k).trans (by rwa [← predictableControlLim_def])
    rw [martingaleCondQuadVarUpTo_def, martingaleCondQuadVarUpTo_def]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hω k hk, Set.indicator_of_mem (hA_all k)]
  exact ⟨hY_mg, hY0, h_on, hs_ae⟩

private lemma predStop_quadCtrl_bound {M : ℕ → Ω → ℝ}
    (_hM : Martingale M ℱ μ) {ϱ : ℕ → Ω → ℝ≥0∞} (hctrl : IsPredQuadControl M ℱ μ ϱ)
    (N : ℕ) {x : ℝ} (_hx : 0 < x) :
    let M' : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
    let A : ℕ → Set Ω := fun k ↦ {ω | ϱ k ω ≤ ENNReal.ofReal x}
    let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
      | 0 => 0
      | k + 1 => if k < N then (A k).indicator 1 ω else 0
    let Y := MeasureTheory.martingaleTransform H M'
    martingaleQuadVarUpTo Y N ≤ᵐ[μ] fun ω ↦ min (predictableControlLim ϱ ω) (ENNReal.ofReal x) := by
  classical
  intro M' A H Y
  have hA_anti : ∀ ⦃j k⦄, j ≤ k → A k ⊆ A j := fun j k hjk ω hω ↦
    (hctrl.1.2 ω hjk).trans hω
  filter_upwards [ae_all_iff.mpr hctrl.2] with ω hω
  let K := (Finset.range N).filter (fun k ↦ ω ∈ A k)
  have hY_sq : martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) =
      ∑ k ∈ K, ‖M (k + 1) ω - M k ω‖ₑ ^ 2 := by
    rw [martingaleQuadVarUpTo_eq_sum_enorm_sq, ← ENNReal.rpow_mul,
      one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, Finset.sum_range_succ',
      martingaleDiff_zero, Pi.zero_apply, eNorm_zero, zero_pow two_ne_zero, add_zero,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k ↦ ω ∈ A k)]
    have h1 : ∑ k ∈ K, ‖MeasureTheory.martingaleDiff Y (k + 1) ω‖ₑ ^ 2 =
        ∑ k ∈ K, ‖M (k + 1) ω - M k ω‖ₑ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [martingaleDiff_succ, Pi.sub_apply, martingaleTransform_sub_prev]
        simp [H, Finset.mem_range.mp (Finset.mem_filter.mp hk).1,
          (Finset.mem_filter.mp hk).2, M', sub_sub_sub_cancel_right]
    have h2 : ∑ k ∈ (Finset.range N).filter (fun k ↦ ¬ ω ∈ A k),
        ‖MeasureTheory.martingaleDiff Y (k + 1) ω‖ₑ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [martingaleDiff_succ, Pi.sub_apply, martingaleTransform_sub_prev]
        simp [H, Finset.mem_range.mp (Finset.mem_filter.mp hk).1,
          (Finset.mem_filter.mp hk).2]
    rw [h1, h2, add_zero]
  by_cases hK : K.Nonempty
  · set kstar := K.max' hK
    have hk_mem : kstar ∈ K := Finset.max'_mem K hK
    have hk_eq : K = Finset.range (kstar + 1) := by
      dsimp only [K]; exact filter_range_antitone_eq_range_succ hA_anti N ω (by simpa [K] using hK)
    have hS_eq : martingaleQuadVarUpTo Y N ω = martingaleQuadVarUpTo M (kstar + 1) ω := by
      apply ENNReal.rpow_left_injective (show (2 : ℝ) ≠ 0 by norm_num)
      dsimp only
      have hR : martingaleQuadVarUpTo M (kstar + 1) ω ^ (2 : ℝ) =
          ∑ k ∈ Finset.range (kstar + 1), ‖M (k + 1) ω - M k ω‖ₑ ^ 2 := by
        rw [martingaleQuadVarUpTo_eq_sum_enorm_sq, ← ENNReal.rpow_mul,
          one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, Finset.sum_range_succ',
          martingaleDiff_zero, Pi.zero_apply, eNorm_zero, zero_pow two_ne_zero, add_zero]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [martingaleDiff_succ, Pi.sub_apply]
      rw [hY_sq, hk_eq, hR]
    have hk_A : ϱ kstar ω ≤ ENNReal.ofReal x := (Finset.mem_filter.mp hk_mem).2
    rw [hS_eq]
    exact (hω kstar).trans (le_min (by
      rw [predictableControlLim_def]; exact le_iSup (fun j ↦ ϱ j ω) kstar) hk_A)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hK, Finset.sum_empty] at hY_sq
    have hY0 : martingaleQuadVarUpTo Y N ω = 0 := by
      by_contra hne
      have : (0 : ℝ≥0∞) < martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) :=
        ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) (martingaleQuadVarUpTo_lt_top Y N ω).ne
      rw [hY_sq] at this; exact lt_irrefl 0 this
    rw [hY0]; exact zero_le

private lemma predStop_maxCtrl_bound {M : ℕ → Ω → ℝ}
    (_hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {ϱ : ℕ → Ω → ℝ≥0∞}
    (hctrl : IsPredMaxControl M ℱ μ ϱ) (N : ℕ) {x : ℝ} (_hx : 0 < x) :
    let M' : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
    let A : ℕ → Set Ω := fun k ↦ {ω | ϱ k ω ≤ ENNReal.ofReal x}
    let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
      | 0 => 0
      | k + 1 => if k < N then (A k).indicator 1 ω else 0
    let Y := MeasureTheory.martingaleTransform H M'
    ∀ n, (fun ω ↦ ‖Y n ω‖ₑ) ≤ᵐ[μ] fun ω ↦ min (predictableControlLim ϱ ω) (ENNReal.ofReal x) := by
  classical
  intro M' A H Y n
  have hA_anti : ∀ ⦃j k⦄, j ≤ k → A k ⊆ A j := fun j k hjk ω hω ↦
    (hctrl.1.2 ω hjk).trans hω
  filter_upwards [hM0, ae_all_iff.mpr hctrl.2] with ω hω0 hω
  have h0 : M 0 ω = 0 := hω0
  let K := (Finset.range (min n N)).filter (fun k ↦ ω ∈ A k)
  have hY_sum : Y n ω = ∑ k ∈ K, (M' (k + 1) ω - M' k ω) := by
    change MeasureTheory.martingaleTransform H M' n ω = _
    rw [MeasureTheory.martingaleTransform_def,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k ↦ k < N ∧ ω ∈ A k)]
    have h1 : (Finset.range n).filter (fun k ↦ k < N ∧ ω ∈ A k) = K := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, K]; tauto
    have h2 : ∑ k ∈ (Finset.range n).filter (fun k ↦ ¬ (k < N ∧ ω ∈ A k)),
        H (k + 1) ω • (M' (k + 1) ω - M' k ω) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hnot := (Finset.mem_filter.mp hk).2
        dsimp only [H]; by_cases hkN : k < N
        · have hnotA : ω ∉ A k := fun hA ↦ hnot ⟨hkN, hA⟩
          simp [hkN, hnotA]
        · simp [hkN]
    rw [h1, h2, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_filter.mp hk
    simp [H, (Finset.mem_range.mp hk'.1).trans_le (min_le_right _ _), hk'.2]
  by_cases hK : K.Nonempty
  · set kstar := K.max' hK
    have hk_mem : kstar ∈ K := Finset.max'_mem K hK
    have hk_eq : K = Finset.range (kstar + 1) := by
      dsimp only [K]
      exact filter_range_antitone_eq_range_succ hA_anti (min n N) ω (by simpa [K] using hK)
    have htele : Y n ω = M (kstar + 1) ω := by
      rw [hY_sum, hk_eq, Finset.sum_range_sub (fun k ↦ M' k ω) (kstar + 1)]
      simp [M', h0]
    rw [htele]
    exact (hω kstar).trans (le_min (by
      rw [predictableControlLim_def]; exact le_iSup (fun j ↦ ϱ j ω) kstar)
      (Finset.mem_filter.mp hk_mem).2)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hK, Finset.sum_empty] at hY_sum
    rw [hY_sum, eNorm_zero]; exact zero_le

private lemma predStop_quadCtrl_integrable_L2 [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {ϱ : ℕ → Ω → ℝ≥0∞} (hctrl : IsPredQuadControl M ℱ μ ϱ)
    (N : ℕ) {x : ℝ} (hx : 0 < x) :
    let M' : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
    let A : ℕ → Set Ω := fun k ↦ {ω | ϱ k ω ≤ ENNReal.ofReal x}
    let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
      | 0 => 0
      | k + 1 => if k < N then (A k).indicator 1 ω else 0
    let Y := MeasureTheory.martingaleTransform H M'
    Integrable (quadraticVariation Y N) μ ∧ (∀ n, MemLp (Y n) 2 μ) ∧
      ∫⁻ ω, martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) ∂μ ≤
        ∫⁻ ω, min (predictableControlLim ϱ ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
  intro M' A H Y
  have hsetup := predStop_setup hM hctrl.1 N hx
  have hY_mg : Martingale Y ℱ μ := hsetup.1
  have hS_le := predStop_quadCtrl_bound hM hctrl N hx
  have hS2_le : martingaleQuadVarUpTo Y N ^ (2 : ℝ) ≤ᵐ[μ]
      fun ω ↦ min (predictableControlLim ϱ ω ^ 2) (ENNReal.ofReal x ^ 2) :=
    hS_le.mono fun ω hω ↦ by
      dsimp only [Pi.pow_apply]
      have h2 : martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) = martingaleQuadVarUpTo Y N ω ^ 2 := by
        norm_cast
      rw [h2]
      exact le_min (pow_le_pow_left₀ zero_le (hω.trans (min_le_left _ _)) 2)
        (pow_le_pow_left₀ zero_le (hω.trans (min_le_right _ _)) 2)
  have hS2_int := lintegral_mono_ae hS2_le
  have hqvY_int : Integrable (quadraticVariation Y N) μ := by
    refine ⟨((hY_mg.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).aestronglyMeasurable, ?_⟩
    simp only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal (quadraticVariation_nonneg Y N _)]
    rw [show (fun ω ↦ ENNReal.ofReal (quadraticVariation Y N ω)) =
        fun ω ↦ martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) from funext fun ω ↦
        (martingaleQuadVarUpTo_sq Y N ω).symm]
    exact hS2_int.trans_lt ((lintegral_mono fun _ ↦ min_le_right _ _).trans_lt (by
      rw [lintegral_const]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        (measure_lt_top μ univ)))
  have hY_L2 : ∀ n, MemLp (Y n) 2 μ := fun n ↦ by
    have hqv_le : ∀ ω, quadraticVariation Y n ω ≤ quadraticVariation Y N ω := fun ω ↦ by
      rw [quadraticVariation_def, quadraticVariation_def]
      rcases le_or_gt n N with hnN | hNn
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN) fun _ _ _ ↦ sq_nonneg _
      · rw [Finset.sum_subset (Finset.range_mono hNn.le) fun k _ hkn ↦ ?_]
        have hkn' : ¬ k < N := fun hlt ↦ hkn (Finset.mem_range.mpr hlt)
        simp [Y, H, hkn']
    have hqv_n : Integrable (fun ω ↦ Real.sqrt (quadraticVariation Y n ω) ^ 2) μ := by
      have hsq_eq : (fun ω ↦ Real.sqrt (quadraticVariation Y n ω) ^ 2) = quadraticVariation Y n :=
        funext fun ω ↦ Real.sq_sqrt (quadraticVariation_nonneg Y n ω)
      rw [hsq_eq]
      exact hqvY_int.mono' ((hY_mg.stronglyAdapted.quadraticVariation n).mono
        (ℱ.le n)).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (quadraticVariation_nonneg Y n ω)]; exact hqv_le ω)
    have hV_Lp : MemLp (fun ω ↦ Real.sqrt (quadraticVariation Y n ω)) 2 μ := by
      refine (integrable_norm_rpow_iff (Real.continuous_sqrt.comp_stronglyMeasurable
        ((hY_mg.stronglyAdapted.quadraticVariation n).mono (ℱ.le n))).aestronglyMeasurable
        two_ne_zero ENNReal.ofNat_ne_top).mp ?_
      simpa only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ← Real.rpow_natCast, Nat.cast_ofNat] using hqv_n
    refine (hV_Lp.const_mul (n : ℝ)).mono'
      ((hY_mg.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hs := Finset.sum_range_sub (fun k ↦ Y k ω) n
    have hy0 := hsetup.2.1 ω; change Y 0 ω = 0 at hy0
    rw [hy0, sub_zero] at hs
    rw [Real.norm_eq_abs, ← hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ Real.sqrt (quadraticVariation Y n ω)) fun k hk ↦ ?_).trans (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl]))
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.norm_eq_abs, quadraticVariation_def]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ ‖Y (j + 1) ω - Y j ω‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hk)
  exact ⟨hqvY_int, hY_L2, hS2_int⟩

private lemma predStop_maxCtrl_integrable_L2 [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {ϱ : ℕ → Ω → ℝ≥0∞}
    (hctrl : IsPredMaxControl M ℱ μ ϱ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    let M' : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
    let A : ℕ → Set Ω := fun k ↦ {ω | ϱ k ω ≤ ENNReal.ofReal x}
    let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
      | 0 => 0
      | k + 1 => if k < N then (A k).indicator 1 ω else 0
    let Y := MeasureTheory.martingaleTransform H M'
    ∫⁻ ω, martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) ∂μ ≤
      ∫⁻ ω, min (predictableControlLim ϱ ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
  intro M' A H Y
  have hsetup := predStop_setup hM hctrl.1 N hx
  have hY_mg : Martingale Y ℱ μ := hsetup.1
  have hY_bdd := predStop_maxCtrl_bound hM hM0 hctrl N hx
  have hY_L2 : ∀ n, MemLp (Y n) 2 μ := fun n ↦
    (MemLp.of_bound ((hY_mg.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable x
      ((hY_bdd n).mono fun ω hω ↦ by
        have h1 : ‖Y n ω‖ₑ ≤ ENNReal.ofReal x := hω.trans (min_le_right _ _)
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hx.le,
          ← Real.norm_eq_abs] at h1)).mono_exponent le_rfl
  have hpyth := Martingale.integral_norm_sq_eq_add_quadraticVariation hY_mg hY_L2 N
  have hy0_sq : ∫ ω, ‖Y 0 ω‖ ^ 2 ∂μ = 0 := by
    have : ∀ ω, Y 0 ω = 0 := hsetup.2.1; simp [this]
  rw [hy0_sq, zero_add] at hpyth
  have hqv_int : Integrable (quadraticVariation Y N) μ := by
    have hbd : ∀ ω, quadraticVariation Y N ω ≤
        ∑ k ∈ Finset.range N, (‖Y (k + 1) ω‖ + ‖Y k ω‖) ^ 2 := fun ω ↦ by
      rw [quadraticVariation_def]
      exact Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    have hae : ∀ᵐ ω ∂μ, ‖quadraticVariation Y N ω‖ ≤ (N : ℝ) * (2 * x) ^ 2 := by
      filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range (N + 1)))).mpr
        fun k _ ↦ hY_bdd k] with ω hω
      rw [Real.norm_of_nonneg (quadraticVariation_nonneg Y N ω)]
      refine (hbd ω).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
      have hk1 : ‖Y (k + 1) ω‖ ≤ x := by
        have := (hω (k + 1) (Finset.mem_range.mpr (Nat.add_lt_add_right
          (Finset.mem_range.mp hk) 1))).trans (min_le_right _ _)
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hx.le,
          ← Real.norm_eq_abs] at this
      have hk0 : ‖Y k ω‖ ≤ x := by
        have := (hω k (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans
          (Nat.lt_succ_self N)))).trans (min_le_right _ _)
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hx.le,
          ← Real.norm_eq_abs] at this
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact (MemLp.of_bound ((hY_mg.stronglyAdapted.quadraticVariation N).mono
      (ℱ.le N)).aestronglyMeasurable ((N : ℝ) * (2 * x) ^ 2) hae).integrable one_le_two
  have hLHS : ∫⁻ ω, martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) ∂μ =
      ENNReal.ofReal (∫ ω, quadraticVariation Y N ω ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hqv_int
      (.of_forall fun ω ↦ quadraticVariation_nonneg Y N ω)]
    exact lintegral_congr fun ω ↦ martingaleQuadVarUpTo_sq Y N ω
  have hRHS : ENNReal.ofReal (∫ ω, ‖Y N ω‖ ^ 2 ∂μ) = ∫⁻ ω, ‖Y N ω‖ₑ ^ 2 ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hY_L2 N).norm.integrable_sq
      (.of_forall fun ω ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hLHS, ← hpyth, hRHS]
  refine lintegral_mono_ae ((hY_bdd N).mono fun ω hω ↦ ?_)
  exact le_min (pow_le_pow_left₀ zero_le (hω.trans (min_le_left _ _)) 2)
    (pow_le_pow_left₀ zero_le (hω.trans (min_le_right _ _)) 2)

/-- **Sub-quadratic predictable embedding $\mathcal{Q}_p \hookrightarrow H_p^*$**
($0 < p \le 2$): for every martingale `M` with `M 0 =ᵐ[μ] 0`,
$\|M^*\|_p \le K_p^*\,\|M\|_{\mathcal{Q}_p}$. -/
theorem Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardyQNorm_of_le_two [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ≤
      (if p < 2 then ENNReal.ofReal (1 + 8 / (2 - p)) ^ (1 / p) else 2) *
        eMartingaleHardyQNorm M ℱ μ (ENNReal.ofReal p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hlt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 2)]
    have h1 := hM.eMartingaleHardyMaxNorm_le_eMartingaleHardySNorm hM0 one_le_two
    have h4 : ENNReal.ofReal (discreteBdgConst 2) ^ (1 / (2 : ℝ)) = 2 := by
      rw [discreteBdgConst_two, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ENNReal.ofReal_pow
        zero_le_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
        mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]; norm_num
    rw [h4] at h1
    refine h1.trans ?_
    have hQ := eMartingaleHardySNorm_le_eMartingaleHardyQNorm (μ := μ) hM.stronglyAdapted
      (ENNReal.ofReal 2)
    gcongr
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, eMartingaleHardyMaxNorm_def,
    eMartingaleHardyQNorm_def]
  refine le_mul_iInf₂_ofReal_rpow (by have : 0 < 2 - p := sub_pos.mpr hlt; positivity) hp0
    fun ϱ hctrl ↦ ?_
  let M' : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
  have hM'_max : martingaleMaximal M =ᵐ[μ] martingaleMaximal M' :=
    hM0.mono fun ω hω0 ↦ iSup_congr fun n ↦ by
      have h0 : M 0 ω = 0 := hω0; simp only [M', h0, sub_zero]
  rw [eLpNorm_congr_eNorm_ae hM.stronglyAdapted.aestronglyMeasurable_martingaleMaximal
    (martingale_sub_zero_local hM).stronglyAdapted.aestronglyMeasurable_martingaleMaximal
    (hM'_max.mono fun ω h ↦ by simp only [eNorm_eq_self]; exact h)]
  refine (eLpNorm_le_of_tail_min_sq (V := predictableControlLim ϱ) (c := 4)
    (fun N ↦ ((martingale_sub_zero_local hM).stronglyAdapted.measurable_martingaleMaximalUpTo
      N).mono (ℱ.le N) le_rfl) (monotone_martingaleMaximalUpTo M')
    (martingaleMaximal_eq_iSup_upTo M')
    (martingale_sub_zero_local hM).stronglyAdapted.aestronglyMeasurable_martingaleMaximal
    (show Measurable (predictableControlLim ϱ) from
      Measurable.iSup fun n ↦ (hctrl.1.1 n).mono (ℱ.le n) le_rfl)
    hp0 hlt (by norm_num) fun _ N x hx ↦ ?_).trans_eq (by norm_num)
  have hsetup := predStop_setup hM hctrl.1 N hx
  have hL2 := predStop_quadCtrl_integrable_L2 hM hctrl N hx
  let A : ℕ → Set Ω := fun k ↦ {ω | ϱ k ω ≤ ENNReal.ofReal x}
  let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
    | 0 => 0
    | k + 1 => if k < N then (A k).indicator 1 ω else 0
  let Y := MeasureTheory.martingaleTransform H (fun n ω ↦ M n ω - M 0 ω)
  have hY_mg : Martingale Y ℱ μ := hsetup.1
  let Ystar : Ω → ℝ := partialSups (fun k ω' ↦ |Y k ω'|) N
  have hYstar_sm : StronglyMeasurable Ystar := (stronglyMeasurable_partialSups_fn_local (fun k ↦
    continuous_abs.comp_stronglyMeasurable (hY_mg.stronglyAdapted k)) N).mono (ℱ.le N)
  have hYstar_L2 : MemLp Ystar 2 μ := by
    change MemLp (partialSups (fun k ω' ↦ |Y k ω'|) N) 2 μ
    rw [partialSups_apply]
    exact Finset.sup'_induction (p := fun g ↦ MemLp g 2 μ) _ _ (fun _ h1 _ h2 ↦ h1.sup h2)
      fun k _ ↦ (hL2.2.1 k).norm
  have hYstar_sq_int : Integrable (fun ω ↦ Ystar ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hYstar_L2.integrable_sq
  have hmk : ENNReal.ofReal (x ^ 2) * μ {ω | x < Ystar ω} ≤
      ∫⁻ ω, ENNReal.ofReal (Ystar ω ^ 2) ∂μ := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' (measurableSet_lt measurable_const hYstar_sm.measurable)
      fun ω hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.le (le_of_lt hω) 2)).trans
        (setLIntegral_le_lintegral _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hYstar_sq_int (.of_forall fun _ ↦ sq_nonneg _)] at hmk
  have hdoob4 : ∫ ω, Ystar ω ^ 2 ∂μ ≤ 4 * ∫ ω, quadraticVariation Y N ω ∂μ := by
    have hdoob := Martingale.integral_sq_partialSups_norm_le hY_mg N (hL2.2.1 N)
    have hpyth := Martingale.integral_norm_sq_eq_add_quadraticVariation hY_mg hL2.2.1 N
    have hy0_sq : ∫ ω, ‖Y 0 ω‖ ^ 2 ∂μ = 0 := by
      have : ∀ ω, Y 0 ω = 0 := hsetup.2.1; simp [this]
    rw [hy0_sq, zero_add] at hpyth
    rw [← hpyth]
    simpa only [Ystar, Real.norm_eq_abs] using hdoob
  have hmarkov : ENNReal.ofReal (x ^ 2) * μ {ω | x < Ystar ω} ≤
      4 * ∫⁻ ω, min (predictableControlLim ϱ ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
    refine hmk.trans ((ENNReal.ofReal_le_ofReal hdoob4).trans ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hL2.1
        (.of_forall fun ω ↦ quadraticVariation_nonneg Y N ω),
      show (fun ω ↦ ENNReal.ofReal (quadraticVariation Y N ω)) =
        fun ω ↦ martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) from funext fun ω ↦
          (martingaleQuadVarUpTo_sq Y N ω).symm, show ENNReal.ofReal 4 = 4 by norm_num]
    exact mul_le_mul_right hL2.2.2 4
  have hcheb : μ {ω | x < Ystar ω} ≤
      ENNReal.ofReal (4 / x ^ 2) *
        ∫⁻ ω, min (predictableControlLim ϱ ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
    have hmul := mul_le_mul_right hmarkov (ENNReal.ofReal (x ^ 2)⁻¹)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg x)),
      inv_mul_cancel₀ (sq_pos_of_pos hx).ne', ENNReal.ofReal_one, one_mul, ← mul_assoc,
      mul_comm (ENNReal.ofReal (x ^ 2)⁻¹) 4, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv] at hmul
  have hsub : {ω | ENNReal.ofReal x < martingaleMaximalUpTo M' N ω} ⊆
      {ω | ENNReal.ofReal x < predictableControlLim ϱ ω} ∪ {ω | x < Ystar ω} := fun ω hω ↦ by
    by_cases hV : ENNReal.ofReal x < predictableControlLim ϱ ω
    · exact Or.inl hV
    · right; have hVle : predictableControlLim ϱ ω ≤ ENNReal.ofReal x := not_lt.mp hV
      rw [mem_ofPred_eq, martingaleMaximalUpTo_eq_ofReal_partialSups] at hω
      have hω' : x < partialSups (fun k ω' ↦ |M' k ω'|) N ω := by
        by_contra! hle; exact absurd (hω.trans_le (ENNReal.ofReal_le_ofReal hle)) (lt_irrefl _)
      have hsup_eq : Ystar ω = partialSups (fun k ω' ↦ |M' k ω'|) N ω :=
        (hsetup.2.2.1 ω hVle).2.1
      exact mem_ofPred_eq ▸ hsup_eq ▸ hω'
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr))

/-- **Sub-quadratic predictable embedding $\mathcal{Q}_p \hookrightarrow H_p^s$**
($0 < p \le 2$): for every martingale `M`,
$\|s(M)\|_p \le K_p^{\mathrm{sq}}\,\|M\|_{\mathcal{Q}_p}$. -/
theorem Martingale.eMartingaleHardysNorm_le_eMartingaleHardyQNorm_of_le_two [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) ≤
      (if p < 2 then ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p) else 1) *
        eMartingaleHardyQNorm M ℱ μ (ENNReal.ofReal p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hlt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 2), one_mul,
      show ENNReal.ofReal 2 = 2 by norm_num,
      ← eMartingaleHardySNorm_two_eq_eMartingaleHardysNorm hM.stronglyAdapted]
    exact eMartingaleHardySNorm_le_eMartingaleHardyQNorm hM.stronglyAdapted _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, eMartingaleHardysNorm_def,
    eMartingaleHardyQNorm_def]
  refine le_mul_iInf₂_ofReal_rpow (by have : 0 < 2 - p := sub_pos.mpr hlt; positivity) hp0
    fun ϱ hctrl ↦ ?_
  refine (eLpNorm_le_of_tail_min_sq (V := predictableControlLim ϱ) (c := 1)
    (fun N ↦ (measurable_martingaleCondQuadVarUpTo M ℱ μ N).mono (ℱ.le N) le_rfl)
    (monotone_martingaleCondQuadVarUpTo M ℱ μ) (martingaleCondQuadVar_def M ℱ μ)
    (aestronglyMeasurable_martingaleCondQuadVar M ℱ μ)
    (show Measurable (predictableControlLim ϱ) from
      Measurable.iSup fun n ↦ (hctrl.1.1 n).mono (ℱ.le n) le_rfl)
    hp0 hlt zero_le_one fun _ N x hx ↦ ?_).trans_eq (by norm_num)
  have hsetup := predStop_setup hM hctrl.1 N hx
  have hL2 := predStop_quadCtrl_integrable_L2 hM hctrl N hx
  let A : ℕ → Set Ω := fun k ↦ {ω | ϱ k ω ≤ ENNReal.ofReal x}
  let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
    | 0 => 0
    | k + 1 => if k < N then (A k).indicator 1 ω else 0
  let Y := MeasureTheory.martingaleTransform H (fun n ω ↦ M n ω - M 0 ω)
  refine tail_le_of_sq_integral_le_min
    ((measurable_martingaleCondQuadVarUpTo Y ℱ μ N).mono (ℱ.le N) le_rfl) hx
    ((lintegral_martingaleQuadVarUpTo_sq_eq_condQuadVarUpTo
      hsetup.1.stronglyAdapted N).symm.trans_le hL2.2.2) ?_
  exact hsetup.2.2.2.mono fun ω hω hlt_M ↦ by
    by_cases hV : ENNReal.ofReal x < predictableControlLim ϱ ω
    · exact Or.inl hV
    · right; have hVle : predictableControlLim ϱ ω ≤ ENNReal.ofReal x := not_lt.mp hV
      change ENNReal.ofReal x < martingaleCondQuadVarUpTo M ℱ μ N ω at hlt_M
      change ENNReal.ofReal x < martingaleCondQuadVarUpTo Y ℱ μ N ω
      exact hlt_M.trans_eq (hω hVle).symm

/-- **Sub-quadratic predictable embedding $\mathcal{P}_p \hookrightarrow H_p^S$**
($0 < p \le 2$): for every martingale `M` with `M 0 =ᵐ[μ] 0`,
$\|S(M)\|_p \le K_p^{\mathrm{sq}}\,\|M\|_{\mathcal{P}_p}$. -/
theorem Martingale.eMartingaleHardySNorm_le_eMartingaleHardyPNorm_of_le_two [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    eMartingaleHardySNorm M (ENNReal.ofReal p) μ ≤
      (if p < 2 then ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p) else 1) *
        eMartingaleHardyPNorm M ℱ μ (ENNReal.ofReal p) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rcases eq_or_lt_of_le hp2 with rfl | hlt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 2), one_mul]
    rw [eMartingaleHardySNorm_def, eMartingaleHardyPNorm_def]
    refine le_iInf₂ fun ϱ hctrl ↦ ?_
    let V : Ω → ℝ≥0∞ := predictableControlLim ϱ
    have hV_meas : Measurable V := Measurable.iSup fun n ↦ (hctrl.1.1 n).mono (ℱ.le n) le_rfl
    rcases eq_top_or_lt_top (eLpNorm V (ENNReal.ofReal 2) μ) with htop | hlt_top
    · rw [htop]; exact le_top
    have hV_sq : ∫⁻ ω, V ω ^ (2 : ℝ) ∂μ < ⊤ := by
      have h1 := ENNReal.rpow_lt_top_of_nonneg zero_le_two hlt_top.ne
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hV_meas.aestronglyMeasurable, ENNReal.toReal_ofReal zero_le_two] at h1
      simp_rw [eNorm_eq_self] at h1
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at h1
    have hS_sup : ∫⁻ ω, martingaleQuadVar M ω ^ (2 : ℝ) ∂μ =
        ⨆ N : ℕ, ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ (2 : ℝ) ∂μ :=
      lintegral_iSup_rpow_eq
        (fun N ↦ (hM.stronglyAdapted.measurable_martingaleQuadVarUpTo N).mono (ℱ.le N) le_rfl)
        (monotone_martingaleQuadVarUpTo M) (martingaleQuadVar_def M) two_pos
    have hN_le : ∀ N : ℕ, ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ (2 : ℝ) ∂μ ≤
        ∫⁻ ω, V ω ^ (2 : ℝ) ∂μ := fun N ↦ by
      have hM_L2 : ∀ n, MemLp (M n) 2 μ := fun n ↦ by
        have hMn_le : (fun ω ↦ ‖M n ω‖ₑ) ≤ᵐ[μ] V := by
          cases n with
          | zero => exact hM0.mono fun ω hω ↦ by simp [hω]
          | succ k => exact (hctrl.2 k).mono fun ω hω ↦
              hω.trans (by rw [show V ω = ⨆ j, ϱ j ω from rfl]; exact le_iSup (fun j ↦ ϱ j ω) k)
        have hMn_sq : ∫⁻ ω, ‖M n ω‖ₑ ^ (2 : ℝ) ∂μ < ⊤ :=
          (lintegral_mono_ae (hMn_le.mono fun ω hω ↦ ENNReal.rpow_le_rpow hω zero_le_two)).trans_lt
            hV_sq
        refine (memLp_two_iff_integrable_sq
          ((hM.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable).mpr ?_
        refine ⟨(((hM.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable.pow 2), ?_⟩
        simpa only [hasFiniteIntegral_iff_eNorm, eNorm_pow, ← ENNReal.rpow_natCast,
          Nat.cast_ofNat] using hMn_sq
      have hpyth := hM.integral_norm_sq_eq_add_quadraticVariation hM_L2 N
      have hM0_sq : ∫ ω, ‖M 0 ω‖ ^ 2 ∂μ = 0 :=
        integral_eq_zero_of_ae (hM0.mono fun ω hω ↦ by simp [hω])
      rw [hM0_sq, zero_add] at hpyth
      have hqv_int : Integrable (quadraticVariation M N) μ := by
        have h1 : ∀ ω, quadraticVariation M N ω ≤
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
          rw [Real.norm_of_nonneg (quadraticVariation_nonneg M N ω)]; exact h1 ω)
      rw [show ∫⁻ ω, martingaleQuadVarUpTo M N ω ^ (2 : ℝ) ∂μ =
          ENNReal.ofReal (∫ ω, quadraticVariation M N ω ∂μ) from by
        rw [ofReal_integral_eq_lintegral_ofReal hqv_int
          (.of_forall fun ω ↦ quadraticVariation_nonneg M N ω)]
        exact lintegral_congr fun ω ↦ martingaleQuadVarUpTo_sq M N ω, ← hpyth,
        ofReal_integral_eq_lintegral_ofReal (hM_L2 N).norm.integrable_sq
          (.of_forall fun ω ↦ sq_nonneg _)]
      have hMN_le : (fun ω ↦ ‖M N ω‖ₑ) ≤ᵐ[μ] V := by
        cases N with
        | zero => exact hM0.mono fun ω hω ↦ by simp [hω]
        | succ k => exact (hctrl.2 k).mono fun ω hω ↦
            hω.trans (by rw [show V ω = ⨆ j, ϱ j ω from rfl]; exact le_iSup (fun j ↦ ϱ j ω) k)
      have heq : ∫⁻ ω, ENNReal.ofReal (‖M N ω‖ ^ 2) ∂μ = ∫⁻ ω, ‖M N ω‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_congr fun ω ↦ by
          rw [ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, ← Real.eNorm_eq_ofReal_abs,
            ← ENNReal.rpow_natCast, Nat.cast_ofNat]
      rw [heq]
      exact lintegral_mono_ae (hMN_le.mono fun ω hω ↦ ENNReal.rpow_le_rpow hω zero_le_two)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hM.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hV_meas.aestronglyMeasurable, ENNReal.toReal_ofReal zero_le_two]
    simp only [eNorm_eq_self]; rw [hS_sup]
    exact ENNReal.rpow_le_rpow (iSup_le hN_le) (by norm_num)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, eMartingaleHardySNorm_def,
    eMartingaleHardyPNorm_def]
  refine le_mul_iInf₂_ofReal_rpow (by have : 0 < 2 - p := sub_pos.mpr hlt; positivity) hp0
    fun ϱ hctrl ↦ ?_
  refine (eLpNorm_le_of_tail_min_sq (V := predictableControlLim ϱ) (c := 1)
    (fun N ↦ (hM.stronglyAdapted.measurable_martingaleQuadVarUpTo N).mono (ℱ.le N) le_rfl)
    (monotone_martingaleQuadVarUpTo M) (martingaleQuadVar_def M)
    hM.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar
    (show Measurable (predictableControlLim ϱ) from
      Measurable.iSup fun n ↦ (hctrl.1.1 n).mono (ℱ.le n) le_rfl)
    hp0 hlt zero_le_one fun _ N x hx ↦ ?_).trans_eq (by norm_num)
  have hsetup := predStop_setup hM hctrl.1 N hx
  let A : ℕ → Set Ω := fun k ↦ {ω | ϱ k ω ≤ ENNReal.ofReal x}
  let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
    | 0 => 0
    | k + 1 => if k < N then (A k).indicator 1 ω else 0
  let Y := MeasureTheory.martingaleTransform H (fun n ω ↦ M n ω - M 0 ω)
  refine tail_le_of_sq_integral_le_min
    ((hsetup.1.stronglyAdapted.measurable_martingaleQuadVarUpTo N).mono (ℱ.le N) le_rfl) hx
    (predStop_maxCtrl_integrable_L2 hM hM0 hctrl N hx) (.of_forall fun ω hω ↦ ?_)
  by_cases hV : ENNReal.ofReal x < predictableControlLim ϱ ω
  · exact Or.inl hV
  · right; have hVle : predictableControlLim ϱ ω ≤ ENNReal.ofReal x := not_lt.mp hV
    change ENNReal.ofReal x < martingaleQuadVarUpTo M N ω at hω
    change ENNReal.ofReal x < martingaleQuadVarUpTo Y N ω
    rw [← (hsetup.2.2.1 ω hVle).2.2] at hω; exact hω

/-- **Sub-quadratic predictable embedding $\mathcal{P}_p \hookrightarrow H_p^s$**
($0 < p \le 2$): for every martingale `M` with `M 0 =ᵐ[μ] 0`,
$\|s(M)\|_p \le K_p^{\mathrm{sq}}\,\|M\|_{\mathcal{P}_p}$. -/
theorem Martingale.eMartingaleHardysNorm_le_eMartingaleHardyPNorm_of_le_two [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) ≤
      (if p < 2 then ENNReal.ofReal (1 + 2 / (2 - p)) ^ (1 / p) else 1) *
        eMartingaleHardyPNorm M ℱ μ (ENNReal.ofReal p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hlt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 2), one_mul,
      show ENNReal.ofReal 2 = 2 by norm_num,
      ← eMartingaleHardySNorm_two_eq_eMartingaleHardysNorm hM.stronglyAdapted]
    have h1 := hM.eMartingaleHardySNorm_le_eMartingaleHardyPNorm_of_le_two hM0 two_pos le_rfl
    simpa only [show ENNReal.ofReal 2 = 2 by norm_num, lt_self_iff_false, ite_false,
      one_mul] using h1
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, eMartingaleHardysNorm_def,
    eMartingaleHardyPNorm_def]
  refine le_mul_iInf₂_ofReal_rpow (by have : 0 < 2 - p := sub_pos.mpr hlt; positivity) hp0
    fun ϱ hctrl ↦ ?_
  refine (eLpNorm_le_of_tail_min_sq (V := predictableControlLim ϱ) (c := 1)
    (fun N ↦ (measurable_martingaleCondQuadVarUpTo M ℱ μ N).mono (ℱ.le N) le_rfl)
    (monotone_martingaleCondQuadVarUpTo M ℱ μ) (martingaleCondQuadVar_def M ℱ μ)
    (aestronglyMeasurable_martingaleCondQuadVar M ℱ μ)
    (show Measurable (predictableControlLim ϱ) from
      Measurable.iSup fun n ↦ (hctrl.1.1 n).mono (ℱ.le n) le_rfl)
    hp0 hlt zero_le_one fun _ N x hx ↦ ?_).trans_eq (by norm_num)
  have hsetup := predStop_setup hM hctrl.1 N hx
  let A : ℕ → Set Ω := fun k ↦ {ω | ϱ k ω ≤ ENNReal.ofReal x}
  let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
    | 0 => 0
    | k + 1 => if k < N then (A k).indicator 1 ω else 0
  let Y := MeasureTheory.martingaleTransform H (fun n ω ↦ M n ω - M 0 ω)
  refine tail_le_of_sq_integral_le_min
    ((measurable_martingaleCondQuadVarUpTo Y ℱ μ N).mono (ℱ.le N) le_rfl) hx
    ((lintegral_martingaleQuadVarUpTo_sq_eq_condQuadVarUpTo
      hsetup.1.stronglyAdapted N).symm.trans_le
      (predStop_maxCtrl_integrable_L2 hM hM0 hctrl N hx)) ?_
  exact hsetup.2.2.2.mono fun ω hω hlt_M ↦ by
    by_cases hV : ENNReal.ofReal x < predictableControlLim ϱ ω
    · exact Or.inl hV
    · right; have hVle : predictableControlLim ϱ ω ≤ ENNReal.ofReal x := not_lt.mp hV
      change ENNReal.ofReal x < martingaleCondQuadVarUpTo M ℱ μ N ω at hlt_M
      change ENNReal.ofReal x < martingaleCondQuadVarUpTo Y ℱ μ N ω
      exact hlt_M.trans_eq (hω hVle).symm

end PredEmbeddingsLeTwo

end MeasureTheory
