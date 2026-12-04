module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannWeakLimit
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannVelocityAvg
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannApproxBounds
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollisionBounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong $L^1$ Velocity Averaging for Weak Boltzmann Limits

Upgrades spacetime weak $L^1$ convergence of a `WeakBoltzmannLimit B f₀` to full-sequence strong
$L^1((0, T] \times \overline{B}(0, R_x))$ convergence of every bounded velocity average
$\int_{\overline{B}(0, R_v)} \psi(v) f_n(t, x, v)\,dv$ via DiPerna–Lions cutoff renormalization
and Golse–Lions–Perthame–Sentis velocity averaging (`exists_subseq_tendsto_L1_velocityAvg`).

## Main declarations

- `MeasureTheory.velocityAvg_integrable_and_L1_le`: integrability, a.e. velocity-fiber
  integrability, and $L^1$ contraction bound for velocity averages on spacetime slabs.
- `MeasureTheory.weakBoltzmannLimit_tendsto_L1_velocityAvg`: full-sequence strong $L^1$
  convergence of bounded velocity averages on $(0, T] \times \overline{B}(0, R_x)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory

section VelocityAvgLimit

/-- Measure-preserving associativity `((ℝ × E) × E) ≃ᵐ (ℝ × (E × E))` for Lebesgue measure. -/
private lemma measurePreserving_prodAssoc_vol {d : ℕ} :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        ((ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
          (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
      (volume.prod volume) volume := by
  simpa only [Measure.volume_eq_prod] using measurePreserving_prodAssoc
    (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Uniform $L^1$ bound on any time sub-slab `(s₁, s₂] × ℝ^{2d}` for both `W.S.f n` and `W.fSt`. -/
private lemma weakBoltzmannLimit_slab_integral_le {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (W : WeakBoltzmannLimit B f₀) {T s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ T) :
    (∀ n, IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        W.S.f n q.1 q.2.1 q.2.2) (Set.Ioc s₁ s₂ ×ˢ Set.univ) volume ∧
      (∫ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) in
        Set.Ioc s₁ s₂ ×ˢ Set.univ, W.S.f n q.1 q.2.1 q.2.2) ≤ (s₂ - s₁) * W.S.C₀) ∧
    IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      W.fSt q.1 q.2.1 q.2.2) (Set.Ioc s₁ s₂ ×ˢ Set.univ) volume ∧
    (∫ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) in
      Set.Ioc s₁ s₂ ×ˢ Set.univ, W.fSt q.1 q.2.1 q.2.2) ≤ (s₂ - s₁) * W.S.C₀ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsub : Set.Ioc s₁ s₂ ×ˢ (Set.univ : Set (E × E)) ⊆
      Set.Ioc 0 (T + 1) ×ˢ (Set.univ : Set (E × E)) :=
    Set.prod_mono (Set.Ioc_subset_Ioc hs₁ (by linarith)) Subset.rfl
  have hw := W.weak_spacetime (T + 1) (by linarith)
  have hfn : ∀ n, IntegrableOn (fun q : ℝ × (E × E) ↦ W.S.f n q.1 q.2.1 q.2.2)
      (Set.Ioc s₁ s₂ ×ˢ Set.univ) volume ∧
      (∫ q : ℝ × (E × E) in Set.Ioc s₁ s₂ ×ˢ Set.univ, W.S.f n q.1 q.2.1 q.2.2) ≤
        (s₂ - s₁) * W.S.C₀ := fun n ↦ by
    have hi : IntegrableOn (fun q : ℝ × (E × E) ↦ W.S.f n q.1 q.2.1 q.2.2)
        (Set.Ioc s₁ s₂ ×ˢ Set.univ) volume :=
      (hw.1 n).mono_measure (Measure.restrict_mono hsub le_rfl)
    refine ⟨hi, ?_⟩
    have hprod : Integrable (fun q : ℝ × (E × E) ↦ W.S.f n q.1 q.2.1 q.2.2)
        ((volume.restrict (Set.Ioc s₁ s₂)).prod volume) := by
      have h1 : Integrable (fun q : ℝ × (E × E) ↦ W.S.f n q.1 q.2.1 q.2.2)
          (volume.restrict (Set.Ioc s₁ s₂ ×ˢ (Set.univ : Set (E × E)))) := hi
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod _ hprod]
    calc (∫ s in Set.Ioc s₁ s₂, ∫ p : E × E, W.S.f n s p.1 p.2)
        ≤ ∫ _ in Set.Ioc s₁ s₂, W.S.C₀ :=
          integral_mono_ae hprod.integral_prod_left
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
              W.S.integral_slice_le n (hs₁.trans hs.1.le))
      _ = (s₂ - s₁) * W.S.C₀ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hs₁₂)]
  have hlim := hw.tendsto_setIntegral (s := Set.Ioc s₁ s₂ ×ˢ (Set.univ : Set (E × E)))
    (measurableSet_Ioc.prod MeasurableSet.univ)
  rw [Measure.restrict_restrict_of_subset hsub] at hlim
  exact ⟨hfn, hw.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hfn n).2)⟩

/-- Uniform $L^1$ error between `S.f n` and `dipernaLionsCutoff δ (S.f n)` on `(0, T] × ℝ^{2d}`. -/
private lemma slab_sub_dipernaLionsCutoff_le {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) (n : ℕ) {T L δ : ℝ} (hT : 0 < T) (hL : 2 ≤ L) (hδ : 0 < δ) :
    IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        S.f n q.1 q.2.1 q.2.2 - dipernaLionsCutoff δ (S.f n q.1 q.2.1 q.2.2))
      (Set.Ioc 0 T ×ˢ Set.univ) volume ∧
    (∫ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) in Set.Ioc 0 T ×ˢ Set.univ,
        |S.f n q.1 q.2.1 q.2.2 - dipernaLionsCutoff δ (S.f n q.1 q.2.1 q.2.2)|) ≤
      T * (δ * L * S.C₀ + S.cLog / Real.log L) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hcut_m : Measurable (fun q : ℝ × (E × E) ↦
      S.f n q.1 q.2.1 q.2.2 - dipernaLionsCutoff δ (S.f n q.1 q.2.1 q.2.2)) :=
    (S.meas n).sub (by
      simp only [dipernaLionsCutoff_apply]
      exact (S.meas n).div (measurable_const.add (measurable_const.mul (S.meas n))))
  have hpt : ∀ s : ℝ, 0 ≤ s →
      s - dipernaLionsCutoff δ s ≤ δ * L * s + s * |Real.log s| / Real.log L := fun s hs ↦ by
    rcases le_or_gt s L with hle | hgt
    · have h1 := sub_dipernaLionsCutoff_le_mul_sq hδ hs
      have h2 : s ^ 2 ≤ L * s := by rw [sq]; exact mul_le_mul_of_nonneg_right hle hs
      have h3 : 0 ≤ s * |Real.log s| / Real.log L :=
        div_nonneg (mul_nonneg hs (abs_nonneg _)) hlogL.le
      nlinarith
    · have hlog_ge : Real.log L ≤ |Real.log s| := by
        have h1 : Real.log L ≤ Real.log s := Real.log_le_log (by linarith) hgt.le
        rw [abs_of_nonneg (hlogL.le.trans h1)]; exact h1
      have h1 : s ≤ s * |Real.log s| / Real.log L :=
        (le_div_iff₀ hlogL).mpr (mul_le_mul_of_nonneg_left hlog_ge hs)
      linarith [mul_nonneg (mul_nonneg hδ.le (by linarith : 0 ≤ L)) hs,
        dipernaLionsCutoff_nonneg hδ hs]
  have hslice_le : ∀ t : ℝ, 0 ≤ t →
      (∫⁻ p : E × E, ENNReal.ofReal
          |S.f n t p.1 p.2 - dipernaLionsCutoff δ (S.f n t p.1 p.2)|) ≤
        ENNReal.ofReal (δ * L * S.C₀ + S.cLog / Real.log L) := fun t ht ↦ by
    have hnn : ∀ p : E × E, 0 ≤ S.f n t p.1 p.2 - dipernaLionsCutoff δ (S.f n t p.1 p.2) :=
      fun p ↦ sub_dipernaLionsCutoff_nonneg hδ (S.nonneg n ht p.1 p.2)
    have hdom : Integrable (fun p : E × E ↦ δ * L * S.f n t p.1 p.2 +
        S.f n t p.1 p.2 * |Real.log (S.f n t p.1 p.2)| / Real.log L) volume :=
      ((S.integrable_slice n ht).const_mul (δ * L)).add ((S.llogl_int n t ht).div_const _)
    have hm_t : Measurable (fun p : E × E ↦ (t, p)) :=
      (measurable_const (a := t)).prodMk measurable_id
    have hsub_i : Integrable (fun p : E × E ↦
        |S.f n t p.1 p.2 - dipernaLionsCutoff δ (S.f n t p.1 p.2)|) volume :=
      hdom.mono' (continuous_abs.measurable.comp (hcut_m.comp hm_t)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (hnn p)]
          exact hpt _ (S.nonneg n ht p.1 p.2))
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_i (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((integral_mono hsub_i hdom fun p ↦ by
      rw [abs_of_nonneg (hnn p)]; exact hpt _ (S.nonneg n ht p.1 p.2)).trans ?_)
    rw [integral_add ((S.integrable_slice n ht).const_mul _) ((S.llogl_int n t ht).div_const _),
      integral_const_mul, integral_div]
    exact add_le_add (mul_le_mul_of_nonneg_left (S.integral_slice_le n ht)
      (mul_nonneg hδ.le (by linarith))) (div_le_div_of_nonneg_right (S.llogl_le n t ht) hlogL.le)
  have hFm : Measurable (fun q : ℝ × (E × E) ↦
      ENNReal.ofReal |S.f n q.1 q.2.1 q.2.2 - dipernaLionsCutoff δ (S.f n q.1 q.2.1 q.2.2)|) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp hcut_m)
  have hlint : (∫⁻ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ Set.univ,
      ENNReal.ofReal |S.f n q.1 q.2.1 q.2.2 - dipernaLionsCutoff δ (S.f n q.1 q.2.1 q.2.2)|) ≤
      ENNReal.ofReal (T * (δ * L * S.C₀ + S.cLog / Real.log L)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hFm.aemeasurable]
    exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      hslice_le t ht.1.le)).trans_eq (by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul hT.le])
  have hint : IntegrableOn (fun q : ℝ × (E × E) ↦
      S.f n q.1 q.2.1 q.2.2 - dipernaLionsCutoff δ (S.f n q.1 q.2.1 q.2.2))
      (Set.Ioc 0 T ×ˢ Set.univ) volume :=
    ⟨hcut_m.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_eq_abs]]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rw [← ofReal_integral_eq_lintegral_ofReal hint.abs (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg hT.le (add_nonneg (mul_nonneg (mul_nonneg hδ.le (by linarith))
      S.hC₀) (div_nonneg S.hcLog hlogL.le)))] at hfin
  exact hfin

/-- Slice-level `lintegral` domination of `(1 + δ f)⁻² |Q̃_n(f)|` on `univ × B_R`. -/
private lemma renormalized_coll_slice_le {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {m : ℕ} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_pos : ∀ x v, 0 < g x v)
    (hg_mom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.2‖ ^ 2) * g p.1 p.2) volume)
    (hG_s : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionGainOp B m (g p.1) p.2)) :
    (∫⁻ p in Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal |((1 + δ * g p.1 p.2) ^ 2)⁻¹ * dampedCollisionOp B m (g p.1) p.2|) ≤
      (∫⁻ p in Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal (dampedCollisionGainOp B m (g p.1) p.2 / (1 + δ * g p.1 p.2))) +
      ∫⁻ p in Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ENNReal.ofReal (δ⁻¹ * boltzmannLossFreq B (g p.1) p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hg_nn : ∀ x v, 0 ≤ g x v := fun x v ↦ (hg_pos x v).le
  obtain ⟨_, _, hCA0⟩ := boltzmann_angular_global_ball_bound hB hR
  have hL_ae := (integrableOn_boltzmannLossFreq_ball hB hCA0 hg_meas hg_nn hg_mom).2.2
  have hmG_s : Measurable (fun p : E × E ↦
      ENNReal.ofReal (dampedCollisionGainOp B m (g p.1) p.2 / (1 + δ * g p.1 p.2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (hG_s.div (measurable_const.add (measurable_const.mul hg_meas)))
  rw [← lintegral_add_left hmG_s]
  refine lintegral_mono_ae (hL_ae.mono fun p hp ↦ ?_)
  have hpos_p := hg_pos p.1 p.2
  have hden_ge : 1 ≤ 1 + δ * g p.1 p.2 := by nlinarith
  have hden_pos : 0 < 1 + δ * g p.1 p.2 := lt_of_lt_of_le zero_lt_one hden_ge
  have hsq_le : ((1 + δ * g p.1 p.2) ^ 2)⁻¹ ≤ (1 + δ * g p.1 p.2)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) hden_pos]; nlinarith
  have hG_nn := dampedCollisionGainOp_nonneg hB.nonneg m (hg_nn p.1) p.2
  have hL_nn := dampedCollisionLossFreq_nonneg hB.nonneg m (hg_nn p.1) p.2
  have hg_p : Measurable (g p.1) :=
    hg_meas.comp ((measurable_const (a := p.1)).prodMk measurable_id)
  have hL_le := dampedCollisionLossFreq_le_boltzmannLossFreq hB m hg_p (hg_nn p.1) p.2 hp
  have hcut : g p.1 p.2 / (1 + δ * g p.1 p.2) ≤ δ⁻¹ := dipernaLionsCutoff_le_inv hδ hpos_p.le
  have hineq : |((1 + δ * g p.1 p.2) ^ 2)⁻¹ * dampedCollisionOp B m (g p.1) p.2| ≤
      dampedCollisionGainOp B m (g p.1) p.2 / (1 + δ * g p.1 p.2) +
        δ⁻¹ * boltzmannLossFreq B (g p.1) p.2 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    refine (mul_le_mul_of_nonneg_right hsq_le (abs_nonneg _)).trans ?_
    rw [← abs_of_nonneg (inv_nonneg.mpr hden_pos.le), ← abs_mul,
      dampedCollisionOp_apply, dampedCollisionLossOp_apply,
      show (1 + δ * g p.1 p.2)⁻¹ * (dampedCollisionGainOp B m (g p.1) p.2 -
          g p.1 p.2 * dampedCollisionLossFreq B m (g p.1) p.2) =
        dampedCollisionGainOp B m (g p.1) p.2 / (1 + δ * g p.1 p.2) -
          (g p.1 p.2 / (1 + δ * g p.1 p.2)) * dampedCollisionLossFreq B m (g p.1) p.2 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg hG_nn hden_pos.le),
      abs_of_nonneg (mul_nonneg (div_nonneg hpos_p.le hden_pos.le) hL_nn)]
    linarith [mul_le_mul hcut hL_le hL_nn (inv_nonneg.mpr hδ.le)]
  exact (ENNReal.ofReal_le_ofReal hineq).trans_eq (ENNReal.ofReal_add
    (div_nonneg hG_nn hden_pos.le)
    (mul_nonneg (inv_nonneg.mpr hδ.le) (boltzmannLossFreq_nonneg hB (hg_nn p.1) p.2)))

/-- Slab-level splitting of the renormalized collision `lintegral` via Tonelli's theorem. -/
private lemma renormalized_coll_lintegral_split {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (S : DampedApproxSeq B f₀) (n : ℕ)
    {T R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    let E := EuclideanSpace ℝ (Fin d)
    let B_R : Set E := Metric.closedBall 0 R
    (∫⁻ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ (Set.univ ×ˢ B_R),
        ENNReal.ofReal |((1 + δ * S.f n q.1 q.2.1 q.2.2) ^ 2)⁻¹ *
          dampedCollisionOp B (S.idx n) (S.f n q.1 q.2.1) q.2.2|) ≤
      (∫⁻ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ (Set.univ ×ˢ B_R),
        ENNReal.ofReal (dampedCollisionGainOp B (S.idx n) (S.f n q.1 q.2.1) q.2.2 /
          (1 + δ * S.f n q.1 q.2.1 q.2.2))) +
      (∫⁻ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ (Set.univ ×ˢ B_R),
        ENNReal.ofReal (δ⁻¹ * boltzmannLossFreq B (S.f n q.1 q.2.1) q.2.2)) := by
  intro E B_R
  obtain ⟨hG_raw, _, hQ_raw⟩ :=
    measurable_dampedCollisionOp_param hB.measurable (S.idx n) (S.meas n)
  have hden_m : Measurable (fun q : ℝ × (E × E) ↦ 1 + δ * S.f n q.1 q.2.1 q.2.2) :=
    measurable_const.add (measurable_const.mul (S.meas n))
  have hGm : Measurable (fun q : ℝ × (E × E) ↦
      ENNReal.ofReal (dampedCollisionGainOp B (S.idx n) (S.f n q.1 q.2.1) q.2.2 /
        (1 + δ * S.f n q.1 q.2.1 q.2.2))) :=
    ENNReal.continuous_ofReal.measurable.comp (hG_raw.div hden_m)
  have hLm : Measurable (fun q : ℝ × (E × E) ↦
      ENNReal.ofReal (δ⁻¹ * boltzmannLossFreq B (S.f n q.1 q.2.1) q.2.2)) := by
    let eA : ((ℝ × E) × E) ≃ᵐ (ℝ × (E × E)) := MeasurableEquiv.prodAssoc
    have hg : Measurable (Function.uncurry fun (z : ℝ × E) (v : E) ↦ S.f n z.1 z.2 v) :=
      (S.meas n).comp eA.measurable
    exact ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
      ((measurable_boltzmannLossFreq_param hB hg).comp eA.symm.measurable))
  have hFm_e : Measurable (fun q : ℝ × (E × E) ↦
      ENNReal.ofReal |((1 + δ * S.f n q.1 q.2.1 q.2.2) ^ 2)⁻¹ *
        dampedCollisionOp B (S.idx n) (S.f n q.1 q.2.1) q.2.2|) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_abs.measurable.comp (((hden_m.pow_const 2).inv).mul hQ_raw))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hFm_e.aemeasurable,
    lintegral_prod _ hGm.aemeasurable, lintegral_prod _ hLm.aemeasurable,
    ← lintegral_add_left (Measurable.lintegral_prod_right' hGm)]
  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
  have hm_sl : Measurable (fun p : E × E ↦ (t, p)) :=
    (measurable_const (a := t)).prodMk measurable_id
  have hg_m : Measurable (Function.uncurry (S.f n t)) := (S.meas n).comp hm_sl
  have hG_m : Measurable (fun p : E × E ↦
      dampedCollisionGainOp B (S.idx n) (S.f n t p.1) p.2) := by
    simpa only [Function.comp_def] using hG_raw.comp hm_sl
  exact renormalized_coll_slice_le (g := S.f n t) hB hR hδ hg_m
    (S.pos n t ht.1.le) (S.integrable_vel_moment n ht.1.le) hG_m

/-- Uniform `lintegral` bound on `(1 + δ f_n)⁻² |Q̃_n(f_n)|` over `(0, T] × (univ × B_R)`. -/
private lemma renormalized_coll_lintegral_le {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (S : DampedApproxSeq B f₀)
    {T R δ : ℝ} (hT : 0 < T) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      (∫⁻ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) in
          Set.Ioc 0 T ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R),
          ENNReal.ofReal |((1 + δ * S.f n q.1 q.2.1 q.2.2) ^ 2)⁻¹ *
            dampedCollisionOp B (S.idx n) (S.f n q.1 q.2.1) q.2.2|) ≤ ENNReal.ofReal M := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_R : Set E := Metric.closedBall 0 R
  obtain ⟨C_L, hCL_nn, hCL⟩ := S.lossFreq_ball R hR
  obtain ⟨C_A, hCA_nn, hCA⟩ := S.gainDiv_ball R hR
  let M : ℝ := (2 / δ) * (C_A * S.C₀ * T) + 4 * (Real.log 2)⁻¹ * S.cD + δ⁻¹ * (C_L * T)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hT1_nn : 0 ≤ (2 / δ) * (C_A * S.C₀ * T) + 4 * (Real.log 2)⁻¹ * S.cD :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hCA_nn S.hC₀) hT.le))
      (mul_nonneg (by positivity) S.hcD)
  have hT2_nn : 0 ≤ δ⁻¹ * (C_L * T) := mul_nonneg (inv_nonneg.mpr hδ.le) (mul_nonneg hCL_nn hT.le)
  refine ⟨M, add_nonneg hT1_nn hT2_nn, fun n ↦ ?_⟩
  obtain ⟨hGi, hG_le⟩ := hCA 2 one_lt_two δ hδ n 0 T le_rfl hT.le
  obtain ⟨hLi, hL_le⟩ := hCL n 0 T le_rfl hT.le
  rw [sub_zero] at hG_le hL_le
  have hDom_m : MeasurableSet (Set.Ioc 0 T ×ˢ ((Set.univ : Set E) ×ˢ B_R)) :=
    measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_closedBall)
  refine (renormalized_coll_lintegral_split hB S n hR hδ).trans ?_
  have hG_nn_ae : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ ×ˢ B_R)),
      0 ≤ dampedCollisionGainOp B (S.idx n) (S.f n q.1 q.2.1) q.2.2 /
        (1 + δ * S.f n q.1 q.2.1 q.2.2) :=
    (ae_restrict_mem hDom_m).mono fun q hq ↦
      div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg (S.idx n)
        (S.nonneg n hq.1.1.le q.2.1) q.2.2)
        (by linarith [mul_pos hδ (S.pos n q.1 hq.1.1.le q.2.1 q.2.2)])
  have hL_nn_ae : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ ×ˢ B_R)),
      0 ≤ δ⁻¹ * boltzmannLossFreq B (S.f n q.1 q.2.1) q.2.2 :=
    (ae_restrict_mem hDom_m).mono fun q hq ↦
      mul_nonneg (inv_nonneg.mpr hδ.le)
        (boltzmannLossFreq_nonneg hB (S.nonneg n hq.1.1.le q.2.1) q.2.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hGi hG_nn_ae,
    ← ofReal_integral_eq_lintegral_ofReal (hLi.const_mul δ⁻¹) hL_nn_ae, integral_const_mul]
  exact (add_le_add (ENNReal.ofReal_le_ofReal hG_le)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hL_le (inv_nonneg.mpr hδ.le)))).trans_eq
    (ENNReal.ofReal_add hT1_nn hT2_nn).symm

/-- A `ContDiffBump` and its Fréchet derivative vanish strictly outside its outer ball. -/
private lemma contDiffBump_zero_and_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {c : E} (χ : ContDiffBump c) {x : E} (hx : χ.rOut < dist x c) :
    χ x = 0 ∧ fderiv ℝ (χ : E → ℝ) x = 0 := by
  have hopen : IsOpen (Metric.closedBall c χ.rOut)ᶜ := Metric.isClosed_closedBall.isOpen_compl
  have hmem : x ∈ (Metric.closedBall c χ.rOut)ᶜ := by simpa [Metric.mem_closedBall, not_le] using hx
  have hev : (χ : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz ↦
      χ.zero_of_le_dist (by simpa [Metric.mem_closedBall, not_le] using hz : χ.rOut < dist z c).le
  exact ⟨χ.zero_of_le_dist hx.le, ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv⟩

/-- Characteristic transport equation for a smoothly cut-off, DiPerna–Lions renormalized
damped Boltzmann approximation (restricted to `‖v‖ ≤ Rv`, invariant along free flow). -/
private lemma renormalized_cutoff_char_eq {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (S : DampedApproxSeq B f₀) {a' δ ct Rv : ℝ} (ha' : 0 < a') (hδ : 0 < δ)
    (χt : ContDiffBump ct) (hχt_zero : ∀ s : ℝ, s ≤ a' → χt s = 0 ∧ deriv χt s = 0)
    (χx : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (t₁ t₂ : ℝ) :
    let g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x v ↦ if 0 < t ∧ ‖v‖ ≤ Rv then χt t * χx x * dipernaLionsCutoff δ (S.f n t x v) else 0
    let h : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x v ↦ if 0 < t ∧ ‖v‖ ≤ Rv then
        (deriv χt t * χx x + χt t * fderiv ℝ χx x v) * dipernaLionsCutoff δ (S.f n t x v) +
        χt t * χx x * ((1 + δ * S.f n t x v) ^ 2)⁻¹ *
          dampedCollisionOp B (S.idx n) (S.f n t x) v
      else 0
    g t₂ (p.1 + t₂ • p.2) p.2 - g t₁ (p.1 + t₁ • p.2) p.2 =
      ∫ s in t₁..t₂, h s (p.1 + s • p.2) p.2 := by
  intro g h
  by_cases hv : ‖p.2‖ ≤ Rv
  · have hzero_le : ∀ s : ℝ, s ≤ a' →
        g s (p.1 + s • p.2) p.2 = 0 ∧ h s (p.1 + s • p.2) p.2 = 0 := fun s hs ↦ by
      obtain ⟨h0, hd0⟩ := hχt_zero s hs
      constructor <;> (dsimp only [g, h]; split_ifs <;> simp [h0, hd0])
    have hpos_case : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ →
        IntervalIntegrable (fun s ↦ h s (p.1 + s • p.2) p.2) volume r₁ r₂ ∧
        g r₂ (p.1 + r₂ • p.2) p.2 - g r₁ (p.1 + r₁ • p.2) p.2 =
          ∫ s in r₁..r₂, h s (p.1 + s • p.2) p.2 := fun r₁ r₂ hr₁ hr₁₂ ↦ by
      let u : ℝ → ℝ := fun s ↦ S.f n s (p.1 + s • p.2) p.2
      let q : ℝ → ℝ := fun s ↦ dampedCollisionOp B (S.idx n) (S.f n s (p.1 + s • p.2)) p.2
      let c : ℝ → ℝ := fun s ↦ χt s * χx (p.1 + s • p.2)
      let c' : ℝ → ℝ := fun s ↦
        deriv χt s * χx (p.1 + s • p.2) + χt s * fderiv ℝ χx (p.1 + s • p.2) p.2
      have hq_int : IntervalIntegrable q volume r₁ r₂ := (S.mild n p.1 p.2 r₁ r₂ hr₁.le hr₁₂).1
      have hu_eq : ∀ t ∈ Set.Icc r₁ r₂, u t = u r₁ + ∫ s in r₁..t, q s := fun t ht ↦
        (S.mild n p.1 p.2 r₁ t hr₁.le ht.1).2
      have hu_pos : ∀ t ∈ Set.Icc r₁ r₂, 0 < u t := fun t ht ↦
        S.pos n t (hr₁.le.trans ht.1) (p.1 + t • p.2) p.2
      have hβ_eq : ∀ t ∈ Set.Icc r₁ r₂,
          dipernaLionsCutoff δ (u t) = dipernaLionsCutoff δ (u r₁) +
            ∫ s in r₁..t, ((1 + δ * u s) ^ 2)⁻¹ * q s := fun t ht ↦ by
        have hqt := hq_int.mono_set (Set.uIcc_subset_uIcc_left (by rwa [Set.uIcc_of_le hr₁₂]))
        have hch := integral_deriv_comp_of_eq_add_integral_pos ht.1 hqt
          (fun s hs ↦ hu_eq s ⟨hs.1, hs.2.trans ht.2⟩) (fun s hs ↦ hu_pos s ⟨hs.1, hs.2.trans ht.2⟩)
          ((isAdmissibleRenormalizer_dipernaLionsCutoff hδ).1.mono Set.Ioi_subset_Ici_self)
        have hcongr : (∫ s in r₁..t, deriv (dipernaLionsCutoff δ) (u s) * q s) =
            ∫ s in r₁..t, ((1 + δ * u s) ^ 2)⁻¹ * q s :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le ht.1] at hs
            have hps := hu_pos s ⟨hs.1, hs.2.trans ht.2⟩
            rw [((hasDerivWithinAt_dipernaLionsCutoff hδ hps.le).hasDerivAt
              (Ici_mem_nhds hps)).deriv]
        linarith
      have hc_deriv : ∀ s : ℝ, HasDerivAt c (c' s) s := fun s ↦ by
        have h1 : HasDerivAt (χt : ℝ → ℝ) (deriv χt s) s :=
          ((χt.contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt
        have h2 : HasDerivAt (fun r : ℝ ↦ p.1 + r • p.2) p.2 s := by
          simpa [one_smul] using ((hasDerivAt_id s).smul_const p.2).const_add p.1
        have h3 : HasFDerivAt (χx : EuclideanSpace ℝ (Fin d) → ℝ)
            (fderiv ℝ (χx : EuclideanSpace ℝ (Fin d) → ℝ) (p.1 + s • p.2)) (p.1 + s • p.2) :=
          ((χx.contDiff (n := 1)).differentiable one_ne_zero (p.1 + s • p.2)).hasFDerivAt
        have h4 := h3.comp_hasDerivAt s h2
        exact h1.mul h4
      have hc'_cont : Continuous c' := by
        have hpath : Continuous (fun s : ℝ ↦ p.1 + s • p.2) := by fun_prop
        exact (((χt.contDiff (n := 1)).continuous_deriv le_rfl).mul (χx.continuous.comp hpath)).add
          (χt.continuous.mul ((((χx.contDiff (n := 1)).continuous_fderiv one_ne_zero).comp
            hpath).clm_apply continuous_const))
      have hc_eq : ∀ t ∈ Set.Icc r₁ r₂, c t = c r₁ + ∫ s in r₁..t, c' s := fun t _ ↦ by
        linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hc_deriv s) (hc'_cont.intervalIntegrable r₁ t)]
      have hu_cont : ContinuousOn u (Set.Icc r₁ r₂) :=
        (continuousOn_const.add (Set.uIcc_of_le hr₁₂ ▸
          intervalIntegral.continuousOn_primitive_interval' hq_int Set.left_mem_uIcc)).congr hu_eq
      have hβq_int : IntervalIntegrable (fun s ↦ ((1 + δ * u s) ^ 2)⁻¹ * q s) volume r₁ r₂ :=
        hq_int.continuousOn_mul (Set.uIcc_of_le hr₁₂ ▸
          (((continuousOn_const.add (continuousOn_const.mul hu_cont)).pow 2).inv₀ fun s hs ↦
            pow_ne_zero 2 (by linarith [mul_pos hδ (hu_pos s hs)] : 1 + δ * u s ≠ 0)))
      have hprod := integral_mul_of_eq_add_integral hr₁₂ (hc'_cont.intervalIntegrable r₁ r₂)
        hβq_int hc_eq hβ_eq
      have hβ_cont : ContinuousOn (fun s ↦ dipernaLionsCutoff δ (u s)) (Set.Icc r₁ r₂) := by
        simp only [dipernaLionsCutoff_apply]
        exact hu_cont.div (continuousOn_const.add (continuousOn_const.mul hu_cont)) fun s hs ↦ by
          linarith [mul_pos hδ (hu_pos s hs)]
      have hsum_int : IntervalIntegrable (fun s ↦ c' s * dipernaLionsCutoff δ (u s) +
          c s * (((1 + δ * u s) ^ 2)⁻¹ * q s)) volume r₁ r₂ :=
        ((hc'_cont.continuousOn.mul hβ_cont).intervalIntegrable_of_Icc hr₁₂).add
          (hβq_int.continuousOn_mul (Set.uIcc_of_le hr₁₂ ▸
            (χt.continuous.mul (χx.continuous.comp (by fun_prop))).continuousOn))
      have hcongr_h : Set.EqOn (fun s ↦ h s (p.1 + s • p.2) p.2)
          (fun s ↦ c' s * dipernaLionsCutoff δ (u s) + c s * (((1 + δ * u s) ^ 2)⁻¹ * q s))
          (Set.uIcc r₁ r₂) := fun s hs ↦ by
        rw [Set.uIcc_of_le hr₁₂] at hs
        have hcond : 0 < s ∧ ‖p.2‖ ≤ Rv := ⟨lt_of_lt_of_le hr₁ hs.1, hv⟩
        dsimp only [h, c, c', u, q]; simp only [hcond, and_self, ↓reduceIte]; ring
      refine ⟨hsum_int.congr (hcongr_h.symm.mono Set.uIoc_subset_uIcc), ?_⟩
      have h1c : 0 < r₁ ∧ ‖p.2‖ ≤ Rv := ⟨hr₁, hv⟩
      have h2c : 0 < r₂ ∧ ‖p.2‖ ≤ Rv := ⟨lt_of_lt_of_le hr₁ hr₁₂, hv⟩
      have hg1 : g r₁ (p.1 + r₁ • p.2) p.2 = c r₁ * dipernaLionsCutoff δ (u r₁) := by
        dsimp only [g, c, u]; simp only [h1c, and_self, ↓reduceIte]
      have hg2 : g r₂ (p.1 + r₂ • p.2) p.2 = c r₂ * dipernaLionsCutoff δ (u r₂) := by
        dsimp only [g, c, u]; simp only [h2c, and_self, ↓reduceIte]
      rw [hg1, hg2, hprod, intervalIntegral.integral_congr hcongr_h.symm]
    have hle_case : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ →
        g r₂ (p.1 + r₂ • p.2) p.2 - g r₁ (p.1 + r₁ • p.2) p.2 =
          ∫ s in r₁..r₂, h s (p.1 + s • p.2) p.2 := fun r₁ r₂ hr₁₂ ↦ by
      rcases le_or_gt r₂ a' with h2 | h2
      · rw [(hzero_le r₂ h2).1, (hzero_le r₁ (hr₁₂.trans h2)).1, sub_self]
        exact ((intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hr₁₂] at hs; exact (hzero_le s (hs.2.trans h2)).2).trans
          intervalIntegral.integral_zero).symm
      · rcases le_or_gt a' r₁ with h1 | h1
        · exact (hpos_case r₁ r₂ (lt_of_lt_of_le ha' h1) hr₁₂).2
        · have hleft_i : IntervalIntegrable (fun s ↦ h s (p.1 + s • p.2) p.2) volume r₁ a' :=
            intervalIntegrable_const.congr fun s hs ↦ by
              rw [Set.uIoc_of_le h1.le] at hs; exact (hzero_le s hs.2).2.symm
          have hleft_v : ∫ s in r₁..a', h s (p.1 + s • p.2) p.2 = 0 :=
            (intervalIntegral.integral_congr fun s hs ↦ by
              rw [Set.uIcc_of_le h1.le] at hs; exact (hzero_le s hs.2).2).trans
              intervalIntegral.integral_zero
          obtain ⟨hright_i, hright_v⟩ := hpos_case a' r₂ ha' h2.le
          rw [← intervalIntegral.integral_add_adjacent_intervals hleft_i hright_i,
            hleft_v, zero_add, ← hright_v, (hzero_le r₁ h1.le).1, (hzero_le a' le_rfl).1]
    rcases le_total t₁ t₂ with h12 | h21
    · exact hle_case t₁ t₂ h12
    · rw [intervalIntegral.integral_symm, ← hle_case t₂ t₁ h21]; ring
  · have hg0 : ∀ s, g s (p.1 + s • p.2) p.2 = 0 := fun s ↦ by dsimp only [g]; simp [hv]
    have hh0 : ∀ s, h s (p.1 + s • p.2) p.2 = 0 := fun s ↦ by dsimp only [h]; simp [hv]
    simp [hg0, hh0]

/-- Velocity-average integrability, a.e. fiber integrability, and $L^1$ bound on
`(s₁, s₂] × S_x`. -/
lemma velocityAvg_integrable_and_L1_le {d : ℕ}
    {s₁ s₂ Mψ : ℝ} (hMψ : 0 ≤ Mψ) {S_x S_v : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_meas : Measurable ψ) (hψ_bdd : ∀ v, |ψ v| ≤ Mψ)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      g q.1 q.2.1 q.2.2))
    (hg_int : IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      g q.1 q.2.1 q.2.2) (Set.Ioc s₁ s₂ ×ˢ Set.univ) volume) :
    let μ := volume.restrict (Set.Ioc s₁ s₂ ×ˢ S_x)
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ v in S_v, ψ v * g p.1 p.2 v) μ ∧
    (∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin d) ∂μ,
      Integrable (fun v ↦ ψ v * g p.1 p.2 v) (volume.restrict S_v)) ∧
    (∫ p, |∫ v in S_v, ψ v * g p.1 p.2 v| ∂μ) ≤
      Mψ * ∫ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) in
        Set.Ioc s₁ s₂ ×ˢ Set.univ, |g q.1 q.2.1 q.2.2| := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure (ℝ × E) := volume.restrict (Set.Ioc s₁ s₂ ×ˢ S_x)
  let eA : ((ℝ × E) × E) ≃ᵐ (ℝ × (E × E)) := MeasurableEquiv.prodAssoc
  have hsub : (Set.Ioc s₁ s₂ ×ˢ S_x) ×ˢ S_v ⊆
      eA ⁻¹' (Set.Ioc s₁ s₂ ×ˢ (Set.univ : Set (E × E))) := by
    rintro ⟨⟨t, x⟩, v⟩ ⟨⟨ht, _⟩, _⟩; exact ⟨ht, Set.mem_univ _⟩
  have hres := measurePreserving_prodAssoc_vol.restrict_preimage_emb eA.measurableEmbedding
    (Set.Ioc s₁ s₂ ×ˢ (Set.univ : Set (E × E)))
  have hg_pre : Integrable (fun r : (ℝ × E) × E ↦ g r.1.1 r.1.2 r.2)
      ((volume.prod volume).restrict (eA ⁻¹' (Set.Ioc s₁ s₂ ×ˢ (Set.univ : Set (E × E))))) :=
    (hres.integrable_comp_emb eA.measurableEmbedding).mpr hg_int
  have hg_prod : Integrable (fun r : (ℝ × E) × E ↦ g r.1.1 r.1.2 r.2)
      (μ.prod (volume.restrict S_v)) :=
    hg_pre.mono_measure (by rw [Measure.prod_restrict]; exact Measure.restrict_mono hsub le_rfl)
  have hψg_prod : Integrable (fun r : (ℝ × E) × E ↦ ψ r.2 * g r.1.1 r.1.2 r.2)
      (μ.prod (volume.restrict S_v)) :=
    (hg_prod.norm.const_mul Mψ).mono'
      ((hψ_meas.comp measurable_snd).mul (hg_meas.comp eA.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        change ‖ψ r.2 * g r.1.1 r.1.2 r.2‖ ≤ Mψ * ‖g r.1.1 r.1.2 r.2‖
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ_bdd r.2) (abs_nonneg _))
  have hint := hψg_prod.integral_prod_left
  refine ⟨hint, hψg_prod.prod_right_ae, ?_⟩
  have h1 : (∫ p, |∫ v in S_v, ψ v * g p.1 p.2 v| ∂μ) ≤
      ∫ p, (∫ v in S_v, Mψ * |g p.1 p.2 v|) ∂μ := by
    refine integral_mono_ae hint.abs (hg_prod.abs.const_mul Mψ).integral_prod_left
      ((hg_prod.abs.const_mul Mψ).prod_right_ae.mono fun p hp ↦ ?_)
    have hm_v : AEStronglyMeasurable (fun v : E ↦ ‖ψ v * g p.1 p.2 v‖) (volume.restrict S_v) :=
      (hψ_meas.aestronglyMeasurable.mul
        ((hg_meas.comp ((measurable_const (a := p.1)).prodMk ((measurable_const (a := p.2)).prodMk
          measurable_id)))).aestronglyMeasurable).norm
    calc |∫ v in S_v, ψ v * g p.1 p.2 v|
        = ‖∫ v in S_v, ψ v * g p.1 p.2 v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ v in S_v, ‖ψ v * g p.1 p.2 v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in S_v, Mψ * |g p.1 p.2 v| :=
          integral_mono (hp.mono' hm_v (Eventually.of_forall fun v ↦ by
            rw [norm_norm, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hψ_bdd v) (abs_nonneg _))) hp fun v ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hψ_bdd v) (abs_nonneg _)
  refine h1.trans ?_
  rw [← integral_prod _ (hg_prod.abs.const_mul Mψ), integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hMψ
  have hmono : (∫ r, |g r.1.1 r.1.2 r.2| ∂μ.prod (volume.restrict S_v)) ≤
      ∫ r in eA ⁻¹' (Set.Ioc s₁ s₂ ×ˢ (Set.univ : Set (E × E))), |g r.1.1 r.1.2 r.2|
        ∂(volume.prod volume) := by
    rw [Measure.prod_restrict]
    exact setIntegral_mono_set hg_pre.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hsub)
  refine hmono.trans_eq ?_
  exact hres.integral_comp eA.measurableEmbedding (fun q : ℝ × (E × E) ↦ |g q.1 q.2.1 q.2.2|)

/-- On any interior slab `(a, b] × B_{Rx}` (`0 < a < b < T`) and cutoff parameter `δ > 0`, every
`DampedApproxSeq` admits a subsequence whose cutoff velocity averages converge in
$L^1((a, b] \times B_{Rx})$. -/
private lemma exists_subseq_tendsto_L1_cutoff_inner {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (S : DampedApproxSeq B f₀)
    {T a b Rx Rv Mψ δ : ℝ} (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (hRx : 0 < Rx) (hRv : 0 < Rv) (hMψ : 0 ≤ Mψ) (hδ : 0 < δ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_meas : Measurable ψ) (hψ_bdd : ∀ v, |ψ v| ≤ Mψ) :
    ∃ (φ : ℕ → ℕ) (ρLim : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono φ ∧ Measurable ρLim ∧
      IntegrableOn ρLim (Set.Ioc a b ×ˢ Metric.closedBall 0 Rx) volume ∧
      Tendsto (fun k ↦ ∫ p : ℝ × EuclideanSpace ℝ (Fin d) in
          Set.Ioc a b ×ˢ Metric.closedBall 0 Rx,
        |(∫ v in Metric.closedBall 0 Rv,
            ψ v * dipernaLionsCutoff δ (S.f (φ k) p.1 p.2 v)) - ρLim p|) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hT : 0 < T := lt_trans (lt_trans ha hab) hbT
  let mt : ℝ := (a + b) / 2; let rIn_t : ℝ := (b - a) / 2
  let pad : ℝ := min a (T - b) / 2; let rOut_t : ℝ := rIn_t + pad
  let a' : ℝ := (mt - rOut_t) / 2
  have hpad_pos : 0 < pad := half_pos (lt_min ha (sub_pos.mpr hbT))
  have hmt_sub : 0 < mt - rOut_t := by
    have h1 : pad ≤ a / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp only [mt, rOut_t, rIn_t]; linarith
  have ha'_pos : 0 < a' := half_pos hmt_sub
  have ha'_lt : a' < mt - rOut_t := half_lt_self hmt_sub
  have hmt_add : mt + rOut_t < T := by
    have h1 : pad ≤ (T - b) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp only [mt, rOut_t, rIn_t]; linarith
  have hrOut_pos : 0 < rOut_t := by dsimp only [rOut_t, rIn_t]; linarith
  let χt : ContDiffBump mt := ⟨rIn_t, rOut_t, by dsimp only [rIn_t]; linarith,
    by dsimp only [rOut_t]; linarith⟩
  let χx : ContDiffBump (0 : E) := ⟨Rx, Rx + 1, hRx, by linarith⟩
  have hχt_out : ∀ s : ℝ, s ≤ a' ∨ T ≤ s → χt s = 0 ∧ deriv χt s = 0 := fun s hs ↦ by
    have hgt : χt.rOut < dist s mt := by
      rw [Real.dist_eq]; dsimp only [χt]
      rcases hs with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hopen : IsOpen (Metric.closedBall mt χt.rOut)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have hev : (χt : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds (by simpa [Metric.mem_closedBall, not_le] using hgt))
        fun r hr ↦ χt.zero_of_le_dist
          (by simpa [Metric.mem_closedBall, not_le] using hr : χt.rOut < dist r mt).le
    exact ⟨χt.zero_of_le_dist hgt.le,
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).deriv⟩
  have hχx_out : ∀ x : E, Rx + 1 < ‖x‖ → χx x = 0 ∧ fderiv ℝ χx x = 0 := fun x hx ↦
    contDiffBump_zero_and_fderiv χx (by simpa [χx, dist_zero_right] using hx)
  let g : ℕ → ℝ → E → E → ℝ := fun n t x v ↦
    if 0 < t ∧ ‖v‖ ≤ Rv then χt t * χx x * dipernaLionsCutoff δ (S.f n t x v) else 0
  let h1 : ℕ → ℝ → E → E → ℝ := fun n t x v ↦
    if 0 < t ∧ ‖v‖ ≤ Rv then
      (deriv χt t * χx x + χt t * fderiv ℝ χx x v) * dipernaLionsCutoff δ (S.f n t x v)
    else 0
  let h2 : ℕ → ℝ → E → E → ℝ := fun n t x v ↦
    if 0 < t ∧ ‖v‖ ≤ Rv then
      χt t * χx x * ((1 + δ * S.f n t x v) ^ 2)⁻¹ *
        dampedCollisionOp B (S.idx n) (S.f n t x) v
    else 0
  let h : ℕ → ℝ → E → E → ℝ := fun n t x v ↦ h1 n t x v + h2 n t x v
  have hdom_meas : MeasurableSet {q : ℝ × (E × E) | 0 < q.1 ∧ ‖q.2.2‖ ≤ Rv} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (continuous_norm.measurable.comp measurable_snd.snd) measurable_const)
  have hχ_m : Measurable (fun q : ℝ × (E × E) ↦ χt q.1 * χx q.2.1) :=
    ((χt.continuous.comp continuous_fst).mul (χx.continuous.comp continuous_snd.fst)).measurable
  have hcut_m : ∀ n, Measurable (fun q : ℝ × (E × E) ↦
      dipernaLionsCutoff δ (S.f n q.1 q.2.1 q.2.2)) := fun n ↦ by
    simp only [dipernaLionsCutoff_apply]
    exact (S.meas n).div (measurable_const.add (measurable_const.mul (S.meas n)))
  have hg_meas : ∀ n, Measurable (fun q : ℝ × (E × E) ↦ g n q.1 q.2.1 q.2.2) := fun n ↦
    Measurable.ite hdom_meas (hχ_m.mul (hcut_m n)) measurable_const
  have hh1_meas : ∀ n, Measurable (fun q : ℝ × (E × E) ↦ h1 n q.1 q.2.1 q.2.2) := fun n ↦ by
    have hdt : Continuous (fun q : ℝ × (E × E) ↦ deriv χt q.1) :=
      ((χt.contDiff (n := 1)).continuous_deriv le_rfl).comp continuous_fst
    have hdx : Continuous (fun q : ℝ × (E × E) ↦ fderiv ℝ χx q.2.1 q.2.2) :=
      (((χx.contDiff (n := 1)).continuous_fderiv one_ne_zero).comp continuous_snd.fst).clm_apply
        continuous_snd.snd
    exact Measurable.ite hdom_meas ((((hdt.mul (χx.continuous.comp continuous_snd.fst)).add
      ((χt.continuous.comp continuous_fst).mul hdx)).measurable).mul (hcut_m n)) measurable_const
  have hh2_meas : ∀ n, Measurable (fun q : ℝ × (E × E) ↦ h2 n q.1 q.2.1 q.2.2) := fun n ↦
    Measurable.ite hdom_meas ((hχ_m.mul (((measurable_const.add
      (measurable_const.mul (S.meas n))).pow_const 2).inv)).mul
      (measurable_dampedCollisionOp_param hB.measurable (S.idx n) (S.meas n)).2.2) measurable_const
  have hg_bdd : ∀ n t x v, |g n t x v| ≤ δ⁻¹ := fun n t x v ↦ by
    dsimp only [g]; split_ifs with hc
    · have hcut_nn := dipernaLionsCutoff_nonneg hδ (S.nonneg n hc.1.le x v)
      have hχ_le : χt t * χx x ≤ 1 := (mul_le_of_le_one_left χx.nonneg χt.le_one).trans χx.le_one
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg χt.nonneg χx.nonneg) hcut_nn)]
      exact (mul_le_of_le_one_left hcut_nn hχ_le).trans
        (dipernaLionsCutoff_le_inv hδ (S.nonneg n hc.1.le x v))
    · rw [abs_zero]; positivity
  have hg_supp : ∀ n t x v, (t ∉ Set.Ioo 0 T ∨ Rx + 1 < ‖x‖ ∨ Rv < ‖v‖) → g n t x v = 0 := by
    intro n t x v hcond; dsimp only [g]; split_ifs with hc
    · rcases hcond with ht_out | hx_out | hv_out
      · have hge : T ≤ t := by by_contra hlt; push Not at hlt; exact ht_out ⟨hc.1, hlt⟩
        simp [(hχt_out t (Or.inr hge)).1]
      · simp [(hχx_out x hx_out).1]
      · linarith [hc.2]
    · rfl
  obtain ⟨M_dt, hM_dt⟩ :=
    ((χt.contDiff (n := 1)).continuous_deriv le_rfl).bounded_above_of_compact_support
      χt.hasCompactSupport.deriv
  obtain ⟨M_dx, hM_dx⟩ :=
    ((χx.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.bounded_above_of_compact_support
      (χx.hasCompactSupport.fderiv ℝ).norm
  let Kbox : Set (ℝ × (E × E)) :=
    Set.Ioc 0 T ×ˢ (Metric.closedBall 0 (Rx + 1) ×ˢ Metric.closedBall 0 Rv)
  have hKbox_meas : MeasurableSet Kbox :=
    measurableSet_Ioc.prod (measurableSet_closedBall.prod measurableSet_closedBall)
  have hKbox_fin : volume Kbox < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top)
  let C_tr : ℝ := (max M_dt 0 + max M_dx 0 * Rv) * δ⁻¹
  have hC_tr_nn : 0 ≤ C_tr :=
    mul_nonneg (add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) hRv.le))
      (inv_nonneg.mpr hδ.le)
  have hh1_dom : ∀ n (q : ℝ × (E × E)),
      |h1 n q.1 q.2.1 q.2.2| ≤ Kbox.indicator (fun _ ↦ C_tr) q := fun n q ↦ by
    by_cases hq : q ∈ Kbox
    · rw [indicator_of_mem hq]; dsimp only [h1]
      have hv_le : ‖q.2.2‖ ≤ Rv := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.2
      have hc : 0 < q.1 ∧ ‖q.2.2‖ ≤ Rv := ⟨hq.1.1, hv_le⟩
      simp only [hc, and_self, ↓reduceIte, abs_mul]
      have hdt_le : |deriv χt q.1| ≤ max M_dt 0 :=
        (by simpa [Real.norm_eq_abs] using hM_dt q.1 : |deriv χt q.1| ≤ M_dt).trans
          (le_max_left _ _)
      have hdx_le : ‖fderiv ℝ χx q.2.1‖ ≤ max M_dx 0 :=
        (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM_dx q.2.1 :
          ‖fderiv ℝ χx q.2.1‖ ≤ M_dx).trans (le_max_left _ _)
      have hfv_le : |fderiv ℝ χx q.2.1 q.2.2| ≤ max M_dx 0 * Rv := by
        have h := ContinuousLinearMap.le_opNorm (fderiv ℝ χx q.2.1) q.2.2
        rw [Real.norm_eq_abs] at h
        exact h.trans (mul_le_mul hdx_le hv_le (norm_nonneg _) (le_max_right _ _))
      have h1_le : |deriv χt q.1 * χx q.2.1| ≤ max M_dt 0 := by
        rw [abs_mul, abs_of_nonneg χx.nonneg]
        exact (mul_le_of_le_one_right (abs_nonneg _) χx.le_one).trans hdt_le
      have h2_le : |χt q.1 * fderiv ℝ χx q.2.1 q.2.2| ≤ max M_dx 0 * Rv := by
        rw [abs_mul, abs_of_nonneg χt.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) χt.le_one).trans hfv_le
      have hcut_abs : |dipernaLionsCutoff δ (S.f n q.1 q.2.1 q.2.2)| ≤ δ⁻¹ := by
        rw [abs_of_nonneg (dipernaLionsCutoff_nonneg hδ (S.nonneg n hq.1.1.le q.2.1 q.2.2))]
        exact dipernaLionsCutoff_le_inv hδ (S.nonneg n hq.1.1.le q.2.1 q.2.2)
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add h1_le h2_le)) hcut_abs (abs_nonneg _)
        (add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) hRv.le))
    · rw [indicator_of_notMem hq]; dsimp only [h1]; split_ifs with hc
      · have hor : T < q.1 ∨ Rx + 1 < ‖q.2.1‖ := by
          by_contra hnot; push Not at hnot
          exact hq ⟨⟨hc.1, hnot.1⟩,
            by simpa [Metric.mem_closedBall, dist_zero_right] using hnot.2,
            by simpa [Metric.mem_closedBall, dist_zero_right] using hc.2⟩
        rcases hor with hT_lt | hx_lt
        · obtain ⟨h0, hd0⟩ := hχt_out q.1 (Or.inr hT_lt.le); simp [h0, hd0]
        · obtain ⟨h0, hd0⟩ := hχx_out q.2.1 hx_lt; simp [h0, hd0]
      · simp
  have hh1_int : ∀ n, Integrable (fun q : ℝ × (E × E) ↦ h1 n q.1 q.2.1 q.2.2) volume ∧
      (∫ q : ℝ × (E × E), |h1 n q.1 q.2.1 q.2.2|) ≤ C_tr * volume.real Kbox := fun n ↦ by
    have hdom_i := (integrableOn_const (C := C_tr) hKbox_fin.ne).integrable_indicator hKbox_meas
    have hi : Integrable (fun q : ℝ × (E × E) ↦ h1 n q.1 q.2.1 q.2.2) volume :=
      hdom_i.mono' (hh1_meas n).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hh1_dom n q)
    refine ⟨hi, (integral_mono hi.abs hdom_i (hh1_dom n)).trans_eq ?_⟩
    rw [integral_indicator hKbox_meas, setIntegral_const, smul_eq_mul, mul_comm]
  obtain ⟨M_coll, hM_coll_nn, hM_coll⟩ := renormalized_coll_lintegral_le hB S hT hRv hδ
  let Sbox : Set (ℝ × (E × E)) := Set.Ioc 0 T ×ˢ (Set.univ ×ˢ Metric.closedBall 0 Rv)
  have hSbox_meas : MeasurableSet Sbox :=
    measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_closedBall)
  have hh2_int : ∀ n, Integrable (fun q : ℝ × (E × E) ↦ h2 n q.1 q.2.1 q.2.2) volume ∧
      (∫ q : ℝ × (E × E), |h2 n q.1 q.2.1 q.2.2|) ≤ M_coll := fun n ↦ by
    have hle_pt : ∀ q : ℝ × (E × E), ENNReal.ofReal |h2 n q.1 q.2.1 q.2.2| ≤
        Sbox.indicator (fun q : ℝ × (E × E) ↦
          ENNReal.ofReal |((1 + δ * S.f n q.1 q.2.1 q.2.2) ^ 2)⁻¹ *
            dampedCollisionOp B (S.idx n) (S.f n q.1 q.2.1) q.2.2|) q := fun q ↦ by
      by_cases hq : q ∈ Sbox
      · rw [indicator_of_mem hq]; refine ENNReal.ofReal_le_ofReal ?_; dsimp only [h2]
        have hc : 0 < q.1 ∧ ‖q.2.2‖ ≤ Rv :=
          ⟨hq.1.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.2⟩
        simp only [hc, and_self, ↓reduceIte]
        rw [show χt q.1 * χx q.2.1 * ((1 + δ * S.f n q.1 q.2.1 q.2.2) ^ 2)⁻¹ *
            dampedCollisionOp B (S.idx n) (S.f n q.1 q.2.1) q.2.2 =
          (χt q.1 * χx q.2.1) * (((1 + δ * S.f n q.1 q.2.1 q.2.2) ^ 2)⁻¹ *
            dampedCollisionOp B (S.idx n) (S.f n q.1 q.2.1) q.2.2) by ring,
          abs_mul, abs_of_nonneg (mul_nonneg χt.nonneg χx.nonneg)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          ((mul_le_of_le_one_left χx.nonneg χt.le_one).trans χx.le_one)
      · rw [indicator_of_notMem hq]; dsimp only [h2]; split_ifs with hc
        · have hT_lt : T < q.1 := by
            by_contra hle; push Not at hle
            exact hq ⟨⟨hc.1, hle⟩, Set.mem_univ _,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hc.2⟩
          simp [(hχt_out q.1 (Or.inr hT_lt.le)).1]
        · simp
    have hlint2 : (∫⁻ q : ℝ × (E × E), ENNReal.ofReal |h2 n q.1 q.2.1 q.2.2|) ≤
        ENNReal.ofReal M_coll :=
      (lintegral_mono hle_pt).trans ((lintegral_indicator hSbox_meas _).trans_le (hM_coll n))
    have hi : Integrable (fun q : ℝ × (E × E) ↦ h2 n q.1 q.2.1 q.2.2) volume :=
      ⟨(hh2_meas n).aestronglyMeasurable, by
        rw [HasFiniteIntegral, lintegral_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_eq_abs]]
        exact lt_of_le_of_lt hlint2 ENNReal.ofReal_lt_top⟩
    refine ⟨hi, ?_⟩
    have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint2
    rwa [← ofReal_integral_eq_lintegral_ofReal hi.abs (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal hM_coll_nn] at hfin
  have hh_int : ∀ n, Integrable (fun q : ℝ × (E × E) ↦ h n q.1 q.2.1 q.2.2) volume := fun n ↦
    (hh1_int n).1.add (hh2_int n).1
  have hh_L1 : ∀ n, (∫ q : ℝ × (E × E), |h n q.1 q.2.1 q.2.2|) ≤
      C_tr * volume.real Kbox + M_coll := fun n ↦
    (integral_mono (hh_int n).abs ((hh1_int n).1.abs.add (hh2_int n).1.abs)
      fun _ ↦ abs_add_le _ _).trans ((integral_add (hh1_int n).1.abs (hh2_int n).1.abs).trans_le
        (add_le_add (hh1_int n).2 (hh2_int n).2))
  have hchar : ∀ n, ∀ᵐ p : E × E ∂volume, ∀ t₁ t₂ : ℝ,
      g n t₂ (p.1 + t₂ • p.2) p.2 - g n t₁ (p.1 + t₁ • p.2) p.2 =
        ∫ s in t₁..t₂, h n s (p.1 + s • p.2) p.2 := fun n ↦
    Eventually.of_forall fun p t₁ t₂ ↦ by
      have heq := renormalized_cutoff_char_eq S (Rv := Rv) ha'_pos hδ χt
        (fun s hs ↦ hχt_out s (Or.inl hs)) χx n p t₁ t₂
      have hcongr : ∀ s, h n s (p.1 + s • p.2) p.2 =
          if 0 < s ∧ ‖p.2‖ ≤ Rv then
            (deriv χt s * χx (p.1 + s • p.2) + χt s * fderiv ℝ χx (p.1 + s • p.2) p.2) *
              dipernaLionsCutoff δ (S.f n s (p.1 + s • p.2) p.2) +
            χt s * χx (p.1 + s • p.2) * ((1 + δ * S.f n s (p.1 + s • p.2) p.2) ^ 2)⁻¹ *
              dampedCollisionOp B (S.idx n) (S.f n s (p.1 + s • p.2)) p.2
          else 0 := fun s ↦ by dsimp only [h, h1, h2]; split_ifs <;> simp
      simpa only [hcongr] using heq
  obtain ⟨φ, ρLim, hφ_mono, hρLim_meas, hρLim_int, hρLim_lim⟩ :=
    exists_subseq_tendsto_L1_velocityAvg hd hT (by linarith : 0 < Rx + 1) hRv
      (inv_nonneg.mpr hδ.le) (add_nonneg (mul_nonneg hC_tr_nn ENNReal.toReal_nonneg) hM_coll_nn)
      hMψ hg_meas (fun n ↦ (hh1_meas n).add (hh2_meas n)) hψ_meas hψ_bdd hg_bdd hg_supp
      hh_int hh_L1 hchar
  refine ⟨φ, ρLim, hφ_mono, hρLim_meas, hρLim_int.integrableOn, ?_⟩
  refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hρLim_lim
  have heq_on : ∀ p ∈ Set.Ioc a b ×ˢ Metric.closedBall (0 : E) Rx,
      (∫ v in Metric.closedBall (0 : E) Rv, ψ v * dipernaLionsCutoff δ (S.f (φ k) p.1 p.2 v)) =
        ∫ v : E, ψ v * g (φ k) p.1 p.2 v := fun p hp ↦ by
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Metric.closedBall (0 : E) Rv
    · have hv_le : ‖v‖ ≤ Rv := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      have hc : 0 < p.1 ∧ ‖v‖ ≤ Rv := ⟨lt_trans ha hp.1.1, hv_le⟩
      have hχt1 : χt p.1 = 1 := χt.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp only [χt, mt, rIn_t]; constructor <;> linarith [hp.1.1, hp.1.2])
      rw [indicator_of_mem hv]; dsimp only [g]
      simp only [hc, and_self, ↓reduceIte, hχt1, χx.one_of_mem_closedBall hp.2, one_mul]
    · have hv_not : ¬ ‖v‖ ≤ Rv := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      rw [indicator_of_notMem hv]; dsimp only [g]; simp [hv_not]
  rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_closedBall)
    fun p hp ↦ by rw [heq_on p hp]]
  have hg_k_int : Integrable (fun q : ℝ × (E × E) ↦ g (φ k) q.1 q.2.1 q.2.2) volume :=
    ((integrableOn_const (C := δ⁻¹) hKbox_fin.ne).integrable_indicator hKbox_meas).mono'
      (hg_meas (φ k)).aestronglyMeasurable (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; by_cases hq : q ∈ Kbox
        · rw [indicator_of_mem hq]; exact hg_bdd (φ k) q.1 q.2.1 q.2.2
        · rw [indicator_of_notMem hq, hg_supp (φ k) q.1 q.2.1 q.2.2 (by
            by_contra hc; push Not at hc
            exact hq ⟨⟨hc.1.1, hc.1.2.le⟩,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hc.2.1,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hc.2.2⟩), abs_zero])
  let eA : ((ℝ × E) × E) ≃ᵐ (ℝ × (E × E)) := MeasurableEquiv.prodAssoc
  have hρk_int : Integrable (fun p : ℝ × E ↦ ∫ v : E, ψ v * g (φ k) p.1 p.2 v) volume :=
    ((((measurePreserving_prodAssoc_vol.integrable_comp_emb eA.measurableEmbedding).mpr
      hg_k_int).norm.const_mul Mψ).mono'
      ((hψ_meas.comp measurable_snd).mul ((hg_meas (φ k)).comp eA.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        change ‖ψ r.2 * g (φ k) r.1.1 r.1.2 r.2‖ ≤ Mψ * ‖g (φ k) r.1.1 r.1.2 r.2‖
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψ_bdd r.2) (abs_nonneg _))).integral_prod_left
  exact setIntegral_le_integral (hρk_int.sub hρLim_int).abs
    (Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- Fubini pairing identity connecting set integrals of a velocity average on `(a, b] × B_{Rx}` to
spacetime integrals on `(0, T] × ℝ^{2d}`. -/
private lemma setIntegral_velocityAvg_eq_spacetime {d : ℕ}
    {T a b Rx Rv Mψ : ℝ} (ha : 0 < a) (hbT : b < T) (hMψ : 0 ≤ Mψ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_meas : Measurable ψ) (hψ_bdd : ∀ v, |ψ v| ≤ Mψ)
    {A : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfm : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f q.1 q.2.1 q.2.2))
    (hfi : IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f q.1 q.2.1 q.2.2) (Set.Ioc 0 T ×ˢ Set.univ) volume) :
    let E := EuclideanSpace ℝ (Fin d)
    let S_A : Set (ℝ × E) := A ∩ (Set.Ioc a b ×ˢ Metric.closedBall 0 Rx)
    (∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ Set.univ,
        f q.1 q.2.1 q.2.2 *
          (S_A.indicator (fun _ ↦ (1 : ℝ)) (q.1, q.2.1) *
            (Metric.closedBall (0 : E) Rv).indicator ψ q.2.2)) =
      ∫ p in A, (∫ v in Metric.closedBall (0 : E) Rv, ψ v * f p.1 p.2 v)
        ∂volume.restrict (Set.Ioc a b ×ˢ Metric.closedBall (0 : E) Rx) := by
  intro E S_A
  let B_Rv : Set E := Metric.closedBall (0 : E) Rv
  let gTest : ℝ × (E × E) → ℝ := fun q ↦
    S_A.indicator (fun _ ↦ (1 : ℝ)) (q.1, q.2.1) * B_Rv.indicator ψ q.2.2
  have hSA_meas : MeasurableSet S_A := hA.inter (measurableSet_Ioc.prod measurableSet_closedBall)
  have hgTest_meas : Measurable gTest :=
    ((measurable_const.indicator hSA_meas).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((hψ_meas.indicator measurableSet_closedBall).comp measurable_snd.snd)
  have hgTest_bdd : ∀ q, |gTest q| ≤ Mψ := fun q ↦ by
    dsimp only [gTest]; rw [abs_mul]
    by_cases h1 : (q.1, q.2.1) ∈ S_A
    · rw [indicator_of_mem h1, abs_one, one_mul]
      by_cases h2 : q.2.2 ∈ B_Rv
      · rw [indicator_of_mem h2]; exact hψ_bdd q.2.2
      · rw [indicator_of_notMem h2, abs_zero]; exact hMψ
    · rw [indicator_of_notMem h1, abs_zero, zero_mul]; exact hMψ
  let eA : ((ℝ × E) × E) ≃ᵐ (ℝ × (E × E)) := MeasurableEquiv.prodAssoc
  have hres := measurePreserving_prodAssoc_vol.restrict_preimage_emb eA.measurableEmbedding
    (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))
  have hpre_eq : eA ⁻¹' (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) =
      (Set.Ioc 0 T ×ˢ (Set.univ : Set E)) ×ˢ (Set.univ : Set E) := by
    ext ⟨⟨t, x⟩, v⟩; exact ⟨fun h ↦ ⟨⟨h.1, trivial⟩, trivial⟩, fun h ↦ ⟨h.1.1, trivial⟩⟩
  have hprod_i : Integrable (fun r : (ℝ × E) × E ↦ f r.1.1 r.1.2 r.2 * gTest (eA r))
      ((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod volume) := by
    have h0 : Integrable (fun r : (ℝ × E) × E ↦ f r.1.1 r.1.2 r.2 * gTest (eA r))
        ((volume.prod volume).restrict (eA ⁻¹' (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))))) :=
      (((hres.integrable_comp_emb eA.measurableEmbedding).mpr hfi).norm.const_mul Mψ).mono'
        ((hfm.comp eA.measurable).mul (hgTest_meas.comp eA.measurable)).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ by
          change ‖f r.1.1 r.1.2 r.2 * gTest (eA r)‖ ≤ Mψ * ‖f r.1.1 r.1.2 r.2‖
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mψ]
          exact mul_le_mul_of_nonneg_left (hgTest_bdd (eA r)) (abs_nonneg _))
    rwa [hpre_eq, ← Measure.prod_restrict, Measure.restrict_univ] at h0
  rw [← hres.integral_comp eA.measurableEmbedding
    (fun q : ℝ × (E × E) ↦ f q.1 q.2.1 q.2.2 * gTest q)]
  change (∫ r in eA ⁻¹' (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))),
    f r.1.1 r.1.2 r.2 * gTest (eA r) ∂volume.prod volume) = _
  rw [hpre_eq, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hprod_i]
  have hinner : ∀ p : ℝ × E,
      (∫ v : E, f p.1 p.2 v * gTest (eA (p, v))) =
        S_A.indicator (fun p : ℝ × E ↦ ∫ v in B_Rv, ψ v * f p.1 p.2 v) p := fun p ↦ by
    have hev : ∀ v : E,
        gTest (eA (p, v)) = S_A.indicator (fun _ ↦ (1 : ℝ)) p * B_Rv.indicator ψ v :=
      fun _ ↦ rfl
    simp_rw [hev]
    by_cases hp : p ∈ S_A
    · rw [indicator_of_mem hp, indicator_of_mem hp, ← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      change f p.1 p.2 v * (1 * B_Rv.indicator ψ v) = B_Rv.indicator (fun v ↦ ψ v * f p.1 p.2 v) v
      rw [one_mul]; by_cases hv : v ∈ B_Rv <;> simp [hv, mul_comm]
    · simp [indicator_of_notMem hp]
  simp_rw [hinner]
  have hinter : S_A ∩ (Set.Ioc 0 T ×ˢ (Set.univ : Set E)) = S_A :=
    Set.inter_eq_left.mpr fun p hp ↦ ⟨⟨lt_trans ha hp.2.1.1, hp.2.1.2.trans hbT.le⟩, Set.mem_univ _⟩
  rw [integral_indicator hSA_meas, Measure.restrict_restrict hSA_meas, hinter,
    Measure.restrict_restrict hA]

/-- Strong $L^1$ velocity averaging for `W.S.f` on an interior slab `(a, b] × B_{Rx}`
(`0 < a < b < T`). -/
private lemma velocityAvg_tendsto_L1_inner {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T a b Rx Rv Mψ : ℝ} (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (hRx : 0 < Rx) (hRv : 0 < Rv) (hMψ : 0 ≤ Mψ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_meas : Measurable ψ) (hψ_bdd : ∀ v, |ψ v| ≤ Mψ) :
    Tendsto (fun n ↦ ∫ p : ℝ × EuclideanSpace ℝ (Fin d) in
        Set.Ioc a b ×ˢ Metric.closedBall 0 Rx,
      |(∫ v in Metric.closedBall 0 Rv, ψ v * W.S.f n p.1 p.2 v) -
        ∫ v in Metric.closedBall 0 Rv, ψ v * W.fSt p.1 p.2 v|) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hT : 0 < T := lt_trans (lt_trans ha hab) hbT
  let B_Rx : Set E := Metric.closedBall (0 : E) Rx
  let B_Rv : Set E := Metric.closedBall (0 : E) Rv
  let μ : Measure (ℝ × E) := volume.restrict (Set.Ioc a b ×ˢ B_Rx)
  let ρ : ℕ → ℝ × E → ℝ := fun n p ↦ ∫ v in B_Rv, ψ v * W.S.f n p.1 p.2 v
  let ρSt : ℝ × E → ℝ := fun p ↦ ∫ v in B_Rv, ψ v * W.fSt p.1 p.2 v
  have hsub_ab : Set.Ioc a b ×ˢ (Set.univ : Set (E × E)) ⊆
      Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)) :=
    Set.prod_mono (Set.Ioc_subset_Ioc ha.le hbT.le) Subset.rfl
  have hρ_data : ∀ n, Integrable (ρ n) μ ∧
      ∀ᵐ p : ℝ × E ∂μ, Integrable (fun v ↦ ψ v * W.S.f n p.1 p.2 v) (volume.restrict B_Rv) :=
    fun n ↦
      have h := velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_Rv) hMψ hψ_meas hψ_bdd
        (W.S.meas n) (((W.weak_spacetime T hT).1 n).mono_measure
          (Measure.restrict_mono hsub_ab le_rfl))
      ⟨h.1, h.2.1⟩
  have hρSt_int : Integrable ρSt μ :=
    (velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_Rv) hMψ hψ_meas hψ_bdd W.fSt_meas
      ((W.weak_spacetime T hT).2.1.mono_measure (Measure.restrict_mono hsub_ab le_rfl))).1
  rw [Metric.tendsto_atTop]
  by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ∫ p, |ρ n p - ρSt p| ∂μ := fun N ↦ by
    obtain ⟨n, hn, hge⟩ := hfreq N; refine ⟨n, hn, ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hge
  let α : ℕ → ℕ := Nat.rec (Classical.choose (hex 0)) fun _ prev ↦ Classical.choose (hex (prev + 1))
  have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (α k + 1))).1
  have hα_ge : ∀ k : ℕ, ε ≤ ∫ p, |ρ (α k) p - ρSt p| ∂μ := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k => exact (Classical.choose_spec (hex (α k + 1))).2
  let δm : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hδm_pos : ∀ m, 0 < δm m := fun m ↦ by dsimp only [δm]; positivity
  let ρc : ℕ → ℕ → ℝ × E → ℝ := fun m n p ↦
    ∫ v in B_Rv, ψ v * dipernaLionsCutoff (δm m) (W.S.f n p.1 p.2 v)
  let P : ℕ → (ℕ → ℕ) → Prop := fun m φ ↦
    ∃ L : ℝ × E → ℝ, Measurable L ∧ Integrable L μ ∧
      Tendsto (fun j ↦ ∫ p, |ρc m (α (φ j)) p - L p| ∂μ) atTop (𝓝 0)
  obtain ⟨β, hβ_mono, hP⟩ := exists_strictMono_diagonal (P := P)
    (fun m φ hφ ↦ by
      obtain ⟨ψs, L, hψs, hLm, hLi, hLlim⟩ := exists_subseq_tendsto_L1_cutoff_inner hd hB
        (W.S.subseq (hα_mono.comp hφ)) ha hab hbT hRx hRv hMψ (hδm_pos m) hψ_meas hψ_bdd
      exact ⟨ψs, hψs, L, hLm, hLi, hLlim⟩)
    (fun m φ₁ φ₂ ⟨L, hLm, hLi, hLlim⟩ htl ↦
      ⟨L, hLm, hLi, tendsto_comp_of_eventually_eq_comp
        (u := fun j ↦ ∫ p, |ρc m (α j) p - L p| ∂μ) hLlim htl⟩)
  choose Lm hLm_meas hLm_int hLm_lim using hP
  let γ : ℕ → ℕ := α ∘ β
  have hγ_mono : StrictMono γ := hα_mono.comp hβ_mono
  have hρc_int : ∀ m n, Integrable (ρc m n) μ := fun m n ↦ by
    have hm_cut : Measurable (fun q : ℝ × (E × E) ↦
        dipernaLionsCutoff (δm m) (W.S.f n q.1 q.2.1 q.2.2)) := by
      simp only [dipernaLionsCutoff_apply]
      exact (W.S.meas n).div (measurable_const.add (measurable_const.mul (W.S.meas n)))
    have hi_cut : IntegrableOn (fun q : ℝ × (E × E) ↦
        dipernaLionsCutoff (δm m) (W.S.f n q.1 q.2.1 q.2.2))
        (Set.Ioc a b ×ˢ Set.univ) volume :=
      (((W.weak_spacetime T hT).1 n).mono_measure (Measure.restrict_mono hsub_ab le_rfl)).mono'
        hm_cut.aestronglyMeasurable
        ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦ by
          have hnn := W.S.nonneg n (ha.le.trans hq.1.1.le) q.2.1 q.2.2
          change ‖dipernaLionsCutoff (δm m) (W.S.f n q.1 q.2.1 q.2.2)‖ ≤ W.S.f n q.1 q.2.1 q.2.2
          rw [Real.norm_of_nonneg (dipernaLionsCutoff_nonneg (hδm_pos m) hnn)]
          linarith [sub_dipernaLionsCutoff_nonneg (hδm_pos m) hnn])
    exact (velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_Rv)
      (g := fun t x v ↦ dipernaLionsCutoff (δm m) (W.S.f n t x v))
      hMψ hψ_meas hψ_bdd hm_cut hi_cut).1
  have happrox : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ∀ n, ∫ p, |ρ n p - ρc m n p| ∂μ ≤ η := by
    intro η hη
    have hL_tend : Tendsto (fun L : ℝ ↦ Mψ * T * W.S.cLog / Real.log L) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Mψ * T * W.S.cLog)).mul
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (hL_tend.eventually (Iio_mem_nhds (half_pos hη)))
    let L : ℝ := max 2 L₀
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * (Mψ * T * L * W.S.C₀ + 1) / η)
    refine ⟨m, fun n ↦ ?_⟩
    obtain ⟨hdiff_i, hdiff_le⟩ :=
      slab_sub_dipernaLionsCutoff_le W.S n hT (le_max_left 2 L₀) (hδm_pos m)
    have hdiff_m : Measurable (fun q : ℝ × (E × E) ↦
        W.S.f n q.1 q.2.1 q.2.2 - dipernaLionsCutoff (δm m) (W.S.f n q.1 q.2.1 q.2.2)) :=
      (W.S.meas n).sub (by
        simp only [dipernaLionsCutoff_apply]
        exact (W.S.meas n).div (measurable_const.add (measurable_const.mul (W.S.meas n))))
    obtain ⟨_, hd_ae, hbound_ab⟩ := velocityAvg_integrable_and_L1_le (s₁ := a) (s₂ := b)
      (S_x := B_Rx) (S_v := B_Rv)
      (g := fun t x v ↦ W.S.f n t x v - dipernaLionsCutoff (δm m) (W.S.f n t x v))
      hMψ hψ_meas hψ_bdd hdiff_m (hdiff_i.mono_set hsub_ab)
    have hcongr : (∫ p, |ρ n p - ρc m n p| ∂μ) =
        ∫ p, |∫ v in B_Rv, ψ v * (W.S.f n p.1 p.2 v -
          dipernaLionsCutoff (δm m) (W.S.f n p.1 p.2 v))| ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(hρ_data n).2, hd_ae] with p hfp hdp
      have hcp : Integrable (fun v : E ↦ ψ v * dipernaLionsCutoff (δm m) (W.S.f n p.1 p.2 v))
          (volume.restrict B_Rv) :=
        (hfp.sub hdp).congr (Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)
      dsimp only [ρ, ρc]; rw [← integral_sub hfp hcp]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
    rw [hcongr]
    have hδ_bound : Mψ * T * (δm m * L * W.S.C₀) ≤ η / 2 := by
      have hmul := (div_le_iff₀ hη).mp (hm.trans (by linarith : (m : ℝ) ≤ (m : ℝ) + 1))
      dsimp only [δm]
      rw [show Mψ * T * (((m : ℝ) + 1)⁻¹ * L * W.S.C₀) =
          (Mψ * T * L * W.S.C₀) / ((m : ℝ) + 1) by ring, div_le_iff₀ (by positivity)]
      nlinarith
    have hsub_le := setIntegral_mono_set hdiff_i.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hsub_ab)
    have hL_bound : Mψ * T * W.S.cLog / Real.log L < η / 2 := hL₀ L (le_max_right _ _)
    calc (∫ p, |∫ v in B_Rv, ψ v * (W.S.f n p.1 p.2 v -
            dipernaLionsCutoff (δm m) (W.S.f n p.1 p.2 v))| ∂μ)
        ≤ Mψ * (T * (δm m * L * W.S.C₀ + W.S.cLog / Real.log L)) :=
          hbound_ab.trans (mul_le_mul_of_nonneg_left (hsub_le.trans hdiff_le) hMψ)
      _ = Mψ * T * (δm m * L * W.S.C₀) + Mψ * T * W.S.cLog / Real.log L := by ring
      _ ≤ η := by linarith
  let seqLp : ℕ → Lp ℝ 1 μ := fun j ↦ (hρ_data (γ j)).1.toL1 (ρ (γ j))
  have hdist_eq : ∀ (u v : ℝ × E → ℝ) (hu : Integrable u μ) (hv : Integrable v μ),
      dist (hu.toL1 u) (hv.toL1 v) = ∫ p, |u p - v p| ∂μ := fun u v hu hv ↦ by
    rw [Lp.dist_def]
    have hae : (⇑(hu.toL1 u) - ⇑(hv.toL1 v)) =ᵐ[μ] fun p ↦ u p - v p := by
      filter_upwards [hu.coeFn_toL1, hv.coeFn_toL1] with p h1 h2
      change (hu.toL1 u : ℝ × E → ℝ) p - (hv.toL1 v : ℝ × E → ℝ) p = u p - v p; rw [h1, h2]
    rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm]
    · simp_rw [← ofReal_norm, Real.norm_eq_abs]
      have habs_i : Integrable (fun p : ℝ × E ↦ |u p - v p|) μ := (hu.sub hv).abs
      rw [← ofReal_integral_eq_lintegral_ofReal habs_i (Eventually.of_forall fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
    · exact (hu.sub hv).aestronglyMeasurable
  have hcauchy : CauchySeq seqLp := by
    rw [Metric.cauchySeq_iff]; intro η hη
    obtain ⟨m, hm⟩ := happrox (η / 4) (by positivity)
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (hLm_lim m)) (η / 4) (by positivity)
    refine ⟨J, fun i hi j hj ↦ ?_⟩
    have hJi : ∫ p, |ρc m (γ i) p - Lm m p| ∂μ < η / 4 := by
      have h := hJ i hi
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
    have hJj : ∫ p, |ρc m (γ j) p - Lm m p| ∂μ < η / 4 := by
      have h := hJ j hj
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
    let Li : Lp ℝ 1 μ := (hρc_int m (γ i)).toL1 (ρc m (γ i))
    let Lj : Lp ℝ 1 μ := (hρc_int m (γ j)).toL1 (ρc m (γ j))
    let LL : Lp ℝ 1 μ := (hLm_int m).toL1 (Lm m)
    have htri := (dist_triangle (seqLp i) Li (seqLp j)).trans
      (add_le_add le_rfl ((dist_triangle Li LL (seqLp j)).trans
        (add_le_add le_rfl (dist_triangle LL Lj (seqLp j)))))
    have hd1 : dist (seqLp i) Li ≤ η / 4 := by rw [hdist_eq]; exact hm (γ i)
    have hd2 : dist Li LL < η / 4 := by rw [hdist_eq]; exact hJi
    have hd3 : dist LL Lj < η / 4 := by rw [dist_comm, hdist_eq]; exact hJj
    have hd4 : dist Lj (seqLp j) ≤ η / 4 := by rw [dist_comm, hdist_eq]; exact hm (γ j)
    linarith
  obtain ⟨uLim, huLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let ρ' : ℝ × E → ℝ := (Lp.aestronglyMeasurable uLim).mk uLim
  have hρ'_ae : (uLim : ℝ × E → ℝ) =ᵐ[μ] ρ' := (Lp.aestronglyMeasurable uLim).ae_eq_mk
  have hρ'_int : Integrable ρ' μ := (L1.integrable_coeFn uLim).congr hρ'_ae
  have hstrong : Tendsto (fun j ↦ ∫ p, |ρ (γ j) p - ρ' p| ∂μ) atTop (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.mp huLim).congr fun j ↦ ?_
    have hu_eq : uLim = hρ'_int.toL1 ρ' := by ext1; exact hρ'_ae.trans hρ'_int.coeFn_toL1.symm
    rw [hu_eq, hdist_eq]
  have hae_eq : ρ' =ᵐ[μ] ρSt := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hρ'_int.integrableOn) (fun _ _ _ ↦ hρSt_int.integrableOn) fun A hA _ ↦ ?_
    have hlim1 := (tendstoWeakL1_of_strong_L1 (fun j ↦ (hρ_data (γ j)).1) hρ'_int
      hstrong).tendsto_setIntegral hA
    have hlim2 : Tendsto (fun j ↦ ∫ p in A, ρ (γ j) p ∂μ) atTop (𝓝 (∫ p in A, ρSt p ∂μ)) := by
      let S_A : Set (ℝ × E) := A ∩ (Set.Ioc a b ×ˢ B_Rx)
      let gTest : ℝ × (E × E) → ℝ := fun q ↦
        S_A.indicator (fun _ ↦ (1 : ℝ)) (q.1, q.2.1) * B_Rv.indicator ψ q.2.2
      have hwk := ((W.weak_spacetime T hT).comp_strictMono hγ_mono).2.2 gTest
        ((((measurable_const.indicator (hA.inter (measurableSet_Ioc.prod
          measurableSet_closedBall))).comp (measurable_fst.prodMk measurable_snd.fst)).mul
          ((hψ_meas.indicator measurableSet_closedBall).comp
            measurable_snd.snd)).aestronglyMeasurable)
        ⟨Mψ, Eventually.of_forall fun q ↦ by
          dsimp only [gTest]; rw [abs_mul]
          by_cases h1 : (q.1, q.2.1) ∈ S_A
          · rw [indicator_of_mem h1, abs_one, one_mul]
            by_cases h2 : q.2.2 ∈ B_Rv
            · rw [indicator_of_mem h2]; exact hψ_bdd q.2.2
            · rw [indicator_of_notMem h2, abs_zero]; exact hMψ
          · rw [indicator_of_notMem h1, abs_zero, zero_mul]; exact hMψ⟩
      rw [setIntegral_velocityAvg_eq_spacetime ha hbT hMψ hψ_meas hψ_bdd hA W.fSt_meas
        (W.weak_spacetime T hT).2.1] at hwk
      exact hwk.congr fun j ↦ setIntegral_velocityAvg_eq_spacetime ha hbT hMψ hψ_meas hψ_bdd hA
        (W.S.meas (γ j)) ((W.weak_spacetime T hT).1 (γ j))
    exact tendsto_nhds_unique hlim1 hlim2
  have hcontra : Tendsto (fun j ↦ ∫ p, |ρ (γ j) p - ρSt p| ∂μ) atTop (𝓝 0) :=
    hstrong.congr fun j ↦ integral_congr_ae (hae_eq.mono fun p hp ↦ by dsimp only; rw [hp])
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hcontra) ε hε
  have hJ0 := hJ J le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hJ0
  dsimp only [γ, Function.comp_apply] at hJ0
  linarith [hα_ge (β J)]

/-- Full-sequence strong $L^1((0, T] \times \overline{B}(0, R_x))$ convergence of bounded velocity
averages for any weak Boltzmann limit `W : WeakBoltzmannLimit B f₀`. -/
theorem weakBoltzmannLimit_tendsto_L1_velocityAvg {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Rx Rv Mψ : ℝ} (hT : 0 < T) (hRx : 0 < Rx) (hRv : 0 < Rv) (hMψ : 0 ≤ Mψ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_meas : Measurable ψ) (hψ_bdd : ∀ v, |ψ v| ≤ Mψ) :
    Tendsto (fun n ↦ ∫ p : ℝ × EuclideanSpace ℝ (Fin d) in
        Set.Ioc 0 T ×ˢ Metric.closedBall 0 Rx,
      |(∫ v in Metric.closedBall 0 Rv, ψ v * W.S.f n p.1 p.2 v) -
        ∫ v in Metric.closedBall 0 Rv, ψ v * W.fSt p.1 p.2 v|) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_Rx : Set E := Metric.closedBall (0 : E) Rx
  let B_Rv : Set E := Metric.closedBall (0 : E) Rv
  let ρ : ℕ → ℝ × E → ℝ := fun n p ↦ ∫ v in B_Rv, ψ v * W.S.f n p.1 p.2 v
  let ρSt : ℝ × E → ℝ := fun p ↦ ∫ v in B_Rv, ψ v * W.fSt p.1 p.2 v
  rw [Metric.tendsto_atTop]; intro ε hε
  have hden_pos : 0 < 8 * (Mψ + 1) * (W.S.C₀ + 1) := by
    have h1 : 0 < Mψ + 1 := by linarith
    have h2 : 0 < W.S.C₀ + 1 := by linarith [W.S.hC₀]
    positivity
  let a : ℝ := min (T / 4) (ε / (8 * (Mψ + 1) * (W.S.C₀ + 1)))
  let b : ℝ := T - a
  have ha_pos : 0 < a := lt_min (by linarith) (div_pos hε hden_pos)
  have ha_le : a ≤ T / 4 := min_le_left _ _
  have hab : a < b := by dsimp only [b]; linarith
  have hbT : b < T := by dsimp only [b]; linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (velocityAvg_tendsto_L1_inner hd hB W ha_pos hab hbT hRx hRv hMψ hψ_meas hψ_bdd))
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hstrip_le : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T →
      IntegrableOn (fun p : ℝ × E ↦ |ρ n p - ρSt p|) (Set.Ioc s₁ s₂ ×ˢ B_Rx) volume ∧
      (∫ p in Set.Ioc s₁ s₂ ×ˢ B_Rx, |ρ n p - ρSt p|) ≤ 2 * Mψ * (s₂ - s₁) * W.S.C₀ := by
    intro s₁ s₂ hs₁ hs₁₂ hs₂
    obtain ⟨hfn, hfst_i, hfst_le⟩ := weakBoltzmannLimit_slab_integral_le W hs₁ hs₁₂ hs₂
    obtain ⟨hρn_i, _, hρn_le⟩ := velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_Rv)
      hMψ hψ_meas hψ_bdd (W.S.meas n) (hfn n).1
    obtain ⟨hρs_i, _, hρs_le⟩ := velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_Rv)
      hMψ hψ_meas hψ_bdd W.fSt_meas hfst_i
    refine ⟨(hρn_i.sub hρs_i).abs, ?_⟩
    have hfn_abs : (∫ q : ℝ × (E × E) in Set.Ioc s₁ s₂ ×ˢ Set.univ, |W.S.f n q.1 q.2.1 q.2.2|) =
        ∫ q : ℝ × (E × E) in Set.Ioc s₁ s₂ ×ˢ Set.univ, W.S.f n q.1 q.2.1 q.2.2 :=
      setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun q hq ↦
        abs_of_nonneg (W.S.nonneg n (hs₁.trans hq.1.1.le) q.2.1 q.2.2)
    have hfst_abs : (∫ q : ℝ × (E × E) in Set.Ioc s₁ s₂ ×ˢ Set.univ, |W.fSt q.1 q.2.1 q.2.2|) =
        ∫ q : ℝ × (E × E) in Set.Ioc s₁ s₂ ×ˢ Set.univ, W.fSt q.1 q.2.1 q.2.2 :=
      setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun q _ ↦
        abs_of_nonneg (W.fSt_nn q.1 q.2.1 q.2.2)
    calc (∫ p in Set.Ioc s₁ s₂ ×ˢ B_Rx, |ρ n p - ρSt p|)
        ≤ (∫ p in Set.Ioc s₁ s₂ ×ˢ B_Rx, |ρ n p|) + ∫ p in Set.Ioc s₁ s₂ ×ˢ B_Rx, |ρSt p| :=
          (integral_mono (hρn_i.sub hρs_i).abs (hρn_i.abs.add hρs_i.abs) fun _ ↦
            abs_sub _ _).trans_eq (integral_add hρn_i.abs hρs_i.abs)
      _ ≤ Mψ * ((s₂ - s₁) * W.S.C₀) + Mψ * ((s₂ - s₁) * W.S.C₀) := by
          rw [hfn_abs] at hρn_le; rw [hfst_abs] at hρs_le
          exact add_le_add (hρn_le.trans (mul_le_mul_of_nonneg_left (hfn n).2 hMψ))
            (hρs_le.trans (mul_le_mul_of_nonneg_left hfst_le hMψ))
      _ = 2 * Mψ * (s₂ - s₁) * W.S.C₀ := by ring
  have h1 := hstrip_le 0 a le_rfl ha_pos.le (by linarith)
  have h2 := hstrip_le a b ha_pos.le hab.le hbT.le
  have h3 := hstrip_le b T (by linarith) hbT.le le_rfl
  have hunion1 : Set.Ioc 0 T ×ˢ B_Rx = (Set.Ioc 0 b ×ˢ B_Rx) ∪ (Set.Ioc b T ×ˢ B_Rx) := by
    rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc (by linarith) hbT.le]
  have hunion2 : Set.Ioc 0 b ×ˢ B_Rx = (Set.Ioc 0 a ×ˢ B_Rx) ∪ (Set.Ioc a b ×ˢ B_Rx) := by
    rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc ha_pos.le hab.le]
  have hdisj1 : Disjoint (Set.Ioc 0 b ×ˢ B_Rx) (Set.Ioc b T ×ˢ B_Rx) :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ not_lt.mpr hp1.1.2 hp2.1.1
  have hdisj2 : Disjoint (Set.Ioc 0 a ×ˢ B_Rx) (Set.Ioc a b ×ˢ B_Rx) :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ not_lt.mpr hp1.1.2 hp2.1.1
  have hsplit : (∫ p in Set.Ioc 0 T ×ˢ B_Rx, |ρ n p - ρSt p|) =
      (∫ p in Set.Ioc 0 a ×ˢ B_Rx, |ρ n p - ρSt p|) +
      (∫ p in Set.Ioc a b ×ˢ B_Rx, |ρ n p - ρSt p|) +
      (∫ p in Set.Ioc b T ×ˢ B_Rx, |ρ n p - ρSt p|) := by
    rw [hunion1, setIntegral_union hdisj1 (measurableSet_Ioc.prod measurableSet_closedBall)
        (hstrip_le 0 b le_rfl (by linarith) hbT.le).1 h3.1,
      hunion2, setIntegral_union hdisj2 (measurableSet_Ioc.prod measurableSet_closedBall) h1.1 h2.1]
  have ha_small : 2 * Mψ * a * W.S.C₀ ≤ ε / 4 := by
    have h2' := (le_div_iff₀ hden_pos).mp (min_le_right (T / 4) _ : a ≤ _)
    have h3' : Mψ * W.S.C₀ ≤ (Mψ + 1) * (W.S.C₀ + 1) := by nlinarith [W.S.hC₀]
    nlinarith [ha_pos]
  have hmid : (∫ p in Set.Ioc a b ×ˢ B_Rx, |ρ n p - ρSt p|) < ε / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
  rw [hsplit]
  have hleft : (∫ p in Set.Ioc 0 a ×ˢ B_Rx, |ρ n p - ρSt p|) ≤ ε / 4 := by
    have := h1.2; rw [sub_zero] at this; linarith
  have hright : (∫ p in Set.Ioc b T ×ˢ B_Rx, |ρ n p - ρSt p|) ≤ ε / 4 := by
    have := h3.2; rw [show T - b = a by dsimp only [b]; ring] at this; linarith
  linarith

end VelocityAvgLimit

end MeasureTheory
