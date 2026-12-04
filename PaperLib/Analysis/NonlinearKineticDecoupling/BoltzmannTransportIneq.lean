module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannTransportChar

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Distributional Transport Inequalities along Characteristics

Converts distributional transport inequalities $(\partial_t + v \cdot \nabla_x) U \le R$ on
$(0, \infty) \times \mathbb{R}^{2d}$ (both interior and with initial trace $u_0$ at $t = 0$) into
almost-everywhere integral inequalities along free-streaming characteristics.

## Main declarations

- `MeasureTheory.ae_le_characteristic_integral_of_transport_dist_le`: interior distributional
  transport inequality implies local integrability and integral inequalities along a.e.
  characteristic outside a null time set.
- `MeasureTheory.ae_le_characteristic_integral_zero_of_transport_dist_le`: initial-trace
  distributional transport inequality implies local integrability on $[0, \infty)$ and
  $U(t, y + t v, v) - u_0(y, v) \le \int_0^t R(s, y + s v, v)\,ds$ for a.e. $(y, v)$ and a.e.
  $t > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section DistributionalTransportIneq

/-- **Distributional Transport Inequality along Characteristics**: if measurable
$U, R \in L^1_{\mathrm{loc}}((0, \infty) \times \mathbb{R}^{2d})$ satisfy
$(\partial_t + v \cdot \nabla_x) U \le R$ in the distributional sense on
$(0, \infty) \times \mathbb{R}^d \times \mathbb{R}^d$, then for a.e. $(y, v) \in \mathbb{R}^{2d}$,
the pullbacks $t \mapsto U(t, y + t v, v)$ and $t \mapsto R(t, y + t v, v)$ are locally integrable
on $(0, \infty)$ and there exists a null set $N \subset \mathbb{R}$ such that
$U(t_2, y + t_2 v, v) - U(t_1, y + t_1 v, v) \le \int_{t_1}^{t_2} R(s, y + s v, v)\,ds$ for all
$t_1 \le t_2$ in $(0, \infty) \setminus N$. -/
theorem ae_le_characteristic_integral_of_transport_dist_le {d : ℕ}
    {U R : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      U q.1 q.2.1 q.2.2))
    (hR_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      R q.1 q.2.1 q.2.2))
    (hU_loc : LocallyIntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ U q.1 q.2.1 q.2.2) (Set.Ioi 0 ×ˢ Set.univ) volume)
    (hR_loc : LocallyIntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ R q.1 q.2.1 q.2.2) (Set.Ioi 0 ×ˢ Set.univ) volume)
    (hdist : ∀ φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      (∀ q, 0 ≤ φ q) →
      0 ≤ ∫ q, (U q.1 q.2.1 q.2.2 * (deriv (fun s ↦ φ (s, q.2)) q.1 +
        fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) +
        R q.1 q.2.1 q.2.2 * φ q)) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      LocallyIntegrableOn (fun t ↦ U t (p.1 + t • p.2) p.2) (Set.Ioi 0) volume ∧
      LocallyIntegrableOn (fun t ↦ R t (p.1 + t • p.2) p.2) (Set.Ioi 0) volume ∧
      ∃ N : Set ℝ, volume N = 0 ∧
        ∀ t₁ ∈ Set.Ioi (0 : ℝ), ∀ t₂ ∈ Set.Ioi (0 : ℝ), t₁ ∉ N → t₂ ∉ N → t₁ ≤ t₂ →
          U t₂ (p.1 + t₂ • p.2) p.2 - U t₁ (p.1 + t₁ • p.2) p.2 ≤
            ∫ s in t₁..t₂, R s (p.1 + s • p.2) p.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := galileanSpacetimeEquiv d
  have he_mp := measurePreserving_galileanSpacetime d
  let rm : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  let ηm : ℕ → ContDiffBump (0 : ℝ) := fun m ↦
    ⟨rm m / 2, rm m, half_pos (by positivity), half_lt_self (by positivity)⟩
  let θ_of : ℝ → ℝ → ℕ → ℝ → ℝ := fun a b m ↦
    (ηm m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ))
  have hrat_ae : ∀ (q₁ q₂ : ℚ) (m : ℕ),
      ∀ᵐ p : E × E ∂volume,
        (q₁ : ℝ) < (q₂ : ℝ) → rm m < (q₁ : ℝ) →
          (∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume ((q₂ : ℝ) - s) *
              U s (p.1 + s • p.2) p.2) -
            (∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume ((q₁ : ℝ) - s) *
              U s (p.1 + s • p.2) p.2) ≤
            ∫ s in Set.Ioi (0 : ℝ), R s (p.1 + s • p.2) p.2 * θ_of q₁ q₂ m s := by
    intro q₁ q₂ m
    by_cases hcond : (q₁ : ℝ) < (q₂ : ℝ) ∧ rm m < (q₁ : ℝ)
    · rcases hcond with ⟨hq12, hrm⟩
      have hr_pos : 0 < rm m := by positivity
      obtain ⟨hθ_cd, hθ_cs, hθ_bdd, hθ_tsupp, hθ_eq, hθ_deriv, _⟩ :=
        smoothStepBump_props hq12 hr_pos
      let θ := θ_of q₁ q₂ m
      let Icomp : Set ℝ := Set.Icc ((q₁ : ℝ) - rm m) ((q₂ : ℝ) + rm m)
      have hIcomp_sub : Icomp ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le (by linarith) ht.1
      have hθ_tsupp_Ioi : tsupport θ ⊆ Set.Ioi 0 := hθ_tsupp.trans hIcomp_sub
      obtain ⟨Mη, hMη_nn, hMη⟩ := bump_bound_normed (ηm m)
      have hdθ_bdd : ∀ t : ℝ, |deriv θ t| ≤ 2 * Mη := fun t ↦ by
        rw [hθ_deriv t]
        have h1 : |(ηm m).normed volume (t - q₁)| ≤ Mη := by simpa [Real.norm_eq_abs] using hMη _
        have h2 : |(ηm m).normed volume (t - q₂)| ≤ Mη := by simpa [Real.norm_eq_abs] using hMη _
        calc |(ηm m).normed volume (t - q₁) - (ηm m).normed volume (t - q₂)|
            ≤ |(ηm m).normed volume (t - q₁)| + |(ηm m).normed volume (t - q₂)| := abs_sub _ _
          _ ≤ Mη + Mη := add_le_add h1 h2
          _ = 2 * Mη := by ring
      have hdθ_out : ∀ t ∉ Icomp, deriv θ t = 0 := fun t ht ↦ by
        rw [hθ_deriv t]
        simp only [Icomp, Set.mem_Icc, not_and_or, not_le] at ht
        have h0 : ∀ c : ℝ, rm m ≤ |t - c| → (ηm m).normed volume (t - c) = 0 := fun c hc ↦ by
          rw [ContDiffBump.normed_def,
            (ηm m).zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hc),
            zero_div]
        rcases ht with hlt | hgt
        · rw [h0 q₁ (by rw [abs_of_neg (by linarith)]; linarith),
            h0 q₂ (by rw [abs_of_neg (by linarith)]; linarith), sub_self]
        · rw [h0 q₁ (by rw [abs_of_pos (by linarith)]; linarith),
            h0 q₂ (by rw [abs_of_pos (by linarith)]; linarith), sub_self]
      have hθ_out : ∀ t ∉ Icomp, θ t = 0 := fun t ht ↦ by
        by_contra hne
        exact ht (hθ_tsupp (subset_tsupport θ hne))
      let H : ℝ × (E × E) → ℝ := fun q ↦
        U q.1 (q.2.1 + q.1 • q.2.2) q.2.2 * deriv θ q.1 +
          R q.1 (q.2.1 + q.1 • q.2.2) q.2.2 * θ q.1
      have hH_meas : Measurable H := by
        have hUe : Measurable (fun q : ℝ × (E × E) ↦ U q.1 (q.2.1 + q.1 • q.2.2) q.2.2) :=
          hU_meas.comp e.measurable
        have hRe : Measurable (fun q : ℝ × (E × E) ↦ R q.1 (q.2.1 + q.1 • q.2.2) q.2.2) :=
          hR_meas.comp e.measurable
        have hdθ_m : Measurable (deriv θ) :=
          ((hθ_cd.continuous_deriv (by simp)).measurable)
        exact (hUe.mul (hdθ_m.comp measurable_fst)).add
          (hRe.mul (hθ_cd.continuous.measurable.comp measurable_fst))
      have hH_int_ball : ∀ K : Set (E × E), IsCompact K →
          IntegrableOn H (Set.univ ×ˢ K) volume := by
        intro K hK
        have hK_img : IsCompact (e '' (Icomp ×ˢ K)) :=
          (isCompact_Icc.prod hK).image (continuous_galileanSpacetimeEquiv d)
        have hK_sub : e '' (Icomp ×ˢ K) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
          rintro _ ⟨q, ⟨hqI, _⟩, rfl⟩; exact ⟨hIcomp_sub hqI, trivial⟩
        have hpre : e ⁻¹' (e '' (Icomp ×ˢ K)) = Icomp ×ˢ K := e.injective.preimage_image _
        have hmp_res : MeasurePreserving e (volume.restrict (Icomp ×ˢ K))
            (volume.restrict (e '' (Icomp ×ˢ K))) := by
          have h0 := he_mp.restrict_preimage_emb e.measurableEmbedding (e '' (Icomp ×ˢ K))
          rwa [hpre] at h0
        have hUe_int : IntegrableOn (fun q : ℝ × (E × E) ↦ U q.1 (q.2.1 + q.1 • q.2.2) q.2.2)
            (Icomp ×ˢ K) volume :=
          (hmp_res.integrable_comp_emb e.measurableEmbedding).mpr
            (hU_loc.integrableOn_compact_subset hK_sub hK_img)
        have hRe_int : IntegrableOn (fun q : ℝ × (E × E) ↦ R q.1 (q.2.1 + q.1 • q.2.2) q.2.2)
            (Icomp ×ˢ K) volume :=
          (hmp_res.integrable_comp_emb e.measurableEmbedding).mpr
            (hR_loc.integrableOn_compact_subset hK_sub hK_img)
        have hH_IK : IntegrableOn H (Icomp ×ˢ K) volume := by
          have h1 := ((hUe_int.norm.const_mul (2 * Mη)).mono'
            ((hU_meas.comp e.measurable).mul
              ((hθ_cd.continuous_deriv (by simp)).measurable.comp
                measurable_fst)).aestronglyMeasurable
            (Eventually.of_forall fun q ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply, e, galileanSpacetimeEquiv_apply]
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm (2 * Mη)]
              exact mul_le_mul_of_nonneg_left (hdθ_bdd q.1) (abs_nonneg _)))
          have h2 := (hRe_int.norm.mono'
            ((hR_meas.comp e.measurable).mul
              (hθ_cd.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
            (Eventually.of_forall fun q ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply, e, galileanSpacetimeEquiv_apply]
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_bdd q.1).1]
              exact mul_le_of_le_one_right (abs_nonneg _) (hθ_bdd q.1).2))
          exact h1.add h2
        rw [← integrable_indicator_iff (MeasurableSet.univ.prod hK.measurableSet)]
        have heq_ind : (Set.univ ×ˢ K).indicator H = (Icomp ×ˢ K).indicator H := funext fun q ↦ by
          by_cases hqK : q.2 ∈ K
          · by_cases hqI : q.1 ∈ Icomp
            · simp [hqI, hqK]
            · have hHq : H q = 0 := by simp [H, hdθ_out q.1 hqI, hθ_out q.1 hqI]
              simp [hqI, hqK, hHq]
          · simp [hqK]
        rw [heq_ind, integrable_indicator_iff (measurableSet_Icc.prod hK.measurableSet)]
        exact hH_IK
      let G : E × E → ℝ := fun p ↦ ∫ t : ℝ, H (t, p)
      have hG_loc : LocallyIntegrable G volume := by
        intro p
        have hball := hH_int_ball (Metric.closedBall p 1) (isCompact_closedBall p 1)
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
          Measure.restrict_univ] at hball
        exact ⟨Metric.closedBall p 1, Metric.closedBall_mem_nhds p zero_lt_one,
          hball.integral_prod_right⟩
      have hG_nn : 0 ≤ᵐ[volume] G := by
        rw [Measure.volume_eq_prod] at hG_loc ⊢
        refine ae_nonneg_of_integral_contDiff_smul_nonneg hG_loc fun ψ hψ_cd hψ_cs hψ_nn ↦ ?_
        rw [← Measure.volume_eq_prod]
        obtain ⟨hφ_cd, hφ_cs, hφ_tsupp, hφ_tr⟩ :=
          transport_test_chain_rule hθ_cd hθ_cs hψ_cd hψ_cs
        let φ : ℝ × (E × E) → ℝ := fun q ↦ θ q.1 * ψ (q.2.1 - q.1 • q.2.2, q.2.2)
        have hφ_nn : ∀ q, 0 ≤ φ q := fun q ↦ mul_nonneg (hθ_bdd q.1).1 (hψ_nn _)
        have h0 := hdist φ hφ_cd hφ_cs (hφ_tsupp hθ_tsupp_Ioi) hφ_nn
        have hrew : (∫ q : ℝ × (E × E), (U q.1 q.2.1 q.2.2 *
            (deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) +
            R q.1 q.2.1 q.2.2 * φ q)) = ∫ p : E × E, ψ p * G p := by
          rw [← he_mp.integral_comp e.measurableEmbedding]
          have hcomp_eq : (fun q : ℝ × (E × E) ↦ U (e q).1 (e q).2.1 (e q).2.2 *
              (deriv (fun s ↦ φ (s, (e q).2)) (e q).1 +
                fderiv ℝ (fun z ↦ φ ((e q).1, (z, (e q).2.2))) (e q).2.1 (e q).2.2) +
              R (e q).1 (e q).2.1 (e q).2.2 * φ (e q)) =
              fun q ↦ ψ q.2 * H q := funext fun q ↦ by
            have h1 := hφ_tr q.1 (q.2.1 + q.1 • q.2.2) q.2.2
            simp only [e, galileanSpacetimeEquiv_apply, add_sub_cancel_right] at h1 ⊢
            dsimp only [φ, H]
            rw [h1, add_sub_cancel_right]; ring
          rw [hcomp_eq]
          obtain ⟨Mψ, hMψ⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
          have hjoint : Integrable (fun q : ℝ × (E × E) ↦ ψ q.2 * H q) volume := by
            have hK := hH_int_ball (tsupport ψ) hψ_cs
            rw [← integrable_indicator_iff
              (MeasurableSet.univ.prod (isClosed_tsupport ψ).measurableSet)] at hK
            refine (hK.norm.const_mul (max Mψ 0)).mono'
              ((hψ_cd.continuous.measurable.comp measurable_snd).mul hH_meas).aestronglyMeasurable
              (Eventually.of_forall fun q ↦ ?_)
            by_cases hq : q.2 ∈ tsupport ψ
            · have hqU : q ∈ (Set.univ : Set ℝ) ×ˢ tsupport ψ := ⟨trivial, hq⟩
              rw [indicator_of_mem hqU, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              have hq_le : |ψ q.2| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ q.2
              exact mul_le_mul_of_nonneg_right (hq_le.trans (le_max_left _ _)) (abs_nonneg _)
            · have hψ0 : ψ q.2 = 0 := image_eq_zero_of_notMem_tsupport hq
              rw [hψ0, zero_mul, norm_zero]
              exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
          rw [Measure.volume_eq_prod, integral_prod_symm _ hjoint]
          exact integral_congr_ae (Eventually.of_forall fun p ↦ integral_const_mul (ψ p) _)
        rwa [hrew] at h0
      filter_upwards [hG_nn, ae_locallyIntegrableOn_char_Ioi hU_loc,
        ae_locallyIntegrableOn_char_Ioi hR_loc] with p hp hUp hRp _ _
      have hU_Icomp : IntegrableOn (fun s ↦ U s (p.1 + s • p.2) p.2) Icomp volume :=
        hUp.integrableOn_compact_subset hIcomp_sub isCompact_Icc
      have hR_Icomp : IntegrableOn (fun s ↦ R s (p.1 + s • p.2) p.2) Icomp volume :=
        hRp.integrableOn_compact_subset hIcomp_sub isCompact_Icc
      have hG_Ioi : G p = ∫ s in Set.Ioi (0 : ℝ), H (s, p) := by
        dsimp only [G]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_).symm
        have hsI : s ∉ Icomp := fun h ↦ hs (hIcomp_sub h)
        simp [H, hdθ_out s hsI, hθ_out s hsI]
      have h1_int : IntegrableOn (fun s ↦ (ηm m).normed volume ((q₁ : ℝ) - s) *
          U s (p.1 + s • p.2) p.2) (Set.Ioi 0) volume := by
        have hsupp : ∀ s ∈ Set.Ioi (0 : ℝ), s ∉ Icomp →
            (ηm m).normed volume ((q₁ : ℝ) - s) * U s (p.1 + s • p.2) p.2 = 0 := fun s _ hs ↦ by
          simp only [Icomp, Set.mem_Icc, not_and_or, not_le] at hs
          have hge : rm m ≤ |(q₁ : ℝ) - s| := by
            rcases hs with hlt | hgt
            · rw [abs_of_pos (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
          rw [ContDiffBump.normed_def,
            (ηm m).zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hge),
            zero_div, zero_mul]
        rw [← integrable_indicator_iff measurableSet_Ioi]
        have heq : (Set.Ioi 0).indicator (fun s ↦ (ηm m).normed volume ((q₁ : ℝ) - s) *
            U s (p.1 + s • p.2) p.2) = Icomp.indicator (fun s ↦ (ηm m).normed volume
            ((q₁ : ℝ) - s) * U s (p.1 + s • p.2) p.2) := funext fun s ↦ by
          by_cases hsI : s ∈ Icomp
          · simp [hsI, hIcomp_sub hsI]
          · by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
            · simp [hsI, hs0, hsupp s hs0 hsI]
            · simp [hsI, hs0]
        rw [heq, integrable_indicator_iff measurableSet_Icc]
        exact (hU_Icomp.norm.const_mul Mη).mono'
          ((((ηm m).contDiff_normed (n := 0)).continuous.measurable.comp
            (measurable_const.sub measurable_id)).mul
            (hU_meas.comp ((measurable_id.prodMk
              ((measurable_const.add (measurable_id.smul measurable_const)).prodMk
                measurable_const))))).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hMη _) (abs_nonneg _))
      have h2_int : IntegrableOn (fun s ↦ (ηm m).normed volume ((q₂ : ℝ) - s) *
          U s (p.1 + s • p.2) p.2) (Set.Ioi 0) volume := by
        have hsupp : ∀ s ∈ Set.Ioi (0 : ℝ), s ∉ Icomp →
            (ηm m).normed volume ((q₂ : ℝ) - s) * U s (p.1 + s • p.2) p.2 = 0 := fun s _ hs ↦ by
          simp only [Icomp, Set.mem_Icc, not_and_or, not_le] at hs
          have hge : rm m ≤ |(q₂ : ℝ) - s| := by
            rcases hs with hlt | hgt
            · rw [abs_of_pos (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
          rw [ContDiffBump.normed_def,
            (ηm m).zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hge),
            zero_div, zero_mul]
        rw [← integrable_indicator_iff measurableSet_Ioi]
        have heq : (Set.Ioi 0).indicator (fun s ↦ (ηm m).normed volume ((q₂ : ℝ) - s) *
            U s (p.1 + s • p.2) p.2) = Icomp.indicator (fun s ↦ (ηm m).normed volume
            ((q₂ : ℝ) - s) * U s (p.1 + s • p.2) p.2) := funext fun s ↦ by
          by_cases hsI : s ∈ Icomp
          · simp [hsI, hIcomp_sub hsI]
          · by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
            · simp [hsI, hs0, hsupp s hs0 hsI]
            · simp [hsI, hs0]
        rw [heq, integrable_indicator_iff measurableSet_Icc]
        exact (hU_Icomp.norm.const_mul Mη).mono'
          ((((ηm m).contDiff_normed (n := 0)).continuous.measurable.comp
            (measurable_const.sub measurable_id)).mul
            (hU_meas.comp ((measurable_id.prodMk
              ((measurable_const.add (measurable_id.smul measurable_const)).prodMk
                measurable_const))))).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hMη _) (abs_nonneg _))
      have h3_int : IntegrableOn (fun s ↦ R s (p.1 + s • p.2) p.2 * θ s) (Set.Ioi 0) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        have heq : (Set.Ioi 0).indicator (fun s ↦ R s (p.1 + s • p.2) p.2 * θ s) =
            Icomp.indicator (fun s ↦ R s (p.1 + s • p.2) p.2 * θ s) := funext fun s ↦ by
          by_cases hsI : s ∈ Icomp
          · simp [hsI, hIcomp_sub hsI]
          · by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
            · simp [hsI, hs0, hθ_out s hsI]
            · simp [hsI, hs0]
        rw [heq, integrable_indicator_iff measurableSet_Icc]
        exact hR_Icomp.norm.mono'
          ((hR_meas.comp ((measurable_id.prodMk
            ((measurable_const.add (measurable_id.smul measurable_const)).prodMk
              measurable_const)))).mul hθ_cd.continuous.measurable).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_bdd s).1]
            exact mul_le_of_le_one_right (abs_nonneg _) (hθ_bdd s).2)
      have hsplit : (∫ s in Set.Ioi (0 : ℝ), H (s, p)) =
          (∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume ((q₁ : ℝ) - s) * U s (p.1 + s • p.2) p.2) -
          (∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume ((q₂ : ℝ) - s) * U s (p.1 + s • p.2) p.2) +
          (∫ s in Set.Ioi (0 : ℝ), R s (p.1 + s • p.2) p.2 * θ s) := by
        have hpt : ∀ s : ℝ, H (s, p) =
            ((ηm m).normed volume ((q₁ : ℝ) - s) * U s (p.1 + s • p.2) p.2 -
             (ηm m).normed volume ((q₂ : ℝ) - s) * U s (p.1 + s • p.2) p.2) +
            R s (p.1 + s • p.2) p.2 * θ s := fun s ↦ by
          dsimp only [H]
          rw [hθ_deriv s]
          have hn1 : (ηm m).normed volume (s - q₁) = (ηm m).normed volume ((q₁ : ℝ) - s) := by
            rw [← (ηm m).normed_neg ((q₁ : ℝ) - s), neg_sub]
          have hn2 : (ηm m).normed volume (s - q₂) = (ηm m).normed volume ((q₂ : ℝ) - s) := by
            rw [← (ηm m).normed_neg ((q₂ : ℝ) - s), neg_sub]
          rw [hn1, hn2]; ring
        simp_rw [hpt]
        have h12 : IntegrableOn (fun s ↦
            (ηm m).normed volume ((q₁ : ℝ) - s) * U s (p.1 + s • p.2) p.2 -
            (ηm m).normed volume ((q₂ : ℝ) - s) * U s (p.1 + s • p.2) p.2)
            (Set.Ioi 0) volume := h1_int.sub h2_int
        rw [integral_add h12 h3_int, integral_sub h1_int h2_int]
      have hp' : 0 ≤ G p := hp
      rw [hG_Ioi, hsplit] at hp'
      linarith
    · refine Eventually.of_forall fun p h12 hrm ↦ False.elim (hcond ⟨h12, hrm⟩)
  have hrat_all : ∀ᵐ p : E × E ∂volume, ∀ (q₁ q₂ : ℚ) (m : ℕ),
      (q₁ : ℝ) < (q₂ : ℝ) → rm m < (q₁ : ℝ) →
        (∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume ((q₂ : ℝ) - s) *
            U s (p.1 + s • p.2) p.2) -
          (∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume ((q₁ : ℝ) - s) *
            U s (p.1 + s • p.2) p.2) ≤
          ∫ s in Set.Ioi (0 : ℝ), R s (p.1 + s • p.2) p.2 * θ_of q₁ q₂ m s := by
    rw [ae_all_iff]; intro q₁; rw [ae_all_iff]; intro q₂; rw [ae_all_iff]; intro m
    exact hrat_ae q₁ q₂ m
  filter_upwards [ae_locallyIntegrableOn_char_Ioi hU_loc,
    ae_locallyIntegrableOn_char_Ioi hR_loc, hrat_all] with p hUp hRp hrat
  refine ⟨hUp, hRp, ?_⟩
  let u : ℝ → ℝ := fun t ↦ U t (p.1 + t • p.2) p.2
  let r : ℝ → ℝ := fun t ↦ R t (p.1 + t • p.2) p.2
  have hu_meas : Measurable u :=
    hU_meas.comp (measurable_id.prodMk
      ((measurable_const.add (measurable_id.smul measurable_const)).prodMk measurable_const))
  have hr_meas : Measurable r :=
    hR_meas.comp (measurable_id.prodMk
      ((measurable_const.add (measurable_id.smul measurable_const)).prodMk measurable_const))
  obtain ⟨ns, hns_mono, hns_ae⟩ := exists_subseq_mollifier_ae_Ioi hu_meas hUp
  let F_u : ℕ → ℝ → ℝ := fun m t ↦ ∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume (t - s) * u s
  let N : Set ℝ := {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ ¬ Tendsto (fun j ↦ F_u (ns j) t) atTop (𝓝 (u t))}
  have hN_null : volume N = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hns_ae
    refine measure_mono_null ?_ hns_ae
    intro t ht h
    exact ht.2 (h ht.1)
  refine ⟨N, hN_null, fun t₁ ht₁ t₂ ht₂ ht₁N ht₂N hle ↦ ?_⟩
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  have ht₁_lim : Tendsto (fun j ↦ F_u (ns j) t₁) atTop (𝓝 (u t₁)) := by
    by_contra hc; exact ht₁N ⟨ht₁, hc⟩
  have ht₂_lim : Tendsto (fun j ↦ F_u (ns j) t₂) atTop (𝓝 (u t₂)) := by
    by_contra hc; exact ht₂N ⟨ht₂, hc⟩
  have hreal_m : ∀ m : ℕ, rm m < min (t₁ / 2) 1 →
      F_u m t₂ - F_u m t₁ ≤ ∫ s in Set.Ioi (0 : ℝ), r s * θ_of t₁ t₂ m s := fun m hm ↦ by
    have hm1 : rm m < t₁ / 2 := lt_of_lt_of_le hm (min_le_left _ _)
    have hm2 : rm m < 1 := lt_of_lt_of_le hm (min_le_right _ _)
    let δ : ℕ → ℝ := fun k ↦ min ((t₂ - t₁) / 3) (1 / ((k : ℝ) + 2))
    have hδ_pos : ∀ k, 0 < δ k := fun k ↦ lt_min (by linarith) (by positivity)
    have hq1_ex : ∀ k : ℕ, ∃ q : ℚ, t₁ < (q : ℝ) ∧ (q : ℝ) < t₁ + δ k := fun k ↦
      exists_rat_btwn (by linarith [hδ_pos k])
    have hq2_ex : ∀ k : ℕ, ∃ q : ℚ, t₂ - δ k < (q : ℝ) ∧ (q : ℝ) < t₂ := fun k ↦
      exists_rat_btwn (by linarith [hδ_pos k])
    let q₁ : ℕ → ℚ := fun k ↦ Classical.choose (hq1_ex k)
    let q₂ : ℕ → ℚ := fun k ↦ Classical.choose (hq2_ex k)
    have hq1_lim : Tendsto (fun k ↦ (q₁ k : ℝ)) atTop (𝓝 t₁) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [add_zero] using (tendsto_const_nhds (x := t₁)).add h0)
        (Eventually.of_forall fun k ↦ (Classical.choose_spec (hq1_ex k)).1.le)
        (Eventually.of_forall fun k ↦ by
          have h1 := (Classical.choose_spec (hq1_ex k)).2
          have h2 : δ k ≤ 1 / ((k : ℝ) + 2) := min_le_right _ _
          linarith)
    have hq2_lim : Tendsto (fun k ↦ (q₂ k : ℝ)) atTop (𝓝 t₂) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [sub_zero] using (tendsto_const_nhds (x := t₂)).sub h0)
        tendsto_const_nhds
        (Eventually.of_forall fun k ↦ by
          have h1 := (Classical.choose_spec (hq2_ex k)).1
          have h2 : δ k ≤ 1 / ((k : ℝ) + 2) := min_le_right _ _
          linarith)
        (Eventually.of_forall fun k ↦ (Classical.choose_spec (hq2_ex k)).2.le)
    let Jfix : Set ℝ := Set.Icc (t₁ / 2) (t₂ + 1)
    have hJfix_sub : Jfix ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le (by linarith [ht₁.out]) hs.1
    have huJ : IntegrableOn u Jfix volume := hUp.integrableOn_compact_subset hJfix_sub isCompact_Icc
    have hrJ : IntegrableOn r Jfix volume := hRp.integrableOn_compact_subset hJfix_sub isCompact_Icc
    obtain ⟨Mη, hMη_nn, hMη⟩ := bump_bound_normed (ηm m)
    have hη_cont : Continuous ((ηm m).normed volume) := ((ηm m).contDiff_normed (n := 0)).continuous
    have hFu_cont : ∀ {t : ℝ} {seq : ℕ → ℝ}, t ∈ Set.Icc t₁ t₂ →
        (∀ k, seq k ∈ Set.Icc t₁ t₂) → Tendsto seq atTop (𝓝 t) →
        Tendsto (fun k ↦ F_u m (seq k)) atTop (𝓝 (F_u m t)) := fun {t seq} ht hseq hlim ↦ by
      refine tendsto_integral_of_dominated_convergence
        (bound := fun s ↦ Mη * Jfix.indicator (fun x ↦ |u x|) s) ?_ ?_ ?_ ?_
      · exact fun k ↦ ((hη_cont.measurable.comp
          (measurable_const.sub measurable_id)).mul hu_meas).aestronglyMeasurable
      · exact ((IntegrableOn.integrable_indicator huJ.abs measurableSet_Icc).const_mul
          Mη).integrableOn
      · exact fun k ↦ Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hs : s ∈ Jfix
          · rw [indicator_of_mem hs]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hMη _) (abs_nonneg _)
          · rw [indicator_of_notMem hs, mul_zero]
            simp only [Jfix, Set.mem_Icc, not_and_or, not_le] at hs
            have hge : rm m ≤ |seq k - s| := by
              rcases hs with hlt' | hgt'
              · rw [abs_of_pos (by linarith [(hseq k).1, ht₁.out])]; linarith [(hseq k).1, hm1]
              · rw [abs_of_neg (by linarith [(hseq k).2])]; linarith [(hseq k).2, hm2]
            have h0 : (ηm m).normed volume (seq k - s) = 0 := by
              rw [ContDiffBump.normed_def,
                (ηm m).zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hge),
                zero_div]
            rw [h0, abs_zero, zero_mul]
      · exact Eventually.of_forall fun s ↦
          ((hη_cont.tendsto (t - s)).comp
            (hlim.sub tendsto_const_nhds)).mul_const (u s)
    have hq2_mem : ∀ k, (q₂ k : ℝ) ∈ Set.Icc t₁ t₂ := fun k ↦ by
      have h1 := (Classical.choose_spec (hq2_ex k)).1
      have h2 := (Classical.choose_spec (hq2_ex k)).2
      have h3 : δ k ≤ (t₂ - t₁) / 3 := min_le_left _ _
      exact ⟨by linarith, h2.le⟩
    have hq1_mem : ∀ k, (q₁ k : ℝ) ∈ Set.Icc t₁ t₂ := fun k ↦ by
      have h1 := (Classical.choose_spec (hq1_ex k)).1
      have h2 := (Classical.choose_spec (hq1_ex k)).2
      have h3 : δ k ≤ (t₂ - t₁) / 3 := min_le_left _ _
      exact ⟨h1.le, by linarith⟩
    have hlim_lhs : Tendsto (fun k ↦ F_u m (q₂ k) - F_u m (q₁ k)) atTop
        (𝓝 (F_u m t₂ - F_u m t₁)) :=
      (hFu_cont ⟨hlt.le, le_rfl⟩ hq2_mem hq2_lim).sub
        (hFu_cont ⟨le_rfl, hlt.le⟩ hq1_mem hq1_lim)
    have hlim_rhs : Tendsto (fun k ↦ ∫ s in Set.Ioi (0 : ℝ), r s * θ_of (q₁ k) (q₂ k) m s)
        atTop (𝓝 (∫ s in Set.Ioi (0 : ℝ), r s * θ_of t₁ t₂ m s)) := by
      have hq12_k : ∀ k : ℕ, (q₁ k : ℝ) < (q₂ k : ℝ) := fun k ↦ by
        have h1 := (Classical.choose_spec (hq1_ex k)).2
        have h2 := (Classical.choose_spec (hq2_ex k)).1
        have h3 : δ k ≤ (t₂ - t₁) / 3 := min_le_left _ _
        linarith
      refine tendsto_integral_of_dominated_convergence
        (bound := fun s ↦ Jfix.indicator (fun x ↦ |r x|) s) ?_ ?_ ?_ ?_
      · intro k
        have hcd := (smoothStepBump_props (hq12_k k) (by positivity : 0 < rm m)).1
        exact (hr_meas.mul hcd.continuous.measurable).aestronglyMeasurable
      · exact (IntegrableOn.integrable_indicator hrJ.abs measurableSet_Icc).integrableOn
      · intro k
        obtain ⟨_, _, hbdd_k, htsupp_k, _, _, _⟩ :=
          smoothStepBump_props (hq12_k k) (by positivity : 0 < rm m)
        refine Eventually.of_forall fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbdd_k s).1]
        by_cases hs : s ∈ Jfix
        · rw [indicator_of_mem hs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hbdd_k s).2
        · rw [indicator_of_notMem hs]
          have hs_out : s ∉ tsupport (θ_of (q₁ k) (q₂ k) m) := fun hmem ↦ by
            have hI := htsupp_k hmem
            have h1 := (Classical.choose_spec (hq1_ex k)).1
            have h2 := (Classical.choose_spec (hq2_ex k)).2
            exact hs ⟨by linarith [hI.1, h1, hm1], by linarith [hI.2, h2, hm2]⟩
          have h0 : θ_of (q₁ k) (q₂ k) m s = 0 := image_eq_zero_of_notMem_tsupport hs_out
          dsimp only [θ_of] at h0
          rw [h0, mul_zero]
      · refine Eventually.of_forall fun s ↦ ?_
        have hθ_t := (smoothStepBump_props hlt (by positivity : 0 < rm m)).2.2.2.2.1 s
        have hθ_k : ∀ k, θ_of (q₁ k) (q₂ k) m s =
            (∫ w in (0 : ℝ)..(s - q₁ k), (ηm m).normed volume w) -
            (∫ w in (0 : ℝ)..(s - q₂ k), (ηm m).normed volume w) := fun k ↦ by
          have hk := (smoothStepBump_props (hq12_k k) (by positivity : 0 < rm m)).2.2.2.2.1 s
          dsimp only [θ_of]
          rw [hk]
          have hsub := intervalIntegral.integral_comp_sub_left ((ηm m).normed volume) s
            (a := (q₁ k : ℝ)) (b := (q₂ k : ℝ))
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (a := (0 : ℝ)) (b := s - q₂ k) (c := s - q₁ k)
            (hη_cont.intervalIntegrable (μ := volume) _ _)
            (hη_cont.intervalIntegrable (μ := volume) _ _)
          linarith
        have hθ_t' : θ_of t₁ t₂ m s =
            (∫ w in (0 : ℝ)..(s - t₁), (ηm m).normed volume w) -
            (∫ w in (0 : ℝ)..(s - t₂), (ηm m).normed volume w) := by
          dsimp only [θ_of]
          rw [hθ_t]
          have hsub := intervalIntegral.integral_comp_sub_left ((ηm m).normed volume) s
            (a := t₁) (b := t₂)
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (a := (0 : ℝ)) (b := s - t₂) (c := s - t₁)
            (hη_cont.intervalIntegrable (μ := volume) _ _)
            (hη_cont.intervalIntegrable (μ := volume) _ _)
          linarith
        have hprim_cont : Continuous (fun z : ℝ ↦ ∫ w in (0 : ℝ)..z, (ηm m).normed volume w) :=
          intervalIntegral.continuous_primitive
            (fun a b ↦ hη_cont.intervalIntegrable (μ := volume) a b) 0
        simp_rw [hθ_k, hθ_t']
        exact tendsto_const_nhds.mul
          (((hprim_cont.tendsto (s - t₁)).comp (tendsto_const_nhds.sub hq1_lim)).sub
           ((hprim_cont.tendsto (s - t₂)).comp (tendsto_const_nhds.sub hq2_lim)))
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun k ↦ ?_)
    have h1 := (Classical.choose_spec (hq1_ex k)).1
    have h2 := (Classical.choose_spec (hq2_ex k)).1
    have h1' := (Classical.choose_spec (hq1_ex k)).2
    have h3 : δ k ≤ (t₂ - t₁) / 3 := min_le_left _ _
    exact hrat (q₁ k) (q₂ k) m (by linarith) (by linarith [ht₁.out])
  have hrm0 : Tendsto rm atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hrm_lim : Tendsto (fun j ↦ rm (ns j)) atTop (𝓝 0) :=
    hrm0.comp hns_mono.tendsto_atTop
  have hev_le : ∀ᶠ j in atTop,
      F_u (ns j) t₂ - F_u (ns j) t₁ ≤ ∫ s in Set.Ioi (0 : ℝ), r s * θ_of t₁ t₂ (ns j) s :=
    (hrm_lim.eventually (gt_mem_nhds (lt_min (half_pos ht₁.out) zero_lt_one))).mono
      fun j hj ↦ hreal_m (ns j) hj
  have hrhs_lim : Tendsto (fun j ↦ ∫ s in Set.Ioi (0 : ℝ), r s * θ_of t₁ t₂ (ns j) s) atTop
      (𝓝 (∫ s in t₁..t₂, r s)) := by
    let Jfix : Set ℝ := Set.Icc (t₁ / 2) (t₂ + 1)
    have hJfix_sub : Jfix ⊆ Set.Ioi 0 := fun s hs ↦ lt_of_lt_of_le (by linarith [ht₁.out]) hs.1
    have hrJ : IntegrableOn r Jfix volume := hRp.integrableOn_compact_subset hJfix_sub isCompact_Icc
    rw [intervalIntegral.integral_of_le hlt.le,
      show (∫ s in Set.Ioc t₁ t₂, r s) =
        ∫ s in Set.Ioi (0 : ℝ), r s * (Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) s by
        have h1 : (∫ s in Set.Ioi (0 : ℝ), r s * (Set.Ioc t₁ t₂).indicator (fun _ ↦ (1 : ℝ)) s) =
            ∫ s in Set.Ioi (0 : ℝ), (Set.Ioc t₁ t₂).indicator r s :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
            by_cases hs : s ∈ Set.Ioc t₁ t₂ <;> simp [hs]
        rw [h1, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (fun s (hs : s ∈ Set.Ioc t₁ t₂) ↦ lt_trans ht₁.out hs.1)]]
    have htail := hrm_lim.eventually (gt_mem_nhds (lt_min (half_pos ht₁.out) zero_lt_one))
    obtain ⟨J0, hJ0⟩ := eventually_atTop.mp htail
    rw [← tendsto_add_atTop_iff_nat J0]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun s ↦ Jfix.indicator (fun x ↦ |r x|) s) ?_ ?_ ?_ ?_
    · intro j
      have hcd := (smoothStepBump_props hlt (by positivity : 0 < rm (ns (j + J0)))).1
      exact (hr_meas.mul hcd.continuous.measurable).aestronglyMeasurable
    · exact (IntegrableOn.integrable_indicator hrJ.abs measurableSet_Icc).integrableOn
    · intro j
      have hj := hJ0 (j + J0) (Nat.le_add_left J0 j)
      have hm1 : rm (ns (j + J0)) < t₁ / 2 := lt_of_lt_of_le hj (min_le_left _ _)
      have hm2 : rm (ns (j + J0)) < 1 := lt_of_lt_of_le hj (min_le_right _ _)
      obtain ⟨_, _, hbdd, htsupp, _, _, _⟩ :=
        smoothStepBump_props hlt (by positivity : 0 < rm (ns (j + J0)))
      refine Eventually.of_forall fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbdd s).1]
      by_cases hs : s ∈ Jfix
      · rw [indicator_of_mem hs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hbdd s).2
      · rw [indicator_of_notMem hs]
        have hs_out : s ∉ tsupport (θ_of t₁ t₂ (ns (j + J0))) := fun hmem ↦ by
          have hI := htsupp hmem
          exact hs ⟨by linarith [hI.1, hm1], by linarith [hI.2, hm2]⟩
        have h0 : θ_of t₁ t₂ (ns (j + J0)) s = 0 := image_eq_zero_of_notMem_tsupport hs_out
        dsimp only [θ_of] at h0
        rw [h0, mul_zero]
    · have hae_ne : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), s ≠ t₁ ∧ s ≠ t₂ := by
        have hnull : volume ({t₁, t₂} : Set ℝ) = 0 :=
          Set.Finite.measure_zero (Set.toFinite _) volume
        exact ae_restrict_of_ae (by
          rw [ae_iff]; exact measure_mono_null (fun s hs ↦ by
            change ¬(s ≠ t₁ ∧ s ≠ t₂) at hs
            rw [not_and_or, not_ne_iff, not_ne_iff] at hs
            rcases hs with rfl | rfl <;> simp) hnull)
      refine hae_ne.mono fun s ⟨hs1, hs2⟩ ↦ ?_
      have hrm_shift : Tendsto (fun j ↦ rm (ns (j + J0))) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat J0).mpr hrm_lim
      by_cases hmid : t₁ < s ∧ s < t₂
      · rw [indicator_of_mem (show s ∈ Set.Ioc t₁ t₂ from ⟨hmid.1, hmid.2.le⟩), mul_one]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hrm_shift.eventually
          (gt_mem_nhds (lt_min (sub_pos.mpr hmid.1) (sub_pos.mpr hmid.2)))] with j hj
        have h1 := (smoothStepBump_props hlt (by positivity : 0 < rm (ns (j + J0)))).2.2.2.2.2.2 s
          (by linarith [lt_of_lt_of_le hj (min_le_left _ _)])
          (by linarith [lt_of_lt_of_le hj (min_le_right _ _)])
        dsimp only [θ_of]
        rw [h1, mul_one]
      · have hs_not : s ∉ Set.Ioc t₁ t₂ := fun h ↦ hmid ⟨h.1, lt_of_le_of_ne h.2 hs2⟩
        rw [indicator_of_notMem hs_not, mul_zero]
        have hout : s < t₁ ∨ t₂ < s := by
          rcases lt_or_gt_of_ne hs1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun h2 ↦ hmid ⟨h1, h2⟩) hs2.symm)
        refine tendsto_const_nhds.congr' ?_
        rcases hout with hlt1 | hgt2
        · filter_upwards [hrm_shift.eventually (gt_mem_nhds (sub_pos.mpr hlt1))] with j hj
          have htsupp := (smoothStepBump_props hlt (by positivity : 0 < rm (ns (j + J0)))).2.2.2.1
          have h0 : θ_of t₁ t₂ (ns (j + J0)) s = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(htsupp hm).1]
          rw [h0, mul_zero]
        · filter_upwards [hrm_shift.eventually (gt_mem_nhds (sub_pos.mpr hgt2))] with j hj
          have htsupp := (smoothStepBump_props hlt (by positivity : 0 < rm (ns (j + J0)))).2.2.2.1
          have h0 : θ_of t₁ t₂ (ns (j + J0)) s = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(htsupp hm).2]
          rw [h0, mul_zero]
  exact le_of_tendsto_of_tendsto (ht₂_lim.sub ht₁_lim) hrhs_lim hev_le

/-- **Initial-Trace Transport Inequality along Characteristics**: if
$u_0 \in L^1_{\mathrm{loc}}(\mathbb{R}^{2d})$ and measurable
$U, R \in L^1_{\mathrm{loc}}([0, \infty) \times \mathbb{R}^{2d})$ satisfy
$(\partial_t + v \cdot \nabla_x) U \le R$ in the distributional sense on $[0, \infty)$ with
initial trace $u_0$, then for a.e. $(y, v) \in \mathbb{R}^{2d}$, the pullbacks
$t \mapsto U(t, y + t v, v)$ and $t \mapsto R(t, y + t v, v)$ are locally integrable on
$[0, \infty)$ and for a.e. $t > 0$,
$U(t, y + t v, v) - u_0(y, v) \le \int_0^t R(s, y + s v, v)\,ds$. -/
theorem ae_le_characteristic_integral_zero_of_transport_dist_le {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {U R : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_meas : Measurable (Function.uncurry u₀))
    (hu₀_loc : LocallyIntegrable (Function.uncurry u₀) volume)
    (hU_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      U q.1 q.2.1 q.2.2))
    (hR_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      R q.1 q.2.1 q.2.2))
    (hU_loc : LocallyIntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ U q.1 q.2.1 q.2.2) (Set.Ici 0 ×ˢ Set.univ) volume)
    (hR_loc : LocallyIntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ↦ R q.1 q.2.1 q.2.2) (Set.Ici 0 ×ˢ Set.univ) volume)
    (hdist0 : ∀ φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ q, 0 ≤ φ q) →
      0 ≤ (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), u₀ p.1 p.2 * φ (0, p)) +
        ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d))),
          (U q.1 q.2.1 q.2.2 * (deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) +
            R q.1 q.2.1 q.2.2 * φ q)) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      LocallyIntegrableOn (fun t ↦ U t (p.1 + t • p.2) p.2) (Set.Ici 0) volume ∧
      LocallyIntegrableOn (fun t ↦ R t (p.1 + t • p.2) p.2) (Set.Ici 0) volume ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        U t (p.1 + t • p.2) p.2 - u₀ p.1 p.2 ≤
          ∫ s in (0 : ℝ)..t, R s (p.1 + s • p.2) p.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := galileanSpacetimeEquiv d
  have he_mp := measurePreserving_galileanSpacetime d
  let rm : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  let ηm : ℕ → ContDiffBump (0 : ℝ) := fun m ↦
    ⟨rm m / 2, rm m, half_pos (by positivity), half_lt_self (by positivity)⟩
  let θ0 : ℝ → ℕ → ℝ → ℝ := fun b m ↦
    (ηm m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (Set.Ioc (-1 : ℝ) b).indicator (fun _ ↦ (1 : ℝ))
  have hrat_ae : ∀ (q : ℚ) (m : ℕ),
      ∀ᵐ p : E × E ∂volume,
        0 < (q : ℝ) → rm m < min 1 (q : ℝ) →
          (∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume ((q : ℝ) - s) *
              U s (p.1 + s • p.2) p.2) - u₀ p.1 p.2 ≤
            ∫ s in Set.Ioi (0 : ℝ), R s (p.1 + s • p.2) p.2 * θ0 q m s := by
    intro q m
    by_cases hcond : 0 < (q : ℝ) ∧ rm m < min 1 (q : ℝ)
    · rcases hcond with ⟨hq_pos, hrm⟩
      have hrm1 : rm m < 1 := lt_of_lt_of_le hrm (min_le_left _ _)
      have hrmq : rm m < (q : ℝ) := lt_of_lt_of_le hrm (min_le_right _ _)
      have hr_pos : 0 < rm m := by positivity
      obtain ⟨hθ_cd, hθ_cs, hθ_bdd, hθ_tsupp, hθ_eq, hθ_deriv, hθ_one⟩ :=
        smoothStepBump_props (show (-1 : ℝ) < (q : ℝ) by linarith) hr_pos
      let θ := θ0 q m
      have hθ0_val : θ 0 = 1 := hθ_one 0 (by linarith) (by linarith)
      let Ipos : Set ℝ := Set.Icc 0 ((q : ℝ) + rm m)
      have hIpos_sub : Ipos ⊆ Set.Ici 0 := fun t ht ↦ ht.1
      obtain ⟨Mη, hMη_nn, hMη⟩ := bump_bound_normed (ηm m)
      have hdθ_pos : ∀ t ∈ Set.Ioi (0 : ℝ), deriv θ t = -((ηm m).normed volume ((q : ℝ) - t)) :=
        fun t ht ↦ by
          rw [hθ_deriv t]
          have hge : rm m ≤ |t - (-1 : ℝ)| := by
            rw [abs_of_pos (by linarith [ht.out])]; linarith [ht.out]
          have h0 : (ηm m).normed volume (t - (-1 : ℝ)) = 0 := by
            rw [ContDiffBump.normed_def,
              (ηm m).zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hge),
              zero_div]
          have hneg : (ηm m).normed volume (t - (q : ℝ)) = (ηm m).normed volume ((q : ℝ) - t) := by
            rw [← (ηm m).normed_neg ((q : ℝ) - t), neg_sub]
          rw [h0, zero_sub, hneg]
      have hdθ_out : ∀ t ∈ Set.Ioi (0 : ℝ), t ∉ Ipos → deriv θ t = 0 := fun t ht hnot ↦ by
        rw [hdθ_pos t ht]
        have hgt : (q : ℝ) + rm m < t := by
          simp only [Ipos, Set.mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h1 | h2
          · linarith [ht.out]
          · exact h2
        have hge : rm m ≤ |(q : ℝ) - t| := by rw [abs_of_neg (by linarith)]; linarith
        rw [ContDiffBump.normed_def,
          (ηm m).zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hge),
          zero_div, neg_zero]
      have hθ_out : ∀ t ∈ Set.Ioi (0 : ℝ), t ∉ Ipos → θ t = 0 := fun t ht hnot ↦ by
        by_contra hne
        have hI := hθ_tsupp (subset_tsupport θ hne)
        exact hnot ⟨ht.out.le, hI.2⟩
      let H : ℝ × (E × E) → ℝ := fun r ↦
        U r.1 (r.2.1 + r.1 • r.2.2) r.2.2 * deriv θ r.1 +
          R r.1 (r.2.1 + r.1 • r.2.2) r.2.2 * θ r.1
      have hH_meas : Measurable H :=
        ((hU_meas.comp e.measurable).mul
          (((hθ_cd.continuous_deriv (by simp)).measurable).comp measurable_fst)).add
          ((hR_meas.comp e.measurable).mul (hθ_cd.continuous.measurable.comp measurable_fst))
      have hH_int_ball : ∀ K : Set (E × E), IsCompact K →
          IntegrableOn H (Set.Ioi (0 : ℝ) ×ˢ K) volume := by
        intro K hK
        have hK_img : IsCompact (e '' (Ipos ×ˢ K)) :=
          (isCompact_Icc.prod hK).image (continuous_galileanSpacetimeEquiv d)
        have hK_sub : e '' (Ipos ×ˢ K) ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ := by
          rintro _ ⟨r, ⟨hrI, _⟩, rfl⟩; exact ⟨hIpos_sub hrI, trivial⟩
        have hpre : e ⁻¹' (e '' (Ipos ×ˢ K)) = Ipos ×ˢ K := e.injective.preimage_image _
        have hmp_res : MeasurePreserving e (volume.restrict (Ipos ×ˢ K))
            (volume.restrict (e '' (Ipos ×ˢ K))) := by
          have h0 := he_mp.restrict_preimage_emb e.measurableEmbedding (e '' (Ipos ×ˢ K))
          rwa [hpre] at h0
        have hUe_int : IntegrableOn (fun r : ℝ × (E × E) ↦ U r.1 (r.2.1 + r.1 • r.2.2) r.2.2)
            (Ipos ×ˢ K) volume :=
          (hmp_res.integrable_comp_emb e.measurableEmbedding).mpr
            (hU_loc.integrableOn_compact_subset hK_sub hK_img)
        have hRe_int : IntegrableOn (fun r : ℝ × (E × E) ↦ R r.1 (r.2.1 + r.1 • r.2.2) r.2.2)
            (Ipos ×ˢ K) volume :=
          (hmp_res.integrable_comp_emb e.measurableEmbedding).mpr
            (hR_loc.integrableOn_compact_subset hK_sub hK_img)
        have hH_IK : IntegrableOn H (Ipos ×ˢ K) volume := by
          have hd_bdd : ∀ t : ℝ, |deriv θ t| ≤ 2 * Mη := fun t ↦ by
            rw [hθ_deriv t]
            calc |(ηm m).normed volume (t - (-1)) - (ηm m).normed volume (t - q)|
                ≤ |(ηm m).normed volume (t - (-1))| + |(ηm m).normed volume (t - q)| := abs_sub _ _
              _ ≤ Mη + Mη := add_le_add (by simpa [Real.norm_eq_abs] using hMη _)
                  (by simpa [Real.norm_eq_abs] using hMη _)
              _ = 2 * Mη := by ring
          exact ((hUe_int.norm.const_mul (2 * Mη)).mono'
            ((hU_meas.comp e.measurable).mul
              ((hθ_cd.continuous_deriv (by simp)).measurable.comp
                measurable_fst)).aestronglyMeasurable
            (Eventually.of_forall fun r ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply, e, galileanSpacetimeEquiv_apply]
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm (2 * Mη)]
              exact mul_le_mul_of_nonneg_left (hd_bdd r.1) (abs_nonneg _))).add
            (hRe_int.norm.mono'
              ((hR_meas.comp e.measurable).mul
                (hθ_cd.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
              (Eventually.of_forall fun r ↦ by
                rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_bdd r.1).1]
                exact mul_le_of_le_one_right (abs_nonneg _) (hθ_bdd r.1).2))
        rw [← integrable_indicator_iff (measurableSet_Ioi.prod hK.measurableSet)]
        refine (IntegrableOn.integrable_indicator hH_IK.norm
          (measurableSet_Icc.prod hK.measurableSet)).mono'
          (hH_meas.indicator (measurableSet_Ioi.prod hK.measurableSet)).aestronglyMeasurable
          (Eventually.of_forall fun r ↦ ?_)
        by_cases hrK : r.2 ∈ K
        · by_cases hr0 : r.1 ∈ Set.Ioi (0 : ℝ)
          · by_cases hrI : r.1 ∈ Ipos
            · simp [hrK, hr0, hrI]
            · simp [hrK, hr0, hrI, H, hdθ_out r.1 hr0 hrI, hθ_out r.1 hr0 hrI]
          · simp only [hrK, hr0, Set.mem_prod, false_and, not_false_eq_true, indicator_of_notMem,
              norm_zero]
            exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
        · simp [hrK]
      let G : E × E → ℝ := fun p ↦ u₀ p.1 p.2 + ∫ t in Set.Ioi (0 : ℝ), H (t, p)
      have hG_loc : LocallyIntegrable G volume := by
        refine hu₀_loc.add fun p ↦ ?_
        have hball := hH_int_ball (Metric.closedBall p 1) (isCompact_closedBall p 1)
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hball
        exact ⟨Metric.closedBall p 1, Metric.closedBall_mem_nhds p zero_lt_one,
          hball.integral_prod_right⟩
      have hG_nn : 0 ≤ᵐ[volume] G := by
        rw [Measure.volume_eq_prod] at hG_loc ⊢
        refine ae_nonneg_of_integral_contDiff_smul_nonneg hG_loc fun ψ hψ_cd hψ_cs hψ_nn ↦ ?_
        rw [← Measure.volume_eq_prod]
        obtain ⟨hφ_cd, hφ_cs, _, hφ_tr⟩ := transport_test_chain_rule hθ_cd hθ_cs hψ_cd hψ_cs
        let φ : ℝ × (E × E) → ℝ := fun r ↦ θ r.1 * ψ (r.2.1 - r.1 • r.2.2, r.2.2)
        have hφ_nn : ∀ r, 0 ≤ φ r := fun r ↦ mul_nonneg (hθ_bdd r.1).1 (hψ_nn _)
        have h0 := hdist0 φ hφ_cd hφ_cs hφ_nn
        have hterm1 : (∫ p : E × E, u₀ p.1 p.2 * φ (0, p)) = ∫ p : E × E, ψ p * u₀ p.1 p.2 :=
          integral_congr_ae (Eventually.of_forall fun p ↦ by
            simp [φ, hθ0_val, mul_comm])
        have hterm2 : (∫ r in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)),
            (U r.1 r.2.1 r.2.2 * (deriv (fun s ↦ φ (s, r.2)) r.1 +
              fderiv ℝ (fun z ↦ φ (r.1, (z, r.2.2))) r.2.1 r.2.2) +
              R r.1 r.2.1 r.2.2 * φ r)) =
            ∫ p : E × E, ψ p * ∫ t in Set.Ioi (0 : ℝ), H (t, p) := by
          have hpre_Ioi : e ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E))) =
              Set.Ioi (0 : ℝ) ×ˢ Set.univ := by ext r; simp [e, galileanSpacetimeEquiv_apply]
          have hmp_Ioi : MeasurePreserving e
              (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E))))
              (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)))) := by
            have h0 := he_mp.restrict_preimage_emb e.measurableEmbedding
              (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)))
            rwa [hpre_Ioi] at h0
          rw [← hmp_Ioi.integral_comp e.measurableEmbedding]
          have hcomp_eq : (fun r : ℝ × (E × E) ↦ U (e r).1 (e r).2.1 (e r).2.2 *
              (deriv (fun s ↦ φ (s, (e r).2)) (e r).1 +
                fderiv ℝ (fun z ↦ φ ((e r).1, (z, (e r).2.2))) (e r).2.1 (e r).2.2) +
              R (e r).1 (e r).2.1 (e r).2.2 * φ (e r)) =
              fun r ↦ ψ r.2 * H r := funext fun r ↦ by
            have h1 := hφ_tr r.1 (r.2.1 + r.1 • r.2.2) r.2.2
            simp only [e, galileanSpacetimeEquiv_apply, add_sub_cancel_right] at h1 ⊢
            dsimp only [φ, H]; rw [h1, add_sub_cancel_right]; ring
          rw [hcomp_eq]
          obtain ⟨Mψ, hMψ⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
          have hjoint : IntegrableOn (fun r : ℝ × (E × E) ↦ ψ r.2 * H r)
              (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
            have hK := hH_int_ball (tsupport ψ) hψ_cs
            rw [← integrable_indicator_iff
              (measurableSet_Ioi.prod (isClosed_tsupport ψ).measurableSet)] at hK
            rw [← integrable_indicator_iff (measurableSet_Ioi.prod MeasurableSet.univ)]
            refine (hK.norm.const_mul (max Mψ 0)).mono'
              (((hψ_cd.continuous.measurable.comp measurable_snd).mul hH_meas).indicator
                (measurableSet_Ioi.prod MeasurableSet.univ)).aestronglyMeasurable
              (Eventually.of_forall fun r ↦ ?_)
            by_cases hr0 : r.1 ∈ Set.Ioi (0 : ℝ)
            · by_cases hrK : r.2 ∈ tsupport ψ
              · have hm1 : r ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)) := ⟨hr0, trivial⟩
                have hm2 : r ∈ Set.Ioi (0 : ℝ) ×ˢ tsupport ψ := ⟨hr0, hrK⟩
                rw [indicator_of_mem hm1, indicator_of_mem hm2, Real.norm_eq_abs, abs_mul,
                  Real.norm_eq_abs]
                have hψ_le : |ψ r.2| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ r.2
                exact mul_le_mul_of_nonneg_right (hψ_le.trans (le_max_left _ _)) (abs_nonneg _)
              · have hψ0 : ψ r.2 = 0 := image_eq_zero_of_notMem_tsupport hrK
                simp only [hr0, hψ0, Set.mem_prod, Set.mem_univ, and_true, indicator_of_mem,
                  zero_mul, norm_zero]
                exact mul_nonneg (le_max_right Mψ 0) (norm_nonneg _)
            · simp only [hr0, Set.mem_prod, false_and, not_false_eq_true, indicator_of_notMem,
                norm_zero, mul_zero, le_rfl]
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
            Measure.restrict_univ] at hjoint
          rw [integral_prod_symm _ hjoint]
          exact integral_congr_ae (Eventually.of_forall fun p ↦ integral_const_mul (ψ p) _)
        rw [hterm1, hterm2] at h0
        have hi1 : Integrable (fun p : E × E ↦ ψ p * u₀ p.1 p.2) volume := by
          obtain ⟨Mψ, hMψ⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
          have huK := (hu₀_loc.integrableOn_isCompact hψ_cs).integrable_indicator
            (isClosed_tsupport ψ).measurableSet
          refine (huK.norm.const_mul (max Mψ 0)).mono'
            (hψ_cd.continuous.measurable.mul hu₀_meas).aestronglyMeasurable
            (Eventually.of_forall fun p ↦ ?_)
          by_cases hp : p ∈ tsupport ψ
          · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            have hψ_le : |ψ p| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ p
            exact mul_le_mul_of_nonneg_right (hψ_le.trans (le_max_left _ _)) (abs_nonneg _)
          · simp only [image_eq_zero_of_notMem_tsupport hp, zero_mul, norm_zero]
            exact mul_nonneg (le_max_right Mψ 0) (norm_nonneg _)
        have hi2 : Integrable (fun p : E × E ↦ ψ p * ∫ t in Set.Ioi (0 : ℝ), H (t, p)) volume := by
          obtain ⟨Mψ, hMψ⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
          have hball := hH_int_ball (tsupport ψ) hψ_cs
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hball
          have hK := IntegrableOn.integrable_indicator hball.integral_prod_right
            (isClosed_tsupport ψ).measurableSet
          have hH_sm : StronglyMeasurable (Function.uncurry fun (p : E × E) (t : ℝ) ↦ H (t, p)) :=
            (hH_meas.comp measurable_swap).stronglyMeasurable
          refine (hK.norm.const_mul (max Mψ 0)).mono'
            (hψ_cd.continuous.measurable.aestronglyMeasurable.mul
              hH_sm.integral_prod_right.aestronglyMeasurable)
            (Eventually.of_forall fun p ↦ ?_)
          by_cases hp : p ∈ tsupport ψ
          · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            have hψ_le : |ψ p| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ p
            exact mul_le_mul_of_nonneg_right (hψ_le.trans (le_max_left _ _)) (abs_nonneg _)
          · simp only [image_eq_zero_of_notMem_tsupport hp, zero_mul, norm_zero]
            exact mul_nonneg (le_max_right Mψ 0) (norm_nonneg _)
        rw [← integral_add hi1 hi2] at h0
        simpa [G, mul_add] using h0
      filter_upwards [hG_nn, ae_locallyIntegrableOn_char_Ici hU_loc,
        ae_locallyIntegrableOn_char_Ici hR_loc] with p hp hUp hRp _ _
      have hU_Ipos : IntegrableOn (fun s ↦ U s (p.1 + s • p.2) p.2) Ipos volume :=
        hUp.integrableOn_compact_subset hIpos_sub isCompact_Icc
      have hR_Ipos : IntegrableOn (fun s ↦ R s (p.1 + s • p.2) p.2) Ipos volume :=
        hRp.integrableOn_compact_subset hIpos_sub isCompact_Icc
      have h1_int : IntegrableOn (fun s ↦ (ηm m).normed volume ((q : ℝ) - s) *
          U s (p.1 + s • p.2) p.2) (Set.Ioi 0) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine (IntegrableOn.integrable_indicator (hU_Ipos.norm.const_mul Mη)
          measurableSet_Icc).mono'
          (((((ηm m).contDiff_normed (n := 0)).continuous.measurable.comp
            (measurable_const.sub measurable_id)).mul
            (hU_meas.comp (measurable_id.prodMk
              ((measurable_const.add (measurable_id.smul measurable_const)).prodMk
                measurable_const)))).indicator measurableSet_Ioi).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ ?_)
        by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
        · by_cases hsI : s ∈ Ipos
          · rw [indicator_of_mem hs0, indicator_of_mem hsI, Real.norm_eq_abs, abs_mul,
              Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hMη _) (abs_nonneg _)
          · have hgt : (q : ℝ) + rm m < s := by
              simp only [Ipos, Set.mem_Icc, not_and_or, not_le] at hsI
              rcases hsI with h1 | h2
              · linarith [hs0.out]
              · exact h2
            have hge : rm m ≤ |(q : ℝ) - s| := by rw [abs_of_neg (by linarith)]; linarith
            have h0 : (ηm m).normed volume ((q : ℝ) - s) = 0 := by
              rw [ContDiffBump.normed_def,
                (ηm m).zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hge),
                zero_div]
            simp [hs0, hsI, h0]
        · simp only [hs0, not_false_eq_true, indicator_of_notMem, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ mul_nonneg hMη_nn (norm_nonneg _)) _
      have h2_int : IntegrableOn (fun s ↦ R s (p.1 + s • p.2) p.2 * θ s) (Set.Ioi 0) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine (IntegrableOn.integrable_indicator hR_Ipos.norm measurableSet_Icc).mono'
          (((hR_meas.comp (measurable_id.prodMk
            ((measurable_const.add (measurable_id.smul measurable_const)).prodMk
              measurable_const))).mul hθ_cd.continuous.measurable).indicator
            measurableSet_Ioi).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ ?_)
        by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
        · by_cases hsI : s ∈ Ipos
          · rw [indicator_of_mem hs0, indicator_of_mem hsI, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (hθ_bdd s).1, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (hθ_bdd s).2
          · simp [hs0, hsI, hθ_out s hs0 hsI]
        · simp only [hs0, not_false_eq_true, indicator_of_notMem, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
      have hsplit : (∫ s in Set.Ioi (0 : ℝ), H (s, p)) =
          -(∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume ((q : ℝ) - s) * U s (p.1 + s • p.2) p.2) +
          ∫ s in Set.Ioi (0 : ℝ), R s (p.1 + s • p.2) p.2 * θ s := by
        have hcongr : (∫ s in Set.Ioi (0 : ℝ), H (s, p)) =
            ∫ s in Set.Ioi (0 : ℝ), (-((ηm m).normed volume ((q : ℝ) - s) *
              U s (p.1 + s • p.2) p.2) + R s (p.1 + s • p.2) p.2 * θ s) :=
          setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
            dsimp only [H]; rw [hdθ_pos s hs]; ring
        have h1n : IntegrableOn (fun s ↦ -((ηm m).normed volume ((q : ℝ) - s) *
            U s (p.1 + s • p.2) p.2)) (Set.Ioi 0) volume := h1_int.neg
        rw [hcongr, integral_add h1n h2_int, integral_neg]
      have hp' : 0 ≤ G p := hp
      dsimp only [G] at hp'
      rw [hsplit] at hp'
      linarith
    · exact Eventually.of_forall fun p hq hrm ↦ False.elim (hcond ⟨hq, hrm⟩)
  have hrat_all : ∀ᵐ p : E × E ∂volume, ∀ (q : ℚ) (m : ℕ),
      0 < (q : ℝ) → rm m < min 1 (q : ℝ) →
        (∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume ((q : ℝ) - s) *
            U s (p.1 + s • p.2) p.2) - u₀ p.1 p.2 ≤
          ∫ s in Set.Ioi (0 : ℝ), R s (p.1 + s • p.2) p.2 * θ0 q m s := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro m; exact hrat_ae q m
  filter_upwards [ae_locallyIntegrableOn_char_Ici hU_loc,
    ae_locallyIntegrableOn_char_Ici hR_loc, hrat_all] with p hUp hRp hrat
  refine ⟨hUp, hRp, ?_⟩
  let u : ℝ → ℝ := fun t ↦ U t (p.1 + t • p.2) p.2
  let r : ℝ → ℝ := fun t ↦ R t (p.1 + t • p.2) p.2
  have hu_meas : Measurable u :=
    hU_meas.comp (measurable_id.prodMk
      ((measurable_const.add (measurable_id.smul measurable_const)).prodMk measurable_const))
  have hr_meas : Measurable r :=
    hR_meas.comp (measurable_id.prodMk
      ((measurable_const.add (measurable_id.smul measurable_const)).prodMk measurable_const))
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    exists_subseq_mollifier_ae_Ioi hu_meas (hUp.mono_set Set.Ioi_subset_Ici_self)
  let F_u : ℕ → ℝ → ℝ := fun m t ↦ ∫ s in Set.Ioi (0 : ℝ), (ηm m).normed volume (t - s) * u s
  rw [ae_restrict_iff' measurableSet_Ioi] at hns_ae ⊢
  refine hns_ae.mono fun t ht_lim ht ↦ ?_
  have ht_lim' : Tendsto (fun j ↦ F_u (ns j) t) atTop (𝓝 (u t)) := ht_lim ht
  have hreal_m : ∀ m : ℕ, rm m < min 1 (t / 2) →
      F_u m t - u₀ p.1 p.2 ≤ ∫ s in Set.Ioi (0 : ℝ), r s * θ0 t m s := fun m hm ↦ by
    have hm1 : rm m < 1 := lt_of_lt_of_le hm (min_le_left _ _)
    have hmt : rm m < t / 2 := lt_of_lt_of_le hm (min_le_right _ _)
    have hq_ex : ∀ k : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((k : ℝ) + 2) := fun k ↦
      exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])
    let q : ℕ → ℚ := fun k ↦ Classical.choose (hq_ex k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 t) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [add_zero] using (tendsto_const_nhds (x := t)).add h0)
        (Eventually.of_forall fun k ↦ (Classical.choose_spec (hq_ex k)).1.le)
        (Eventually.of_forall fun k ↦ (Classical.choose_spec (hq_ex k)).2.le)
    let Jfix : Set ℝ := Set.Icc 0 (t + 2)
    have huJ : IntegrableOn u Jfix volume :=
      hUp.integrableOn_compact_subset (fun s hs ↦ hs.1) isCompact_Icc
    have hrJ : IntegrableOn r Jfix volume :=
      hRp.integrableOn_compact_subset (fun s hs ↦ hs.1) isCompact_Icc
    obtain ⟨Mη, hMη_nn, hMη⟩ := bump_bound_normed (ηm m)
    have hη_cont : Continuous ((ηm m).normed volume) := ((ηm m).contDiff_normed (n := 0)).continuous
    have hlim_lhs : Tendsto (fun k ↦ F_u m (q k) - u₀ p.1 p.2) atTop
        (𝓝 (F_u m t - u₀ p.1 p.2)) := by
      refine Tendsto.sub ?_ tendsto_const_nhds
      refine tendsto_integral_of_dominated_convergence
        (bound := fun s ↦ Mη * Jfix.indicator (fun x ↦ |u x|) s) ?_ ?_ ?_ ?_
      · exact fun k ↦ ((hη_cont.measurable.comp
          (measurable_const.sub measurable_id)).mul hu_meas).aestronglyMeasurable
      · exact ((IntegrableOn.integrable_indicator huJ.abs measurableSet_Icc).const_mul
          Mη).integrableOn
      · intro k
        refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs0 ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hs : s ∈ Jfix
        · rw [indicator_of_mem hs]
          exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hMη _) (abs_nonneg _)
        · rw [indicator_of_notMem hs, mul_zero]
          have hgt : t + 2 < s := by
            simp only [Jfix, Set.mem_Icc, not_and_or, not_le] at hs
            rcases hs with h1 | h2
            · linarith [hs0.out]
            · exact h2
          have hqk_lt : (q k : ℝ) < t + 1 := by
            have := (Classical.choose_spec (hq_ex k)).2
            have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
            linarith
          have hge : rm m ≤ |(q k : ℝ) - s| := by rw [abs_of_neg (by linarith)]; linarith
          have h0 : (ηm m).normed volume ((q k : ℝ) - s) = 0 := by
            rw [ContDiffBump.normed_def,
              (ηm m).zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hge),
              zero_div]
          rw [h0, abs_zero, zero_mul]
      · exact Eventually.of_forall fun s ↦
          ((hη_cont.tendsto (t - s)).comp
            (hq_lim.sub tendsto_const_nhds)).mul_const (u s)
    have hlim_rhs : Tendsto (fun k ↦ ∫ s in Set.Ioi (0 : ℝ), r s * θ0 (q k) m s) atTop
        (𝓝 (∫ s in Set.Ioi (0 : ℝ), r s * θ0 t m s)) := by
      have hlt_k : ∀ k : ℕ, (-1 : ℝ) < (q k : ℝ) := fun k ↦ by
        linarith [(Classical.choose_spec (hq_ex k)).1, ht.out]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun s ↦ Jfix.indicator (fun x ↦ |r x|) s) ?_ ?_ ?_ ?_
      · intro k
        have hcd := (smoothStepBump_props (hlt_k k) (by positivity : 0 < rm m)).1
        exact (hr_meas.mul hcd.continuous.measurable).aestronglyMeasurable
      · exact (IntegrableOn.integrable_indicator hrJ.abs measurableSet_Icc).integrableOn
      · intro k
        obtain ⟨_, _, hbdd_k, htsupp_k, _, _, _⟩ :=
          smoothStepBump_props (hlt_k k) (by positivity : 0 < rm m)
        refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs0 ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbdd_k s).1]
        by_cases hs : s ∈ Jfix
        · rw [indicator_of_mem hs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hbdd_k s).2
        · rw [indicator_of_notMem hs]
          have hqk_lt : (q k : ℝ) < t + 1 := by
            have := (Classical.choose_spec (hq_ex k)).2
            have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
            linarith
          have hs_out : s ∉ tsupport (θ0 (q k) m) := fun hmem ↦ by
            have hI := htsupp_k hmem
            exact hs ⟨hs0.out.le, by linarith [hI.2, hqk_lt, hm1]⟩
          have h0 : θ0 (q k) m s = 0 := image_eq_zero_of_notMem_tsupport hs_out
          dsimp only [θ0] at h0
          rw [h0, mul_zero]
      · refine Eventually.of_forall fun s ↦ ?_
        have hlt_t : (-1 : ℝ) < t := by linarith [ht.out]
        have hθ_t := (smoothStepBump_props hlt_t (by positivity : 0 < rm m)).2.2.2.2.1 s
        have hθ_k : ∀ k, θ0 (q k) m s =
            (∫ w in (0 : ℝ)..(s - (-1)), (ηm m).normed volume w) -
            (∫ w in (0 : ℝ)..(s - q k), (ηm m).normed volume w) := fun k ↦ by
          have hk := (smoothStepBump_props (hlt_k k) (by positivity : 0 < rm m)).2.2.2.2.1 s
          dsimp only [θ0]
          rw [hk]
          have hsub := intervalIntegral.integral_comp_sub_left ((ηm m).normed volume) s
            (a := (-1 : ℝ)) (b := (q k : ℝ))
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (a := (0 : ℝ)) (b := s - q k) (c := s - (-1))
            (hη_cont.intervalIntegrable (μ := volume) _ _)
            (hη_cont.intervalIntegrable (μ := volume) _ _)
          linarith
        have hθ_t' : θ0 t m s =
            (∫ w in (0 : ℝ)..(s - (-1)), (ηm m).normed volume w) -
            (∫ w in (0 : ℝ)..(s - t), (ηm m).normed volume w) := by
          dsimp only [θ0]
          rw [hθ_t]
          have hsub := intervalIntegral.integral_comp_sub_left ((ηm m).normed volume) s
            (a := (-1 : ℝ)) (b := t)
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (a := (0 : ℝ)) (b := s - t) (c := s - (-1))
            (hη_cont.intervalIntegrable (μ := volume) _ _)
            (hη_cont.intervalIntegrable (μ := volume) _ _)
          linarith
        have hprim_cont : Continuous (fun z : ℝ ↦ ∫ w in (0 : ℝ)..z, (ηm m).normed volume w) :=
          intervalIntegral.continuous_primitive
            (fun a b ↦ hη_cont.intervalIntegrable (μ := volume) a b) 0
        simp_rw [hθ_k, hθ_t']
        exact tendsto_const_nhds.mul
          (tendsto_const_nhds.sub
            ((hprim_cont.tendsto (s - t)).comp (tendsto_const_nhds.sub hq_lim)))
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun k ↦ ?_)
    have h1 := (Classical.choose_spec (hq_ex k)).1
    exact hrat (q k) m (by linarith [ht.out]) (lt_min hm1 (by linarith [ht.out]))
  have hrm0 : Tendsto rm atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hrm_lim : Tendsto (fun j ↦ rm (ns j)) atTop (𝓝 0) :=
    hrm0.comp hns_mono.tendsto_atTop
  have hev_le : ∀ᶠ j in atTop,
      F_u (ns j) t - u₀ p.1 p.2 ≤ ∫ s in Set.Ioi (0 : ℝ), r s * θ0 t (ns j) s :=
    (hrm_lim.eventually (gt_mem_nhds (lt_min zero_lt_one (half_pos ht.out)))).mono
      fun j hj ↦ hreal_m (ns j) hj
  have hrhs_lim : Tendsto (fun j ↦ ∫ s in Set.Ioi (0 : ℝ), r s * θ0 t (ns j) s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, r s)) := by
    let Jfix : Set ℝ := Set.Icc 0 (t + 1)
    have hrJ : IntegrableOn r Jfix volume :=
      hRp.integrableOn_compact_subset (fun s hs ↦ hs.1) isCompact_Icc
    rw [intervalIntegral.integral_of_le ht.out.le,
      show (∫ s in Set.Ioc 0 t, r s) =
        ∫ s in Set.Ioi (0 : ℝ), r s * (Set.Ioc 0 t).indicator (fun _ ↦ (1 : ℝ)) s by
        have h1 : (∫ s in Set.Ioi (0 : ℝ), r s * (Set.Ioc 0 t).indicator (fun _ ↦ (1 : ℝ)) s) =
            ∫ s in Set.Ioi (0 : ℝ), (Set.Ioc 0 t).indicator r s :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
            by_cases hs : s ∈ Set.Ioc 0 t <;> simp [hs]
        rw [h1, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (fun s (hs : s ∈ Set.Ioc 0 t) ↦ hs.1)]]
    have htail := hrm_lim.eventually (gt_mem_nhds (lt_min zero_lt_one (half_pos ht.out)))
    obtain ⟨J0, hJ0⟩ := eventually_atTop.mp htail
    rw [← tendsto_add_atTop_iff_nat J0]
    have hlt_t : (-1 : ℝ) < t := by linarith [ht.out]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun s ↦ Jfix.indicator (fun x ↦ |r x|) s) ?_ ?_ ?_ ?_
    · intro j
      have hcd := (smoothStepBump_props hlt_t (by positivity : 0 < rm (ns (j + J0)))).1
      exact (hr_meas.mul hcd.continuous.measurable).aestronglyMeasurable
    · exact (IntegrableOn.integrable_indicator hrJ.abs measurableSet_Icc).integrableOn
    · intro j
      have hj := hJ0 (j + J0) (Nat.le_add_left J0 j)
      have hm1 : rm (ns (j + J0)) < 1 := lt_of_lt_of_le hj (min_le_left _ _)
      obtain ⟨_, _, hbdd, htsupp, _, _, _⟩ :=
        smoothStepBump_props hlt_t (by positivity : 0 < rm (ns (j + J0)))
      refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs0 ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbdd s).1]
      by_cases hs : s ∈ Jfix
      · rw [indicator_of_mem hs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hbdd s).2
      · rw [indicator_of_notMem hs]
        have hs_out : s ∉ tsupport (θ0 t (ns (j + J0))) := fun hmem ↦ by
          have hI := htsupp hmem
          exact hs ⟨hs0.out.le, by linarith [hI.2, hm1]⟩
        have h0 : θ0 t (ns (j + J0)) s = 0 := image_eq_zero_of_notMem_tsupport hs_out
        dsimp only [θ0] at h0
        rw [h0, mul_zero]
    · have hae_ne : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < s ∧ s ≠ t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          ae_restrict_of_ae (show ∀ᵐ s : ℝ ∂volume, s ≠ t by
            rw [ae_iff]; simp)] with s hs0 hne
        exact ⟨hs0, hne⟩
      refine hae_ne.mono fun s ⟨hs0, hst⟩ ↦ ?_
      have hrm_shift : Tendsto (fun j ↦ rm (ns (j + J0))) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat J0).mpr hrm_lim
      rcases lt_or_gt_of_ne hst with hlt' | hgt'
      · rw [indicator_of_mem (show s ∈ Set.Ioc 0 t from ⟨hs0, hlt'.le⟩), mul_one]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hrm_shift.eventually
          (gt_mem_nhds (lt_min zero_lt_one (sub_pos.mpr hlt')))] with j hj
        have h1 := (smoothStepBump_props hlt_t (by positivity : 0 < rm (ns (j + J0)))).2.2.2.2.2.2 s
          (by linarith [lt_of_lt_of_le hj (min_le_left _ _), hs0])
          (by linarith [lt_of_lt_of_le hj (min_le_right _ _)])
        dsimp only [θ0]
        rw [h1, mul_one]
      · rw [indicator_of_notMem (fun h : s ∈ Set.Ioc 0 t ↦ by linarith [h.2]), mul_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hrm_shift.eventually (gt_mem_nhds (sub_pos.mpr hgt'))] with j hj
        have htsupp := (smoothStepBump_props hlt_t (by positivity : 0 < rm (ns (j + J0)))).2.2.2.1
        have h0 : θ0 t (ns (j + J0)) s = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(htsupp hm).2]
        rw [h0, mul_zero]
  exact le_of_tendsto_of_tendsto (ht_lim'.sub tendsto_const_nhds) hrhs_lim hev_le

end DistributionalTransportIneq

end MeasureTheory
