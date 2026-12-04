module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.Renormalization
public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.TimeModBregman

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Strong Local Time Continuity via Bregman Divergence and Tail Uniform Integrability

Constructs the raw slicewise time-continuous representative
$u_{\mathrm{raw}} \in L^\infty([0, T]; L^{p'}(\mathbb{R}^d))$ of any bounded-in-time weak
continuity-equation solution $u$ and upgrades weak-$*$ / pairing continuity together with the
uniform Bregman trace identity (`bregman_trace_eq_at_all_times`) to strong
$\bigcap_{1 \le q \le p',\, q < \infty} C([0, T]; L^q_{\mathrm{loc}}(\mathbb{R}^d))$ continuity:

1. **Convergence in Measure on Compact Sets from Bregman Trace + Weak Continuity**
   (`tendstoInMeasure_of_bregman_trace_and_weak_cont`): for any sequence $s_n \to t_0$ in $[0, T]$,
   spatial mollification of $\zeta_N(x) \beta_{\sqrt{}}'(v(t_0, x))$ combined with Hölder's
   inequality (when $1 < p' \le \infty$) or compact $L^1$ uniform integrability (when $p' = 1$)
   implies $\int_{\mathbb{R}^d} (v(s_n) - v(t_0)) \zeta_N \beta_{\sqrt{}}'(v(t_0)) \to 0$.
   Together with $\int \beta_{\sqrt{}}(v(s_n)) \zeta_N \to \int \beta_{\sqrt{}}(v(t_0)) \zeta_N$,
   this forces $\int_K D_{\beta_{\sqrt{}}}(v(s_n), v(t_0)) \to 0$ and hence convergence in measure
   on $K$.
2. **Raw Slicewise Curve Construction and Strong $C([0, T]; L^q_{\mathrm{loc}})$ Continuity**
   (`exists_weakStar_curve_and_strong_locCont`): constructs $u_{\mathrm{raw}}(t)$ on $[0, T]$
   agreeing with $u(t)$ at a full-measure dense set $G \subseteq (0, T)$ and extended to
   $[0, T] \setminus G$ via `exists_memLp_of_forall_tendsto_integral_contDiff` ($1 < p' \le \infty$)
   or `exists_memLp_one_of_forall_tendsto_integral_contDiff` ($p' = 1$), propagates uniform tail
   bounds to all $t \in [0, T]$ by Fatou's lemma along sequences in $G$, and concludes strong
   $C([0, T]; L^q_{\mathrm{loc}}(\mathbb{R}^d))$ continuity for all $1 \le q \le p'$, $q < \infty$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Topology

namespace MeasureTheory.ContinuityTransportProof

/-! ### Section 1: Convergence in Measure from Bregman Trace Continuity and Weak Continuity -/

section BregmanToMeasure

/-- **Convergence in measure on compact sets from Bregman trace continuity and weak continuity**:
given $v \in L^\infty([0, T]; L^{p'}(\mathbb{R}^d))$ whose $C_c^\infty(\mathbb{R}^d)$ pairings and
$\beta_{\sqrt{}}(v) \zeta$ traces are continuous on $[0, T]$, and a sequence $s_n \to t_0$ in
$[0, T]$ (with uniform `arctanTailRpowRenorm` tail decay when $p' = 1$), $v(s_n) \to v(t_0)$ in
measure on every compact $K \subseteq \mathbb{R}^d$. -/
lemma tendstoInMeasure_of_bregman_trace_and_weak_cont {d : ℕ} {T : ℝ}
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p') {M : ℝ} (hM : 0 ≤ M)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_mem : ∀ t ∈ Set.Icc 0 T, MemLp (v t) p' volume ∧
      eLpNorm (v t) p' volume ≤ ENNReal.ofReal M)
    (hv_cont : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContinuousOn (fun t ↦ ∫ x, v t x * ψ x) (Set.Icc 0 T))
    (hv_breg : ∀ ζ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      ContinuousOn (fun t ↦ ∫ x, sqrtBregmanRenorm (v t x) * ζ x) (Set.Icc 0 T))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
    {s : ℕ → ℝ} (hs_mem : ∀ n, s n ∈ Set.Icc 0 T) (hs_lim : Tendsto s atTop (𝓝 t₀))
    (hs_tail_one : p' = 1 → ∀ η : ℝ, 0 < η → ∃ A : ℕ, ∀ n : ℕ,
      ∫ x, arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (v (s n) x) ≤ η)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    TendstoInMeasure (volume.restrict K) (fun n ↦ v (s n)) atTop (v t₀) := by
  have _ : p'.HolderConjugate p := hpp'.symm
  have hp'1 : 1 ≤ p' := hpp'.symm.one_le
  have _ : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set N : ℕ := ⌈max R₀ 0⌉₊
  have hK_sub : K ⊆ closedBall 0 ((N : ℝ) + 1) :=
    hR₀.trans (closedBall_subset_closedBall
      ((le_max_left R₀ 0).trans ((Nat.le_ceil _).trans (by linarith))))
  let ζN : EuclideanSpace ℝ (Fin d) → ℝ :=
    (⟨(N : ℝ) + 1, (N : ℝ) + 2, by positivity, by linarith⟩ :
      ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
  have hζ_cd : ContDiff ℝ ∞ ζN := ContDiffBump.contDiff _
  have hζ_nn : ∀ x, 0 ≤ ζN x := fun _ ↦ ContDiffBump.nonneg _
  have hζ_le : ∀ x, ζN x ≤ 1 := fun _ ↦ ContDiffBump.le_one _
  have hζ_one : ∀ x ∈ K, ζN x = 1 := fun x hx ↦
    ContDiffBump.one_of_mem_closedBall _ (hK_sub hx)
  have hζ_supp : tsupport ζN ⊆ closedBall 0 ((N : ℝ) + 2) := by
    dsimp [ζN]; rw [ContDiffBump.tsupport_eq]
  have hζ_cs : HasCompactSupport ζN :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((N : ℝ) + 2))
      ((subset_tsupport _).trans hζ_supp)
  set B2 : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 ((N : ℝ) + 2)
  set B3 : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 ((N : ℝ) + 3)
  have hB3_cpt : IsCompact B3 := isCompact_closedBall 0 ((N : ℝ) + 3)
  -- Borel measurable representative of `v t₀` so `w₀` is genuinely `Measurable`
  let vt₀_mk : EuclideanSpace ℝ (Fin d) → ℝ :=
    (hv_mem t₀ ht₀).1.aestronglyMeasurable.mk (v t₀)
  have hvt₀_meas : Measurable vt₀_mk :=
    (hv_mem t₀ ht₀).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hvt₀_ae : vt₀_mk =ᵐ[volume] v t₀ :=
    (hv_mem t₀ ht₀).1.aestronglyMeasurable.ae_eq_mk.symm
  set w₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ζN x * deriv sqrtBregmanRenorm (vt₀_mk x)
  have hw₀_meas : Measurable w₀ :=
    hζ_cd.continuous.measurable.mul
      ((contDiff_sqrtBregmanRenorm.continuous_deriv le_rfl).measurable.comp hvt₀_meas)
  have hw₀_asm : AEStronglyMeasurable w₀ volume := hw₀_meas.aestronglyMeasurable
  have hw₀_le : ∀ x, ‖w₀ x‖ ≤ 1 := fun x ↦ by
    dsimp only [w₀]
    rw [norm_mul, Real.norm_of_nonneg (hζ_nn x), Real.norm_eq_abs]
    exact (mul_le_mul (hζ_le x) (abs_deriv_sqrtBregmanRenorm_le _) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hw₀_zero : ∀ x ∉ B2, w₀ x = 0 := fun x hx ↦ by
    have h0 : ζN x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hζ_supp hm)
    simp [w₀, h0]
  have hw₀_supp_B3 : ∀ x ∉ B3, w₀ x = 0 := fun x hx ↦
    hw₀_zero x fun hx2 ↦ hx (closedBall_subset_closedBall (by linarith) hx2)
  have hw₀_top : MemLp w₀ ⊤ volume := memLp_top_of_bound hw₀_asm 1 (ae_of_all _ hw₀_le)
  have hw₀_mem_p : MemLp w₀ p volume :=
    hw₀_top.mono_exponent_of_measure_support_ne_top (s := B2)
      (fun x hx ↦ hw₀_zero x hx) measure_closedBall_lt_top.ne le_top
  have hw₀_loc : LocallyIntegrable w₀ volume := hw₀_top.locallyIntegrable le_top
  -- Smooth compactly supported spatial mollifications `ψ_j` of `w₀`
  let ψ_j : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun j ↦
    mollifySpace volume (mollifierScale j) (mollifierScale_pos j) w₀
  have hψ_cd : ∀ j, ContDiff ℝ ∞ (ψ_j j) := fun j ↦
    mollifySpace_contDiff (mollifierScale j) (mollifierScale_pos j) hw₀_loc
  have hψ_supp_B3 : ∀ j, tsupport (ψ_j j) ⊆ B3 := fun j ↦ by
    dsimp only [ψ_j]
    rw [MeasureTheory.mollifySpace_eq_convolution]
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
      support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hz
    have hy₁_le : ‖y₁‖ ≤ 1 := by
      rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right, mollifierBump_rOut] at hy₁
      exact hy₁.le.trans (mollifierScale_le_one j)
    have hy₂_le : ‖y₂‖ ≤ (N : ℝ) + 2 := by
      by_contra hgt
      have hnot : y₂ ∉ B2 := by simpa [B2, mem_closedBall, dist_zero_right] using hgt
      exact Function.mem_support.mp hy₂ (hw₀_zero y₂ hnot)
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le y₁ y₂).trans (by linarith)
  have hψ_cs : ∀ j, HasCompactSupport (ψ_j j) := fun j ↦
    HasCompactSupport.of_support_subset_isCompact hB3_cpt
      ((subset_tsupport _).trans (hψ_supp_B3 j))
  have hψ_le : ∀ j x, ‖ψ_j j x‖ ≤ 1 := fun j x ↦
    norm_mollifySpace_le (mollifierScale j) (mollifierScale_pos j) zero_le_one
      (ae_of_all _ hw₀_le) x
  -- Step 1: Prove `∫ (v (s n) x - v t₀ x) * w₀ x → 0` as `n → ∞`
  have hlin_lim : Tendsto (fun n ↦ ∫ x, (v (s n) x - v t₀ x) * w₀ x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hex_j : ∃ j : ℕ, ∀ n : ℕ,
        |∫ x, (v (s n) x - v t₀ x) * (w₀ x - ψ_j j x)| ≤ ε / 2 := by
      rcases eq_or_lt_of_le hp'1 with hp'_eq | hp'_gt
      · -- Case `p' = 1` (`p = ⊤`): uniform integrability of `v (s n) - v t₀` on `B3`
        have hp'1_sym : p' = 1 := hp'_eq.symm
        subst hp'1_sym
        have hui_v : UnifIntegrable (fun n ↦ v (s n)) 1 (volume.restrict B3) :=
          (uniformIntegrable_compact_of_tail_renorm le_rfl ENNReal.one_ne_top
            (fun n ↦ (hv_mem (s n) (hs_mem n)).1) (hs_tail_one rfl) hB3_cpt).1
        have hui_const : UnifIntegrable (fun _ : ℕ ↦ v t₀) 1 (volume.restrict B3) :=
          unifIntegrable_const le_rfl ENNReal.one_ne_top ((hv_mem t₀ ht₀).1.restrict B3)
        have hui_diff : UnifIntegrable (fun n ↦ v (s n) - v t₀) 1 (volume.restrict B3) :=
          hui_v.sub hui_const
        have _ : IsFiniteMeasure (volume.restrict B3) :=
          ⟨by simpa only [Measure.restrict_apply_univ] using hB3_cpt.measure_lt_top⟩
        obtain ⟨δ, hδ_pos, hδ_ui⟩ := unifIntegrable_iff.mp hui_diff
          (ENNReal.ofReal (ε / 8)) (ENNReal.ofReal_pos.mpr (by positivity))
        set η_moll : ℝ := (ε / 4) / (2 * M + 1)
        have hη_pos : 0 < η_moll := div_pos (by positivity) (by positivity)
        have hmoll_B3 : Tendsto (fun j ↦ ∫⁻ x in B3, ‖ψ_j j x - w₀ x‖ₑ) atTop (𝓝 0) :=
          tendsto_mollifySpace_setLIntegral_sub hw₀_loc hB3_cpt
        have hmark_lim : Tendsto (fun j ↦
            (volume.restrict B3) {x | η_moll ≤ ‖w₀ x - ψ_j j x‖}) atTop (𝓝 0) := by
          have hscaled : Tendsto (fun j ↦
              (ENNReal.ofReal η_moll)⁻¹ * ∫⁻ x in B3, ‖ψ_j j x - w₀ x‖ₑ) atTop (𝓝 0) := by
            simpa only [mul_zero] using ENNReal.Tendsto.const_mul hmoll_B3
              (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hη_pos).ne'))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
            (fun _ ↦ zero_le) fun j ↦ ?_
          have hm_sub : AEStronglyMeasurable (fun x ↦ w₀ x - ψ_j j x) (volume.restrict B3) :=
            hw₀_asm.restrict.sub (hψ_cd j).continuous.aestronglyMeasurable.restrict
          have hmul := mul_meas_ge_le_lintegral₀ hm_sub.eNorm (ENNReal.ofReal η_moll)
          have hset_eq : {x | η_moll ≤ ‖w₀ x - ψ_j j x‖} =
              {x | ENNReal.ofReal η_moll ≤ ‖w₀ x - ψ_j j x‖ₑ} := by
            ext x
            change η_moll ≤ ‖w₀ x - ψ_j j x‖ ↔ ENNReal.ofReal η_moll ≤ ‖w₀ x - ψ_j j x‖ₑ
            rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
          have hlint_sym : (∫⁻ x in B3, ‖w₀ x - ψ_j j x‖ₑ) = ∫⁻ x in B3, ‖ψ_j j x - w₀ x‖ₑ :=
            lintegral_congr fun x ↦ by rw [eNorm_sub_rev]
          rw [hset_eq]
          have hc0 : ENNReal.ofReal η_moll ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
          have hct : ENNReal.ofReal η_moll ≠ ⊤ := ENNReal.ofReal_ne_top
          calc (volume.restrict B3) {x | ENNReal.ofReal η_moll ≤ ‖w₀ x - ψ_j j x‖ₑ}
              = (ENNReal.ofReal η_moll)⁻¹ *
                  (ENNReal.ofReal η_moll *
                    (volume.restrict B3) {x | ENNReal.ofReal η_moll ≤ ‖w₀ x - ψ_j j x‖ₑ}) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
            _ ≤ (ENNReal.ofReal η_moll)⁻¹ * ∫⁻ x in B3, ‖ψ_j j x - w₀ x‖ₑ :=
                mul_le_mul_right (hmul.trans_eq hlint_sym) _
        obtain ⟨j, hj⟩ := (hmark_lim.eventually (gt_mem_nhds hδ_pos)).exists
        refine ⟨j, fun n ↦ ?_⟩
        set S : Set (EuclideanSpace ℝ (Fin d)) := {x | η_moll ≤ ‖w₀ x - ψ_j j x‖}
        have hS_meas : MeasurableSet S :=
          measurableSet_le measurable_const
            (hw₀_meas.sub (hψ_cd j).continuous.measurable).norm
        have hdiff_mem : MemLp (v (s n) - v t₀) 1 volume :=
          (hv_mem (s n) (hs_mem n)).1.sub (hv_mem t₀ ht₀).1
        have hdiff_bdd : eLpNorm (v (s n) - v t₀) 1 volume ≤ ENNReal.ofReal (2 * M) := by
          have _ := (hv_mem (s n) (hs_mem n)).1.aestronglyMeasurable
          have _ := (hv_mem t₀ ht₀).1.aestronglyMeasurable
          exact (eLpNorm_sub_le le_rfl).trans
            ((add_le_add (hv_mem (s n) (hs_mem n)).2 (hv_mem t₀ ht₀).2).trans_eq
              (by rw [← ENNReal.ofReal_add hM hM]; ring_nf))
        have hint_diff : Integrable (v (s n) - v t₀) volume :=
          memLp_one_iff_integrable.mp hdiff_mem
        have hB3_eq : (∫ x, (v (s n) x - v t₀ x) * (w₀ x - ψ_j j x)) =
            ∫ x in B3, (v (s n) x - v t₀ x) * (w₀ x - ψ_j j x) := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
          have h1 : w₀ x = 0 := hw₀_supp_B3 x hx
          have h2 : ψ_j j x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_supp_B3 j hm)
          simp [h1, h2]
        rw [hB3_eq, ← Real.norm_eq_abs]
        have hprod_B3 : IntegrableOn (fun x ↦ (v (s n) x - v t₀ x) * (w₀ x - ψ_j j x))
            B3 volume := by
          refine (hint_diff.integrableOn.norm.const_mul 2).mono'
            (hint_diff.aestronglyMeasurable.restrict.mul
              (hw₀_asm.restrict.sub (hψ_cd j).continuous.aestronglyMeasurable.restrict))
            (ae_of_all _ fun x ↦ ?_)
          rw [norm_mul, mul_comm]
          exact mul_le_mul ((norm_sub_le _ _).trans (by linarith [hw₀_le x, hψ_le j x]))
            le_rfl (norm_nonneg _) zero_le_two
        have hdom_split : ∀ x : EuclideanSpace ℝ (Fin d),
            ‖(v (s n) x - v t₀ x) * (w₀ x - ψ_j j x)‖ ≤
              2 * S.indicator (fun y ↦ ‖v (s n) y - v t₀ y‖) x +
                η_moll * ‖v (s n) x - v t₀ x‖ := fun x ↦ by
          by_cases hxS : x ∈ S
          · rw [Set.indicator_of_mem hxS, norm_mul, mul_comm]
            have hle2 : ‖w₀ x - ψ_j j x‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by linarith [hw₀_le x, hψ_le j x])
            calc ‖w₀ x - ψ_j j x‖ * ‖v (s n) x - v t₀ x‖
                ≤ 2 * ‖v (s n) x - v t₀ x‖ :=
                  mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
              _ ≤ 2 * ‖v (s n) x - v t₀ x‖ + η_moll * ‖v (s n) x - v t₀ x‖ :=
                  le_add_of_nonneg_right (mul_nonneg hη_pos.le (norm_nonneg _))
          · have hlt : ‖w₀ x - ψ_j j x‖ < η_moll := not_le.mp hxS
            rw [Set.indicator_of_notMem hxS, mul_zero, zero_add, norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
        have hi_S : IntegrableOn (fun x ↦ 2 * S.indicator (fun y ↦ ‖v (s n) y - v t₀ y‖) x)
            B3 volume :=
          (hint_diff.integrableOn.norm.indicator hS_meas).const_mul 2
        have hi_η : IntegrableOn (fun x ↦ η_moll * ‖v (s n) x - v t₀ x‖) B3 volume :=
          hint_diff.integrableOn.norm.const_mul η_moll
        have hterm1 : ∫ x in B3, S.indicator (fun y ↦ ‖v (s n) y - v t₀ y‖) x ≤ ε / 8 := by
          rw [integral_indicator hS_meas]
          change ∫ x in S, ‖(v (s n) - v t₀) x‖ ∂volume.restrict B3 ≤ ε / 8
          rw [integral_norm_eq_lintegral_eNorm
            (hint_diff.aestronglyMeasurable.restrict.restrict)]
          have hle_ui := hδ_ui n S hj.le
          rw [eLpNorm_one_eq_lintegral_eNorm
            (hint_diff.aestronglyMeasurable.restrict.restrict)] at hle_ui
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ui).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        have hterm2 : ∫ x in B3, ‖v (s n) x - v t₀ x‖ ≤ 2 * M := by
          calc ∫ x in B3, ‖v (s n) x - v t₀ x‖
              ≤ ∫ x, ‖v (s n) x - v t₀ x‖ :=
                setIntegral_le_integral hint_diff.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            _ = (eLpNorm (v (s n) - v t₀) 1 volume).toReal := by
                change ∫ x, ‖(v (s n) - v t₀) x‖ = _
                rw [integral_norm_eq_lintegral_eNorm hint_diff.aestronglyMeasurable,
                  ← eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable]
            _ ≤ (ENNReal.ofReal (2 * M)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff_bdd
            _ = 2 * M := ENNReal.toReal_ofReal (by positivity)
        calc ‖∫ x in B3, (v (s n) x - v t₀ x) * (w₀ x - ψ_j j x)‖
            ≤ ∫ x in B3, ‖(v (s n) x - v t₀ x) * (w₀ x - ψ_j j x)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in B3, (2 * S.indicator (fun y ↦ ‖v (s n) y - v t₀ y‖) x +
                η_moll * ‖v (s n) x - v t₀ x‖) :=
              integral_mono hprod_B3.norm (hi_S.add hi_η) hdom_split
          _ = 2 * (∫ x in B3, S.indicator (fun y ↦ ‖v (s n) y - v t₀ y‖) x) +
                η_moll * ∫ x in B3, ‖v (s n) x - v t₀ x‖ := by
              rw [integral_add hi_S hi_η, integral_const_mul, integral_const_mul]
          _ ≤ 2 * (ε / 8) + η_moll * (2 * M) :=
              add_le_add (mul_le_mul_of_nonneg_left hterm1 zero_le_two)
                (mul_le_mul_of_nonneg_left hterm2 hη_pos.le)
          _ ≤ 2 * (ε / 8) + η_moll * (2 * M + 1) :=
              add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hη_pos.le) _
          _ = ε / 2 := by
              have hcancel : η_moll * (2 * M + 1) = ε / 4 := div_mul_cancel₀ _ (by positivity)
              linarith
      · -- Case `1 < p' ≤ ⊤` (`1 ≤ p < ⊤`): `eLpNorm (ψ_j - w₀) p volume → 0` + Hölder!
        have _ : Fact (1 ≤ p) := ⟨hpp'.one_le⟩
        have hp_top : p ≠ ⊤ :=
          (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').mpr hp'_gt |>.ne
        have hmoll_lp : Tendsto (fun j ↦ eLpNorm (ψ_j j - w₀) p volume) atTop (𝓝 0) :=
          tendsto_mollifySpace_eLpNorm_sub hp_top hw₀_mem_p
        set η_lp : ℝ := (ε / 2) / (2 * M + 1)
        have hη_pos : 0 < η_lp := div_pos (by positivity) (by positivity)
        obtain ⟨j, hj⟩ := (hmoll_lp.eventually
          (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos))).exists
        refine ⟨j, fun n ↦ ?_⟩
        have hdiff_bdd : eLpNorm (v (s n) - v t₀) p' volume ≤ ENNReal.ofReal (2 * M) := by
          have _ := (hv_mem (s n) (hs_mem n)).1.aestronglyMeasurable
          have _ := (hv_mem t₀ ht₀).1.aestronglyMeasurable
          exact (eLpNorm_sub_le hp'1).trans
            ((add_le_add (hv_mem (s n) (hs_mem n)).2 (hv_mem t₀ ht₀).2).trans_eq
              (by rw [← ENNReal.ofReal_add hM hM]; ring_nf))
        have hsym_p : eLpNorm (w₀ - ψ_j j) p volume ≤ ENNReal.ofReal η_lp := by
          rw [← neg_sub (ψ_j j) w₀, eLpNorm_neg]
          exact hj.le
        have hen : ‖∫ x, (v (s n) x - v t₀ x) * (w₀ x - ψ_j j x)‖ₑ ≤
            ENNReal.ofReal (ε / 2) := by
          calc ‖∫ x, (v (s n) x - v t₀ x) * (w₀ x - ψ_j j x)‖ₑ
              ≤ eLpNorm (v (s n) - v t₀) p' volume * eLpNorm (w₀ - ψ_j j) p volume :=
                TauCeti.enorm_integral_mul_le
            _ ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal η_lp :=
                mul_le_mul' hdiff_bdd hsym_p
            _ = ENNReal.ofReal (2 * M * η_lp) :=
                (ENNReal.ofReal_mul (by positivity)).symm
            _ ≤ ENNReal.ofReal ((2 * M + 1) * η_lp) :=
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hη_pos.le)
            _ = ENNReal.ofReal (ε / 2) := by
                congr 1; exact mul_div_cancel₀ _ (by positivity)
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hen
    obtain ⟨j, hj_err⟩ := hex_j
    -- For fixed `j`, `∫ (v (s n) - v t₀) * ψ_j j → 0` by `hv_cont`!
    have hs_nhdsW : Tendsto s atTop (nhdsWithin t₀ (Set.Icc 0 T)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
        (Eventually.of_forall hs_mem)
    have hpair_lim : Tendsto (fun n ↦
        (∫ x, v (s n) x * ψ_j j x) - ∫ x, v t₀ x * ψ_j j x) atTop (𝓝 0) := by
      have hc := ((hv_cont (ψ_j j) (hψ_cd j) (hψ_cs j)).continuousWithinAt ht₀).tendsto.comp
        hs_nhdsW
      simpa only [Function.comp_def, sub_self] using hc.sub_const (∫ x, v t₀ x * ψ_j j x)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpair_lim (ε / 2) (half_pos hε)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hψ_mem_p : MemLp (ψ_j j) p volume :=
      (hψ_cd j).continuous.memLp_of_hasCompactSupport (hψ_cs j)
    have hdiff_mem : MemLp (v (s n) - v t₀) p' volume :=
      (hv_mem (s n) (hs_mem n)).1.sub (hv_mem t₀ ht₀).1
    have hi_w₀ : Integrable (fun x ↦ (v (s n) x - v t₀ x) * w₀ x) volume :=
      hdiff_mem.integrable_mul hw₀_mem_p
    have hi_ψ1 : Integrable (fun x ↦ v (s n) x * ψ_j j x) volume :=
      (hv_mem (s n) (hs_mem n)).1.integrable_mul hψ_mem_p
    have hi_ψ2 : Integrable (fun x ↦ v t₀ x * ψ_j j x) volume :=
      (hv_mem t₀ ht₀).1.integrable_mul hψ_mem_p
    have hi_ψ : Integrable (fun x ↦ (v (s n) x - v t₀ x) * ψ_j j x) volume :=
      (hi_ψ1.sub hi_ψ2).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hsplit : (∫ x, (v (s n) x - v t₀ x) * w₀ x) =
        (∫ x, (v (s n) x - v t₀ x) * (w₀ x - ψ_j j x)) +
          ((∫ x, v (s n) x * ψ_j j x) - ∫ x, v t₀ x * ψ_j j x) := by
      have h1 : (∫ x, (v (s n) x - v t₀ x) * (w₀ x - ψ_j j x)) =
          (∫ x, (v (s n) x - v t₀ x) * w₀ x) - ∫ x, (v (s n) x - v t₀ x) * ψ_j j x := by
        rw [← integral_sub hi_w₀ hi_ψ]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      have h2 : (∫ x, (v (s n) x - v t₀ x) * ψ_j j x) =
          (∫ x, v (s n) x * ψ_j j x) - ∫ x, v t₀ x * ψ_j j x := by
        rw [← integral_sub hi_ψ1 hi_ψ2]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      linarith
    have hn_lt : |(∫ x, v (s n) x * ψ_j j x) - ∫ x, v t₀ x * ψ_j j x| < ε / 2 := by
      simpa [Real.dist_eq] using hN₀ n hn
    rw [Real.dist_eq, sub_zero, hsplit]
    exact (abs_add_le _ _).trans_lt (by linarith [hj_err n])
  -- Step 2: Combine `hlin_lim` with `hv_breg` to get `∫_K bregmanSqrt (v (s n)) (v t₀) → 0`
  have hs_nhdsW : Tendsto s atTop (nhdsWithin t₀ (Set.Icc 0 T)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
      (Eventually.of_forall hs_mem)
  have hbreg_diff_lim : Tendsto (fun n ↦
      (∫ x, sqrtBregmanRenorm (v (s n) x) * ζN x) -
        ∫ x, sqrtBregmanRenorm (v t₀ x) * ζN x) atTop (𝓝 0) := by
    have hc := ((hv_breg ζN hζ_cd hζ_cs).continuousWithinAt ht₀).tendsto.comp hs_nhdsW
    simpa only [Function.comp_def, sub_self] using hc.sub_const
      (∫ x, sqrtBregmanRenorm (v t₀ x) * ζN x)
  have hint_βζ : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp g p' volume →
      Integrable (fun x ↦ sqrtBregmanRenorm (g x) * ζN x) volume := fun {g} hg_mem ↦ by
    have hind : (fun x ↦ sqrtBregmanRenorm (g x) * ζN x) =
        B2.indicator fun x ↦ sqrtBregmanRenorm (g x) * ζN x := funext fun x ↦ by
      by_cases hx : x ∈ B2
      · exact (Set.indicator_of_mem hx (fun y ↦ sqrtBregmanRenorm (g y) * ζN y)).symm
      · have h0 : ζN x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hζ_supp hm)
        rw [Set.indicator_of_notMem hx, h0, mul_zero]
    rw [hind, integrable_indicator_iff measurableSet_closedBall]
    exact ((hg_mem.locallyIntegrable hp'1).integrableOn_isCompact
      (isCompact_closedBall 0 ((N : ℝ) + 2))).norm.mono'
      ((contDiff_sqrtBregmanRenorm.continuous.comp_aestronglyMeasurable
        hg_mem.aestronglyMeasurable.restrict).mul hζ_cd.continuous.aestronglyMeasurable.restrict)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (sqrtBregmanRenorm_nonneg _),
          Real.norm_of_nonneg (hζ_nn x)]
        exact (mul_le_of_le_one_right (sqrtBregmanRenorm_nonneg _) (hζ_le x)).trans
          (sqrtBregmanRenorm_le_abs _))
  have hbreg_ζ_lim : Tendsto (fun n ↦ ∫ x, ζN x * bregmanSqrt (v (s n) x) (v t₀ x))
      atTop (𝓝 0) := by
    have hsub := hbreg_diff_lim.sub hlin_lim
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hi1 := hint_βζ (hv_mem (s n) (hs_mem n)).1
    have hi2 := hint_βζ (hv_mem t₀ ht₀).1
    have hi3 : Integrable (fun x ↦ (v (s n) x - v t₀ x) * w₀ x) volume :=
      ((hv_mem (s n) (hs_mem n)).1.sub (hv_mem t₀ ht₀).1).integrable_mul hw₀_mem_p
    have h12 : (∫ x, sqrtBregmanRenorm (v (s n) x) * ζN x) -
        ∫ x, sqrtBregmanRenorm (v t₀ x) * ζN x =
        ∫ x, (sqrtBregmanRenorm (v (s n) x) * ζN x - sqrtBregmanRenorm (v t₀ x) * ζN x) :=
      (integral_sub hi1 hi2).symm
    have h12_int : Integrable
        (fun x ↦ sqrtBregmanRenorm (v (s n) x) * ζN x - sqrtBregmanRenorm (v t₀ x) * ζN x)
        volume := hi1.sub hi2
    rw [h12, ← integral_sub h12_int hi3]
    refine integral_congr_ae (hvt₀_ae.mono fun x hvt₀_x ↦ ?_)
    dsimp only [w₀]
    rw [hvt₀_x, bregmanSqrt_apply]
    ring
  have hv_int_K : ∀ n, Integrable (v (s n)) (volume.restrict K) := fun n ↦
    ((hv_mem (s n) (hs_mem n)).1.locallyIntegrable hp'1).integrableOn_isCompact hK
  have hvt₀_int_K : Integrable (v t₀) (volume.restrict K) :=
    ((hv_mem t₀ ht₀).1.locallyIntegrable hp'1).integrableOn_isCompact hK
  have hbreg_K_lim : Tendsto (fun n ↦ ∫ x in K, bregmanSqrt (v (s n) x) (v t₀ x))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun x ↦ bregmanSqrt_nonneg _ _)
      (fun n ↦ ?_) hbreg_ζ_lim
    have hi_B2 : Integrable (fun x ↦ ζN x * bregmanSqrt (v (s n) x) (v t₀ x)) volume := by
      have hi1 := hint_βζ (hv_mem (s n) (hs_mem n)).1
      have hi2 := hint_βζ (hv_mem t₀ ht₀).1
      have hi3 : Integrable (fun x ↦ (v (s n) x - v t₀ x) * w₀ x) volume :=
        ((hv_mem (s n) (hs_mem n)).1.sub (hv_mem t₀ ht₀).1).integrable_mul hw₀_mem_p
      refine ((hi1.sub hi2).sub hi3).congr (hvt₀_ae.mono fun x hvt₀_x ↦ ?_)
      dsimp only [Pi.sub_apply, w₀]
      rw [hvt₀_x, bregmanSqrt_apply]; ring
    calc ∫ x in K, bregmanSqrt (v (s n) x) (v t₀ x)
        = ∫ x in K, ζN x * bregmanSqrt (v (s n) x) (v t₀ x) :=
          setIntegral_congr_fun hK.measurableSet fun x hx ↦ by rw [hζ_one x hx, one_mul]
      _ ≤ ∫ x, ζN x * bregmanSqrt (v (s n) x) (v t₀ x) :=
          setIntegral_le_integral hi_B2
            (ae_of_all _ fun x ↦ mul_nonneg (hζ_nn x) (bregmanSqrt_nonneg _ _))
  exact tendstoInMeasure_of_tendsto_bregman_sqrt hv_int_K hvt₀_int_K hbreg_K_lim

end BregmanToMeasure

/-! ### Section 2: Raw Slicewise Curve Construction and Strong $C([0, T]; L^q_{\mathrm{loc}})$ -/

section RawCurveStrongContinuity

private lemma antitone_arctanTailRenorm {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (r : ℝ) :
    arctanTailRenorm b r ≤ arctanTailRenorm a r := by
  by_cases hr0 : r = 0
  · rw [hr0, arctanTailRenorm_zero, arctanTailRenorm_zero]
  · have hr_pos : 0 < |r| := abs_pos.mpr hr0
    have hant : AntitoneOn (fun y : ℝ ↦ |r| - y * Real.arctan (|r| / y)) (Set.Ici a) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
        (fun y hy ↦ by
          have hy_pos : 0 < y := lt_of_lt_of_le ha hy
          exact (continuousAt_const.sub (continuousAt_id.mul
            (Real.continuousAt_arctan.comp (continuousAt_const.div continuousAt_id
              hy_pos.ne')))).continuousWithinAt)
        (fun y hy ↦ by
          rw [interior_Ici] at hy
          have hy_pos : 0 < y := ha.trans hy
          have hdiv : HasDerivAt (fun z : ℝ ↦ |r| / z) (-|r| / y ^ 2) y := by
            have hd := (hasDerivAt_const y |r|).div (hasDerivAt_id' y) hy_pos.ne'
            exact hd.congr_deriv (by ring)
          have harc : HasDerivAt (fun z : ℝ ↦ Real.arctan (|r| / z))
              (1 / (1 + (|r| / y) ^ 2) * (-|r| / y ^ 2)) y :=
            (Real.hasDerivAt_arctan (|r| / y)).comp y hdiv
          have hmul : HasDerivAt (fun z : ℝ ↦ z * Real.arctan (|r| / z))
              (1 * Real.arctan (|r| / y) + y * (1 / (1 + (|r| / y) ^ 2) * (-|r| / y ^ 2))) y :=
            (hasDerivAt_id' y).mul harc
          exact ((hasDerivAt_const y |r|).sub hmul).hasDerivWithinAt)
        fun y hy ↦ ?_
      rw [interior_Ici] at hy
      have hy_pos : 0 < y := ha.trans hy
      set u_val : ℝ := |r| / y
      have hu_nn : 0 ≤ u_val := div_nonneg hr_pos.le hy_pos.le
      have hrew : 0 - (1 * Real.arctan u_val +
          y * (1 / (1 + u_val ^ 2) * (-|r| / y ^ 2))) =
          u_val / (1 + u_val ^ 2) - Real.arctan u_val := by
        dsimp only [u_val]; field_simp [hy_pos.ne']; ring
      rw [hrew, sub_nonpos]
      have hm : MonotoneOn (fun z : ℝ ↦ Real.arctan z - z / (1 + z ^ 2)) (Set.Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun z _ ↦ (Real.continuousAt_arctan.sub (continuousAt_id.div
            (continuousAt_const.add (continuousAt_id.pow 2))
            (show (1 : ℝ) + z ^ 2 ≠ 0 by positivity))).continuousWithinAt)
          (fun z _ ↦ by
            have hd_den : HasDerivAt (fun w : ℝ ↦ 1 + w ^ 2) (2 * z) z :=
              ((hasDerivAt_pow 2 z).const_add 1).congr_deriv (by ring)
            exact ((Real.hasDerivAt_arctan z).sub
              ((hasDerivAt_id' z).div hd_den (by positivity))).hasDerivWithinAt)
          fun z _ ↦ ?_
        have heq : 1 / (1 + z ^ 2) -
            (1 * (1 + z ^ 2) - z * (2 * z)) / (1 + z ^ 2) ^ 2 =
            2 * z ^ 2 / (1 + z ^ 2) ^ 2 := by field_simp; ring
        rw [heq]; positivity
      have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu_nn) hu_nn
      simp only [Real.arctan_zero, zero_div, sub_zero] at h0
      linarith
    simpa only [arctanTailRenorm_apply] using
      hant (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hab) hab

private lemma closure_ae_subset_Ioo_eq_Icc {T : ℝ} (hT : 0 < T) {G : Set ℝ}
    (hG_sub : G ⊆ Set.Ioo 0 T) (hG_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), t ∈ G) :
    closure G = Set.Icc 0 T := by
  refine Subset.antisymm (closure_minimal (hG_sub.trans Ioo_subset_Icc_self) isClosed_Icc)
    fun t ht ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  set a : ℝ := max 0 (t - ε / 2)
  set b : ℝ := min T (t + ε / 2)
  have hab : a < b := lt_min (max_lt hT (by linarith [ht.2]))
    (max_lt (by linarith [ht.1]) (by linarith))
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hμ_ne : volume.restrict (Set.Ioo a b) ≠ 0 := fun h0 ↦ by
    have hv : volume (Set.Ioo a b) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) h0
    rw [Real.volume_Ioo] at hv
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hv
  have _ : (ae (volume.restrict (Set.Ioo a b))).NeBot := ae_neBot.mpr hμ_ne
  obtain ⟨s, hs_ab, hsG⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_mono (Measure.restrict_mono hsub le_rfl) hG_ae)).exists
  refine ⟨s, hsG, ?_⟩
  rw [dist_comm, Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right 0 (t - ε / 2), hs_ab.1],
    by linarith [min_le_right T (t + ε / 2), hs_ab.2]⟩

private lemma le_of_ae_on_Ioo_of_continuousOn_Icc {T : ℝ} (hT : 0 < T)
    {f₁ f₂ : ℝ → ℝ} (hc1 : ContinuousOn f₁ (Set.Icc 0 T)) (hc2 : ContinuousOn f₂ (Set.Icc 0 T))
    (hae : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), f₁ s ≤ f₂ s) :
    ∀ t ∈ Set.Icc 0 T, f₁ t ≤ f₂ t := fun t ht ↦ by
  by_contra hgt
  have hpos : 0 < (f₁ t - f₂ t) / 2 := half_pos (sub_pos.mpr (not_le.mp hgt))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hc1.sub hc2) t ht _ hpos
  set a : ℝ := max 0 (t - δ / 2)
  set b : ℝ := min T (t + δ / 2)
  have hab : a < b := lt_min (max_lt hT (by linarith [ht.2]))
    (max_lt (by linarith [ht.1]) (by linarith))
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hμ_ne : volume.restrict (Set.Ioo a b) ≠ 0 := fun h0 ↦ by
    have hv : volume (Set.Ioo a b) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) h0
    rw [Real.volume_Ioo] at hv
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hv
  have _ : (ae (volume.restrict (Set.Ioo a b))).NeBot := ae_neBot.mpr hμ_ne
  obtain ⟨s, hs_ab, hs_le⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_mono (Measure.restrict_mono hsub le_rfl) hae)).exists
  have hs_Icc : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self (hsub hs_ab)
  have hs_dist : dist s t < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (t - δ / 2), hs_ab.1],
      by linarith [min_le_right T (t + δ / 2), hs_ab.2]⟩
  have hclose := hδ s hs_Icc hs_dist
  dsimp only [Pi.sub_apply] at hclose
  rw [Real.dist_eq] at hclose
  linarith [(abs_lt.mp hclose).1]

/-- **Slicewise representative with strong $C([0, T]; L^q_{\mathrm{loc}}(\mathbb{R}^d))$
continuity**: constructs $u_{\mathrm{raw}} : \mathbb{R} \to \mathbb{R}^d \to \mathbb{R}$ agreeing
with $u$ at almost every $t \in (0, T)$, uniformly bounded in $L^\infty([0, T]; L^{p'})$, and
strongly continuous on $[0, T]$ in $L^q(K)$ for all $1 \le q \le p'$, $q < \infty$, and compact
$K \subseteq \mathbb{R}^d$. -/
theorem exists_weakStar_curve_and_strong_locCont {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    (hgrowth : p' ≠ ⊤ → ∃ b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry b₁) ∧ Measurable (Function.uncurry b₂) ∧
      IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤) ∧
      ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
        ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0) :
    ∃ uRaw : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Icc 0 T, MemLp (uRaw t) p' volume) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (uRaw t) p' volume ≤ ENNReal.ofReal M) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), uRaw t = u t) ∧
      ∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
          Tendsto (fun t ↦ eLpNorm (uRaw t - uRaw t₀) q (volume.restrict K))
            (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0) := by
  have _ : p'.HolderConjugate p := hpp'.symm
  have hp'1 : 1 ≤ p' := hpp'.symm.one_le
  obtain ⟨M, hM0, hMt⟩ := ae_slice_memLp_and_eLpNorm_le hu_bdd
  -- Renormalization property for all smooth bounded-derivative renormalizers
  have h_renorm_all : ∀ (γ : ℝ → ℝ), ContDiff ℝ 1 γ →
      (∃ Cγ : ℝ, 0 ≤ Cγ ∧ ∀ s : ℝ, |deriv γ s| ≤ Cγ) →
      ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (γ (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (γ (u q.1 q.2) • b q.1 q.2) -
            (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
              (u q.1 q.2 * deriv γ (u q.1 q.2) - γ (u q.1 q.2)) * φ q) = 0 :=
    fun γ hγ_c1 hγ_bd φ hφ ↦
      (satisfies_renorm_continuity_of_weak hT hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
        hb_weak hdiv_lp hu_meas hu_bdd hu_weak hγ_c1 (fun _ ↦ hγ_bd) φ hφ).2
  -- Countable dense smooth compactly supported test family `ζ_seq`
  obtain ⟨ζ_seq, hζ_reg, hζ_dense⟩ := exists_countable_dense_smooth_compact d
  -- Continuous weak spatial traces `F_weak m` along `ζ_seq m`
  have hF_weak_ex : ∀ m : ℕ, ∃ F : ℝ → ℝ,
      ContinuousOn F (Set.Icc 0 T) ∧
      (fun t ↦ ∫ x, u t x * ζ_seq m x) =ᵐ[volume.restrict (Set.Ioo 0 T)] F := fun m ↦
    exists_continuousOn_weak_spatial_pairing hT hpp' hb_meas hb_lp hu_meas hu_bdd
      (fun φ hφ ↦ (hu_weak φ hφ).2) (ζ_seq m) (hζ_reg m).1 (hζ_reg m).2
  choose F_weak hF_weak_cont hF_weak_ae using hF_weak_ex
  -- Continuous spatial pairings `F_trunc A m` of `arctanTrunc (A + 1) (u t) * ζ_seq m`
  have hF_trunc_ex : ∀ A m : ℕ, ∃ F : ℝ → ℝ,
      ContinuousOn F (Set.Icc 0 T) ∧
      (fun t ↦ ∫ x, arctanTrunc ((A : ℝ) + 1) (u t x) * ζ_seq m x)
        =ᵐ[volume.restrict (Set.Ioo 0 T)] F := fun A m ↦ by
    have hA_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    have h := exists_continuousOn_spatial_pairing_of_renorm hT hpp' hb_meas hDb_meas hb_lp hdiv_lp
      hu_meas hu_bdd ((contDiff_arctanTrunc _).of_le (by simp))
      (fun _ ↦ ⟨1, zero_le_one, abs_deriv_arctanTrunc_le_one hA_pos⟩)
      (h_renorm_all (arctanTrunc ((A : ℝ) + 1)) ((contDiff_arctanTrunc _).of_le (by simp))
        ⟨1, zero_le_one, abs_deriv_arctanTrunc_le_one hA_pos⟩)
      (ζ_seq m) (hζ_reg m).1 (hζ_reg m).2
    obtain ⟨_, _, F, hFc, hFae, _⟩ := h
    exact ⟨F, hFc, hFae⟩
  choose F_trunc hF_trunc_cont hF_trunc_ae using hF_trunc_ex
  -- Uniform tail traces `Φ_tail A` on `[0, T]` when `p' ≠ ⊤` (else identically `0`), with antitone!
  have hΦ_tail_ex : ∃ Φ_tail : ℕ → ℝ → ℝ,
      (∀ A : ℕ, ContinuousOn (Φ_tail A) (Set.Icc 0 T)) ∧
      (∀ A : ℕ, ∀ t ∈ Set.Icc 0 T, 0 ≤ Φ_tail A t) ∧
      (p' ≠ ⊤ → ∀ A : ℕ, (fun t ↦ ∫ x, arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (u t x))
        =ᵐ[volume.restrict (Set.Ioo 0 T)] Φ_tail A) ∧
      (∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ t ∈ Set.Icc 0 T, Φ_tail A t ≤ ε) ∧
      (∀ {A B : ℕ}, A ≤ B → ∀ t ∈ Set.Icc 0 T, Φ_tail B t ≤ Φ_tail A t) := by
    by_cases htop : p' = ⊤
    · exact ⟨fun _ _ ↦ 0, fun _ ↦ continuousOn_const, fun _ _ _ ↦ le_rfl,
        fun hne ↦ absurd htop hne, fun ε hε ↦ ⟨0, fun _ _ ↦ hε.le⟩, fun _ _ _ ↦ le_rfl⟩
    · obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_uniform_tail_renorm_traces hT hpp' htop hb_meas
        hDb_meas (hgrowth htop) hdiv_lp hu_meas hu_bdd h_renorm_all
      refine ⟨Φ, h1, h2, fun _ ↦ h3, h4, fun {A B} hAB t ht ↦ ?_⟩
      have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp'1).ne'
      have hq1 : 1 ≤ p'.toReal := by simpa using ENNReal.toReal_mono htop hp'1
      refine le_of_ae_on_Ioo_of_continuousOn_Icc hT (h1 B) (h1 A) ?_ t ht
      filter_upwards [hMt, h3 A, h3 B] with s ⟨hus_mem, _⟩ hsA hsB
      rw [← hsA, ← hsB]
      have hrpow_int : Integrable (fun x ↦ |u s x| ^ p'.toReal) volume := by
        simpa [Real.norm_eq_abs] using hus_mem.integrable_norm_rpow hp'0 htop
      have hint : ∀ C : ℕ, Integrable
          (fun x ↦ arctanTailRpowRenorm ((C : ℝ) + 1) p'.toReal (u s x)) volume := fun C ↦
        hrpow_int.mono'
          ((contDiff_arctanTailRpowRenorm (by positivity) hq1).continuous.comp_aestronglyMeasurable
            hus_mem.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (arctanTailRpowRenorm_nonneg (by positivity) _ _)]
            exact arctanTailRpowRenorm_le_abs_rpow (by positivity) _ _)
      refine integral_mono (hint B) (hint A) fun x ↦ ?_
      dsimp only [arctanTailRpowRenorm_apply]
      exact antitone_arctanTailRenorm (by positivity) (by exact_mod_cast Nat.add_le_add_right hAB 1)
        (|u s x| ^ p'.toReal)
  obtain ⟨Φ_tail, hΦ_cont, hΦ_nn, hΦ_ae, hΦ_unif, hΦ_anti⟩ := hΦ_tail_ex
  -- Define `η_tail A := sSup (Φ_tail A '' Set.Icc 0 T)` so `0 ≤ Φ_tail A t ≤ η_tail A` and `→ 0`
  let η_tail : ℕ → ℝ := fun A ↦ sSup (Φ_tail A '' Set.Icc 0 T)
  have hIcc_ne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
  have hΦ_bddAbove : ∀ A : ℕ, BddAbove (Φ_tail A '' Set.Icc 0 T) := fun A ↦
    (isCompact_Icc.image_of_continuousOn (hΦ_cont A)).bddAbove
  have hΦ_le_η : ∀ A : ℕ, ∀ t ∈ Set.Icc 0 T, Φ_tail A t ≤ η_tail A := fun A t ht ↦
    le_csSup (hΦ_bddAbove A) (mem_image_of_mem _ ht)
  have hη_nn : ∀ A : ℕ, 0 ≤ η_tail A := fun A ↦
    (hΦ_nn A 0 ⟨le_rfl, hT.le⟩).trans (hΦ_le_η A 0 ⟨le_rfl, hT.le⟩)
  have hη_lim : Tendsto η_tail atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨A₀, hA₀⟩ := hΦ_unif (ε / 2) (half_pos hε)
    refine ⟨A₀, fun B hB ↦ ?_⟩
    have hle : η_tail B ≤ ε / 2 :=
      csSup_le (hIcc_ne.image _) (by
        rintro _ ⟨t, ht, rfl⟩
        exact (hΦ_anti hB t ht).trans (hA₀ t ht))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nn B)]
    linarith
  -- Full-measure good slice set `G ⊆ Set.Ioo 0 T`
  set G : Set ℝ :=
    {t : ℝ | t ∈ Set.Ioo 0 T ∧
      (MemLp (u t) p' volume ∧ eLpNorm (u t) p' volume ≤ ENNReal.ofReal M) ∧
      (∀ m : ℕ, ∫ x, u t x * ζ_seq m x = F_weak m t) ∧
      (∀ A m : ℕ, ∫ x, arctanTrunc ((A : ℝ) + 1) (u t x) * ζ_seq m x = F_trunc A m t) ∧
      (p' ≠ ⊤ → ∀ A : ℕ,
        ∫ x, arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (u t x) = Φ_tail A t)}
  have hG_sub : G ⊆ Set.Ioo 0 T := fun _ ht ↦ ht.1
  have hG_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), t ∈ G := by
    have h4 : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∀ A m : ℕ, ∫ x, arctanTrunc ((A : ℝ) + 1) (u t x) * ζ_seq m x = F_trunc A m t :=
      ae_all_iff.mpr fun A ↦ ae_all_iff.mpr fun m ↦ hF_trunc_ae A m
    have h5 : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        p' ≠ ⊤ → ∀ A : ℕ,
          ∫ x, arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (u t x) = Φ_tail A t := by
      by_cases htop : p' = ⊤
      · exact ae_of_all _ fun _ hne ↦ absurd htop hne
      · exact (ae_all_iff.mpr (hΦ_ae htop)).mono fun _ h _ ↦ h
    exact (ae_restrict_mem measurableSet_Ioo).and
      (hMt.and ((ae_all_iff.mpr hF_weak_ae).and (h4.and h5)))
  have hG_closure : closure G = Set.Icc 0 T := closure_ae_subset_Ioo_eq_Icc hT hG_sub hG_ae
  -- For every `t₀ ∈ Set.Icc 0 T`, construct `u_ext t₀ ∈ L^{p'}` with `eLpNorm ≤ M` and pairings
  -- `∫ u_ext t₀ * ζ_seq m = F_weak m t₀`, plus an approximating sequence `t_seq t₀ k ∈ G → t₀`!
  have hseq_G : ∀ t₀ ∈ Set.Icc 0 T, ∃ s : ℕ → ℝ, (∀ k, s k ∈ G) ∧ Tendsto s atTop (𝓝 t₀) :=
    fun t₀ ht₀ ↦ mem_closure_iff_seq_limit.mp (hG_closure.symm ▸ ht₀)
  have hext_slice : ∀ t₀ ∈ Set.Icc 0 T,
      ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
        MemLp w p' volume ∧
        eLpNorm w p' volume ≤ ENNReal.ofReal M ∧
        (∀ m : ℕ, ∫ x, w x * ζ_seq m x = F_weak m t₀) := fun t₀ ht₀ ↦ by
    obtain ⟨s, hsG, hs_lim⟩ := hseq_G t₀ ht₀
    have hs_Icc : ∀ k, s k ∈ Set.Icc 0 T := fun k ↦ Ioo_subset_Icc_self (hsG k).1
    have hs_nhdsW : Tendsto s atTop (nhdsWithin t₀ (Set.Icc 0 T)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
        (Eventually.of_forall hs_Icc)
    -- Show `∫ u (s k) * ψ` converges for every `ψ ∈ C_c^∞(ℝ^d)` via `ζ_seq`!
    have hcauchy_ψ : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∃ L : ℝ, Tendsto (fun k ↦ ∫ x, u (s k) x * ψ x) atTop (𝓝 L) := fun ψ hψ_cd hψ_cs ↦ by
      -- Cauchy sequence in `ℝ` (which is complete)!
      have hcauchy_seq : CauchySeq (fun k ↦ ∫ x, u (s k) x * ψ x) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨R₁, _, happrox⟩ := hζ_dense ψ hψ_cd hψ_cs
        obtain ⟨R₂, hR₂⟩ := hψ_cs.isCompact.isBounded.subset_closedBall 0
        set R : ℝ := max R₁ R₂
        set V : ℝ := M *
          (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ^ (1 / p.toReal)
        set η : ℝ := (ε / 3) / (V + 1)
        have hη_pos : 0 < η := div_pos (by positivity) (by positivity)
        obtain ⟨m, hm_supp, hm_err⟩ := happrox η hη_pos
        have hdiff_supp : tsupport (fun x ↦ ζ_seq m x - ψ x) ⊆ closedBall 0 R :=
          (tsupport_sub _ _).trans (union_subset
            (hm_supp.trans (closedBall_subset_closedBall (le_max_left _ _)))
            (hR₂.trans (closedBall_subset_closedBall (le_max_right _ _))))
        have herr_k : ∀ k : ℕ,
            |(∫ x, u (s k) x * ζ_seq m x) - ∫ x, u (s k) x * ψ x| ≤ ε / 3 := fun k ↦ by
          have hi1 : Integrable (fun x ↦ u (s k) x * ζ_seq m x) volume :=
            (hsG k).2.1.1.integrable_mul
              ((hζ_reg m).1.continuous.memLp_of_hasCompactSupport (p := p) (hζ_reg m).2)
          have hi2 : Integrable (fun x ↦ u (s k) x * ψ x) volume :=
            (hsG k).2.1.1.integrable_mul
              (hψ_cd.continuous.memLp_of_hasCompactSupport (p := p) hψ_cs)
          rw [← integral_sub hi1 hi2,
            show (fun x ↦ u (s k) x * ζ_seq m x - u (s k) x * ψ x) =
              fun x ↦ u (s k) x * (ζ_seq m x - ψ x) from funext fun _ ↦ (mul_sub _ _ _).symm]
          calc |∫ x, u (s k) x * (ζ_seq m x - ψ x)|
              ≤ V * η := abs_integral_mul_le_of_tsupport_subset_closedBall hpp' hM0 hη_pos.le
                  (hsG k).2.1.2 ((hζ_reg m).1.continuous.sub hψ_cd.continuous)
                  hdiff_supp hm_err
            _ ≤ (V + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
            _ = ε / 3 := mul_div_cancel₀ _ (by positivity)
        have hm_lim : Tendsto (fun k ↦ ∫ x, u (s k) x * ζ_seq m x) atTop (𝓝 (F_weak m t₀)) := by
          have hc := ((hF_weak_cont m).continuousWithinAt ht₀).tendsto.comp hs_nhdsW
          exact hc.congr fun k ↦ ((hsG k).2.2.1 m).symm
        obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.mp hm_lim.cauchySeq (ε / 3) (by positivity)
        refine ⟨K₀, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
        have h1 := herr_k k₁
        have h2 := herr_k k₂
        have h3 : |(∫ x, u (s k₁) x * ζ_seq m x) - ∫ x, u (s k₂) x * ζ_seq m x| < ε / 3 := by
          simpa [Real.dist_eq] using hK₀ k₁ hk₁ k₂ hk₂
        rw [Real.dist_eq]
        calc |(∫ x, u (s k₁) x * ψ x) - ∫ x, u (s k₂) x * ψ x|
            = |((∫ x, u (s k₁) x * ζ_seq m x) - ∫ x, u (s k₂) x * ζ_seq m x) -
                ((∫ x, u (s k₁) x * ζ_seq m x) - ∫ x, u (s k₁) x * ψ x) +
                ((∫ x, u (s k₂) x * ζ_seq m x) - ∫ x, u (s k₂) x * ψ x)| := by ring_nf
          _ ≤ |(∫ x, u (s k₁) x * ζ_seq m x) - ∫ x, u (s k₂) x * ζ_seq m x| +
                |(∫ x, u (s k₁) x * ζ_seq m x) - ∫ x, u (s k₁) x * ψ x| +
                |(∫ x, u (s k₂) x * ζ_seq m x) - ∫ x, u (s k₂) x * ψ x| := by
              refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
              exact abs_sub _ _
          _ < ε / 3 + ε / 3 + ε / 3 := by linarith
          _ = ε := by ring
      exact cauchySeq_tendsto_of_complete hcauchy_seq
    rcases eq_or_lt_of_le hp'1 with hp'_eq | hp'_gt
    · -- Case `p' = 1`: apply `exists_memLp_one_of_forall_tendsto_integral_contDiff`!
      have hp'1_sym : p' = 1 := hp'_eq.symm
      subst hp'1_sym
      have hcauchy_trunc : ∀ (A : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
          ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∃ L : ℝ, Tendsto (fun k ↦ ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k) x) * ψ x)
            atTop (𝓝 L) := fun A ψ hψ_cd hψ_cs ↦ by
        have hA_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
        have hcauchy_seq :
            CauchySeq (fun k ↦ ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k) x) * ψ x) := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          obtain ⟨R₁, _, happrox⟩ := hζ_dense ψ hψ_cd hψ_cs
          obtain ⟨R₂, hR₂⟩ := hψ_cs.isCompact.isBounded.subset_closedBall 0
          set R : ℝ := max R₁ R₂
          set V : ℝ := M *
            (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ^ (1 / p.toReal)
          set η : ℝ := (ε / 3) / (V + 1)
          have hη_pos : 0 < η := div_pos (by positivity) (by positivity)
          obtain ⟨m, hm_supp, hm_err⟩ := happrox η hη_pos
          have hdiff_supp : tsupport (fun x ↦ ζ_seq m x - ψ x) ⊆ closedBall 0 R :=
            (tsupport_sub _ _).trans (union_subset
              (hm_supp.trans (closedBall_subset_closedBall (le_max_left _ _)))
              (hR₂.trans (closedBall_subset_closedBall (le_max_right _ _))))
          have htrunc_mem : ∀ k : ℕ,
              MemLp (fun x ↦ arctanTrunc ((A : ℝ) + 1) (u (s k) x)) 1 volume ∧
              eLpNorm (fun x ↦ arctanTrunc ((A : ℝ) + 1) (u (s k) x)) 1 volume ≤
                ENNReal.ofReal M := fun k ↦ by
            have hm_asm : AEStronglyMeasurable
                (fun x ↦ arctanTrunc ((A : ℝ) + 1) (u (s k) x)) volume :=
              (contDiff_arctanTrunc _).continuous.comp_aestronglyMeasurable
                (hsG k).2.1.1.aestronglyMeasurable
            have hle : eLpNorm (fun x ↦ arctanTrunc ((A : ℝ) + 1) (u (s k) x)) 1 volume ≤
                eLpNorm (u (s k)) 1 volume :=
              eLpNorm_mono_eNorm hm_asm fun x ↦ by
                rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal (abs_arctanTrunc_le_abs hA_pos.le _)
            exact ⟨memLp_iff.mpr ((hle.trans (hsG k).2.1.2).trans_lt ENNReal.ofReal_lt_top),
              hle.trans (hsG k).2.1.2⟩
          have herr_k : ∀ k : ℕ,
              |(∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k) x) * ζ_seq m x) -
                ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k) x) * ψ x| ≤ ε / 3 := fun k ↦ by
            have hi1 : Integrable (fun x ↦ arctanTrunc ((A : ℝ) + 1) (u (s k) x) * ζ_seq m x)
                volume :=
              (htrunc_mem k).1.integrable_mul
                ((hζ_reg m).1.continuous.memLp_of_hasCompactSupport (p := p) (hζ_reg m).2)
            have hi2 : Integrable (fun x ↦ arctanTrunc ((A : ℝ) + 1) (u (s k) x) * ψ x)
                volume :=
              (htrunc_mem k).1.integrable_mul
                (hψ_cd.continuous.memLp_of_hasCompactSupport (p := p) hψ_cs)
            rw [← integral_sub hi1 hi2,
              show (fun x ↦ arctanTrunc ((A : ℝ) + 1) (u (s k) x) * ζ_seq m x -
                  arctanTrunc ((A : ℝ) + 1) (u (s k) x) * ψ x) =
                fun x ↦ arctanTrunc ((A : ℝ) + 1) (u (s k) x) * (ζ_seq m x - ψ x) from
                funext fun _ ↦ (mul_sub _ _ _).symm]
            calc |∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k) x) * (ζ_seq m x - ψ x)|
                ≤ V * η := abs_integral_mul_le_of_tsupport_subset_closedBall hpp' hM0 hη_pos.le
                    (htrunc_mem k).2 ((hζ_reg m).1.continuous.sub hψ_cd.continuous)
                    hdiff_supp hm_err
              _ ≤ (V + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
              _ = ε / 3 := mul_div_cancel₀ _ (by positivity)
          have hm_lim : Tendsto
              (fun k ↦ ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k) x) * ζ_seq m x)
              atTop (𝓝 (F_trunc A m t₀)) := by
            have hc := ((hF_trunc_cont A m).continuousWithinAt ht₀).tendsto.comp hs_nhdsW
            exact hc.congr fun k ↦ ((hsG k).2.2.2.1 A m).symm
          obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.mp hm_lim.cauchySeq (ε / 3) (by positivity)
          refine ⟨K₀, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
          have h1 := herr_k k₁
          have h2 := herr_k k₂
          have h3 : |(∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₁) x) * ζ_seq m x) -
              ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₂) x) * ζ_seq m x| < ε / 3 := by
            simpa [Real.dist_eq] using hK₀ k₁ hk₁ k₂ hk₂
          rw [Real.dist_eq]
          calc |(∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₁) x) * ψ x) -
                  ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₂) x) * ψ x|
              = |((∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₁) x) * ζ_seq m x) -
                    ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₂) x) * ζ_seq m x) -
                  ((∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₁) x) * ζ_seq m x) -
                    ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₁) x) * ψ x) +
                  ((∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₂) x) * ζ_seq m x) -
                    ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₂) x) * ψ x)| := by ring_nf
            _ ≤ |(∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₁) x) * ζ_seq m x) -
                    ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₂) x) * ζ_seq m x| +
                  |(∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₁) x) * ζ_seq m x) -
                    ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₁) x) * ψ x| +
                  |(∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₂) x) * ζ_seq m x) -
                    ∫ x, arctanTrunc ((A : ℝ) + 1) (u (s k₂) x) * ψ x| := by
                refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
                exact abs_sub _ _
            _ < ε / 3 + ε / 3 + ε / 3 := by linarith
            _ = ε := by ring
        exact cauchySeq_tendsto_of_complete hcauchy_seq
      have hv_tail_one : ∀ A k : ℕ,
          ∫ x, arctanTailRenorm ((A : ℝ) + 1) (u (s k) x) ≤ η_tail A := fun A k ↦ by
        have heq_fn : (fun x ↦ arctanTailRenorm ((A : ℝ) + 1) (u (s k) x)) =
            fun x ↦ arctanTailRpowRenorm ((A : ℝ) + 1) (1 : ℝ≥0∞).toReal (u (s k) x) :=
          funext fun x ↦ by simp [arctanTailRpowRenorm_apply, arctanTailRenorm_apply]
        rw [heq_fn, (hsG k).2.2.2.2 ENNReal.one_ne_top A]
        exact hΦ_le_η A (s k) (hs_Icc k)
      obtain ⟨w, hw_mem, hw_bdd, hw_lim⟩ :=
        exists_memLp_one_of_forall_tendsto_integral_contDiff hM0
          (fun k ↦ (hsG k).2.1) hcauchy_ψ hcauchy_trunc hη_nn hη_lim hv_tail_one
      refine ⟨w, hw_mem, hw_bdd, fun m ↦ ?_⟩
      have h1 := hw_lim (ζ_seq m) (hζ_reg m).1 (hζ_reg m).2
      have h2 : Tendsto (fun k ↦ ∫ x, u (s k) x * ζ_seq m x) atTop (𝓝 (F_weak m t₀)) := by
        have hc := ((hF_weak_cont m).continuousWithinAt ht₀).tendsto.comp hs_nhdsW
        exact hc.congr fun k ↦ ((hsG k).2.2.1 m).symm
      exact tendsto_nhds_unique h1 h2
    · -- Case `1 < p' ≤ ⊤`: apply `exists_memLp_of_forall_tendsto_integral_contDiff`!
      obtain ⟨w, _, hw_mem, hw_bdd, hw_lim⟩ :=
        exists_memLp_of_forall_tendsto_integral_contDiff hp'_gt hM0
          (fun k ↦ (hsG k).2.1.2) hcauchy_ψ
      refine ⟨w, hw_mem, hw_bdd, fun m ↦ ?_⟩
      have h1 := hw_lim (ζ_seq m) (hζ_reg m).1 (hζ_reg m).2
      have h2 : Tendsto (fun k ↦ ∫ x, u (s k) x * ζ_seq m x) atTop (𝓝 (F_weak m t₀)) := by
        have hc := ((hF_weak_cont m).continuousWithinAt ht₀).tendsto.comp hs_nhdsW
        exact hc.congr fun k ↦ ((hsG k).2.2.1 m).symm
      exact tendsto_nhds_unique h1 h2
  -- Define `uRaw t` using `u t` on `G`, `hext_slice` on `Set.Icc 0 T \ G`, and `0` outside `[0, T]`
  let uRaw : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    @ite _ (t ∈ G) (Classical.propDecidable _) (u t)
      (if ht : t ∈ Set.Icc 0 T then (hext_slice t ht).choose else 0)
  have huRaw_eq_G : ∀ t ∈ G, uRaw t = u t := fun t ht ↦ by
    dsimp only [uRaw]
    cases Classical.propDecidable (t ∈ G) with
    | isFalse hnot => exact absurd ht hnot
    | isTrue _ => rfl
  have huRaw_ae_u : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), uRaw t = u t :=
    hG_ae.mono fun t ht ↦ huRaw_eq_G t ht
  have huRaw_not_G : ∀ t (ht : t ∈ Set.Icc 0 T), t ∉ G → uRaw t = (hext_slice t ht).choose :=
    fun t ht htG ↦ by
      dsimp only [uRaw]
      cases Classical.propDecidable (t ∈ G) with
      | isFalse _ => exact dite_eq_left_of_eq_true (eq_true ht)
      | isTrue hG => exact absurd hG htG
  have huRaw_mem : ∀ t ∈ Set.Icc 0 T,
      MemLp (uRaw t) p' volume ∧ eLpNorm (uRaw t) p' volume ≤ ENNReal.ofReal M := fun t ht ↦ by
    by_cases htG : t ∈ G
    · rw [huRaw_eq_G t htG]; exact htG.2.1
    · rw [huRaw_not_G t ht htG]
      exact ⟨(hext_slice t ht).choose_spec.1, (hext_slice t ht).choose_spec.2.1⟩
  have huRaw_pair_ζ : ∀ (m : ℕ), ∀ t ∈ Set.Icc 0 T,
      ∫ x, uRaw t x * ζ_seq m x = F_weak m t := fun m t ht ↦ by
    by_cases htG : t ∈ G
    · rw [huRaw_eq_G t htG]; exact htG.2.2.1 m
    · rw [huRaw_not_G t ht htG]; exact (hext_slice t ht).choose_spec.2.2 m
  -- Continuity of ALL `C_c^∞` spatial pairings of `uRaw` on `[0, T]`!
  have huRaw_cont : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContinuousOn (fun t ↦ ∫ x, uRaw t x * ψ x) (Set.Icc 0 T) :=
    fun ψ hψ_cd hψ_cs ↦
      continuousOn_pairing_of_dense_seq hpp' hM0 hζ_reg hζ_dense huRaw_mem
        (fun m ↦ (hF_weak_cont m).congr fun t ht ↦ huRaw_pair_ζ m t ht) hψ_cd hψ_cs
  -- Continuity of ALL Bregman spatial traces `t ↦ ∫ sqrtBregmanRenorm (uRaw t x) * ζ x` on `[0, T]`
  have huRaw_breg : ∀ ζ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
      ContinuousOn (fun t ↦ ∫ x, sqrtBregmanRenorm (uRaw t x) * ζ x) (Set.Icc 0 T) :=
    fun ζ hζ_cd hζ_cs ↦ by
      have htrace := exists_continuousOn_spatial_pairing_of_renorm hT hpp' hb_meas hDb_meas
        hb_lp hdiv_lp hu_meas hu_bdd contDiff_sqrtBregmanRenorm
        (fun _ ↦ ⟨1, zero_le_one, abs_deriv_sqrtBregmanRenorm_le⟩)
        (h_renorm_all sqrtBregmanRenorm contDiff_sqrtBregmanRenorm
          ⟨1, zero_le_one, abs_deriv_sqrtBregmanRenorm_le⟩) ζ hζ_cd hζ_cs
      obtain ⟨_, _, Fζ, hFζ_cont, hFζ_ae, hFζ_diff⟩ := htrace
      have heq_all := bregman_trace_eq_at_all_times hT hpp' hb_meas hDb_meas hb_loc hDb_loc
        hb_lp hDb_lp hb_weak hdiv_lp hu_meas hu_weak hM0
        (fun t ht ↦ (huRaw_mem t ht).2) huRaw_ae_u huRaw_cont hζ_cd hζ_cs hFζ_ae hFζ_diff
      exact hFζ_cont.congr fun t ht ↦ (heq_all t ht).symm
  -- Propagate uniform tail bound `∫ arctanTailRpowRenorm (A + 1) p'.toReal (uRaw t₀) ≤ η_tail A`
  -- from `G` to ALL `t₀ ∈ Set.Icc 0 T` via `tendstoInMeasure_of_bregman_trace_and_weak_cont`
  -- along a sequence `s k ∈ G → t₀` + Fatou's lemma!
  have huRaw_tail_all : p' ≠ ⊤ → ∀ (A : ℕ), ∀ t₀ ∈ Set.Icc 0 T,
      ∫ x, arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (uRaw t₀ x) ≤ η_tail A :=
    fun htop A t₀ ht₀ ↦ by
      have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp'1).ne'
      have hq1 : 1 ≤ p'.toReal := by simpa using ENNReal.toReal_mono htop hp'1
      have hA_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
      obtain ⟨s, hsG, hs_lim⟩ := hseq_G t₀ ht₀
      have hs_Icc : ∀ k, s k ∈ Set.Icc 0 T := fun k ↦ Ioo_subset_Icc_self (hsG k).1
      have hs_tail_G : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ k : ℕ,
          ∫ x, arctanTailRpowRenorm ((B : ℝ) + 1) p'.toReal (uRaw (s k) x) ≤ η :=
        fun η hη ↦ by
          obtain ⟨B, hB⟩ := (hη_lim.eventually (gt_mem_nhds hη)).exists
          refine ⟨B, fun k ↦ ?_⟩
          rw [huRaw_eq_G (s k) (hsG k), (hsG k).2.2.2.2 htop B]
          exact (hΦ_le_η B (s k) (hs_Icc k)).trans hB.le
      -- First prove `∫_{closedBall 0 R} ψ_A (uRaw t₀) ≤ η_tail A` for every `R : ℕ` by Fatou!
      have hball_le : ∀ R : ℕ,
          ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (uRaw t₀ x) ≤ η_tail A := fun R ↦ by
        set BR : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R
        have htend_BR := tendstoInMeasure_of_bregman_trace_and_weak_cont hpp' hM0 huRaw_mem
          huRaw_cont huRaw_breg ht₀ hs_Icc hs_lim (fun _ ↦ hs_tail_G) (isCompact_closedBall 0 R)
        obtain ⟨ns, _, hns_ae⟩ := htend_BR.exists_seq_tendsto_ae
        set ψA : ℝ → ℝ := arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal
        have hψA_cont : Continuous ψA := (contDiff_arctanTailRpowRenorm hA_pos hq1).continuous
        have hint_slice : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, MemLp g p' volume →
            Integrable (fun x ↦ ψA (g x)) volume := fun {g} hg_mem ↦ by
          have hrpow_int : Integrable (fun x ↦ |g x| ^ p'.toReal) volume := by
            simpa [Real.norm_eq_abs] using hg_mem.integrable_norm_rpow hp'0 htop
          exact hrpow_int.mono' (hψA_cont.comp_aestronglyMeasurable hg_mem.aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (arctanTailRpowRenorm_nonneg hA_pos.le _ _)]
              exact arctanTailRpowRenorm_le_abs_rpow hA_pos.le _ _)
        have hfatou_ae : ∀ᵐ x ∂volume.restrict BR,
            ENNReal.ofReal (ψA (uRaw t₀ x)) ≤
              liminf (fun j ↦ ENNReal.ofReal (ψA (uRaw (s (ns j)) x))) atTop := by
          filter_upwards [hns_ae] with x hx
          have hc : Tendsto (fun j ↦ ENNReal.ofReal (ψA (uRaw (s (ns j)) x))) atTop
              (𝓝 (ENNReal.ofReal (ψA (uRaw t₀ x)))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (hψA_cont.continuousAt.tendsto.comp hx)
          exact hc.liminf_eq.ge
        have hlint_le :
            ∫⁻ x in BR, ENNReal.ofReal (ψA (uRaw t₀ x)) ≤ ENNReal.ofReal (η_tail A) := by
          calc ∫⁻ x in BR, ENNReal.ofReal (ψA (uRaw t₀ x))
              ≤ ∫⁻ x in BR, liminf (fun j ↦ ENNReal.ofReal (ψA (uRaw (s (ns j)) x))) atTop :=
                lintegral_mono_ae hfatou_ae
            _ ≤ liminf (fun j ↦ ∫⁻ x in BR, ENNReal.ofReal (ψA (uRaw (s (ns j)) x))) atTop :=
                lintegral_liminf_le' fun j ↦
                  (hψA_cont.comp_aestronglyMeasurable
                    (huRaw_mem (s (ns j)) (hs_Icc (ns j))).1.aestronglyMeasurable
                    ).restrict.aemeasurable.ennreal_ofReal
            _ ≤ ENNReal.ofReal (η_tail A) := by
                refine liminf_le_of_frequently_le' (Eventually.frequently
                  (Eventually.of_forall fun j ↦ ?_))
                calc ∫⁻ x in BR, ENNReal.ofReal (ψA (uRaw (s (ns j)) x))
                    ≤ ∫⁻ x, ENNReal.ofReal (ψA (uRaw (s (ns j)) x)) :=
                      lintegral_mono' Measure.restrict_le_self le_rfl
                  _ = ENNReal.ofReal (∫ x, ψA (uRaw (s (ns j)) x)) :=
                      (ofReal_integral_eq_lintegral_ofReal
                        (hint_slice (huRaw_mem (s (ns j)) (hs_Icc (ns j))).1)
                        (ae_of_all _ fun _ ↦ arctanTailRpowRenorm_nonneg hA_pos.le _ _)).symm
                  _ ≤ ENNReal.ofReal (η_tail A) := by
                      refine ENNReal.ofReal_le_ofReal ?_
                      rw [huRaw_eq_G (s (ns j)) (hsG (ns j)),
                        (hsG (ns j)).2.2.2.2 htop A]
                      exact hΦ_le_η A (s (ns j)) (hs_Icc (ns j))
        have hint_t₀ := (hint_slice (huRaw_mem t₀ ht₀).1).integrableOn (s := BR)
        have hrew := ofReal_integral_eq_lintegral_ofReal hint_t₀
          (ae_of_all _ fun _ ↦ arctanTailRpowRenorm_nonneg hA_pos.le _ _)
        exact (ENNReal.ofReal_le_ofReal_iff (hη_nn A)).mp (hrew.trans_le hlint_le)
      -- Let `R → ∞` by dominated convergence on `ℝ^d`!
      set ψA : ℝ → ℝ := arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal
      have hψA_cont : Continuous ψA := (contDiff_arctanTailRpowRenorm hA_pos hq1).continuous
      have hint_t₀ : Integrable (fun x ↦ ψA (uRaw t₀ x)) volume := by
        have hrpow_int : Integrable (fun x ↦ |uRaw t₀ x| ^ p'.toReal) volume := by
          simpa [Real.norm_eq_abs] using (huRaw_mem t₀ ht₀).1.integrable_norm_rpow hp'0 htop
        exact hrpow_int.mono' (hψA_cont.comp_aestronglyMeasurable
          (huRaw_mem t₀ ht₀).1.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (arctanTailRpowRenorm_nonneg hA_pos.le _ _)]
            exact arctanTailRpowRenorm_le_abs_rpow hA_pos.le _ _)
      have hdct_R : Tendsto (fun R : ℕ ↦
          ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ψA (uRaw t₀ x))
          atTop (𝓝 (∫ x, ψA (uRaw t₀ x))) := by
        have heq_ind : ∀ R : ℕ,
            (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ψA (uRaw t₀ x)) =
              ∫ x, (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
                (fun y ↦ ψA (uRaw t₀ y)) x :=
          fun R ↦ (integral_indicator measurableSet_closedBall).symm
        simp_rw [heq_ind]
        refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψA (uRaw t₀ x)‖)
          (fun R ↦ hint_t₀.aestronglyMeasurable.indicator measurableSet_closedBall)
          hint_t₀.norm
          (fun R ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ x)
          (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_)
        filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with R hR
        have hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
          rw [mem_closedBall, dist_zero_right]
          exact (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hR)
        exact (Set.indicator_of_mem hxB (fun y ↦ ψA (uRaw t₀ y))).symm
      exact le_of_tendsto hdct_R (Eventually.of_forall hball_le)
  -- Final step: prove strong `C([0, T]; L^q(K))` continuity for ALL `1 ≤ q ≤ p'`, `q ≠ ⊤`!
  refine ⟨uRaw, fun t ht ↦ (huRaw_mem t ht).1, ⟨M, hM0, fun t ht ↦ (huRaw_mem t ht).2⟩,
    huRaw_ae_u, fun q hq1 hqp' hq_top K hK t₀ ht₀ ↦ ?_⟩
  rw [tendsto_nhdsWithin_iff_subtype ht₀]
  rw [tendsto_nhds_iff_seq_tendsto]
  intro s_sub hs_sub
  set s : ℕ → ℝ := fun n ↦ (s_sub n : ℝ)
  have hs_mem : ∀ n, s n ∈ Set.Icc 0 T := fun n ↦ (s_sub n).2
  have hs_lim : Tendsto s atTop (𝓝 t₀) := continuous_subtype_val.continuousAt.tendsto.comp hs_sub
  have hs_tail : p' ≠ ⊤ → ∀ η : ℝ, 0 < η → ∃ A : ℕ, ∀ n : ℕ,
      ∫ x, arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (uRaw (s n) x) ≤ η :=
    fun htop η hη ↦ by
      obtain ⟨A, hA⟩ := (hη_lim.eventually (gt_mem_nhds hη)).exists
      exact ⟨A, fun n ↦ (huRaw_tail_all htop A (s n) (hs_mem n)).trans hA.le⟩
  have htend_meas := tendstoInMeasure_of_bregman_trace_and_weak_cont hpp' hM0 huRaw_mem
    huRaw_cont huRaw_breg ht₀ hs_mem hs_lim
    (fun hp1_eq ↦ hs_tail (by rw [hp1_eq]; exact ENNReal.one_ne_top)) hK
  exact tendsto_eLpNorm_compact_of_tendstoInMeasure hq1 hqp' hq_top hM0
    (fun n ↦ huRaw_mem (s n) (hs_mem n)) (huRaw_mem t₀ ht₀) hs_tail hK htend_meas

end RawCurveStrongContinuity

end MeasureTheory.ContinuityTransportProof
