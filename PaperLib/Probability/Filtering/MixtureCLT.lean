module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.Filtering.ParticleCLT

import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Mixture-Perturbed Central Limit Theorem Stability and Particle Non-Vacuity Witnesses

This module proves weak-CLT stability under sub-$\sqrt{S}$ repeated-draw mixture perturbations
(including $r(S) = \lceil S^\alpha \rceil$ for $0 < \alpha < 1/2$, allowing zero asymptotic
variance $v = 0$), together with non-vacuity and sharpness witnesses for the multinomial
Feynman–Kac particle CLT and controlled-repetition mixtures under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.tendstoInDistribution_sqrt_mul_mixture_sub`,
  `ProbabilityTheory.tendsto_probabilityMeasure_sqrt_mul_mixture_sub`: weak-CLT stability under
  general sub-$\sqrt{S}$ contamination $r(S) / \sqrt{S - r(S)} \to 0$ (including zero variance
  $v = 0$).
- `ProbabilityTheory.tendstoInDistribution_sqrt_mul_ceil_rpow_mixture_sub`,
  `ProbabilityTheory.tendsto_probabilityMeasure_sqrt_mul_ceil_rpow_mixture_sub`: specialization
  to controlled-repetition power-law contamination $r(S) = \lceil S^\alpha \rceil$ for
  $0 < \alpha < 1/2$.
- `ProbabilityTheory.exists_pos_feynmanKacWeightedAsympVar_bool`: non-degenerate two-state
  Feynman–Kac witness with strictly positive asymptotic variances `feynmanKacAsympVar` and
  `feynmanKacWeightedAsympVar`.
- `ProbabilityTheory.not_tendsto_probabilityMeasure_sqrt_mul_ceil_half_mixture`: sharpness
  counterexample showing failure of convergence at the critical exponent $\alpha = 1/2$.
-/

@[expose] public section

open Filter MeasureTheory Real
open scoped ProbabilityTheory Topology

namespace ProbabilityTheory

section MixturePerturbedCLT

/-- **Mixture-Perturbed Central Limit Theorem Stability (`TendstoInDistribution` form)**:
if $\sqrt{N}(T_N - \mu) \xrightarrow{d} Z$ (allowing any limit law, including $\mathcal{N}(0, v)$
with $v = 0$ or $v > 0$), $r(S) < S$ eventually, $r(S) / \sqrt{S - r(S)} \to 0$, $p_S$ is
measure-preserving onto $P_{S - r(S)}$, and $|B_S(\omega)| \le C$ eventually, then
$\sqrt{S}(\frac{r(S)}{S} B_S + \frac{S - r(S)}{S} T_{S - r(S)}(p_S) - \mu) \xrightarrow{d} Z$. -/
theorem tendstoInDistribution_sqrt_mul_mixture_sub
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ωtilde : ℕ → Type*} [∀ S, MeasurableSpace (Ωtilde S)] {Ptilde : ∀ S, Measure (Ωtilde S)}
    [∀ S, IsProbabilityMeasure (Ptilde S)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ∀ N, Ω N → ℝ} {Z : Ω' → ℝ} {μ : ℝ} {r : ℕ → ℕ}
    {p : ∀ S, Ωtilde S → Ω (S - r S)} {B : ∀ S, Ωtilde S → ℝ} {C : ℝ}
    (hclt : TendstoInDistribution (fun N ω ↦ √((N : ℕ) : ℝ) * (T N ω - μ)) atTop Z P P')
    (hr_lt : ∀ᶠ S in atTop, r S < S)
    (hr_sub : Tendsto (fun S ↦ (r S : ℝ) / √(((S - r S : ℕ) : ℝ))) atTop (𝓝 0))
    (hp : ∀ S, MeasurePreserving (p S) (Ptilde S) (P (S - r S)))
    (hB_aem : ∀ S, AEMeasurable (B S) (Ptilde S))
    (hB_bdd : ∀ᶠ S in atTop, ∀ ω, |B S ω| ≤ C) :
    TendstoInDistribution
      (fun S ω ↦ √((S : ℕ) : ℝ) *
        (((r S : ℝ) / (S : ℝ)) * B S ω +
          (((S - r S : ℕ) : ℝ) / (S : ℝ)) * T (S - r S) (p S ω) - μ))
      atTop Z Ptilde P' := by
  have hrem_atTop : Tendsto (fun S ↦ S - r S) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    by_cases hb : b = 0
    · exact ⟨0, fun _ _ ↦ by omega⟩
    have hb_pos : 0 < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    have h2 := (tendsto_order.mp hr_sub).2 (1 : ℝ) zero_lt_one
    obtain ⟨S₀, hS₀⟩ :=
      (hr_lt.and (h2.and (eventually_ge_atTop (b ^ 2 + b)))).exists_forall_of_atTop
    refine ⟨S₀, fun S hS ↦ ?_⟩
    obtain ⟨hlt, hrat, hge⟩ := hS₀ S hS
    by_contra! hsm
    have hpos_rem : 0 < S - r S := Nat.sub_pos_of_lt hlt
    have hrem_le : ((S - r S : ℕ) : ℝ) ≤ b := by exact_mod_cast hsm.le
    have hb_le_sq : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    have hsqrt_le : √(((S - r S : ℕ) : ℝ)) ≤ b :=
      (Real.sqrt_le_sqrt (hrem_le.trans hb_le_sq)).trans_eq (Real.sqrt_sq hb_pos.le)
    have hr_lt_sqrt : (r S : ℝ) < √(((S - r S : ℕ) : ℝ)) :=
      (div_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos_rem))).mp hrat
    have hS_eq : (S : ℝ) = (r S : ℝ) + ((S - r S : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le hlt.le).symm
    have hS_ge_real : ((b : ℝ) ^ 2 + b) ≤ (S : ℝ) := by exact_mod_cast hge
    nlinarith
  let Y' : ∀ S : ℕ, Ωtilde S → ℝ := fun S ω ↦
    √(((S - r S : ℕ) : ℝ)) * (T (S - r S) (p S ω) - μ)
  have hY'_map_aem : ∀ S, AEMeasurable
      (fun ω ↦ √(((S - r S : ℕ) : ℝ)) * (T (S - r S) ω - μ))
      ((Ptilde S).map (p S)) := fun S ↦ by
    rw [(hp S).map_eq]; exact hclt.forall_aemeasurable (S - r S)
  have hY'_aem : ∀ S, AEMeasurable (Y' S) (Ptilde S) :=
    fun S ↦ (hY'_map_aem S).comp_aemeasurable (hp S).measurable.aemeasurable
  have hY'_clt : TendstoInDistribution Y' atTop Z Ptilde P' := by
    refine ⟨hY'_aem, hclt.aemeasurable_limit, ?_⟩
    refine (hclt.tendsto.comp hrem_atTop).congr fun S ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (P (S - r S)).map (fun ω ↦ √(((S - r S : ℕ) : ℝ)) * (T (S - r S) ω - μ)) =
      (Ptilde S).map (Y' S)
    rw [← (hp S).map_eq,
      AEMeasurable.map_map_of_aemeasurable (hY'_map_aem S) (hp S).measurable.aemeasurable]
    rfl
  have hr_sqrtS : Tendsto (fun S ↦ (r S : ℝ) / √((S : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hr_sub
    filter_upwards [hr_lt] with S hlt
    have hpos : (0 : ℝ) < ((S - r S : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr hpos)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le S (r S)))
  have hscale_lim : Tendsto (fun S ↦ √(((S - r S : ℕ) : ℝ) / (S : ℝ))) atTop (𝓝 1) := by
    have hr_div_S : Tendsto (fun S ↦ (r S : ℝ) / (S : ℝ)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun S : ℕ ↦ (√(S : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hmul : Tendsto (fun S ↦ ((r S : ℝ) / √(S : ℝ)) * (√(S : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using hr_sqrtS.mul hinv
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with S hS
      have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
      have hsqrt_pos : 0 < √(S : ℝ) := Real.sqrt_pos.mpr hSpos
      field_simp [hSpos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hSpos.le]
    have hquot : Tendsto (fun S ↦ ((S - r S : ℕ) : ℝ) / (S : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun S ↦ (1 : ℝ) - (r S : ℝ) / (S : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_div_S
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hr_lt] with S hS hrS
      have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
      rw [Nat.cast_sub hrS.le, sub_div, div_self hSpos.ne']
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hquot
    rwa [Real.sqrt_one] at hcomp
  have h1 : TendstoInDistribution
      (fun S ω ↦ Y' S ω * √(((S - r S : ℕ) : ℝ) / (S : ℝ))) atTop Z Ptilde P' := by
    have hs_prob : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun S ↦ (Ptilde S).real {ω | ε ≤ dist (√(((S - r S : ℕ) : ℝ) / (S : ℝ))) 1})
          atTop (𝓝 0) := fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hscale_lim.eventually (Metric.ball_mem_nhds 1 hε)] with S hS
      have hem : {ω : Ωtilde S | ε ≤ dist (√(((S - r S : ℕ) : ℝ) / (S : ℝ))) 1} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact Metric.mem_ball.mp hS
      rw [hem, measureReal_empty]
    simpa only [mul_one] using hY'_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (W := fun S (_ : Ωtilde S) ↦ √(((S - r S : ℕ) : ℝ) / (S : ℝ))) (c := (1 : ℝ))
      (g := fun q : ℝ × ℝ ↦ q.1 * q.2) (continuous_fst.mul continuous_snd)
      (fun _ ↦ aemeasurable_const) hs_prob
  let R : ∀ S : ℕ, Ωtilde S → ℝ := fun S ω ↦ ((r S : ℝ) / √(S : ℝ)) * (B S ω - μ)
  have hR_aem : ∀ S, AEMeasurable (R S) (Ptilde S) :=
    fun S ↦ ((hB_aem S).sub_const μ).const_mul _
  have hR_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun S ↦ (Ptilde S).real {ω | ε ≤ dist (R S ω) 0}) atTop (𝓝 0) := fun ε hε ↦ by
    let B0 : ℝ := |C| + |μ| + 1
    have hlim : Tendsto (fun S ↦ ((r S : ℝ) / √(S : ℝ)) * B0) atTop (𝓝 0) := by
      simpa only [zero_mul] using hr_sqrtS.mul_const B0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hB_bdd, hlim.eventually (gt_mem_nhds hε)] with S hBS hlt
    have hem : {ω : Ωtilde S | ε ≤ dist (R S ω) 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Real.dist_eq,
        sub_zero, R, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
      have hB_le : |B S ω - μ| ≤ B0 := by
        have htri := abs_sub (B S ω) μ; have hC_le := le_abs_self C; have := hBS ω
        dsimp only [B0]; linarith
      exact (mul_le_mul_of_nonneg_left hB_le
        (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).trans_lt hlt
    rw [hem, measureReal_empty]
  have h2 : TendstoInDistribution
      (fun S ω ↦ Y' S ω * √(((S - r S : ℕ) : ℝ) / (S : ℝ)) + R S ω) atTop Z Ptilde P' := by
    simpa only [add_zero] using h1.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (W := R) (c := (0 : ℝ)) (g := fun q : ℝ × ℝ ↦ q.1 + q.2) (continuous_fst.add continuous_snd)
      hR_aem hR_prob
  have hmix_aem : ∀ S, AEMeasurable (fun ω ↦ √((S : ℕ) : ℝ) *
      (((r S : ℝ) / (S : ℝ)) * B S ω +
        (((S - r S : ℕ) : ℝ) / (S : ℝ)) * T (S - r S) (p S ω) - μ))
      (Ptilde S) := fun S ↦ by
    rcases eq_or_ne (S - r S) 0 with h0 | hne
    · have hfn : (fun ω ↦ √((S : ℕ) : ℝ) * (((r S : ℝ) / (S : ℝ)) * B S ω +
          (((S - r S : ℕ) : ℝ) / (S : ℝ)) * T (S - r S) (p S ω) - μ)) =
          fun ω ↦ √((S : ℕ) : ℝ) * (((r S : ℝ) / (S : ℝ)) * B S ω - μ) := by ext ω; simp [h0]
      rw [hfn]; exact (((hB_aem S).const_mul _).sub_const _).const_mul _
    · have hpos : 0 < √(((S - r S : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
      have hTp : AEMeasurable (fun ω ↦ T (S - r S) (p S ω)) (Ptilde S) := by
        have h1 : (fun ω ↦ T (S - r S) (p S ω)) =
            fun ω ↦ (√(((S - r S : ℕ) : ℝ)))⁻¹ * Y' S ω + μ := by
          ext ω; dsimp [Y']; field_simp [hpos.ne']; ring
        rw [h1]; exact ((hY'_aem S).const_mul _).add_const _
      exact ((((hB_aem S).const_mul _).add (hTp.const_mul _)).sub_const _).const_mul _
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h2 hmix_aem fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hr_lt] with S hS hrS
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hsqrtS : 0 < √(S : ℝ) := Real.sqrt_pos.mpr hSpos
  have hsub_nn : (0 : ℝ) ≤ ((S - r S : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpt : ∀ ω, √((S : ℕ) : ℝ) * (((r S : ℝ) / (S : ℝ)) * B S ω +
      (((S - r S : ℕ) : ℝ) / (S : ℝ)) * T (S - r S) (p S ω) - μ) =
      Y' S ω * √(((S - r S : ℕ) : ℝ) / (S : ℝ)) + R S ω := fun ω ↦ by
    have hμ : μ = (((r S : ℝ) / S) + (((S - r S : ℕ) : ℝ) / S)) * μ := by
      rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hrS.le, div_self hSpos.ne', one_mul]
    have hsqrt_prod : √((S - r S : ℕ) : ℝ) * √(((S - r S : ℕ) : ℝ) / (S : ℝ)) =
        ((S - r S : ℕ) : ℝ) / √(S : ℝ) := by
      rw [Real.sqrt_div hsub_nn, ← mul_div_assoc, Real.mul_self_sqrt hsub_nn]
    have hS_sq : √(S : ℝ) ^ 2 = (S : ℝ) := Real.sq_sqrt hSpos.le
    dsimp [Y', R]
    calc √(S : ℝ) * (((r S : ℝ) / S) * B S ω + (((S - r S : ℕ) : ℝ) / S) * T (S - r S) (p S ω) - μ)
        = √(S : ℝ) * (((r S : ℝ) / S) * (B S ω - μ) +
            (((S - r S : ℕ) : ℝ) / S) * (T (S - r S) (p S ω) - μ)) := by nth_rw 1 [hμ]; ring_nf
      _ = ((r S : ℝ) * √(S : ℝ) / S) * (B S ω - μ) +
            (((S - r S : ℕ) : ℝ) * √(S : ℝ) / S) * (T (S - r S) (p S ω) - μ) := by ring
      _ = ((r S : ℝ) / √(S : ℝ)) * (B S ω - μ) +
            (((S - r S : ℕ) : ℝ) / √(S : ℝ)) * (T (S - r S) (p S ω) - μ) := by
          congr 2 <;> field_simp [hsqrtS.ne', hSpos.ne'] <;> rw [hS_sq]
      _ = √((S - r S : ℕ) : ℝ) * (T (S - r S) (p S ω) - μ) * √(((S - r S : ℕ) : ℝ) / (S : ℝ)) +
            ((r S : ℝ) / √(S : ℝ)) * (B S ω - μ) := by rw [← hsqrt_prod]; ring
  have hem : {ω : Ωtilde S | ε ≤ dist (√((S : ℕ) : ℝ) * (((r S : ℝ) / (S : ℝ)) * B S ω +
      (((S - r S : ℕ) : ℝ) / (S : ℝ)) * T (S - r S) (p S ω) - μ))
      (Y' S ω * √(((S - r S : ℕ) : ℝ) / (S : ℝ)) + R S ω)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hpt ω, dist_self]; exact hε
  rw [hem, measureReal_empty]

/-- **Mixture-Perturbed Central Limit Theorem Stability (`ProbabilityMeasure ℝ` weak-convergence
form)**, valid for any limit probability measure $L$ on $\mathbb{R}$ (including
$\mathcal{N}(0, v)$ with $v = 0$ or $v > 0$). -/
theorem tendsto_probabilityMeasure_sqrt_mul_mixture_sub
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ωtilde : ℕ → Type*} [∀ S, MeasurableSpace (Ωtilde S)] {Ptilde : ∀ S, Measure (Ωtilde S)}
    [∀ S, IsProbabilityMeasure (Ptilde S)]
    {T : ∀ N, Ω N → ℝ} {L : ProbabilityMeasure ℝ} {μ : ℝ} {r : ℕ → ℕ}
    {p : ∀ S, Ωtilde S → Ω (S - r S)} {B : ∀ S, Ωtilde S → ℝ} {C : ℝ}
    (hT_aem : ∀ N, AEMeasurable (T N) (P N))
    (hclt : Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨(P N).map (fun ω ↦ √((N : ℕ) : ℝ) * (T N ω - μ)),
        (Measure.isProbabilityMeasure_map_iff
          (((hT_aem N).sub_const μ).const_mul _)).mpr inferInstance⟩)
      atTop (𝓝 L))
    (hr_lt : ∀ᶠ S in atTop, r S < S)
    (hr_sub : Tendsto (fun S ↦ (r S : ℝ) / √(((S - r S : ℕ) : ℝ))) atTop (𝓝 0))
    (hp : ∀ S, MeasurePreserving (p S) (Ptilde S) (P (S - r S)))
    (hB_aem : ∀ S, AEMeasurable (B S) (Ptilde S))
    (hB_bdd : ∀ᶠ S in atTop, ∀ ω, |B S ω| ≤ C) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun S ↦ ⟨(Ptilde S).map (fun ω ↦ √((S : ℕ) : ℝ) *
        (((r S : ℝ) / (S : ℝ)) * B S ω +
          (((S - r S : ℕ) : ℝ) / (S : ℝ)) * T (S - r S) (p S ω) - μ)),
        (Measure.isProbabilityMeasure_map_iff (by
          have hTp_map : AEMeasurable (T (S - r S)) ((Ptilde S).map (p S)) := by
            rw [(hp S).map_eq]; exact hT_aem (S - r S)
          have hTp := hTp_map.comp_aemeasurable (hp S).measurable.aemeasurable
          exact ((((hB_aem S).const_mul _).add (hTp.const_mul _)).sub_const _).const_mul _)).mpr
          inferInstance⟩)
      atTop (𝓝 L) := by
  have htd : TendstoInDistribution (fun N ω ↦ √((N : ℕ) : ℝ) * (T N ω - μ))
      atTop (id : ℝ → ℝ) P (L : Measure ℝ) := by
    refine ⟨fun N ↦ ((hT_aem N).sub_const μ).const_mul _, measurable_id.aemeasurable, ?_⟩
    have hlim : (⟨(L : Measure ℝ).map (id : ℝ → ℝ), inferInstance⟩ : ProbabilityMeasure ℝ) = L :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    simpa only [hlim] using hclt
  have hmix := tendstoInDistribution_sqrt_mul_mixture_sub htd hr_lt hr_sub hp hB_aem hB_bdd
  have hlim : (⟨(L : Measure ℝ).map (id : ℝ → ℝ), inferInstance⟩ : ProbabilityMeasure ℝ) = L :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  simpa only [hlim] using hmix.tendsto

private lemma ceil_rpow_lt_and_sub_tendsto {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) :
    (∀ᶠ S : ℕ in atTop, ⌈(S : ℝ) ^ α⌉₊ < S) ∧
      Tendsto (fun S : ℕ ↦ (⌈(S : ℝ) ^ α⌉₊ : ℝ) / √(((S - ⌈(S : ℝ) ^ α⌉₊ : ℕ) : ℝ)))
        atTop (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ x ^ (α - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)
  have hS_rpow_div : Tendsto (fun S : ℕ ↦ (S : ℝ) ^ α / (S : ℝ)) atTop (𝓝 0) := by
    refine (hneg.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    change (S : ℝ) ^ (α - 1) = (S : ℝ) ^ α / (S : ℝ)
    rw [Real.rpow_sub hSpos, Real.rpow_one]
  have hceil_div_S : Tendsto (fun S : ℕ ↦ (⌈(S : ℝ) ^ α⌉₊ : ℝ) / (S : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun S : ℕ ↦ (S : ℝ) ^ α / (S : ℝ) + 1 / (S : ℝ)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun S : ℕ ↦ 1 / (S : ℝ)) atTop (𝓝 0) := by
        simp_rw [one_div]
        exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [add_zero] using hS_rpow_div.add hinv
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hSpos.le α)).le hSpos.le
  have hr_lt : ∀ᶠ S : ℕ in atTop, ⌈(S : ℝ) ^ α⌉₊ < S := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_order.mp hceil_div_S).2 (1 / 2 : ℝ) (by positivity)] with S hS hlt
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have hle : (⌈(S : ℝ) ^ α⌉₊ : ℝ) < (S : ℝ) := by
      have := (div_lt_iff₀ hSpos).mp hlt
      linarith
    exact_mod_cast hle
  refine ⟨hr_lt, ?_⟩
  have hneg2 : Tendsto (fun x : ℝ ↦ x ^ (α - 1 / 2)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - α)
  have hnum_sqrtS : Tendsto (fun S : ℕ ↦ (⌈(S : ℝ) ^ α⌉₊ : ℝ) / √(S : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun S : ℕ ↦ (S : ℝ) ^ (α - 1 / 2) + (√(S : ℝ))⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun S : ℕ ↦ (√(S : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hcomp : Tendsto (fun S : ℕ ↦ (S : ℝ) ^ (α - 1 / 2)) atTop (𝓝 0) :=
        hneg2.comp tendsto_natCast_atTop_atTop
      simpa only [add_zero] using hcomp.add hinv
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have hsqrt_eq : √(S : ℝ) = (S : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (S : ℝ)
    have hrpow_div : (S : ℝ) ^ α / √(S : ℝ) = (S : ℝ) ^ (α - 1 / 2) := by
      rw [hsqrt_eq, ← Real.rpow_sub hSpos]
    calc (⌈(S : ℝ) ^ α⌉₊ : ℝ) / √(S : ℝ)
        ≤ ((S : ℝ) ^ α + 1) / √(S : ℝ) := div_le_div_of_nonneg_right
          (Nat.ceil_lt_add_one (Real.rpow_nonneg hSpos.le α)).le (Real.sqrt_nonneg _)
      _ = (S : ℝ) ^ (α - 1 / 2) + (√(S : ℝ))⁻¹ := by rw [add_div, hrpow_div, ← one_div]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (by simpa only [mul_zero] using hnum_sqrtS.const_mul √2)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp hceil_div_S).2 (1 / 2 : ℝ) (by positivity), hr_lt] with S hS hhalf hlt
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hceil_le : (⌈(S : ℝ) ^ α⌉₊ : ℝ) ≤ (S : ℝ) / 2 := by
    have := (div_lt_iff₀ hSpos).mp hhalf
    linarith
  have hrem_ge : (S : ℝ) / 2 ≤ ((S - ⌈(S : ℝ) ^ α⌉₊ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlt.le]; linarith
  have hsqrt_rem_pos : 0 < √(((S - ⌈(S : ℝ) ^ α⌉₊ : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hsqrt_ge : √(S : ℝ) / √2 ≤ √(((S - ⌈(S : ℝ) ^ α⌉₊ : ℕ) : ℝ)) := by
    rw [← Real.sqrt_div hSpos.le]
    exact Real.sqrt_le_sqrt hrem_ge
  calc (⌈(S : ℝ) ^ α⌉₊ : ℝ) / √(((S - ⌈(S : ℝ) ^ α⌉₊ : ℕ) : ℝ))
      ≤ (⌈(S : ℝ) ^ α⌉₊ : ℝ) / (√(S : ℝ) / √2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (div_pos (Real.sqrt_pos.mpr hSpos) (Real.sqrt_pos.mpr zero_lt_two)) hsqrt_ge
    _ = √2 * ((⌈(S : ℝ) ^ α⌉₊ : ℝ) / √(S : ℝ)) := by
        rw [div_div_eq_mul_div, mul_comm _ √2, mul_div_assoc]

/-- **Controlled-Repetition Power-Law Mixture CLT (`TendstoInDistribution` form)**:
for every $0 < \alpha < 1/2$, replacing $r(S) = \lceil S^\alpha \rceil$ draws out of $S$ by any
uniformly bounded perturbation $B_S$ preserves the central limit theorem
$\sqrt{S}(M_S - \mu) \xrightarrow{d} Z$ (including degenerate variance $v = 0$). -/
theorem tendstoInDistribution_sqrt_mul_ceil_rpow_mixture_sub
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ωtilde : ℕ → Type*} [∀ S, MeasurableSpace (Ωtilde S)] {Ptilde : ∀ S, Measure (Ωtilde S)}
    [∀ S, IsProbabilityMeasure (Ptilde S)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ∀ N, Ω N → ℝ} {Z : Ω' → ℝ} {μ α : ℝ}
    {p : ∀ S, Ωtilde S → Ω (S - ⌈(S : ℝ) ^ α⌉₊)} {B : ∀ S, Ωtilde S → ℝ} {C : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2)
    (hclt : TendstoInDistribution (fun N ω ↦ √((N : ℕ) : ℝ) * (T N ω - μ)) atTop Z P P')
    (hp : ∀ S, MeasurePreserving (p S) (Ptilde S) (P (S - ⌈(S : ℝ) ^ α⌉₊)))
    (hB_aem : ∀ S, AEMeasurable (B S) (Ptilde S))
    (hB_bdd : ∀ᶠ S in atTop, ∀ ω, |B S ω| ≤ C) :
    TendstoInDistribution
      (fun S ω ↦ √((S : ℕ) : ℝ) *
        (((⌈(S : ℝ) ^ α⌉₊ : ℝ) / (S : ℝ)) * B S ω +
          (((S - ⌈(S : ℝ) ^ α⌉₊ : ℕ) : ℝ) / (S : ℝ)) * T (S - ⌈(S : ℝ) ^ α⌉₊) (p S ω) - μ))
      atTop Z Ptilde P' := by
  obtain ⟨hr_lt, hr_sub⟩ := ceil_rpow_lt_and_sub_tendsto hα0 hα
  exact tendstoInDistribution_sqrt_mul_mixture_sub hclt hr_lt hr_sub hp hB_aem hB_bdd

/-- **Controlled-Repetition Power-Law Mixture CLT (`ProbabilityMeasure ℝ` weak-convergence
form)** for $0 < \alpha < 1/2$. -/
theorem tendsto_probabilityMeasure_sqrt_mul_ceil_rpow_mixture_sub
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ωtilde : ℕ → Type*} [∀ S, MeasurableSpace (Ωtilde S)] {Ptilde : ∀ S, Measure (Ωtilde S)}
    [∀ S, IsProbabilityMeasure (Ptilde S)]
    {T : ∀ N, Ω N → ℝ} {L : ProbabilityMeasure ℝ} {μ α : ℝ}
    {p : ∀ S, Ωtilde S → Ω (S - ⌈(S : ℝ) ^ α⌉₊)} {B : ∀ S, Ωtilde S → ℝ} {C : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2)
    (hT_aem : ∀ N, AEMeasurable (T N) (P N))
    (hclt : Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨(P N).map (fun ω ↦ √((N : ℕ) : ℝ) * (T N ω - μ)),
        (Measure.isProbabilityMeasure_map_iff
          (((hT_aem N).sub_const μ).const_mul _)).mpr inferInstance⟩)
      atTop (𝓝 L))
    (hp : ∀ S, MeasurePreserving (p S) (Ptilde S) (P (S - ⌈(S : ℝ) ^ α⌉₊)))
    (hB_aem : ∀ S, AEMeasurable (B S) (Ptilde S))
    (hB_bdd : ∀ᶠ S in atTop, ∀ ω, |B S ω| ≤ C) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun S ↦ ⟨(Ptilde S).map (fun ω ↦ √((S : ℕ) : ℝ) *
        (((⌈(S : ℝ) ^ α⌉₊ : ℝ) / (S : ℝ)) * B S ω +
          (((S - ⌈(S : ℝ) ^ α⌉₊ : ℕ) : ℝ) / (S : ℝ)) * T (S - ⌈(S : ℝ) ^ α⌉₊) (p S ω) - μ)),
        (Measure.isProbabilityMeasure_map_iff (by
          have hTp_map : AEMeasurable (T (S - ⌈(S : ℝ) ^ α⌉₊)) ((Ptilde S).map (p S)) := by
            rw [(hp S).map_eq]; exact hT_aem _
          have hTp := hTp_map.comp_aemeasurable (hp S).measurable.aemeasurable
          exact ((((hB_aem S).const_mul _).add (hTp.const_mul _)).sub_const _).const_mul _)).mpr
          inferInstance⟩)
      atTop (𝓝 L) := by
  obtain ⟨hr_lt, hr_sub⟩ := ceil_rpow_lt_and_sub_tendsto hα0 hα
  exact tendsto_probabilityMeasure_sqrt_mul_mixture_sub hT_aem hclt hr_lt hr_sub hp hB_aem hB_bdd

end MixturePerturbedCLT

section Witnesses

private lemma measureEval_pos_of_pos_mix {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : IsBoundedMeasurable g) (hpos : ∀ x, 0 < g x) :
    0 < measureEval μ g := by
  rw [measureEval_apply]
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hg.integrable_finite).mpr ?_
  rw [show Function.support g = Set.univ from Set.eq_univ_of_forall fun x ↦ (hpos x).ne']
  simp

private lemma isBoundedMeasurable_sub_const_mix {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : IsBoundedMeasurable f) (c : ℝ) : IsBoundedMeasurable (fun x ↦ f x - c) := by
  rcases hf with ⟨hfm, B, hB⟩
  exact ⟨hfm.sub measurable_const, B + |c|, fun x ↦ (abs_sub _ _).trans (add_le_add (hB x) le_rfl)⟩

private lemma isBoundedMeasurable_sq_mix {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (fun x ↦ f x ^ 2) := by
  rcases hf with ⟨hfm, B, hB⟩
  exact ⟨hfm.pow_const 2, B ^ 2, fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg (f x)), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2⟩

private lemma measureEval_sq_sub_pos_of_ne_on_bool {ν : Measure Bool} [IsProbabilityMeasure ν]
    {φ : Bool → ℝ} (hφ : IsBoundedMeasurable φ) (hne : φ true ≠ φ false)
    (ht : 0 < ν {true}) (hf : 0 < ν {false}) :
    0 < measureEval ν (fun x ↦ (φ x - measureEval ν φ) ^ 2) := by
  let c := measureEval ν φ
  have hne_c : φ true - c ≠ 0 ∨ φ false - c ≠ 0 := by
    by_contra! h0; exact hne (by linarith [h0.1, h0.2])
  have hint :=
    (isBoundedMeasurable_sq_mix (isBoundedMeasurable_sub_const_mix hφ c)).integrable_finite
      (μ := ν)
  rw [measureEval_apply]
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint).mpr ?_
  rcases hne_c with htc | hfc
  · exact lt_of_lt_of_le ht (measure_mono (Set.singleton_subset_iff.mpr (pow_ne_zero 2 htc)))
  · exact lt_of_lt_of_le hf (measure_mono (Set.singleton_subset_iff.mpr (pow_ne_zero 2 hfc)))

/-- Non-vacuity witness on `Bool`: there exist a regular, uniformly mixing two-state Feynman–Kac
model `(η₀, M, G)` with non-constant transitions and potentials and a bounded measurable
observable `h : Bool → ℝ` such that both `feynmanKacAsympVar η₀ M G 1 h > 0` and
`feynmanKacWeightedAsympVar η₀ M G 1 h > 0`. -/
theorem exists_pos_feynmanKacWeightedAsympVar_bool :
    ∃ (η₀ : Measure Bool) (M : ∀ _ : ℕ, Kernel Bool Bool) (G : ∀ _ : ℕ, Bool → ℝ)
      (h : Bool → ℝ),
      IsRegularFeynmanKac (E := fun _ ↦ Bool) η₀ M G ∧
      IsBoundedMeasurable h ∧
      (M 0 false ≠ M 0 true) ∧ (G 0 false ≠ G 0 true) ∧
      0 < feynmanKacAsympVar (E := fun _ ↦ Bool) η₀ M G 1 h ∧
      0 < feynmanKacWeightedAsympVar (E := fun _ ↦ Bool) η₀ M G 1 h := by
  obtain ⟨η₀, M, G, hreg, hM_ne, hG_ne, hmix, _⟩ := exists_regular_uniform_feynmanKac_bool
  let h : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hh : IsBoundedMeasurable h :=
    ⟨measurable_of_countable _, 1, fun b ↦ by cases b <;> norm_num [h]⟩
  have := isProbabilityMeasure_feynmanKacFlow (E := fun _ ↦ Bool) hreg 0
  have := isProbabilityMeasure_feynmanKacFlow (E := fun _ ↦ Bool) hreg 1
  have := hreg.2.1 0
  have hGk := hreg.2.2.1 0
  have hz₀ : 0 < measureEval η₀ (G 0) := by
    have := hreg.1; exact measureEval_pos_of_pos_mix hGk (hreg.2.2.2 0)
  have hbg0 : IsProbabilityMeasure (boltzmannGibbs (G 0) η₀) := by
    have := hreg.1
    exact isProbabilityMeasure_boltzmannGibbs
      (fun b ↦ (hreg.2.2.2 0 b).le) hGk.integrable_finite hz₀
  have hflow1_pos : ∀ b : Bool, 0 < feynmanKacFlow (E := fun _ ↦ Bool) η₀ M G 1 {b} := fun b ↦ by
    have hb_other : ∃ y : Bool, 0 < M 0 y {b} := by
      by_contra! hall
      have h0 : ∀ x : Bool, M 0 x {b} = 0 := fun x ↦ le_antisymm (hall x) (by simp)
      have hne_all : ∀ x : Bool, M 0 x {!b} = 1 := fun x ↦ by
        have huniv : M 0 x Set.univ = 1 := measure_univ
        have hu : (Set.univ : Set Bool) = {b} ∪ {!b} := by ext z; cases b <;> cases z <;> simp
        rw [hu, measure_union (by cases b <;> simp) (MeasurableSet.singleton _), h0 x, zero_add]
          at huniv
        exact huniv
      have heq_M : M 0 false = M 0 true := by
        rw [Measure.ext_iff_singleton]
        intro z
        rcases Bool.eq_or_eq_not z b with rfl | hnb
        · rw [h0 false, h0 true]
        · rw [hnb, hne_all false, hne_all true]
      exact hM_ne heq_M
    obtain ⟨y, hy⟩ := hb_other
    have hdoeb : ∀ x : Bool, ENNReal.ofReal (1 / 3) * M 0 y {b} ≤ M 0 x {b} := fun x ↦ by
      have hd := hmix.2.2.2 0 x y {b} (MeasurableSet.singleton b)
      rwa [feynmanKacCompKernel_succ_self] at hd
    have hc_pos : 0 < ENNReal.ofReal (1 / 3) * M 0 y {b} :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hy.ne'
    rw [feynmanKacFlow_succ, feynmanKacFlow_zero, feynmanKacStep_def,
      Measure.bind_apply (MeasurableSet.singleton b) (Kernel.aemeasurable _)]
    calc 0 < ENNReal.ofReal (1 / 3) * M 0 y {b} := hc_pos
      _ = ∫⁻ _ : Bool, (ENNReal.ofReal (1 / 3) * M 0 y {b}) ∂boltzmannGibbs (G 0) η₀ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ x : Bool, M 0 x {b} ∂boltzmannGibbs (G 0) η₀ := lintegral_mono hdoeb
  have asymp_pos : ∀ {ψ : Bool → ℝ}, IsBoundedMeasurable ψ → ψ true ≠ ψ false →
      0 < feynmanKacAsympVar (E := fun _ ↦ Bool) η₀ M G 1 ψ := by
    intro ψ hψ hne
    rw [feynmanKacAsympVar_def, Finset.sum_range_succ]
    refine add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    have hself : (fun x ↦ (feynmanKacPredTestFun (E := fun _ ↦ Bool) η₀ M G 1 1 ψ x -
          measureEval (feynmanKacFlow (E := fun _ ↦ Bool) η₀ M G 1)
            (feynmanKacPredTestFun (E := fun _ ↦ Bool) η₀ M G 1 1 ψ)) ^ 2) =
        fun x ↦ ((ψ x - measureEval (feynmanKacFlow (E := fun _ ↦ Bool) η₀ M G 1) ψ) -
          measureEval (feynmanKacFlow (E := fun _ ↦ Bool) η₀ M G 1)
            (fun y ↦ ψ y - measureEval (feynmanKacFlow (E := fun _ ↦ Bool) η₀ M G 1) ψ)) ^ 2 := by
      ext x; simp [feynmanKacPredTestFun_self hreg 1 hψ]
    rw [hself]
    refine measureEval_sq_sub_pos_of_ne_on_bool (isBoundedMeasurable_sub_const_mix hψ _)
      (by intro heq; exact hne (by linarith)) (hflow1_pos true) (hflow1_pos false)
  refine ⟨η₀, M, G, h, hreg, hh, hM_ne, hG_ne,
    asymp_pos hh (by norm_num [h]), ?_⟩
  rw [feynmanKacWeightedAsympVar_def, feynmanKacReweightedAsympVar_def]
  let η₁ := feynmanKacFlow (E := fun _ ↦ Bool) η₀ M G 1
  have hG1_bm := hreg.2.2.1 1
  have hG1_pos := hreg.2.2.2 1
  have hz₁ : 0 < measureEval η₁ (G 1) := measureEval_pos_of_pos_mix hG1_bm hG1_pos
  let c₁ := measureEval (boltzmannGibbs (G 1) η₁) h
  let φ₁ : Bool → ℝ := fun x ↦ (G 1 x / measureEval η₁ (G 1)) * (h x - c₁)
  have hφ₁_bm : IsBoundedMeasurable φ₁ := by
    have hfn : φ₁ = fun x ↦ ((measureEval η₁ (G 1))⁻¹ * G 1 x) * (h x - c₁) := by
      ext x; dsimp [φ₁]; ring
    rw [hfn]; exact (hG1_bm.const_mul _).mul (isBoundedMeasurable_sub_const_mix hh c₁)
  have hc₁_bounds : 0 < c₁ ∧ c₁ < 1 := by
    rw [show c₁ = measureEval η₁ (fun x ↦ G 1 x * h x) / measureEval η₁ (G 1) from
      measureEval_boltzmannGibbs hG1_bm.1 (fun x ↦ (hG1_pos x).le) hz₁ h]
    have hsum_bool : ∀ f : Bool → ℝ, measureEval η₁ f =
        (η₁ {true}).toReal * f true + (η₁ {false}).toReal * f false := fun f ↦ by
      rw [measureEval_apply, integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp [Measure.real, smul_eq_mul]
    have hpt : 0 < (η₁ {true}).toReal :=
      ENNReal.toReal_pos (hflow1_pos true).ne' (measure_ne_top η₁ _)
    have hpf : 0 < (η₁ {false}).toReal :=
      ENNReal.toReal_pos (hflow1_pos false).ne' (measure_ne_top η₁ _)
    have hGt := hG1_pos true
    have hGf := hG1_pos false
    rw [hsum_bool (fun x ↦ G 1 x * h x), hsum_bool (G 1)]
    simp only [h, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
    exact ⟨div_pos (mul_pos hpt hGt) (by nlinarith),
      (div_lt_one (by nlinarith)).mpr (by nlinarith)⟩
  have hφ₁_ne : φ₁ true ≠ φ₁ false := by
    have hpos_t : 0 < φ₁ true :=
      mul_pos (div_pos (hG1_pos true) hz₁) (by dsimp [h]; linarith [hc₁_bounds.2])
    have hneg_f : φ₁ false < 0 :=
      mul_neg_of_pos_of_neg (div_pos (hG1_pos false) hz₁) (by dsimp [h]; linarith [hc₁_bounds.1])
    linarith
  exact asymp_pos hφ₁_bm hφ₁_ne

/-- **Sharpness of the $\alpha < 1/2$ threshold at the critical exponent $\alpha = 1/2$**:
at $r(S) = \lceil S^{1/2} \rceil$, even when $T_N \equiv 0$ satisfies $\sqrt{N}(T_N - 0)
\xrightarrow{d} \mathcal{N}(0, 0) = \delta_0$ and $B_S \equiv 1$ is bounded by $1$, the scaled
mixture $\sqrt{S}\bigl(\frac{\lceil S^{1/2} \rceil}{S} \cdot 1 +
\frac{S - \lceil S^{1/2} \rceil}{S} \cdot 0 - 0\bigr)$ fails to converge weakly to
$\mathcal{N}(0, 0)$. -/
theorem not_tendsto_probabilityMeasure_sqrt_mul_ceil_half_mixture :
    let P : ∀ _ : ℕ, Measure PUnit := fun _ ↦ Measure.dirac PUnit.unit
    let r : ℕ → ℕ := fun S ↦ ⌈(S : ℝ) ^ (1 / 2 : ℝ)⌉₊
    (∀ S, MeasurePreserving (fun _ : PUnit ↦ PUnit.unit) (P S) (P (S - r S))) ∧
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨(P N).map (fun _ ↦ √((N : ℕ) : ℝ) * ((0 : ℝ) - 0)),
        (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).mpr inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 0, inferInstance⟩) ∧
    ¬ Tendsto (β := ProbabilityMeasure ℝ)
      (fun S ↦ ⟨(P S).map (fun _ ↦ √((S : ℕ) : ℝ) *
        (((r S : ℝ) / (S : ℝ)) * (1 : ℝ) +
          (((S - r S : ℕ) : ℝ) / (S : ℝ)) * (0 : ℝ) - 0)),
        (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).mpr inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 0, inferInstance⟩) := by
  intro P r
  refine ⟨fun _ ↦ ⟨measurable_const, Measure.map_const _ _ |>.trans (by simp [P])⟩, ?_, ?_⟩
  · refine tendsto_const_nhds.congr fun N ↦ ProbabilityMeasure.toMeasure_injective ?_
    simp [P, gaussianReal_zero_var]
  · intro htend
    have hcf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp htend) 1
    have hlim0 : charFun (gaussianReal 0 0) 1 = 1 := by
      rw [gaussianReal_zero_var, charFun_dirac]; simp
    change Tendsto _ atTop (𝓝 (charFun (gaussianReal 0 0) 1)) at hcf
    rw [hlim0] at hcf
    let c : ℕ → ℝ := fun S ↦
      √((S : ℕ) : ℝ) * (((r S : ℝ) / (S : ℝ)) * 1 + (((S - r S : ℕ) : ℝ) / (S : ℝ)) * 0 - 0)
    have hmap : ∀ S, (P S).map (fun _ ↦ c S) = Measure.dirac (c S) := fun S ↦ by
      simp [P]
    have hc_lim : Tendsto c atTop (𝓝 1) := by
      have hlow : ∀ᶠ S : ℕ in atTop, (1 : ℝ) ≤ c S := by
        filter_upwards [eventually_ge_atTop 1] with S hS
        have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
        have hsqrt_pos : 0 < √(S : ℝ) := Real.sqrt_pos.mpr hSpos
        have hr_ge : √(S : ℝ) ≤ (r S : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact Nat.le_ceil _
        dsimp [c]
        rw [mul_one, mul_zero, add_zero, sub_zero]
        calc (1 : ℝ) = √(S : ℝ) * (√(S : ℝ) / (S : ℝ)) := by
              field_simp [hSpos.ne', hsqrt_pos.ne']; exact (Real.sq_sqrt hSpos.le).symm
          _ ≤ √(S : ℝ) * ((r S : ℝ) / (S : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr_ge hSpos.le) hsqrt_pos.le
      have hupp : Tendsto (fun S : ℕ ↦ (1 : ℝ) + (√(S : ℝ))⁻¹) atTop (𝓝 1) := by
        have hinv : Tendsto (fun S : ℕ ↦ (√(S : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp hlow ?_
      filter_upwards [eventually_ge_atTop 1] with S hS
      have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
      have hsqrt_pos : 0 < √(S : ℝ) := Real.sqrt_pos.mpr hSpos
      have hr_le : (r S : ℝ) ≤ √(S : ℝ) + 1 := by
        rw [Real.sqrt_eq_rpow]
        exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hSpos.le _)).le
      dsimp [c]
      rw [mul_one, mul_zero, add_zero, sub_zero]
      calc √(S : ℝ) * ((r S : ℝ) / (S : ℝ))
          ≤ √(S : ℝ) * ((√(S : ℝ) + 1) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr_le hSpos.le) hsqrt_pos.le
        _ = 1 + (√(S : ℝ))⁻¹ := by
            field_simp [hSpos.ne', hsqrt_pos.ne']
            rw [Real.sq_sqrt hSpos.le]
    have hexp_lim : Tendsto (fun S ↦ Complex.exp ((c S : ℂ) * Complex.I)) atTop
        (𝓝 (Complex.exp Complex.I)) := by
      have h1 : Tendsto (fun S ↦ (c S : ℂ) * Complex.I) atTop (𝓝 ((1 : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.tendsto 1 |>.comp hc_lim).mul_const Complex.I
      rw [one_mul] at h1
      exact (Complex.continuous_exp.tendsto Complex.I).comp h1
    have hcf_exp : Tendsto (fun S ↦ Complex.exp ((c S : ℂ) * Complex.I)) atTop (𝓝 1) := by
      refine hcf.congr fun S ↦ ?_
      change charFun ((P S).map (fun _ ↦ c S)) 1 = Complex.exp ((c S : ℂ) * Complex.I)
      rw [hmap S, charFun_dirac]
      simp
    have heq : Complex.exp Complex.I = 1 := tendsto_nhds_unique hexp_lim hcf_exp
    have him : (Complex.exp ((1 : ℝ) * Complex.I)).im = Real.sin 1 :=
      Complex.exp_ofReal_mul_I_im 1
    simp only [Complex.ofReal_one, one_mul, heq, Complex.one_im] at him
    have hsin : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    linarith

end Witnesses

end ProbabilityTheory
