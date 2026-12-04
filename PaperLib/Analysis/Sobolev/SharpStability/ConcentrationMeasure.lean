module

public import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness
public import TauCeti.Analysis.Sobolev.D1p0.Dilation
public import TauCeti.Analysis.Sobolev.D1p0.Translation
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

import PaperLib.Analysis.Sobolev.SharpStability.ReverseHolderAtomic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lévy Concentration Normalization and Lions's Measure Inequalities in `D^{1,p}_0`

This module establishes the first two pillars of Lions's (1985) concentration-compactness
principle for minimizing sequences of the sharp Sobolev inequality in the homogeneous Sobolev
space `D^{1,p}_0(E)` over a finite-dimensional real inner product space `E` with an additive Haar
measure `μ`:

1. **Lévy concentration-function normalization**:
   any unit-`L^{p*}` element `u ∈ D^{1,p}_0(E)` can be translated and dilated (`D1p0.translate`,
   `D1p0.dilate`) into `v` with the same `L^{p*}` and gradient norms such that
   `1 / 4 ≤ ∫_{B(0, 1)} |v|^{p*} ∂μ` and `∫_{B(z, 1)} |v|^{p*} ∂μ ≤ 1 / 2` for every `z ∈ E`
   (`TauCeti.D1p0.exists_translate_dilate_concentration_normalized`).
2. **Lions's four concentration-compactness measure inequalities**:
   for a weakly convergent sequence `v_k ⇀ v₀` in `D^{1,p}_0(E)` with `‖v_k‖_{p*} = 1`,
   `‖∇ v_k‖_p → S⁻¹`, and vague limits `|v_k|^{p*} dμ ⇀ ν`, `|∇ v_k|^p dμ ⇀ μ`:
   * **Inequality (I)** (`TauCeti.excess_measure_diffusePart_eq_zero_of_contDiff_reverseHolder`):
     any finite measure satisfying a smooth compactly supported reverse Hölder inequality with
     exponents `p < p*` is purely atomic;
   * **Inequality (II)** (`TauCeti.singleton_rpow_le_of_sharpSobolev_local`):
     every point mass satisfies `(ν' {x₀})^(p/p*) ≤ S^p μ({x₀})`;
   * **Inequality (III)** (`TauCeti.norm_rpow_add_tsum_atoms_le_measure_univ`):
     mutual singularity of diffuse weak gradient energy and atoms yields
     `‖v₀‖^p + ∑_x S^(-p) (ν' {x})^(p/p*) ≤ μ(E)`;
   * **Inequality (IV)** (`TauCeti.escape_infinity_rpow_le`):
     mass escaping at infinity satisfies `(1 - ν(E))^(p/p*) ≤ S^p (S^(-p) - μ(E))`.

## Main declarations

* `TauCeti.D1p0.exists_translate_dilate_concentration_normalized`: Lévy concentration
  normalization by translation and dilation in `D^{1,p}_0(E)`.
* `TauCeti.tendsto_eLpNorm_smul_gradient_toReal`: convergence of `‖f_k • ∇ψ‖_{L^p(μ)}` from
  local `L^p(tsupport ψ)` convergence.
* `TauCeti.excess_measure_diffusePart_eq_zero_of_contDiff_reverseHolder`: purely atomic structure
  of excess measures satisfying smooth compactly supported reverse Hölder inequalities.
* `TauCeti.singleton_rpow_le_of_sharpSobolev_local`: sharp local point-mass inequality.
* `TauCeti.norm_rpow_add_tsum_atoms_le_measure_univ`: superadditivity of weak limit gradient
  energy and atomic masses.
* `TauCeti.escape_infinity_rpow_le`: sharp concentration-compactness inequality at infinity.
* `TauCeti.concentrationMeasure_dirac_witness`: concrete `[Nontrivial]` non-vacuity witness on
  `EuclideanSpace ℝ (Fin 3)`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient NNReal Pointwise

namespace TauCeti

/-! ### 1. Lévy concentration-function normalization in `D^{1,p}_0(E)` -/

section ConcentrationNormalization

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Continuity and boundary values of the Lévy concentration function
`r ↦ ⨆ y : E, ∫ x in ball y r, g x ∂mu` for a nonnegative integrable function `g : E → ℝ`
with `∫ x, g x ∂mu = 1`. -/
private theorem exists_radius_center_concentration_bounds
    [Nontrivial E] {g : E → ℝ} (hg : Integrable g mu) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x ∂mu = 1) :
    ∃ (r : ℝ) (y : E), 0 < r ∧
      (1 / 4 : ℝ) ≤ ∫ x in ball y r, g x ∂mu ∧
      ∀ z : E, ∫ x in ball z r, g x ∂mu ≤ 1 / 2 := by
  let Q : ℝ → ℝ := fun r ↦ ⨆ y : E, ∫ x in ball y r, g x ∂mu
  have hle1 (z : E) (r : ℝ) : ∫ x in ball z r, g x ∂mu ≤ 1 := by
    rw [← hg1]
    exact setIntegral_le_integral hg (Eventually.of_forall hg0)
  have hbdd (r : ℝ) : BddAbove (range fun y : E ↦ ∫ x in ball y r, g x ∂mu) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact hle1 y r⟩
  have hQ0 : Q 0 = 0 := by
    simp only [Q, ball_zero, Measure.restrict_empty, integral_zero_measure]
    exact ciSup_const
  have hQ_lim : Tendsto Q atTop (𝓝 1) := by
    have hball_nat : Tendsto (fun m : ℕ ↦ ∫ x in ball (0 : E) (m : ℝ), g x ∂mu) atTop (𝓝 1) := by
      rw [← hg1]
      have h1 := tendsto_integral_of_dominated_convergence (fun x ↦ g x)
        (F := fun (m : ℕ) x ↦ (ball (0 : E) (m : ℝ)).indicator g x)
        (fun m ↦ hg.aestronglyMeasurable.indicator measurableSet_ball) hg
        (fun m ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ ball (0 : E) (m : ℝ)
          · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (hg0 x)]
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact hg0 x)
        (Eventually.of_forall fun x ↦ by
          obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
          have hx : x ∈ ball (0 : E) (m : ℝ) := by
            rw [mem_ball_zero_iff]
            exact hm₀.trans_le (Nat.cast_le.mpr hm)
          dsimp only
          rw [Set.indicator_of_mem hx])
      refine h1.congr fun m ↦ ?_
      rw [integral_indicator measurableSet_ball]
    have hQ_mono : Monotone Q := fun a b hab ↦
      ciSup_mono (hbdd b) fun y ↦ setIntegral_mono_set hg.integrableOn
        (Eventually.of_forall hg0) (Eventually.of_forall (ball_subset_ball hab))
    refine tendsto_atTop_nhds.mpr fun U hU1 hU_open ↦ ?_
    obtain ⟨ε, hε, hIoo⟩ := Metric.isOpen_iff.mp hU_open 1 hU1
    obtain ⟨m, hm⟩ := (hball_nat.eventually (Ioi_mem_nhds (sub_lt_self 1 hε))).exists
    refine ⟨(m : ℝ), fun r hr ↦ hIoo ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (ciSup_le fun y ↦ hle1 y r))]
    have hQm : ∫ x in ball (0 : E) (m : ℝ), g x ∂mu ≤ Q r :=
      (le_ciSup (hbdd (m : ℝ)) (0 : E)).trans (hQ_mono hr)
    linarith
  have hQ_cont : ContinuousOn Q (Ici (0 : ℝ)) := by
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    obtain ⟨δ_m, hδm_pos, hδm⟩ := exists_pos_setIntegral_lt_of_integrable hg hg0 (half_pos hε)
    have hvol_pos : (0 : ℝ≥0∞) < mu (ball (0 : E) 1) := measure_ball_pos mu 0 one_pos
    have hvol_fin : mu (ball (0 : E) 1) ≠ ⊤ := isBounded_ball.measure_lt_top.ne
    have hvol_real_pos : 0 < (mu (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos hvol_pos.ne' hvol_fin
    have hpow_cont : Continuous (fun t : ℝ ↦ (max t 0) ^ finrank ℝ E) :=
      (continuous_id.max continuous_const).pow _
    have hη_pos : 0 < (min δ_m 1).toReal / (mu (ball (0 : E) 1)).toReal := by
      have hmin_pos : (0 : ℝ≥0∞) < min δ_m 1 := lt_min hδm_pos one_pos
      have hmin_fin : min δ_m 1 ≠ ⊤ := (min_le_right _ _ |>.trans_lt ENNReal.one_lt_top).ne
      exact div_pos (ENNReal.toReal_pos hmin_pos.ne' hmin_fin) hvol_real_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hpow_cont.continuousAt (x := r)) _ hη_pos
    refine ⟨δ, hδ_pos, fun s hs hrs ↦ ?_⟩
    have hr0 : 0 ≤ r := hr
    have hs0 : 0 ≤ s := hs
    have hpow_lt : |s ^ finrank ℝ E - r ^ finrank ℝ E| <
        (min δ_m 1).toReal / (mu (ball (0 : E) 1)).toReal := by
      have h1 := hδ hrs
      rwa [Real.dist_eq, max_eq_left hs0, max_eq_left hr0] at h1
    have hQ_step : ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
        b ^ finrank ℝ E - a ^ finrank ℝ E < (min δ_m 1).toReal / (mu (ball (0 : E) 1)).toReal →
        |Q b - Q a| < ε := by
      intro a b ha hab hba
      have hQ_mono : Q a ≤ Q b :=
        ciSup_mono (hbdd b) fun y ↦ setIntegral_mono_set hg.integrableOn
          (Eventually.of_forall hg0) (Eventually.of_forall (ball_subset_ball hab))
      have hdiff_le : ∀ y : E, ∫ x in ball y b, g x ∂mu - ∫ x in ball y a, g x ∂mu ≤ ε / 2 := by
        intro y
        have hsub : ball y a ⊆ ball y b := ball_subset_ball hab
        have hsplit : ∫ x in ball y b, g x ∂mu - ∫ x in ball y a, g x ∂mu =
            ∫ x in ball y b \ ball y a, g x ∂mu := by
          have h1 := setIntegral_union
            (disjoint_sdiff_self_right : Disjoint (ball y a) (ball y b \ ball y a))
            (measurableSet_ball.diff measurableSet_ball) hg.integrableOn hg.integrableOn
          rw [union_sdiff_cancel hsub] at h1
          linarith
        rw [hsplit]
        refine (hδm _ (measurableSet_ball.diff measurableSet_ball) ?_).le
        rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet
            isBounded_ball.measure_lt_top.ne,
          Measure.addHaar_ball mu y (ha.trans hab), Measure.addHaar_ball mu y ha,
          ← ENNReal.sub_mul (fun _ _ ↦ hvol_fin),
          ← ENNReal.ofReal_sub _ (pow_nonneg ha _)]
        have hle_min : ENNReal.ofReal (b ^ finrank ℝ E - a ^ finrank ℝ E) * mu (ball (0 : E) 1) <
            min δ_m 1 := by
          have h1 : (b ^ finrank ℝ E - a ^ finrank ℝ E) * (mu (ball (0 : E) 1)).toReal <
              (min δ_m 1).toReal := (lt_div_iff₀ hvol_real_pos).mp hba
          have hmin_fin : min δ_m 1 ≠ ⊤ := (min_le_right _ _ |>.trans_lt ENNReal.one_lt_top).ne
          rw [← ENNReal.ofReal_toReal hvol_fin, ← ENNReal.ofReal_mul (sub_nonneg.mpr
            (pow_le_pow_left₀ ha hab _)), ← ENNReal.ofReal_toReal hmin_fin]
          exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (lt_min hδm_pos one_pos).ne'
            hmin_fin) |>.mpr h1
        exact hle_min.trans_le (min_le_left _ _)
      have hQb_le : Q b ≤ Q a + ε / 2 := ciSup_le fun y ↦ by
        have h1 := le_ciSup (hbdd a) y
        have h2 := hdiff_le y
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hQ_mono)]
      linarith
    rw [Real.dist_eq]
    rcases le_total r s with hrs_le | hsr_le
    · refine hQ_step r s hr0 hrs_le ?_
      rwa [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr0 hrs_le _))] at hpow_lt
    · rw [abs_sub_comm]
      refine hQ_step s r hs0 hsr_le ?_
      rw [abs_sub_comm] at hpow_lt
      rwa [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs0 hsr_le _))] at hpow_lt
  obtain ⟨R, hR_pos, hQR⟩ : ∃ R : ℝ, 0 < R ∧ (1 / 2 : ℝ) < Q R := by
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hQ_lim.eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    exact ⟨max R₀ 1, by positivity, hR₀ _ (le_max_left _ _)⟩
  obtain ⟨r, hr_mem, hQr⟩ := intermediate_value_Icc hR_pos.le
    (hQ_cont.mono fun t ht ↦ ht.1) ⟨by rw [hQ0]; norm_num, hQR.le⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h0 ↦ by
    rw [← h0, hQ0] at hQr; norm_num at hQr
  obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup (by linarith : (1 / 4 : ℝ) < Q r)
  exact ⟨r, y, hr_pos, hy.le, fun z ↦ hQr ▸ le_ciSup (hbdd r) z⟩

/-- **Lévy concentration-function normalization in `D^{1,p}_0(E)`**:
for any `u ∈ D^{1,p}_0(E)` with `‖D1p0.sobolevEmbeddingL hexp u‖ = 1` (`1 < p < ∞`,
`pstar⁻¹ + n⁻¹ = p⁻¹`, `pstar ≠ ⊤`), there exist a dilation factor `r > 0` and a translation
vector `y ∈ E` such that `v := D1p0.dilate mu p r hr (D1p0.translate mu p y u)` satisfies
`‖D1p0.sobolevEmbeddingL hexp v‖ = 1`, `‖v‖ = ‖u‖`,
`1 / 4 ≤ ∫_{B(0, 1)} |v|^{p*} ∂mu`, and `∀ z ∈ E, ∫_{B(z, 1)} |v|^{p*} ∂mu ≤ 1 / 2`. -/
theorem D1p0.exists_translate_dilate_concentration_normalized {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : D1p0 mu ⊤ p} (hu_norm : ‖D1p0.sobolevEmbeddingL hexp u‖ = 1) :
    ∃ (r : ℝ) (hr : 0 < r) (y : E),
      let v := D1p0.dilate mu p r hr (D1p0.translate mu p y u)
      ‖D1p0.sobolevEmbeddingL hexp v‖ = 1 ∧
      ‖v‖ = ‖u‖ ∧
      (1 / 4 : ℝ) ≤ ∫ x in ball (0 : E) 1,
        |(D1p0.sobolevEmbeddingL hexp v : E → ℝ) x| ^ pstar.toReal ∂mu ∧
      ∀ z : E, ∫ x in ball z 1,
        |(D1p0.sobolevEmbeddingL hexp v : E → ℝ) x| ^ pstar.toReal ∂mu ≤ 1 / 2 := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, hpstar0, -, hn_pos, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hp hpstar hexp
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn_pos
  have hq0_pos : 0 < pstar.toReal := (zero_lt_one.trans hp_real).trans hp_lt_pstar_real
  let f₀ : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp u)
  let g : E → ℝ := fun x ↦ |f₀ x| ^ pstar.toReal
  have hg_int : Integrable g mu := by
    have hm : MemLp f₀ pstar mu := by
      have h : MemLp f₀ pstar (mu.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    simpa only [g, Real.norm_eq_abs] using hm.integrable_norm_rpow hpstar0 hpstar
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hg1 : ∫ x, g x ∂mu = 1 := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar (D1p0.sobolevEmbeddingL hexp u)
    have h1' : ∫ x, ‖f₀ x‖ ^ pstar.toReal ∂mu = ‖D1p0.sobolevEmbeddingL hexp u‖ ^ pstar.toReal := by
      rw [← h1]
      change _ = ∫ x, ‖f₀ x‖ ^ pstar.toReal ∂(mu.restrict (⊤ : Opens E))
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [hu_norm, Real.one_rpow] at h1'
    simpa only [g, Real.norm_eq_abs] using h1'
  obtain ⟨R, y, hR_pos, hR_ge, hR_le⟩ :=
    exists_radius_center_concentration_bounds (mu := mu) hg_int hg0 hg1
  have hr_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  refine ⟨R⁻¹, hr_pos, y, ?_⟩
  intro v
  have hv_emb : D1p0.sobolevEmbeddingL hexp v =
      (mu.restrict (⊤ : Opens E)).dilateLp pstar R⁻¹ hr_pos
        ((mu.restrict (⊤ : Opens E)).translateLp pstar y (D1p0.sobolevEmbeddingL hexp u)) := by
    simp only [v, D1p0.sobolevEmbeddingL_dilate hpstar hexp hr_pos,
      D1p0.sobolevEmbeddingL_translate hpstar hexp y]
  have hv_emb_norm : ‖D1p0.sobolevEmbeddingL hexp v‖ = 1 := by
    rw [hv_emb, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hu_norm]
  have hv_norm : ‖v‖ = ‖u‖ := by
    dsimp only [v]; rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hv_ball (z : E) :
      ∫ x in ball z 1, |(D1p0.sobolevEmbeddingL hexp v : E → ℝ) x| ^ pstar.toReal ∂mu =
        ∫ x in ball (R • z + y) R, g x ∂mu := by
    let f_v : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp v)
    let f_tr : E → ℝ := ⇑((mu.restrict (⊤ : Opens E)).translateLp pstar y
      (D1p0.sobolevEmbeddingL hexp u))
    have hae1 : f_v =ᵐ[mu]
        fun x ↦ (R⁻¹) ^ (-((finrank ℝ E : ℝ) / pstar.toReal)) • f_tr (R • x) := by
      have h : f_v =ᵐ[mu.restrict (⊤ : Opens E)]
          fun x ↦ (R⁻¹) ^ (-((finrank ℝ E : ℝ) / pstar.toReal)) • f_tr (R • x) := by
        dsimp only [f_v, f_tr]; rw [hv_emb]
        simpa only [inv_inv] using Measure.coeFn_dilateLp (μ := mu.restrict (⊤ : Opens E))
          (p := pstar) hr_pos _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hae_tr : f_tr =ᵐ[mu] fun x ↦ f₀ (x + y) := by
      have h : f_tr =ᵐ[mu.restrict (⊤ : Opens E)] fun x ↦ f₀ (x + y) :=
        Measure.coeFn_translateLp (mu := mu.restrict (⊤ : Opens E)) (p := pstar) y
          (D1p0.sobolevEmbeddingL hexp u)
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hae2 := (Measure.quasiMeasurePreserving_smul mu hR_pos.ne').ae_eq_comp hae_tr
    have hae_v : ∀ᵐ x ∂mu, |f_v x| ^ pstar.toReal = R ^ (finrank ℝ E : ℝ) * g (R • x + y) := by
      filter_upwards [hae1, hae2] with x hx1 hx2
      have hx2' : f_tr (R • x) = f₀ (R • x + y) := hx2
      rw [hx1, hx2', smul_eq_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
        Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) (abs_nonneg _),
        Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le, ← Real.rpow_mul hR_pos.le,
        neg_neg, div_mul_cancel₀ _ hq0_pos.ne']
    have hcongr : ∫ x in ball z 1, |f_v x| ^ pstar.toReal ∂mu =
        R ^ (finrank ℝ E : ℝ) * ∫ x in ball z 1, g (R • x + y) ∂mu := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hae_v.filter_mono (ae_mono Measure.restrict_le_self))
    change ∫ x in ball z 1, |f_v x| ^ pstar.toReal ∂mu = _
    rw [hcongr, Measure.setIntegral_comp_smul_of_pos mu (fun w ↦ g (w + y)) (ball z 1) hR_pos,
      smul_ball hR_pos.ne' z 1, Real.norm_of_nonneg hR_pos.le, mul_one,
      smul_eq_mul, Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR_pos.ne'),
      one_mul, setIntegral_ball_eq_setIntegral_ball_zero_add (fun w ↦ g (w + y)) (R • z) R,
      setIntegral_ball_eq_setIntegral_ball_zero_add g (R • z + y) R]
    simp only [add_assoc]
  refine ⟨hv_emb_norm, hv_norm, ?_, fun z ↦ ?_⟩
  · rw [hv_ball 0, smul_zero, zero_add]
    exact hR_ge
  · rw [hv_ball z]
    exact hR_le (R • z + y)

end ConcentrationNormalization

/-! ### 2. Lions's four concentration-compactness measure inequalities -/

section LionsMeasureInequalities

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Whole-space `MemLp` and `|·|^{p*}` integrability for `D1p0.sobolevEmbeddingL hexp v₀`. -/
private theorem memLp_and_integrable_rpow_sobolevEmbeddingL
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (v₀ : D1p0 mu ⊤ p) :
    Nontrivial E ∧ 0 < p.toReal ∧ 0 < pstar.toReal ∧
      MemLp (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ) pstar mu ∧
      Integrable (fun x ↦ |(D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ) x| ^ pstar.toReal) mu := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, hpstar0, -, hn_pos, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hp hpstar hexp
  have hp₀ : 0 < p.toReal := zero_lt_one.trans hp_real
  have hq₀ : 0 < pstar.toReal := hp₀.trans hp_lt_pstar_real
  let f₀ : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp v₀)
  have hf₀_mem : MemLp f₀ pstar mu := by
    have h : MemLp f₀ pstar (mu.restrict (⊤ : Opens E)) := Lp.memLp _
    rwa [Opens.coe_top, Measure.restrict_univ] at h
  have hf₀_int : Integrable (fun x ↦ |f₀ x| ^ pstar.toReal) mu := by
    simpa only [Real.norm_eq_abs] using hf₀_mem.integrable_norm_rpow hpstar0 hpstar
  exact ⟨Module.nontrivial_of_finrank_pos (R := ℝ) hn_pos, hp₀, hq₀, hf₀_mem, hf₀_int⟩

omit [mu.IsAddHaarMeasure] in
/-- Scale-invariant Hölder bound for `‖f₀ • ∇ψ‖_{L^p(mu)}` on a compact set `K ⊆ E` where
`tsupport ψ ⊆ K` and `‖∇ψ x‖ ≤ B` (`0 ≤ B`). -/
private theorem eLpNorm_smul_gradient_toReal_le
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {f₀ : E → ℝ} (hf₀_mem : MemLp f₀ pstar mu)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K : Set E} (hK_meas : MeasurableSet K)
    (hK_fin : mu K ≠ ⊤) (hgrad_zero : ∀ x, x ∉ K → ∇ ψ x = 0)
    {B : ℝ} (hB : 0 ≤ B) (hψ_grad : ∀ x ∈ K, ‖∇ ψ x‖ ≤ B) :
    MemLp (fun x ↦ f₀ x • ∇ ψ x) p mu ∧
    (eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p mu).toReal ≤
      B * (mu K).toReal ^ (1 / p.toReal - 1 / pstar.toReal) *
        (∫ x in K, |f₀ x| ^ pstar.toReal ∂mu) ^ (1 / pstar.toReal) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨-, -, hpstar0, hp_lt_pstar, -, hp_real, hp_lt_pstar_real, -⟩ :=
    sobolev_exp_props (E := E) hp hpstar hexp
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  have hq₀_pos : 0 < pstar.toReal := hp₀_pos.trans hp_lt_pstar_real
  have : IsFiniteMeasure (mu.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_fin.lt_top⟩
  have hf₀_K_pstar : MemLp f₀ pstar (mu.restrict K) :=
    hf₀_mem.mono_measure Measure.restrict_le_self
  have hf₀_K_p : MemLp f₀ p (mu.restrict K) := hf₀_K_pstar.mono_exponent hp_lt_pstar.le
  have haesm_K : AEStronglyMeasurable (fun x ↦ f₀ x • ∇ ψ x) (mu.restrict K) :=
    hf₀_K_p.aestronglyMeasurable.smul (hψ.continuous_gradient (by simp)).aestronglyMeasurable
  have heq_ind : eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p mu =
      eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p (mu.restrict K) := by
    have h1 : eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p mu =
        eLpNorm (K.indicator fun x ↦ f₀ x • ∇ ψ x) p mu := by
      refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K <;> simp [hx, hgrad_zero x]
    rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.nullMeasurableSet]
  have hle_K : eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p (mu.restrict K) ≤
      ENNReal.ofReal B * (eLpNorm f₀ pstar (mu.restrict K) *
        (mu K) ^ (1 / p.toReal - 1 / pstar.toReal)) := by
    calc eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p (mu.restrict K)
        ≤ eLpNorm (B • fun x ↦ ‖f₀ x‖) p (mu.restrict K) :=
          eLpNorm_mono_ae_real haesm_K ((ae_restrict_mem hK_meas).mono fun x hx ↦ by
            rw [norm_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hψ_grad x hx) (norm_nonneg _))
      _ = ENNReal.ofReal B * eLpNorm f₀ p (mu.restrict K) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hB]
          exact congrArg _ (eLpNorm_norm f₀ hf₀_K_p.aestronglyMeasurable)
      _ ≤ ENNReal.ofReal B * (eLpNorm f₀ pstar (mu.restrict K) *
            (mu.restrict K univ) ^ (1 / p.toReal - 1 / pstar.toReal)) := by
          gcongr
          exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_lt_pstar.le hf₀_K_p.aestronglyMeasurable
      _ = ENNReal.ofReal B * (eLpNorm f₀ pstar (mu.restrict K) *
            (mu K) ^ (1 / p.toReal - 1 / pstar.toReal)) := by
          rw [Measure.restrict_apply_univ]
  have hrpow_ne : (mu K) ^ (1 / p.toReal - 1 / pstar.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le hp₀_pos hp_lt_pstar_real.le)) hK_fin
  have hRHS_ne : ENNReal.ofReal B * (eLpNorm f₀ pstar (mu.restrict K) *
      (mu K) ^ (1 / p.toReal - 1 / pstar.toReal)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hf₀_K_pstar.eLpNorm_ne_top hrpow_ne)
  have hmem : MemLp (fun x ↦ f₀ x • ∇ ψ x) p mu := by
    rw [memLp_iff, heq_ind]
    exact hle_K.trans_lt hRHS_ne.lt_top
  refine ⟨hmem, ?_⟩
  rw [heq_ind]
  have htoReal := ENNReal.toReal_mono hRHS_ne hle_K
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow] at htoReal
  have heLp_eq : (eLpNorm f₀ pstar (mu.restrict K)).toReal =
      (∫ x in K, |f₀ x| ^ pstar.toReal ∂mu) ^ (1 / pstar.toReal) := by
    rw [← Lp.norm_toLp f₀ hf₀_K_pstar]
    have hint := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar (hf₀_K_pstar.toLp f₀)
    have hcongr : ∫ x, ‖(hf₀_K_pstar.toLp f₀) x‖ ^ pstar.toReal ∂(mu.restrict K) =
        ∫ x in K, |f₀ x| ^ pstar.toReal ∂mu :=
      integral_congr_ae (hf₀_K_pstar.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx, Real.norm_eq_abs])
    have h3 : (‖hf₀_K_pstar.toLp f₀‖ ^ pstar.toReal) ^ (1 / pstar.toReal) =
        (∫ x in K, |f₀ x| ^ pstar.toReal ∂mu) ^ (1 / pstar.toReal) :=
      congrArg (· ^ (1 / pstar.toReal)) (hint.symm.trans hcongr)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq₀_pos.ne', Real.rpow_one] at h3
  rw [heLp_eq] at htoReal
  linarith

omit [mu.IsAddHaarMeasure] in
/-- Convergence `(eLpNorm (f_k • ∇ψ) p mu).toReal → (eLpNorm (f₀ • ∇ψ) p mu).toReal` from local
`L^p(tsupport ψ)` convergence `f_k → f₀` when `ψ` is smooth with compact support. -/
theorem tendsto_eLpNorm_smul_gradient_toReal
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f_seq : ℕ → E → ℝ} {f₀ : E → ℝ}
    (hf_meas : ∀ k, AEStronglyMeasurable (f_seq k) mu)
    (hf₀_meas : AEStronglyMeasurable f₀ mu)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hf₀_grad : MemLp (fun x ↦ f₀ x • ∇ ψ x) p mu)
    (hloc : Tendsto (fun k ↦ eLpNorm (f_seq k - f₀) p (mu.restrict (tsupport ψ))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (eLpNorm (fun x ↦ f_seq k x • ∇ ψ x) p mu).toReal)
      atTop (𝓝 ((eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p mu).toReal)) := by
  obtain ⟨M, hM0, -, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ_cpt
  set K : Set E := tsupport ψ
  have hK_meas : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have hgrad_zero : ∀ x, x ∉ K → ∇ ψ x = 0 := fun x hx ↦ by
    rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  have hdiff_tend : Tendsto
      (fun k ↦ eLpNorm ((fun x ↦ f_seq k x • ∇ ψ x) - (fun x ↦ f₀ x • ∇ ψ x)) p mu)
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ ENNReal.ofReal M * eLpNorm (f_seq k - f₀) p (mu.restrict K))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hloc (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun k ↦ ?_
    have h1 : eLpNorm ((fun x ↦ f_seq k x • ∇ ψ x) - (fun x ↦ f₀ x • ∇ ψ x)) p mu =
        eLpNorm (K.indicator ((fun x ↦ f_seq k x • ∇ ψ x) - (fun x ↦ f₀ x • ∇ ψ x))) p mu := by
      refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K <;> simp [hx, hgrad_zero x]
    rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.nullMeasurableSet]
    have haesm_diff : AEStronglyMeasurable (f_seq k - f₀) (mu.restrict K) :=
      ((hf_meas k).sub hf₀_meas).mono_measure Measure.restrict_le_self
    have haesm_smul : AEStronglyMeasurable
        ((fun x ↦ f_seq k x • ∇ ψ x) - (fun x ↦ f₀ x • ∇ ψ x)) (mu.restrict K) :=
      (haesm_diff.smul (hψ.continuous_gradient (by simp)).aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ by simp [sub_smul])
    calc eLpNorm ((fun x ↦ f_seq k x • ∇ ψ x) - (fun x ↦ f₀ x • ∇ ψ x)) p (mu.restrict K)
        ≤ eLpNorm (M • fun x ↦ ‖f_seq k x - f₀ x‖) p (mu.restrict K) :=
          eLpNorm_mono_ae haesm_smul (Eventually.of_forall fun x ↦ by
            simp only [Pi.sub_apply, Pi.smul_apply, ← sub_smul, norm_smul, smul_eq_mul,
              Real.norm_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), mul_comm]
            exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _))
      _ = ENNReal.ofReal M * eLpNorm (f_seq k - f₀) p (mu.restrict K) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
          exact congrArg _ (eLpNorm_norm (f_seq k - f₀) haesm_diff)
  have heLp_tend : Tendsto (fun k ↦ eLpNorm (fun x ↦ f_seq k x • ∇ ψ x) p mu)
      atTop (𝓝 (eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p mu)) := by
    rw [ENNReal.tendsto_nhds hf₀_grad.eLpNorm_ne_top]
    intro ε hε
    filter_upwards [hdiff_tend.eventually (Iio_mem_nhds hε)] with k hk
    rw [mem_Icc]
    refine ⟨tsub_le_iff_right.mpr ?_, ?_⟩
    · have htri := eLpNorm_add_le (Fact.out : 1 ≤ p)
        (f := (fun x ↦ f₀ x • ∇ ψ x) - (fun x ↦ f_seq k x • ∇ ψ x))
        (g := fun x ↦ f_seq k x • ∇ ψ x) (μ := mu)
      rw [sub_add_cancel, eLpNorm_sub_comm] at htri
      exact htri.trans (by rw [add_comm]; exact add_le_add_right hk.le _)
    · have htri := eLpNorm_add_le (Fact.out : 1 ≤ p)
        (f := (fun x ↦ f_seq k x • ∇ ψ x) - (fun x ↦ f₀ x • ∇ ψ x))
        (g := fun x ↦ f₀ x • ∇ ψ x) (μ := mu)
      rw [sub_add_cancel] at htri
      exact htri.trans (by rw [add_comm]; exact add_le_add_right hk.le _)
  exact (ENNReal.continuousAt_toReal hf₀_grad.eLpNorm_ne_top).tendsto.comp heLp_tend

/-- **Inequality (I) (Atomic structure of the excess critical measure)**:
if `ν` and `μ_tilde` are finite Borel measures on `E` satisfying the reverse Hölder inequality
`(∫ |φ|^{q₀} ∂ν)^(1/q₀) ≤ S * (∫ |φ|^{p₀} ∂μ_tilde)^(1/p₀)` for every smooth compactly supported
`φ : E → ℝ` (`0 < p₀ < q₀`, `0 ≤ S`), then `ν` is purely atomic: `ν.diffusePart = 0` and
`∑' x : ν.positiveSingletons, (ν {(x : E)}).toReal = (ν univ).toReal`. -/
theorem excess_measure_diffusePart_eq_zero_of_contDiff_reverseHolder
    {ν μ_tilde : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure μ_tilde]
    {p₀ q₀ S : ℝ} (hp₀ : 0 < p₀) (hpq : p₀ < q₀) (hS : 0 ≤ S)
    (hRH_smooth : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, |φ x| ^ q₀ ∂ν) ^ (1 / q₀) ≤ S * (∫ x, |φ x| ^ p₀ ∂μ_tilde) ^ (1 / p₀)) :
    ν.diffusePart = 0 ∧
      (∑' x : ν.positiveSingletons, (ν {(x : E)}).toReal) = (ν univ).toReal := by
  have hq₀ : 0 < q₀ := hp₀.trans hpq
  have hKU : ∀ {K U : Set E}, IsCompact K → IsOpen U → K ⊆ U →
      (ν K).toReal ^ (1 / q₀) ≤ S * (μ_tilde U).toReal ^ (1 / p₀) := by
    intro K U hK hU hKU
    obtain ⟨ψ, hψ_smooth, hψ_range, hψ_one, hψ_cpt, hψ_supp⟩ := hK.exists_contDiff_cutoff hU hKU
    have hψ_mem (x : E) : ψ x ∈ Icc (0 : ℝ) 1 := hψ_range (mem_range_self x)
    have hψq_int : Integrable (fun x ↦ |ψ x| ^ q₀) ν :=
      (hψ_smooth.continuous.abs.rpow_const fun _ ↦ Or.inr hq₀.le).integrable_of_hasCompactSupport
        (hψ_cpt.comp_left (g := fun t : ℝ ↦ |t| ^ q₀) (by simp [Real.zero_rpow hq₀.ne']))
    have hψp_int : Integrable (fun x ↦ |ψ x| ^ p₀) μ_tilde :=
      (hψ_smooth.continuous.abs.rpow_const fun _ ↦ Or.inr hp₀.le).integrable_of_hasCompactSupport
        (hψ_cpt.comp_left (g := fun t : ℝ ↦ |t| ^ p₀) (by simp [Real.zero_rpow hp₀.ne']))
    have hνK : (ν K).toReal ≤ ∫ x, |ψ x| ^ q₀ ∂ν := by
      have hind : Integrable (K.indicator fun _ : E ↦ (1 : ℝ)) ν :=
        (integrable_const (1 : ℝ)).indicator hK.isClosed.measurableSet
      calc (ν K).toReal = ∫ x, K.indicator (fun _ : E ↦ (1 : ℝ)) x ∂ν := by
              rw [integral_indicator_const _ hK.isClosed.measurableSet, smul_eq_mul, mul_one,
                measureReal_def]
        _ ≤ ∫ x, |ψ x| ^ q₀ ∂ν := integral_mono hind hψq_int fun x ↦ by
              by_cases hx : x ∈ K
              · have h1 : ψ x = 1 := interior_subset (hψ_one hx)
                simp [hx, h1]
              · simp [hx, Real.rpow_nonneg (abs_nonneg _)]
    have hμU : ∫ x, |ψ x| ^ p₀ ∂μ_tilde ≤ (μ_tilde U).toReal := by
      have hind : Integrable (U.indicator fun _ : E ↦ (1 : ℝ)) μ_tilde :=
        (integrable_const (1 : ℝ)).indicator hU.measurableSet
      calc ∫ x, |ψ x| ^ p₀ ∂μ_tilde ≤ ∫ x, U.indicator (fun _ : E ↦ (1 : ℝ)) x ∂μ_tilde :=
              integral_mono hψp_int hind fun x ↦ by
                by_cases hx : x ∈ U
                · simp only [Set.indicator_of_mem hx, abs_of_nonneg (hψ_mem x).1]
                  exact Real.rpow_le_one (hψ_mem x).1 (hψ_mem x).2 hp₀.le
                · have h0 : ψ x = 0 :=
                    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_supp hm)
                  simp [hx, h0, Real.zero_rpow hp₀.ne']
        _ = (μ_tilde U).toReal := by
              rw [integral_indicator_const _ hU.measurableSet, smul_eq_mul, mul_one,
                measureReal_def]
    calc (ν K).toReal ^ (1 / q₀)
        ≤ (∫ x, |ψ x| ^ q₀ ∂ν) ^ (1 / q₀) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hνK (by positivity)
      _ ≤ S * (∫ x, |ψ x| ^ p₀ ∂μ_tilde) ^ (1 / p₀) := hRH_smooth ψ hψ_smooth hψ_cpt
      _ ≤ S * (μ_tilde U).toReal ^ (1 / p₀) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hμU (by positivity)) hS
  have hRH_borel : ∀ A : Set E, MeasurableSet A →
      (ν A).toReal ^ (1 / q₀) ≤ S * (μ_tilde A).toReal ^ (1 / p₀) := by
    intro A hA
    have hstep : ∀ δ : ℝ, 0 < δ →
        max ((ν A).toReal - δ) 0 ^ (1 / q₀) ≤ S * ((μ_tilde A).toReal + δ) ^ (1 / p₀) := by
      intro δ hδ
      have hδ_ne : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
      obtain ⟨K, hKA, hKc, hνK⟩ := hA.exists_isCompact_lt_add (measure_ne_top ν A) hδ_ne
      obtain ⟨U, hAU, hUo, hμU⟩ := A.exists_isOpen_lt_add (measure_ne_top μ_tilde A) hδ_ne
      have hν_sub : max ((ν A).toReal - δ) 0 ≤ (ν K).toReal := by
        refine max_le ?_ ENNReal.toReal_nonneg
        have h1 := (ENNReal.toReal_lt_toReal (measure_ne_top ν A)
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν K, ENNReal.ofReal_ne_top⟩)).mpr hνK
        rw [ENNReal.toReal_add (measure_ne_top ν K) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hδ.le] at h1
        linarith
      have hμ_add : (μ_tilde U).toReal ≤ (μ_tilde A).toReal + δ := by
        have h1 := (ENNReal.toReal_lt_toReal (measure_ne_top μ_tilde U)
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ_tilde A, ENNReal.ofReal_ne_top⟩)).mpr hμU
        rw [ENNReal.toReal_add (measure_ne_top μ_tilde A) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hδ.le] at h1
        exact h1.le
      calc max ((ν A).toReal - δ) 0 ^ (1 / q₀)
           ≤ (ν K).toReal ^ (1 / q₀) :=
            Real.rpow_le_rpow (le_max_right _ _) hν_sub (by positivity)
        _ ≤ S * (μ_tilde U).toReal ^ (1 / p₀) := hKU hKc hUo (hKA.trans hAU)
        _ ≤ S * ((μ_tilde A).toReal + δ) ^ (1 / p₀) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow ENNReal.toReal_nonneg hμ_add (by positivity)) hS
    have hLHS : Tendsto (fun δ : ℝ ↦ max ((ν A).toReal - δ) 0 ^ (1 / q₀))
        (𝓝[>] 0) (𝓝 ((ν A).toReal ^ (1 / q₀))) := by
      have hcont : Continuous (fun δ : ℝ ↦ max ((ν A).toReal - δ) 0 ^ (1 / q₀)) :=
        ((continuous_const.sub continuous_id).max continuous_const).rpow_const fun _ ↦
          Or.inr (by positivity)
      have h0 : max ((ν A).toReal - 0) 0 ^ (1 / q₀) = (ν A).toReal ^ (1 / q₀) := by
        rw [sub_zero, max_eq_left ENNReal.toReal_nonneg]
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hRHS : Tendsto (fun δ : ℝ ↦ S * ((μ_tilde A).toReal + δ) ^ (1 / p₀))
        (𝓝[>] 0) (𝓝 (S * ((μ_tilde A).toReal ^ (1 / p₀)))) := by
      have hcont : Continuous (fun δ : ℝ ↦ S * ((μ_tilde A).toReal + δ) ^ (1 / p₀)) :=
        continuous_const.mul ((continuous_const.add continuous_id).rpow_const fun _ ↦
          Or.inr (by positivity))
      have h0 : S * ((μ_tilde A).toReal + 0) ^ (1 / p₀) = S * (μ_tilde A).toReal ^ (1 / p₀) := by
        rw [add_zero]
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hLHS hRHS (eventually_nhdsWithin_of_forall hstep)
  have hdiff_ball (m : ℕ) : ν.diffusePart (closedBall (0 : E) ((m : ℝ) + 1)) = 0 := by
    let B : Set E := closedBall (0 : E) ((m : ℝ) + 1)
    have hB_cpt : IsCompact B := isCompact_closedBall 0 _
    have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
    have : CompactSpace B := isCompact_iff_compactSpace.mp hB_cpt
    let νB : Measure B := ν.comap Subtype.val
    let μB : Measure B := μ_tilde.comap Subtype.val
    have hval_inj : Function.Injective (Subtype.val : B → E) := Subtype.val_injective
    have hval_meas : ∀ s : Set B, MeasurableSet s → MeasurableSet ((Subtype.val : B → E) '' s) :=
      fun s hs ↦ hB_meas.subtype_image hs
    have : IsFiniteMeasure νB := ⟨by
      rw [Measure.comap_apply _ hval_inj hval_meas _ MeasurableSet.univ]
      exact measure_lt_top _ _⟩
    have : IsFiniteMeasure μB := ⟨by
      rw [Measure.comap_apply _ hval_inj hval_meas _ MeasurableSet.univ]
      exact measure_lt_top _ _⟩
    have hRH_B : ∀ s : Set B, MeasurableSet s →
        (νB s).toReal ^ (1 / q₀) ≤ S * (μB s).toReal ^ (1 / p₀) := fun s hs ↦ by
      rw [Measure.comap_apply _ hval_inj hval_meas _ hs,
        Measure.comap_apply _ hval_inj hval_meas _ hs]
      exact hRH_borel _ (hval_meas s hs)
    have hdiff_B := lions_reverseHolder_diffusePart_eq_zero hp₀ hpq hS hRH_B
    have hcompl_img : (Subtype.val : B → E) '' (νB.positiveSingletons)ᶜ =
        B ∩ (ν.positiveSingletons)ᶜ := by
      ext x
      simp only [mem_image, mem_compl_iff, Measure.mem_positiveSingletons_iff, mem_inter_iff]
      constructor
      · rintro ⟨⟨y, hyB⟩, hy0, rfl⟩
        refine ⟨hyB, ?_⟩
        rwa [Measure.comap_apply _ hval_inj hval_meas _ (measurableSet_singleton _),
          image_singleton] at hy0
      · rintro ⟨hxB, hx0⟩
        refine ⟨⟨x, hxB⟩, ?_, rfl⟩
        rwa [Measure.comap_apply _ hval_inj hval_meas _ (measurableSet_singleton _),
          image_singleton]
    have h0_univ : νB.diffusePart univ = 0 := by rw [hdiff_B]; simp
    rw [Measure.diffusePart_apply νB univ MeasurableSet.univ, univ_inter,
      Measure.comap_apply _ hval_inj hval_meas _
        (Measure.measurableSet_positiveSingletons νB).compl, hcompl_img] at h0_univ
    rwa [Measure.diffusePart_apply ν B hB_meas]
  have hdiff_zero : ν.diffusePart = 0 := by
    have hUnion : (⋃ m : ℕ, closedBall (0 : E) ((m : ℝ) + 1)) = univ := by
      ext x
      simp only [mem_iUnion, mem_closedBall_zero_iff, mem_univ, iff_true]
      obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
      exact ⟨m, by linarith⟩
    have huniv : ν.diffusePart univ = 0 := by
      rw [← hUnion]
      exact measure_iUnion_null hdiff_ball
    exact Measure.measure_univ_eq_zero.mp huniv
  refine ⟨hdiff_zero, ?_⟩
  have hν_eq : ν = Measure.sum fun x : ν.positiveSingletons ↦
      ν {(x : E)} • Measure.dirac (x : E) := by
    have hadd := Measure.atomicPart_add_diffusePart ν
    rw [hdiff_zero, add_zero] at hadd
    exact hadd.symm.trans (Measure.atomicPart_eq_sum_dirac ν)
  have hsum_ennreal : (∑' x : ν.positiveSingletons, ν {(x : E)}) = ν univ := by
    conv_rhs => rw [hν_eq]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top ν _), hsum_ennreal]

/-- **Inequality (II) (Sharp local point-mass inequality)**:
for every `x₀ : E`, testing `ψ_r • v_k` with radial smooth cutoffs supported in `closedBall x₀ (2r)`
and passing to `k → ∞` then `r → 0` yields
`(ν' {x₀}).toReal ^ (p.toReal / pstar.toReal) ≤ S ^ p.toReal * (μ {x₀}).toReal`. -/
theorem singleton_rpow_le_of_sharpSobolev_local
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {S : ℝ} (hS : 0 < S)
    (hSob : ∀ u : D1p0 mu ⊤ p, ‖D1p0.sobolevEmbeddingL hexp u‖ ≤ S * ‖u‖)
    {v : ℕ → D1p0 mu ⊤ p} {v₀ : D1p0 mu ⊤ p}
    (hloc : ∀ K : Set E, IsCompact K →
      Tendsto (fun k ↦ eLpNorm ((D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) -
        (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ)) p (mu.restrict K)) atTop (𝓝 0))
    {ν ν' μ : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hν_le : ν' ≤ ν)
    (hν_vague : ∀ φ : C_c(E, ℝ), Tendsto
      (fun k ↦ ∫ x, φ x * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ pstar.toReal ∂mu)
      atTop (𝓝 (∫ x, φ x ∂ν)))
    (hμ_vague : ∀ φ : C_c(E, ℝ), Tendsto
      (fun k ↦ ∫ x, φ x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂mu)
      atTop (𝓝 (∫ x, φ x ∂μ)))
    (x₀ : E) :
    (ν' {x₀}).toReal ^ (p.toReal / pstar.toReal) ≤ S ^ p.toReal * (μ {x₀}).toReal := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨hnt, hp₀_pos, hq₀_pos, hf₀_mem, hf₀_int⟩ :=
    memLp_and_integrable_rpow_sobolevEmbeddingL (mu := mu) hp hpstar hexp v₀
  have : Nontrivial E := hnt
  obtain ⟨-, -, -, -, hn_pos, -, hp_lt_pstar_real, hexp_real⟩ :=
    sobolev_exp_props (E := E) hp hpstar hexp
  set p₀ : ℝ := p.toReal
  set q₀ : ℝ := pstar.toReal
  let f₀ : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp v₀)
  obtain ⟨c_cut, hc_nonneg, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  set K_const : ℝ := 2 * c_cut * (mu (ball (0 : E) 1)).toReal ^ (1 / p₀ - 1 / q₀)
  have hbound_r : ∀ r : ℝ, 0 < r →
      (ν' {x₀}).toReal ^ (1 / q₀) ≤
        S * ((μ (ball x₀ (3 * r))).toReal ^ (1 / p₀) +
          K_const * (∫ x in closedBall x₀ (2 * r), |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀)) := by
    intro r hr
    obtain ⟨ψ, hψ_smooth, hψ_range, hψ_one, hψ_supp, hψ_grad, -⟩ :=
      hcut x₀ hr.le (by linarith : r < 2 * r)
    have hψ_cpt : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (2 * r))
        (subset_tsupport ψ |>.trans hψ_supp)
    have hψ_mem (x : E) : ψ x ∈ Icc (0 : ℝ) 1 := hψ_range (mem_range_self x)
    have hk_ineq (k : ℕ) :=
      D1p0.cutoff_sharpSobolev_le hp hpstar hexp hS.le hSob hψ_smooth hψ_cpt (v k)
    let φ_q : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ |ψ x| ^ q₀, hψ_smooth.continuous.abs.rpow_const fun _ ↦ Or.inr hq₀_pos.le⟩,
        hψ_cpt.comp_left (g := fun t : ℝ ↦ |t| ^ q₀) (by simp [Real.zero_rpow hq₀_pos.ne'])⟩
    let φ_p : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ |ψ x| ^ p₀, hψ_smooth.continuous.abs.rpow_const fun _ ↦ Or.inr hp₀_pos.le⟩,
        hψ_cpt.comp_left (g := fun t : ℝ ↦ |t| ^ p₀) (by simp [Real.zero_rpow hp₀_pos.ne'])⟩
    have hLHS_tend :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q₀)).continuousAt.tendsto).comp
        (hν_vague φ_q)
    have hRHS1_tend :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p₀)).continuousAt.tendsto).comp
        (hμ_vague φ_p)
    have hgrad_zero : ∀ x, x ∉ closedBall x₀ (2 * r) → ∇ ψ x = 0 := fun x hx ↦ by
      rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (hψ_supp hm), map_zero]
    obtain ⟨hf₀_grad_mem, hf₀_grad_le⟩ :=
      eLpNorm_smul_gradient_toReal_le hp hpstar hexp hf₀_mem hψ_smooth
        isClosed_closedBall.measurableSet isBounded_closedBall.measure_lt_top.ne hgrad_zero
        (div_nonneg hc_nonneg hr.le) fun x _ ↦ by
          have hg := hψ_grad x; rwa [show 2 * r - r = r by ring] at hg
    have hfk_meas (k : ℕ) : AEStronglyMeasurable
        (D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) mu := by
      let fk : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (v k))
      have h : AEStronglyMeasurable fk (mu.restrict (⊤ : Opens E)) :=
        Lp.aestronglyMeasurable (D1p0.sobolevEmbeddingL hexp (v k))
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hRHS2_tend := tendsto_eLpNorm_smul_gradient_toReal hfk_meas hf₀_mem.aestronglyMeasurable
      hψ_smooth hψ_cpt hf₀_grad_mem (hloc (tsupport ψ) hψ_cpt)
    have hlim_ineq : (∫ x, φ_q x ∂ν) ^ (1 / q₀) ≤
        S * ((∫ x, φ_p x ∂μ) ^ (1 / p₀) + (eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p mu).toReal) :=
      le_of_tendsto_of_tendsto hLHS_tend
        ((hRHS1_tend.add hRHS2_tend).const_mul S) (Eventually.of_forall hk_ineq)
    have hν'_le : (ν' {x₀}).toReal ^ (1 / q₀) ≤ (∫ x, φ_q x ∂ν) ^ (1 / q₀) := by
      refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by positivity)
      have h1 : (ν' {x₀}).toReal ≤ (ν {x₀}).toReal :=
        ENNReal.toReal_mono (measure_ne_top ν _) (hν_le {x₀})
      have hind : Integrable (({x₀} : Set E).indicator fun _ : E ↦ (1 : ℝ)) ν :=
        (integrable_const (1 : ℝ)).indicator (measurableSet_singleton x₀)
      have h2 : (ν {x₀}).toReal ≤ ∫ x, φ_q x ∂ν := by
        calc (ν {x₀}).toReal = ∫ x, ({x₀} : Set E).indicator (fun _ : E ↦ (1 : ℝ)) x ∂ν := by
                rw [integral_indicator_const _ (measurableSet_singleton x₀), smul_eq_mul,
                  mul_one, measureReal_def]
          _ ≤ ∫ x, φ_q x ∂ν := integral_mono hind φ_q.integrable fun x ↦ by
                by_cases hx : x = x₀
                · subst hx; simp [φ_q, hψ_one (mem_closedBall_self hr.le)]
                · simp [hx, φ_q, Real.rpow_nonneg (abs_nonneg _)]
      exact h1.trans h2
    have hμ_le : ∫ x, φ_p x ∂μ ≤ (μ (ball x₀ (3 * r))).toReal := by
      have hind : Integrable ((ball x₀ (3 * r)).indicator fun _ : E ↦ (1 : ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator measurableSet_ball
      calc ∫ x, φ_p x ∂μ ≤ ∫ x, (ball x₀ (3 * r)).indicator (fun _ : E ↦ (1 : ℝ)) x ∂μ :=
              integral_mono φ_p.integrable hind fun x ↦ by
                by_cases hx : x ∈ ball x₀ (3 * r)
                · simp only [Set.indicator_of_mem hx, φ_p, ContinuousMap.coe_mk,
                    CompactlySupportedContinuousMap.coe_mk, abs_of_nonneg (hψ_mem x).1]
                  exact Real.rpow_le_one (hψ_mem x).1 (hψ_mem x).2 hp₀_pos.le
                · have hx_not : x ∉ closedBall x₀ (2 * r) := fun hm ↦
                    hx (closedBall_subset_ball (by linarith) hm)
                  have h0 : ψ x = 0 :=
                    image_eq_zero_of_notMem_tsupport fun hm ↦ hx_not (hψ_supp hm)
                  simp [hx, φ_p, h0, Real.zero_rpow hp₀_pos.ne']
        _ = (μ (ball x₀ (3 * r))).toReal := by
              rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one,
                measureReal_def]
    have hf₀_scale : (eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p mu).toReal ≤
        K_const * (∫ x in closedBall x₀ (2 * r), |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀) := by
      have hexp_diff : 1 / p₀ - 1 / q₀ = 1 / (finrank ℝ E : ℝ) := by
        simp only [one_div]; linarith [hexp_real]
      have hr_exp : (finrank ℝ E : ℝ) * (1 / p₀ - 1 / q₀) = 1 := by
        rw [hexp_diff, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))]
      have hvol : (mu (closedBall x₀ (2 * r))).toReal ^ (1 / p₀ - 1 / q₀) =
          2 * r * (mu (ball (0 : E) 1)).toReal ^ (1 / p₀ - 1 / q₀) := by
        rw [Measure.addHaar_closedBall mu x₀ (by positivity : (0 : ℝ) ≤ 2 * r),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
          ← Real.rpow_natCast (2 * r), ← Real.rpow_mul (by positivity : 0 ≤ 2 * r),
          hr_exp, Real.rpow_one]
      have hcalc : c_cut / r * (mu (closedBall x₀ (2 * r))).toReal ^ (1 / p₀ - 1 / q₀) *
          (∫ x in closedBall x₀ (2 * r), |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀) =
          K_const * (∫ x in closedBall x₀ (2 * r), |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀) := by
        rw [hvol]
        dsimp only [K_const]
        field_simp [hr.ne']
      exact hf₀_grad_le.trans_eq hcalc
    have hRHS_comb : (∫ x, φ_p x ∂μ) ^ (1 / p₀) + (eLpNorm (fun x ↦ f₀ x • ∇ ψ x) p mu).toReal ≤
        (μ (ball x₀ (3 * r))).toReal ^ (1 / p₀) +
          K_const * (∫ x in closedBall x₀ (2 * r), |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀) :=
      add_le_add (Real.rpow_le_rpow
        (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) hμ_le (by positivity))
        hf₀_scale
    exact hν'_le.trans (hlim_ineq.trans (mul_le_mul_of_nonneg_left hRHS_comb hS.le))
  let r_seq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hr_pos (m : ℕ) : 0 < r_seq m := by dsimp [r_seq]; positivity
  have hμ_tend : Tendsto (fun m : ℕ ↦ (μ (ball x₀ (3 * r_seq m))).toReal)
      atTop (𝓝 ((μ {x₀}).toReal)) := by
    have hInter : (⋂ m : ℕ, ball x₀ (3 * r_seq m)) = {x₀} := by
      ext y
      simp only [mem_iInter, mem_ball, mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun h m ↦ by rw [h, dist_self]; exact mul_pos three_pos (hr_pos m)⟩
      by_contra hne
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos (dist_pos.mpr hne) three_pos)
      have h1 := hy m
      dsimp [r_seq] at h1
      have h2 := (lt_div_iff₀ three_pos).mp hm
      linarith
    have hanti : Antitone (fun m : ℕ ↦ ball x₀ (3 * r_seq m)) := fun a b hab ↦
      ball_subset_ball (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (by gcongr)) zero_le_three)
    have ht := tendsto_measure_iInter_atTop
      (fun _ ↦ isOpen_ball.measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rw [hInter] at ht
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht
  have hf₀_tend : Tendsto (fun m : ℕ ↦ ∫ x in closedBall x₀ (2 * r_seq m), |f₀ x| ^ q₀ ∂mu)
      atTop (𝓝 0) := by
    have h0 : ∫ _ : E, (0 : ℝ) ∂mu = 0 := integral_zero _ _
    rw [← h0]
    have hdom := tendsto_integral_of_dominated_convergence (fun x ↦ |f₀ x| ^ q₀)
      (F := fun (m : ℕ) x ↦ (closedBall x₀ (2 * r_seq m)).indicator (fun y ↦ |f₀ y| ^ q₀) x)
      (fun m ↦ hf₀_int.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet) hf₀_int
      (fun m ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ closedBall x₀ (2 * r_seq m)
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact Real.rpow_nonneg (abs_nonneg _) _)
      (by
        have hae_ne : ∀ᵐ x ∂mu, x ≠ x₀ := by
          rw [ae_iff]; simp only [not_not, ofPred_eq_eq_singleton]
          exact measure_singleton x₀
        filter_upwards [hae_ne] with x hx
        obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (div_pos (dist_pos.mpr hx) two_pos)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
        have hle : 2 * r_seq m < dist x x₀ := by
          have h1 : r_seq m ≤ 1 / ((m₀ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by gcongr)
          have h2 := (lt_div_iff₀ two_pos).mp hm₀
          dsimp [r_seq] at h1 ⊢
          linarith
        have hx_not : x ∉ closedBall x₀ (2 * r_seq m) := by rw [mem_closedBall, not_le]; exact hle
        dsimp only; rw [Set.indicator_of_notMem hx_not])
    exact hdom.congr fun m ↦ integral_indicator isClosed_closedBall.measurableSet
  have hRHS_lim : Tendsto
      (fun m : ℕ ↦ S * ((μ (ball x₀ (3 * r_seq m))).toReal ^ (1 / p₀) +
        K_const * (∫ x in closedBall x₀ (2 * r_seq m), |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀)))
      atTop (𝓝 (S * (μ {x₀}).toReal ^ (1 / p₀))) := by
    have ht1 : Tendsto (fun m : ℕ ↦ (μ (ball x₀ (3 * r_seq m))).toReal ^ (1 / p₀))
        atTop (𝓝 ((μ {x₀}).toReal ^ (1 / p₀))) :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p₀)).continuousAt.tendsto).comp hμ_tend
    have ht2 : Tendsto
        (fun m : ℕ ↦ K_const * (∫ x in closedBall x₀ (2 * r_seq m), |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀))
        atTop (𝓝 0) := by
      have hrp := ((Real.continuous_rpow_const
        (by positivity : 0 ≤ 1 / q₀)).continuousAt.tendsto).comp hf₀_tend
      rw [Real.zero_rpow (by positivity : 1 / q₀ ≠ 0)] at hrp
      simpa using hrp.const_mul K_const
    simpa using (ht1.add ht2).const_mul S
  have h1q : (ν' {x₀}).toReal ^ (1 / q₀) ≤ S * (μ {x₀}).toReal ^ (1 / p₀) :=
    ge_of_tendsto hRHS_lim (Eventually.of_forall fun m ↦ hbound_r (r_seq m) (hr_pos m))
  have hp_pow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) h1q hp₀_pos.le
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_eq_div,
    Real.mul_rpow hS.le (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp₀_pos.ne', Real.rpow_one] at hp_pow
  exact hp_pow

/-- **Inequality (III) (Mutual singularity of weak gradient energy and atomic masses)**:
if `v_k ⇀ v₀` weakly in `D^{1,p}_0(E)`, `|∇ v_k|^p dmu ⇀ μ` vaguely, and
`∀ x, (ν' {x}).toReal ^ (p₀ / q₀) ≤ S ^ p₀ * (μ {x}).toReal`, then
`Summable (fun x : ν'.positiveSingletons ↦ S ^ (-p₀) * (ν' {(x : E)}).toReal ^ (p₀ / q₀))` and
`‖v₀‖ ^ p₀ + ∑' x : ν'.positiveSingletons, S ^ (-p₀) * (ν' {(x : E)}).toReal ^ (p₀ / q₀) ≤
  (μ univ).toReal`. -/
theorem norm_rpow_add_tsum_atoms_le_measure_univ
    [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {S : ℝ} (hS : 0 < S) {q₀ : ℝ}
    {v : ℕ → D1p0 mu ⊤ p} {v₀ : D1p0 mu ⊤ p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (D1p0 mu ⊤ p) (v k))
      atTop (𝓝 (toWeakSpace ℝ (D1p0 mu ⊤ p) v₀)))
    {ν' μ : Measure E} [IsFiniteMeasure μ]
    (hμ_vague : ∀ φ : C_c(E, ℝ), Tendsto
      (fun k ↦ ∫ x, φ x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂mu)
      atTop (𝓝 (∫ x, φ x ∂μ)))
    (hatom : ∀ x : E, (ν' {x}).toReal ^ (p.toReal / q₀) ≤ S ^ p.toReal * (μ {x}).toReal) :
    Summable (fun x : ν'.positiveSingletons ↦
      S ^ (-p.toReal) * (ν' {(x : E)}).toReal ^ (p.toReal / q₀)) ∧
    ‖v₀‖ ^ p.toReal +
      (∑' x : ν'.positiveSingletons,
        S ^ (-p.toReal) * (ν' {(x : E)}).toReal ^ (p.toReal / q₀)) ≤ (μ univ).toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set p₀ : ℝ := p.toReal
  have hp₀_pos : 0 < p₀ := ENNReal.toReal_pos hp0 hp_top
  let g₀ : E → E := ⇑(v₀ : Lp E p (mu.restrict (⊤ : Opens E)))
  have hg₀_mem : MemLp g₀ p mu := by
    have h : MemLp g₀ p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
    rwa [Opens.coe_top, Measure.restrict_univ] at h
  have hg₀_int : Integrable (fun x ↦ ‖g₀ x‖ ^ p₀) mu := hg₀_mem.integrable_norm_rpow hp0 hp_top
  have hg₀_norm_eq : ∫ x, ‖g₀ x‖ ^ p₀ ∂mu = ‖v₀‖ ^ p₀ := by
    rw [← Submodule.norm_coe]
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top
      (v₀ : Lp E p (mu.restrict (⊤ : Opens E)))
    have h2 : ∫ x, ‖g₀ x‖ ^ p₀ ∂(mu.restrict (⊤ : Opens E)) = ∫ x, ‖g₀ x‖ ^ p₀ ∂mu := by
      rw [Opens.coe_top, Measure.restrict_univ]
    exact h2.symm.trans h1
  have hK_le_U : ∀ {K U : Set E}, IsCompact K → IsOpen U → K ⊆ U →
      ∫ x in K, ‖g₀ x‖ ^ p₀ ∂mu ≤ (μ U).toReal := by
    intro K U hK hU hKU
    obtain ⟨f_cut, hfK, hfc, hfU, hfr⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
    let φ : C_c(E, ℝ) := ⟨f_cut, hfc⟩
    have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    have hmem_K (u : D1p0 mu ⊤ p) :
        MemLp (u : Lp E p (mu.restrict (⊤ : Opens E))) p (mu.restrict K) :=
      (Lp.memLp (u : Lp E p (mu.restrict (⊤ : Opens E)))).mono_measure (by
        rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)
    let R_K_lin : D1p0 mu ⊤ p →ₗ[ℝ] Lp E p (mu.restrict K) :=
      { toFun := fun u ↦ (hmem_K u).toLp _
        map_add' := fun u₁ u₂ ↦ by
          apply Lp.ext
          filter_upwards [(hmem_K (u₁ + u₂)).coeFn_toLp,
            Lp.coeFn_add ((hmem_K u₁).toLp _) ((hmem_K u₂).toLp _),
            (hmem_K u₁).coeFn_toLp, (hmem_K u₂).coeFn_toLp,
            (Lp.coeFn_add (u₁ : Lp E p (mu.restrict (⊤ : Opens E)))
              (u₂ : Lp E p (mu.restrict (⊤ : Opens E)))).filter_mono (ae_mono (by
                rw [Opens.coe_top, Measure.restrict_univ]
                exact Measure.restrict_le_self))] with x h12 hadd h1 h2 hu
          rw [h12, hadd, Pi.add_apply, h1, h2]; exact hu
        map_smul' := fun c u ↦ by
          apply Lp.ext
          filter_upwards [(hmem_K (c • u)).coeFn_toLp,
            Lp.coeFn_smul c ((hmem_K u).toLp _), (hmem_K u).coeFn_toLp,
            (Lp.coeFn_smul c (u : Lp E p (mu.restrict (⊤ : Opens E)))).filter_mono (ae_mono (by
              rw [Opens.coe_top, Measure.restrict_univ]
              exact Measure.restrict_le_self))] with x hcu hsm hu hcu'
          simp only [RingHom.id_apply] at hcu ⊢
          rw [hcu, hsm, Pi.smul_apply, hu]; exact hcu' }
    let R_K : D1p0 mu ⊤ p →L[ℝ] Lp E p (mu.restrict K) :=
      R_K_lin.mkContinuous 1 fun u ↦ by
        rw [one_mul]
        dsimp only [R_K_lin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Lp.norm_toLp, ← Submodule.norm_coe, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ (by
          rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self))
    have hRK_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E p (mu.restrict K)) (R_K (v k)))
        atTop (𝓝 (toWeakSpace ℝ (Lp E p (mu.restrict K)) (R_K v₀))) :=
      ((WeakSpace.map R_K).continuous.tendsto _).comp hweak
    have hk_le (k : ℕ) : ‖R_K (v k)‖ ^ p₀ ≤
        ∫ x, φ x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (R_K (v k))]
      have hcongr : ∫ x, ‖R_K (v k) x‖ ^ p₀ ∂(mu.restrict K) =
          ∫ x in K, ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu :=
        integral_congr_ae ((hmem_K (v k)).coeFn_toLp.mono fun x hx ↦ by
          dsimp only [R_K, LinearMap.mkContinuous_apply, R_K_lin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hx])
      rw [hcongr, ← integral_indicator hK_meas]
      let g_k : E → E := ⇑(v k : Lp E p (mu.restrict (⊤ : Opens E)))
      have hvk_int : Integrable (fun x ↦ ‖g_k x‖ ^ p₀) mu := by
        have hm' : MemLp g_k p mu := by
          have h : MemLp g_k p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
          rwa [Opens.coe_top, Measure.restrict_univ] at h
        exact hm'.integrable_norm_rpow hp0 hp_top
      have hφ_nonneg (x : E) : 0 ≤ φ x := (hfr x).1
      have hφ_le_one (x : E) : φ x ≤ 1 := (hfr x).2
      have hφ_vk_int : Integrable (fun x ↦ φ x * ‖g_k x‖ ^ p₀) mu :=
        hvk_int.mono' (φ.continuous.aestronglyMeasurable.mul hvk_int.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg x),
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hφ_le_one x))
      refine integral_mono (hvk_int.indicator hK_meas) hφ_vk_int fun x ↦ ?_
      by_cases hx : x ∈ K
      · have h1x : φ x = 1 := hfK hx
        rw [Set.indicator_of_mem hx, h1x, one_mul]
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (hφ_nonneg x) (Real.rpow_nonneg (norm_nonneg _) _)
    have hnorm_bound (k : ℕ) : ‖R_K (v k)‖ ≤
        (∫ x, φ x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu) ^ (1 / p₀) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hk_le k)
        (by positivity : 0 ≤ 1 / p₀)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp₀_pos.ne', Real.rpow_one] at h
    have hRK_v₀_le : ‖R_K v₀‖ ^ p₀ ≤ ∫ x, φ x ∂μ := by
      have hlim_rpow :=
        ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p₀)).continuousAt.tendsto).comp
          (hμ_vague φ)
      have hnorm_le : ‖R_K v₀‖ ≤ (∫ x, φ x ∂μ) ^ (1 / p₀) := by
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        have hlt : (∫ x, φ x ∂μ) ^ (1 / p₀) < (∫ x, φ x ∂μ) ^ (1 / p₀) + ε / 2 := by linarith
        have hev : ∀ᶠ k in atTop, ‖R_K (v k)‖ ≤ (∫ x, φ x ∂μ) ^ (1 / p₀) + ε / 2 := by
          filter_upwards [hlim_rpow.eventually (Iio_mem_nhds hlt)] with k hk
          exact (hnorm_bound k).trans hk.le
        linarith [norm_le_of_tendsto_toWeakSpace_of_eventually_le hRK_weak hev]
      have hpow := Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp₀_pos.le
      have hφ_int_nn : 0 ≤ ∫ x, φ x ∂μ := integral_nonneg fun x ↦ (hfr x).1
      rwa [← Real.rpow_mul hφ_int_nn, one_div_mul_cancel hp₀_pos.ne', Real.rpow_one] at hpow
    have hRK_v₀_eq : ‖R_K v₀‖ ^ p₀ = ∫ x in K, ‖g₀ x‖ ^ p₀ ∂mu := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (R_K v₀)]
      exact integral_congr_ae ((hmem_K v₀).coeFn_toLp.mono fun x hx ↦ by
        dsimp only [R_K, LinearMap.mkContinuous_apply, R_K_lin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hx])
    have hφ_μ_le : ∫ x, φ x ∂μ ≤ (μ U).toReal := by
      have hind : Integrable (U.indicator fun _ : E ↦ (1 : ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hU.measurableSet
      calc ∫ x, φ x ∂μ ≤ ∫ x, U.indicator (fun _ : E ↦ (1 : ℝ)) x ∂μ :=
              integral_mono φ.integrable hind fun x ↦ by
                by_cases hx : x ∈ U
                · rw [Set.indicator_of_mem hx]; exact (hfr x).2
                · have h0 : φ x = 0 :=
                    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hfU hm)
                  rw [Set.indicator_of_notMem hx, h0]
        _ = (μ U).toReal := by
              rw [integral_indicator_const _ hU.measurableSet, smul_eq_mul, mul_one,
                measureReal_def]
    linarith
  have hfin_sum : ∀ F : Finset ν'.positiveSingletons,
      ∑ x ∈ F, S ^ (-p₀) * (ν' {(x : E)}).toReal ^ (p₀ / q₀) ≤
        (μ univ).toReal - ‖v₀‖ ^ p₀ := by
    intro F
    classical
    let S_pts : Finset E := F.image Subtype.val
    let U : Set E := (S_pts : Set E)ᶜ
    have hU_open : IsOpen U := S_pts.finite_toSet.isClosed.isOpen_compl
    let K_seq : ℕ → Set E := fun m ↦
      closedBall (0 : E) ((m : ℝ) + 1) \ ⋃ y ∈ S_pts, ball y (1 / ((m : ℝ) + 1))
    have hK_cpt (m : ℕ) : IsCompact (K_seq m) :=
      (isCompact_closedBall 0 _).diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
    have hK_meas (m : ℕ) : MeasurableSet (K_seq m) := (hK_cpt m).isClosed.measurableSet
    have hK_sub (m : ℕ) : K_seq m ⊆ U := fun z hz hmem ↦
      hz.2 (mem_biUnion hmem (mem_ball_self (by positivity)))
    have hKm_le (m : ℕ) : ∫ x in K_seq m, ‖g₀ x‖ ^ p₀ ∂mu ≤ (μ U).toReal :=
      hK_le_U (hK_cpt m) hU_open (hK_sub m)
    have hKm_tend : Tendsto (fun m : ℕ ↦ ∫ x in K_seq m, ‖g₀ x‖ ^ p₀ ∂mu)
        atTop (𝓝 (‖v₀‖ ^ p₀)) := by
      rw [← hg₀_norm_eq]
      have hnull : mu (S_pts : Set E) = 0 :=
        S_pts.finite_toSet.measure_zero mu
      have hae_U : ∀ᵐ x ∂mu, x ∈ U := by
        rw [ae_iff]
        exact measure_mono_null (fun x hx ↦ by simpa [U] using hx) hnull
      have hdom := tendsto_integral_of_dominated_convergence (fun x ↦ ‖g₀ x‖ ^ p₀)
        (F := fun (m : ℕ) x ↦ (K_seq m).indicator (fun y ↦ ‖g₀ y‖ ^ p₀) x)
        (fun m ↦ hg₀_int.aestronglyMeasurable.indicator (hK_meas m)) hg₀_int
        (fun m ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ K_seq m
          · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          · rw [Set.indicator_of_notMem hx, norm_zero]
            exact Real.rpow_nonneg (norm_nonneg _) _)
        (by
          filter_upwards [hae_U] with x hxU
          obtain ⟨m₁, hm₁⟩ := exists_nat_ge ‖x‖
          have hex_m₂ : ∃ m₂ : ℕ, ∀ y ∈ S_pts, 1 / ((m₂ : ℝ) + 1) ≤ dist x y := by
            by_cases hne : S_pts.Nonempty
            · have hpos : ∀ y ∈ S_pts, 0 < dist x y := fun y hy ↦
                dist_pos.mpr fun hxy ↦ hxU (hxy ▸ hy)
              obtain ⟨y₀, hy₀, hmin⟩ := S_pts.exists_min_image (fun y ↦ dist x y) hne
              obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt (hpos y₀ hy₀)
              exact ⟨m₂, fun y hy ↦ hm₂.le.trans (hmin y hy)⟩
            · exact ⟨0, fun y hy ↦ False.elim (hne ⟨y, hy⟩)⟩
          obtain ⟨m₂, hm₂⟩ := hex_m₂
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max m₁ m₂, fun m hm ↦ ?_⟩)
          have hx_in : x ∈ K_seq m := by
            refine ⟨?_, ?_⟩
            · rw [mem_closedBall_zero_iff]
              have : (m₁ : ℝ) ≤ m := Nat.cast_le.mpr (le_of_max_le_left hm)
              linarith
            · simp only [mem_iUnion, mem_ball, not_exists, not_lt]
              intro y hy
              have hm₂_le : (m₂ : ℝ) ≤ m := Nat.cast_le.mpr (le_of_max_le_right hm)
              exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (hm₂ y hy)
          dsimp only
          rw [Set.indicator_of_mem hx_in])
      exact hdom.congr fun m ↦ integral_indicator (hK_meas m)
    have hv₀_le_μU : ‖v₀‖ ^ p₀ ≤ (μ U).toReal :=
      le_of_tendsto hKm_tend (Eventually.of_forall hKm_le)
    have hμ_split : (μ U).toReal + ∑ x ∈ F, (μ {(x : E)}).toReal = (μ univ).toReal := by
      have hS_meas : MeasurableSet (S_pts : Set E) := S_pts.finite_toSet.measurableSet
      have huniv : μ U + μ (S_pts : Set E) = μ univ := by
        dsimp only [U]
        rw [add_comm]
        exact measure_add_measure_compl hS_meas
      have hS_sum : μ (S_pts : Set E) = ∑ x ∈ F, μ {(x : E)} := by
        have hdisj : PairwiseDisjoint (F : Set ν'.positiveSingletons)
            (fun x ↦ ({(x : E)} : Set E)) :=
          fun a _ b _ hab ↦ disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hab)
        have hbi : (S_pts : Set E) = ⋃ x ∈ F, ({(x : E)} : Set E) := by
          ext z; simp [S_pts]
        rw [hbi, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
      have htoR := congrArg ENNReal.toReal huniv
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hS_sum,
        ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ _] at htoR
      exact htoR
    have hterm_le : ∑ x ∈ F, S ^ (-p₀) * (ν' {(x : E)}).toReal ^ (p₀ / q₀) ≤
        ∑ x ∈ F, (μ {(x : E)}).toReal := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hatom (x : E)) (Real.rpow_nonneg hS.le (-p₀))
      rwa [← mul_assoc, ← Real.rpow_add hS, neg_add_cancel, Real.rpow_zero, one_mul] at h1
    linarith
  have hnonneg : ∀ x : ν'.positiveSingletons,
      0 ≤ S ^ (-p₀) * (ν' {(x : E)}).toReal ^ (p₀ / q₀) := fun _ ↦
    mul_nonneg (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hsum : Summable (fun x : ν'.positiveSingletons ↦
      S ^ (-p₀) * (ν' {(x : E)}).toReal ^ (p₀ / q₀)) :=
    summable_of_sum_le hnonneg hfin_sum
  have htsum_le : (∑' x : ν'.positiveSingletons,
      S ^ (-p₀) * (ν' {(x : E)}).toReal ^ (p₀ / q₀)) ≤ (μ univ).toReal - ‖v₀‖ ^ p₀ :=
    hsum.tsum_le_of_sum_le hfin_sum
  exact ⟨hsum, by linarith⟩

/-- **Inequality (IV) (Concentration-compactness escape at infinity)**:
testing `(1 - χ_R) • v_k` with radial smooth cutoffs equal to `1` on `closedBall 0 R` and
supported in `closedBall 0 (2R)` and sending `k → ∞` then `R → ∞` yields
`(1 - (ν univ).toReal) ^ (p.toReal / pstar.toReal) ≤
  S ^ p.toReal * (S ^ (-p.toReal) - (μ univ).toReal)`. -/
theorem escape_infinity_rpow_le
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {S : ℝ} (hS : 0 < S)
    (hSob : ∀ u : D1p0 mu ⊤ p, ‖D1p0.sobolevEmbeddingL hexp u‖ ≤ S * ‖u‖)
    {v : ℕ → D1p0 mu ⊤ p} {v₀ : D1p0 mu ⊤ p}
    (hv_pstar : ∀ k, ‖D1p0.sobolevEmbeddingL hexp (v k)‖ = 1)
    (hv_grad : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 (S⁻¹)))
    (hloc : ∀ K : Set E, IsCompact K →
      Tendsto (fun k ↦ eLpNorm ((D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) -
        (D1p0.sobolevEmbeddingL hexp v₀ : E → ℝ)) p (mu.restrict K)) atTop (𝓝 0))
    {ν μ : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hν_univ_le : (ν univ).toReal ≤ 1)
    (hμ_univ_le : (μ univ).toReal ≤ S ^ (-p.toReal))
    (hν_vague : ∀ φ : C_c(E, ℝ), Tendsto
      (fun k ↦ ∫ x, φ x * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ pstar.toReal ∂mu)
      atTop (𝓝 (∫ x, φ x ∂ν)))
    (hμ_vague : ∀ φ : C_c(E, ℝ), Tendsto
      (fun k ↦ ∫ x, φ x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂mu)
      atTop (𝓝 (∫ x, φ x ∂μ))) :
    (1 - (ν univ).toReal) ^ (p.toReal / pstar.toReal) ≤
      S ^ p.toReal * (S ^ (-p.toReal) - (μ univ).toReal) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨hnt, hp₀_pos, hq₀_pos, hf₀_mem, hf₀_int⟩ :=
    memLp_and_integrable_rpow_sobolevEmbeddingL (mu := mu) hp hpstar hexp v₀
  have : Nontrivial E := hnt
  obtain ⟨hp0, hp_top, hpstar0, -, hn_pos, -, hp_lt_pstar_real, hexp_real⟩ :=
    sobolev_exp_props (E := E) hp hpstar hexp
  set p₀ : ℝ := p.toReal
  set q₀ : ℝ := pstar.toReal
  let f₀ : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp v₀)
  have hvk_pstar_int (k : ℕ) :
      Integrable (fun x ↦ |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀) mu ∧
      ∫ x, |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ ∂mu = 1 := by
    let f_k : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (v k))
    have hm : MemLp f_k pstar mu := by
      have h : MemLp f_k pstar (mu.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    refine ⟨by simpa only [f_k, Real.norm_eq_abs] using hm.integrable_norm_rpow hpstar0 hpstar, ?_⟩
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpstar0 hpstar (D1p0.sobolevEmbeddingL hexp (v k))
    have h2 : ∫ x, ‖f_k x‖ ^ q₀ ∂(mu.restrict (⊤ : Opens E)) = ∫ x, ‖f_k x‖ ^ q₀ ∂mu := by
      rw [Opens.coe_top, Measure.restrict_univ]
    have h1' : ∫ x, ‖f_k x‖ ^ q₀ ∂mu = ‖D1p0.sobolevEmbeddingL hexp (v k)‖ ^ q₀ := h2.symm.trans h1
    rw [hv_pstar k, Real.one_rpow] at h1'
    simpa only [f_k, Real.norm_eq_abs] using h1'
  have hvk_grad_int (k : ℕ) :
      Integrable (fun x ↦ ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀) mu ∧
      ∫ x, ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu = ‖v k‖ ^ p₀ := by
    let g_k : E → E := ⇑(v k : Lp E p (mu.restrict (⊤ : Opens E)))
    have hm : MemLp g_k p mu := by
      have h : MemLp g_k p (mu.restrict (⊤ : Opens E)) := Lp.memLp _
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    refine ⟨hm.integrable_norm_rpow hp0 hp_top, ?_⟩
    rw [← Submodule.norm_coe]
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top
      (v k : Lp E p (mu.restrict (⊤ : Opens E)))
    have h2 : ∫ x, ‖g_k x‖ ^ p₀ ∂(mu.restrict (⊤ : Opens E)) = ∫ x, ‖g_k x‖ ^ p₀ ∂mu := by
      rw [Opens.coe_top, Measure.restrict_univ]
    exact h2.symm.trans h1
  have hv_grad_p₀ : Tendsto (fun k ↦ ‖v k‖ ^ p₀) atTop (𝓝 (S ^ (-p₀))) := by
    have h := ((Real.continuous_rpow_const hp₀_pos.le).continuousAt.tendsto).comp hv_grad
    rwa [Function.comp_def, Real.inv_rpow hS.le, ← Real.rpow_neg hS.le] at h
  obtain ⟨c_cut, hc_nonneg, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  set K_const : ℝ := 2 * c_cut * (mu (ball (0 : E) 1)).toReal ^ (1 / p₀ - 1 / q₀)
  have hbound_R : ∀ R : ℝ, 0 < R →
      (1 - (ν univ).toReal) ^ (1 / q₀) ≤
        S * ((S ^ (-p₀) - (μ (ball (0 : E) R)).toReal) ^ (1 / p₀) +
          K_const * (∫ x in (ball (0 : E) R)ᶜ, |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀)) := by
    intro R hR
    obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_supp, hχ_grad, -⟩ :=
      hcut (0 : E) hR.le (by linarith : R < 2 * R)
    have hχ_cpt : HasCompactSupport χ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
        (subset_tsupport χ |>.trans hχ_supp)
    have hχ_mem (x : E) : χ x ∈ Icc (0 : ℝ) 1 := hχ_range (mem_range_self x)
    have hk_ineq (k : ℕ) :=
      D1p0.compl_cutoff_sharpSobolev_le hp hpstar hexp hS.le hSob hχ_smooth hχ_cpt (v k)
    have hη_supp {r : ℝ} (hr : 0 < r) :
        HasCompactSupport (fun x ↦ 1 - |1 - χ x| ^ r) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
      intro x hx; rw [Function.mem_support] at hx; by_contra hx_not
      have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx_not (hχ_supp hm)
      exact hx (by simp [h0])
    let η_q : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ 1 - |1 - χ x| ^ q₀,
        continuous_const.sub ((continuous_const.sub hχ_smooth.continuous).abs.rpow_const
          fun _ ↦ Or.inr hq₀_pos.le)⟩, hη_supp hq₀_pos⟩
    let η_p : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ 1 - |1 - χ x| ^ p₀,
        continuous_const.sub ((continuous_const.sub hχ_smooth.continuous).abs.rpow_const
          fun _ ↦ Or.inr hp₀_pos.le)⟩, hη_supp hp₀_pos⟩
    have h1_sub_mem (x : E) : 0 ≤ |1 - χ x| ∧ |1 - χ x| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [(hχ_mem x).2])]
      exact ⟨by linarith [(hχ_mem x).2], by linarith [(hχ_mem x).1]⟩
    have hLHS_id (k : ℕ) :
        ∫ x, |1 - χ x| ^ q₀ * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ ∂mu =
          1 - ∫ x, η_q x * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ ∂mu := by
      have hint1 := (hvk_pstar_int k).1
      have hint_η : Integrable
          (fun x ↦ η_q x * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀) mu :=
        hint1.mono' (η_q.continuous.aestronglyMeasurable.mul hint1.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            have hη01 : 0 ≤ η_q x ∧ η_q x ≤ 1 :=
              ⟨sub_nonneg.mpr (Real.rpow_le_one (h1_sub_mem x).1 (h1_sub_mem x).2 hq₀_pos.le),
                sub_le_self _ (Real.rpow_nonneg (h1_sub_mem x).1 _)⟩
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη01.1,
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hη01.2)
      calc ∫ x, |1 - χ x| ^ q₀ * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ ∂mu
          = ∫ x, (|(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ -
              η_q x * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀) ∂mu :=
            integral_congr_ae (Eventually.of_forall fun x ↦ by
              dsimp only [η_q, ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk]; ring)
        _ = 1 - ∫ x, η_q x * |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ ∂mu := by
            rw [integral_sub hint1 hint_η, (hvk_pstar_int k).2]
    have hRHS1_id (k : ℕ) :
        ∫ x, |1 - χ x| ^ p₀ * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu =
          ‖v k‖ ^ p₀ -
            ∫ x, η_p x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu := by
      have hint1 := (hvk_grad_int k).1
      have hint_η : Integrable
          (fun x ↦ η_p x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀) mu :=
        hint1.mono' (η_p.continuous.aestronglyMeasurable.mul hint1.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            have hη01 : 0 ≤ η_p x ∧ η_p x ≤ 1 :=
              ⟨sub_nonneg.mpr (Real.rpow_le_one (h1_sub_mem x).1 (h1_sub_mem x).2 hp₀_pos.le),
                sub_le_self _ (Real.rpow_nonneg (h1_sub_mem x).1 _)⟩
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη01.1,
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hη01.2)
      calc ∫ x, |1 - χ x| ^ p₀ * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu
          = ∫ x, (‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ -
              η_p x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀) ∂mu :=
            integral_congr_ae (Eventually.of_forall fun x ↦ by
              dsimp only [η_p, ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk]; ring)
        _ = ‖v k‖ ^ p₀ -
              ∫ x, η_p x * ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu := by
            rw [integral_sub hint1 hint_η, (hvk_grad_int k).2]
    have hLHS_tend : Tendsto
        (fun k ↦ (∫ x, |1 - χ x| ^ q₀ *
          |(D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x| ^ q₀ ∂mu) ^ (1 / q₀))
        atTop (𝓝 ((1 - ∫ x, η_q x ∂ν) ^ (1 / q₀))) := by
      simp_rw [hLHS_id]
      exact ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q₀)).continuousAt.tendsto).comp
        (tendsto_const_nhds.sub (hν_vague η_q))
    have hRHS1_tend : Tendsto
        (fun k ↦ (∫ x, |1 - χ x| ^ p₀ *
          ‖(v k : Lp E p (mu.restrict (⊤ : Opens E))) x‖ ^ p₀ ∂mu) ^ (1 / p₀))
        atTop (𝓝 ((S ^ (-p₀) - ∫ x, η_p x ∂μ) ^ (1 / p₀))) := by
      simp_rw [hRHS1_id]
      exact ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p₀)).continuousAt.tendsto).comp
        (hv_grad_p₀.sub (hμ_vague η_p))
    let A_R : Set E := closedBall (0 : E) (2 * R) \ ball (0 : E) R
    have hAR_meas : MeasurableSet A_R :=
      isClosed_closedBall.measurableSet.diff measurableSet_ball
    have hAR_fin : mu A_R ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt isBounded_closedBall.measure_lt_top).ne
    have hgrad_zero_AR : ∀ x, x ∉ A_R → ∇ χ x = 0 := by
      intro x hx
      by_cases hx_in : x ∈ ball (0 : E) R
      · have heq : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hx_in] with y hy
          exact hχ_one (ball_subset_closedBall hy)
        rw [_root_.gradient, heq.fderiv_eq, fderiv_const_apply, map_zero]
      · have hx_out : x ∉ closedBall (0 : E) (2 * R) := fun hm ↦ hx ⟨hm, hx_in⟩
        rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ fun hm ↦ hx_out (hχ_supp hm), map_zero]
    obtain ⟨hf₀_grad_mem, hf₀_grad_le⟩ :=
      eLpNorm_smul_gradient_toReal_le hp hpstar hexp hf₀_mem hχ_smooth hAR_meas hAR_fin
        hgrad_zero_AR (div_nonneg hc_nonneg hR.le) fun x _ ↦ by
          have hg := hχ_grad x; rwa [show 2 * R - R = R by ring] at hg
    have hfk_meas (k : ℕ) : AEStronglyMeasurable
        (D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) mu := by
      let fk : E → ℝ := ⇑(D1p0.sobolevEmbeddingL hexp (v k))
      have h : AEStronglyMeasurable fk (mu.restrict (⊤ : Opens E)) :=
        Lp.aestronglyMeasurable (D1p0.sobolevEmbeddingL hexp (v k))
      rwa [Opens.coe_top, Measure.restrict_univ] at h
    have hRHS2_tend := tendsto_eLpNorm_smul_gradient_toReal hfk_meas hf₀_mem.aestronglyMeasurable
      hχ_smooth hχ_cpt hf₀_grad_mem (hloc (tsupport χ) hχ_cpt)
    have hlim_ineq : (1 - ∫ x, η_q x ∂ν) ^ (1 / q₀) ≤
        S * ((S ^ (-p₀) - ∫ x, η_p x ∂μ) ^ (1 / p₀) +
          (eLpNorm (fun x ↦ f₀ x • ∇ χ x) p mu).toReal) :=
      le_of_tendsto_of_tendsto hLHS_tend
        ((hRHS1_tend.add hRHS2_tend).const_mul S) (Eventually.of_forall hk_ineq)
    have hηq_le_ν : ∫ x, η_q x ∂ν ≤ (ν univ).toReal := by
      calc ∫ x, η_q x ∂ν ≤ ∫ _ : E, (1 : ℝ) ∂ν :=
              integral_mono η_q.integrable (integrable_const 1) fun x ↦ by
                simp only [η_q, ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk]
                exact sub_le_self _ (Real.rpow_nonneg (abs_nonneg _) _)
        _ = (ν univ).toReal := by rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
    have hν_inf_le : (1 - (ν univ).toReal) ^ (1 / q₀) ≤ (1 - ∫ x, η_q x ∂ν) ^ (1 / q₀) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hν_univ_le) (by linarith) (by positivity)
    have hμ_ball_le_ηp : (μ (ball (0 : E) R)).toReal ≤ ∫ x, η_p x ∂μ := by
      have hind : Integrable ((ball (0 : E) R).indicator fun _ : E ↦ (1 : ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator measurableSet_ball
      calc (μ (ball (0 : E) R)).toReal
          = ∫ x, (ball (0 : E) R).indicator (fun _ : E ↦ (1 : ℝ)) x ∂μ := by
              rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one,
                measureReal_def]
        _ ≤ ∫ x, η_p x ∂μ := integral_mono hind η_p.integrable fun x ↦ by
              by_cases hx : x ∈ ball (0 : E) R
              · simp [hx, η_p, hχ_one (ball_subset_closedBall hx), Real.zero_rpow hp₀_pos.ne']
              · simp only [Set.indicator_of_notMem hx, η_p, ContinuousMap.coe_mk,
                  CompactlySupportedContinuousMap.coe_mk]
                exact sub_nonneg.mpr (Real.rpow_le_one (h1_sub_mem x).1 (h1_sub_mem x).2 hp₀_pos.le)
    have hηp_le_μ : ∫ x, η_p x ∂μ ≤ (μ univ).toReal := by
      calc ∫ x, η_p x ∂μ ≤ ∫ _ : E, (1 : ℝ) ∂μ :=
              integral_mono η_p.integrable (integrable_const 1) fun x ↦ by
                simp only [η_p, ContinuousMap.coe_mk, CompactlySupportedContinuousMap.coe_mk]
                exact sub_le_self _ (Real.rpow_nonneg (abs_nonneg _) _)
        _ = (μ univ).toReal := by rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
    have hμ_inf_le : (S ^ (-p₀) - ∫ x, η_p x ∂μ) ^ (1 / p₀) ≤
        (S ^ (-p₀) - (μ (ball (0 : E) R)).toReal) ^ (1 / p₀) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have hf₀_scale : (eLpNorm (fun x ↦ f₀ x • ∇ χ x) p mu).toReal ≤
        K_const * (∫ x in (ball (0 : E) R)ᶜ, |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀) := by
      have hexp_diff : 1 / p₀ - 1 / q₀ = 1 / (finrank ℝ E : ℝ) := by
        simp only [one_div]; linarith [hexp_real]
      have hr_exp : (finrank ℝ E : ℝ) * (1 / p₀ - 1 / q₀) = 1 := by
        rw [hexp_diff, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))]
      have hvol_le : (mu A_R).toReal ^ (1 / p₀ - 1 / q₀) ≤
          2 * R * (mu (ball (0 : E) 1)).toReal ^ (1 / p₀ - 1 / q₀) := by
        have hle1 : (mu A_R).toReal ≤ (mu (closedBall (0 : E) (2 * R))).toReal :=
          ENNReal.toReal_mono isBounded_closedBall.measure_lt_top.ne (measure_mono sdiff_subset)
        have hvol_eq : (mu (closedBall (0 : E) (2 * R))).toReal ^ (1 / p₀ - 1 / q₀) =
            2 * R * (mu (ball (0 : E) 1)).toReal ^ (1 / p₀ - 1 / q₀) := by
          rw [Measure.addHaar_closedBall mu (0 : E) (by positivity : (0 : ℝ) ≤ 2 * R),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
            ← Real.rpow_natCast (2 * R), ← Real.rpow_mul (by positivity : 0 ≤ 2 * R),
            hr_exp, Real.rpow_one]
        exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hle1
          (sub_nonneg.mpr (one_div_le_one_div_of_le hp₀_pos hp_lt_pstar_real.le))).trans_eq hvol_eq
      have hint_sub : ∫ x in A_R, |f₀ x| ^ q₀ ∂mu ≤
          ∫ x in (ball (0 : E) R)ᶜ, |f₀ x| ^ q₀ ∂mu :=
        setIntegral_mono_set hf₀_int.integrableOn
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Eventually.of_forall fun _ hx ↦ hx.2)
      have hrpow_sub : (∫ x in A_R, |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀) ≤
          (∫ x in (ball (0 : E) R)ᶜ, |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀) :=
        Real.rpow_le_rpow
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_sub (by positivity)
      calc (eLpNorm (fun x ↦ f₀ x • ∇ χ x) p mu).toReal
          ≤ c_cut / R * (mu A_R).toReal ^ (1 / p₀ - 1 / q₀) *
              (∫ x in A_R, |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀) := hf₀_grad_le
        _ ≤ c_cut / R * (2 * R * (mu (ball (0 : E) 1)).toReal ^ (1 / p₀ - 1 / q₀)) *
              (∫ x in (ball (0 : E) R)ᶜ, |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hvol_le (div_nonneg hc_nonneg hR.le))
              hrpow_sub (Real.rpow_nonneg
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
              (mul_nonneg (div_nonneg hc_nonneg hR.le) (by positivity))
        _ = K_const * (∫ x in (ball (0 : E) R)ᶜ, |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀) := by
            dsimp only [K_const]; field_simp [hR.ne']
    exact hν_inf_le.trans (hlim_ineq.trans (mul_le_mul_of_nonneg_left
      (add_le_add hμ_inf_le hf₀_scale) hS.le))
  let R_seq : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  have hR_pos (m : ℕ) : 0 < R_seq m := by dsimp [R_seq]; positivity
  have hμ_tend : Tendsto (fun m : ℕ ↦ (μ (ball (0 : E) (R_seq m))).toReal)
      atTop (𝓝 ((μ univ).toReal)) := by
    have hUnion : (⋃ m : ℕ, ball (0 : E) (R_seq m)) = univ := by
      ext x; simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true, R_seq]
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖; exact ⟨m, by linarith⟩
    have hmono : Monotone (fun m : ℕ ↦ ball (0 : E) (R_seq m)) := fun a b hab ↦
      ball_subset_ball (by dsimp [R_seq]; gcongr)
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hUnion] at ht
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht
  have hf₀_tail_tend : Tendsto
      (fun m : ℕ ↦ ∫ x in (ball (0 : E) (R_seq m))ᶜ, |f₀ x| ^ q₀ ∂mu) atTop (𝓝 0) := by
    have h0 : ∫ _ : E, (0 : ℝ) ∂mu = 0 := integral_zero _ _
    rw [← h0]
    have hdom := tendsto_integral_of_dominated_convergence (fun x ↦ |f₀ x| ^ q₀)
      (F := fun (m : ℕ) x ↦ ((ball (0 : E) (R_seq m))ᶜ).indicator (fun y ↦ |f₀ y| ^ q₀) x)
      (fun m ↦ hf₀_int.aestronglyMeasurable.indicator measurableSet_ball.compl) hf₀_int
      (fun m ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ (ball (0 : E) (R_seq m))ᶜ
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall fun x ↦ by
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖x‖
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
        have hx_in : x ∈ ball (0 : E) (R_seq m) := by
          rw [mem_ball_zero_iff]; dsimp [R_seq]
          have : (m₀ : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
        have hx_not : x ∉ (ball (0 : E) (R_seq m))ᶜ := fun h ↦ h hx_in
        dsimp only; rw [Set.indicator_of_notMem hx_not])
    exact hdom.congr fun m ↦ integral_indicator measurableSet_ball.compl
  have hRHS_lim : Tendsto
      (fun m : ℕ ↦ S * ((S ^ (-p₀) - (μ (ball (0 : E) (R_seq m))).toReal) ^ (1 / p₀) +
        K_const * (∫ x in (ball (0 : E) (R_seq m))ᶜ, |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀)))
      atTop (𝓝 (S * (S ^ (-p₀) - (μ univ).toReal) ^ (1 / p₀))) := by
    have ht1 : Tendsto (fun m : ℕ ↦ (S ^ (-p₀) - (μ (ball (0 : E) (R_seq m))).toReal) ^ (1 / p₀))
        atTop (𝓝 ((S ^ (-p₀) - (μ univ).toReal) ^ (1 / p₀))) :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p₀)).continuousAt.tendsto).comp
        (tendsto_const_nhds.sub hμ_tend)
    have ht2 : Tendsto
        (fun m : ℕ ↦ K_const * (∫ x in (ball (0 : E) (R_seq m))ᶜ, |f₀ x| ^ q₀ ∂mu) ^ (1 / q₀))
        atTop (𝓝 0) := by
      have hrp := ((Real.continuous_rpow_const
        (by positivity : 0 ≤ 1 / q₀)).continuousAt.tendsto).comp hf₀_tail_tend
      rw [Real.zero_rpow (by positivity : 1 / q₀ ≠ 0)] at hrp
      simpa using hrp.const_mul K_const
    simpa using (ht1.add ht2).const_mul S
  have h1q : (1 - (ν univ).toReal) ^ (1 / q₀) ≤ S * (S ^ (-p₀) - (μ univ).toReal) ^ (1 / p₀) :=
    ge_of_tendsto hRHS_lim (Eventually.of_forall fun m ↦ hbound_R (R_seq m) (hR_pos m))
  have hp_pow := Real.rpow_le_rpow
    (Real.rpow_nonneg (sub_nonneg.mpr hν_univ_le) _) h1q hp₀_pos.le
  rw [← Real.rpow_mul (sub_nonneg.mpr hν_univ_le), one_div_mul_eq_div,
    Real.mul_rpow hS.le (Real.rpow_nonneg (sub_nonneg.mpr hμ_univ_le) _),
    ← Real.rpow_mul (sub_nonneg.mpr hμ_univ_le), one_div_mul_cancel hp₀_pos.ne',
    Real.rpow_one] at hp_pow
  exact hp_pow

end LionsMeasureInequalities

/-! ### 3. Concrete `[Nontrivial]` non-vacuity witness -/

/-- Concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`p₀ = 2`, `q₀ = 6`,
`S = 1`): Dirac mass `Measure.dirac 0` satisfies the smooth compactly supported reverse Hölder
hypothesis of `excess_measure_diffusePart_eq_zero_of_contDiff_reverseHolder` with diffuse part `0`
and unit atomic mass. -/
theorem concentrationMeasure_dirac_witness :
    let ν : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac 0
    ν ≠ 0 ∧ ν.diffusePart = 0 ∧
      (∑' x : ν.positiveSingletons, (ν {(x : EuclideanSpace ℝ (Fin 3))}).toReal) = 1 := by
  intro ν
  have hne : ν ≠ 0 := fun h0 ↦ by
    have h1 : ν univ = 0 := by rw [h0]; simp
    simp [ν] at h1
  obtain ⟨hdiff, htsum⟩ := excess_measure_diffusePart_eq_zero_of_contDiff_reverseHolder
    (ν := ν) (μ_tilde := ν) (p₀ := 2) (q₀ := 6) (S := 1)
    (by norm_num) (by norm_num) (by norm_num) fun φ _ _ ↦ by
      simp only [ν, integral_dirac, one_mul, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
  rw [show (ν univ).toReal = 1 by simp [ν]] at htsum
  exact ⟨hne, hdiff, htsum⟩

end TauCeti
