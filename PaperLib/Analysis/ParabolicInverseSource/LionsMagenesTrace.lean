module

public import PaperLib.Analysis.ParabolicInverseSource.FoldedConvolution

import PaperLib.Analysis.ParabolicInverseSource.DirichletTrace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Lions--Magenes $H^1(\Omega)$ Endpoint Trace Convergence for Strong $H^{2,1}$ Solutions

This module establishes the Lions--Magenes endpoint $H^1(\Omega)$ trace convergence for folded
temporal mollifications of any strong parabolic Sobolev Dirichlet function
`TauCeti.PDE.IsParabolicStrongH21Dirichlet` on $\Omega \times [a, b]$ ($a < b$):

* At both temporal endpoints $t_0 \in \{a, b\}$, the mollified solutions $z_{\varepsilon_k}(\cdot,
  t_0)$ converge to $z(\cdot, t_0)$ in $L^2(\Omega)$ (from the temporal fundamental theorem of
  calculus and Cauchy--Schwarz) and their mollified spatial gradients $g_{\varepsilon_k}(\cdot,
  t_0)$ converge to $\nabla_x z(\cdot, t_0)$ in $L^2(\Omega; \mathbb{R}^n)$ (by lifting the
  time-derivative differences into $W^{1,2}_0(\Omega)$ via `mem_w1p0Submodule_of_div_ibp`, testing
  Green's first identity for $z_{\varepsilon_j} - z_{\varepsilon_k}$ against smooth compactly
  supported approximants, and integrating the resulting energy identity in time).

## Main declarations

* `ParabolicInverseSource.tendsto_timeFoldConv_endpoints_strongH21`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open TopologicalSpace (Opens)
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian Topology

namespace ParabolicInverseSource

section EndpointTrace

variable {n : ℕ}

private lemma integrable_prod_Ioc_of_integrableOn_Icc_lm {X W : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {a b : ℝ} {f : X × ℝ → W} [NormedAddCommGroup W]
    (hf : IntegrableOn f (Set.univ ×ˢ Set.Icc a b) (μ.prod volume)) :
    Integrable f (μ.prod (volume.restrict (Set.Ioc a b))) := by
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
  exact hf.mono_set (Set.prod_mono_right Set.Ioc_subset_Icc_self)

private lemma contDiff_vector_memLp_bulk_lm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : Continuous W) :
    MemLp W 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  rcases (closure Ω).eq_empty_or_nonempty with h_emp | h_ne
  · have hΩe : Ω = ∅ := eq_empty_of_subset subset_closure (by simp [h_emp])
    exact MemLp.of_bound hW.measurable.aestronglyMeasurable 0 (by simp [hΩe])
  · obtain ⟨x₀, _, hx₀⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn h_ne hW.norm.continuousOn
    refine MemLp.of_bound hW.measurable.aestronglyMeasurable (max 0 ‖W x₀‖) ?_
    exact ae_restrict_of_ae_restrict_of_subset subset_closure
      ((ae_restrict_iff' measurableSet_closure).mpr
        (Eventually.of_forall fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)))

private lemma continuous_fderivDivergence_lm
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiff ℝ 1 W) :
    Continuous (fderivDivergence W) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hW).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiff_memLp_bulk_lm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  rcases (closure Ω).eq_empty_or_nonempty with h_emp | h_ne
  · have hΩe : Ω = ∅ := eq_empty_of_subset subset_closure (by simp [h_emp])
    exact MemLp.of_bound hf.measurable.aestronglyMeasurable 0 (by simp [hΩe])
  · obtain ⟨x₀, _, hx₀⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn h_ne hf.abs.continuousOn
    refine MemLp.of_bound hf.measurable.aestronglyMeasurable (max 0 |f x₀|) ?_
    exact ae_restrict_of_ae_restrict_of_subset subset_closure
      ((ae_restrict_iff' measurableSet_closure).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact (hx₀ hx).trans (le_max_right _ _)))

private lemma tendsto_timeFoldConv_endpoint_val {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hab : a < b)
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_nn : ∀ t, 0 ≤ K t)
    (hK_supp : ∀ t, 1 ≤ |t| → K t = 0) (hK_int : (∫ t in (-1 : ℝ)..1, K t) = 1)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < (b - a) / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in Ω, (timeFoldConv K a b (ε k) z (x, a) - z (x, a)) ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω, (timeFoldConv K a b (ε k) z (x, b) - z (x, b)) ^ 2)
        atTop (𝓝 0) := by
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  obtain ⟨hz_sq, _, hdtz_sq, _⟩ := strongH21_bulk_sq_integrableOn hz
  have hdtz_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun τ ↦ z (p.1, τ)) p.2 ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioc a b))) := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_prod_Ioc_of_integrableOn_Icc_lm hdtz_sq
  have hdtz_sq_x : ∀ᵐ x ∂(volume.restrict Ω),
      IntervalIntegrable (fun τ ↦ deriv (fun s ↦ z (x, s)) τ ^ 2) volume a b := by
    have hind : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (Set.univ ×ˢ Set.Icc a b).indicator
          (fun q ↦ deriv (fun s ↦ z (q.1, s)) q.2 ^ 2) p) ((volume.restrict Ω).prod volume) := by
      rw [integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)]
      simpa only [Real.norm_eq_abs, sq_abs] using hdtz_sq
    filter_upwards [hind.prod_right_ae] with x hx
    have heq : (Set.Icc a b).indicator (fun τ ↦ deriv (fun s ↦ z (x, s)) τ ^ 2) =
        fun τ ↦ (Set.univ ×ˢ Set.Icc a b).indicator
          (fun q ↦ deriv (fun s ↦ z (q.1, s)) q.2 ^ 2) (x, τ) := by
      ext τ; by_cases h : τ ∈ Set.Icc a b <;>
        simp only [Set.indicator_apply, Set.mem_prod, Set.mem_univ, true_and, h, ↓reduceIte]
    have hx_icc : IntegrableOn (fun τ ↦ deriv (fun s ↦ z (x, s)) τ ^ 2) (Set.Icc a b) volume :=
      (integrable_indicator_iff measurableSet_Icc).mp (heq ▸ hx)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hx_icc.mono_set Set.Ioc_subset_Icc_self)
  have hx_int_ab : Integrable (fun x ↦ ∫ τ in a..b, deriv (fun s ↦ z (x, s)) τ ^ 2)
      (volume.restrict Ω) := by
    simpa only [intervalIntegral.integral_of_le hab.le] using hdtz_prod.integral_prod_left
  let E_tot : ℝ := ∫ x in Ω, ∫ τ in a..b, deriv (fun s ↦ z (x, s)) τ ^ 2
  have h_pt_bound : ∀ t₀ ∈ Set.Icc a b,
      (t₀ = a ∨ t₀ = b) → ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict Ω),
      (timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)) ^ 2 ≤
        ε k * ∫ s in a..b, deriv (fun u ↦ z (x, u)) s ^ 2 := by
    intro t₀ ht₀ h_end k
    have hεk_pos := hε_pos k
    have hεk_lt := hε_lt k
    have hker_int1 : (∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ)) = 1 :=
      intervalIntegral_scaledMollifier_shift_eq_one hK_cont hK_supp hK_int hεk_pos hεk_lt.le ht₀
    have hker_cont : Continuous (fun τ ↦ scaledMollifier K (ε k) (t₀ - τ)) :=
      (continuous_scaledMollifier hK_cont (ε k)).comp (continuous_const.sub continuous_id)
    obtain ⟨_, hx_z_fold⟩ := integrableOn_sq_foldTime hab hz.measurable hz_sq
    filter_upwards [(TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.2.2.2.2.2.2.1,
      hdtz_sq_x, hx_z_fold]
      with x ⟨hdz_ii, hz_ftc⟩ hdz2_ii ⟨_, hz_fold_ii⟩
    let E_x : ℝ := ∫ s in a..b, deriv (fun u ↦ z (x, u)) s ^ 2
    have hEx_nn : 0 ≤ E_x := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hdiff_eq : timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀) =
        ∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ) *
          (z (x, foldTime a b τ) - z (x, t₀)) := by
      have hz_ii : IntervalIntegrable (fun τ ↦ scaledMollifier K (ε k) (t₀ - τ) *
          z (x, foldTime a b τ)) volume a' b' :=
        hz_fold_ii.continuousOn_mul hker_cont.continuousOn
      have hc_ii : IntervalIntegrable (fun τ ↦ scaledMollifier K (ε k) (t₀ - τ) *
          z (x, t₀)) volume a' b' :=
        (hker_cont.mul continuous_const).intervalIntegrable a' b'
      calc timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)
          = (∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ) * z (x, foldTime a b τ)) -
              (∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ)) * z (x, t₀) := by
            rw [timeFoldConv_apply]
            dsimp only [a', b']
            rw [hker_int1, one_mul]
            simp only [smul_eq_mul]
        _ = (∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ) * z (x, foldTime a b τ)) -
              ∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ) * z (x, t₀) := by
            rw [intervalIntegral.integral_mul_const]
        _ = ∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ) *
              (z (x, foldTime a b τ) - z (x, t₀)) := by
            rw [← intervalIntegral.integral_sub hz_ii hc_ii]
            exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    have hpt_bd : ∀ τ ∈ Set.Icc a' b',
        |scaledMollifier K (ε k) (t₀ - τ) * (z (x, foldTime a b τ) - z (x, t₀))| ≤
          scaledMollifier K (ε k) (t₀ - τ) * Real.sqrt (ε k * E_x) := by
      intro τ hτ
      have hker_nn := scaledMollifier_nonneg hK_nn hεk_pos (t₀ - τ)
      by_cases hfar : ε k ≤ |t₀ - τ|
      · rw [scaledMollifier_eq_zero_of_le_abs hK_supp hεk_pos hfar, zero_mul, abs_zero, zero_mul]
      · have hnear : |t₀ - τ| < ε k := lt_of_not_ge hfar
        rw [abs_mul, abs_of_nonneg hker_nn]
        refine mul_le_mul_of_nonneg_left ?_ hker_nn
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq_abs]
        have hfold_mem := foldTime_mem_Icc hab hτ
        rcases h_end with ht₀_eq | ht₀_eq
        · have hfold_le : foldTime a b τ ≤ a + ε k := by
            rw [ht₀_eq, abs_lt] at hnear; rw [foldTime_apply]; split_ifs <;> linarith
          have hdz_sub : IntervalIntegrable (fun s ↦ deriv (fun u ↦ z (x, u)) s) volume
              a (foldTime a b τ) :=
            hdz_ii.mono_set (by
              rw [Set.uIcc_of_le hfold_mem.1, Set.uIcc_of_le hab.le]
              exact Set.Icc_subset_Icc_right hfold_mem.2)
          have hdz2_sub : IntervalIntegrable (fun s ↦ deriv (fun u ↦ z (x, u)) s ^ 2) volume
              a (foldTime a b τ) :=
            hdz2_ii.mono_set (by
              rw [Set.uIcc_of_le hfold_mem.1, Set.uIcc_of_le hab.le]
              exact Set.Icc_subset_Icc_right hfold_mem.2)
          rw [ht₀_eq, hz_ftc (foldTime a b τ) hfold_mem]
          have hcs := sq_intervalIntegral_le_mul_integral_sq hfold_mem.1 hdz_sub hdz2_sub
          have hmono : (∫ s in a..(foldTime a b τ), deriv (fun u ↦ z (x, u)) s ^ 2) ≤ E_x := by
            dsimp only [E_x]
            rw [intervalIntegral.integral_of_le hfold_mem.1, intervalIntegral.integral_of_le hab.le]
            exact setIntegral_mono_set hdz2_ii.1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Set.Ioc_subset_Ioc_right hfold_mem.2).eventuallySubset
          exact hcs.trans (mul_le_mul (by linarith) hmono
            (intervalIntegral.integral_nonneg hfold_mem.1 fun _ _ ↦ sq_nonneg _) hεk_pos.le)
        · have hfold_ge : b - ε k ≤ foldTime a b τ := by
            rw [ht₀_eq, abs_lt] at hnear; rw [foldTime_apply]; split_ifs <;> linarith
          have hdz_sub : IntervalIntegrable (fun s ↦ deriv (fun u ↦ z (x, u)) s) volume
              (foldTime a b τ) b :=
            hdz_ii.mono_set (by
              rw [Set.uIcc_of_le hfold_mem.2, Set.uIcc_of_le hab.le]
              exact Set.Icc_subset_Icc_left hfold_mem.1)
          have hdz2_sub : IntervalIntegrable (fun s ↦ deriv (fun u ↦ z (x, u)) s ^ 2) volume
              (foldTime a b τ) b :=
            hdz2_ii.mono_set (by
              rw [Set.uIcc_of_le hfold_mem.2, Set.uIcc_of_le hab.le]
              exact Set.Icc_subset_Icc_left hfold_mem.1)
          have hftc_diff : z (x, foldTime a b τ) - z (x, b) =
              -(∫ s in (foldTime a b τ)..b, deriv (fun u ↦ z (x, u)) s) := by
            have h1 := hz_ftc (foldTime a b τ) hfold_mem
            have h2 := hz_ftc b ⟨hab.le, le_rfl⟩
            have hsp := intervalIntegral.integral_add_adjacent_intervals
              (hdz_ii.mono_set (by
                rw [Set.uIcc_of_le hfold_mem.1, Set.uIcc_of_le hab.le]
                exact Set.Icc_subset_Icc_right hfold_mem.2))
              hdz_sub
            linarith
          rw [ht₀_eq, hftc_diff, neg_sq]
          have hcs := sq_intervalIntegral_le_mul_integral_sq hfold_mem.2 hdz_sub hdz2_sub
          have hmono : (∫ s in (foldTime a b τ)..b, deriv (fun u ↦ z (x, u)) s ^ 2) ≤ E_x := by
            dsimp only [E_x]
            rw [intervalIntegral.integral_of_le hfold_mem.2, intervalIntegral.integral_of_le hab.le]
            exact setIntegral_mono_set hdz2_ii.1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Set.Ioc_subset_Ioc_left hfold_mem.1).eventuallySubset
          exact hcs.trans (mul_le_mul (by linarith) hmono
            (intervalIntegral.integral_nonneg hfold_mem.2 fun _ _ ↦ sq_nonneg _) hεk_pos.le)
    have hnorm_le : |timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)| ≤
        Real.sqrt (ε k * E_x) := by
      rw [hdiff_eq]
      have hii_prod : IntervalIntegrable (fun τ ↦
          scaledMollifier K (ε k) (t₀ - τ) * (z (x, foldTime a b τ) - z (x, t₀))) volume a' b' :=
        (hz_fold_ii.sub intervalIntegrable_const).continuousOn_mul hker_cont.continuousOn
      have h1 : |∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ) *
            (z (x, foldTime a b τ) - z (x, t₀))| ≤
          ∫ τ in a'..b', |scaledMollifier K (ε k) (t₀ - τ) *
            (z (x, foldTime a b τ) - z (x, t₀))| := by
        calc |∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ) *
              (z (x, foldTime a b τ) - z (x, t₀))|
            = ‖∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ) *
                (z (x, foldTime a b τ) - z (x, t₀))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ τ in a'..b', ‖scaledMollifier K (ε k) (t₀ - τ) *
                (z (x, foldTime a b τ) - z (x, t₀))‖ :=
              intervalIntegral.norm_integral_le_integral_norm ha'b'
          _ = ∫ τ in a'..b', |scaledMollifier K (ε k) (t₀ - τ) *
                (z (x, foldTime a b τ) - z (x, t₀))| :=
              intervalIntegral.integral_congr fun _ _ ↦ Real.norm_eq_abs _
      have h2 : (∫ τ in a'..b', |scaledMollifier K (ε k) (t₀ - τ) *
            (z (x, foldTime a b τ) - z (x, t₀))|) ≤
          ∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ) * Real.sqrt (ε k * E_x) :=
        intervalIntegral.integral_mono_on ha'b' hii_prod.norm
          ((hker_cont.mul continuous_const).intervalIntegrable a' b') hpt_bd
      have h3 : (∫ τ in a'..b', scaledMollifier K (ε k) (t₀ - τ) * Real.sqrt (ε k * E_x)) =
          Real.sqrt (ε k * E_x) := by
        rw [intervalIntegral.integral_mul_const, hker_int1, one_mul]
      exact h1.trans (h2.trans_eq h3)
    rw [← sq_abs]
    calc |timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)| ^ 2
        ≤ Real.sqrt (ε k * E_x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
      _ = ε k * E_x := Real.sq_sqrt (mul_nonneg hεk_pos.le hEx_nn)
  have htend_of : ∀ t₀ ∈ Set.Icc a b, (t₀ = a ∨ t₀ = b) →
      Tendsto (fun k ↦ ∫ x in Ω, (timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)) ^ 2)
        atTop (𝓝 0) := fun t₀ ht₀ h_end ↦ by
    have hz₀_meas : AEStronglyMeasurable (fun x ↦ z (x, t₀)) (volume.restrict Ω) :=
      (hz.measurable.comp
        (measurable_id.prodMk (measurable_const (a := t₀)))).aestronglyMeasurable
    have hz₀_mem : MemLp (fun x ↦ z (x, t₀)) 2 (volume.restrict Ω) :=
      (memLp_two_iff_integrable_sq hz₀_meas).mpr
        ((TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.2.2.2.1 t₀ ht₀).1
    have hbound : ∀ k : ℕ, ∫ x in Ω, (timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)) ^ 2 ≤
        ε k * E_tot := fun k ↦ by
      have hk_diff_mem : MemLp (fun x ↦ timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)) 2
          (volume.restrict Ω) :=
        (memLp_timeFoldConv_slice hK_cont hab (ε k) hz.measurable hz_sq t₀).sub hz₀_mem
      have hk_sq : Integrable (fun x ↦ (timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)) ^ 2)
          (volume.restrict Ω) := by
        simpa only [Real.norm_eq_abs, sq_abs] using hk_diff_mem.integrable_sq
      calc ∫ x in Ω, (timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)) ^ 2
          ≤ ∫ x in Ω, ε k * ∫ s in a..b, deriv (fun u ↦ z (x, u)) s ^ 2 :=
            integral_mono_ae hk_sq (hx_int_ab.const_mul (ε k)) (h_pt_bound t₀ ht₀ h_end k)
        _ = ε k * E_tot := integral_const_mul _ _
    have hlim_rhs : Tendsto (fun k ↦ ε k * E_tot) atTop (𝓝 0) := by
      simpa only [zero_mul] using hε_lim.mul_const E_tot
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound hlim_rhs
  exact ⟨htend_of a ⟨le_rfl, hab.le⟩ (Or.inl rfl), htend_of b ⟨hab.le, le_rfl⟩ (Or.inr rfl)⟩

private lemma green_pairing_timeFoldConv_diff_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hab : a < b) {K : ℝ → ℝ} (hK_cd : ContDiff ℝ 1 K)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z)
    (ε₁ ε₂ τ : ℝ) :
    let gF : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1
    let LF : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1
    let gw := fun p ↦ timeFoldConv K a b ε₁ gF p - timeFoldConv K a b ε₂ gF p
    let Lw := fun p ↦ timeFoldConv K a b ε₁ LF p - timeFoldConv K a b ε₂ LF p
    let dtw := fun p ↦ timeFoldDerivConv K a b ε₁ z p - timeFoldDerivConv K a b ε₂ z p
    let dtgw := fun p ↦ timeFoldDerivConv K a b ε₁ gF p - timeFoldDerivConv K a b ε₂ gF p
    ∫ x in Ω, ⟪gw (x, τ), dtgw (x, τ)⟫_ℝ = -∫ x in Ω, Lw (x, τ) * dtw (x, τ) := by
  intro gF LF gw Lw dtw dtgw
  let E := EuclideanSpace ℝ (Fin n)
  let Ωo : Opens E := ⟨Ω, hΩ.isOpen⟩
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have hfin_bd : IsFiniteMeasure D.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  have hcompl_zero : D.boundaryMeasure (frontier Ω)ᶜ = 0 :=
    (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.1
  obtain ⟨hz_sq, hg_sq, _, hΔ_sq⟩ := strongH21_bulk_sq_integrableOn hz
  have hdtw_mem : MemLp (fun x ↦ dtw (x, τ)) 2 (volume.restrict Ω) :=
    (memLp_timeFoldDerivConv_slice hK_cd hab ε₁ hz.measurable hz_sq τ).sub
      (memLp_timeFoldDerivConv_slice hK_cd hab ε₂ hz.measurable hz_sq τ)
  have hdtgw_mem : MemLp (fun x ↦ dtgw (x, τ)) 2 (volume.restrict Ω) :=
    (memLp_timeFoldDerivConv_slice hK_cd hab ε₁ hz.measurable_gradient hg_sq τ).sub
      (memLp_timeFoldDerivConv_slice hK_cd hab ε₂ hz.measurable_gradient hg_sq τ)
  have hLw_mem : MemLp (fun x ↦ Lw (x, τ)) 2 (volume.restrict Ω) :=
    (memLp_timeFoldConv_slice hK_cd.continuous hab ε₁ hz.measurable_laplacian hΔ_sq τ).sub
      (memLp_timeFoldConv_slice hK_cd.continuous hab ε₂ hz.measurable_laplacian hΔ_sq τ)
  have hgw_mem : MemLp (fun x ↦ gw (x, τ)) 2 (volume.restrict Ω) :=
    (memLp_timeFoldConv_slice hK_cd.continuous hab ε₁ hz.measurable_gradient hg_sq τ).sub
      (memLp_timeFoldConv_slice hK_cd.continuous hab ε₂ hz.measurable_gradient hg_sq τ)
  have hdt_ibp : ∀ W : E → E, ContDiff ℝ 1 W →
      ∫ x in Ω, dtw (x, τ) * fderivDivergence W x =
        -∫ x in Ω, ⟪dtgw (x, τ), W x⟫_ℝ := fun W hW ↦ by
    have hdivW_mem := contDiff_memLp_bulk_lm hΩ.isBounded (continuous_fderivDivergence_lm hW)
    have hW_mem := contDiff_vector_memLp_bulk_lm hΩ.isBounded hW.continuous
    have hi_z1 : Integrable (fun x ↦ timeFoldDerivConv K a b ε₁ z (x, τ) * fderivDivergence W x)
        (volume.restrict Ω) :=
      (memLp_timeFoldDerivConv_slice hK_cd hab ε₁ hz.measurable hz_sq τ).integrable_mul
        hdivW_mem
    have hi_z2 : Integrable (fun x ↦ timeFoldDerivConv K a b ε₂ z (x, τ) * fderivDivergence W x)
        (volume.restrict Ω) :=
      (memLp_timeFoldDerivConv_slice hK_cd hab ε₂ hz.measurable hz_sq τ).integrable_mul
        hdivW_mem
    have hi_g1 : Integrable (fun x ↦ ⟪timeFoldDerivConv K a b ε₁ gF (x, τ), W x⟫_ℝ)
        (volume.restrict Ω) :=
      (memLp_timeFoldDerivConv_slice hK_cd hab ε₁ hz.measurable_gradient
        hg_sq τ).integrable_inner (𝕜 := ℝ) hW_mem
    have hi_g2 : Integrable (fun x ↦ ⟪timeFoldDerivConv K a b ε₂ gF (x, τ), W x⟫_ℝ)
        (volume.restrict Ω) :=
      (memLp_timeFoldDerivConv_slice hK_cd hab ε₂ hz.measurable_gradient
        hg_sq τ).integrable_inner (𝕜 := ℝ) hW_mem
    have hibp1 := timeFoldDerivConv_strongH21_div_ibp hΩ.isBounded hab hK_cd ε₁ hz τ W hW
    have hibp2 := timeFoldDerivConv_strongH21_div_ibp hΩ.isBounded hab hK_cd ε₂ hz τ W hW
    have hL : (∫ x in Ω, dtw (x, τ) * fderivDivergence W x) =
        (∫ x in Ω, timeFoldDerivConv K a b ε₁ z (x, τ) * fderivDivergence W x) -
          ∫ x in Ω, timeFoldDerivConv K a b ε₂ z (x, τ) * fderivDivergence W x := by
      rw [← integral_sub hi_z1 hi_z2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [dtw]; ring)
    have hR : (∫ x in Ω, ⟪dtgw (x, τ), W x⟫_ℝ) =
        (∫ x in Ω, ⟪timeFoldDerivConv K a b ε₁ gF (x, τ), W x⟫_ℝ) -
          ∫ x in Ω, ⟪timeFoldDerivConv K a b ε₂ gF (x, τ), W x⟫_ℝ := by
      rw [← integral_sub hi_g1 hi_g2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [dtgw]; rw [inner_sub_left])
    rw [hL, hR, hibp1, hibp2]
    ring
  obtain ⟨u_dt, hu_dt_mem, hu_val, hu_grad⟩ :=
    mem_w1p0Submodule_of_div_ibp hΩ hdtw_mem hdtgw_mem hdt_ibp
  have hu_closure : (u_dt : TauCeti.W1p volume Ωo 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]
    exact hu_dt_mem
  have hex_φ : ∀ m : ℕ, ∃ φ : 𝓓(Ωo, ℝ),
      dist (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ) u_dt < 1 / ((m : ℝ) + 1) := fun m ↦ by
    obtain ⟨w, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hu_closure (1 / ((m : ℝ) + 1))
      (by positivity)
    exact ⟨φ, by rwa [dist_comm]⟩
  choose φ hφ_dist using hex_φ
  have hφ_lim : Tendsto (fun m ↦ TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ m))
      atTop (𝓝 u_dt) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
    refine ⟨M, fun m hm ↦ (hφ_dist m).trans_le ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hm)).trans hM.le)⟩
  have hφ_val_lim := (TauCeti.W1p.tendsto_iff_value_gradient.mp hφ_lim).1
  have hφ_grad_lim := (TauCeti.W1p.tendsto_iff_value_gradient.mp hφ_lim).2
  have hm_zero : ∀ m : ℕ,
      ⟪hLw_mem.toLp (fun x ↦ Lw (x, τ)),
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ m))⟫_ℝ +
        ⟪hgw_mem.toLp (fun x ↦ gw (x, τ)),
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ m))⟫_ℝ = 0 :=
    fun m ↦ by
      have hφ_cd1 : ContDiff ℝ 1 (φ m : E → ℝ) := (φ m).contDiff.of_le (by simp)
      have hφ_fr : ∀ x ∈ frontier Ω, (φ m : E → ℝ) x = 0 := fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦
          (disjoint_frontier_iff_isOpen.mpr hΩ.isOpen).notMem_of_mem_right
            ((φ m).tsupport_subset hmem) hx
      have hgreen1 := timeFoldConv_strongH21_green hΩ.isBounded hGG hab hK_cd.continuous ε₁
        hz τ (φ m : E → ℝ) hφ_cd1
      have hgreen2 := timeFoldConv_strongH21_green hΩ.isBounded hGG hab hK_cd.continuous ε₂
        hz τ (φ m : E → ℝ) hφ_cd1
      have hbd1 : ∫ x, (φ m : E → ℝ) x * timeFoldConv K a b ε₁
          (fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ) (x, τ)
          ∂D.boundaryMeasure = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_iff.mpr hcompl_zero] with x hx
        rw [hφ_fr x hx, zero_mul, Pi.zero_apply]
      have hbd2 : ∫ x, (φ m : E → ℝ) x * timeFoldConv K a b ε₂
          (fun p ↦ ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ) (x, τ)
          ∂D.boundaryMeasure = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_iff.mpr hcompl_zero] with x hx
        rw [hφ_fr x hx, zero_mul, Pi.zero_apply]
      rw [hbd1] at hgreen1
      rw [hbd2] at hgreen2
      have hφ_bulk := contDiff_memLp_bulk_lm hΩ.isBounded hφ_cd1.continuous
      have hgφ_cont : Continuous (gradient (φ m : E → ℝ)) :=
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          (hφ_cd1.continuous_fderiv one_ne_zero))
      have hgφ_bulk := contDiff_vector_memLp_bulk_lm hΩ.isBounded hgφ_cont
      have hL1 : Integrable (fun x ↦ timeFoldConv K a b ε₁ LF (x, τ) * (φ m : E → ℝ) x)
          (volume.restrict Ω) :=
        (memLp_timeFoldConv_slice hK_cd.continuous hab ε₁
          hz.measurable_laplacian hΔ_sq τ).integrable_mul hφ_bulk
      have hg1 : Integrable (fun x ↦ ⟪timeFoldConv K a b ε₁ gF (x, τ),
          gradient (φ m : E → ℝ) x⟫_ℝ) (volume.restrict Ω) :=
        (memLp_timeFoldConv_slice hK_cd.continuous hab ε₁
          hz.measurable_gradient hg_sq τ).integrable_inner (𝕜 := ℝ) hgφ_bulk
      have hL2 : Integrable (fun x ↦ timeFoldConv K a b ε₂ LF (x, τ) * (φ m : E → ℝ) x)
          (volume.restrict Ω) :=
        (memLp_timeFoldConv_slice hK_cd.continuous hab ε₂
          hz.measurable_laplacian hΔ_sq τ).integrable_mul hφ_bulk
      have hg2 : Integrable (fun x ↦ ⟪timeFoldConv K a b ε₂ gF (x, τ),
          gradient (φ m : E → ℝ) x⟫_ℝ) (volume.restrict Ω) :=
        (memLp_timeFoldConv_slice hK_cd.continuous hab ε₂
          hz.measurable_gradient hg_sq τ).integrable_inner (𝕜 := ℝ) hgφ_bulk
      change (∫ x in Ω, (timeFoldConv K a b ε₁ LF (x, τ) * (φ m : E → ℝ) x +
          ⟪timeFoldConv K a b ε₁ gF (x, τ), gradient (φ m : E → ℝ) x⟫_ℝ)) = 0 at hgreen1
      change (∫ x in Ω, (timeFoldConv K a b ε₂ LF (x, τ) * (φ m : E → ℝ) x +
          ⟪timeFoldConv K a b ε₂ gF (x, τ), gradient (φ m : E → ℝ) x⟫_ℝ)) = 0 at hgreen2
      rw [integral_add hL1 hg1] at hgreen1
      rw [integral_add hL2 hg2] at hgreen2
      have hv_ae : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ m)) : E → ℝ)
          =ᵐ[volume.restrict Ω] (φ m : E → ℝ) := by
        rw [TauCeti.W1p.value_ofTestFunctionₗ]
        exact TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2 (φ m)
      have hg_ae : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ m)) : E → E)
          =ᵐ[volume.restrict Ω] gradient (φ m : E → ℝ) := by
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ωo) 2 (φ m)
      have hp1 : ⟪hLw_mem.toLp (fun x ↦ Lw (x, τ)),
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ m))⟫_ℝ =
          (∫ x in Ω, timeFoldConv K a b ε₁ LF (x, τ) * (φ m : E → ℝ) x) -
            ∫ x in Ω, timeFoldConv K a b ε₂ LF (x, τ) * (φ m : E → ℝ) x := by
        rw [L2.inner_def, ← integral_sub hL1 hL2]
        refine integral_congr_ae ?_
        filter_upwards [hLw_mem.coeFn_toLp, hv_ae] with x hxL hxv
        rw [RCLike.inner_apply, conj_trivial, hxL, hxv]; dsimp only [Lw]; ring
      have hp2 : ⟪hgw_mem.toLp (fun x ↦ gw (x, τ)),
            TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 (φ m))⟫_ℝ =
          (∫ x in Ω, ⟪timeFoldConv K a b ε₁ gF (x, τ), gradient (φ m : E → ℝ) x⟫_ℝ) -
            ∫ x in Ω, ⟪timeFoldConv K a b ε₂ gF (x, τ), gradient (φ m : E → ℝ) x⟫_ℝ := by
        rw [L2.inner_def, ← integral_sub hg1 hg2]
        refine integral_congr_ae ?_
        filter_upwards [hgw_mem.coeFn_toLp, hg_ae] with x hxg hxgv
        rw [hxg, hxgv]; dsimp only [gw]; rw [inner_sub_left]
      rw [hp1, hp2]
      linarith
  have hlim_zero : ⟪hLw_mem.toLp (fun x ↦ Lw (x, τ)), TauCeti.W1p.value u_dt⟫_ℝ +
      ⟪hgw_mem.toLp (fun x ↦ gw (x, τ)), TauCeti.W1p.gradient u_dt⟫_ℝ = 0 :=
    tendsto_nhds_unique
      ((tendsto_const_nhds.inner hφ_val_lim).add (tendsto_const_nhds.inner hφ_grad_lim))
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun m ↦ (hm_zero m).symm)
  have h1 : ⟪hLw_mem.toLp (fun x ↦ Lw (x, τ)), TauCeti.W1p.value u_dt⟫_ℝ =
      ∫ x in Ω, Lw (x, τ) * dtw (x, τ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hLw_mem.coeFn_toLp, hu_val] with x hxL hxv
    rw [RCLike.inner_apply, conj_trivial, hxL, hxv, mul_comm]
  have h2 : ⟪hgw_mem.toLp (fun x ↦ gw (x, τ)), TauCeti.W1p.gradient u_dt⟫_ℝ =
      ∫ x in Ω, ⟪gw (x, τ), dtgw (x, τ)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgw_mem.coeFn_toLp, hu_grad] with x hxg hxgv
    rw [hxg, hxgv, real_inner_comm]
  rw [h1, h2] at hlim_zero
  linarith

private lemma diff_slice_norm_grad_sq_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hab : a < b) {K : ℝ → ℝ} (hK_cd : ContDiff ℝ 2 K)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z)
    (ε₁ ε₂ : ℝ) :
    let gF : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1
    let LF : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1
    let gw := fun p ↦ timeFoldConv K a b ε₁ gF p - timeFoldConv K a b ε₂ gF p
    let Lw := fun p ↦ timeFoldConv K a b ε₁ LF p - timeFoldConv K a b ε₂ LF p
    let dtw := fun p ↦ timeFoldDerivConv K a b ε₁ z p - timeFoldDerivConv K a b ε₂ z p
    ∀ t₀ : ℝ, (t₀ = a ∨ t₀ = b) →
      (∫ x in Ω, ‖gw (x, t₀)‖ ^ 2) ≤
        (b - a)⁻¹ * (∫ τ in a..b, ∫ x in Ω, ‖gw (x, τ)‖ ^ 2) +
          (∫ τ in a..b, ∫ x in Ω, Lw (x, τ) ^ 2) +
          (∫ τ in a..b, ∫ x in Ω, dtw (x, τ) ^ 2) := by
  intro gF LF gw Lw dtw t₀ h_end
  let dtgw := fun p ↦ timeFoldDerivConv K a b ε₁ gF p - timeFoldDerivConv K a b ε₂ gF p
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  obtain ⟨hz_sq, hg_sq, _, hΔ_sq⟩ := strongH21_bulk_sq_integrableOn hz
  obtain ⟨_, hx_g_fold⟩ := integrableOn_sq_foldTime hab hz.measurable_gradient hg_sq
  have hK1 : ContDiff ℝ 1 K := hK_cd.of_le (by simp)
  have hgw_meas : Measurable gw :=
    (measurable_timeFoldConv hK_cd.continuous hab ε₁ hz.measurable_gradient).sub
      (measurable_timeFoldConv hK_cd.continuous hab ε₂ hz.measurable_gradient)
  have hdtgw_meas : Measurable dtgw :=
    (measurable_timeFoldDerivConv hK1 hab ε₁ hz.measurable_gradient).sub
      (measurable_timeFoldDerivConv hK1 hab ε₂ hz.measurable_gradient)
  have hLw_meas : Measurable Lw :=
    (measurable_timeFoldConv hK_cd.continuous hab ε₁ hz.measurable_laplacian).sub
      (measurable_timeFoldConv hK_cd.continuous hab ε₂ hz.measurable_laplacian)
  have hdtw_meas : Measurable dtw :=
    (measurable_timeFoldDerivConv hK1 hab ε₁ hz.measurable).sub
      (measurable_timeFoldDerivConv hK1 hab ε₂ hz.measurable)
  have hgw_box : IntegrableOn (fun p ↦ ‖gw p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b)
      ((volume.restrict Ω).prod volume) := by
    have h1 := integrableOn_sq_timeFoldConv hK_cd.continuous hab ε₁ hz.measurable_gradient hg_sq
    have h2 := integrableOn_sq_timeFoldConv hK_cd.continuous hab ε₂ hz.measurable_gradient hg_sq
    refine ((h1.add h2).const_mul 2).mono' (hgw_meas.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    calc ‖gw p‖ ^ 2
        ≤ (‖timeFoldConv K a b ε₁ gF p‖ + ‖timeFoldConv K a b ε₂ gF p‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ 2 * (‖timeFoldConv K a b ε₁ gF p‖ ^ 2 + ‖timeFoldConv K a b ε₂ gF p‖ ^ 2) := by
          nlinarith [sq_nonneg (‖timeFoldConv K a b ε₁ gF p‖ - ‖timeFoldConv K a b ε₂ gF p‖)]
  have hdtgw_box : IntegrableOn (fun p ↦ ‖dtgw p‖ ^ 2) (Set.univ ×ˢ Set.Icc a b)
      ((volume.restrict Ω).prod volume) := by
    have h1 := integrableOn_sq_timeFoldDerivConv hK1 hab ε₁ hz.measurable_gradient hg_sq
    have h2 := integrableOn_sq_timeFoldDerivConv hK1 hab ε₂ hz.measurable_gradient hg_sq
    refine ((h1.add h2).const_mul 2).mono' (hdtgw_meas.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    calc ‖dtgw p‖ ^ 2
        ≤ (‖timeFoldDerivConv K a b ε₁ gF p‖ + ‖timeFoldDerivConv K a b ε₂ gF p‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ 2 * (‖timeFoldDerivConv K a b ε₁ gF p‖ ^ 2 +
            ‖timeFoldDerivConv K a b ε₂ gF p‖ ^ 2) := by
          nlinarith [sq_nonneg (‖timeFoldDerivConv K a b ε₁ gF p‖ -
            ‖timeFoldDerivConv K a b ε₂ gF p‖)]
  have hLw_box : IntegrableOn (fun p ↦ Lw p ^ 2) (Set.univ ×ˢ Set.Icc a b)
      ((volume.restrict Ω).prod volume) := by
    have h1 := integrableOn_sq_timeFoldConv hK_cd.continuous hab ε₁ hz.measurable_laplacian hΔ_sq
    have h2 := integrableOn_sq_timeFoldConv hK_cd.continuous hab ε₂ hz.measurable_laplacian hΔ_sq
    refine ((h1.add h2).const_mul 2).mono' (hLw_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Lw, Pi.add_apply]
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (timeFoldConv K a b ε₁ LF p + timeFoldConv K a b ε₂ LF p)]
  have hdtw_box : IntegrableOn (fun p ↦ dtw p ^ 2) (Set.univ ×ˢ Set.Icc a b)
      ((volume.restrict Ω).prod volume) := by
    have h1 := integrableOn_sq_timeFoldDerivConv hK1 hab ε₁ hz.measurable hz_sq
    have h2 := integrableOn_sq_timeFoldDerivConv hK1 hab ε₂ hz.measurable hz_sq
    refine ((h1.add h2).const_mul 2).mono' (hdtw_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [dtw, Pi.add_apply]
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (timeFoldDerivConv K a b ε₁ z p + timeFoldDerivConv K a b ε₂ z p)]
  have hgw_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖gw p‖ ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioc a b))) :=
    integrable_prod_Ioc_of_integrableOn_Icc_lm hgw_box
  have hLw_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Lw p ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioc a b))) :=
    integrable_prod_Ioc_of_integrableOn_Icc_lm hLw_box
  have hdtw_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ dtw p ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioc a b))) :=
    integrable_prod_Ioc_of_integrableOn_Icc_lm hdtw_box
  have hdtgw_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖dtgw p‖ ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Set.Ioc a b))) :=
    integrable_prod_Ioc_of_integrableOn_Icc_lm hdtgw_box
  have hinner_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      2 * ⟪gw p, dtgw p⟫_ℝ) ((volume.restrict Ω).prod (volume.restrict (Set.Ioc a b))) := by
    refine (hgw_prod.add hdtgw_prod).mono'
      (measurable_const.mul (continuous_inner.measurable.comp
        (hgw_meas.prodMk hdtgw_meas))).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    have hcs : |⟪gw p, dtgw p⟫_ℝ| ≤ ‖gw p‖ * ‖dtgw p‖ := abs_real_inner_le_norm _ _
    nlinarith [sq_nonneg (‖gw p‖ - ‖dtgw p‖)]
  have hdiff_sub : ∀ τ₁ τ₂ : ℝ, a ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ b →
      (∫ x in Ω, ‖gw (x, τ₂)‖ ^ 2) - (∫ x in Ω, ‖gw (x, τ₁)‖ ^ 2) =
        ∫ τ in τ₁..τ₂, 2 * ∫ x in Ω, ⟪gw (x, τ), dtgw (x, τ)⟫_ℝ := fun τ₁ τ₂ ha1 h12 h2b ↦ by
    have hgτ₁ : Integrable (fun x ↦ ‖gw (x, τ₁)‖ ^ 2) (volume.restrict Ω) :=
      ((memLp_timeFoldConv_slice hK_cd.continuous hab ε₁ hz.measurable_gradient hg_sq τ₁).sub
        (memLp_timeFoldConv_slice hK_cd.continuous hab ε₂ hz.measurable_gradient hg_sq
          τ₁)).norm.integrable_sq
    have hgτ₂ : Integrable (fun x ↦ ‖gw (x, τ₂)‖ ^ 2) (volume.restrict Ω) :=
      ((memLp_timeFoldConv_slice hK_cd.continuous hab ε₁ hz.measurable_gradient hg_sq τ₂).sub
        (memLp_timeFoldConv_slice hK_cd.continuous hab ε₂ hz.measurable_gradient hg_sq
          τ₂)).norm.integrable_sq
    have hsub_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        2 * ⟪gw p, dtgw p⟫_ℝ)
        ((volume.restrict Ω).prod (volume.restrict (Set.Ioc τ₁ τ₂))) :=
      hinner_prod.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (Set.Ioc_subset_Ioc ha1 h2b) le_rfl))
    rw [← integral_sub hgτ₂ hgτ₁, intervalIntegral.integral_of_le h12]
    simp_rw [← integral_const_mul]
    rw [← MeasureTheory.integral_prod_symm _ hsub_prod, MeasureTheory.integral_prod _ hsub_prod]
    refine integral_congr_ae ?_
    filter_upwards [hx_g_fold] with x ⟨_, hx_ii⟩
    have hdg_1 : ∀ r : ℝ, HasDerivAt (fun s ↦ timeFoldConv K a b ε₁ gF (x, s))
        (timeFoldDerivConv K a b ε₁ gF (x, r)) r := fun r ↦
      hasDerivAt_timeFoldConv hK1 hab ε₁ hx_ii r
    have hdg_2 : ∀ r : ℝ, HasDerivAt (fun s ↦ timeFoldConv K a b ε₂ gF (x, s))
        (timeFoldDerivConv K a b ε₂ gF (x, r)) r := fun r ↦
      hasDerivAt_timeFoldConv hK1 hab ε₂ hx_ii r
    have hdg_w : ∀ r : ℝ, HasDerivAt (fun s ↦ gw (x, s)) (dtgw (x, r)) r := fun r ↦
      (hdg_1 r).sub (hdg_2 r)
    have hnsq_deriv : ∀ r : ℝ, HasDerivAt (fun s ↦ ‖gw (x, s)‖ ^ 2)
        (2 * ⟪gw (x, r), dtgw (x, r)⟫_ℝ) r := fun r ↦ by
      have heq : (fun s ↦ ‖gw (x, s)‖ ^ 2) = fun s ↦ ⟪gw (x, s), gw (x, s)⟫_ℝ :=
        funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      exact ((hdg_w r).inner ℝ (hdg_w r)).congr_deriv (by rw [real_inner_comm]; ring)
    have hcont_g : Continuous (fun r ↦ gw (x, r)) :=
      continuous_iff_continuousAt.mpr fun r ↦ (hdg_w r).continuousAt
    have hcont_dtg : Continuous (fun r ↦ dtgw (x, r)) :=
      (continuous_timeFoldDerivConv_slice hK_cd hab ε₁ hx_ii).sub
        (continuous_timeFoldDerivConv_slice hK_cd hab ε₂ hx_ii)
    have hcont_2 : Continuous (fun r ↦ 2 * ⟪gw (x, r), dtgw (x, r)⟫_ℝ) :=
      continuous_const.mul (hcont_g.inner hcont_dtg)
    rw [← intervalIntegral.integral_of_le h12]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hnsq_deriv r)
      (hcont_2.intervalIntegrable τ₁ τ₂)).symm
  have hLw_slice_ii : IntervalIntegrable (fun r ↦ ∫ x in Ω, Lw (x, r) ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hLw_prod.integral_prod_right
  have hdtw_slice_ii : IntervalIntegrable (fun r ↦ ∫ x in Ω, dtw (x, r) ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hdtw_prod.integral_prod_right
  have hgw_slice_ii : IntervalIntegrable (fun r ↦ ∫ x in Ω, ‖gw (x, r)‖ ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hgw_prod.integral_prod_right
  let E_w : ℝ := (∫ r in a..b, ∫ x in Ω, Lw (x, r) ^ 2) +
    ∫ r in a..b, ∫ x in Ω, dtw (x, r) ^ 2
  have hslice_le : ∀ τ ∈ Set.Icc a b,
      (∫ x in Ω, ‖gw (x, t₀)‖ ^ 2) ≤ (∫ x in Ω, ‖gw (x, τ)‖ ^ 2) + E_w := fun τ hτ ↦ by
    have hpair_eq : ∀ r : ℝ,
        2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ = -2 * ∫ x in Ω, Lw (x, r) * dtw (x, r) :=
      fun r ↦ by
        rw [green_pairing_timeFoldConv_diff_eq hΩ hGG hab hK1 hz ε₁ ε₂ r]
        ring
    have hr_bd : ∀ r ∈ Set.Icc a b,
        |2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ| ≤
          (∫ x in Ω, Lw (x, r) ^ 2) + ∫ x in Ω, dtw (x, r) ^ 2 := fun r _ ↦ by
      rw [hpair_eq r]
      have hLr : MemLp (fun x ↦ Lw (x, r)) 2 (volume.restrict Ω) :=
        (memLp_timeFoldConv_slice hK_cd.continuous hab ε₁ hz.measurable_laplacian hΔ_sq r).sub
          (memLp_timeFoldConv_slice hK_cd.continuous hab ε₂ hz.measurable_laplacian hΔ_sq r)
      have hdr : MemLp (fun x ↦ dtw (x, r)) 2 (volume.restrict Ω) :=
        (memLp_timeFoldDerivConv_slice hK1 hab ε₁ hz.measurable hz_sq r).sub
          (memLp_timeFoldDerivConv_slice hK1 hab ε₂ hz.measurable hz_sq r)
      have hL2 : Integrable (fun x ↦ Lw (x, r) ^ 2) (volume.restrict Ω) := by
        simpa only [Real.norm_eq_abs, sq_abs] using hLr.integrable_sq
      have hd2 : Integrable (fun x ↦ dtw (x, r) ^ 2) (volume.restrict Ω) := by
        simpa only [Real.norm_eq_abs, sq_abs] using hdr.integrable_sq
      have hprod_r : Integrable (fun x ↦ Lw (x, r) * dtw (x, r)) (volume.restrict Ω) :=
        hLr.integrable_mul hdr
      calc |-2 * ∫ x in Ω, Lw (x, r) * dtw (x, r)|
          = 2 * |∫ x in Ω, Lw (x, r) * dtw (x, r)| := by
            rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]
        _ = 2 * ‖∫ x in Ω, Lw (x, r) * dtw (x, r)‖ := by rw [Real.norm_eq_abs]
        _ ≤ 2 * ∫ x in Ω, ‖Lw (x, r) * dtw (x, r)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) zero_le_two
        _ = 2 * ∫ x in Ω, |Lw (x, r) * dtw (x, r)| := by simp only [Real.norm_eq_abs]
        _ = ∫ x in Ω, 2 * |Lw (x, r) * dtw (x, r)| := (integral_const_mul _ _).symm
        _ ≤ ∫ x in Ω, (Lw (x, r) ^ 2 + dtw (x, r) ^ 2) :=
            integral_mono (hprod_r.abs.const_mul 2) (hL2.add hd2) fun x ↦ by
              rw [abs_mul]
              nlinarith [sq_nonneg (|Lw (x, r)| - |dtw (x, r)|), sq_abs (Lw (x, r)),
                sq_abs (dtw (x, r))]
        _ = (∫ x in Ω, Lw (x, r) ^ 2) + ∫ x in Ω, dtw (x, r) ^ 2 := integral_add hL2 hd2
    have hab_sub_bound : ∀ τ₁ τ₂ : ℝ, a ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ b →
        |∫ r in τ₁..τ₂, 2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ| ≤ E_w :=
      fun τ₁ τ₂ ha1 h12 h2b ↦ by
        have hii_full : IntervalIntegrable (fun r ↦ 2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ)
            volume a b := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
          exact hinner_prod.integral_prod_right.congr
            (Eventually.of_forall fun r ↦ integral_const_mul _ _)
        have hii_sub := hii_full.mono_set (by
          rw [Set.uIcc_of_le h12, Set.uIcc_of_le hab.le]
          exact Set.Icc_subset_Icc ha1 h2b)
        have h1 : |∫ r in τ₁..τ₂, 2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ| ≤
            ∫ r in τ₁..τ₂, |2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ| := by
          calc |∫ r in τ₁..τ₂, 2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ|
              = ‖∫ r in τ₁..τ₂, 2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ∫ r in τ₁..τ₂, ‖2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ‖ :=
                intervalIntegral.norm_integral_le_integral_norm h12
            _ = ∫ r in τ₁..τ₂, |2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ| :=
                intervalIntegral.integral_congr fun _ _ ↦ Real.norm_eq_abs _
        have h2 : (∫ r in τ₁..τ₂, |2 * ∫ x in Ω, ⟪gw (x, r), dtgw (x, r)⟫_ℝ|) ≤
            ∫ r in τ₁..τ₂, ((∫ x in Ω, Lw (x, r) ^ 2) + ∫ x in Ω, dtw (x, r) ^ 2) :=
          intervalIntegral.integral_mono_on h12 hii_sub.norm
            ((hLw_slice_ii.add hdtw_slice_ii).mono_set (by
              rw [Set.uIcc_of_le h12, Set.uIcc_of_le hab.le]
              exact Set.Icc_subset_Icc ha1 h2b))
            fun r hr ↦ hr_bd r ⟨ha1.trans hr.1, hr.2.trans h2b⟩
        have h3 : (∫ r in τ₁..τ₂, ((∫ x in Ω, Lw (x, r) ^ 2) + ∫ x in Ω, dtw (x, r) ^ 2)) ≤
            ∫ r in a..b, ((∫ x in Ω, Lw (x, r) ^ 2) + ∫ x in Ω, dtw (x, r) ^ 2) := by
          rw [intervalIntegral.integral_of_le h12, intervalIntegral.integral_of_le hab.le]
          exact setIntegral_mono_set (hLw_slice_ii.add hdtw_slice_ii).1
            (Eventually.of_forall fun _ ↦ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
              (integral_nonneg fun _ ↦ sq_nonneg _))
            (Set.Ioc_subset_Ioc ha1 h2b).eventuallySubset
        exact h1.trans (h2.trans (h3.trans_eq
          (intervalIntegral.integral_add hLw_slice_ii hdtw_slice_ii)))
    rcases h_end with ht₀_eq | ht₀_eq
    · have hid := hdiff_sub a τ le_rfl hτ.1 hτ.2
      have hbd := hab_sub_bound a τ le_rfl hτ.1 hτ.2
      rw [ht₀_eq]
      linarith [(abs_le.mp hbd).1]
    · have hid := hdiff_sub τ b hτ.1 hτ.2 le_rfl
      have hbd := hab_sub_bound τ b hτ.1 hτ.2 le_rfl
      rw [ht₀_eq]
      linarith [(abs_le.mp hbd).2]
  have havg := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    (hgw_slice_ii.add intervalIntegrable_const) hslice_le
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hgw_slice_ii intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at havg
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hmul := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hba_pos.le)
  have heq_l : (b - a)⁻¹ * ((b - a) * ∫ x in Ω, ‖gw (x, t₀)‖ ^ 2) =
      ∫ x in Ω, ‖gw (x, t₀)‖ ^ 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ hba_pos.ne', one_mul]
  have heq_r : (b - a)⁻¹ * ((∫ τ in a..b, ∫ x in Ω, ‖gw (x, τ)‖ ^ 2) + (b - a) * E_w) =
      (b - a)⁻¹ * (∫ τ in a..b, ∫ x in Ω, ‖gw (x, τ)‖ ^ 2) + E_w := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hba_pos.ne', one_mul]
  rw [heq_l, heq_r] at hmul
  dsimp only [E_w] at hmul
  linarith

private lemma tendsto_grad_slice_of_cauchy_and_val {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict Ω)] {D : GaussGreenBundle n} {a b : ℝ}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hab : a < b)
    {K : ℝ → ℝ} (hK_cont : Continuous K)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z)
    {ε : ℕ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hval : Tendsto (fun k ↦ ∫ x in Ω, (timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)) ^ 2)
      atTop (𝓝 0))
    (hcauchy : CauchySeq (fun k ↦
      (memLp_timeFoldConv_slice hK_cont hab (ε k) hz.measurable_gradient
        (strongH21_bulk_sq_integrableOn hz).2.1 t₀).toLp
        (fun x ↦ timeFoldConv K a b (ε k)
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t₀)))) :
    Tendsto (fun k ↦ ∫ x in Ω, ‖timeFoldConv K a b (ε k)
        (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t₀) -
        gradient (fun y ↦ z (y, t₀)) x‖ ^ 2) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let gF : E × ℝ → E := fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1
  obtain ⟨hz_sq, hg_sq, _, _⟩ := strongH21_bulk_sq_integrableOn hz
  let z_lp : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun k ↦
    (memLp_timeFoldConv_slice hK_cont hab (ε k) hz.measurable hz_sq t₀).toLp
      (fun x ↦ timeFoldConv K a b (ε k) z (x, t₀))
  let g_lp : ℕ → Lp E 2 (volume.restrict Ω) := fun k ↦
    (memLp_timeFoldConv_slice hK_cont hab (ε k) hz.measurable_gradient hg_sq t₀).toLp
      (fun x ↦ timeFoldConv K a b (ε k) gF (x, t₀))
  obtain ⟨g_lim, hg_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let g₀ : E → E := fun x ↦ gradient (fun y ↦ z (y, t₀)) x
  have hslice_t₀ := (TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.2.2.2.1 t₀ ht₀
  have hg₀_meas : AEStronglyMeasurable g₀ (volume.restrict Ω) :=
    (hz.measurable_gradient.comp
      (measurable_id.prodMk (measurable_const (a := t₀)))).aestronglyMeasurable
  have hz₀_meas : AEStronglyMeasurable (fun x ↦ z (x, t₀)) (volume.restrict Ω) :=
    (hz.measurable.comp
      (measurable_id.prodMk (measurable_const (a := t₀)))).aestronglyMeasurable
  have hg₀_mem : MemLp g₀ 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hg₀_meas).mpr hslice_t₀.2
  have hz₀_mem : MemLp (fun x ↦ z (x, t₀)) 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq hz₀_meas).mpr hslice_t₀.1
  have hzk_lim : Tendsto z_lp atTop (𝓝 (hz₀_mem.toLp (fun x ↦ z (x, t₀)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖z_lp k - hz₀_mem.toLp (fun x ↦ z (x, t₀))‖ ^ 2)
        atTop (𝓝 0) := by
      refine hval.congr fun k ↦ ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq (z_lp k - hz₀_mem.toLp (fun x ↦ z (x, t₀)))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (z_lp k) (hz₀_mem.toLp (fun x ↦ z (x, t₀))),
        (memLp_timeFoldConv_slice hK_cont hab (ε k) hz.measurable hz_sq t₀).coeFn_toLp,
        hz₀_mem.coeFn_toLp] with x hx hxk hx₀
      rw [hx, Pi.sub_apply, hxk, hx₀, Real.norm_eq_abs, sq_abs]
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at h0
    exact h0.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  let diff_lp : Lp E 2 (volume.restrict Ω) := g_lim - hg₀_mem.toLp g₀
  have hzero_int : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, φ x • (diff_lp : E → E) x = 0 := fun φ hφ _ ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_zero_left]
    let W : E → E := fun x ↦ φ x • v
    have hW : ContDiff ℝ 1 W := (hφ.of_le (by simp)).smul contDiff_const
    have hW_mem : MemLp W 2 (volume.restrict Ω) := contDiff_vector_memLp_bulk_lm hΩ.isBounded
      hW.continuous
    have hdivW_mem : MemLp (fderivDivergence W) 2 (volume.restrict Ω) :=
      contDiff_memLp_bulk_lm hΩ.isBounded (continuous_fderivDivergence_lm hW)
    let W_lp : Lp E 2 (volume.restrict Ω) := hW_mem.toLp W
    let dW_lp : Lp ℝ 2 (volume.restrict Ω) := hdivW_mem.toLp (fderivDivergence W)
    have h_pair_k : ∀ k : ℕ, ⟪z_lp k, dW_lp⟫_ℝ + ⟪g_lp k, W_lp⟫_ℝ = 0 := fun k ↦ by
      have hibp_k := timeFoldConv_strongH21_div_ibp hΩ.isBounded hab hK_cont (ε k) hz t₀ W hW
      have h1 : ⟪z_lp k, dW_lp⟫_ℝ =
          ∫ x in Ω, timeFoldConv K a b (ε k) z (x, t₀) * fderivDivergence W x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards
          [(memLp_timeFoldConv_slice hK_cont hab (ε k) hz.measurable hz_sq t₀).coeFn_toLp,
          hdivW_mem.coeFn_toLp] with x hxz hxd
        rw [RCLike.inner_apply, conj_trivial, hxz, hxd, mul_comm]
      have h2 : ⟪g_lp k, W_lp⟫_ℝ =
          ∫ x in Ω, ⟪timeFoldConv K a b (ε k) gF (x, t₀), W x⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards
          [(memLp_timeFoldConv_slice hK_cont hab (ε k) hz.measurable_gradient hg_sq t₀).coeFn_toLp,
          hW_mem.coeFn_toLp] with x hxg hxW
        rw [hxg, hxW, real_inner_comm]
      rw [h1, h2, hibp_k, neg_add_cancel]
    have h_pair_lim : ⟪hz₀_mem.toLp (fun x ↦ z (x, t₀)), dW_lp⟫_ℝ + ⟪g_lim, W_lp⟫_ℝ = 0 :=
      tendsto_nhds_unique
        ((hzk_lim.inner tendsto_const_nhds).add (hg_lim.inner tendsto_const_nhds))
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (h_pair_k k).symm)
    have h_pair_0 :
        ⟪hz₀_mem.toLp (fun x ↦ z (x, t₀)), dW_lp⟫_ℝ + ⟪hg₀_mem.toLp g₀, W_lp⟫_ℝ = 0 := by
      have hibp_0 :=
        (TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz).2.2.2.2.2.2.2.2.1 t₀ ht₀ W hW
      have h1 : ⟪hz₀_mem.toLp (fun x ↦ z (x, t₀)), dW_lp⟫_ℝ =
          ∫ x in Ω, z (x, t₀) * fderivDivergence W x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hz₀_mem.coeFn_toLp, hdivW_mem.coeFn_toLp] with x hxz hxd
        rw [RCLike.inner_apply, conj_trivial, hxz, hxd, mul_comm]
      have h2 : ⟪hg₀_mem.toLp g₀, W_lp⟫_ℝ = ∫ x in Ω, ⟪g₀ x, W x⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg₀_mem.coeFn_toLp, hW_mem.coeFn_toLp] with x hxg hxW
        rw [hxg, hxW, real_inner_comm]
      rw [h1, h2, hibp_0, neg_add_cancel]
    have h_diff_pair : ⟪diff_lp, W_lp⟫_ℝ = 0 := by
      dsimp only [diff_lp]
      rw [inner_sub_left]
      linarith [h_pair_lim, h_pair_0]
    have hφ_mem : MemLp φ 2 (volume.restrict Ω) :=
      contDiff_memLp_bulk_lm hΩ.isBounded hφ.continuous
    have hint_smul : Integrable (fun x ↦ φ x • (diff_lp : E → E) x) (volume.restrict Ω) := by
      have hi := hφ_mem.norm.integrable_mul (Lp.memLp diff_lp).norm
      refine hi.mono' (hφ.continuous.measurable.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable diff_lp)) (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [norm_smul]
    have hcomm := (innerSL ℝ v).integral_comp_comm hint_smul
    have h_eq_int : ⟪v, ∫ x in Ω, φ x • (diff_lp : E → E) x⟫_ℝ = ⟪diff_lp, W_lp⟫_ℝ := by
      change (innerSL ℝ v) (∫ x in Ω, φ x • (diff_lp : E → E) x) = _
      rw [← hcomm, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hW_mem.coeFn_toLp] with x hxW
      change ⟪v, φ x • (diff_lp : E → E) x⟫_ℝ = ⟪(diff_lp : E → E) x, (W_lp : E → E) x⟫_ℝ
      rw [hxW]
      dsimp only [W]
      rw [inner_smul_right, inner_smul_right, real_inner_comm]
    rw [real_inner_comm] at h_eq_int
    rw [h_eq_int, h_diff_pair]
  have hae0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp diff_lp).integrable one_le_two).locallyIntegrable hzero_int
  have hae0' : (diff_lp : E → E) =ᵐ[volume.restrict Ω]
      ((0 : Lp E 2 (volume.restrict Ω)) : E → E) := by
    filter_upwards [hae0, Lp.coeFn_zero E 2 (volume.restrict Ω)] with x hx1 hx2
    rw [hx1, hx2, Pi.zero_apply]
  have hg_eq : g_lim = hg₀_mem.toLp g₀ := sub_eq_zero.mp (Lp.ext hae0')
  have hnorm_sq : Tendsto (fun k ↦ ‖g_lp k - hg₀_mem.toLp g₀‖ ^ 2) atTop (𝓝 0) := by
    rw [← hg_eq]
    have h0 : Tendsto (fun k ↦ ‖g_lp k - g_lim‖ ^ 2) atTop (𝓝 (0 ^ 2)) :=
      ((tendsto_iff_norm_sub_tendsto_zero).mp hg_lim).pow 2
    simpa only [zero_pow two_ne_zero] using h0
  refine hnorm_sq.congr fun k ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (g_lp k - hg₀_mem.toLp g₀)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (g_lp k) (hg₀_mem.toLp g₀),
    (memLp_timeFoldConv_slice hK_cont hab (ε k) hz.measurable_gradient hg_sq t₀).coeFn_toLp,
    hg₀_mem.coeFn_toLp] with x hx hxk hx₀
  rw [hx, Pi.sub_apply, hxk, hx₀]

private lemma tendsto_grad_endpoint_strongH21 {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {a b : ℝ}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hab : a < b) {K : ℝ → ℝ} (hK_cd : ContDiff ℝ 2 K) (hK_nn : ∀ t, 0 ≤ K t)
    (hK_supp : ∀ t, 1 ≤ |t| → K t = 0) (hK_int : (∫ t in (-1 : ℝ)..1, K t) = 1)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < (b - a) / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (h_end : t₀ = a ∨ t₀ = b)
    (hval : Tendsto (fun k ↦ ∫ x in Ω, (timeFoldConv K a b (ε k) z (x, t₀) - z (x, t₀)) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in Ω, ‖timeFoldConv K a b (ε k)
        (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, t₀) -
        gradient (fun y ↦ z (y, t₀)) x‖ ^ 2) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let gF : E × ℝ → E := fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1
  let LF : E × ℝ → ℝ := fun p ↦ Δ (fun y ↦ z (y, p.2)) p.1
  let dtz : E × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ z (p.1, τ)) p.2
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have hK1 : ContDiff ℝ 1 K := hK_cd.of_le one_le_two
  obtain ⟨hz_sq, hg_sq, hdtz_sq, hΔ_sq⟩ := strongH21_bulk_sq_integrableOn hz
  rcases TauCeti.PDE.isParabolicStrongH21Dirichlet_iff.mp hz with
    ⟨_, hdtz_m, _, _, _, _, _, hftc_ae, _, _⟩
  let E_g : ℕ → ℝ := fun k ↦
    ∫ τ in a..b, ∫ x in Ω, ‖timeFoldConv K a b (ε k) gF (x, τ) - gF (x, τ)‖ ^ 2
  let E_L : ℕ → ℝ := fun k ↦
    ∫ τ in a..b, ∫ x in Ω, (timeFoldConv K a b (ε k) LF (x, τ) - LF (x, τ)) ^ 2
  let E_dt : ℕ → ℝ := fun k ↦
    ∫ τ in a..b, ∫ x in Ω, (timeFoldDerivConv K a b (ε k) z (x, τ) - dtz (x, τ)) ^ 2
  have hEg_lim : Tendsto E_g atTop (𝓝 0) :=
    tendsto_timeFoldConv_euclidean_L2 hab hK_cd.continuous hK_nn hK_supp hK_int
      hz.measurable_gradient hg_sq hε_pos hε_lt hε_lim
  have hEL_lim : Tendsto E_L atTop (𝓝 0) := by
    have hΔ_sq' : IntegrableOn (fun p : E × ℝ ↦ LF p ^ 2)
        (Set.univ ×ˢ Set.Icc a b) ((volume.restrict Ω).prod volume) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hΔ_sq
    exact tendsto_timeFoldConv_L2 hab hK_cd.continuous hK_nn hK_supp hK_int
      hz.measurable_laplacian hΔ_sq' hε_pos hε_lt hε_lim
  have hEdt_lim : Tendsto E_dt atTop (𝓝 0) := by
    have hdtz_sq' : IntegrableOn (fun p : E × ℝ ↦ dtz p ^ 2)
        (Set.univ ×ˢ Set.Icc a b) ((volume.restrict Ω).prod volume) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hdtz_sq
    exact tendsto_timeFoldDerivConv_L2_of_ftc hab hK1 hK_nn hK_supp hK_int
      hdtz_m hdtz_sq' hftc_ae hε_pos hε_lt hε_lim
  let g_lp : ℕ → Lp E 2 (volume.restrict Ω) := fun k ↦
    (memLp_timeFoldConv_slice hK_cd.continuous hab (ε k) hz.measurable_gradient hg_sq t₀).toLp
      (fun x ↦ timeFoldConv K a b (ε k) gF (x, t₀))
  have hcauchy : CauchySeq g_lp := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    obtain ⟨N_g, hNg⟩ := Metric.tendsto_atTop.mp hEg_lim ((b - a) * η ^ 2 / 12) (by positivity)
    obtain ⟨N_L, hNL⟩ := Metric.tendsto_atTop.mp hEL_lim (η ^ 2 / 12) (by positivity)
    obtain ⟨N_dt, hNdt⟩ := Metric.tendsto_atTop.mp hEdt_lim (η ^ 2 / 12) (by positivity)
    refine ⟨max N_g (max N_L N_dt), fun j hj k hk ↦ ?_⟩
    have hjg := hNg j (le_trans (le_max_left _ _) hj)
    have hkg := hNg k (le_trans (le_max_left _ _) hk)
    have hjL := hNL j (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hj)
    have hkL := hNL k (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hk)
    have hjdt := hNdt j (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hj)
    have hkdt := hNdt k (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hk)
    rw [Real.dist_eq, sub_zero] at hjg hkg hjL hkL hjdt hkdt
    have hEg_le : ∀ m ≥ N_g, E_g m < (b - a) * η ^ 2 / 12 := fun m hm ↦
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq, sub_zero] using hNg m hm)
    have hEL_le : ∀ m ≥ N_L, E_L m < η ^ 2 / 12 := fun m hm ↦
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq, sub_zero] using hNL m hm)
    have hEdt_le : ∀ m ≥ N_dt, E_dt m < η ^ 2 / 12 := fun m hm ↦
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq, sub_zero] using hNdt m hm)
    have hj_g : E_g j < (b - a) * η ^ 2 / 12 := hEg_le j (le_trans (le_max_left _ _) hj)
    have hk_g : E_g k < (b - a) * η ^ 2 / 12 := hEg_le k (le_trans (le_max_left _ _) hk)
    have hj_L : E_L j < η ^ 2 / 12 :=
      hEL_le j (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hj)
    have hk_L : E_L k < η ^ 2 / 12 :=
      hEL_le k (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hk)
    have hj_dt : E_dt j < η ^ 2 / 12 :=
      hEdt_le j (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hj)
    have hk_dt : E_dt k < η ^ 2 / 12 :=
      hEdt_le k (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hk)
    let μ_Ω := volume.restrict Ω
    let μ_I := volume.restrict (Set.Ioc a b)
    have hnorm_eq : ‖g_lp j - g_lp k‖ ^ 2 =
        ∫ x in Ω, ‖timeFoldConv K a b (ε j) gF (x, t₀) -
          timeFoldConv K a b (ε k) gF (x, t₀)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (g_lp j - g_lp k)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (g_lp j) (g_lp k),
        (memLp_timeFoldConv_slice hK_cd.continuous hab (ε j)
          hz.measurable_gradient hg_sq t₀).coeFn_toLp,
        (memLp_timeFoldConv_slice hK_cd.continuous hab (ε k)
          hz.measurable_gradient hg_sq t₀).coeFn_toLp] with x hx hxj hxk
      rw [hx, Pi.sub_apply, hxj, hxk]
    have hslice_est := diff_slice_norm_grad_sq_le hΩ hGG hab hK_cd hz (ε j) (ε k) t₀ h_end
    have hI_g : (∫ τ in a..b, ∫ x in Ω, ‖timeFoldConv K a b (ε j) gF (x, τ) -
        timeFoldConv K a b (ε k) gF (x, τ)‖ ^ 2) ≤ 2 * E_g j + 2 * E_g k := by
      have hm_conv : ∀ m : ℕ, Measurable (fun p : E × ℝ ↦
          ‖timeFoldConv K a b (ε m) gF p - gF p‖ ^ 2) := fun m ↦
        (((measurable_timeFoldConv hK_cd.continuous hab (ε m) hz.measurable_gradient).sub
          hz.measurable_gradient).norm).pow_const 2
      have hi_g_err : ∀ m : ℕ, Integrable (fun p : E × ℝ ↦
          ‖timeFoldConv K a b (ε m) gF p - gF p‖ ^ 2) (μ_Ω.prod μ_I) := fun m ↦ by
        have h1 := integrable_prod_Ioc_of_integrableOn_Icc_lm
          (integrableOn_sq_timeFoldConv hK_cd.continuous hab (ε m) hz.measurable_gradient hg_sq)
        have h2 := integrable_prod_Ioc_of_integrableOn_Icc_lm hg_sq
        refine ((h1.add h2).const_mul 2).mono' (hm_conv m).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        calc ‖timeFoldConv K a b (ε m) gF p - gF p‖ ^ 2
            ≤ (‖timeFoldConv K a b (ε m) gF p‖ + ‖gF p‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
          _ ≤ 2 * (‖timeFoldConv K a b (ε m) gF p‖ ^ 2 + ‖gF p‖ ^ 2) := by
              nlinarith [sq_nonneg (‖timeFoldConv K a b (ε m) gF p‖ - ‖gF p‖)]
      have hi_jk : Integrable (fun p : E × ℝ ↦
          ‖timeFoldConv K a b (ε j) gF p - timeFoldConv K a b (ε k) gF p‖ ^ 2) (μ_Ω.prod μ_I) := by
        have h1 := integrable_prod_Ioc_of_integrableOn_Icc_lm
          (integrableOn_sq_timeFoldConv hK_cd.continuous hab (ε j) hz.measurable_gradient hg_sq)
        have h2 := integrable_prod_Ioc_of_integrableOn_Icc_lm
          (integrableOn_sq_timeFoldConv hK_cd.continuous hab (ε k) hz.measurable_gradient hg_sq)
        have hm : Measurable (fun p : E × ℝ ↦
            ‖timeFoldConv K a b (ε j) gF p - timeFoldConv K a b (ε k) gF p‖ ^ 2) :=
          (((measurable_timeFoldConv hK_cd.continuous hab (ε j) hz.measurable_gradient).sub
            (measurable_timeFoldConv hK_cd.continuous hab (ε k)
              hz.measurable_gradient)).norm).pow_const 2
        refine ((h1.add h2).const_mul 2).mono' hm.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        calc ‖timeFoldConv K a b (ε j) gF p - timeFoldConv K a b (ε k) gF p‖ ^ 2
            ≤ (‖timeFoldConv K a b (ε j) gF p‖ + ‖timeFoldConv K a b (ε k) gF p‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
          _ ≤ 2 * (‖timeFoldConv K a b (ε j) gF p‖ ^ 2 +
                ‖timeFoldConv K a b (ε k) gF p‖ ^ 2) := by
              nlinarith [sq_nonneg
                (‖timeFoldConv K a b (ε j) gF p‖ - ‖timeFoldConv K a b (ε k) gF p‖)]
      have hmono := integral_mono hi_jk (((hi_g_err j).const_mul 2).add ((hi_g_err k).const_mul 2))
        fun p ↦ by
          dsimp only [Pi.add_apply]
          calc ‖timeFoldConv K a b (ε j) gF p - timeFoldConv K a b (ε k) gF p‖ ^ 2
              = ‖(timeFoldConv K a b (ε j) gF p - gF p) -
                  (timeFoldConv K a b (ε k) gF p - gF p)‖ ^ 2 := by
                  rw [sub_sub_sub_cancel_right]
            _ ≤ (‖timeFoldConv K a b (ε j) gF p - gF p‖ +
                  ‖timeFoldConv K a b (ε k) gF p - gF p‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
            _ ≤ 2 * ‖timeFoldConv K a b (ε j) gF p - gF p‖ ^ 2 +
                  2 * ‖timeFoldConv K a b (ε k) gF p - gF p‖ ^ 2 := by
                  nlinarith [sq_nonneg
                    (‖timeFoldConv K a b (ε j) gF p - gF p‖ -
                      ‖timeFoldConv K a b (ε k) gF p - gF p‖)]
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add ((hi_g_err j).const_mul 2) ((hi_g_err k).const_mul 2),
        integral_const_mul, integral_const_mul,
        MeasureTheory.integral_prod_symm _ hi_jk,
        MeasureTheory.integral_prod_symm _ (hi_g_err j),
        MeasureTheory.integral_prod_symm _ (hi_g_err k),
        ← intervalIntegral.integral_of_le hab.le,
        ← intervalIntegral.integral_of_le hab.le,
        ← intervalIntegral.integral_of_le hab.le] at hmono
      exact hmono
    have hsq_sub_le : ∀ u v : ℝ, (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v ↦ by
      nlinarith [sq_nonneg (u + v)]
    have htri_sq : ∀ u v w : ℝ, (u - v) ^ 2 ≤ 2 * (u - w) ^ 2 + 2 * (v - w) ^ 2 :=
      fun u v w ↦ by nlinarith [sq_nonneg ((u - w) + (v - w))]
    have hI_L : (∫ τ in a..b, ∫ x in Ω, (timeFoldConv K a b (ε j) LF (x, τ) -
        timeFoldConv K a b (ε k) LF (x, τ)) ^ 2) ≤ 2 * E_L j + 2 * E_L k := by
      have hm_conv : ∀ m : ℕ, Measurable (fun p : E × ℝ ↦
          (timeFoldConv K a b (ε m) LF p - LF p) ^ 2) := fun m ↦
        ((measurable_timeFoldConv hK_cd.continuous hab (ε m) hz.measurable_laplacian).sub
          hz.measurable_laplacian).pow_const 2
      have hi_L_err : ∀ m : ℕ, Integrable (fun p : E × ℝ ↦
          (timeFoldConv K a b (ε m) LF p - LF p) ^ 2) (μ_Ω.prod μ_I) := fun m ↦ by
        have h1 := integrable_prod_Ioc_of_integrableOn_Icc_lm
          (integrableOn_sq_timeFoldConv hK_cd.continuous hab (ε m) hz.measurable_laplacian hΔ_sq)
        have h2 := integrable_prod_Ioc_of_integrableOn_Icc_lm hΔ_sq
        refine ((h1.add h2).const_mul 2).mono' (hm_conv m).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
        exact hsq_sub_le _ _
      have hi_jk : Integrable (fun p : E × ℝ ↦
          (timeFoldConv K a b (ε j) LF p - timeFoldConv K a b (ε k) LF p) ^ 2)
          (μ_Ω.prod μ_I) := by
        have h1 := integrable_prod_Ioc_of_integrableOn_Icc_lm
          (integrableOn_sq_timeFoldConv hK_cd.continuous hab (ε j) hz.measurable_laplacian hΔ_sq)
        have h2 := integrable_prod_Ioc_of_integrableOn_Icc_lm
          (integrableOn_sq_timeFoldConv hK_cd.continuous hab (ε k) hz.measurable_laplacian hΔ_sq)
        have hm : Measurable (fun p : E × ℝ ↦
            (timeFoldConv K a b (ε j) LF p - timeFoldConv K a b (ε k) LF p) ^ 2) :=
          ((measurable_timeFoldConv hK_cd.continuous hab (ε j) hz.measurable_laplacian).sub
            (measurable_timeFoldConv hK_cd.continuous hab (ε k)
              hz.measurable_laplacian)).pow_const 2
        refine ((h1.add h2).const_mul 2).mono' hm.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
        exact hsq_sub_le _ _
      have hmono := integral_mono hi_jk (((hi_L_err j).const_mul 2).add ((hi_L_err k).const_mul 2))
        fun p ↦ by
          dsimp only [Pi.add_apply]
          exact htri_sq _ _ _
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add ((hi_L_err j).const_mul 2) ((hi_L_err k).const_mul 2),
        integral_const_mul, integral_const_mul,
        MeasureTheory.integral_prod_symm _ hi_jk,
        MeasureTheory.integral_prod_symm _ (hi_L_err j),
        MeasureTheory.integral_prod_symm _ (hi_L_err k),
        ← intervalIntegral.integral_of_le hab.le,
        ← intervalIntegral.integral_of_le hab.le,
        ← intervalIntegral.integral_of_le hab.le] at hmono
      exact hmono
    have hI_dt : (∫ τ in a..b, ∫ x in Ω, (timeFoldDerivConv K a b (ε j) z (x, τ) -
        timeFoldDerivConv K a b (ε k) z (x, τ)) ^ 2) ≤ 2 * E_dt j + 2 * E_dt k := by
      have hm_conv : ∀ m : ℕ, Measurable (fun p : E × ℝ ↦
          (timeFoldDerivConv K a b (ε m) z p - dtz p) ^ 2) := fun m ↦
        ((measurable_timeFoldDerivConv hK1 hab (ε m) hz.measurable).sub hdtz_m).pow_const 2
      have hi_dt_err : ∀ m : ℕ, Integrable (fun p : E × ℝ ↦
          (timeFoldDerivConv K a b (ε m) z p - dtz p) ^ 2) (μ_Ω.prod μ_I) := fun m ↦ by
        have h1 := integrable_prod_Ioc_of_integrableOn_Icc_lm
          (integrableOn_sq_timeFoldDerivConv hK1 hab (ε m) hz.measurable hz_sq)
        have h2 := integrable_prod_Ioc_of_integrableOn_Icc_lm hdtz_sq
        refine ((h1.add h2).const_mul 2).mono' (hm_conv m).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
        exact hsq_sub_le _ _
      have hi_jk : Integrable (fun p : E × ℝ ↦
          (timeFoldDerivConv K a b (ε j) z p - timeFoldDerivConv K a b (ε k) z p) ^ 2)
          (μ_Ω.prod μ_I) := by
        have h1 := integrable_prod_Ioc_of_integrableOn_Icc_lm
          (integrableOn_sq_timeFoldDerivConv hK1 hab (ε j) hz.measurable hz_sq)
        have h2 := integrable_prod_Ioc_of_integrableOn_Icc_lm
          (integrableOn_sq_timeFoldDerivConv hK1 hab (ε k) hz.measurable hz_sq)
        have hm : Measurable (fun p : E × ℝ ↦
            (timeFoldDerivConv K a b (ε j) z p - timeFoldDerivConv K a b (ε k) z p) ^ 2) :=
          ((measurable_timeFoldDerivConv hK1 hab (ε j) hz.measurable).sub
            (measurable_timeFoldDerivConv hK1 hab (ε k) hz.measurable)).pow_const 2
        refine ((h1.add h2).const_mul 2).mono' hm.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
        exact hsq_sub_le _ _
      have hmono := integral_mono hi_jk
        (((hi_dt_err j).const_mul 2).add ((hi_dt_err k).const_mul 2)) fun p ↦ by
          dsimp only [Pi.add_apply]
          exact htri_sq _ _ _
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add ((hi_dt_err j).const_mul 2) ((hi_dt_err k).const_mul 2),
        integral_const_mul, integral_const_mul,
        MeasureTheory.integral_prod_symm _ hi_jk,
        MeasureTheory.integral_prod_symm _ (hi_dt_err j),
        MeasureTheory.integral_prod_symm _ (hi_dt_err k),
        ← intervalIntegral.integral_of_le hab.le,
        ← intervalIntegral.integral_of_le hab.le,
        ← intervalIntegral.integral_of_le hab.le] at hmono
      exact hmono
    have hterm1 : (b - a)⁻¹ *
        (∫ τ in a..b, ∫ x in Ω, ‖timeFoldConv K a b (ε j) gF (x, τ) -
          timeFoldConv K a b (ε k) gF (x, τ)‖ ^ 2) < η ^ 2 / 3 := by
      have hsum_lt : (∫ τ in a..b, ∫ x in Ω, ‖timeFoldConv K a b (ε j) gF (x, τ) -
            timeFoldConv K a b (ε k) gF (x, τ)‖ ^ 2) <
          2 * ((b - a) * η ^ 2 / 12) + 2 * ((b - a) * η ^ 2 / 12) :=
        hI_g.trans_lt (by linarith only [hj_g, hk_g])
      have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hba_pos)
      have heq : (b - a)⁻¹ * (2 * ((b - a) * η ^ 2 / 12) + 2 * ((b - a) * η ^ 2 / 12)) =
          η ^ 2 / 3 := by
        field_simp [hba_pos.ne']; ring
      exact hmul.trans_eq heq
    have hsq_lt : ‖g_lp j - g_lp k‖ ^ 2 < η ^ 2 := by
      rw [hnorm_eq]
      have h1 : (∫ τ in a..b, ∫ x in Ω, (timeFoldConv K a b (ε j) LF (x, τ) -
          timeFoldConv K a b (ε k) LF (x, τ)) ^ 2) < η ^ 2 / 3 :=
        hI_L.trans_lt (by linarith only [hj_L, hk_L])
      have h2 : (∫ τ in a..b, ∫ x in Ω, (timeFoldDerivConv K a b (ε j) z (x, τ) -
          timeFoldDerivConv K a b (ε k) z (x, τ)) ^ 2) < η ^ 2 / 3 :=
        hI_dt.trans_lt (by linarith only [hj_dt, hk_dt])
      have hslice_est' : (∫ x in Ω, ‖timeFoldConv K a b (ε j) gF (x, t₀) -
            timeFoldConv K a b (ε k) gF (x, t₀)‖ ^ 2) ≤
          (b - a)⁻¹ * (∫ τ in a..b, ∫ x in Ω, ‖timeFoldConv K a b (ε j) gF (x, τ) -
            timeFoldConv K a b (ε k) gF (x, τ)‖ ^ 2) +
            (∫ τ in a..b, ∫ x in Ω, (timeFoldConv K a b (ε j) LF (x, τ) -
              timeFoldConv K a b (ε k) LF (x, τ)) ^ 2) +
            ∫ τ in a..b, ∫ x in Ω, (timeFoldDerivConv K a b (ε j) z (x, τ) -
              timeFoldDerivConv K a b (ε k) z (x, τ)) ^ 2 := hslice_est
      linarith only [hslice_est', hterm1, h1, h2]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hη.le hsq_lt
  exact tendsto_grad_slice_of_cauchy_and_val hΩ hab hK_cd.continuous hz ht₀ hval hcauchy

/-- **Lions--Magenes $H^1(\Omega)$ endpoint trace convergence for strong $H^{2,1}$ Dirichlet
functions.** For every smooth bounded domain $\Omega \subset \mathbb{R}^n$ with Gauss--Green
bundle $D$, $a < b$, smooth nonnegative mollifier $K \in C^2(\mathbb{R})$ supported in $[-1, 1]$
with unit integral, every strong parabolic Sobolev Dirichlet function
`IsParabolicStrongH21Dirichlet Ω D a b z`, and any sequence $\varepsilon_k \in (0, \frac{b-a}{2})$
tending to $0$, the folded mollifications $z_{\varepsilon_k}(\cdot, t_0)$ and their spatial
mollified gradients $K_{\varepsilon_k} *_t^{\mathrm{fold}} \nabla_x z(\cdot, t_0)$ converge in
$L^2(\Omega)$ and $L^2(\Omega; \mathbb{R}^n)$ at both endpoints $t_0 \in \{a, b\}$. -/
theorem tendsto_timeFoldConv_endpoints_strongH21
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {a b : ℝ}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hab : a < b) {K : ℝ → ℝ} (hK_cd : ContDiff ℝ 2 K) (hK_nn : ∀ t, 0 ≤ K t)
    (hK_supp : ∀ t, 1 ≤ |t| → K t = 0) (hK_int : (∫ t in (-1 : ℝ)..1, K t) = 1)
    {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hz : TauCeti.PDE.IsParabolicStrongH21Dirichlet Ω D a b z)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < (b - a) / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    (Tendsto (fun k ↦ ∫ x in Ω, (timeFoldConv K a b (ε k) z (x, a) - z (x, a)) ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω, ‖timeFoldConv K a b (ε k)
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, a) -
          gradient (fun y ↦ z (y, a)) x‖ ^ 2) atTop (𝓝 0)) ∧
    (Tendsto (fun k ↦ ∫ x in Ω, (timeFoldConv K a b (ε k) z (x, b) - z (x, b)) ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x in Ω, ‖timeFoldConv K a b (ε k)
          (fun p ↦ gradient (fun y ↦ z (y, p.2)) p.1) (x, b) -
          gradient (fun y ↦ z (y, b)) x‖ ^ 2) atTop (𝓝 0)) := by
  obtain ⟨hval_a, hval_b⟩ := tendsto_timeFoldConv_endpoint_val hΩ.isBounded hab hK_cd.continuous
    hK_nn hK_supp hK_int hz hε_pos hε_lt hε_lim
  exact ⟨⟨hval_a, tendsto_grad_endpoint_strongH21 hΩ hGG hab hK_cd hK_nn hK_supp hK_int hz
      hε_pos hε_lt hε_lim ⟨le_rfl, hab.le⟩ (Or.inl rfl) hval_a⟩,
    ⟨hval_b, tendsto_grad_endpoint_strongH21 hΩ hGG hab hK_cd hK_nn hK_supp hK_int hz
      hε_pos hε_lt hε_lim ⟨hab.le, le_rfl⟩ (Or.inr rfl) hval_b⟩⟩

end EndpointTrace

end ParabolicInverseSource

end
