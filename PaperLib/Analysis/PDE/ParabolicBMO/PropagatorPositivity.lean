module

public import PaperLib.Analysis.PDE.ParabolicBMO.PropagatorSeries

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positivity and Free-Heat Domination for Linear Parabolic Potential Propagators

This module proves Volterra kernel-collapse identities, strict positivity / nonnegativity
`0 ≤ Γ(t, x; s, y)`, free-heat domination `Γ(t, x; s, y) ≤ G_ν(t - s, x - y)` for nonnegative
potentials `0 ≤ a ≤ M`, and the quadratic Duhamel deficit lower bound
`dampedHeatPropagator_duhamel_sub_ge` via Volterra uniqueness against the screened perturbation
series.

## Main declarations

* `PaperLib.ParabolicBMO.heatKernel_volterra_collapse`: spatial heat-kernel collapse of nested
  Volterra integrals.
* `PaperLib.ParabolicBMO.dampedHeatPropagator_nonneg`: nonnegativity `0 ≤ Γ(t, x; s, y)` for
  bounded measurable potentials.
* `PaperLib.ParabolicBMO.dampedHeatPropagator_le_heatKernel`: free-heat domination
  `Γ(t, x; s, y) ≤ G_ν(t - s, x - y)` when `0 ≤ a ≤ M`.
* `PaperLib.ParabolicBMO.dampedHeatPropagator_duhamel_sub_ge`: quadratic Duhamel lower bound for
  nonnegative potentials.
-/

public section

noncomputable section

namespace PaperLib.ParabolicBMO

open Filter MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

private lemma continuous_integrableOn_Ioo {f : ℝ → ℝ} (hf : Continuous f) (s t : ℝ) :
    IntegrableOn f (Set.Ioo s t) :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integrableOn_const_Ioo (C s t : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioo s t) :=
  continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma hasDerivAt_pow_div_factorial (M s : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (fun r ↦ (M * (r - s)) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (M * ((M * (r - s)) ^ k / (k.factorial : ℝ))) r := by
  have hd : HasDerivAt (fun r ↦ M * (r - s)) M r := by
    simpa using ((hasDerivAt_id r).sub_const s).const_mul M
  refine ((hd.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]

private lemma integral_Ioo_pow_div_factorial (M : ℝ) {s t : ℝ} (hst : s ≤ t) (k : ℕ) :
    (∫ r in Set.Ioo s t, M * ((M * (r - s)) ^ k / (k.factorial : ℝ))) =
      (M * (t - s)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_pow_div_factorial M s k r)
      ((continuous_const.mul
        (((continuous_const.mul (continuous_id.sub continuous_const)).pow k).div_const
          _)).intervalIntegrable s t)]
  simp

private lemma integral_Ioo_right_mul_exp_neg (M s : ℝ) {σ r : ℝ} (hσr : σ ≤ r) :
    (∫ τ in Set.Ioo σ r, M * Real.exp (-M * (τ - s))) =
      Real.exp (-M * (σ - s)) - Real.exp (-M * (r - s)) := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun u ↦ -Real.exp (-M * (u - s)))
      (M * Real.exp (-M * (τ - s))) τ := by
    intro τ
    refine ((((hasDerivAt_id τ).sub_const s).const_mul (-M)).exp.neg).congr_deriv ?_
    simp only [id_eq]
    ring
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hσr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const)))).intervalIntegrable σ r)]
  ring

private lemma integral_Ioo_mul_exp_neg (M : ℝ) {s r : ℝ} (hsr : s ≤ r) :
    (∫ τ in Set.Ioo s r, M * Real.exp (-M * (τ - s))) =
      1 - Real.exp (-M * (r - s)) := by
  simpa using integral_Ioo_right_mul_exp_neg M s hsr


private lemma nonneg_of_abs_le_on_Ioo {d : ℕ} {M s t : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hst : s < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M) :
    0 ≤ M :=
  (abs_nonneg _).trans (haM ((s + t) / 2) ⟨by linarith, by linarith⟩ 0)


private lemma measurable_heatKernel_uncurry {d : ℕ} :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel p.1 p.2 := by
  have h : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel p.1 p.2) =
      fun p ↦ (4 * π * p.1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
        Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) :=
    funext fun p ↦ TauCeti.heatKernel_apply p.1 p.2
  rw [h]
  fun_prop

private lemma measurable_heatKernel_sub {d : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ} {u v : α → EuclideanSpace ℝ (Fin d)} (ν : ℝ)
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a ↦ TauCeti.heatKernel (ν * (f a - g a)) (u a - v a) :=
  measurable_heatKernel_uncurry.comp ((measurable_const.mul (hf.sub hg)).prodMk (hu.sub hv))


/-! ### Volterra collapse, nonnegativity, and free-heat domination -/

section NonnegativityAndDomination

private lemma eq_zero_of_volterra_kernel_bound {d : ℕ} {ν M C t s : ℝ}
    {a Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hν : 0 < ν) (hst : s < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (hΦ_bdd : ∀ r ∈ Set.Ioc s t, ∀ z,
      |Φ r z| ≤ C * TauCeti.heatKernel (ν * (r - s)) (z - y))
    (hΦ_eq : ∀ r ∈ Set.Ioc s t, ∀ z,
      Φ r z = -∫ σ in Set.Ioo s r, ∫ w,
        TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * Φ σ w)
    (x : EuclideanSpace ℝ (Fin d)) :
    Φ t x = 0 := by
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  have hiter : ∀ k : ℕ, ∀ r ∈ Set.Ioc s t, ∀ z,
      |Φ r z| ≤ C * ((M * (r - s)) ^ k / (k.factorial : ℝ)) *
        TauCeti.heatKernel (ν * (r - s)) (z - y) := by
    intro k
    induction k with
    | zero =>
      intro r hr z
      simpa using hΦ_bdd r hr z
    | succ k ih =>
      intro r hr z
      rw [hΦ_eq r hr z, abs_neg, ← Real.norm_eq_abs]
      set K : ℝ := TauCeti.heatKernel (ν * (r - s)) (z - y)
      have hg_cont : Continuous fun σ : ℝ ↦
          C * (M * ((M * (σ - s)) ^ k / (k.factorial : ℝ))) * K := by fun_prop
      refine (norm_integral_le_of_norm_le (continuous_integrableOn_Ioo hg_cont s r) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        set c : ℝ := C * (M * ((M * (σ - s)) ^ k / (k.factorial : ℝ)))
        have hint_w : Integrable fun w ↦
            c * (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
              TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
          (integrable_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y).const_mul c
        refine (norm_integral_le_of_norm_le hint_w (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
        · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
          have hih := ih σ ⟨hσ.1, hσ.2.le.trans hr.2⟩ w
          have h1 : TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| ≤
              TauCeti.heatKernel (ν * (r - σ)) (z - w) * M :=
            mul_le_mul_of_nonneg_left (haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) hKpos.le
          calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| * |Φ σ w|
              ≤ (TauCeti.heatKernel (ν * (r - σ)) (z - w) * M) *
                  (C * ((M * (σ - s)) ^ k / (k.factorial : ℝ)) *
                    TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
                mul_le_mul h1 hih (abs_nonneg _) (mul_nonneg hKpos.le hM)
            _ = c * (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                  TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by
                simp only [c]; ring
        · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y]
      · simp_rw [← mul_assoc]
        rw [integral_mul_const]
        simp_rw [mul_assoc]
        rw [integral_const_mul, integral_Ioo_pow_div_factorial M hr.1.le k]
        ring
  have htend : Tendsto (fun k : ℕ ↦
      C * ((M * (t - s)) ^ k / (k.factorial : ℝ)) *
        TauCeti.heatKernel (ν * (t - s)) (x - y)) atTop (𝓝 0) := by
    simpa using (((Real.summable_pow_div_factorial (M * (t - s))).tendsto_atTop_zero.const_mul
      C).mul_const (TauCeti.heatKernel (ν * (t - s)) (x - y)))
  have hle : |Φ t x| ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k t ⟨hst, le_rfl⟩ x)
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

private lemma integral_Ioo_Ioo_swap {s r B : ℝ} {k g : ℝ → ℝ}
    (hsr : s < r) (hB : 0 ≤ B) (hk : Continuous k) (hg_meas : Measurable g)
    (hg_bdd : ∀ σ ∈ Set.Ioo s r, |g σ| ≤ B) :
    (∫ τ in Set.Ioo s r, k τ * ∫ σ in Set.Ioo s τ, g σ) =
      ∫ σ in Set.Ioo s r, (∫ τ in Set.Ioo σ r, k τ) * g σ := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc s r) hk.continuousOn
  have hK₀ : 0 ≤ K := (norm_nonneg (k s)).trans (hK s (left_mem_Icc.mpr hsr.le))
  let S : Set (ℝ × ℝ) :=
    ({p : ℝ × ℝ | s < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1}) ∩ {p : ℝ × ℝ | p.1 < r}
  have hS_meas : MeasurableSet S :=
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)).inter
      (measurableSet_lt measurable_fst measurable_const)
  let F : ℝ × ℝ → ℝ := S.indicator fun p ↦ k p.1 * g p.2
  have hF_meas : Measurable F :=
    ((hk.measurable.comp measurable_fst).fun_mul (hg_meas.comp measurable_snd)).indicator hS_meas
  have hsub : S ⊆ Set.Ioo s r ×ˢ Set.Ioo s r :=
    fun p ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩
  have hrect_fin : (volume : Measure ℝ).prod volume (Set.Ioo s r ×ˢ Set.Ioo s r) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  have hmaj_int : Integrable ((Set.Ioo s r ×ˢ Set.Ioo s r).indicator fun _ : ℝ × ℝ ↦ K * B) :=
    (integrableOn_const hrect_fin.ne).integrable_indicator
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have hF_int : Integrable F (volume.prod volume) := by
    refine hmaj_int.mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp only [F, hp, Set.indicator_of_mem, hsub hp, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK p.1 (Ioo_subset_Icc_self (hsub hp).1))
        (hg_bdd p.2 (hsub hp).2) (abs_nonneg _) hK₀
    · simp only [F, Set.indicator_of_notMem hp, norm_zero]
      exact Set.indicator_apply_nonneg fun _ ↦ mul_nonneg hK₀ hB
  have hswap := integral_integral_swap (f := Function.curry F) hF_int
  have hlhs : (∫ τ : ℝ, ∫ σ : ℝ, Function.curry F τ σ) =
      ∫ τ in Set.Ioo s r, k τ * ∫ σ in Set.Ioo s τ, g σ := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    by_cases hτ : τ ∈ Set.Ioo s r
    · rw [Set.indicator_of_mem hτ, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
      by_cases hσ : σ ∈ Set.Ioo s τ
      · have hmem : (τ, σ) ∈ S := ⟨⟨hσ.1, hσ.2⟩, hτ.2⟩
        simp [Function.curry, F, hσ, hmem]
      · have hnmem : (τ, σ) ∉ S := fun ⟨⟨h1, h2⟩, _⟩ ↦ hσ ⟨h1, h2⟩
        simp [Function.curry, F, hσ, hnmem]
    · simp only [Function.curry]
      have hzero : (fun σ : ℝ ↦ F (τ, σ)) = 0 := by
        ext σ
        have hnmem : (τ, σ) ∉ S := fun ⟨⟨h1, h2⟩, h3⟩ ↦ hτ ⟨h1.trans h2, h3⟩
        simp [F, hnmem]
      simp [hτ, hzero]
  have hrhs : (∫ σ : ℝ, ∫ τ : ℝ, Function.curry F τ σ) =
      ∫ σ in Set.Ioo s r, (∫ τ in Set.Ioo σ r, k τ) * g σ := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
    by_cases hσ : σ ∈ Set.Ioo s r
    · rw [Set.indicator_of_mem hσ, ← integral_mul_const, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
      by_cases hτ : τ ∈ Set.Ioo σ r
      · have hmem : (τ, σ) ∈ S := ⟨⟨hσ.1, hτ.1⟩, hτ.2⟩
        simp [Function.curry, F, hτ, hmem]
      · have hnmem : (τ, σ) ∉ S := fun ⟨⟨_, h2⟩, h3⟩ ↦ hτ ⟨h2, h3⟩
        simp [Function.curry, F, hτ, hnmem]
    · simp only [Function.curry]
      have hzero : (fun τ : ℝ ↦ F (τ, σ)) = 0 := by
        ext τ
        have hnmem : (τ, σ) ∉ S := fun ⟨⟨h1, h2⟩, h3⟩ ↦ hσ ⟨h1, h2.trans h3⟩
        simp [F, hnmem]
      simp [hσ, hzero]
  rw [← hlhs, hswap, hrhs]

/-- Spatial convolution with the free heat kernel collapses an inner Volterra heat integral
from `[s, τ]` to `[s, r]` when `s < τ < r`. -/
theorem heatKernel_volterra_collapse {d : ℕ} {ν C s τ r : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hν : 0 < ν) (hsτ : s < τ) (hτr : τ < r)
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_bdd : ∀ σ ∈ Set.Ioo s τ, ∀ w,
      |φ σ w| ≤ C * TauCeti.heatKernel (ν * (σ - s)) (w - y))
    (z : EuclideanSpace ℝ (Fin d)) :
    (∫ u, TauCeti.heatKernel (ν * (r - τ)) (z - u) *
        ∫ σ in Set.Ioo s τ, ∫ w,
          TauCeti.heatKernel (ν * (τ - σ)) (u - w) * φ σ w) =
      ∫ σ in Set.Ioo s τ, ∫ w,
        TauCeti.heatKernel (ν * (r - σ)) (z - w) * φ σ w := by
  let E := EuclideanSpace ℝ (Fin d)
  let J : ℝ → E → ℝ := fun σ u ↦ ∫ w : E, TauCeti.heatKernel (ν * (τ - σ)) (u - w) * φ σ w
  have hJ_meas : Measurable (Function.uncurry J) := by
    let Q := (ℝ × E) × E
    have h₁ : Measurable fun q : Q ↦ TauCeti.heatKernel (ν * (τ - q.1.1)) (q.1.2 - q.2) :=
      measurable_heatKernel_sub ν measurable_const (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst) measurable_snd
    have h₂ : Measurable fun q : Q ↦ φ q.1.1 q.2 :=
      hφ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact ((h₁.fun_mul h₂).stronglyMeasurable.integral_prod_right').measurable
  have hJ_bdd : ∀ σ ∈ Set.Ioo s τ, ∀ u : E,
      |J σ u| ≤ C * TauCeti.heatKernel (ν * (τ - s)) (u - y) := by
    intro σ hσ u
    rw [← Real.norm_eq_abs]
    have hmaj : Integrable fun w : E ↦
        C * (TauCeti.heatKernel (ν * (τ - σ)) (u - w) *
          TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
      (integrable_heatKernel_mul_heatKernel hν hσ.1 hσ.2 u y).const_mul C
    refine (norm_integral_le_of_norm_le hmaj (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (u - w))]
      calc TauCeti.heatKernel (ν * (τ - σ)) (u - w) * |φ σ w|
          ≤ TauCeti.heatKernel (ν * (τ - σ)) (u - w) *
              (C * TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
            mul_le_mul_of_nonneg_left (hφ_bdd σ hσ w)
              (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (u - w)).le
        _ = C * (TauCeti.heatKernel (ν * (τ - σ)) (u - w) *
              TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by ring
    · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hσ.1 hσ.2 u y]
  let μσ : Measure ℝ := volume.restrict (Set.Ioo s τ)
  let G₁ : E × ℝ → ℝ := fun p ↦ TauCeti.heatKernel (ν * (r - τ)) (z - p.1) * J p.2 p.1
  have hG₁_meas : Measurable G₁ :=
    (measurable_heatKernel_sub ν measurable_const measurable_const measurable_const measurable_fst
      ).fun_mul (hJ_meas.comp (measurable_snd.prodMk measurable_fst))
  have hG₁_int : Integrable G₁ (volume.prod μσ) := by
    rw [integrable_prod_iff' hG₁_meas.aestronglyMeasurable]
    have hmaj_u : Integrable fun u : E ↦
        C * (TauCeti.heatKernel (ν * (r - τ)) (z - u) *
          TauCeti.heatKernel (ν * (τ - s)) (u - y)) :=
      (integrable_heatKernel_mul_heatKernel hν hsτ hτr z y).const_mul C
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      refine hmaj_u.mono' (hG₁_meas.comp measurable_prodMk_right).aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hτr)) (z - u))]
      calc TauCeti.heatKernel (ν * (r - τ)) (z - u) * |J σ u|
          ≤ TauCeti.heatKernel (ν * (r - τ)) (z - u) *
              (C * TauCeti.heatKernel (ν * (τ - s)) (u - y)) :=
            mul_le_mul_of_nonneg_left (hJ_bdd σ hσ u)
              (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hτr)) (z - u)).le
        _ = C * (TauCeti.heatKernel (ν * (r - τ)) (z - u) *
              TauCeti.heatKernel (ν * (τ - s)) (u - y)) := by ring
    · refine (integrableOn_const_Ioo (C * TauCeti.heatKernel (ν * (r - s)) (z - y)) s τ).mono'
        (hG₁_meas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hG₁_u_int : Integrable (fun u : E ↦ G₁ (u, σ)) :=
        hmaj_u.mono' (hG₁_meas.comp measurable_prodMk_right).aestronglyMeasurable
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hτr)) (z - u))]
            calc TauCeti.heatKernel (ν * (r - τ)) (z - u) * |J σ u|
                ≤ TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                    (C * TauCeti.heatKernel (ν * (τ - s)) (u - y)) :=
                  mul_le_mul_of_nonneg_left (hJ_bdd σ hσ u)
                    (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hτr)) (z - u)).le
              _ = C * (TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                    TauCeti.heatKernel (ν * (τ - s)) (u - y)) := by ring)
      refine (integral_mono hG₁_u_int.norm hmaj_u (fun u ↦ ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hτr)) (z - u))]
        calc TauCeti.heatKernel (ν * (r - τ)) (z - u) * |J σ u|
            ≤ TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                (C * TauCeti.heatKernel (ν * (τ - s)) (u - y)) :=
              mul_le_mul_of_nonneg_left (hJ_bdd σ hσ u)
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hτr)) (z - u)).le
          _ = C * (TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                TauCeti.heatKernel (ν * (τ - s)) (u - y)) := by ring
      · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hsτ hτr z y]
  calc (∫ u : E, TauCeti.heatKernel (ν * (r - τ)) (z - u) * ∫ σ in Set.Ioo s τ, J σ u)
      = ∫ u : E, ∫ σ in Set.Ioo s τ, G₁ (u, σ) := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        change _ = ∫ σ : ℝ, TauCeti.heatKernel (ν * (r - τ)) (z - u) * J σ u ∂μσ
        rw [integral_const_mul]
    _ = ∫ σ in Set.Ioo s τ, ∫ u : E, G₁ (u, σ) := integral_integral_swap hG₁_int
    _ = ∫ σ in Set.Ioo s τ, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * φ σ w := by
        refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
        let G₂ : E × E → ℝ := fun uw ↦
          TauCeti.heatKernel (ν * (r - τ)) (z - uw.1) *
            (TauCeti.heatKernel (ν * (τ - σ)) (uw.1 - uw.2) * φ σ uw.2)
        have hG₂_meas : Measurable G₂ :=
          (measurable_heatKernel_sub ν measurable_const measurable_const measurable_const
            measurable_fst).fun_mul
            ((measurable_heatKernel_sub ν measurable_const measurable_const measurable_fst
              measurable_snd).fun_mul (hφ_meas.comp (measurable_const.prodMk measurable_snd)))
        have hG₂_int : Integrable G₂ (volume.prod volume) := by
          rw [integrable_prod_iff' hG₂_meas.aestronglyMeasurable]
          refine ⟨ae_of_all _ fun w ↦ ?_, ?_⟩
          · have h1 := (integrable_heatKernel_mul_heatKernel hν hσ.2 hτr z w).mul_const (φ σ w)
            exact h1.congr (ae_of_all _ fun u ↦ by simp only [G₂]; ring)
          · have hmaj_w : Integrable fun w : E ↦
                C * (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                  TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
              (integrable_heatKernel_mul_heatKernel hν hσ.1 (hσ.2.trans hτr) z y).const_mul C
            refine hmaj_w.mono'
              (hG₂_meas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
              (ae_of_all _ fun w ↦ ?_)
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            have heq_u : (fun u : E ↦ ‖G₂ (u, w)‖) = fun u : E ↦
                |φ σ w| * (TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                  TauCeti.heatKernel (ν * (τ - σ)) (u - w)) := by
              ext u
              rw [Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hτr)) (z - u)),
                abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (u - w))]
              ring
            rw [heq_u, integral_const_mul,
              integral_heatKernel_mul_heatKernel hν hσ.2 hτr z w]
            calc |φ σ w| * TauCeti.heatKernel (ν * (r - σ)) (z - w)
                ≤ (C * TauCeti.heatKernel (ν * (σ - s)) (w - y)) *
                    TauCeti.heatKernel (ν * (r - σ)) (z - w) :=
                  mul_le_mul_of_nonneg_right (hφ_bdd σ hσ w)
                    (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr (hσ.2.trans hτr))) (z - w)).le
              _ = C * (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                    TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by ring
        calc (∫ u : E, G₁ (u, σ))
            = ∫ u : E, ∫ w : E, G₂ (u, w) := by
              refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
              simp only [G₁, J, G₂, ← integral_const_mul]
          _ = ∫ w : E, ∫ u : E, G₂ (u, w) := integral_integral_swap hG₂_int
          _ = ∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w) * φ σ w := by
              refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
              have heq_u : (fun u : E ↦ G₂ (u, w)) = fun u : E ↦
                  (TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                    TauCeti.heatKernel (ν * (τ - σ)) (u - w)) * φ σ w := by
                ext u; simp only [G₂]; ring
              change (∫ u : E, (fun u' ↦ G₂ (u', w)) u) = _
              rw [heq_u, integral_mul_const, integral_heatKernel_mul_heatKernel hν hσ.2 hτr z w]

/-- Screened gauge-shift identity: shifting the potential by `-M` multiplies the damped heat
propagator by `exp(M * (t - s))`, equivalently
`Γ_a(t, x; s, y) = exp(-M * (t - s)) * Γ_{a - M}(t, x; s, y)` for `s < t`. -/
private theorem dampedHeatPropagator_eq_exp_mul_sub_const {d : ℕ} {ν M t s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (ha : Measurable (Function.uncurry a)) (hst : s < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dampedHeatPropagator ν a t x s y =
      Real.exp (-M * (t - s)) *
        dampedHeatPropagator ν (fun r z ↦ a r z - M) t x s y := by
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  let E := EuclideanSpace ℝ (Fin d)
  let b : ℝ → E → ℝ := fun r z ↦ a r z - M
  have hb_meas : Measurable (Function.uncurry b) := by
    change Measurable fun p : ℝ × E ↦ Function.uncurry a p - M
    exact ha.sub measurable_const
  have hb_bdd : ∀ r ∈ Set.Ioo s t, ∀ z : E, |b r z| ≤ 2 * M := by
    intro r hr z
    have h := abs_le.mp (haM r hr z)
    exact abs_le.mpr ⟨by simp only [b]; linarith, by simp only [b]; linarith⟩
  let W : ℝ → E → ℝ := fun r z ↦ dampedHeatPropagator ν b r z s y
  let Ψ : ℝ → E → ℝ := fun r z ↦ Real.exp (-M * (r - s)) * W r z
  have hW_meas : Measurable (Function.uncurry W) :=
    (measurable_dampedHeatPropagator hb_meas).comp
      (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const)))
  have hW_bdd : ∀ r ∈ Set.Ioc s t, ∀ z : E,
      |W r z| ≤ Real.exp (2 * M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y) := by
    intro r hr z
    refine (abs_dampedHeatPropagator_le hν hr.1
      (fun σ hσ w ↦ hb_bdd σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) z y).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 s) (by positivity)))
      (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (z - y)).le
  have hΨ_bdd : ∀ r ∈ Set.Ioc s t, ∀ z : E,
      |Ψ r z| ≤ Real.exp (2 * M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y) := by
    intro r hr z
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-M * (r - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
    calc Real.exp (-M * (r - s)) * |W r z|
        ≤ 1 * (Real.exp (2 * M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y)) :=
          mul_le_mul hexp_le (hW_bdd r hr z) (abs_nonneg _) zero_le_one
      _ = Real.exp (2 * M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y) := one_mul _
  have hW_duh : ∀ r ∈ Set.Ioc s t, ∀ z : E,
      W r z = TauCeti.heatKernel (ν * (r - s)) (z - y) +
        ∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * (M - a σ w) * W σ w := by
    intro r hr z
    have hsub := dampedHeatPropagator_duhamel_sub hν hb_meas hr.1
      (fun σ hσ w ↦ hb_bdd σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) z y
    have hneg : (∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * b σ w * W σ w) =
        -(∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * (M - a σ w) * W σ w) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun σ _ ↦ ?_
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      simp only [b, W]; ring
    linarith
  have hΨ_volterra : ∀ r ∈ Set.Ioc s t, ∀ z : E,
      TauCeti.heatKernel (ν * (r - s)) (z - y) - Ψ r z =
        ∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * Ψ σ w := by
    intro r hr z
    let φ : ℝ → E → ℝ := fun σ w ↦ (M - a σ w) * W σ w
    have hφ_meas : Measurable (Function.uncurry φ) :=
      (measurable_const.sub ha).fun_mul hW_meas
    set Cφ : ℝ := 2 * M * Real.exp (2 * M * (t - s))
    have hCφ : 0 ≤ Cφ := by positivity
    have hφ_bdd : ∀ σ ∈ Set.Ioo s r, ∀ w : E,
        |φ σ w| ≤ Cφ * TauCeti.heatKernel (ν * (σ - s)) (w - y) := by
      intro σ hσ w
      rw [abs_mul]
      have hb1 : |M - a σ w| ≤ 2 * M := by
        rw [abs_sub_comm]
        exact hb_bdd σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w
      calc |M - a σ w| * |W σ w|
          ≤ (2 * M) * (Real.exp (2 * M * (t - s)) *
              TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
            mul_le_mul hb1 (hW_bdd σ ⟨hσ.1, hσ.2.le.trans hr.2⟩ w) (abs_nonneg _) (by positivity)
        _ = Cφ * TauCeti.heatKernel (ν * (σ - s)) (w - y) := by simp only [Cφ]; ring
    let g : ℝ → ℝ := fun σ ↦ ∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w) * φ σ w
    have hg_meas : Measurable g := by
      have hm : Measurable fun p : ℝ × E ↦
          TauCeti.heatKernel (ν * (r - p.1)) (z - p.2) * Function.uncurry φ p :=
        (measurable_heatKernel_sub ν measurable_const measurable_fst measurable_const
          measurable_snd).fun_mul hφ_meas
      exact (hm.stronglyMeasurable.integral_prod_right').measurable
    set Bg : ℝ := Cφ * TauCeti.heatKernel (ν * (r - s)) (z - y)
    have hBg : 0 ≤ Bg :=
      mul_nonneg hCφ (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (z - y)).le
    have hg_bdd : ∀ σ ∈ Set.Ioo s r, |g σ| ≤ Bg := by
      intro σ hσ
      rw [← Real.norm_eq_abs]
      have hmaj_w := (integrable_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y).const_mul Cφ
      refine (norm_integral_le_of_norm_le hmaj_w (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w))]
        calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * |φ σ w|
            ≤ TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                (Cφ * TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
              mul_le_mul_of_nonneg_left (hφ_bdd σ hσ w)
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)).le
          _ = Cφ * (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by ring
      · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y]
    have hg_int : IntegrableOn g (Set.Ioo s r) := by
      refine (integrableOn_const_Ioo Bg s r).mono' hg_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      exact hg_bdd σ hσ
    have hslice : ∀ τ ∈ Set.Ioo s r,
        (∫ u : E, TauCeti.heatKernel (ν * (r - τ)) (z - u) * M * Ψ τ u) =
          (M * Real.exp (-M * (τ - s))) * TauCeti.heatKernel (ν * (r - s)) (z - y) +
            (M * Real.exp (-M * (τ - s))) * ∫ σ in Set.Ioo s τ, g σ := by
      intro τ hτ
      have h_eq_u : (fun u : E ↦ TauCeti.heatKernel (ν * (r - τ)) (z - u) * M * Ψ τ u) =
          fun u : E ↦ (M * Real.exp (-M * (τ - s))) *
            (TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                TauCeti.heatKernel (ν * (τ - s)) (u - y) +
              TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                ∫ σ in Set.Ioo s τ, ∫ w : E,
                  TauCeti.heatKernel (ν * (τ - σ)) (u - w) * φ σ w) := by
        ext u
        simp only [Ψ]
        rw [hW_duh τ ⟨hτ.1, hτ.2.le.trans hr.2⟩ u]
        have h_eq_int :
            (∫ σ in Set.Ioo s τ, ∫ w : E,
              TauCeti.heatKernel (ν * (τ - σ)) (u - w) * (M - a σ w) * W σ w) =
            ∫ σ in Set.Ioo s τ, ∫ w : E, TauCeti.heatKernel (ν * (τ - σ)) (u - w) * φ σ w := by
          refine setIntegral_congr_fun measurableSet_Ioo fun σ _ ↦
            integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only [φ]; ring
        rw [h_eq_int]
        ring
      have hint1 : Integrable fun u : E ↦
          TauCeti.heatKernel (ν * (r - τ)) (z - u) *
            TauCeti.heatKernel (ν * (τ - s)) (u - y) :=
        integrable_heatKernel_mul_heatKernel hν hτ.1 hτ.2 z y
      have hint2 : Integrable fun u : E ↦
          TauCeti.heatKernel (ν * (r - τ)) (z - u) *
            ∫ σ in Set.Ioo s τ, ∫ w : E,
              TauCeti.heatKernel (ν * (τ - σ)) (u - w) * φ σ w := by
        let Q := (E × ℝ) × E
        have h_in_m : Measurable fun p : Q ↦
            TauCeti.heatKernel (ν * (τ - p.1.2)) (p.1.1 - p.2) * φ p.1.2 p.2 :=
          (measurable_heatKernel_sub ν measurable_const (measurable_snd.comp measurable_fst)
            (measurable_fst.comp measurable_fst) measurable_snd).fun_mul
            (hφ_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have h_s_m : Measurable fun p : E × ℝ ↦
            (Set.Ioo s τ).indicator
              (fun σ ↦ ∫ w : E, TauCeti.heatKernel (ν * (τ - σ)) (p.1 - w) * φ σ w) p.2 := by
          have hset : MeasurableSet (Set.univ ×ˢ Set.Ioo s τ : Set (E × ℝ)) :=
            MeasurableSet.univ.prod measurableSet_Ioo
          have heq_ind : (fun p : E × ℝ ↦ (Set.Ioo s τ).indicator
                (fun σ ↦ ∫ w : E, TauCeti.heatKernel (ν * (τ - σ)) (p.1 - w) * φ σ w) p.2) =
              (Set.univ ×ˢ Set.Ioo s τ).indicator
                (fun p : E × ℝ ↦
                  ∫ w : E, TauCeti.heatKernel (ν * (τ - p.2)) (p.1 - w) * φ p.2 w) := by
            ext ⟨u, σ⟩
            by_cases hσ : σ ∈ Set.Ioo s τ <;> simp [hσ]
          rw [heq_ind]
          exact (h_in_m.stronglyMeasurable.integral_prod_right').measurable.indicator hset
        have hu_m : Measurable fun u : E ↦
            TauCeti.heatKernel (ν * (r - τ)) (z - u) *
              ∫ σ in Set.Ioo s τ, ∫ w : E,
                TauCeti.heatKernel (ν * (τ - σ)) (u - w) * φ σ w := by
          refine (measurable_heatKernel_sub ν measurable_const measurable_const measurable_const
            measurable_id).fun_mul ?_
          have h_int_u : (fun u : E ↦ ∫ σ in Set.Ioo s τ, ∫ w : E,
                TauCeti.heatKernel (ν * (τ - σ)) (u - w) * φ σ w) =
              fun u : E ↦ ∫ σ : ℝ,
                (Set.Ioo s τ).indicator
                  (fun σ' ↦ ∫ w : E, TauCeti.heatKernel (ν * (τ - σ')) (u - w) * φ σ' w) σ := by
            ext u
            exact (integral_indicator measurableSet_Ioo).symm
          rw [h_int_u]
          exact (h_s_m.stronglyMeasurable.integral_prod_right').measurable
        refine (hint1.const_mul (Cφ * (τ - s))).mono' hu_m.aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hτ.2)) (z - u))]
        have h_st_le : ‖∫ σ in Set.Ioo s τ, ∫ w : E,
              TauCeti.heatKernel (ν * (τ - σ)) (u - w) * φ σ w‖ ≤
            (τ - s) * (Cφ * TauCeti.heatKernel (ν * (τ - s)) (u - y)) := by
          refine (norm_integral_le_of_norm_le
            (integrableOn_const_Ioo (Cφ * TauCeti.heatKernel (ν * (τ - s)) (u - y)) s τ)
            ?_).trans_eq ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
            have hmaj_w := (integrable_heatKernel_mul_heatKernel hν hσ.1 hσ.2 u y).const_mul Cφ
            refine (norm_integral_le_of_norm_le hmaj_w (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
            · rw [Real.norm_eq_abs, abs_mul,
                abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (u - w))]
              calc TauCeti.heatKernel (ν * (τ - σ)) (u - w) * |φ σ w|
                  ≤ TauCeti.heatKernel (ν * (τ - σ)) (u - w) *
                      (Cφ * TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
                    mul_le_mul_of_nonneg_left
                      (hφ_bdd σ ⟨hσ.1, hσ.2.trans hτ.2⟩ w)
                      (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (u - w)).le
                _ = Cφ * (TauCeti.heatKernel (ν * (τ - σ)) (u - w) *
                      TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by ring
            · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hσ.1 hσ.2 u y]
          · simp [Real.volume_real_Ioo, le_of_lt hτ.1]
        calc TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                |∫ σ in Set.Ioo s τ, ∫ w : E,
                  TauCeti.heatKernel (ν * (τ - σ)) (u - w) * φ σ w|
            ≤ TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                ((τ - s) * (Cφ * TauCeti.heatKernel (ν * (τ - s)) (u - y))) :=
              mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using h_st_le)
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hτ.2)) (z - u)).le
          _ = Cφ * (τ - s) * (TauCeti.heatKernel (ν * (r - τ)) (z - u) *
                TauCeti.heatKernel (ν * (τ - s)) (u - y)) := by ring
      rw [h_eq_u, integral_const_mul, integral_add hint1 hint2,
        integral_heatKernel_mul_heatKernel hν hτ.1 hτ.2 z y,
        heatKernel_volterra_collapse hν hτ.1 hτ.2 hφ_meas
          (fun σ hσ w ↦ hφ_bdd σ ⟨hσ.1, hσ.2.trans hτ.2⟩ w) z, mul_add]
    have hk_cont : Continuous fun τ : ℝ ↦ M * Real.exp (-M * (τ - s)) := by fun_prop
    have hint_part1 : IntegrableOn
        (fun τ : ℝ ↦ (M * Real.exp (-M * (τ - s))) *
          TauCeti.heatKernel (ν * (r - s)) (z - y)) (Set.Ioo s r) :=
      continuous_integrableOn_Ioo (hk_cont.mul continuous_const) s r
    have hint_part2 : IntegrableOn
        (fun τ : ℝ ↦ (M * Real.exp (-M * (τ - s))) * ∫ σ in Set.Ioo s τ, g σ)
        (Set.Ioo s r) := by
      let Tset : Set (ℝ × ℝ) := {p | s < p.2} ∩ {p | p.2 < p.1}
      have hTset : MeasurableSet Tset :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      have h_ind_m : Measurable fun p : ℝ × ℝ ↦ Tset.indicator (fun q ↦ g q.2) p :=
        (hg_meas.comp measurable_snd).indicator hTset
      have h_int_m : Measurable fun τ : ℝ ↦ ∫ σ in Set.Ioo s τ, g σ := by
        have heq_t : (fun τ : ℝ ↦ ∫ σ in Set.Ioo s τ, g σ) =
            fun τ : ℝ ↦ ∫ σ : ℝ, Tset.indicator (fun q ↦ g q.2) (τ, σ) := by
          ext τ
          rw [← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
          by_cases hσ : σ ∈ Set.Ioo s τ
          · have hm : (τ, σ) ∈ Tset := hσ
            simp [hσ, hm]
          · have hm : (τ, σ) ∉ Tset := hσ
            simp [hσ, hm]
        rw [heq_t]
        exact (h_ind_m.stronglyMeasurable.integral_prod_right').measurable
      refine (integrableOn_const_Ioo (M * ((r - s) * Bg)) s r).mono'
        (hk_cont.measurable.fun_mul h_int_m).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hk_nn : 0 ≤ M * Real.exp (-M * (τ - s)) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
      have hexp1 : Real.exp (-M * (τ - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) (sub_pos.mpr hτ.1).le)
      have h_int_le : |∫ σ in Set.Ioo s τ, g σ| ≤ (r - s) * Bg := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le (integrableOn_const_Ioo Bg s τ) ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
          exact hg_bdd σ ⟨hσ.1, hσ.2.trans hτ.2⟩
        · rw [setIntegral_const, Real.volume_real_Ioo_of_le hτ.1.le, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_right hτ.2.le s) hBg
      calc M * Real.exp (-M * (τ - s)) * |∫ σ in Set.Ioo s τ, g σ|
          ≤ (M * 1) * ((r - s) * Bg) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hM) h_int_le
              (abs_nonneg _) (mul_nonneg hM zero_le_one)
        _ = M * ((r - s) * Bg) := by ring
    have hM_term : (∫ τ in Set.Ioo s r, ∫ u : E,
          TauCeti.heatKernel (ν * (r - τ)) (z - u) * M * Ψ τ u) =
        (1 - Real.exp (-M * (r - s))) * TauCeti.heatKernel (ν * (r - s)) (z - y) +
          ∫ σ in Set.Ioo s r, (Real.exp (-M * (σ - s)) - Real.exp (-M * (r - s))) * g σ := by
      rw [setIntegral_congr_fun measurableSet_Ioo hslice, integral_add hint_part1 hint_part2,
        integral_mul_const, integral_Ioo_mul_exp_neg M hr.1.le,
        integral_Ioo_Ioo_swap hr.1 hBg hk_cont hg_meas hg_bdd]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
      rw [integral_Ioo_right_mul_exp_neg M s hσ.2.le]
    have h_phi_Psi : (∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * (M - a σ w) * Ψ σ w) =
        ∫ σ in Set.Ioo s r, Real.exp (-M * (σ - s)) * g σ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun σ _ ↦ ?_
      simp only [g, φ, Ψ]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      ring
    have hint_a_u : ∀ σ ∈ Set.Ioo s r, Integrable fun w : E ↦
        TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * Ψ σ w := by
      intro σ hσ
      have h_m : Measurable fun w : E ↦
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * Ψ σ w := by
        have h1 : Measurable fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) :=
          measurable_heatKernel_sub ν measurable_const measurable_const measurable_const
            measurable_id
        have h2 : Measurable fun w : E ↦ a σ w := ha.comp (measurable_const.prodMk measurable_id)
        have h3 : Measurable fun w : E ↦ Ψ σ w :=
          measurable_const.fun_mul (hW_meas.comp (measurable_const.prodMk measurable_id))
        exact (h1.fun_mul h2).fun_mul h3
      refine ((integrable_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y).const_mul
        (M * Real.exp (2 * M * (t - s)))).mono' h_m.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
      have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
      have h1 : TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| ≤
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * M :=
        mul_le_mul_of_nonneg_left (haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) hKpos.le
      calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| * |Ψ σ w|
          ≤ (TauCeti.heatKernel (ν * (r - σ)) (z - w) * M) *
              (Real.exp (2 * M * (t - s)) * TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
            mul_le_mul h1 (hΨ_bdd σ ⟨hσ.1, hσ.2.le.trans hr.2⟩ w)
              (abs_nonneg _) (mul_nonneg hKpos.le hM)
        _ = M * Real.exp (2 * M * (t - s)) *
              (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by ring
    have hint_diff_u : ∀ σ ∈ Set.Ioo s r, Integrable fun w : E ↦
        TauCeti.heatKernel (ν * (r - σ)) (z - w) * (M - a σ w) * Ψ σ w := by
      intro σ hσ
      have heq_w : (fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) * (M - a σ w) * Ψ σ w) =
          fun w : E ↦ Real.exp (-M * (σ - s)) *
            (TauCeti.heatKernel (ν * (r - σ)) (z - w) * φ σ w) := by
        ext w; simp only [Ψ, φ]; ring
      rw [heq_w]
      refine Integrable.const_mul ?_ _
      have h_m : Measurable fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) * φ σ w :=
        (measurable_heatKernel_sub ν measurable_const measurable_const measurable_const
          measurable_id).fun_mul (hφ_meas.comp (measurable_const.prodMk measurable_id))
      refine ((integrable_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y).const_mul Cφ).mono'
        h_m.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w))]
      calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * |φ σ w|
          ≤ TauCeti.heatKernel (ν * (r - σ)) (z - w) *
              (Cφ * TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
            mul_le_mul_of_nonneg_left (hφ_bdd σ hσ w)
              (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)).le
        _ = Cφ * (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
              TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by ring
    have hM_eq_sum : (∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * M * Ψ σ w) =
        (∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * Ψ σ w) +
        (∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * (M - a σ w) * Ψ σ w) := by
      have hint_a_st : IntegrableOn
          (fun σ ↦ ∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * Ψ σ w)
          (Set.Ioo s r) := by
        have hm : Measurable fun p : ℝ × E ↦
            TauCeti.heatKernel (ν * (r - p.1)) (z - p.2) * a p.1 p.2 * Ψ p.1 p.2 :=
          ((measurable_heatKernel_sub ν measurable_const measurable_fst measurable_const
            measurable_snd).fun_mul ha).fun_mul
            ((by fun_prop : Measurable fun p : ℝ × E ↦ Real.exp (-M * (p.1 - s))).fun_mul hW_meas)
        refine (integrableOn_const_Ioo
          (M * Real.exp (2 * M * (t - s)) *
            TauCeti.heatKernel (ν * (r - s)) (z - y)) s r).mono'
          (hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        have hmaj_w := (integrable_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y).const_mul
          (M * Real.exp (2 * M * (t - s)))
        refine (norm_integral_le_of_norm_le hmaj_w (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
        · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
          have h1 : TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| ≤
              TauCeti.heatKernel (ν * (r - σ)) (z - w) * M :=
            mul_le_mul_of_nonneg_left (haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) hKpos.le
          calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| * |Ψ σ w|
              ≤ (TauCeti.heatKernel (ν * (r - σ)) (z - w) * M) *
                  (Real.exp (2 * M * (t - s)) * TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
                mul_le_mul h1 (hΨ_bdd σ ⟨hσ.1, hσ.2.le.trans hr.2⟩ w)
                  (abs_nonneg _) (mul_nonneg hKpos.le hM)
            _ = M * Real.exp (2 * M * (t - s)) *
                  (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                    TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by ring
        · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y]
      have hint_diff_st : IntegrableOn
          (fun σ ↦ ∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w) * (M - a σ w) * Ψ σ w)
          (Set.Ioo s r) := by
        refine hg_int.norm.mono' ?_ ?_
        · have hm : Measurable fun p : ℝ × E ↦
              TauCeti.heatKernel (ν * (r - p.1)) (z - p.2) * (M - a p.1 p.2) * Ψ p.1 p.2 :=
            ((measurable_heatKernel_sub ν measurable_const measurable_fst measurable_const
              measurable_snd).fun_mul (measurable_const.sub ha)).fun_mul
              ((by fun_prop : Measurable fun p : ℝ × E ↦ Real.exp (-M * (p.1 - s))).fun_mul hW_meas)
          exact (hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
          have heq_s : (∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w) * (M - a σ w) * Ψ σ w) =
              Real.exp (-M * (σ - s)) * g σ := by
            simp only [g, φ, Ψ, ← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
            ring
          rw [heq_s, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-M * (σ - s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hσ.1])
          exact (mul_le_of_le_one_left (abs_nonneg _) hexp1).trans_eq (Real.norm_eq_abs _).symm
      rw [← integral_add hint_a_st hint_diff_st]
      refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
      rw [← integral_add (hint_a_u σ hσ) (hint_diff_u σ hσ)]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      ring
    have hexp_sub_int :
        (∫ σ in Set.Ioo s r, (Real.exp (-M * (σ - s)) - Real.exp (-M * (r - s))) * g σ) =
          (∫ σ in Set.Ioo s r, Real.exp (-M * (σ - s)) * g σ) -
            Real.exp (-M * (r - s)) * ∫ σ in Set.Ioo s r, g σ := by
      have hi1 : IntegrableOn (fun σ ↦ Real.exp (-M * (σ - s)) * g σ) (Set.Ioo s r) := by
        refine hg_int.norm.mono'
          ((by fun_prop : Measurable fun σ : ℝ ↦ Real.exp (-M * (σ - s))).fun_mul
            hg_meas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hσ.1]))).trans_eq (Real.norm_eq_abs _).symm
      have hi2 : IntegrableOn (fun σ ↦ Real.exp (-M * (r - s)) * g σ) (Set.Ioo s r) :=
        hg_int.const_mul _
      have heq_fn : (fun σ ↦ (Real.exp (-M * (σ - s)) - Real.exp (-M * (r - s))) * g σ) =
          fun σ ↦ Real.exp (-M * (σ - s)) * g σ - Real.exp (-M * (r - s)) * g σ := by
        ext σ; ring
      rw [heq_fn, integral_sub hi1 hi2, integral_const_mul]
    have hΨ_expand : Ψ r z = Real.exp (-M * (r - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y) +
        Real.exp (-M * (r - s)) * ∫ σ in Set.Ioo s r, g σ := by
      simp only [Ψ, g, φ]
      rw [hW_duh r hr z, mul_add]
      congr 2
      refine setIntegral_congr_fun measurableSet_Ioo fun σ _ ↦
        integral_congr_ae (ae_of_all _ fun w ↦ by ring)
    linarith [hM_term, h_phi_Psi, hM_eq_sum, hexp_sub_int, hΨ_expand]
  let Φ : ℝ → E → ℝ := fun r z ↦ dampedHeatPropagator ν a r z s y - Ψ r z
  have hΦ_bdd : ∀ r ∈ Set.Ioc s t, ∀ z : E,
      |Φ r z| ≤ (Real.exp (M * (t - s)) + Real.exp (2 * M * (t - s))) *
        TauCeti.heatKernel (ν * (r - s)) (z - y) := by
    intro r hr z
    have hΓ_le : |dampedHeatPropagator ν a r z s y| ≤
        Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y) := by
      refine (abs_dampedHeatPropagator_le hν hr.1
        (fun σ hσ w ↦ haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) z y).trans ?_
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 s) hM))
        (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (z - y)).le
    calc |dampedHeatPropagator ν a r z s y - Ψ r z|
        ≤ |dampedHeatPropagator ν a r z s y| + |Ψ r z| := abs_sub _ _
      _ ≤ Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y) +
            Real.exp (2 * M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y) :=
          add_le_add hΓ_le (hΨ_bdd r hr z)
      _ = (Real.exp (M * (t - s)) + Real.exp (2 * M * (t - s))) *
            TauCeti.heatKernel (ν * (r - s)) (z - y) := by ring
  have hΦ_eq : ∀ r ∈ Set.Ioc s t, ∀ z : E,
      Φ r z = -∫ σ in Set.Ioo s r, ∫ w : E,
        TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * Φ σ w := by
    intro r hr z
    have hd1 := dampedHeatPropagator_duhamel_sub hν ha hr.1
      (fun σ hσ w ↦ haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) z y
    have hd2 := hΨ_volterra r hr z
    have hdiff_st :
        (∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * Φ σ w) =
        (∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w *
            dampedHeatPropagator ν a σ w s y) -
        (∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * Ψ σ w) := by
      have hi_st : ∀ (U : ℝ → E → ℝ) (CU : ℝ), 0 ≤ CU →
          Measurable (Function.uncurry U) →
          (∀ σ ∈ Set.Ioo s r, ∀ w : E,
            |U σ w| ≤ CU * TauCeti.heatKernel (ν * (σ - s)) (w - y)) →
          IntegrableOn
            (fun σ ↦ ∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * U σ w)
            (Set.Ioo s r) ∧
          ∀ σ ∈ Set.Ioo s r,
            Integrable fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * U σ w := by
        intro U CU hCU hU_m hU_b
        have hw_int : ∀ σ ∈ Set.Ioo s r,
            Integrable fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * U σ w := by
          intro σ hσ
          have hm_w : Measurable fun w : E ↦
              TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w * U σ w :=
            ((measurable_heatKernel_sub ν measurable_const measurable_const measurable_const
              measurable_id).fun_mul (ha.comp (measurable_const.prodMk measurable_id))).fun_mul
              (hU_m.comp (measurable_const.prodMk measurable_id))
          refine ((integrable_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y).const_mul (M * CU)).mono'
            hm_w.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
          have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
          have h1 : TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| ≤
              TauCeti.heatKernel (ν * (r - σ)) (z - w) * M :=
            mul_le_mul_of_nonneg_left (haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) hKpos.le
          calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| * |U σ w|
              ≤ (TauCeti.heatKernel (ν * (r - σ)) (z - w) * M) *
                  (CU * TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
                mul_le_mul h1 (hU_b σ hσ w) (abs_nonneg _) (mul_nonneg hKpos.le hM)
            _ = M * CU * (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                  TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by ring
        refine ⟨?_, hw_int⟩
        have hm_p : Measurable fun p : ℝ × E ↦
            TauCeti.heatKernel (ν * (r - p.1)) (z - p.2) * a p.1 p.2 * U p.1 p.2 :=
          ((measurable_heatKernel_sub ν measurable_const measurable_fst measurable_const
            measurable_snd).fun_mul ha).fun_mul hU_m
        refine (integrableOn_const_Ioo
          (M * CU * TauCeti.heatKernel (ν * (r - s)) (z - y)) s r).mono'
          (hm_p.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        have hmaj_w :=
          (integrable_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y).const_mul (M * CU)
        refine (norm_integral_le_of_norm_le hmaj_w (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
        · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
          have h1 : TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| ≤
              TauCeti.heatKernel (ν * (r - σ)) (z - w) * M :=
            mul_le_mul_of_nonneg_left (haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) hKpos.le
          calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| * |U σ w|
              ≤ (TauCeti.heatKernel (ν * (r - σ)) (z - w) * M) *
                  (CU * TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
                mul_le_mul h1 (hU_b σ hσ w) (abs_nonneg _) (mul_nonneg hKpos.le hM)
            _ = M * CU * (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                  TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by ring
        · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y]
      have hU₁ := hi_st (fun σ w ↦ dampedHeatPropagator ν a σ w s y)
        (Real.exp (M * (t - s))) (by positivity)
        ((measurable_dampedHeatPropagator ha).comp
          (measurable_fst.prodMk
            (measurable_snd.prodMk (measurable_const.prodMk measurable_const))))
        (fun σ hσ w ↦ (abs_dampedHeatPropagator_le hν hσ.1
          (fun τ hτ u ↦ haM τ ⟨hτ.1, hτ.2.trans (hσ.2.trans_le hr.2)⟩ u) w y).trans
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (sub_le_sub_right (hσ.2.le.trans hr.2) s) hM))
            (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.1)) (w - y)).le))
      have hU₂ := hi_st Ψ (Real.exp (2 * M * (t - s))) (by positivity)
        ((by fun_prop : Measurable fun p : ℝ × E ↦ Real.exp (-M * (p.1 - s))).fun_mul hW_meas)
        (fun σ hσ w ↦ hΨ_bdd σ ⟨hσ.1, hσ.2.le.trans hr.2⟩ w)
      rw [← integral_sub hU₁.1 hU₂.1]
      refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
      rw [← integral_sub (hU₁.2 σ hσ) (hU₂.2 σ hσ)]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      simp only [Φ]; ring
    simp only [Φ] at hdiff_st ⊢
    linarith [hd1, hd2, hdiff_st]
  have hzero := eq_zero_of_volterra_kernel_bound hν hst haM hΦ_bdd hΦ_eq x
  exact sub_eq_zero.mp hzero

private lemma propagatorTerm_nonneg_of_nonpos {d : ℕ} {ν t s : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (hb : ∀ r ∈ Set.Ioo s t, ∀ z, b r z ≤ 0)
    (k : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ propagatorTerm ν b k t x s y := by
  induction k generalizing t x with
  | zero =>
    rw [propagatorTerm_zero]
    split_ifs with hst
    · exact (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hst)) (x - y)).le
    · exact le_rfl
  | succ k ih =>
    rw [propagatorTerm_succ]
    split_ifs with hst
    · rw [← integral_neg]
      refine setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_
      rw [← integral_neg]
      refine integral_nonneg fun z ↦ ?_
      have hK := (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - z)).le
      have hbz : 0 ≤ -b r z := neg_nonneg.mpr (hb r hr z)
      have hih := ih (fun σ hσ w ↦ hb σ ⟨hσ.1, hσ.2.trans hr.2⟩ w) z
      have hprod : 0 ≤ TauCeti.heatKernel (ν * (t - r)) (x - z) * (-b r z) *
          propagatorTerm ν b k r z s y := mul_nonneg (mul_nonneg hK hbz) hih
      convert hprod using 1
      ring
    · exact le_rfl

/-- **Nonnegativity of the damped heat propagator**: if `a` is jointly measurable and satisfies
`0 ≤ a(r, z) ≤ M` on `(s, t) × ℝᵈ` with `0 < ν`, then
`0 ≤ dampedHeatPropagator ν a t x s y`. -/
theorem dampedHeatPropagator_nonneg {d : ℕ} {ν M t s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (ha : Measurable (Function.uncurry a))
    (ha_bounds : ∀ r ∈ Set.Ioo s t, ∀ z, 0 ≤ a r z ∧ a r z ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dampedHeatPropagator ν a t x s y := by
  by_cases hst : s < t
  · have haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M := fun r hr z ↦
      abs_le.mpr ⟨by linarith [(ha_bounds r hr z).1, (ha_bounds r hr z).2], (ha_bounds r hr z).2⟩
    rw [dampedHeatPropagator_eq_exp_mul_sub_const hν ha hst haM x y]
    refine mul_nonneg (Real.exp_pos _).le ?_
    rw [dampedHeatPropagator_def]
    exact tsum_nonneg fun k ↦ propagatorTerm_nonneg_of_nonpos hν
      (fun r hr z ↦ sub_nonpos.mpr (ha_bounds r hr z).2) k x y
  · simp [dampedHeatPropagator_eq_zero_of_le ν a (not_lt.mp hst)]

/-- **Free-heat domination**: if `a` is jointly measurable and satisfies `0 ≤ a(r, z) ≤ M` on
`(s, t) × ℝᵈ` with `0 < ν` and `s < t`, then
`dampedHeatPropagator ν a t x s y ≤ TauCeti.heatKernel (ν * (t - s)) (x - y)`. -/
theorem dampedHeatPropagator_le_heatKernel {d : ℕ} {ν M t s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (ha : Measurable (Function.uncurry a)) (hst : s < t)
    (ha_bounds : ∀ r ∈ Set.Ioo s t, ∀ z, 0 ≤ a r z ∧ a r z ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dampedHeatPropagator ν a t x s y ≤ TauCeti.heatKernel (ν * (t - s)) (x - y) := by
  have haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M := fun r hr z ↦
    abs_le.mpr ⟨by linarith [(ha_bounds r hr z).1, (ha_bounds r hr z).2], (ha_bounds r hr z).2⟩
  have hduh := dampedHeatPropagator_duhamel_sub hν ha hst haM x y
  have hrhs_nonneg : 0 ≤ ∫ r in Set.Ioo s t, ∫ z,
      TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z *
        dampedHeatPropagator ν a r z s y := by
    refine setIntegral_nonneg measurableSet_Ioo fun r hr ↦ integral_nonneg fun z ↦ ?_
    have hK := (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - z)).le
    have ha_nn := (ha_bounds r hr z).1
    have hΓ_nn := dampedHeatPropagator_nonneg hν ha
      (fun σ hσ w ↦ ha_bounds σ ⟨hσ.1, hσ.2.trans hr.2⟩ w) z y
    positivity
  linarith

/-- **Quadratic Duhamel lower bound** (`\eqref{eq:Gamma-Duhamel}`): for `0 < ν`, `s < t`, and
`0 ≤ a(r, z) ≤ M` on `(s, t) × ℝᵈ`,
`∫_{Ioo s t} ∫ Γ(t, x; r, z) a(r, z) Γ(r, z; s, y) dz dr ≤ G_ν(t - s, x - y) - Γ(t, x; s, y)`. -/
theorem dampedHeatPropagator_duhamel_sub_ge {d : ℕ} {ν M t s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (ha : Measurable (Function.uncurry a)) (hst : s < t)
    (ha_bounds : ∀ r ∈ Set.Ioo s t, ∀ z, 0 ≤ a r z ∧ a r z ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ r in Set.Ioo s t, ∫ z,
        dampedHeatPropagator ν a t x r z * a r z * dampedHeatPropagator ν a r z s y) ≤
      TauCeti.heatKernel (ν * (t - s)) (x - y) - dampedHeatPropagator ν a t x s y := by
  let E := EuclideanSpace ℝ (Fin d)
  have haM : ∀ r ∈ Set.Ioo s t, ∀ z : E, |a r z| ≤ M := fun r hr z ↦
    abs_le.mpr ⟨by linarith [(ha_bounds r hr z).1, (ha_bounds r hr z).2], (ha_bounds r hr z).2⟩
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  rw [dampedHeatPropagator_duhamel_sub hν ha hst haM x y]
  have hmaj_z : ∀ r ∈ Set.Ioo s t, Integrable fun z : E ↦
      M * (TauCeti.heatKernel (ν * (t - r)) (x - z) *
        TauCeti.heatKernel (ν * (r - s)) (z - y)) :=
    fun r hr ↦ (integrable_heatKernel_mul_heatKernel hν hr.1 hr.2 x y).const_mul M
  have hf_meas : Measurable fun p : ℝ × E ↦
      dampedHeatPropagator ν a t x p.1 p.2 * a p.1 p.2 *
        dampedHeatPropagator ν a p.1 p.2 s y :=
    (((measurable_dampedHeatPropagator ha).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
      ).fun_mul ha).fun_mul
      ((measurable_dampedHeatPropagator ha).comp
        (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))))
  have hg_meas : Measurable fun p : ℝ × E ↦
      TauCeti.heatKernel (ν * (t - p.1)) (x - p.2) * a p.1 p.2 *
        dampedHeatPropagator ν a p.1 p.2 s y :=
    ((measurable_heatKernel_sub ν measurable_const measurable_fst measurable_const
      measurable_snd).fun_mul ha).fun_mul
      ((measurable_dampedHeatPropagator ha).comp
        (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))))
  have hpt : ∀ r ∈ Set.Ioo s t, ∀ z : E,
      0 ≤ dampedHeatPropagator ν a t x r z * a r z * dampedHeatPropagator ν a r z s y ∧
      dampedHeatPropagator ν a t x r z * a r z * dampedHeatPropagator ν a r z s y ≤
        TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z * dampedHeatPropagator ν a r z s y ∧
      TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z * dampedHeatPropagator ν a r z s y ≤
        M * (TauCeti.heatKernel (ν * (t - r)) (x - z) *
          TauCeti.heatKernel (ν * (r - s)) (z - y)) := by
    intro r hr z
    have hΓ1_nn := dampedHeatPropagator_nonneg hν ha
      (fun σ hσ w ↦ ha_bounds σ ⟨hr.1.trans hσ.1, hσ.2⟩ w) x z
    have hΓ1_le := dampedHeatPropagator_le_heatKernel hν ha hr.2
      (fun σ hσ w ↦ ha_bounds σ ⟨hr.1.trans hσ.1, hσ.2⟩ w) x z
    have hΓ2_nn := dampedHeatPropagator_nonneg hν ha
      (fun σ hσ w ↦ ha_bounds σ ⟨hσ.1, hσ.2.trans hr.2⟩ w) z y
    have hΓ2_le := dampedHeatPropagator_le_heatKernel hν ha hr.1
      (fun σ hσ w ↦ ha_bounds σ ⟨hσ.1, hσ.2.trans hr.2⟩ w) z y
    have ha_nn := (ha_bounds r hr z).1
    have ha_le := (ha_bounds r hr z).2
    have hK1_nn := (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - z)).le
    refine ⟨by positivity, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΓ1_le ha_nn) hΓ2_nn
    · calc TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z *
              dampedHeatPropagator ν a r z s y
          ≤ (TauCeti.heatKernel (ν * (t - r)) (x - z) * M) *
              TauCeti.heatKernel (ν * (r - s)) (z - y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_le hK1_nn) hΓ2_le hΓ2_nn
              (mul_nonneg hK1_nn hM)
        _ = M * (TauCeti.heatKernel (ν * (t - r)) (x - z) *
              TauCeti.heatKernel (ν * (r - s)) (z - y)) := by ring
  have hf_int_z : ∀ r ∈ Set.Ioo s t, Integrable fun z : E ↦
      dampedHeatPropagator ν a t x r z * a r z * dampedHeatPropagator ν a r z s y := by
    intro r hr
    refine (hmaj_z r hr).mono' (hf_meas.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hpt r hr z).1]
    exact (hpt r hr z).2.1.trans (hpt r hr z).2.2
  have hg_int_z : ∀ r ∈ Set.Ioo s t, Integrable fun z : E ↦
      TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z * dampedHeatPropagator ν a r z s y := by
    intro r hr
    refine (hmaj_z r hr).mono' (hg_meas.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg ((hpt r hr z).1.trans (hpt r hr z).2.1)]
    exact (hpt r hr z).2.2
  have hf_int_r : IntegrableOn
      (fun r ↦ ∫ z : E,
        dampedHeatPropagator ν a t x r z * a r z * dampedHeatPropagator ν a r z s y)
      (Set.Ioo s t) := by
    refine (integrableOn_const_Ioo (M * TauCeti.heatKernel (ν * (t - s)) (x - y)) s t).mono'
      (hf_meas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ (hpt r hr z).1)]
    refine (integral_mono (hf_int_z r hr) (hmaj_z r hr)
      fun z ↦ (hpt r hr z).2.1.trans (hpt r hr z).2.2).trans_eq ?_
    rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hr.1 hr.2 x y]
  have hg_int_r : IntegrableOn
      (fun r ↦ ∫ z : E,
        TauCeti.heatKernel (ν * (t - r)) (x - z) * a r z * dampedHeatPropagator ν a r z s y)
      (Set.Ioo s t) := by
    refine (integrableOn_const_Ioo (M * TauCeti.heatKernel (ν * (t - s)) (x - y)) s t).mono'
      (hg_meas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ (hpt r hr z).1.trans (hpt r hr z).2.1)]
    refine (integral_mono (hg_int_z r hr) (hmaj_z r hr)
      fun z ↦ (hpt r hr z).2.2).trans_eq ?_
    rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hr.1 hr.2 x y]
  exact setIntegral_mono_on hf_int_r hg_int_r measurableSet_Ioo fun r hr ↦
    integral_mono (hf_int_z r hr) (hg_int_z r hr) fun z ↦ (hpt r hr z).2.1

end NonnegativityAndDomination

end PaperLib.ParabolicBMO
