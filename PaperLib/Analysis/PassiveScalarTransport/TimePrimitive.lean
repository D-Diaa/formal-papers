module

public import PaperLib.Analysis.PassiveScalarTransport.Basic
public import PaperLib.Analysis.PassiveScalarTransport.Mollifier

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# One-Dimensional Time-Primitive Chain Rule and Mollified Weak Energy Time Primitives

Chain rules for $C^1$ functions composed with $L^1(0, T)$ primitives, constant-shift invariance of
weak energy advection-diffusion solutions, and almost-everywhere identification of spatially
mollified weak energy solutions with absolutely continuous time primitives on
`UnitAddTorus (Fin d)`.

## Main declarations

- `UnitAddTorus.comp_time_primitive_eq_add_integral`, `UnitAddTorus.comp_primitive_eq_add_integral`:
  chain rules for $C^1$ functions composed with $Y(s) = y_0 + \int_0^s f(r) \, dr$.
- `UnitAddTorus.IsAdmissibleSingularVelocity.ae_smooth_and_divergenceFree`,
  `UnitAddTorus.memLp_dotGrad_spacetime`,
  `UnitAddTorus.IsWeakEnergyAdvectionDiffusionSolution.sub_const`: almost-everywhere smoothness and
  incompressibility of admissible singular velocities, spacetime $L^2$ membership of
  $u \cdot \nabla \theta$, and constant-shift invariance of weak energy solutions.
- `UnitAddTorus.mollifiedTimeRate`, `UnitAddTorus.mollifiedTimePrimitive`,
  `UnitAddTorus.ae_periodicMollify_eq_mollifiedTimePrimitive`: mollified time rate, time primitive,
  and a.e. spatial equality `periodicMollify δ (θ t) x = mollifiedTimePrimitive δ κ u θ₀ θ t x`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction

namespace UnitAddTorus

variable {d : ℕ}

private lemma integrable_of_continuous_tp {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_mul_of_continuous {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Continuous g) : Integrable (fun y ↦ f y * g y) volume := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact hf.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall fun y ↦ hM y (Set.mem_univ y))

private lemma integral_add3 {f₁ f₂ f₃ : UnitAddTorus (Fin d) → ℝ}
    (h₁ : Integrable f₁ volume) (h₂ : Integrable f₂ volume) (h₃ : Integrable f₃ volume) :
    (∫ x, (f₁ x + f₂ x + f₃ x)) = (∫ x, f₁ x) + (∫ x, f₂ x) + ∫ x, f₃ x := by
  rw [integral_add (f := fun x ↦ f₁ x + f₂ x) (g := f₃) (h₁.add h₂) h₃, integral_add h₁ h₂]

private lemma intervalIntegral_congr_ae_Ioc {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), f₁ t = f₂ t) :
    (∫ t in a..b, f₁ t) = ∫ t in a..b, f₂ t :=
  intervalIntegral.integral_congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mp (by rwa [Set.uIoc_of_le hab]))

private lemma norm_integral_mul_le_of_bound {f g : UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (hf : Integrable f volume) (hg : Continuous g) (hC : ∀ y, ‖g y‖ ≤ C) :
    ‖∫ y : UnitAddTorus (Fin d), f y * g y‖ ≤ max C 0 * ∫ y : UnitAddTorus (Fin d), ‖f y‖ := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_mul_of_continuous hf hg).norm (hf.norm.const_mul (max C 0)) fun y ↦ ?_).trans
    (le_of_eq (integral_const_mul _ _)))
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC y).trans (le_max_left C 0)) (norm_nonneg _)

private lemma integrable_spacetime_of_continuous {T : ℝ} {G : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hG : Continuous G) : Integrable G ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
  have hμI : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Set.Icc 0 T ×ˢ Set.univ) hG.continuousOn
  refine (integrable_const C).mono' hG.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp using hC p ⟨⟨le_of_lt hp.1, hp.2⟩, Set.mem_univ p.2⟩

private lemma isSmoothTorus_periodicMollifier_sub (δ : ℝ) (x : UnitAddTorus (Fin d)) :
    IsSmoothTorus (⊤ : ℕ∞) (fun z ↦ periodicMollifier δ (x - z)) := by
  obtain ⟨x₀, rfl⟩ := surjective_mk x
  rw [isSmoothTorus_iff, show (fun z ↦ periodicMollifier δ (mk x₀ - z)) ∘ mk =
      fun z : Fin d → ℝ ↦ (periodicMollifier δ ∘ mk) (x₀ - z) from funext fun z ↦ by simp [mk_sub]]
  exact (isSmoothTorus_iff.mp (isSmoothTorus_periodicMollifier δ)).comp
    (contDiff_const.sub contDiff_id)

/-! ### One-dimensional $L^1$-primitive chain rule -/

private lemma deriv_partials_eq_fderiv {Ψ : ℝ → ℝ → ℝ} (hΨ : ContDiff ℝ 1 (Function.uncurry Ψ))
    (s y : ℝ) : deriv (fun r ↦ Ψ r y) s = fderiv ℝ (Function.uncurry Ψ) (s, y) (1, 0) ∧
      deriv (Ψ s) y = fderiv ℝ (Function.uncurry Ψ) (s, y) (0, 1) := by
  have hd := (hΨ.differentiable one_ne_zero (s, y)).hasFDerivAt
  have hp1 : HasDerivAt (fun r ↦ (r, y)) (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  have hp2 : HasDerivAt (fun z ↦ (s, z)) (0, 1) y := (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
  exact ⟨by simpa [Function.comp_def] using (hd.comp_hasDerivAt s hp1).deriv,
    by simpa [Function.comp_def] using (hd.comp_hasDerivAt y hp2).deriv⟩

private lemma hasDerivAt_uncurry_comp {Ψ : ℝ → ℝ → ℝ} (hΨ : ContDiff ℝ 1 (Function.uncurry Ψ))
    {Z : ℝ → ℝ} {s z' : ℝ} (hZ : HasDerivAt Z z' s) :
    HasDerivAt (fun r ↦ Ψ r (Z r)) (deriv (fun r ↦ Ψ r (Z s)) s + deriv (Ψ s) (Z s) * z') s := by
  let L := fderiv ℝ (Function.uncurry Ψ) (s, Z s)
  have hL : L (1, z') = L (1, 0) + z' • L (0, 1) := by
    rw [← L.map_smul, ← L.map_add]; congr 1; ext <;> simp
  rw [(deriv_partials_eq_fderiv hΨ s (Z s)).1, (deriv_partials_eq_fderiv hΨ s (Z s)).2]
  simpa [L, Function.comp_def, hL, smul_eq_mul, mul_comm z'] using
    (hΨ.differentiable one_ne_zero (s, Z s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk hZ)

private lemma cont_partials_of_contDiff {Ψ : ℝ → ℝ → ℝ} (hΨ : ContDiff ℝ 1 (Function.uncurry Ψ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun r ↦ Ψ r p.2) p.1) ∧
      Continuous (fun p : ℝ × ℝ ↦ deriv (Ψ p.1) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun r ↦ Ψ r p.2) p.1) = _ from
      funext fun p ↦ (deriv_partials_eq_fderiv hΨ p.1 p.2).1,
    show (fun p : ℝ × ℝ ↦ deriv (Ψ p.1) p.2) = _ from
      funext fun p ↦ (deriv_partials_eq_fderiv hΨ p.1 p.2).2]
  exact ⟨(hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const,
    (hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const⟩

private lemma exists_bcf_l1_approx {T : ℝ} {f : ℝ → ℝ}
    (hf_Ioc : Integrable f (volume.restrict (Set.Ioc 0 T))) :
    ∃ g : ℕ → ℝ →ᵇ ℝ, ∀ n : ℕ, Integrable (g n) (volume.restrict (Set.Ioc 0 T)) ∧
      (∫ s, |g n s - f s| ∂volume.restrict (Set.Ioc 0 T)) ≤ ((n : ℝ) + 1)⁻¹ := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hμI : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hf_lp : MemLp f 1 μI := memLp_one_iff_integrable.mpr hf_Ioc
  have hdense := Metric.denseRange_iff.mp
    (BoundedContinuousFunction.toLp_denseRange ℝ μI ℝ (p := 1) ENNReal.one_ne_top)
  choose g hg_dist using fun n : ℕ ↦ hdense (hf_lp.toLp f) (((n : ℝ) + 1)⁻¹) (by positivity)
  refine ⟨g, fun n ↦ ?_⟩
  have hg_int : Integrable (g n) μI := Integrable.of_bound (g n).continuous.aestronglyMeasurable
    ‖g n‖ (Eventually.of_forall (g n).norm_coe_le_norm)
  refine ⟨hg_int, ?_⟩
  have hnorm : ‖hf_lp.toLp f - BoundedContinuousFunction.toLp 1 μI ℝ (g n)‖ < ((n : ℝ) + 1)⁻¹ := by
    simpa only [dist_eq_norm] using hg_dist n
  have hae : ((hf_lp.toLp f - BoundedContinuousFunction.toLp 1 μI ℝ (g n) : Lp ℝ 1 μI) :
      ℝ → ℝ) =ᵐ[μI] fun s ↦ f s - g n s := by
    filter_upwards [Lp.coeFn_sub (hf_lp.toLp f) (BoundedContinuousFunction.toLp 1 μI ℝ (g n)),
      hf_lp.coeFn_toLp, BoundedContinuousFunction.coeFn_toLp 1 μI ℝ (g n)] with s hs hfs hgs
    rw [hs, Pi.sub_apply, hfs, hgs]
  have hfg_int : Integrable (fun s ↦ f s - g n s) μI := hf_Ioc.sub hg_int
  have heq_norm : ‖hf_lp.toLp f - BoundedContinuousFunction.toLp 1 μI ℝ (g n)‖ =
      ∫ s, |g n s - f s| ∂μI := by
    rw [Lp.norm_def, eLpNorm_congr_ae hae, MemLp.eLpNorm_eq_integral_rpow_norm one_ne_zero
      ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hfg_int)]
    simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [Real.norm_eq_abs, abs_sub_comm])
  exact (le_of_eq heq_norm.symm).trans hnorm.le

private lemma tendsto_chain_rule_bcf {T : ℝ} (hT : 0 ≤ T) {Ψ : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ 1 (Function.uncurry Ψ)) (y₀ : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) {g : ℕ → ℝ →ᵇ ℝ}
    (hg : ∀ n : ℕ, Integrable (g n) (volume.restrict (Set.Ioc 0 T)) ∧
      (∫ s, |g n s - f s| ∂volume.restrict (Set.Ioc 0 T)) ≤ ((n : ℝ) + 1)⁻¹) :
    let Y : ℝ → ℝ := fun s ↦ y₀ + ∫ r in (0 : ℝ)..s, f r
    let Z : ℕ → ℝ → ℝ := fun n s ↦ y₀ + ∫ r in (0 : ℝ)..s, g n r
    Tendsto (fun n ↦ Ψ t (Z n t)) atTop (nhds (Ψ t (Y t))) ∧
      Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t,
          (deriv (fun r ↦ Ψ r (Z n s)) s + deriv (Ψ s) (Z n s) * g n s))
        atTop (nhds (∫ s in (0 : ℝ)..t,
          (deriv (fun r ↦ Ψ r (Y s)) s + deriv (Ψ s) (Y s) * f s))) := by
  intro Y Z
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let μt : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hf_Ioc : Integrable f μI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hf
  have hμt_le : μt ≤ μI := Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl
  have hf_μt : Integrable f μt := hf_Ioc.mono_measure hμt_le
  have hf_0t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hf_μt
  obtain ⟨hp1_cont, hp2_cont⟩ := cont_partials_of_contDiff hΨ
  have hZn_cont : ∀ n : ℕ, Continuous (Z n) := fun n ↦
    continuous_const.add (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ (g n).continuous.intervalIntegrable a b) 0)
  have hgf_sub : ∀ {s : ℝ}, s ≤ T → ∀ n : ℕ,
      (∫ r in Set.Ioc 0 s, ‖g n r - f r‖) ≤ ((n : ℝ) + 1)⁻¹ := fun {s} hsT n ↦
    (setIntegral_mono_set ((hg n).1.sub hf_Ioc).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right hsT))).trans
      ((le_of_eq (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))).trans
        (hg n).2)
  have hZY_le : ∀ (n : ℕ) {s : ℝ}, s ∈ Set.Icc 0 T → |Z n s - Y s| ≤ ((n : ℝ) + 1)⁻¹ := by
    intro n s hs
    have hfs := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
      (hf_Ioc.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs.2) le_rfl))
    have hgi := (g n).continuous.intervalIntegrable (μ := volume) 0 s
    rw [show Z n s - Y s = ∫ r in (0 : ℝ)..s, (g n r - f r) by
        dsimp [Z, Y]; rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hgi hfs],
      intervalIntegral.integral_of_le hs.1, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (hgf_sub hs.2 n)
  have hZY_tendsto : ∀ {s : ℝ}, s ∈ Set.Icc 0 T →
      Tendsto (fun n ↦ (s, Z n s)) atTop (nhds (s, Y s)) := fun {s} hs ↦ by
    refine tendsto_const_nhds.prodMk_nhds (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [Real.dist_eq]; refine (hZY_le n hs).trans_lt ((inv_lt_comm₀ (by positivity) hε).mpr ?_)
    exact hN.trans_le (by exact_mod_cast (Nat.le_add_right N 1).trans (Nat.add_le_add_right hn 1))
  refine ⟨(hΨ.continuous.tendsto (t, Y t)).comp (hZY_tendsto ht), ?_⟩
  let B : ℝ := |y₀| + (∫ r, ‖f r‖ ∂μI) + 1
  have hB_def : B = |y₀| + (∫ r, ‖f r‖ ∂μI) + 1 := rfl
  let K : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (-B) B
  have hZ_mem : ∀ (n : ℕ) {s : ℝ}, s ∈ Set.Icc 0 T → (s, Z n s) ∈ K := fun n {s} hs ↦ by
    have h1 : |Y s| ≤ |y₀| + ∫ r, ‖f r‖ ∂μI := by
      rw [show |Y s| = |y₀ + ∫ r in Set.Ioc 0 s, f r| by
        dsimp [Y]; rw [intervalIntegral.integral_of_le hs.1]]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_); rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hf_Ioc.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right hs.2)))
    have h2 : |Z n s - Y s| ≤ 1 := (hZY_le n hs).trans (inv_le_one_of_one_le₀ (by linarith))
    have htri := abs_add_le (Z n s - Y s) (Y s); rw [sub_add_cancel] at htri
    exact ⟨hs, abs_le.mp (by linarith [hB_def])⟩
  obtain ⟨M1, hM1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := K) hp1_cont.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := K) hp2_cont.continuousOn
  have hlim_A : Tendsto (fun n ↦ ∫ s, (deriv (fun r ↦ Ψ r (Z n s)) s +
        deriv (Ψ s) (Z n s) * f s) ∂μt)
      atTop (nhds (∫ s, (deriv (fun r ↦ Ψ r (Y s)) s + deriv (Ψ s) (Y s) * f s) ∂μt)) := by
    refine tendsto_integral_of_dominated_convergence (fun s ↦ max M1 0 + max M2 0 * ‖f s‖)
      (fun n ↦ (hp1_cont.comp (continuous_id.prodMk (hZn_cont n))).aestronglyMeasurable.add
        ((hp2_cont.comp (continuous_id.prodMk (hZn_cont n))).aestronglyMeasurable.mul
          hf_μt.aestronglyMeasurable))
      ((integrableOn_const measure_Ioc_lt_top.ne).add (hf_μt.norm.const_mul (max M2 0)))
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
      refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      exact add_le_add ((hM1 _ (hZ_mem n hsT)).trans (le_max_left _ _))
        (mul_le_mul_of_nonneg_right
          ((hM2 _ (hZ_mem n hsT)).trans (le_max_left _ _)) (norm_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨le_of_lt hs.1, hs.2.trans ht.2⟩
      exact ((hp1_cont.tendsto _).comp (hZY_tendsto hsT)).add
        (((hp2_cont.tendsto _).comp (hZY_tendsto hsT)).mul tendsto_const_nhds)
  have hlim_B : Tendsto (fun n ↦ ∫ s, deriv (Ψ s) (Z n s) * (g n s - f s) ∂μt) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hup : Tendsto (fun n : ℕ ↦ max M2 0 * ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := max M2 0)).mul
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hup
    have hgf_μt : Integrable (fun s ↦ g n s - f s) μt := ((hg n).1.sub hf_Ioc).mono_measure hμt_le
    have hb_ae : ∀ᵐ s ∂μt, ‖deriv (Ψ s) (Z n s)‖ ≤ max M2 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hM2 _ (hZ_mem n ⟨le_of_lt hs.1, hs.2.trans ht.2⟩)).trans (le_max_left _ _)
    have hprod_int :=
      hgf_μt.bdd_mul (hp2_cont.comp (continuous_id.prodMk (hZn_cont n))).aestronglyMeasurable hb_ae
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hprod_int.norm
      (hgf_μt.norm.const_mul (max M2 0)) (hb_ae.mono fun _ hs ↦ ?_)).trans ?_)
    · dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hgf_sub ht.2 n) (le_max_right M2 0)
  simp_rw [intervalIntegral.integral_of_le ht.1]
  simpa only [add_zero] using (hlim_A.add hlim_B).congr' (Eventually.of_forall fun n ↦ by
    have hA_int : Integrable
        (fun s ↦ deriv (fun r ↦ Ψ r (Z n s)) s + deriv (Ψ s) (Z n s) * f s) μt :=
      ((hp1_cont.comp (continuous_id.prodMk (hZn_cont n))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).add ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          (hf_0t.continuousOn_mul (hp2_cont.comp (continuous_id.prodMk (hZn_cont n))).continuousOn))
    have hB_int : Integrable (fun s ↦ deriv (Ψ s) (Z n s) * (g n s - f s)) μt :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        ((((g n).continuous.intervalIntegrable 0 t).sub hf_0t).continuousOn_mul
          (hp2_cont.comp (continuous_id.prodMk (hZn_cont n))).continuousOn)
    rw [← integral_add hA_int hB_int]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring))

/-- One-dimensional chain rule for time-dependent $C^1$ functions composed with an $L^1(0, T)$
primitive $Y(s) = y_0 + \int_0^s f(r)\,dr$. -/
theorem comp_time_primitive_eq_add_integral {T : ℝ} (hT : 0 ≤ T) {Ψ : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ 1 (Function.uncurry Ψ)) (y₀ : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let Y : ℝ → ℝ := fun s ↦ y₀ + ∫ r in (0 : ℝ)..s, f r
    IntervalIntegrable (fun s ↦ deriv (fun r ↦ Ψ r (Y s)) s + deriv (Ψ s) (Y s) * f s)
      volume 0 t ∧
      Ψ t (Y t) = Ψ 0 y₀ +
        ∫ s in (0 : ℝ)..t, (deriv (fun r ↦ Ψ r (Y s)) s + deriv (Ψ s) (Y s) * f s) := by
  intro Y
  have hf_Ioc : Integrable f (volume.restrict (Set.Ioc 0 T)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hf
  have hY_0t : ContinuousOn Y (Set.uIcc 0 t) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hf
      (by rw [Set.uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
    rw [Set.uIcc_of_le hT] at hprim; rw [Set.uIcc_of_le ht.1]
    exact (continuousOn_const.add hprim).mono (Set.Icc_subset_Icc_right ht.2)
  obtain ⟨hp1_cont, hp2_cont⟩ := cont_partials_of_contDiff hΨ
  have hf_0t : IntervalIntegrable f volume 0 t := hf.mono_set
    (by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2)
  refine ⟨(hp1_cont.comp_continuousOn (continuousOn_id.prodMk hY_0t)).intervalIntegrable.add
    (hf_0t.continuousOn_mul (hp2_cont.comp_continuousOn (continuousOn_id.prodMk hY_0t))), ?_⟩
  obtain ⟨g, hg⟩ := exists_bcf_l1_approx hf_Ioc
  let Z : ℕ → ℝ → ℝ := fun n s ↦ y₀ + ∫ r in (0 : ℝ)..s, g n r
  have hZ_id : ∀ n : ℕ, Ψ t (Z n t) = Ψ 0 y₀ +
      ∫ s in (0 : ℝ)..t, (deriv (fun r ↦ Ψ r (Z n s)) s + deriv (Ψ s) (Z n s) * g n s) := by
    intro n
    have hZn_cont : Continuous (Z n) := continuous_const.add (intervalIntegral.continuous_primitive
      (μ := volume) (fun a b ↦ (g n).continuous.intervalIntegrable a b) 0)
    have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun r ↦ Ψ r (Z n r))
        (deriv (fun r ↦ Ψ r (Z n s)) s + deriv (Ψ s) (Z n s) * g n s) s := fun s _ ↦
      hasDerivAt_uncurry_comp hΨ (by simpa [Z] using (intervalIntegral.integral_hasDerivAt_right
        ((g n).continuous.intervalIntegrable (μ := volume) 0 s)
        ((g n).continuous.stronglyMeasurableAtFilter volume (nhds s))
        (g n).continuous.continuousAt).const_add y₀)
    have hint_n := ((hp1_cont.comp (continuous_id.prodMk hZn_cont)).add
      ((hp2_cont.comp (continuous_id.prodMk hZn_cont)).mul
        (g n).continuous)).intervalIntegrable (μ := volume) 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_n
    have hZ0 : Z n 0 = y₀ := by simp [Z]
    linarith [hZ0 ▸ hftc]
  obtain ⟨hZt_lim, hint_lim⟩ := tendsto_chain_rule_bcf hT hΨ y₀ hf ht hg
  exact tendsto_nhds_unique hZt_lim ((tendsto_const_nhds.add hint_lim).congr fun n ↦ (hZ_id n).symm)

/-- Time-independent one-dimensional chain rule for $\Phi \in C^1(\mathbb{R})$ composed with
$Y(s) = y_0 + \int_0^s f(r)\,dr$. -/
theorem comp_primitive_eq_add_integral {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (y₀ : ℝ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let Y : ℝ → ℝ := fun s ↦ y₀ + ∫ r in (0 : ℝ)..s, f r
    IntervalIntegrable (fun s ↦ deriv Φ (Y s) * f s) volume 0 t ∧
      Φ (Y t) = Φ y₀ + ∫ s in (0 : ℝ)..t, deriv Φ (Y s) * f s := by
  obtain ⟨hint, heq⟩ := comp_time_primitive_eq_add_integral (Ψ := fun _ y ↦ Φ y)
    hT (hΦ.comp contDiff_snd) y₀ hf ht
  simp only [deriv_const, zero_add] at hint heq; exact ⟨hint, heq⟩

/-! ### Admissible velocity regularity, advection $L^2$ integrability, and constant shifts -/

/-- Almost-everywhere spatial smoothness and divergence-freeness of an admissible singular-time
velocity on $(0, T]$. -/
lemma IsAdmissibleSingularVelocity.ae_smooth_and_divergenceFree {τ T : ℝ} {α : ℝ≥0}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : IsAdmissibleSingularVelocity τ T α u) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t) := by
  rcases isAdmissibleSingularVelocity_iff.mp hu with ⟨hdiv, hsm, _, _⟩
  rcases smoothOffSingularTime_iff.mp hsm with ⟨hsm1, hsm2⟩
  have hae_not : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), t ∉ ({τ, T} : Set ℝ) := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono_null (fun _ ht ↦ Set.not_notMem.mp ht.1)
      ((Set.toFinite ({τ, T} : Set ℝ)).measure_zero volume)
  have hslice : ∀ {a b t : ℝ}, t ∈ Set.Ioo a b →
      (∀ i : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i)
        (Set.Ioo a b ×ˢ Set.univ)) → ∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i) :=
    fun ht_ab hcd i ↦ isSmoothTorus_iff.mpr (contDiff_iff_contDiffAt.mpr fun y ↦
      ((hcd i).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨ht_ab, Set.mem_univ y⟩)).comp y (contDiffAt_const.prodMk contDiffAt_id))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_not] with t ht hnot
  have ht_ne_τ : t ≠ τ := fun h ↦ hnot (Set.mem_insert_iff.mpr (Or.inl h))
  have ht_ne_T : t ≠ T :=
    fun h ↦ hnot (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h)))
  rcases lt_or_gt_of_ne ht_ne_τ with hlt | hgt
  · exact ⟨hslice ⟨ht.1, hlt⟩
      (fun i ↦ (hsm1 i).mono (Set.prod_mono Set.Ioo_subset_Ico_self Set.Subset.rfl)),
      hdiv t (Or.inl ⟨le_of_lt ht.1, hlt⟩)⟩
  · have ht_ioo : t ∈ Set.Ioo τ T := ⟨hgt, lt_of_le_of_ne ht.2 ht_ne_T⟩
    exact ⟨hslice ht_ioo hsm2, hdiv t (Or.inr ht_ioo)⟩

private lemma coord_spacetime_meas_and_bound {T : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u) (i : Fin d) :
    AEStronglyMeasurable (fun p : ℝ × UnitAddTorus (Fin d) ↦ u p.1 p.2 i)
      ((volume.restrict (Set.Ioc 0 T)).prod volume) ∧
    ∃ U : ℝ, ∀ᵐ p ∂(volume.restrict (Set.Ioc 0 T)).prod volume, ‖u p.1 p.2 i‖ ≤ U := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hμ_eq : (volume.restrict (Set.Ico 0 T)).prod (volume : Measure (UnitAddTorus (Fin d))) =
      μI.prod volume := by rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  obtain ⟨U, _, hU_ae⟩ := hu.exists_ae_norm_le; rw [hμ_eq] at hU_ae
  have hu_lp : MemLp (Function.uncurry u) ⊤ (μI.prod volume) := by
    rwa [memLinftySpacetime_iff, hμ_eq] at hu
  exact ⟨(continuous_apply i).comp_aestronglyMeasurable hu_lp.aestronglyMeasurable,
    U, hU_ae.mono fun p hp ↦ (norm_le_pi_norm (u p.1 p.2) i).trans hp⟩

/-- Spacetime $L^2((0, T] \times \mathbb{T}^d)$ membership of $u \cdot \nabla \theta$ for a weak
energy advection-diffusion solution and bounded velocity $u$. -/
lemma memLp_dotGrad_spacetime {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    MemLp (Function.uncurry fun t x ↦ dotGrad (u t) (θ t) x) 2
      ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
  have hgrad := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.2.1
  rw [show (Function.uncurry fun t x ↦ dotGrad (u t) (θ t) x) =
      fun p : ℝ × UnitAddTorus (Fin d) ↦ ∑ i : Fin d, u p.1 p.2 i * coordPartialDeriv i (θ p.1) p.2
      from funext fun ⟨_, _⟩ ↦ dotGrad_def _ _ _]
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  obtain ⟨hui_m, U, hUi⟩ := coord_spacetime_meas_and_bound hu i
  exact (hgrad i).of_le_mul (hui_m.mul (hgrad i).aestronglyMeasurable)
    (hUi.mono fun _ hp ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))

private lemma coordPartialDeriv_sub_const (i : Fin d) (f : UnitAddTorus (Fin d) → ℝ) (b : ℝ)
    (x : UnitAddTorus (Fin d)) :
    coordPartialDeriv i (fun y ↦ f y - b) x = coordPartialDeriv i f x := by
  simp only [coordPartialDeriv_def, deriv_sub_const]

private lemma const_pairing_integrable_and_integral {T κ : ℝ} (hT : 0 ≤ T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ) (b : ℝ) :
    let Fb : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
      b * timeDeriv ψ t x + b * dotGrad (u t) (ψ t) x + κ * b * laplacian (ψ t) x
    Integrable (Function.uncurry Fb) ((volume.restrict (Set.Ioc 0 T)).prod volume) ∧
      (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), Fb t x) =
        - ∫ x : UnitAddTorus (Fin d), b * ψ 0 x := by
  intro Fb
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hψ_cd := (isMacroTestFunction_iff.mp hψ).1
  have htψ_cont : Continuous (Function.uncurry (timeDeriv ψ)) :=
    continuous_uncurry_of_continuous_lift (contDiff_lift_timeDeriv hψ_cd).continuous
  have hpd_cont : ∀ i : Fin d,
      Continuous (Function.uncurry fun t x ↦ coordPartialDeriv i (ψ t) x) :=
    fun i ↦ continuous_uncurry_of_continuous_lift
      (contDiff_lift_coordPartialDeriv hψ_cd i).continuous
  have hlap_cont : Continuous (Function.uncurry fun t x ↦ laplacian (ψ t) x) := by
    rw [show (Function.uncurry fun t x ↦ laplacian (ψ t) x) = fun p : ℝ × UnitAddTorus (Fin d) ↦
        ∑ j : Fin d, coordPartialDeriv j (coordPartialDeriv j (ψ p.1)) p.2 from
      funext fun p ↦ laplacian_def (ψ p.1) p.2]
    refine continuous_finsetSum _ fun j _ ↦ continuous_uncurry_of_continuous_lift
      (ψ := fun s y ↦ coordPartialDeriv j (coordPartialDeriv j (ψ s)) y) ?_
    exact (contDiff_lift_coordPartialDeriv (ψ := fun s y ↦ coordPartialDeriv j (ψ s) y)
      (contDiff_lift_coordPartialDeriv hψ_cd j) j).continuous
  have hFb_prod : Integrable (Function.uncurry Fb) (μI.prod volume) := by
    have h2 : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ b * dotGrad (u p.1) (ψ p.1) p.2)
        (μI.prod volume) := by
      rw [show (fun p : ℝ × UnitAddTorus (Fin d) ↦ b * dotGrad (u p.1) (ψ p.1) p.2) =
          fun p ↦ b * ∑ i : Fin d, u p.1 p.2 i * coordPartialDeriv i (ψ p.1) p.2 from
        funext fun _ ↦ by rw [dotGrad_def]]
      refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul b
      obtain ⟨hui_m, _, hUi⟩ := coord_spacetime_meas_and_bound hu i
      exact (integrable_spacetime_of_continuous (hpd_cont i)).bdd_mul hui_m hUi
    exact ((integrable_spacetime_of_continuous (htψ_cont.const_mul b)).add h2).add
      (integrable_spacetime_of_continuous (hlap_cont.const_mul (κ * b)))
  refine ⟨hFb_prod, ?_⟩
  have hFb_slice_ae : ∀ᵐ t ∂μI, (∫ x, Fb t x) = ∫ x, b * timeDeriv ψ t x := by
    filter_upwards [hu_div] with t ⟨hu_sm, hu_df⟩
    have hψt := hψ.isSmoothTorus_slice t
    have h1_sm : IsSmoothTorus (⊤ : ℕ∞) (fun _ : UnitAddTorus (Fin d) ↦ (1 : ℝ)) :=
      isSmoothTorus_const (⊤ : ℕ∞) 1
    have ht_cont : Continuous (fun x ↦ timeDeriv ψ t x) :=
      htψ_cont.comp (continuous_const.prodMk continuous_id)
    have hlap_t_cont : Continuous (laplacian (ψ t)) :=
      hlap_cont.comp (continuous_const.prodMk continuous_id)
    have hdg_cont : Continuous (dotGrad (u t) (ψ t)) := by
      rw [show dotGrad (u t) (ψ t) = _ from funext (dotGrad_def (u t) (ψ t))]
      exact continuous_finsetSum _ fun i _ ↦
        (hu_sm i).continuous.mul (hψt.coordPartialDeriv i).continuous
    have hdg_zero : (∫ x, b * dotGrad (u t) (ψ t) x) = 0 := by
      have hskew := integral_dotGrad_mul_of_isDivergenceFree hu_df (fun i ↦ (hu_sm i).continuous)
        (fun i ↦ ((hu_sm i).coordPartialDeriv i).continuous)
        h1_sm.continuous hψt.continuous h1_sm.differentiableCoord hψt.differentiableCoord
        (fun i ↦ (h1_sm.coordPartialDeriv i).continuous)
        (fun i ↦ (hψt.coordPartialDeriv i).continuous)
      simp only [dotGrad_const_right, zero_mul, integral_zero, one_mul] at hskew
      rw [integral_const_mul, show (∫ x, dotGrad (u t) (ψ t) x) = 0 by linarith, mul_zero]
    have hlap_zero : (∫ x, κ * b * laplacian (ψ t) x) = 0 := by
      rw [integral_const_mul (κ * b), show (∫ x, laplacian (ψ t) x) = 0 by
        rw [show laplacian (ψ t) =
              fun x ↦ ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i (ψ t)) x
            from funext (laplacian_def (ψ t)), integral_finsetSum Finset.univ fun i _ ↦
              integrable_of_continuous_tp
                (((hψt.coordPartialDeriv i).coordPartialDeriv i).continuous)]
        exact Finset.sum_eq_zero fun i _ ↦ integral_coordPartialDeriv_eq_zero
          ((hψt.coordPartialDeriv i).differentiableCoord i)
          (((hψt.coordPartialDeriv i).coordPartialDeriv i).continuous), mul_zero]
    dsimp [Fb]; rw [integral_add3 (integrable_of_continuous_tp (ht_cont.const_mul b))
      (integrable_of_continuous_tp (hdg_cont.const_mul b))
      (integrable_of_continuous_tp (hlap_t_cont.const_mul (κ * b))),
      hdg_zero, hlap_zero, add_zero, add_zero]
  rw [intervalIntegral_congr_ae_Ioc hT hFb_slice_ae, intervalIntegral.integral_of_le hT,
    MeasureTheory.integral_integral_swap
      (integrable_spacetime_of_continuous (htψ_cont.const_mul b)), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← intervalIntegral.integral_of_le hT]
  have hd_bψ : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ b * ψ s x) (b * timeDeriv ψ t x) t := fun t _ ↦ by
    rw [timeDeriv_def]
    exact ((differentiableAt_time_of_contDiff_lift hψ_cd t x).hasDerivAt).const_mul b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_bψ
    (((htψ_cont.const_mul b).comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T),
    hψ.apply_terminal_eq_zero x, mul_zero, zero_sub]

/-- Subtracting a real constant $b$ from both the initial datum and the scalar profile preserves
weak energy advection-diffusion solutions when $u$ is bounded and a.e. smooth divergence-free. -/
theorem IsWeakEnergyAdvectionDiffusionSolution.sub_const {T κ : ℝ} (hT : 0 ≤ T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) (b : ℝ) :
    IsWeakEnergyAdvectionDiffusionSolution T κ u (fun x ↦ θ₀ x - b) (fun t x ↦ θ t x - b) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  rcases isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol
    with ⟨hweak_θ, hmeas_θ, ⟨E₀, hE₀, haeE⟩, hgrad_lp, hibp_θ⟩
  rw [isWeakEnergyAdvectionDiffusionSolution_iff]
  refine ⟨?_, hmeas_θ.sub aestronglyMeasurable_const, ⟨2 * E₀ + 2 * b ^ 2, by positivity, ?_⟩,
    fun i ↦ ?_, ?_⟩
  · rw [isWeakAdvectionDiffusionSolution_iff]
    intro ψ hψ
    have hwψ := (isWeakAdvectionDiffusionSolution_iff.mp hweak_θ) ψ hψ
    rw [Set.uIoc_of_le hT] at hwψ ⊢
    let Fθ : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
      θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x + κ * θ t x * laplacian (ψ t) x
    let Fb : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
      b * timeDeriv ψ t x + b * dotGrad (u t) (ψ t) x + κ * b * laplacian (ψ t) x
    obtain ⟨hFb_prod, hFb_int_eq⟩ := const_pairing_integrable_and_integral hT hu hu_div hψ b
    simp_rw [show ∀ t x,
        ((θ t x - b) * timeDeriv ψ t x + (θ t x - b) * dotGrad (u t) (ψ t) x +
          κ * (θ t x - b) * laplacian (ψ t) x) = Fθ t x - Fb t x from fun _ _ ↦ by
      dsimp [Fθ, Fb]; ring]
    have hslice_int : ∀ᵐ t ∂μI, Integrable (fun x ↦ Fθ t x - Fb t x) volume := by
      filter_upwards [hwψ.1, hFb_prod.prod_right_ae] with t h1 h2; exact h1.sub h2
    have hslice_sub_ae : ∀ᵐ t ∂μI,
        (∫ x, (Fθ t x - Fb t x)) = (∫ x, Fθ t x) - (∫ x, Fb t x) := by
      filter_upwards [hwψ.1, hFb_prod.prod_right_ae] with t h1 h2; exact integral_sub h1 h2
    have hint_ivl : IntervalIntegrable (fun t ↦ ∫ x, (Fθ t x - Fb t x)) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hwψ.2.1).sub
        hFb_prod.integral_prod_left).congr (hslice_sub_ae.mono fun _ ht ↦ ht.symm)
    have hψ0_b_int : Integrable (fun x ↦ b * ψ 0 x) volume :=
      integrable_of_continuous_tp (((hψ.isSmoothTorus_slice 0).continuous).const_mul b)
    have heq0 : (fun x ↦ (θ₀ x - b) * ψ 0 x) = fun x ↦ θ₀ x * ψ 0 x - b * ψ 0 x :=
      funext fun _ ↦ by ring
    refine ⟨hslice_int, hint_ivl, heq0 ▸ hwψ.2.2.1.sub hψ0_b_int, ?_⟩
    have hFb_ivl : IntervalIntegrable (fun t ↦ ∫ x, Fb t x) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hFb_prod.integral_prod_left
    have hsub_ivl : (∫ t in (0 : ℝ)..T, ∫ x, (Fθ t x - Fb t x)) =
        (∫ t in (0 : ℝ)..T, ∫ x, Fθ t x) - ∫ t in (0 : ℝ)..T, ∫ x, Fb t x := by
      rw [intervalIntegral_congr_ae_Ioc hT hslice_sub_ae,
        intervalIntegral.integral_sub hwψ.2.1 hFb_ivl]
    have h0_sub : (∫ x, (θ₀ x - b) * ψ 0 x) = (∫ x, θ₀ x * ψ 0 x) - ∫ x, b * ψ 0 x := by
      rw [heq0]; exact integral_sub hwψ.2.2.1 hψ0_b_int
    linarith [hwψ.2.2.2]
  · filter_upwards [haeE] with t ⟨ht_lp, ht_sq⟩
    have hsub_lp : MemLp (fun x ↦ θ t x - b) 2 volume := ht_lp.sub (memLp_const b)
    refine ⟨hsub_lp, ?_⟩
    have hθ_sq_int := (memLp_two_iff_integrable_sq ht_lp.aestronglyMeasurable).mp ht_lp
    have hsub_sq_int := (memLp_two_iff_integrable_sq hsub_lp.aestronglyMeasurable).mp hsub_lp
    refine (integral_mono (g := fun x ↦ 2 * (θ t x) ^ 2 + 2 * b ^ 2) hsub_sq_int
      ((hθ_sq_int.const_mul 2).add (integrable_const (2 * b ^ 2)))
      fun x ↦ by dsimp only; nlinarith [sq_nonneg (θ t x + b)]).trans ?_
    rw [integral_add (f := fun x ↦ 2 * (θ t x) ^ 2) (g := fun _ ↦ 2 * b ^ 2)
      (hθ_sq_int.const_mul 2) (integrable_const (2 * b ^ 2)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith
  · simp_rw [coordPartialDeriv_sub_const]; exact hgrad_lp i
  · filter_upwards [haeE, hibp_θ] with t ⟨ht_lp, _⟩ hibp i φ hφ
    simp_rw [coordPartialDeriv_sub_const]
    rw [show (fun x ↦ (θ t x - b) * coordPartialDeriv i φ x) =
        fun x ↦ θ t x * coordPartialDeriv i φ x - b * coordPartialDeriv i φ x from
          funext fun _ ↦ by ring,
      integral_sub
        (integrable_mul_of_continuous (ht_lp.integrable one_le_two)
          (hφ.coordPartialDeriv i).continuous)
        (integrable_of_continuous_tp ((hφ.coordPartialDeriv i).continuous.const_mul b)),
      integral_const_mul,
      integral_coordPartialDeriv_eq_zero (hφ.differentiableCoord i)
        (hφ.coordPartialDeriv i).continuous,
      mul_zero, sub_zero]
    exact hibp i φ hφ

/-! ### Mollified time-primitive identification for weak energy solutions -/

/-- Mollified time-derivative rate
$-(K_\delta * (u(s) \cdot \nabla \theta(s)))(x) + \kappa \Delta (K_\delta * \theta(s))(x)$. -/
noncomputable def mollifiedTimeRate (δ κ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (θ : ℝ → UnitAddTorus (Fin d) → ℝ) (s : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  -periodicMollify δ (dotGrad (u s) (θ s)) x + κ * laplacian (periodicMollify δ (θ s)) x

/-- Unfolding equation for `mollifiedTimeRate`. -/
lemma mollifiedTimeRate_def (δ κ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (θ : ℝ → UnitAddTorus (Fin d) → ℝ) (s : ℝ) (x : UnitAddTorus (Fin d)) :
    mollifiedTimeRate δ κ u θ s x =
      -periodicMollify δ (dotGrad (u s) (θ s)) x + κ * laplacian (periodicMollify δ (θ s)) x := rfl

/-- Mollified time primitive
$(K_\delta * \theta_0)(x) + \int_0^t \mathrm{mollifiedTimeRate}\,\delta\,\kappa\,u\,\theta\,s\,x
\,ds$. -/
noncomputable def mollifiedTimePrimitive (δ κ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  periodicMollify δ θ₀ x + ∫ s in (0 : ℝ)..t, mollifiedTimeRate δ κ u θ s x

/-- Unfolding equation for `mollifiedTimePrimitive`. -/
lemma mollifiedTimePrimitive_def (δ κ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) (t : ℝ)
    (x : UnitAddTorus (Fin d)) :
    mollifiedTimePrimitive δ κ u θ₀ θ t x =
      periodicMollify δ θ₀ x + ∫ s in (0 : ℝ)..t, mollifiedTimeRate δ κ u θ s x := rfl

/-- Initial value of `mollifiedTimePrimitive` at $t = 0$. -/
@[simp, grind =]
lemma mollifiedTimePrimitive_zero (δ κ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (θ₀ : UnitAddTorus (Fin d) → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    mollifiedTimePrimitive δ κ u θ₀ θ 0 x = periodicMollify δ θ₀ x := by
  simp [mollifiedTimePrimitive_def]

section MollifiedPrimitive

variable {T κ : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
  {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}

private lemma continuous_laplacian_of_isSmoothTorus {f : UnitAddTorus (Fin d) → ℝ}
    (hf : IsSmoothTorus (⊤ : ℕ∞) f) : Continuous (laplacian f) := by
  rw [show laplacian f = fun z ↦ ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i f) z from
    funext (laplacian_def f)]
  exact continuous_finsetSum _ fun i _ ↦ ((hf.coordPartialDeriv i).coordPartialDeriv i).continuous

private lemma ae_advection_ibp_periodicMollifier
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) (δ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), ∀ x : UnitAddTorus (Fin d),
      (∫ y, θ t y * dotGrad (u t) (fun z ↦ periodicMollifier δ (x - z)) y) =
        -periodicMollify δ (dotGrad (u t) (θ t)) x := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hθ_int := hsol.memLp_two_spacetime.integrable one_le_two
  have hsol_iff := isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol
  filter_upwards [hu_div, hsol_iff.2.2.2.2, hθ_int.prod_right_ae,
    Filter.eventually_all.mpr fun i : Fin d ↦
      ((hsol_iff.2.2.2.1 i).integrable one_le_two).prod_right_ae]
    with t ⟨hu_sm, hu_df⟩ hibp hθt' hdθt' x
  have hθt : Integrable (θ t) volume := hθt'
  have hdθt : ∀ i : Fin d, Integrable (coordPartialDeriv i (θ t)) volume := hdθt'
  let Kx : UnitAddTorus (Fin d) → ℝ := fun y ↦ periodicMollifier δ (x - y)
  have hKx : IsSmoothTorus (⊤ : ℕ∞) Kx := isSmoothTorus_periodicMollifier_sub δ x
  have hibp_sum : ∑ i : Fin d, (∫ y : UnitAddTorus (Fin d),
      θ t y * (coordPartialDeriv i (fun z ↦ u t z i) y * Kx y +
        u t y i * coordPartialDeriv i Kx y)) =
      - ∑ i : Fin d,
        ∫ y : UnitAddTorus (Fin d), coordPartialDeriv i (θ t) y * (u t y i * Kx y) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hφi : IsSmoothTorus (⊤ : ℕ∞) (fun y ↦ u t y i * Kx y) :=
      isSmoothTorus_iff.mpr ((isSmoothTorus_iff.mp (hu_sm i)).mul (isSmoothTorus_iff.mp hKx))
    simpa only [fun y ↦ coordPartialDeriv_mul ((hu_sm i).differentiableCoord i)
      (hKx.differentiableCoord i) y] using hibp i (fun y ↦ u t y i * Kx y) hφi
  have hint_lhs : ∀ i : Fin d, Integrable (fun y : UnitAddTorus (Fin d) ↦
      θ t y * (coordPartialDeriv i (fun z ↦ u t z i) y * Kx y + u t y i * coordPartialDeriv i Kx y))
      volume := fun i ↦ integrable_mul_of_continuous hθt
    ((((hu_sm i).coordPartialDeriv i).continuous.mul hKx.continuous).add
      ((hu_sm i).continuous.mul (hKx.coordPartialDeriv i).continuous))
  have hint_rhs : ∀ i : Fin d, Integrable (fun y : UnitAddTorus (Fin d) ↦
      coordPartialDeriv i (θ t) y * (u t y i * Kx y)) volume := fun i ↦
    integrable_mul_of_continuous (hdθt i) ((hu_sm i).continuous.mul hKx.continuous)
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_lhs i,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint_rhs i] at hibp_sum
  have hlhs_eq : (∫ y : UnitAddTorus (Fin d), ∑ i : Fin d,
      θ t y * (coordPartialDeriv i (fun z ↦ u t z i) y * Kx y +
        u t y i * coordPartialDeriv i Kx y)) =
      ∫ y : UnitAddTorus (Fin d), θ t y * dotGrad (u t) Kx y := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hdiv0 : ∑ i : Fin d, coordPartialDeriv i (fun z ↦ u t z i) y = 0 := by
      simpa [div_def] using (isDivergenceFree_iff.mp hu_df).2 y
    dsimp only
    rw [show (∑ i : Fin d, θ t y * (coordPartialDeriv i (fun z ↦ u t z i) y * Kx y +
            u t y i * coordPartialDeriv i Kx y)) =
        θ t y * Kx y * (∑ i : Fin d, coordPartialDeriv i (fun z ↦ u t z i) y) +
          θ t y * ∑ i : Fin d, u t y i * coordPartialDeriv i Kx y by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hdiv0, mul_zero, zero_add, dotGrad_def]
  have hrhs_eq : (∫ y : UnitAddTorus (Fin d), ∑ i : Fin d,
      coordPartialDeriv i (θ t) y * (u t y i * Kx y)) =
      periodicMollify δ (dotGrad (u t) (θ t)) x := by
    rw [periodicMollify_def]; refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    simp only [Kx, dotGrad_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs_eq, hrhs_eq] at hibp_sum; exact hibp_sum

private lemma mollifiedTimeRate_dominated_data (hu : MemLinftySpacetime T u)
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) (δ : ℝ) :
    ∃ domRate : ℝ → ℝ, Integrable domRate (volume.restrict (Set.Ioc 0 T)) ∧
      (∀ x, AEStronglyMeasurable (fun s ↦ mollifiedTimeRate δ κ u θ s x)
        (volume.restrict (Set.Ioc 0 T))) ∧
      (∀ x, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), ‖mollifiedTimeRate δ κ u θ s x‖ ≤ domRate s) ∧
      (∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
        Continuous (fun x ↦ mollifiedTimeRate δ κ u θ s x)) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hθ_int := hsol.memLp_two_spacetime.integrable one_le_two
  have hdg_int := (memLp_dotGrad_spacetime hu hsol).integrable one_le_two
  have hK := isSmoothTorus_periodicMollifier (d := d) δ
  have hlapK_cont := continuous_laplacian_of_isSmoothTorus hK
  obtain ⟨CK, hCK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuous.continuousOn
  obtain ⟨C2, hC2⟩ := isCompact_univ.exists_bound_of_continuousOn hlapK_cont.continuousOn
  let domRate : ℝ → ℝ := fun s ↦
    max CK 0 * (∫ y : UnitAddTorus (Fin d), ‖dotGrad (u s) (θ s) y‖) +
      |κ| * max C2 0 * ∫ y : UnitAddTorus (Fin d), ‖θ s y‖
  have hdom_int : Integrable domRate μI :=
    (hdg_int.norm.integral_prod_left.const_mul (max CK 0)).add
      (hθ_int.norm.integral_prod_left.const_mul (|κ| * max C2 0))
  have hmeas : ∀ x, AEStronglyMeasurable (fun s ↦ mollifiedTimeRate δ κ u θ s x) μI := fun x ↦ by
    have h1 : AEStronglyMeasurable (fun s ↦ periodicMollify δ (dotGrad (u s) (θ s)) x) μI := by
      have hp : AEStronglyMeasurable (fun p : ℝ × UnitAddTorus (Fin d) ↦
          periodicMollifier δ (x - p.2) * dotGrad (u p.1) (θ p.1) p.2) (μI.prod volume) :=
        (hK.continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable.mul
          hdg_int.aestronglyMeasurable
      simpa only [periodicMollify_def] using hp.integral_prod_right'
    have h2 : AEStronglyMeasurable (fun s ↦ laplacian (periodicMollify δ (θ s)) x) μI := by
      have hp : AEStronglyMeasurable (fun p : ℝ × UnitAddTorus (Fin d) ↦
          θ p.1 p.2 * laplacian (periodicMollifier δ) (x - p.2)) (μI.prod volume) :=
        hθ_int.aestronglyMeasurable.mul
          (hlapK_cont.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable
      refine hp.integral_prod_right'.congr ?_
      filter_upwards [hθ_int.prod_right_ae] with s hs'
      rw [laplacian_periodicMollify_eq_integral (f := θ s) δ hs' x]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [laplacian_periodicMollifier_sub])
    rw [show (fun s ↦ mollifiedTimeRate δ κ u θ s x) = _ from
      funext fun s ↦ mollifiedTimeRate_def δ κ u θ s x]
    exact h1.neg.add (h2.const_mul κ)
  have hbound : ∀ x, ∀ᵐ s ∂μI, ‖mollifiedTimeRate δ κ u θ s x‖ ≤ domRate s := fun x ↦ by
    have hKx_cont := (isSmoothTorus_periodicMollifier_sub δ x).continuous
    have hlap_y := continuous_laplacian_of_isSmoothTorus (isSmoothTorus_periodicMollifier_sub δ x)
    filter_upwards [hθ_int.prod_right_ae, hdg_int.prod_right_ae] with s hθs' hdgs'
    have hθs : Integrable (θ s) volume := hθs'
    have hdgs : Integrable (dotGrad (u s) (θ s)) volume := hdgs'
    rw [mollifiedTimeRate_def]
    have hb1 : ‖periodicMollify δ (dotGrad (u s) (θ s)) x‖ ≤
        max CK 0 * ∫ y : UnitAddTorus (Fin d), ‖dotGrad (u s) (θ s) y‖ := by
      rw [periodicMollify_def, show (∫ y, periodicMollifier δ (x - y) * dotGrad (u s) (θ s) y) =
          ∫ y, dotGrad (u s) (θ s) y * periodicMollifier δ (x - y) from
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
      exact norm_integral_mul_le_of_bound hdgs hKx_cont fun y ↦ hCK (x - y) (Set.mem_univ _)
    have hb2 : ‖κ * laplacian (periodicMollify δ (θ s)) x‖ ≤
        |κ| * max C2 0 * ∫ y : UnitAddTorus (Fin d), ‖θ s y‖ := by
      rw [norm_mul, Real.norm_eq_abs, laplacian_periodicMollify_eq_integral δ hθs x, mul_assoc]
      refine mul_le_mul_of_nonneg_left
        (norm_integral_mul_le_of_bound hθs hlap_y fun y ↦ ?_) (abs_nonneg κ)
      rw [laplacian_periodicMollifier_sub]; exact hC2 (x - y) (Set.mem_univ _)
    have htri := norm_add_le (-periodicMollify δ (dotGrad (u s) (θ s)) x)
      (κ * laplacian (periodicMollify δ (θ s)) x)
    rw [norm_neg] at htri
    linarith [show domRate s = max CK 0 * (∫ y, ‖dotGrad (u s) (θ s) y‖) +
      |κ| * max C2 0 * ∫ y, ‖θ s y‖ from rfl]
  have hcont_ae : ∀ᵐ s ∂μI, Continuous (fun x ↦ mollifiedTimeRate δ κ u θ s x) := by
    filter_upwards [hθ_int.prod_right_ae, hdg_int.prod_right_ae] with s hθs' hdgs'
    rw [show (fun x ↦ mollifiedTimeRate δ κ u θ s x) = _ from
      funext (mollifiedTimeRate_def δ κ u θ s)]
    exact (isSmoothTorus_periodicMollify δ (hdgs' : Integrable _ volume)).continuous.neg.add
      (continuous_const.mul (continuous_laplacian_of_isSmoothTorus
        (isSmoothTorus_periodicMollify δ (hθs' : Integrable (θ s) volume))))
  exact ⟨domRate, hdom_int, hmeas, hbound, hcont_ae⟩

private lemma exists_macroTestFunction_of_compactSupport_Ioo {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg_sub : tsupport g ⊆ Set.Ioo 0 T) (δ : ℝ) (x : UnitAddTorus (Fin d)) :
    ∃ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ (∀ t, HasDerivAt w (g t) t) ∧
      w T = 0 ∧ w 0 = -(∫ s in (0 : ℝ)..T, g s) ∧
      IsMacroTestFunction T (fun t y ↦ w t * periodicMollifier δ (x - y)) := by
  let w : ℝ → ℝ := fun t ↦ -∫ s in t..T, g s
  have hw_eq : ∀ t : ℝ, w t = (∫ s in (0 : ℝ)..t, g s) - ∫ s in (0 : ℝ)..T, g s := fun t ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable (μ := volume) 0 t)
      (hg.continuous.intervalIntegrable (μ := volume) t T)
    dsimp [w]; linarith
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (g t) t := fun t ↦ by
    rw [show w = _ from funext hw_eq]
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable (μ := volume) 0 t)
      (hg.continuous.stronglyMeasurableAtFilter volume (nhds t))
      hg.continuous.continuousAt).sub_const (∫ s in (0 : ℝ)..T, g s)
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_infty_iff_deriv.mpr
    ⟨fun t ↦ (hw_deriv t).differentiableAt, (funext fun t ↦ (hw_deriv t).deriv) ▸ hg⟩
  obtain ⟨εT, hεT, hgT⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hg_sub h).2.ne rfl)
  have hw_vanish : ∀ t ≥ T - εT / 2, w t = 0 := fun t ht ↦ by
    dsimp [w]; rw [neg_eq_zero]
    rcases le_or_gt t T with htT | htT
    · rw [intervalIntegral.integral_of_le htT]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hgT ?_
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1]
    · rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le htT.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ (hg_sub h).2.not_ge hs.1.le
  refine ⟨w, hw_cd, hw_deriv, hw_vanish T (by linarith), rfl, isMacroTestFunction_iff.mpr ?_⟩
  refine ⟨?_, T - εT / 2, by linarith, fun t ht y ↦ by simp [hw_vanish t ht]⟩
  obtain ⟨x₀, hx₀⟩ := surjective_mk x
  rw [show (fun p : ℝ × (Fin d → ℝ) ↦ w p.1 * periodicMollifier δ (x - mk p.2)) =
      fun p : ℝ × (Fin d → ℝ) ↦ w p.1 * (periodicMollifier δ ∘ mk) (x₀ - p.2) from
    funext fun p ↦ by simp [← hx₀, mk_sub]]
  exact (hw_cd.comp contDiff_fst).mul
    ((isSmoothTorus_iff.mp (isSmoothTorus_periodicMollifier δ)).comp
      (contDiff_const.sub contDiff_snd))

private lemma ae_periodicMollify_eq_mollifiedTimePrimitive_at_point (hT : 0 < T)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) (δ : ℝ)
    (hrate_int : ∀ x, IntervalIntegrable (fun s ↦ mollifiedTimeRate δ κ u θ s x) volume 0 T)
    (hadv_slice : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), ∀ x,
      (∫ y, θ t y * dotGrad (u t) (fun z ↦ periodicMollifier δ (x - z)) y) =
        -periodicMollify δ (dotGrad (u t) (θ t)) x)
    (x : UnitAddTorus (Fin d)) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      periodicMollify δ (θ t) x = mollifiedTimePrimitive δ κ u θ₀ θ t x := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hθ_int := hsol.memLp_two_spacetime.integrable one_le_two
  have hK := isSmoothTorus_periodicMollifier (d := d) δ
  obtain ⟨CK, hCK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuous.continuousOn
  let diffX : ℝ → ℝ := fun t ↦ periodicMollify δ (θ t) x - mollifiedTimePrimitive δ κ u θ₀ θ t x
  have hconv_int : Integrable (fun t ↦ periodicMollify δ (θ t) x) μI := by
    have hp : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
        periodicMollifier δ (x - p.2) * θ p.1 p.2) (μI.prod volume) :=
      hθ_int.bdd_mul (hK.continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hCK (x - p.2) (Set.mem_univ _))
    simpa only [periodicMollify_def] using hp.integral_prod_left
  have hp_cont : ContinuousOn
      (fun t ↦ ∫ s in (0 : ℝ)..t, mollifiedTimeRate δ κ u θ s x) (Set.Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' (hrate_int x)
      (by rw [Set.uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
    rwa [Set.uIcc_of_le hT.le] at hp
  have hprim_cont : ContinuousOn (fun t ↦ mollifiedTimePrimitive δ κ u θ₀ θ t x) (Set.Icc 0 T) := by
    rw [show (fun t ↦ mollifiedTimePrimitive δ κ u θ₀ θ t x) = _ from
      funext fun t ↦ mollifiedTimePrimitive_def δ κ u θ₀ θ t x]
    exact continuousOn_const.add hp_cont
  have hdiff_int : IntegrableOn diffX (Set.Ioo 0 T) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hconv_int.sub (hprim_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hvanish : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Set.Ioo 0 T → ∫ t, g t • diffX t = 0 := by
    intro g hg _ hg_sub
    obtain ⟨w, hw_cd, hw_deriv, hwT, hw0, hψ⟩ :=
      exists_macroTestFunction_of_compactSupport_Ioo hg hg_sub δ x
    let Kx : UnitAddTorus (Fin d) → ℝ := fun z ↦ periodicMollifier δ (x - z)
    have hKx : IsSmoothTorus (⊤ : ℕ∞) Kx := isSmoothTorus_periodicMollifier_sub δ x
    let ψ : ℝ → UnitAddTorus (Fin d) → ℝ := fun t y ↦ w t * Kx y
    have hweak := ((isWeakAdvectionDiffusionSolution_iff.mp
      (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).1) ψ hψ).2.2.2
    have hslice_ae : ∀ᵐ t ∂μI,
        (∫ y : UnitAddTorus (Fin d),
          (θ t y * timeDeriv ψ t y + θ t y * dotGrad (u t) (ψ t) y +
            κ * θ t y * laplacian (ψ t) y)) =
          g t * periodicMollify δ (θ t) x + w t * mollifiedTimeRate δ κ u θ t x := by
      filter_upwards [hu_div, hadv_slice, hθ_int.prod_right_ae] with t ⟨hu_sm, _⟩ hadv hθt'
      have hθt : Integrable (θ t) volume := hθt'
      have htψ : ∀ y, θ t y * timeDeriv ψ t y = g t * (Kx y * θ t y) := fun y ↦ by
        rw [timeDeriv_def, ((hw_deriv t).mul_const (Kx y)).deriv]; ring
      have hdgψ : ∀ y, θ t y * dotGrad (u t) (ψ t) y =
          w t * (θ t y * dotGrad (u t) Kx y) := fun y ↦ by
        simp only [ψ, dotGrad_def, coordPartialDeriv_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlapψ : ∀ y, κ * θ t y * laplacian (ψ t) y =
          (w t * κ) * (θ t y * laplacian Kx y) := fun y ↦ by
        have hls : laplacian (ψ t) y = w t * laplacian Kx y := by
          simp only [ψ, laplacian_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show coordPartialDeriv i (fun z ↦ w t * Kx z) = _ from
            funext (coordPartialDeriv_smul i (w t) Kx), coordPartialDeriv_smul]
        rw [hls]; ring
      have hi1 : Integrable (fun y ↦ g t * (Kx y * θ t y)) volume :=
        ((integrable_mul_of_continuous hθt hKx.continuous).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)).const_mul (g t)
      have hdgKx_cont : Continuous (dotGrad (u t) Kx) := by
        rw [show dotGrad (u t) Kx = _ from funext (dotGrad_def (u t) Kx)]
        exact continuous_finsetSum _ fun i _ ↦
          (hu_sm i).continuous.mul (hKx.coordPartialDeriv i).continuous
      simp_rw [htψ, hdgψ, hlapψ]
      rw [integral_add3 hi1 ((integrable_mul_of_continuous hθt hdgKx_cont).const_mul (w t))
          ((integrable_mul_of_continuous hθt
            (continuous_laplacian_of_isSmoothTorus hKx)).const_mul (w t * κ)),
        integral_const_mul, integral_const_mul, integral_const_mul, hadv x,
        ← laplacian_periodicMollify_eq_integral δ hθt x, ← periodicMollify_def,
        mollifiedTimeRate_def]
      ring
    have hg_conv_ivl : IntervalIntegrable (fun t ↦ g t * periodicMollify δ (θ t) x) volume 0 T :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hconv_int).continuousOn_mul
        hg.continuous.continuousOn
    have h1 : (∫ t in (0 : ℝ)..T, ∫ y : UnitAddTorus (Fin d),
        (θ t y * timeDeriv ψ t y + θ t y * dotGrad (u t) (ψ t) y +
          κ * θ t y * laplacian (ψ t) y)) =
        (∫ t in (0 : ℝ)..T, g t * periodicMollify δ (θ t) x) +
          ∫ t in (0 : ℝ)..T, w t * mollifiedTimeRate δ κ u θ t x := by
      rw [intervalIntegral_congr_ae_Ioc hT.le hslice_ae]
      exact intervalIntegral.integral_add hg_conv_ivl
        ((hrate_int x).continuousOn_mul hw_cd.continuous.continuousOn)
    have hibp_t := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
      (a := (0 : ℝ)) (b := T) (φ := w) (f := fun s ↦ mollifiedTimeRate δ κ u θ s x)
      hT.le (hw_cd.of_le (by simp)) (hrate_int x)
    rw [show deriv w = g from funext fun t ↦ (hw_deriv t).deriv, hwT, zero_smul, zero_sub] at hibp_t
    simp only [smul_eq_mul] at hibp_t
    have h0_eq : (∫ y : UnitAddTorus (Fin d), θ₀ y * ψ 0 y) =
        - ∫ t in (0 : ℝ)..T, g t * periodicMollify δ θ₀ x := by
      rw [show (fun y : UnitAddTorus (Fin d) ↦ θ₀ y * ψ 0 y) =
          fun y ↦ w 0 * (periodicMollifier δ (x - y) * θ₀ y) from funext fun _ ↦ by
            dsimp [ψ, Kx]; ring,
        integral_const_mul, ← periodicMollify_def, hw0, neg_mul,
        intervalIntegral.integral_mul_const]
    have hg_prim_ivl : IntervalIntegrable
        (fun t ↦ g t * mollifiedTimePrimitive δ κ u θ₀ θ t x) volume 0 T :=
      (hg.continuous.continuousOn.mul hprim_cont).intervalIntegrable_of_Icc hT.le
    have hg_prim_split : (∫ t in (0 : ℝ)..T, g t * mollifiedTimePrimitive δ κ u θ₀ θ t x) =
        (∫ t in (0 : ℝ)..T, g t * periodicMollify δ θ₀ x) +
          ∫ t in (0 : ℝ)..T, g t * ∫ s in (0 : ℝ)..t, mollifiedTimeRate δ κ u θ s x := by
      simp_rw [mollifiedTimePrimitive_def, mul_add]
      exact intervalIntegral.integral_add
        ((hg.continuous.mul continuous_const).intervalIntegrable (μ := volume) 0 T)
        ((hg.continuous.continuousOn.mul hp_cont).intervalIntegrable_of_Icc hT.le)
    have hdiff_ivl : (∫ t in (0 : ℝ)..T, g t * diffX t) = 0 := by
      rw [show (fun t ↦ g t * diffX t) = fun t ↦ g t * periodicMollify δ (θ t) x -
          g t * mollifiedTimePrimitive δ κ u θ₀ θ t x from funext fun _ ↦ by dsimp [diffX]; ring,
        intervalIntegral.integral_sub hg_conv_ivl hg_prim_ivl, hg_prim_split]
      linarith [hweak, h1, hibp_t, h0_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (Set.Ioo_subset_Ioc_self (hg_sub h)),
        zero_smul]]
    simpa only [smul_eq_mul, intervalIntegral.integral_of_le hT.le] using hdiff_ivl
  have hae_ioo : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), diffX t = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        hdiff_int.locallyIntegrableOn hvanish)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae_ioo
  exact hae_ioo.mono fun _ ht ↦ sub_eq_zero.mp ht

end MollifiedPrimitive

/-- At almost every $t \in (0, T]$, the mollified profile `periodicMollify δ (θ t)` agrees
everywhere on `UnitAddTorus (Fin d)` with the time primitive `mollifiedTimePrimitive δ κ u θ₀ θ t`.
-/
theorem ae_periodicMollify_eq_mollifiedTimePrimitive {T κ : ℝ} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : Integrable θ₀ volume)
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) (δ : ℝ) :
    (∀ x : UnitAddTorus (Fin d),
      IntervalIntegrable (fun s ↦ mollifiedTimeRate δ κ u θ s x) volume 0 T) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), ∀ x : UnitAddTorus (Fin d),
      periodicMollify δ (θ t) x = mollifiedTimePrimitive δ κ u θ₀ θ t x) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  obtain ⟨domRate, hdom_int, hrate_meas, hrate_bound, hrate_cont⟩ :=
    mollifiedTimeRate_dominated_data hu hsol δ
  have hrate_int : ∀ x : UnitAddTorus (Fin d),
      IntervalIntegrable (fun s ↦ mollifiedTimeRate δ κ u θ s x) volume 0 T := fun x ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      (hdom_int.mono' (hrate_meas x) (hrate_bound x))
  refine ⟨hrate_int, ?_⟩
  have hadv_slice := ae_advection_ibp_periodicMollifier hu_div hsol δ
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (Fin d → ℝ)
  have hae_D : ∀ᵐ t ∂μI, ∀ x ∈ mk '' D₀,
      periodicMollify δ (θ t) x = mollifiedTimePrimitive δ κ u θ₀ θ t x :=
    (ae_ball_iff (hD₀_cnt.image mk)).mpr fun x _ ↦
      ae_periodicMollify_eq_mollifiedTimePrimitive_at_point hT hu_div hsol δ hrate_int hadv_slice x
  have hθ_int := hsol.memLp_two_spacetime.integrable one_le_two
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hθ_int.prod_right_ae, hae_D]
    with t ht hθt' heqD
  have hle_μ : volume.restrict (Set.Ioc 0 t) ≤ μI :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl
  have hcont_int : Continuous (fun x ↦ ∫ s in (0 : ℝ)..t, mollifiedTimeRate δ κ u θ s x) := by
    rw [show (fun x ↦ ∫ s in (0 : ℝ)..t, mollifiedTimeRate δ κ u θ s x) =
        fun x ↦ ∫ s, mollifiedTimeRate δ κ u θ s x ∂volume.restrict (Set.Ioc 0 t) from
      funext fun _ ↦ intervalIntegral.integral_of_le ht.1.le]
    exact continuous_of_dominated (fun x ↦ (hrate_meas x).mono_measure hle_μ)
      (fun x ↦ ae_mono hle_μ (hrate_bound x)) (hdom_int.mono_measure hle_μ)
      (ae_mono hle_μ hrate_cont)
  have hcont_rhs : Continuous (mollifiedTimePrimitive δ κ u θ₀ θ t) := by
    rw [show mollifiedTimePrimitive δ κ u θ₀ θ t = _ from
      funext (mollifiedTimePrimitive_def δ κ u θ₀ θ t)]
    exact (isSmoothTorus_periodicMollify δ hθ₀).continuous.add hcont_int
  exact congr_fun (Continuous.ext_on (surjective_mk.denseRange.dense_image continuous_mk hD₀_dense)
    (isSmoothTorus_periodicMollify δ (hθt' : Integrable (θ t) volume)).continuous hcont_rhs heqD)

end UnitAddTorus
