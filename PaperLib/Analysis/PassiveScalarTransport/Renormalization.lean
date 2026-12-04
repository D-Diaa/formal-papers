module

public import PaperLib.Analysis.PassiveScalarTransport.TimePrimitive

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded-Derivative $C^2$ Renormalization of Weak Energy Advection-Diffusion Solutions

Bounded-derivative $C^2$ renormalization for weak energy solutions of advection-diffusion
$\partial_t \theta + u \cdot \nabla \theta = \kappa \Delta \theta$ on
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ (`UnitAddTorus (Fin d)`), for general bounded velocity
fields that are almost everywhere smooth and divergence-free as well as admissible singular-time
velocity fields.

## Main declarations

- `UnitAddTorus.isWeakRenormalizedSolution_of_isWeakEnergy`: bounded-derivative $C^2$
  renormalization for weak energy solutions under bounded, almost-everywhere smooth divergence-free
  drift on $(0, T]$.
- `UnitAddTorus.isWeakRenormalizedSolution_of_admissible_isWeakEnergy`: specialization to
  admissible singular-time velocities `IsAdmissibleSingularVelocity τ T α u`.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace UnitAddTorus

section Helpers

private noncomputable abbrev stMeasure (d : ℕ) (T : ℝ) : Measure (ℝ × UnitAddTorus (Fin d)) :=
  (volume.restrict (Set.Ioc 0 T)).prod volume

private lemma isFiniteMeasure_spacetime (d : ℕ) (T : ℝ) : IsFiniteMeasure (stMeasure d T) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  infer_instance

private lemma integrable_of_continuous_rn {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_abs_mul_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun a : α ↦ |f a * g a|) μ := by
  refine (((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).add
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg)).mono'
    (continuous_abs.comp_aestronglyMeasurable (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable))
    (Eventually.of_forall fun a ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
  nlinarith [sq_abs (f a), sq_abs (g a), sq_nonneg (|f a| - |g a|)]

private lemma lipschitz_and_linear_bound_of_deriv_bound {Φ : ℝ → ℝ}
    (hΦ : Differentiable ℝ Φ) {C₁ : ℝ} (hC₁ : ∀ y : ℝ, |deriv Φ y| ≤ C₁) :
    (∀ y z : ℝ, |Φ y - Φ z| ≤ max C₁ 0 * |y - z|) ∧
      (∀ y : ℝ, |Φ y| ≤ |Φ 0| + max C₁ 0 * |y|) := by
  have hlip : ∀ y z : ℝ, |Φ y - Φ z| ≤ max C₁ 0 * |y - z| := fun y z ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hΦ x)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact (hC₁ x).trans (le_max_left C₁ 0))
      (Set.mem_univ z) (Set.mem_univ y)
  refine ⟨hlip, fun y ↦ ?_⟩
  have h0 : |Φ y - Φ 0| ≤ max C₁ 0 * |y| := by simpa only [sub_zero] using hlip y 0
  have htri : |Φ y| ≤ |Φ y - Φ 0| + |Φ 0| := by
    simpa only [sub_add_cancel] using abs_add_le (Φ y - Φ 0) (Φ 0)
  linarith

private lemma contDiff_two_deriv_props {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    Differentiable ℝ Φ ∧ Continuous (deriv Φ) ∧ Differentiable ℝ (deriv Φ) ∧
      Continuous (deriv (deriv Φ)) := by
  have hΦ'_cd : ContDiff ℝ 1 (deriv Φ) := ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hΦ).2.2
  exact ⟨hΦ.differentiable (by simp), hΦ'_cd.continuous,
    hΦ'_cd.differentiable (by simp), (contDiff_one_iff_deriv.mp hΦ'_cd).2⟩

private lemma exists_bound_on_Icc_univ {d : ℕ} {T : ℝ} {G : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hG : Continuous G) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x : UnitAddTorus (Fin d), |G (t, x)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Set.Icc 0 T ×ˢ Set.univ) hG.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun t ht x ↦
    (by simpa [Real.norm_eq_abs] using hM (t, x) ⟨ht, Set.mem_univ x⟩ : |G (t, x)| ≤ M).trans
      (le_max_left _ _)⟩

private lemma test_functions_continuous_and_bounds {d : ℕ} {T : ℝ}
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ) :
    Continuous (Function.uncurry ψ) ∧ Continuous (Function.uncurry (timeDeriv ψ)) ∧
      (∀ i : Fin d, Continuous (Function.uncurry fun t x ↦ coordPartialDeriv i (ψ t) x)) ∧
      Continuous (Function.uncurry fun t x ↦ laplacian (ψ t) x) := by
  have hψ_cd := (isMacroTestFunction_iff.mp hψ).1
  refine ⟨continuous_uncurry_of_continuous_lift hψ_cd.continuous,
    continuous_uncurry_of_continuous_lift (contDiff_lift_timeDeriv hψ_cd).continuous,
    fun i ↦ continuous_uncurry_of_continuous_lift
      (contDiff_lift_coordPartialDeriv hψ_cd i).continuous,
    ?_⟩
  rw [show (Function.uncurry fun t x ↦ laplacian (ψ t) x) =
      fun p : ℝ × UnitAddTorus (Fin d) ↦
        ∑ j : Fin d, coordPartialDeriv j (coordPartialDeriv j (ψ p.1)) p.2
      from funext fun p ↦ laplacian_def (ψ p.1) p.2]
  exact continuous_finsetSum _ fun j _ ↦ show Continuous (Function.uncurry fun s y ↦
      coordPartialDeriv j (coordPartialDeriv j (ψ s)) y) from continuous_uncurry_of_continuous_lift
    (contDiff_lift_coordPartialDeriv (ψ := fun s y ↦ coordPartialDeriv j (ψ s) y)
      (contDiff_lift_coordPartialDeriv hψ_cd j) j).continuous

private lemma ae_bound_of_continuous_on_prod {d : ℕ} {T : ℝ} {G : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hG : Continuous G) : ∃ M ≥ 0, ∀ᵐ p ∂stMeasure d T, |G p| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_Icc_univ hG
  exact ⟨M, hM0, (Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)).mono fun p hp ↦ hM p.1 ⟨le_of_lt hp.1, hp.2⟩ p.2⟩

private lemma velocity_spacetime_meas_and_bound {d : ℕ} {T : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u) :
    (∀ i : Fin d, AEStronglyMeasurable (fun p : ℝ × UnitAddTorus (Fin d) ↦ u p.1 p.2 i)
      (stMeasure d T)) ∧ ∃ U ≥ 0, ∀ᵐ p ∂stMeasure d T, ∀ i : Fin d, |u p.1 p.2 i| ≤ U := by
  have hμ_eq : (volume.restrict (Set.Ico 0 T)).prod (volume : Measure (UnitAddTorus (Fin d))) =
      stMeasure d T := by rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  obtain ⟨U, hU, hU_ae⟩ := hu.exists_ae_norm_le
  rw [hμ_eq] at hU_ae
  have hu_lp : MemLp (Function.uncurry u) ⊤ (stMeasure d T) := by
    rwa [memLinftySpacetime_iff, hμ_eq] at hu
  exact ⟨fun i ↦ (continuous_apply i).comp_aestronglyMeasurable hu_lp.aestronglyMeasurable,
    U, hU, hU_ae.mono fun p hp i ↦ by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (u p.1 p.2) i).trans hp⟩

private lemma test_flux_weight_meas_and_bound {d : ℕ} {T : ℝ} (κ : ℝ)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ) :
    AEStronglyMeasurable (fun p : ℝ × UnitAddTorus (Fin d) ↦
        timeDeriv ψ p.1 p.2 + dotGrad (u p.1) (ψ p.1) p.2 + κ * laplacian (ψ p.1) p.2)
        (stMeasure d T) ∧
      ∃ Mw ≥ 0, ∀ᵐ p ∂stMeasure d T,
        |timeDeriv ψ p.1 p.2 + dotGrad (u p.1) (ψ p.1) p.2 + κ * laplacian (ψ p.1) p.2| ≤ Mw := by
  obtain ⟨_, ht_cont, hpd_cont, hlap_cont⟩ := test_functions_continuous_and_bounds hψ
  obtain ⟨Mt, hMt0, hMt⟩ := ae_bound_of_continuous_on_prod ht_cont
  obtain ⟨Mlap, hMlap0, hMlap⟩ := ae_bound_of_continuous_on_prod hlap_cont
  obtain ⟨hu_m, U, hU, hU_ae⟩ := velocity_spacetime_meas_and_bound hu
  choose Mi hMi0 hMi using fun i : Fin d ↦ exists_bound_on_Icc_univ (hpd_cont i)
  have hdg_m : AEStronglyMeasurable
      (fun p : ℝ × UnitAddTorus (Fin d) ↦ dotGrad (u p.1) (ψ p.1) p.2) (stMeasure d T) := by
    rw [show (fun p : ℝ × UnitAddTorus (Fin d) ↦ dotGrad (u p.1) (ψ p.1) p.2) =
        fun p ↦ ∑ i : Fin d, u p.1 p.2 i * coordPartialDeriv i (ψ p.1) p.2 from
      funext fun _ ↦ dotGrad_def _ _ _]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hu_m i).mul (hpd_cont i).aestronglyMeasurable
  refine ⟨(ht_cont.aestronglyMeasurable.add hdg_m).add (hlap_cont.aestronglyMeasurable.const_mul κ),
    Mt + (∑ i : Fin d, U * Mi i) + |κ| * Mlap,
    add_nonneg (add_nonneg hMt0 (Finset.sum_nonneg fun i _ ↦ mul_nonneg hU (hMi0 i)))
      (mul_nonneg (abs_nonneg κ) hMlap0), ?_⟩
  filter_upwards [hMt, hU_ae, hMlap, Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with p hpt hpU hplap hmem
  have hpdg : |dotGrad (u p.1) (ψ p.1) p.2| ≤ ∑ i : Fin d, U * Mi i := by
    rw [dotGrad_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul (hpU i) (hMi i p.1 ⟨le_of_lt hmem.1, hmem.2⟩ p.2)
      (abs_nonneg _) hU
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hpt hpdg)) ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hplap (abs_nonneg κ)

private lemma measurePreserving_spacetime_swap_fst {d : ℕ} (T : ℝ) :
    MeasurePreserving (fun q : (ℝ × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) ↦ (q.1.1, q.2))
      ((stMeasure d T).prod (volume : Measure (UnitAddTorus (Fin d)))) (stMeasure d T) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let μT : Measure (UnitAddTorus (Fin d)) := volume
  exact (MeasureTheory.measurePreserving_fst (μ := μI.prod μT) (ν := μT)).comp
    (((MeasureTheory.measurePreserving_prodAssoc μI μT μT).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μI).prod (Measure.measurePreserving_swap (μ := μT) (ν := μT))).comp
        (MeasureTheory.measurePreserving_prodAssoc μI μT μT)))

private lemma memLp_periodicMollify_spacetime {d : ℕ} {T : ℝ} (δ : ℝ)
    {G : ℝ → UnitAddTorus (Fin d) → ℝ} (hG : MemLp (Function.uncurry G) 2 (stMeasure d T)) :
    MemLp (fun p : ℝ × UnitAddTorus (Fin d) ↦ periodicMollify δ (G p.1) p.2) 2 (stMeasure d T) ∧
      (∫ p : ℝ × UnitAddTorus (Fin d), (periodicMollify δ (G p.1) p.2) ^ 2 ∂stMeasure d T) ≤
        ∫ p : ℝ × UnitAddTorus (Fin d), (G p.1 p.2) ^ 2 ∂stMeasure d T := by
  have hG_int : Integrable (Function.uncurry G) (stMeasure d T) := hG.integrable one_le_two
  have hG_sq : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ (G p.1 p.2) ^ 2) (stMeasure d T) :=
    (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG
  have hae_slice : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), MemLp (G t) 2 volume := by
    filter_upwards [hG_int.prod_right_ae, hG_sq.prod_right_ae] with t hint hsq
    exact (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).mpr hsq
  have hconv_meas : AEStronglyMeasurable
      (fun p : ℝ × UnitAddTorus (Fin d) ↦ periodicMollify δ (G p.1) p.2) (stMeasure d T) := by
    have hK_meas : AEStronglyMeasurable
        (fun q : (ℝ × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) ↦
          periodicMollifier δ (q.1.2 - q.2) * G q.1.1 q.2) ((stMeasure d T).prod volume) :=
      ((isSmoothTorus_periodicMollifier δ).continuous.comp
        ((continuous_snd.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable.mul
        (hG.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_spacetime_swap_fst T).quasiMeasurePreserving)
    simpa only [periodicMollify_def] using hK_meas.integral_prod_right'
  have hconv_sq : Integrable
      (fun p : ℝ × UnitAddTorus (Fin d) ↦ (periodicMollify δ (G p.1) p.2) ^ 2) (stMeasure d T) := by
    refine (integrable_prod_iff (hconv_meas.pow 2)).mpr ⟨hae_slice.mono fun t ht ↦
      integrable_of_continuous_rn
        ((isSmoothTorus_periodicMollify δ (ht.integrable one_le_two)).continuous.pow 2), ?_⟩
    refine hG_sq.integral_prod_left.mono' (hconv_meas.pow 2).norm.integral_prod_right'
      (hae_slice.mono fun t ht ↦ ?_)
    have hnorm_eq : (fun y : UnitAddTorus (Fin d) ↦
        ‖((fun p : ℝ × UnitAddTorus (Fin d) ↦ periodicMollify δ (G p.1) p.2) ^ 2) (t, y)‖) =
        fun y ↦ (periodicMollify δ (G t) y) ^ 2 := funext fun y ↦ Real.norm_of_nonneg (sq_nonneg _)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq]
    exact l2NormSq_periodicMollify_le δ ht
  refine ⟨(memLp_two_iff_integrable_sq hconv_meas).mpr hconv_sq, ?_⟩
  rw [integral_prod (fun p : ℝ × UnitAddTorus (Fin d) ↦ (periodicMollify δ (G p.1) p.2) ^ 2)
      hconv_sq, integral_prod (fun p : ℝ × UnitAddTorus (Fin d) ↦ (G p.1 p.2) ^ 2) hG_sq]
  exact integral_mono_ae hconv_sq.integral_prod_left hG_sq.integral_prod_left
    (hae_slice.mono fun t ht ↦ l2NormSq_periodicMollify_le δ ht)

private lemma tendsto_integral_sq_periodicMollify_sub {d : ℕ} {T : ℝ} (hT : 0 < T)
    {G : ℝ → UnitAddTorus (Fin d) → ℝ} (hG : MemLp (Function.uncurry G) 2 (stMeasure d T))
    {δ : ℕ → ℝ} (hδ_pos : ∀ k : ℕ, 0 < δ k) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ ∫ p : ℝ × UnitAddTorus (Fin d),
        (periodicMollify (δ k) (G p.1) p.2 - G p.1 p.2) ^ 2 ∂stMeasure d T) atTop (nhds 0) := by
  refine (tendsto_spacetime_l2_periodicMollify_sub_zero hT.le hG hδ_pos hδ_lim).congr fun k ↦ ?_
  have hdiff_lp := ((memLp_periodicMollify_spacetime (δ k) hG).1).sub hG
  have hsq_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      (periodicMollify (δ k) (G p.1) p.2 - G p.1 p.2) ^ 2) (stMeasure d T) :=
    (memLp_two_iff_integrable_sq hdiff_lp.aestronglyMeasurable).mp hdiff_lp
  rw [integral_prod (fun p : ℝ × UnitAddTorus (Fin d) ↦
      (periodicMollify (δ k) (G p.1) p.2 - G p.1 p.2) ^ 2) hsq_int,
    intervalIntegral.integral_of_le hT.le]; rfl

private lemma exists_seq_tendsto_ae_periodicMollify {d : ℕ} {T : ℝ} (hT : 0 < T)
    {G : ℝ → UnitAddTorus (Fin d) → ℝ} (hG : MemLp (Function.uncurry G) 2 (stMeasure d T)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ p ∂stMeasure d T, Tendsto (fun k : ℕ ↦ periodicMollify (((ns k : ℝ) + 1)⁻¹) (G p.1) p.2)
        atTop (nhds (G p.1 p.2)) := by
  let δ₀ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ₀_pos : ∀ n : ℕ, 0 < δ₀ n := fun n ↦ by positivity
  have hδ₀_lim : Tendsto δ₀ atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  let Fn : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ := fun n p ↦ periodicMollify (δ₀ n) (G p.1) p.2
  have heLp_eq : ∀ n : ℕ, eLpNorm (Fn n - Function.uncurry G) 2 (stMeasure d T) =
      ENNReal.ofReal ((∫ t in (0 : ℝ)..T,
        l2NormSq (fun x ↦ periodicMollify (δ₀ n) (G t) x - G t x)) ^ (1 / 2 : ℝ)) := fun n ↦ by
    have hsub : MemLp (Fn n - Function.uncurry G) 2 (stMeasure d T) :=
      ((memLp_periodicMollify_spacetime (δ₀ n) hG).1).sub hG
    have hsq_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ (Fn n p - G p.1 p.2) ^ 2)
        (stMeasure d T) := (memLp_two_iff_integrable_sq hsub.aestronglyMeasurable).mp hsub
    have hint_eq : (∫ p : ℝ × UnitAddTorus (Fin d), ‖(Fn n - Function.uncurry G) p‖ ^ (2 : ℝ)
        ∂stMeasure d T) = ∫ t in (0 : ℝ)..T,
          l2NormSq (fun x ↦ periodicMollify (δ₀ n) (G t) x - G t x) := by
      rw [show (fun p : ℝ × UnitAddTorus (Fin d) ↦ ‖(Fn n - Function.uncurry G) p‖ ^ (2 : ℝ)) =
          fun p ↦ (Fn n p - G p.1 p.2) ^ 2 from funext fun p ↦ by
            rw [Pi.sub_apply, Function.uncurry_apply_pair, Real.rpow_two, Real.norm_eq_abs, sq_abs],
        integral_prod (fun p : ℝ × UnitAddTorus (Fin d) ↦ (Fn n p - G p.1 p.2) ^ 2) hsq_int,
        intervalIntegral.integral_of_le hT.le]; rfl
    simpa only [one_div, hint_eq, ENNReal.toReal_ofNat] using
      hsub.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have heLp_lim : Tendsto (fun n ↦ eLpNorm (Fn n - Function.uncurry G) 2 (stMeasure d T))
      atTop (nhds 0) := by
    simp_rw [heLp_eq]
    have hrpow := (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp
      (tendsto_spacetime_l2_periodicMollify_sub_zero hT.le hG hδ₀_pos hδ₀_lim))
    rw [Real.zero_rpow (by norm_num)] at hrpow
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hrpow
  exact (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero heLp_lim).exists_seq_tendsto_ae

private lemma tendsto_integral_abs_mul_of_tendsto_l2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : ℕ → α → ℝ}
    (hf : ∀ k : ℕ, MemLp (f k) 2 μ) (hg : ∀ k : ℕ, MemLp (g k) 2 μ)
    (hlim : Tendsto (fun k : ℕ ↦ ∫ a : α, (f k a) ^ 2 ∂μ) atTop (nhds 0))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k : ℕ, (∫ a : α, (g k a) ^ 2 ∂μ) ≤ B) :
    Tendsto (fun k : ℕ ↦ ∫ a : α, |f k a * g k a| ∂μ) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let r : ℝ := ε / (B + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (r * ε) (mul_pos hr hε)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hk
  have hf2 := (memLp_two_iff_integrable_sq (hf k).aestronglyMeasurable).mp (hf k)
  have hg2 := (memLp_two_iff_integrable_sq (hg k).aestronglyMeasurable).mp (hg k)
  have hadd : Integrable (fun a : α ↦ (f k a) ^ 2 + r ^ 2 * (g k a) ^ 2) μ :=
    hf2.add (hg2.const_mul (r ^ 2))
  have hint_le : 2 * r * (∫ a : α, |f k a * g k a| ∂μ) ≤
      (∫ a : α, (f k a) ^ 2 ∂μ) + r ^ 2 * (∫ a : α, (g k a) ^ 2 ∂μ) := by
    rw [← integral_const_mul]
    refine (integral_mono ((integrable_abs_mul_of_memLp_two (hf k) (hg k)).const_mul _)
      hadd fun a ↦ by
        rw [abs_mul]; nlinarith [sq_abs (f k a), sq_abs (g k a),
          sq_nonneg (|f k a| - r * |g k a|)]).trans ?_
    rw [integral_add hf2 (hg2.const_mul (r ^ 2)), integral_const_mul]
  have hB_le : r ^ 2 * (∫ a : α, (g k a) ^ 2 ∂μ) ≤ r ^ 2 * B :=
    mul_le_mul_of_nonneg_left (hB k) (sq_nonneg r)
  have hrB : r ^ 2 * B ≤ r * ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg r)).trans_eq
      (by dsimp [r]; field_simp [show B + 1 ≠ 0 by positivity])
  have h_abs : 2 * r * (∫ a : α, |f k a * g k a| ∂μ) < 2 * r * ε := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact lt_of_mul_lt_mul_left h_abs (by positivity)

private lemma tendsto_integral_abs_of_tendsto_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : ℕ → α → ℝ} (hg : ∀ k : ℕ, MemLp (g k) 2 μ)
    (hlim : Tendsto (fun k : ℕ ↦ ∫ a : α, (g k a) ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ ∫ a : α, |g k a| ∂μ) atTop (nhds 0) := by
  have hB : ∀ _ : ℕ, (∫ _ : α, (1 : ℝ) ^ 2 ∂μ) ≤ (μ Set.univ).toReal := fun _ ↦
    le_of_eq (by simp [Measure.real_def])
  simpa only [mul_one] using tendsto_integral_abs_mul_of_tendsto_l2 hg
    (fun _ ↦ memLp_const (1 : ℝ)) hlim ENNReal.toReal_nonneg hB

private lemma tendsto_integral_abs_periodicMollify_sub {d : ℕ} {T : ℝ} (hT : 0 < T)
    {G : ℝ → UnitAddTorus (Fin d) → ℝ} (hG : MemLp (Function.uncurry G) 2 (stMeasure d T))
    {δ : ℕ → ℝ} (hδ_pos : ∀ k : ℕ, 0 < δ k) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ ∫ p : ℝ × UnitAddTorus (Fin d),
        |periodicMollify (δ k) (G p.1) p.2 - G p.1 p.2| ∂stMeasure d T) atTop (nhds 0) := by
  have := isFiniteMeasure_spacetime d T
  exact tendsto_integral_abs_of_tendsto_integral_sq
    (fun k ↦ ((memLp_periodicMollify_spacetime (δ k) hG).1).sub hG)
    (tendsto_integral_sq_periodicMollify_sub hT hG hδ_pos hδ_lim)

end Helpers

section Renormalization

private noncomputable def renormIntegrand {d : ℕ} (κ : ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) (Φ : ℝ → ℝ)
    (ψ θ : ℝ → UnitAddTorus (Fin d) → ℝ) (s : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  Φ (θ s x) * timeDeriv ψ s x + Φ (θ s x) * dotGrad (u s) (ψ s) x +
    κ * Φ (θ s x) * laplacian (ψ s) x - κ * deriv (deriv Φ) (θ s x) * gradNormSq (θ s) x * ψ s x

private noncomputable def mollCommutator {d : ℕ} (δ : ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) (Φ : ℝ → ℝ)
    (ψ θ : ℝ → UnitAddTorus (Fin d) → ℝ) (s : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ψ s x * deriv Φ (periodicMollify δ (θ s) x) *
    (dotGrad (u s) (periodicMollify δ (θ s)) x - periodicMollify δ (dotGrad (u s) (θ s)) x)

private lemma ae_coordPartialDeriv_periodicMollify_prod {d : ℕ} {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {θ₀ : UnitAddTorus (Fin d) → ℝ}
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ} (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ)
    (δ : ℝ) :
    ∀ᵐ p ∂stMeasure d T, ∀ i : Fin d,
      coordPartialDeriv i (periodicMollify δ (θ p.1)) p.2 =
        periodicMollify δ (coordPartialDeriv i (θ p.1)) p.2 := by
  have hs : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), ∀ (i : Fin d) (x : UnitAddTorus (Fin d)),
      coordPartialDeriv i (periodicMollify δ (θ s)) x =
        periodicMollify δ (coordPartialDeriv i (θ s)) x := by
    filter_upwards [(hsol.memLp_two_spacetime.integrable one_le_two).prod_right_ae,
      (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.2.2] with s hθs hibp_s i x
    exact coordPartialDeriv_periodicMollify_eq_of_ibp δ hθs i (hibp_s i) x
  exact (Measure.quasiMeasurePreserving_fst.ae hs).mono fun p hp i ↦ hp i p.2

private lemma integrable_gradNormSq_target {d : ℕ} {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {θ₀ : UnitAddTorus (Fin d) → ℝ}
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) :
    Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ gradNormSq (θ p.1) p.2) (stMeasure d T) := by
  have hgrad_lp := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.2.1
  rw [show (fun p : ℝ × UnitAddTorus (Fin d) ↦ gradNormSq (θ p.1) p.2) =
      fun p ↦ ∑ i : Fin d, (coordPartialDeriv i (θ p.1) p.2) ^ 2 from
    funext fun _ ↦ gradNormSq_def _ _]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (memLp_two_iff_integrable_sq (hgrad_lp i).aestronglyMeasurable).mp (hgrad_lp i)

private lemma integrable_comp_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) {C₁ : ℝ}
    (hΦ' : ∀ y : ℝ, |deriv Φ y| ≤ C₁) {f : α → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun a : α ↦ Φ (f a)) μ := by
  obtain ⟨hΦ_diff, _, _, _⟩ := contDiff_two_deriv_props hΦ
  obtain ⟨_, hΦ_lin⟩ := lipschitz_and_linear_bound_of_deriv_bound hΦ_diff hΦ'
  exact ((integrable_const |Φ 0|).add ((hf.integrable one_le_two).norm.const_mul (max C₁ 0))).mono'
    (hΦ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun a ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]; exact hΦ_lin (f a))

private lemma integrable_renormIntegrand_of_memLp {d : ℕ} {T : ℝ} (κ : ℝ)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) {C₁ C₂ : ℝ} (hΦ' : ∀ y : ℝ, |deriv Φ y| ≤ C₁)
    (hΦ'' : ∀ y : ℝ, |deriv (deriv Φ) y| ≤ C₂) {φ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hφ : MemLp (Function.uncurry φ) 2 (stMeasure d T)) (hgradSq :
      Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ gradNormSq (φ p.1) p.2) (stMeasure d T)) :
    Integrable (Function.uncurry (renormIntegrand κ u Φ ψ φ)) (stMeasure d T) := by
  have := isFiniteMeasure_spacetime d T
  obtain ⟨_, _, _, hΦ''_cont⟩ := contDiff_two_deriv_props hΦ
  have hΦφ_int := integrable_comp_of_memLp_two hΦ hΦ'
    (by simpa only [Function.uncurry_def] using hφ)
  obtain ⟨hψ_cont, _, _, _⟩ := test_functions_continuous_and_bounds hψ
  obtain ⟨Mψ, _, hMψ⟩ := ae_bound_of_continuous_on_prod hψ_cont
  obtain ⟨hw_m, Mw, _, hMw⟩ := test_flux_weight_meas_and_bound κ hu hψ
  have hflux : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ Φ (φ p.1 p.2) *
      (timeDeriv ψ p.1 p.2 + dotGrad (u p.1) (ψ p.1) p.2 + κ * laplacian (ψ p.1) p.2))
      (stMeasure d T) :=
    (hΦφ_int.bdd_mul hw_m (hMw.mono fun p hp ↦ by rwa [Real.norm_eq_abs])).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hdiss : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      κ * deriv (deriv Φ) (φ p.1 p.2) * gradNormSq (φ p.1) p.2 * ψ p.1 p.2) (stMeasure d T) := by
    have hcm : AEStronglyMeasurable (fun p : ℝ × UnitAddTorus (Fin d) ↦
        κ * deriv (deriv Φ) (φ p.1 p.2) * ψ p.1 p.2) (stMeasure d T) :=
      ((hΦ''_cont.comp_aestronglyMeasurable hφ.aestronglyMeasurable).const_mul κ).mul
        hψ_cont.aestronglyMeasurable
    have hcb : ∀ᵐ p ∂stMeasure d T,
        ‖κ * deriv (deriv Φ) (φ p.1 p.2) * ψ p.1 p.2‖ ≤ |κ| * max C₂ 0 * Mψ :=
      hMψ.mono fun p hp ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((hΦ'' _).trans (le_max_left C₂ 0))
          (abs_nonneg κ)) hp (abs_nonneg _) (mul_nonneg (abs_nonneg κ) (le_max_right C₂ 0))
    exact (hgradSq.bdd_mul hcm hcb).congr (Eventually.of_forall fun _ ↦ by ring)
  exact (hflux.sub hdiss).congr (Eventually.of_forall fun p ↦ by
    dsimp only [Pi.sub_apply, Function.uncurry_def, renormIntegrand]; ring)

private lemma integrable_renormIntegrand_target {d : ℕ} {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume) {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {C₁ C₂ : ℝ} (hΦ' : ∀ y : ℝ, |deriv Φ y| ≤ C₁) (hΦ'' : ∀ y : ℝ, |deriv (deriv Φ) y| ≤ C₂) :
    Integrable (Function.uncurry (renormIntegrand κ u Φ ψ θ)) (stMeasure d T) ∧
      Integrable (fun x : UnitAddTorus (Fin d) ↦ Φ (θ₀ x) * ψ 0 x) volume := by
  obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hψ.isSmoothTorus_slice 0).continuous.continuousOn
  exact ⟨integrable_renormIntegrand_of_memLp κ hu hψ hΦ hΦ' hΦ'' hsol.memLp_two_spacetime
      (integrable_gradNormSq_target hsol),
    ((integrable_comp_of_memLp_two hΦ hΦ' hθ₀).bdd_mul
      (hψ.isSmoothTorus_slice 0).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hM0 x (Set.mem_univ x))).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)⟩

private lemma integrable_mollified_pieces {d : ℕ} {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {C₁ C₂ : ℝ} (hΦ' : ∀ y : ℝ, |deriv Φ y| ≤ C₁) (hΦ'' : ∀ y : ℝ, |deriv (deriv Φ) y| ≤ C₂)
    (δ : ℝ) :
    let θδ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s ↦ periodicMollify δ (θ s)
    Integrable (Function.uncurry (renormIntegrand κ u Φ ψ θδ)) (stMeasure d T) ∧
      Integrable (Function.uncurry (mollCommutator δ u Φ ψ θ)) (stMeasure d T) ∧
      Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
        timeDeriv ψ p.1 p.2 * Φ (θδ p.1 p.2) +
          ψ p.1 p.2 * deriv Φ (θδ p.1 p.2) * mollifiedTimeRate δ κ u θ p.1 p.2)
        (stMeasure d T) := by
  intro θδ
  have := isFiniteMeasure_spacetime d T
  obtain ⟨_, hΦ'_cont, _, _⟩ := contDiff_two_deriv_props hΦ
  obtain ⟨hψ_cont, ht_cont, _, _⟩ := test_functions_continuous_and_bounds hψ
  obtain ⟨Mψ, _, hMψ⟩ := ae_bound_of_continuous_on_prod hψ_cont
  have hθδ_lp : MemLp (Function.uncurry θδ) 2 (stMeasure d T) :=
    (memLp_periodicMollify_spacetime δ hsol.memLp_two_spacetime).1
  have hpd_prod_ae := ae_coordPartialDeriv_periodicMollify_prod hsol δ
  have hgrad_lp := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.2.1
  have hmoll_grad_lp : ∀ i : Fin d, MemLp (fun p : ℝ × UnitAddTorus (Fin d) ↦
      periodicMollify δ (coordPartialDeriv i (θ p.1)) p.2) 2 (stMeasure d T) :=
    fun i ↦ (memLp_periodicMollify_spacetime δ (hgrad_lp i)).1
  have hgradSq_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ gradNormSq (θδ p.1) p.2)
      (stMeasure d T) := (integrable_finsetSum Finset.univ fun i _ ↦
    (memLp_two_iff_integrable_sq (hmoll_grad_lp i).aestronglyMeasurable).mp
      (hmoll_grad_lp i)).congr (hpd_prod_ae.mono fun p hp ↦ by
    dsimp only [θδ]; rw [gradNormSq_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hp i])
  obtain ⟨hu_m, U, _, hU_ae⟩ := velocity_spacetime_meas_and_bound hu
  have hdg_θδ_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      dotGrad (u p.1) (θδ p.1) p.2) (stMeasure d T) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ ((hmoll_grad_lp i).integrable one_le_two).bdd_mul
      (hu_m i) (hU_ae.mono fun p hp ↦ by simpa only [Real.norm_eq_abs] using hp i)).congr
      (hpd_prod_ae.mono fun p hp ↦ by
        dsimp only [θδ]; rw [dotGrad_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hp i])
  have hdg_moll_int := (memLp_periodicMollify_spacetime δ
    (memLp_dotGrad_spacetime hu hsol)).1.integrable one_le_two
  have hψΦ'_m := hψ_cont.aestronglyMeasurable.mul
    (hΦ'_cont.comp_aestronglyMeasurable hθδ_lp.aestronglyMeasurable)
  have hψΦ'_bnd : ∀ᵐ p ∂stMeasure d T, ‖ψ p.1 p.2 * deriv Φ (θδ p.1 p.2)‖ ≤ Mψ * max C₁ 0 :=
    hMψ.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hp ((hΦ' _).trans (le_max_left _ _)) (abs_nonneg _)
        (le_trans (abs_nonneg _) hp)
  have hlap_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      laplacian (θδ p.1) p.2) (stMeasure d T) := by
    have hK := isSmoothTorus_periodicMollifier (d := d) δ
    have hlapK_cont : Continuous (laplacian (periodicMollifier (d := d) δ)) := by
      rw [show laplacian (periodicMollifier (d := d) δ) = fun z ↦
          ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i (periodicMollifier δ)) z from
        funext (laplacian_def (periodicMollifier δ))]
      exact continuous_finsetSum _ fun i _ ↦
        ((hK.coordPartialDeriv i).coordPartialDeriv i).continuous
    obtain ⟨C2, hC2⟩ := isCompact_univ.exists_bound_of_continuousOn hlapK_cont.continuousOn
    have hθ_int := hsol.memLp_two_spacetime.integrable one_le_two
    have hq_int : Integrable (fun q : (ℝ × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) ↦
        θ q.1.1 q.2 * laplacian (periodicMollifier δ) (q.1.2 - q.2))
        ((stMeasure d T).prod volume) :=
      (((measurePreserving_spacetime_swap_fst T).integrable_comp_of_integrable hθ_int).bdd_mul
        (hlapK_cont.comp ((continuous_snd.comp continuous_fst).sub
          continuous_snd)).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ hC2 (q.1.2 - q.2) (Set.mem_univ _))).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    refine hq_int.integral_prod_left.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hθ_int.prod_right_ae] with p hp
    rw [laplacian_periodicMollify_eq_integral (f := θ p.1) δ hp p.2]
    exact integral_congr_ae (Eventually.of_forall fun y ↦
      congr_arg (θ p.1 y * ·) (laplacian_periodicMollifier_sub δ p.2 y).symm)
  have hrate_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      mollifiedTimeRate δ κ u θ p.1 p.2) (stMeasure d T) :=
    (hdg_moll_int.neg.add (hlap_int.const_mul κ)).congr
      (Eventually.of_forall fun p ↦ (mollifiedTimeRate_def δ κ u θ p.1 p.2).symm)
  obtain ⟨Mt, _, hMt⟩ := ae_bound_of_continuous_on_prod ht_cont
  have hA : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      timeDeriv ψ p.1 p.2 * Φ (θδ p.1 p.2)) (stMeasure d T) :=
    (integrable_comp_of_memLp_two hΦ hΦ'
      (by simpa only [Function.uncurry_def] using hθδ_lp)).bdd_mul
      ht_cont.aestronglyMeasurable (hMt.mono fun p hp ↦ by rwa [Real.norm_eq_abs])
  exact ⟨integrable_renormIntegrand_of_memLp κ hu hψ hΦ hΦ' hΦ'' hθδ_lp hgradSq_int,
    (hdg_θδ_int.sub hdg_moll_int).bdd_mul hψΦ'_m hψΦ'_bnd,
    hA.add (hrate_int.bdd_mul hψΦ'_m hψΦ'_bnd)⟩

private lemma ae_slice_mollified_renorm_ibp {d : ℕ} {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (δ : ℝ) :
    let θδ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s ↦ periodicMollify δ (θ s)
    ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
      (∫ x : UnitAddTorus (Fin d), (timeDeriv ψ s x * Φ (θδ s x) +
          ψ s x * deriv Φ (θδ s x) * mollifiedTimeRate δ κ u θ s x)) =
        (∫ x : UnitAddTorus (Fin d), renormIntegrand κ u Φ ψ θδ s x) +
          (∫ x : UnitAddTorus (Fin d), mollCommutator δ u Φ ψ θ s x) := by
  intro θδ
  obtain ⟨hΦ_diff, hΦ'_cont, hΦ'_diff, hΦ''_cont⟩ := contDiff_two_deriv_props hΦ
  obtain ⟨_, ht_cont, _, _⟩ := test_functions_continuous_and_bounds hψ
  filter_upwards [hu_div, (hsol.memLp_two_spacetime.integrable one_le_two).prod_right_ae,
    ((memLp_dotGrad_spacetime hu hsol).integrable one_le_two).prod_right_ae]
    with s ⟨hu_sm, hu_df⟩ hθs hdgs
  have hθδs : IsSmoothTorus (⊤ : ℕ∞) (θδ s) := isSmoothTorus_periodicMollify δ hθs
  have hψs : IsSmoothTorus (⊤ : ℕ∞) (ψ s) := hψ.isSmoothTorus_slice s
  have hΦθδ_cont : Continuous (fun x ↦ Φ (θδ s x)) := hΦ.continuous.comp hθδs.continuous
  have hΦθδ_dc : ∀ i : Fin d, DifferentiableCoord i (fun x ↦ Φ (θδ s x)) :=
    fun i ↦ (hθδs.differentiableCoord i).comp hΦ_diff
  have hpd_eq : ∀ i : Fin d, coordPartialDeriv i (fun x ↦ Φ (θδ s x)) =
      fun x ↦ deriv Φ (θδ s x) * coordPartialDeriv i (θδ s) x :=
    fun i ↦ funext (coordPartialDeriv_comp hΦ_diff (hθδs.differentiableCoord i))
  have hΦθδ_pdc : ∀ i : Fin d, Continuous (coordPartialDeriv i (fun x ↦ Φ (θδ s x))) := fun i ↦ by
    rw [hpd_eq i]; exact (hΦ'_cont.comp hθδs.continuous).mul (hθδs.coordPartialDeriv i).continuous
  have hΦθδ_dc2 : ∀ i : Fin d, DifferentiableCoord i (coordPartialDeriv i (fun x ↦ Φ (θδ s x))) :=
    fun i ↦ by
      rw [hpd_eq i]; exact ((hθδs.differentiableCoord i).comp hΦ'_diff).mul
        ((hθδs.coordPartialDeriv i).differentiableCoord i)
  have hΦθδ_pdc2 : ∀ i : Fin d,
      Continuous (coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Φ (θδ s x)))) := fun i ↦ by
    rw [show coordPartialDeriv i (coordPartialDeriv i (fun x ↦ Φ (θδ s x))) = fun x ↦
        deriv (deriv Φ) (θδ s x) * (coordPartialDeriv i (θδ s) x) ^ 2 +
          deriv Φ (θδ s x) * coordPartialDeriv i (coordPartialDeriv i (θδ s)) x from
      funext (coordPartialDeriv_coordPartialDeriv_comp hΦ_diff hΦ'_diff (hθδs.differentiableCoord i)
        ((hθδs.coordPartialDeriv i).differentiableCoord i))]
    exact ((hΦ''_cont.comp hθδs.continuous).mul ((hθδs.coordPartialDeriv i).continuous.pow 2)).add
      ((hΦ'_cont.comp hθδs.continuous).mul
        ((hθδs.coordPartialDeriv i).coordPartialDeriv i).continuous)
  have hadv_ibp : (∫ x : UnitAddTorus (Fin d), Φ (θδ s x) * dotGrad (u s) (ψ s) x) =
      - ∫ x : UnitAddTorus (Fin d), ψ s x * deriv Φ (θδ s x) * dotGrad (u s) (θδ s) x := by
    have h0 := integral_dotGrad_mul_of_isDivergenceFree hu_df
      (fun i ↦ (hu_sm i).continuous)
      (fun i ↦ ((hu_sm i).coordPartialDeriv i).continuous) hΦθδ_cont hψs.continuous
      hΦθδ_dc hψs.differentiableCoord hΦθδ_pdc (fun i ↦ (hψs.coordPartialDeriv i).continuous)
    have h1 : (∫ x : UnitAddTorus (Fin d), dotGrad (u s) (fun y ↦ Φ (θδ s y)) x * ψ s x) =
        ∫ x : UnitAddTorus (Fin d), ψ s x * deriv Φ (θδ s x) * dotGrad (u s) (θδ s) x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [dotGrad_comp hΦ_diff hθδs.differentiableCoord x]; ring)
    linarith
  have hcont1 : Continuous (fun x ↦ κ * deriv (deriv Φ) (θδ s x) * gradNormSq (θδ s) x * ψ s x) :=
    ((continuous_const.mul (hΦ''_cont.comp hθδs.continuous)).mul
      (continuous_finsetSum _ fun i _ ↦ (hθδs.coordPartialDeriv i).continuous.pow 2)).mul
      hψs.continuous
  have hcont2 : Continuous (fun x ↦ κ * ψ s x * deriv Φ (θδ s x) * laplacian (θδ s) x) :=
    ((continuous_const.mul hψs.continuous).mul (hΦ'_cont.comp hθδs.continuous)).mul
      (continuous_finsetSum _ fun i _ ↦ ((hθδs.coordPartialDeriv i).coordPartialDeriv i).continuous)
  have hlap_ibp : (∫ x : UnitAddTorus (Fin d), κ * Φ (θδ s x) * laplacian (ψ s) x) =
      (∫ x : UnitAddTorus (Fin d), κ * deriv (deriv Φ) (θδ s x) * gradNormSq (θδ s) x * ψ s x) +
        (∫ x : UnitAddTorus (Fin d), κ * ψ s x * deriv Φ (θδ s x) * laplacian (θδ s) x) := by
    have h0 := integral_mul_laplacian hΦθδ_cont hψs.continuous hΦθδ_dc2
      (fun i ↦ (hψs.coordPartialDeriv i).differentiableCoord i) hΦθδ_dc hψs.differentiableCoord
      hΦθδ_pdc (fun i ↦ (hψs.coordPartialDeriv i).continuous) hΦθδ_pdc2
      (fun i ↦ ((hψs.coordPartialDeriv i).coordPartialDeriv i).continuous)
    have hmul : (∫ x : UnitAddTorus (Fin d), κ * Φ (θδ s x) * laplacian (ψ s) x) =
        κ * ∫ x : UnitAddTorus (Fin d), Φ (θδ s x) * laplacian (ψ s) x := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hrhs : κ * (∫ x : UnitAddTorus (Fin d), laplacian (fun y ↦ Φ (θδ s y)) x * ψ s x) =
        ∫ x : UnitAddTorus (Fin d), (κ * deriv (deriv Φ) (θδ s x) * gradNormSq (θδ s) x * ψ s x +
            κ * ψ s x * deriv Φ (θδ s x) * laplacian (θδ s) x) := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [laplacian_comp hΦ_diff hΦ'_diff hθδs.differentiableCoord
          (fun i ↦ (hθδs.coordPartialDeriv i).differentiableCoord i) x]; ring)
    rw [hmul, h0, hrhs, integral_add (f := fun x ↦
        κ * deriv (deriv Φ) (θδ s x) * gradNormSq (θδ s) x * ψ s x)
      (g := fun x ↦ κ * ψ s x * deriv Φ (θδ s x) * laplacian (θδ s) x)
      (integrable_of_continuous_rn hcont1) (integrable_of_continuous_rn hcont2)]
  have htm_i : Integrable (fun x ↦ Φ (θδ s x) * timeDeriv ψ s x) volume :=
    integrable_of_continuous_rn
      (hΦθδ_cont.mul (ht_cont.comp ((continuous_const (y := s)).prodMk continuous_id)))
  have hadv_i : Integrable (fun x ↦ Φ (θδ s x) * dotGrad (u s) (ψ s) x) volume :=
    integrable_of_continuous_rn (hΦθδ_cont.mul (continuous_finsetSum _ fun i _ ↦
      (hu_sm i).continuous.mul (hψs.coordPartialDeriv i).continuous))
  have hlap_i : Integrable (fun x ↦ κ * Φ (θδ s x) * laplacian (ψ s) x) volume :=
    integrable_of_continuous_rn ((continuous_const.mul hΦθδ_cont).mul
      (continuous_finsetSum _ fun i _ ↦ ((hψs.coordPartialDeriv i).coordPartialDeriv i).continuous))
  have hcomm1_i : Integrable
      (fun x ↦ ψ s x * deriv Φ (θδ s x) * dotGrad (u s) (θδ s) x) volume :=
    integrable_of_continuous_rn ((hψs.continuous.mul (hΦ'_cont.comp hθδs.continuous)).mul
      (continuous_finsetSum _ fun i _ ↦
        (hu_sm i).continuous.mul (hθδs.coordPartialDeriv i).continuous))
  have hcomm2_i : Integrable (fun x ↦
      ψ s x * deriv Φ (θδ s x) * periodicMollify δ (dotGrad (u s) (θ s)) x) volume :=
    integrable_of_continuous_rn ((hψs.continuous.mul
      (hΦ'_cont.comp hθδs.continuous)).mul (isSmoothTorus_periodicMollify δ hdgs).continuous)
  have hL : (∫ x : UnitAddTorus (Fin d),
      (timeDeriv ψ s x * Φ (θδ s x) + ψ s x * deriv Φ (θδ s x) * mollifiedTimeRate δ κ u θ s x)) =
      (∫ x : UnitAddTorus (Fin d), Φ (θδ s x) * timeDeriv ψ s x) - (∫ x : UnitAddTorus (Fin d),
        ψ s x * deriv Φ (θδ s x) * periodicMollify δ (dotGrad (u s) (θ s)) x) +
        (∫ x : UnitAddTorus (Fin d), κ * ψ s x * deriv Φ (θδ s x) * laplacian (θδ s) x) := by
    rw [show (fun x : UnitAddTorus (Fin d) ↦ timeDeriv ψ s x * Φ (θδ s x) +
          ψ s x * deriv Φ (θδ s x) * mollifiedTimeRate δ κ u θ s x) = fun x ↦
        (Φ (θδ s x) * timeDeriv ψ s x -
          ψ s x * deriv Φ (θδ s x) * periodicMollify δ (dotGrad (u s) (θ s)) x) +
          κ * ψ s x * deriv Φ (θδ s x) * laplacian (θδ s) x from
        funext fun x ↦ by rw [mollifiedTimeRate_def]; ring,
      integral_add (f := fun x ↦ Φ (θδ s x) * timeDeriv ψ s x -
          ψ s x * deriv Φ (θδ s x) * periodicMollify δ (dotGrad (u s) (θ s)) x)
        (g := fun x ↦ κ * ψ s x * deriv Φ (θδ s x) * laplacian (θδ s) x)
        (htm_i.sub hcomm2_i) (integrable_of_continuous_rn hcont2), integral_sub htm_i hcomm2_i]
  have hR1 : (∫ x : UnitAddTorus (Fin d), renormIntegrand κ u Φ ψ θδ s x) =
      ((∫ x : UnitAddTorus (Fin d), Φ (θδ s x) * timeDeriv ψ s x) +
        (∫ x : UnitAddTorus (Fin d), Φ (θδ s x) * dotGrad (u s) (ψ s) x) +
        (∫ x : UnitAddTorus (Fin d), κ * Φ (θδ s x) * laplacian (ψ s) x)) -
        (∫ x : UnitAddTorus (Fin d),
          κ * deriv (deriv Φ) (θδ s x) * gradNormSq (θδ s) x * ψ s x) := by
    change (∫ x : UnitAddTorus (Fin d), (Φ (θδ s x) * timeDeriv ψ s x +
        Φ (θδ s x) * dotGrad (u s) (ψ s) x + κ * Φ (θδ s x) * laplacian (ψ s) x) -
        κ * deriv (deriv Φ) (θδ s x) * gradNormSq (θδ s) x * ψ s x) = _
    rw [integral_sub (f := fun x ↦ Φ (θδ s x) * timeDeriv ψ s x +
        Φ (θδ s x) * dotGrad (u s) (ψ s) x + κ * Φ (θδ s x) * laplacian (ψ s) x)
        (g := fun x ↦ κ * deriv (deriv Φ) (θδ s x) * gradNormSq (θδ s) x * ψ s x)
        ((htm_i.add hadv_i).add hlap_i) (integrable_of_continuous_rn hcont1),
      integral_add (f := fun x ↦ Φ (θδ s x) * timeDeriv ψ s x + Φ (θδ s x) * dotGrad (u s) (ψ s) x)
        (g := fun x ↦ κ * Φ (θδ s x) * laplacian (ψ s) x) (htm_i.add hadv_i) hlap_i,
      integral_add htm_i hadv_i]
  have hR2 : (∫ x : UnitAddTorus (Fin d), mollCommutator δ u Φ ψ θ s x) =
      (∫ x : UnitAddTorus (Fin d), ψ s x * deriv Φ (θδ s x) * dotGrad (u s) (θδ s) x) -
        (∫ x : UnitAddTorus (Fin d),
          ψ s x * deriv Φ (θδ s x) * periodicMollify δ (dotGrad (u s) (θ s)) x) := by
    rw [show mollCommutator δ u Φ ψ θ s = fun x ↦
        ψ s x * deriv Φ (θδ s x) * dotGrad (u s) (θδ s) x -
          ψ s x * deriv Φ (θδ s x) * periodicMollify δ (dotGrad (u s) (θ s)) x from
      funext fun _ ↦ by dsimp [mollCommutator]; ring, integral_sub hcomm1_i hcomm2_i]
  linarith

private lemma mollified_renorm_eq_zero {d : ℕ} {T κ : ℝ} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume) {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {C₁ C₂ : ℝ} (hΦ' : ∀ y : ℝ, |deriv Φ y| ≤ C₁) (hΦ'' : ∀ y : ℝ, |deriv (deriv Φ) y| ≤ C₂)
    (δ : ℝ) :
    (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
        renormIntegrand κ u Φ ψ (fun t ↦ periodicMollify δ (θ t)) s x) +
      (∫ x : UnitAddTorus (Fin d), Φ (periodicMollify δ θ₀ x) * ψ 0 x) +
      (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), mollCommutator δ u Φ ψ θ s x) = 0 := by
  let Y : ℝ → UnitAddTorus (Fin d) → ℝ := mollifiedTimePrimitive δ κ u θ₀ θ
  let θδ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s ↦ periodicMollify δ (θ s)
  obtain ⟨hΦ_diff, _, _, _⟩ := contDiff_two_deriv_props hΦ
  obtain ⟨hrate_int, hae_eq⟩ := ae_periodicMollify_eq_mollifiedTimePrimitive
    hT hu hu_div (hθ₀.integrable one_le_two) hsol δ
  have hψ_cd := (isMacroTestFunction_iff.mp hψ).1
  let H : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    timeDeriv ψ s x * Φ (Y s x) + ψ s x * deriv Φ (Y s x) * mollifiedTimeRate δ κ u θ s x
  let H' : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    timeDeriv ψ s x * Φ (θδ s x) + ψ s x * deriv Φ (θδ s x) * mollifiedTimeRate δ κ u θ s x
  have hchain : ∀ x : UnitAddTorus (Fin d),
      ψ 0 x * Φ (periodicMollify δ θ₀ x) + ∫ s in (0 : ℝ)..T, H s x = 0 := fun x ↦ by
    obtain ⟨x₀, hx₀⟩ := surjective_mk x
    let Ψ : ℝ → ℝ → ℝ := fun s y ↦ ψ s x * Φ y
    have hψx_cd : ContDiff ℝ 1 (fun s : ℝ ↦ ψ s x) := by
      rw [show (fun s : ℝ ↦ ψ s x) = (fun p : ℝ × (Fin d → ℝ) ↦ ψ p.1 (mk p.2)) ∘
          fun s : ℝ ↦ (s, x₀) from funext fun s ↦ by simp [hx₀]]
      exact (hψ_cd.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
    have hΨ_cd : ContDiff ℝ 1 (Function.uncurry Ψ) :=
      (hψx_cd.comp contDiff_fst).mul ((hΦ.of_le (by simp)).comp contDiff_snd)
    have hcomp := (comp_time_primitive_eq_add_integral hT.le hΨ_cd (periodicMollify δ θ₀ x)
      (hrate_int x) (Set.right_mem_Icc.mpr hT.le)).2
    have hY_eq : ∀ s : ℝ, periodicMollify δ θ₀ x +
        (∫ r in (0 : ℝ)..s, mollifiedTimeRate δ κ u θ r x) = Y s x :=
      fun s ↦ (mollifiedTimePrimitive_def δ κ u θ₀ θ s x).symm
    simp only [hY_eq, show Ψ T (Y T x) = 0 from by simp [Ψ, hψ.apply_terminal_eq_zero x],
      show ∀ s : ℝ, deriv (fun r ↦ Ψ r (Y s x)) s = timeDeriv ψ s x * Φ (Y s x) from fun s ↦
        ((differentiableAt_time_of_contDiff_lift hψ_cd s x).hasDerivAt.mul_const (Φ (Y s x))).deriv,
      show ∀ s : ℝ, deriv (Ψ s) (Y s x) = ψ s x * deriv Φ (Y s x) from fun s ↦
        ((hΦ_diff (Y s x)).hasDerivAt.const_mul (ψ s x)).deriv] at hcomp
    exact hcomp.symm
  obtain ⟨hR_int, hComm_int, hH'_int⟩ := integrable_mollified_pieces hu hψ hsol hΦ hΦ' hΦ'' δ
  have hH_int : Integrable (Function.uncurry H) (stMeasure d T) :=
    hH'_int.congr ((Measure.quasiMeasurePreserving_fst.ae hae_eq).mono fun p hp ↦ by
      change H' p.1 p.2 = H p.1 p.2; dsimp only [H, H', θδ, Y]; rw [← hp p.2])
  have hinit_moll_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ψ 0 x * Φ (periodicMollify δ θ₀ x)) volume :=
    integrable_of_continuous_rn ((hψ.isSmoothTorus_slice 0).continuous.mul
      (hΦ.continuous.comp (isSmoothTorus_periodicMollify δ (hθ₀.integrable one_le_two)).continuous))
  have hzero : (∫ x : UnitAddTorus (Fin d), ψ 0 x * Φ (periodicMollify δ θ₀ x)) +
      (∫ x : UnitAddTorus (Fin d), ∫ s in (0 : ℝ)..T, H s x) = 0 := by
    have hsum_zero : (∫ x : UnitAddTorus (Fin d),
        (ψ 0 x * Φ (periodicMollify δ θ₀ x) + ∫ s in (0 : ℝ)..T, H s x)) = 0 := by
      simp_rw [hchain, integral_zero]
    rwa [integral_add hinit_moll_int (by
      simp_rw [intervalIntegral.integral_of_le hT.le]; exact hH_int.integral_prod_right)]
      at hsum_zero
  have hswap : (∫ x : UnitAddTorus (Fin d), ∫ s in (0 : ℝ)..T, H s x) =
      ∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), H s x := by
    simp_rw [intervalIntegral.integral_of_le hT.le]
    exact (MeasureTheory.integral_integral_swap hH_int).symm
  have hcongr : (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), H s x) =
      ∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), H' s x := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact integral_congr_ae (hae_eq.mono fun s hs ↦ integral_congr_ae
      (Eventually.of_forall fun x ↦ by simp [H, H', θδ, Y, hs x]))
  have hsplit : (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), H' s x) =
      (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), renormIntegrand κ u Φ ψ θδ s x) +
        (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), mollCommutator δ u Φ ψ θ s x) := by
    have hR_ivl : IntervalIntegrable
        (fun s ↦ ∫ x : UnitAddTorus (Fin d), renormIntegrand κ u Φ ψ θδ s x) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hR_int.integral_prod_left
    have hComm_ivl : IntervalIntegrable
        (fun s ↦ ∫ x : UnitAddTorus (Fin d), mollCommutator δ u Φ ψ θ s x) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hComm_int.integral_prod_left
    rw [← intervalIntegral.integral_add hR_ivl hComm_ivl,
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact integral_congr_ae (ae_slice_mollified_renorm_ibp hu hu_div hψ hsol hΦ δ)
  have hinit_comm : (∫ x : UnitAddTorus (Fin d), ψ 0 x * Φ (periodicMollify δ θ₀ x)) =
      ∫ x : UnitAddTorus (Fin d), Φ (periodicMollify δ θ₀ x) * ψ 0 x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  linarith

private lemma tendsto_init_mollify {d : ℕ} {T : ℝ} {ψ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hψ : IsMacroTestFunction T ψ) {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) {C₁ : ℝ} (hΦ' : ∀ y : ℝ, |deriv Φ y| ≤ C₁)
    (hinit_0 : Integrable (fun x : UnitAddTorus (Fin d) ↦ Φ (θ₀ x) * ψ 0 x) volume)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k : ℕ, 0 < δ k) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ ∫ x : UnitAddTorus (Fin d), Φ (periodicMollify (δ k) θ₀ x) * ψ 0 x)
      atTop (nhds (∫ x : UnitAddTorus (Fin d), Φ (θ₀ x) * ψ 0 x)) := by
  obtain ⟨hΦ_diff, _, _, _⟩ := contDiff_two_deriv_props hΦ
  obtain ⟨hΦ_lip, _⟩ := lipschitz_and_linear_bound_of_deriv_bound hΦ_diff hΦ'
  obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hψ.isSmoothTorus_slice 0).continuous.continuousOn
  have hθ₀_int := hθ₀.integrable one_le_two
  have h_diff_lp : ∀ k : ℕ, MemLp (fun x : UnitAddTorus (Fin d) ↦
      periodicMollify (δ k) θ₀ x - θ₀ x) 2 volume := fun k ↦
    ((isSmoothTorus_periodicMollify (δ k) hθ₀_int).memLp 2).sub hθ₀
  have hl2 : Tendsto (fun k : ℕ ↦
      ∫ x : UnitAddTorus (Fin d), (periodicMollify (δ k) θ₀ x - θ₀ x) ^ 2) atTop (nhds 0) := by
    simpa only [Function.comp_def, l2NormSq_def] using (tendsto_l2NormSq_periodicMollify_sub_zero
      hθ₀).comp (tendsto_nhdsWithin_iff.mpr ⟨hδ_lim, Eventually.of_forall hδ_pos⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
    simpa only [mul_zero] using
      (tendsto_integral_abs_of_tendsto_integral_sq h_diff_lp hl2).const_mul (max M0 0 * max C₁ 0))
  have hinit_k : Integrable (fun x : UnitAddTorus (Fin d) ↦
      Φ (periodicMollify (δ k) θ₀ x) * ψ 0 x) volume :=
    integrable_of_continuous_rn
      ((hΦ.continuous.comp (isSmoothTorus_periodicMollify (δ k) hθ₀_int).continuous).mul
        (hψ.isSmoothTorus_slice 0).continuous)
  rw [← integral_sub hinit_k hinit_0]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hinit_k.sub hinit_0).norm
    (((h_diff_lp k).integrable one_le_two).abs.const_mul _) fun x ↦ by
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm]
      exact (mul_le_mul ((hM0 x (Set.mem_univ x)).trans (le_max_left _ _))
        (hΦ_lip _ _) (abs_nonneg _) (le_max_right _ _)).trans_eq (by ring)).trans_eq
    (integral_const_mul _ _))

private lemma tendsto_commutator_mollify_zero {d : ℕ} {T κ : ℝ} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {C₁ C₂ : ℝ} (hΦ' : ∀ y : ℝ, |deriv Φ y| ≤ C₁) (hΦ'' : ∀ y : ℝ, |deriv (deriv Φ) y| ≤ C₂)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k : ℕ, 0 < δ k) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ ∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
        mollCommutator (δ k) u Φ ψ θ s x) atTop (nhds 0) := by
  obtain ⟨_, U, _, hU_ae⟩ := velocity_spacetime_meas_and_bound hu
  obtain ⟨hψ_cont, _, _, _⟩ := test_functions_continuous_and_bounds hψ
  obtain ⟨Mψ, hMψ0, hMψ⟩ := ae_bound_of_continuous_on_prod hψ_cont
  have hgrad_lp := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.2.1
  have hdg_lp := memLp_dotGrad_spacetime hu hsol
  let bound : ℕ → ℝ := fun k ↦ (Mψ * max C₁ 0) * ((∑ i : Fin d, U *
    ∫ p : ℝ × UnitAddTorus (Fin d), |periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
      coordPartialDeriv i (θ p.1) p.2| ∂stMeasure d T) + ∫ p : ℝ × UnitAddTorus (Fin d),
    |periodicMollify (δ k) (dotGrad (u p.1) (θ p.1)) p.2 - dotGrad (u p.1) (θ p.1) p.2|
    ∂stMeasure d T)
  have hbound_lim : Tendsto bound atTop (nhds 0) := by
    have hsum0 : Tendsto (fun k : ℕ ↦ ∑ i : Fin d, U * ∫ p : ℝ × UnitAddTorus (Fin d),
        |periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 - coordPartialDeriv i (θ p.1) p.2|
        ∂stMeasure d T) atTop (nhds (∑ _i : Fin d, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ by
        simpa only [mul_zero] using
          (tendsto_integral_abs_periodicMollify_sub hT (hgrad_lp i) hδ_pos hδ_lim).const_mul U
    rw [Finset.sum_const_zero] at hsum0
    simpa only [add_zero, mul_zero] using
      (hsum0.add (tendsto_integral_abs_periodicMollify_sub hT hdg_lp hδ_pos hδ_lim)).const_mul
        (Mψ * max C₁ 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound_lim
  have hComm_int := (integrable_mollified_pieces hu hψ hsol hΦ hΦ' hΦ'' (δ k)).2.1
  have hprod_eq : (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
      mollCommutator (δ k) u Φ ψ θ s x) = ∫ p : ℝ × UnitAddTorus (Fin d),
        Function.uncurry (mollCommutator (δ k) u Φ ψ θ) p ∂stMeasure d T := by
    rw [intervalIntegral.integral_of_le hT.le]; exact (integral_prod _ hComm_int).symm
  rw [hprod_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ᵐ p ∂stMeasure d T, ‖mollCommutator (δ k) u Φ ψ θ p.1 p.2‖ ≤ (Mψ * max C₁ 0) *
      ((∑ i : Fin d, U * |periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
        coordPartialDeriv i (θ p.1) p.2|) + |periodicMollify (δ k) (dotGrad (u p.1) (θ p.1)) p.2 -
          dotGrad (u p.1) (θ p.1) p.2|) := by
    filter_upwards [hMψ, hU_ae, ae_coordPartialDeriv_periodicMollify_prod hsol (δ k)]
      with p hpM hpU hpd
    rw [Real.norm_eq_abs, mollCommutator, abs_mul, abs_mul]
    have hcoeff : |ψ p.1 p.2| * |deriv Φ (periodicMollify (δ k) (θ p.1) p.2)| ≤ Mψ * max C₁ 0 :=
      mul_le_mul hpM ((hΦ' (periodicMollify (δ k) (θ p.1) p.2)).trans (le_max_left C₁ 0))
        (abs_nonneg _) hMψ0
    have hdiff_eq : dotGrad (u p.1) (periodicMollify (δ k) (θ p.1)) p.2 -
        periodicMollify (δ k) (dotGrad (u p.1) (θ p.1)) p.2 =
        (∑ i : Fin d, u p.1 p.2 i * (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
          coordPartialDeriv i (θ p.1) p.2)) -
        (periodicMollify (δ k) (dotGrad (u p.1) (θ p.1)) p.2 - dotGrad (u p.1) (θ p.1) p.2) := by
      simp only [dotGrad_def, hpd, mul_sub, Finset.sum_sub_distrib]; ring
    have hdiff_le : |dotGrad (u p.1) (periodicMollify (δ k) (θ p.1)) p.2 -
        periodicMollify (δ k) (dotGrad (u p.1) (θ p.1)) p.2| ≤
        (∑ i : Fin d, U * |periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
          coordPartialDeriv i (θ p.1) p.2|) + |periodicMollify (δ k) (dotGrad (u p.1) (θ p.1)) p.2 -
            dotGrad (u p.1) (θ p.1) p.2| := by
      rw [hdiff_eq]; exact (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hpU i) (abs_nonneg _))) le_rfl)
    exact mul_le_mul hcoeff hdiff_le (abs_nonneg _) (mul_nonneg hMψ0 (le_max_right C₁ 0))
  have h1_i : ∀ i : Fin d, Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ U *
      |periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 - coordPartialDeriv i (θ p.1) p.2|)
      (stMeasure d T) := fun i ↦
    ((((memLp_periodicMollify_spacetime (δ k) (hgrad_lp i)).1).sub
      (hgrad_lp i)).integrable one_le_two).abs.const_mul U
  have h1_int := integrable_finsetSum Finset.univ fun i _ ↦ h1_i i
  have h2_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      |periodicMollify (δ k) (dotGrad (u p.1) (θ p.1)) p.2 - dotGrad (u p.1) (θ p.1) p.2|)
      (stMeasure d T) :=
    ((((memLp_periodicMollify_spacetime (δ k) hdg_lp).1).sub hdg_lp).integrable one_le_two).abs
  have hsum_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      (∑ i : Fin d, U * |periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
        coordPartialDeriv i (θ p.1) p.2|) +
      |periodicMollify (δ k) (dotGrad (u p.1) (θ p.1)) p.2 - dotGrad (u p.1) (θ p.1) p.2|)
      (stMeasure d T) := h1_int.add h2_int
  refine (integral_mono_ae hComm_int.norm (hsum_int.const_mul (Mψ * max C₁ 0)) hpt).trans_eq ?_
  rw [integral_const_mul, integral_add h1_int h2_int,
    integral_finsetSum Finset.univ fun i _ ↦ h1_i i]
  dsimp only [bound]; simp_rw [integral_const_mul]

private lemma tendsto_l1_gradNormSq_diff {d : ℕ} {T κ : ℝ} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {θ₀ : UnitAddTorus (Fin d) → ℝ}
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ} (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k : ℕ, 0 < δ k) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i : Fin d, ∫ p : ℝ × UnitAddTorus (Fin d),
        |(periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
            coordPartialDeriv i (θ p.1) p.2) *
          (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 +
            coordPartialDeriv i (θ p.1) p.2)| ∂stMeasure d T) atTop (nhds 0) := by
  have hgrad_lp := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.2.1
  have hi : ∀ i : Fin d, Tendsto (fun k : ℕ ↦ ∫ p : ℝ × UnitAddTorus (Fin d),
      |(periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 - coordPartialDeriv i (θ p.1) p.2) *
        (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 +
          coordPartialDeriv i (θ p.1) p.2)| ∂stMeasure d T) atTop (nhds 0) := fun i ↦ by
    have hgi_sq : Integrable
        (fun p : ℝ × UnitAddTorus (Fin d) ↦ (coordPartialDeriv i (θ p.1) p.2) ^ 2)
        (stMeasure d T) :=
      (memLp_two_iff_integrable_sq (hgrad_lp i).aestronglyMeasurable).mp (hgrad_lp i)
    let B : ℝ := 4 * ∫ p : ℝ × UnitAddTorus (Fin d), (coordPartialDeriv i (θ p.1) p.2) ^ 2
      ∂stMeasure d T
    have hB : ∀ k : ℕ, (∫ p : ℝ × UnitAddTorus (Fin d),
        (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 +
          coordPartialDeriv i (θ p.1) p.2) ^ 2 ∂stMeasure d T) ≤ B := fun k ↦ by
      obtain ⟨hm_lp, hm_le⟩ := memLp_periodicMollify_spacetime (δ k) (hgrad_lp i)
      have hm_sq : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
          (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2) ^ 2) (stMeasure d T) :=
        (memLp_two_iff_integrable_sq hm_lp.aestronglyMeasurable).mp hm_lp
      have hsum_lp := hm_lp.add (hgrad_lp i)
      have hsum_sq := (memLp_two_iff_integrable_sq hsum_lp.aestronglyMeasurable).mp hsum_lp
      calc (∫ p : ℝ × UnitAddTorus (Fin d),
            (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 +
            coordPartialDeriv i (θ p.1) p.2) ^ 2 ∂stMeasure d T)
          ≤ ∫ p : ℝ × UnitAddTorus (Fin d), (2 * (periodicMollify (δ k)
              (coordPartialDeriv i (θ p.1)) p.2) ^ 2 + 2 * (coordPartialDeriv i (θ p.1) p.2) ^ 2)
              ∂stMeasure d T :=
            integral_mono hsum_sq ((hm_sq.const_mul 2).add (hgi_sq.const_mul 2)) fun p ↦ by
              nlinarith [sq_nonneg (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
                coordPartialDeriv i (θ p.1) p.2)]
        _ = 2 * (∫ p : ℝ × UnitAddTorus (Fin d), (periodicMollify (δ k)
              (coordPartialDeriv i (θ p.1)) p.2) ^ 2 ∂stMeasure d T) +
              2 * (∫ p : ℝ × UnitAddTorus (Fin d), (coordPartialDeriv i (θ p.1) p.2) ^ 2
                ∂stMeasure d T) := by
            rw [integral_add (hm_sq.const_mul 2) (hgi_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (∫ p : ℝ × UnitAddTorus (Fin d), (coordPartialDeriv i (θ p.1) p.2) ^ 2
              ∂stMeasure d T) + 2 * (∫ p : ℝ × UnitAddTorus (Fin d),
              (coordPartialDeriv i (θ p.1) p.2) ^ 2 ∂stMeasure d T) :=
            add_le_add (mul_le_mul_of_nonneg_left hm_le (by norm_num)) le_rfl
        _ = B := by dsimp only [B]; ring
    exact tendsto_integral_abs_mul_of_tendsto_l2
      (fun k ↦ ((memLp_periodicMollify_spacetime (δ k) (hgrad_lp i)).1).sub (hgrad_lp i))
      (fun k ↦ ((memLp_periodicMollify_spacetime (δ k) (hgrad_lp i)).1).add (hgrad_lp i))
      (tendsto_integral_sq_periodicMollify_sub hT (hgrad_lp i) hδ_pos hδ_lim)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)) hB
  have hsum0 := tendsto_finsetSum Finset.univ fun i _ ↦ hi i
  rwa [Finset.sum_const_zero] at hsum0

private lemma integrable_and_tendsto_diffD2 {d : ℕ} {T κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {ψ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hψ : IsMacroTestFunction T ψ) {θ₀ : UnitAddTorus (Fin d) → ℝ}
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ} (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) {C₂ : ℝ} (hΦ'' : ∀ y : ℝ, |deriv (deriv Φ) y| ≤ C₂)
    {δ : ℕ → ℝ} (hae_conv : ∀ᵐ p ∂stMeasure d T,
      Tendsto (fun k : ℕ ↦ periodicMollify (δ k) (θ p.1) p.2) atTop (nhds (θ p.1 p.2))) :
    let F : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ := fun k p ↦
      -(κ * (deriv (deriv Φ) (periodicMollify (δ k) (θ p.1) p.2) -
        deriv (deriv Φ) (θ p.1 p.2)) * gradNormSq (θ p.1) p.2 * ψ p.1 p.2)
    (∀ k : ℕ, Integrable (F k) (stMeasure d T)) ∧
      Tendsto (fun k : ℕ ↦ ∫ p : ℝ × UnitAddTorus (Fin d), F k p ∂stMeasure d T)
        atTop (nhds 0) := by
  intro F
  obtain ⟨_, _, _, hΦ''_cont⟩ := contDiff_two_deriv_props hΦ
  obtain ⟨hψ_cont, _, _, _⟩ := test_functions_continuous_and_bounds hψ
  obtain ⟨Mψ, _, hMψ⟩ := ae_bound_of_continuous_on_prod hψ_cont
  have hgradSq_int := integrable_gradNormSq_target hsol
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (F k) (stMeasure d T) := fun k ↦
    (((((hΦ''_cont.comp_aestronglyMeasurable (memLp_periodicMollify_spacetime (δ k)
      hsol.memLp_two_spacetime).1.aestronglyMeasurable).sub
      (hΦ''_cont.comp_aestronglyMeasurable
        hsol.memLp_two_spacetime.aestronglyMeasurable)).const_mul κ).mul
      hgradSq_int.aestronglyMeasurable).mul hψ_cont.aestronglyMeasurable).neg
  have hpt : ∀ k : ℕ, ∀ᵐ p ∂stMeasure d T,
      ‖F k p‖ ≤ (2 * |κ| * max C₂ 0 * Mψ) * gradNormSq (θ p.1) p.2 := fun k ↦ by
    filter_upwards [hMψ] with p hpM
    dsimp only [F]; rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul]
    have hd2 : |deriv (deriv Φ) (periodicMollify (δ k) (θ p.1) p.2) -
        deriv (deriv Φ) (θ p.1 p.2)| ≤ 2 * max C₂ 0 := (abs_sub _ _).trans (by
      linarith [(hΦ'' (periodicMollify (δ k) (θ p.1) p.2)).trans (le_max_left C₂ 0),
        (hΦ'' (θ p.1 p.2)).trans (le_max_left C₂ 0)])
    have hgs_nn := gradNormSq_nonneg (θ p.1) p.2
    rw [abs_of_nonneg hgs_nn]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (abs_nonneg κ))
      hgs_nn) hpM (abs_nonneg _)
      (mul_nonneg (mul_nonneg (abs_nonneg κ) (by positivity)) hgs_nn)).trans_eq (by ring)
  refine ⟨fun k ↦ (hgradSq_int.const_mul _).mono' (hmeas k) (hpt k), ?_⟩
  rw [show (0 : ℝ) = ∫ _ : ℝ × UnitAddTorus (Fin d), (0 : ℝ) ∂stMeasure d T from by simp]
  refine tendsto_integral_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : ℝ))
    (fun p ↦ (2 * |κ| * max C₂ 0 * Mψ) * gradNormSq (θ p.1) p.2) hmeas
    (hgradSq_int.const_mul _) hpt ?_
  filter_upwards [hae_conv] with p hp
  have hsub0 : Tendsto (fun k : ℕ ↦ deriv (deriv Φ) (periodicMollify (δ k) (θ p.1) p.2) -
      deriv (deriv Φ) (θ p.1 p.2)) atTop (nhds 0) := by
    simpa only [Function.comp_def, sub_self] using ((hΦ''_cont.tendsto (θ p.1 p.2)).comp hp).sub
      (tendsto_const_nhds (x := deriv (deriv Φ) (θ p.1 p.2)))
  simpa only [mul_zero, zero_mul, neg_zero] using
    (((hsub0.const_mul κ).mul_const _).mul_const _).neg

private lemma tendsto_renormIntegrand_mollify {d : ℕ} {T κ : ℝ} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume) {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {C₁ C₂ : ℝ} (hΦ' : ∀ y : ℝ, |deriv Φ y| ≤ C₁) (hΦ'' : ∀ y : ℝ, |deriv (deriv Φ) y| ≤ C₂)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (hae_conv : ∀ᵐ p ∂stMeasure d T,
      Tendsto (fun k : ℕ ↦ periodicMollify (((ns k : ℝ) + 1)⁻¹) (θ p.1) p.2)
        atTop (nhds (θ p.1 p.2))) :
    Tendsto (fun k : ℕ ↦ ∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
        renormIntegrand κ u Φ ψ (fun t ↦ periodicMollify (((ns k : ℝ) + 1)⁻¹) (θ t)) s x)
      atTop (nhds (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
        renormIntegrand κ u Φ ψ θ s x)) := by
  let δ : ℕ → ℝ := fun k ↦ ((ns k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by positivity
  have hδ_lim : Tendsto δ atTop (nhds 0) := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).comp
    hns.tendsto_atTop
  obtain ⟨hΦ_diff, _, _, _⟩ := contDiff_two_deriv_props hΦ
  obtain ⟨hΦ_lip, _⟩ := lipschitz_and_linear_bound_of_deriv_bound hΦ_diff hΦ'
  obtain ⟨hψ_cont, _, _, _⟩ := test_functions_continuous_and_bounds hψ
  obtain ⟨Mψ, hMψ0, hMψ⟩ := ae_bound_of_continuous_on_prod hψ_cont
  obtain ⟨hw_m, Mw, _, hMw⟩ := test_flux_weight_meas_and_bound κ hu hψ
  have hR0_int := (integrable_renormIntegrand_target hu hψ hθ₀ hsol hΦ hΦ' hΦ'').1
  have hgrad_lp := (isWeakEnergyAdvectionDiffusionSolution_iff.mp hsol).2.2.2.1
  let diffFlux : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ := fun k p ↦
    (Φ (periodicMollify (δ k) (θ p.1) p.2) - Φ (θ p.1 p.2)) *
      (timeDeriv ψ p.1 p.2 + dotGrad (u p.1) (ψ p.1) p.2 + κ * laplacian (ψ p.1) p.2)
  let diffGrad : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ := fun k p ↦
    -(κ * deriv (deriv Φ) (periodicMollify (δ k) (θ p.1) p.2) *
      (gradNormSq (periodicMollify (δ k) (θ p.1)) p.2 - gradNormSq (θ p.1) p.2) * ψ p.1 p.2)
  let diffD2 : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ := fun k p ↦
    -(κ * (deriv (deriv Φ) (periodicMollify (δ k) (θ p.1) p.2) -
      deriv (deriv Φ) (θ p.1 p.2)) * gradNormSq (θ p.1) p.2 * ψ p.1 p.2)
  have hdiffD2_int := (integrable_and_tendsto_diffD2 hψ hsol hΦ hΦ'' hae_conv).1
  have hlim_d2 := (integrable_and_tendsto_diffD2 hψ hsol hΦ hΦ'' hae_conv).2
  have hpt_flux : ∀ k : ℕ, ∀ᵐ p ∂stMeasure d T, ‖diffFlux k p‖ ≤
      (max C₁ 0 * Mw) * |periodicMollify (δ k) (θ p.1) p.2 - θ p.1 p.2| := fun k ↦
    hMw.mono fun p hpw ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hΦ_lip _ _) hpw (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hrhs_flux : ∀ k : ℕ, Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
      (max C₁ 0 * Mw) * |periodicMollify (δ k) (θ p.1) p.2 - θ p.1 p.2|) (stMeasure d T) :=
    fun k ↦ ((((memLp_periodicMollify_spacetime (δ k) hsol.memLp_two_spacetime).1).sub
      hsol.memLp_two_spacetime).integrable one_le_two).abs.const_mul _
  have hdiffFlux_int : ∀ k : ℕ, Integrable (diffFlux k) (stMeasure d T) := fun k ↦
    (hrhs_flux k).mono' (((hΦ.continuous.comp_aestronglyMeasurable (memLp_periodicMollify_spacetime
      (δ k) hsol.memLp_two_spacetime).1.aestronglyMeasurable).sub
      (hΦ.continuous.comp_aestronglyMeasurable hsol.memLp_two_spacetime.aestronglyMeasurable)).mul
      hw_m) (hpt_flux k)
  have hdiffGrad_int : ∀ k : ℕ, Integrable (diffGrad k) (stMeasure d T) := fun k ↦ by
    have hRk_int := (integrable_mollified_pieces hu hψ hsol hΦ hΦ' hΦ'' (δ k)).1
    rw [show diffGrad k = fun p ↦ (Function.uncurry (renormIntegrand κ u Φ ψ
        (fun t ↦ periodicMollify (δ k) (θ t))) p -
        Function.uncurry (renormIntegrand κ u Φ ψ θ) p) - diffFlux k p - diffD2 k p from by
      ext p; dsimp only [Function.uncurry_def, renormIntegrand, diffFlux, diffGrad, diffD2]; ring]
    exact ((hRk_int.sub hR0_int).sub (hdiffFlux_int k)).sub (hdiffD2_int k)
  have hlim_flux : Tendsto (fun k ↦ ∫ p, diffFlux k p ∂stMeasure d T) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_integral_le_integral_norm _).trans ((integral_mono_ae
        (hdiffFlux_int k).norm (hrhs_flux k) (hpt_flux k)).trans_eq (integral_const_mul _ _)))
      (by simpa only [mul_zero] using (tendsto_integral_abs_periodicMollify_sub hT
        hsol.memLp_two_spacetime hδ_pos hδ_lim).const_mul (max C₁ 0 * Mw))
  have hlim_grad : Tendsto (fun k ↦ ∫ p, diffGrad k p ∂stMeasure d T) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (norm_integral_le_integral_norm _).trans
      ?_) (by simpa only [mul_zero] using
      (tendsto_l1_gradNormSq_diff hT hsol hδ_pos hδ_lim).const_mul (|κ| * max C₂ 0 * Mψ))
    have hgi_int : ∀ i : Fin d, Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
        |(periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
            coordPartialDeriv i (θ p.1) p.2) *
          (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 +
            coordPartialDeriv i (θ p.1) p.2)|) (stMeasure d T) := fun i ↦
      integrable_abs_mul_of_memLp_two
        (((memLp_periodicMollify_spacetime (δ k) (hgrad_lp i)).1).sub (hgrad_lp i))
        (((memLp_periodicMollify_spacetime (δ k) (hgrad_lp i)).1).add (hgrad_lp i))
    have hpt_grad : ∀ᵐ p ∂stMeasure d T, ‖diffGrad k p‖ ≤ (|κ| * max C₂ 0 * Mψ) *
        ∑ i : Fin d, |(periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
            coordPartialDeriv i (θ p.1) p.2) *
          (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 +
            coordPartialDeriv i (θ p.1) p.2)| := by
      filter_upwards [hMψ, ae_coordPartialDeriv_periodicMollify_prod hsol (δ k)] with p hpψ hp
      dsimp only [diffGrad]; rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul]
      have hcoeff := mul_le_mul (mul_le_mul_of_nonneg_left
        ((hΦ'' (periodicMollify (δ k) (θ p.1) p.2)).trans (le_max_left C₂ 0)) (abs_nonneg κ))
        hpψ (abs_nonneg _) (mul_nonneg (abs_nonneg κ) (le_max_right C₂ 0))
      have hgs : |gradNormSq (periodicMollify (δ k) (θ p.1)) p.2 - gradNormSq (θ p.1) p.2| ≤
          ∑ i : Fin d, |(periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
              coordPartialDeriv i (θ p.1) p.2) *
            (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 +
              coordPartialDeriv i (θ p.1) p.2)| := by
        rw [show gradNormSq (periodicMollify (δ k) (θ p.1)) p.2 - gradNormSq (θ p.1) p.2 =
            ∑ i : Fin d, (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 -
                coordPartialDeriv i (θ p.1) p.2) *
              (periodicMollify (δ k) (coordPartialDeriv i (θ p.1)) p.2 +
                coordPartialDeriv i (θ p.1) p.2) from by
          simp only [gradNormSq_def, hp, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring]
        exact Finset.abs_sum_le_sum_abs _ _
      calc |κ| * |deriv (deriv Φ) (periodicMollify (δ k) (θ p.1) p.2)| *
              |gradNormSq (periodicMollify (δ k) (θ p.1)) p.2 - gradNormSq (θ p.1) p.2| *
              |ψ p.1 p.2|
          = (|κ| * |deriv (deriv Φ) (periodicMollify (δ k) (θ p.1) p.2)| * |ψ p.1 p.2|) *
              |gradNormSq (periodicMollify (δ k) (θ p.1)) p.2 - gradNormSq (θ p.1) p.2| := by ring
        _ ≤ _ := mul_le_mul hcoeff hgs (abs_nonneg _)
            (mul_nonneg (mul_nonneg (abs_nonneg κ) (le_max_right C₂ 0)) hMψ0)
    refine (integral_mono_ae (hdiffGrad_int k).norm
      ((integrable_finsetSum Finset.univ fun i _ ↦ hgi_int i).const_mul _) hpt_grad).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hgi_int i]
  have hsum_norm : Tendsto (fun k ↦ ‖(∫ p, diffFlux k p ∂stMeasure d T) +
      (∫ p, diffGrad k p ∂stMeasure d T) + (∫ p, diffD2 k p ∂stMeasure d T)‖) atTop (nhds 0) := by
    simpa only [norm_zero, add_zero] using ((hlim_flux.add hlim_grad).add hlim_d2).norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hsum_norm.congr fun k ↦ ?_
  have hRk_int := (integrable_mollified_pieces hu hψ hsol hΦ hΦ' hΦ'' (δ k)).1
  have hprod_k : (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
      renormIntegrand κ u Φ ψ (fun t ↦ periodicMollify (δ k) (θ t)) s x) =
      ∫ p : ℝ × UnitAddTorus (Fin d), Function.uncurry (renormIntegrand κ u Φ ψ
        (fun t ↦ periodicMollify (δ k) (θ t))) p ∂stMeasure d T := by
    rw [intervalIntegral.integral_of_le hT.le]; exact (integral_prod _ hRk_int).symm
  have hprod_0 : (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), renormIntegrand κ u Φ ψ θ s x) =
      ∫ p : ℝ × UnitAddTorus (Fin d), Function.uncurry (renormIntegrand κ u Φ ψ θ) p
        ∂stMeasure d T := by
    rw [intervalIntegral.integral_of_le hT.le]; exact (integral_prod _ hR0_int).symm
  have hdiff_eq : (∫ p, diffFlux k p ∂stMeasure d T) + (∫ p, diffGrad k p ∂stMeasure d T) +
      (∫ p, diffD2 k p ∂stMeasure d T) =
      ∫ p, (Function.uncurry (renormIntegrand κ u Φ ψ (fun t ↦ periodicMollify (δ k) (θ t))) p -
        Function.uncurry (renormIntegrand κ u Φ ψ θ) p) ∂stMeasure d T := by
    rw [← integral_add (hdiffFlux_int k) (hdiffGrad_int k),
      ← integral_add (f := fun p ↦ diffFlux k p + diffGrad k p)
        ((hdiffFlux_int k).add (hdiffGrad_int k)) (hdiffD2_int k)]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only [Function.uncurry_def, renormIntegrand, diffFlux, diffGrad, diffD2]; ring)
  rw [hdiff_eq, integral_sub hRk_int hR0_int, hprod_k, hprod_0]

end Renormalization

/-- Bounded-derivative $C^2$ renormalization of weak energy advection-diffusion solutions on
`UnitAddTorus (Fin d)` for any $T > 0$, $\kappa \in \mathbb{R}$, bounded velocity `u` that is
almost everywhere smooth and divergence-free on $(0, T]$, initial datum
$\theta_0 \in L^2(\mathbb{T}^d)$, and $\Phi \in C^2(\mathbb{R})$ with globally bounded first and
second derivatives. -/
theorem isWeakRenormalizedSolution_of_isWeakEnergy {d : ℕ} {T κ : ℝ} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    (hu_div : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∀ i : Fin d, IsSmoothTorus (⊤ : ℕ∞) (fun x ↦ u t x i)) ∧ IsDivergenceFree (u t))
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume)
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΦ' : ∃ C₁ : ℝ, ∀ y : ℝ, |deriv Φ y| ≤ C₁)
    (hΦ'' : ∃ C₂ : ℝ, ∀ y : ℝ, |deriv (deriv Φ) y| ≤ C₂) :
    IsWeakRenormalizedSolution T κ u θ₀ Φ θ := by
  rcases hΦ' with ⟨C₁, hC₁⟩; rcases hΦ'' with ⟨C₂, hC₂⟩
  rw [isWeakRenormalizedSolution_iff]
  intro ψ hψ
  obtain ⟨hR_int, hinit_int⟩ := integrable_renormIntegrand_target hu hψ hθ₀ hsol hΦ hC₁ hC₂
  refine ⟨by rw [Set.uIoc_of_le hT.le]; exact hR_int.prod_right_ae,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hR_int.integral_prod_left,
    hinit_int, ?_⟩
  obtain ⟨ns, hns, hae_conv⟩ := exists_seq_tendsto_ae_periodicMollify hT hsol.memLp_two_spacetime
  let δ : ℕ → ℝ := fun k ↦ ((ns k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by positivity
  have hδ_lim : Tendsto δ atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).comp
      hns.tendsto_atTop
  have hsum_lim := ((tendsto_renormIntegrand_mollify hT hu hψ hθ₀ hsol hΦ hC₁ hC₂ hns hae_conv).add
    (tendsto_init_mollify hψ hθ₀ hΦ hC₁ hinit_int hδ_pos hδ_lim)).add
    (tendsto_commutator_mollify_zero hT hu hψ hsol hΦ hC₁ hC₂ hδ_pos hδ_lim)
  have hzero_seq : ∀ k : ℕ,
      (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
        renormIntegrand κ u Φ ψ (fun t ↦ periodicMollify (δ k) (θ t)) s x) +
      (∫ x : UnitAddTorus (Fin d), Φ (periodicMollify (δ k) θ₀ x) * ψ 0 x) +
      (∫ s in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d), mollCommutator (δ k) u Φ ψ θ s x) = 0 :=
    fun k ↦ mollified_renorm_eq_zero hT hu hu_div hψ hθ₀ hsol hΦ hC₁ hC₂ (δ k)
  have heq := tendsto_nhds_unique hsum_lim (tendsto_const_nhds.congr fun k ↦ (hzero_seq k).symm)
  rwa [add_zero] at heq

/-- Bounded-derivative $C^2$ renormalization of weak energy advection-diffusion solutions on
`UnitAddTorus (Fin d)` for admissible singular-time velocities
`IsAdmissibleSingularVelocity τ T α u`, for every $T > 0$, $\kappa \in \mathbb{R}$,
$\theta_0 \in L^2(\mathbb{T}^d)$, and $\Phi \in C^2(\mathbb{R})$ with globally bounded first and
second derivatives. -/
theorem isWeakRenormalizedSolution_of_admissible_isWeakEnergy {d : ℕ} {τ T κ : ℝ}
    {α : ℝ≥0} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : IsAdmissibleSingularVelocity τ T α u)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume)
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΦ' : ∃ C₁ : ℝ, ∀ y : ℝ, |deriv Φ y| ≤ C₁)
    (hΦ'' : ∃ C₂ : ℝ, ∀ y : ℝ, |deriv (deriv Φ) y| ≤ C₂) :
    IsWeakRenormalizedSolution T κ u θ₀ Φ θ :=
  isWeakRenormalizedSolution_of_isWeakEnergy hT (isAdmissibleSingularVelocity_iff.mp hu).2.2.2
    hu.ae_smooth_and_divergenceFree hθ₀ hsol hΦ hΦ' hΦ''

end UnitAddTorus
