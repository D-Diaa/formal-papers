module

public import PaperLib.Analysis.SectorialCalculus.SquareFunction
public import PaperLib.Analysis.SectorialCalculus.UnboundedCalculus

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Calderón Reproducing Formula and McIntosh–Yagi Quadratic Estimates

Develops the Calderón reproducing formula for dense-range sectorial operators on complex Banach
spaces and proves the McIntosh–Yagi quadratic multiplier and square-function equivalence theorems,
including the uniform rotated-ray multiplier estimate for area integral functions.

## Main declarations

- **Calderón reproducing formula**: `tendsto_calderon_integral_apply_smul`,
  `tendsto_calderon_integral_apply`, `tendsto_calderon_inner_eq`,
  `norm_inner_le_mul_squareFunction` (in `LinearPMap.IsSectorialOfAngle`).
- **Uniform rotated-ray multiplier estimate**: `sectorCalc_dilate_mem_domain_unboundedSectorCalc`,
  `unboundedSectorCalc_sectorCalc_dilate_apply`, `exists_lintegral_sectorCalc_mul_rotDilate_le`,
  `exists_lintegral_unboundedSectorCalc_rotDilate_le`.
- **McIntosh–Yagi theorem and bilinear pairing**:
  `exists_lintegral_unboundedSectorCalc_realDilate_le` (`_hilbert`),
  `exists_sectorialSquareFunction_equiv_of_angles` (`exists_sectorialSquareFunction_equiv`,
  `_hilbert`), `exists_dualSectorialSquareFunction_equiv_of_angles` (`_equiv`),
  `exists_norm_inner_le_mul_squareFunction`, `exists_norm_inner_sectorCalc_le_mul_squareFunction`,
  and witness `LinearPMap.diagOneTwoPMap_mcIntoshYagi_witness`.

## Source correspondence

- McIntosh (1986), McIntosh–Yagi (1989), Albrecht–Duong–McIntosh (1996), Haase Ch. 5–7;
  Chen–Sun, arXiv:1207.1174, Section 1.3 Theorem 1.8 (`th:SquareFunctEquiv`) and Section 3
  uniform rotated-ray estimate (lines 494–497).
-/

public section

open Filter MeasureTheory Metric Set Topology
open Complex (HInftyBanachAlg HInftyZeroIdeal openSector bcfZeroExtend sectorRay
  hInftyRealDilate hInftyDilate hInftyRestrict hInftyConjReflect sectorRegularizer)
open scoped ENNReal NNReal InnerProductSpace

/-! ### Private two-sided power, Haar-integral, Cauchy-ray, and Dunford-Fubini helpers -/

section PrivateHelpers

private lemma min_rpow_le_rpow {t s α : ℝ} (ht : 0 < t) (hlo : -s ≤ α) (hhi : α ≤ s) :
    min (t ^ s) (t ^ (-s)) ≤ t ^ α := by
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_ge ht ht1 hhi)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le ht1.le hlo)

private lemma min_rpow_mono_exponent {t s₀ s : ℝ} (ht : 0 < t) (hs₀ : 0 ≤ s₀) (h : s₀ ≤ s) :
    min (t ^ s) (t ^ (-s)) ≤ min (t ^ s₀) (t ^ (-s₀)) :=
  le_min (min_rpow_le_rpow ht (by linarith) h) (min_rpow_le_rpow ht (by linarith) (by linarith))

private lemma min_rpow_mul_product_le {s a b x : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) :
    min ((a * x) ^ s) ((a * x) ^ (-s)) * min ((b * x) ^ s) ((b * x) ^ (-s)) ≤
      min ((a / b) ^ (s / 2)) ((b / a) ^ (s / 2)) *
        min ((Real.sqrt (a * b) * x) ^ (s / 2)) ((Real.sqrt (a * b) * x) ^ (-(s / 2))) := by
  have hax : 0 < a * x := mul_pos ha hx; have hbx : 0 < b * x := mul_pos hb hx
  have hstep : ∀ σ₁ σ₂ : ℝ, σ₁ = 1 ∨ σ₁ = -1 → σ₂ = 1 ∨ σ₂ = -1 →
      min ((a * x) ^ s) ((a * x) ^ (-s)) * min ((b * x) ^ s) ((b * x) ^ (-s)) ≤
        (a / b) ^ (σ₁ * (s / 2)) * (Real.sqrt (a * b) * x) ^ (σ₂ * (s / 2)) := fun σ₁ σ₂ h1 h2 ↦ by
    have hαβ : (-s ≤ σ₁ * (s / 2) + σ₂ * (s / 4) ∧ σ₁ * (s / 2) + σ₂ * (s / 4) ≤ s) ∧
        (-s ≤ -(σ₁ * (s / 2)) + σ₂ * (s / 4) ∧ -(σ₁ * (s / 2)) + σ₂ * (s / 4) ≤ s) := by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine (mul_le_mul (min_rpow_le_rpow hax hαβ.1.1 hαβ.1.2)
      (min_rpow_le_rpow hbx hαβ.2.1 hαβ.2.2) (by positivity) (by positivity)).trans_eq ?_
    have hsqrt : Real.sqrt (a * b) * x = ((a * x) * (b * x)) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show a * x * (b * x) = (a * b) * x ^ 2 by ring,
        Real.mul_rpow (mul_pos ha hb).le (sq_nonneg x), ← Real.rpow_two x, ← Real.rpow_mul hx.le,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [show a / b = (a * x) / (b * x) from (mul_div_mul_right a b hx.ne').symm, hsqrt,
      Real.div_rpow hax.le hbx.le, ← Real.rpow_mul (mul_pos hax hbx).le,
      Real.mul_rpow hax.le hbx.le, Real.rpow_add hax, Real.rpow_add hbx,
      Real.rpow_neg hbx.le, show (1 / 2 : ℝ) * (σ₂ * (s / 2)) = σ₂ * (s / 4) by ring]; ring
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ min ((a / b) ^ (s / 2)) ((b / a) ^ (s / 2))),
    min_mul_of_nonneg _ _ (by positivity : 0 ≤ (Real.sqrt (a * b) * x) ^ (s / 2)),
    min_mul_of_nonneg _ _ (by positivity : 0 ≤ (Real.sqrt (a * b) * x) ^ (-(s / 2))),
    show (b / a) ^ (s / 2) = (a / b) ^ (-(s / 2)) by
      have hab : 0 ≤ a / b := div_nonneg ha.le hb.le
      rw [← inv_div a b, Real.inv_rpow hab, Real.rpow_neg hab]]
  exact le_min (le_min (by simpa using hstep 1 1 (.inl rfl) (.inl rfl))
      (by simpa using hstep (-1) 1 (.inr rfl) (.inl rfl)))
    (le_min (by simpa using hstep 1 (-1) (.inl rfl) (.inr rfl))
      (by simpa using hstep (-1) (-1) (.inr rfl) (.inr rfl)))

private lemma min_rpow_mul_le_local {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    min ((r * t) ^ s) ((r * t) ^ (-s)) ≤ max (r ^ s) (r ^ (-s)) * min (t ^ s) (t ^ (-s)) := by
  rw [mul_min_of_nonneg _ _ (le_trans (by positivity) (le_max_left _ _)),
    Real.mul_rpow hr.le ht.le, Real.mul_rpow hr.le ht.le]
  exact min_le_min (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma min_rpow_div_eq_Ioc {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioc (0 : ℝ) 1) :
    min (t ^ s) (t ^ (-s)) / t = t ^ (s - 1) := by
  rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)),
    Real.rpow_sub ht.1, Real.rpow_one]

private lemma min_rpow_div_eq_Ioi {s t : ℝ} (hs : 0 < s) (ht : 1 < t) :
    min (t ^ s) (t ^ (-s)) / t = t ^ (-s - 1) := by
  rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)),
    Real.rpow_sub (zero_lt_one.trans ht), Real.rpow_one]

private lemma integrableOn_min_rpow_div_local {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ min (t ^ s) (t ^ (-s)) / t) (Ioi 0) := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  exact ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := s - 1) (by linarith))).congr_fun
      (fun _ ht ↦ (min_rpow_div_eq_Ioc hs ht).symm) measurableSet_Ioc,
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one).congr_fun
      (fun _ ht ↦ (min_rpow_div_eq_Ioi hs ht).symm) measurableSet_Ioi⟩

private lemma integral_min_rpow_div_local {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), min (t ^ s) (t ^ (-s)) / t = 2 / s := by
  have hi := integrableOn_min_rpow_div_local hs
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦ min_rpow_div_eq_Ioc hs ht,
    setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ min_rpow_div_eq_Ioi hs ht,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1)),
    integral_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one]
  simp only [sub_add_cancel, Real.one_rpow, Real.zero_rpow hs.ne']; field_simp [hs.ne']; ring

private lemma integrableOn_min_rpow_mul_div_local {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ min ((a * t) ^ s) ((a * t) ^ (-s)) / t) (Ioi 0) :=
  Integrable.mono' ((integrableOn_min_rpow_div_local hs).const_mul (max (a ^ s) (a ^ (-s))))
    ((((measurable_const.mul measurable_id).pow_const s).min
      ((measurable_const.mul measurable_id).pow_const (-s))).div measurable_id).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ (ht : 0 < _) ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) ht.le)]
      exact (div_le_div_of_nonneg_right (min_rpow_mul_le_local (s := s) ha ht) ht.le).trans_eq
        (by ring))

private lemma integral_min_rpow_mul_div_local {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), min ((a * t) ^ s) ((a * t) ^ (-s)) / t = 2 / s := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      (show min ((a * t) ^ s) ((a * t) ^ (-s)) / t =
        a * (min ((a * t) ^ s) ((a * t) ^ (-s)) / (a * t)) by field_simp [ha.ne']),
    integral_const_mul, integral_comp_mul_left_Ioi (fun u : ℝ ↦ min (u ^ s) (u ^ (-s)) / u) 0 ha,
    mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
    integral_min_rpow_div_local hs]

private lemma restrict_posMulHaar_of_subset_Ioi {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Ioi (0 : ℝ)) :
    posMulHaar.restrict s = (volume.restrict s).withDensity (fun t ↦ ENNReal.ofReal t⁻¹) := by
  rw [posMulHaar_def, restrict_withDensity hs, Measure.restrict_restrict hs, inter_eq_left.mpr hsub]

private lemma setIntegral_posMulHaar_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Ioi (0 : ℝ)) (g : ℝ → E) :
    ∫ t in s, g t ∂posMulHaar = ∫ t in s, t⁻¹ • g t ∂volume := by
  rw [restrict_posMulHaar_of_subset_Ioi hs hsub,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hs fun _ ht ↦ by
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hsub ht).le)]

private lemma integrableOn_posMulHaar_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Ioi (0 : ℝ)) {g : ℝ → E} :
    IntegrableOn g s posMulHaar ↔ IntegrableOn (fun t ↦ t⁻¹ • g t) s volume := by
  rw [IntegrableOn, restrict_posMulHaar_of_subset_Ioi hs hsub,
    show (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) = fun t ↦ (Real.toNNReal t⁻¹ : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul₀ (by fun_prop)]
  exact integrable_congr (ae_restrict_of_forall_mem hs fun t ht ↦ by
    change (Real.toNNReal t⁻¹ : ℝ) • g t = t⁻¹ • g t
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (hsub ht).le)])

private lemma integrableOn_Ioc_posMulHaar_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (ha : 0 < a) {g : ℝ → E} (hg : ContinuousOn g (Ioi 0)) :
    IntegrableOn g (Ioc a b) posMulHaar := by
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_of_lt_of_le ha ht.1
  rw [integrableOn_posMulHaar_iff measurableSet_Ioc (Ioc_subset_Icc_self.trans hsub)]
  exact (((continuousOn_id.inv₀ fun _ ht ↦ ne_of_gt (hsub ht)).smul
    (hg.mono hsub)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private lemma eventually_fst_pos_nhdsGT_prod_atTop :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, 0 < p.1 :=
  mem_of_superset (prod_mem_prod self_mem_nhdsWithin univ_mem) fun _ hp ↦ hp.1

private lemma tendsto_setIntegral_Ioc_of_integrableOn_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} {g : ℝ → E} (hg : IntegrableOn g (Ioi 0) μ) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in Ioc p.1 p.2, g t ∂μ)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (∫ t in Ioi (0 : ℝ), g t ∂μ)) := by
  rw [tendsto_congr' (f₂ := fun p : ℝ × ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ioc p.1 p.2).indicator g t ∂μ)
    (by filter_upwards [eventually_fst_pos_nhdsGT_prod_atTop] with p hp
        rw [setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr fun _ (ht : _ ∈ Ioc _ _) ↦ lt_trans hp ht.1])]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
    (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun p ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Ioc p.1 p.2 <;> simp [ht]) hg.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT ht) (eventually_ge_atTop t)] with p hp
  exact (indicator_of_mem (mem_Ioc.mpr ⟨hp.1.2, hp.2⟩) g).symm

private lemma tendsto_intervalIntegral_exp_Ioi_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun n : ℕ ↦ ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ), g t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), g t)) :=
  ((tendsto_setIntegral_Ioc_of_integrableOn_Ioi hg).comp (Tendsto.prodMk
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ Real.exp_pos _))
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop))).congr fun _ ↦
      (intervalIntegral.integral_of_le (Real.exp_le_exp.mpr (by linarith))).symm

private lemma integrableOn_hInftyZero_mul_div {θ : ℝ} {ψ : HInftyBanachAlg (openSector θ)}
    (hψ : ψ ∈ HInftyZeroIdeal θ) {z : ℂ} (hz : z ∈ openSector θ) :
    IntegrableOn (fun t : ℝ ↦ bcfZeroExtend ψ.1 ((t : ℂ) * z) / (t : ℂ)) (Ioi 0) := by
  obtain ⟨s, hs, c, hc, hψb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hψ)
  refine Integrable.mono' ((integrableOn_min_rpow_mul_div_local hs
      (norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hz).1)).const_mul c)
    (((ψ.2.continuousOn.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      fun _ ht ↦ (Complex.ofReal_mul_mem_openSector_iff ht).mpr hz).div
      Complex.continuous_ofReal.continuousOn fun _ ht ↦
        Complex.ofReal_ne_zero.mpr (ne_of_gt ht)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hb := hψb _ ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hz)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_comm t ‖z‖] at hb
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact (div_le_div_of_nonneg_right hb ht.le).trans_eq (by ring)

private lemma integral_hInftyZero_mul_div_eq {θ : ℝ} {ψ : HInftyBanachAlg (openSector θ)}
    (hψ : ψ ∈ HInftyZeroIdeal θ) {z : ℂ} (hz : z ∈ openSector θ) :
    ∫ t in Ioi (0 : ℝ), bcfZeroExtend ψ.1 ((t : ℂ) * z) / (t : ℂ) =
      ∫ t in Ioi (0 : ℝ), bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ) := by
  obtain ⟨hz_ne, hz_arg⟩ := Complex.mem_openSector_iff.mp hz
  have hθ0 : 0 < θ := lt_of_le_of_lt (abs_nonneg z.arg) hz_arg
  set r : ℝ := ‖z‖; have hrz : 0 < r := norm_pos_iff.mpr hz_ne; set α : ℝ := z.arg
  have hray_eq : z = sectorRay α r := by rw [Complex.sectorRay_def, Complex.norm_mul_exp_arg_mul_I]
  rw [show ∫ t in Ioi (0 : ℝ), bcfZeroExtend ψ.1 ((t : ℂ) * z) / (t : ℂ) =
      ∫ u in Ioi (0 : ℝ), bcfZeroExtend ψ.1 (sectorRay α u) / (u : ℂ) by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ ↦
        r • (bcfZeroExtend ψ.1 (sectorRay α (r * t)) / ((r * t : ℝ) : ℂ))) fun t (ht : 0 < t) ↦ by
      dsimp only; rw [Complex.real_smul, Complex.sectorRay_def,
        show (t : ℂ) * z = ((r * t : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) by
          rw [hray_eq, Complex.sectorRay_def]; push_cast; ring]
      push_cast; field_simp [hrz.ne', ht.ne'], integral_smul,
      integral_comp_mul_left_Ioi (fun u : ℝ ↦ bcfZeroExtend ψ.1 (sectorRay α u) / (u : ℂ)) 0 hrz,
      mul_zero, smul_smul, mul_inv_cancel₀ hrz.ne', one_smul]]
  obtain ⟨s, hs, c, hc, hψb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hψ)
  let F : ℂ → ℂ := fun w ↦ bcfZeroExtend ψ.1 (Complex.exp w)
  have hF_mem : ∀ w : ℂ, |w.im| < θ → Complex.exp w ∈ openSector θ := fun w hw ↦ by
    rw [show Complex.exp w = sectorRay w.im (Real.exp w.re) by
      rw [Complex.sectorRay_def, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]]
    exact Complex.sectorRay_mem_openSector (Real.exp_pos _) hw
  have hy_lt : ∀ y ∈ uIcc (0 : ℝ) α, |y| < θ := fun y hy ↦ by
    rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1]; exact h2.trans_lt ((le_abs_self α).trans_lt hz_arg)
    · rw [abs_of_nonpos h2]; linarith [neg_le_abs α]
  have hrect : ∀ n : ℕ, (∫ x : ℝ in -(n : ℝ)..(n : ℝ), F (x : ℂ)) -
      (∫ x : ℝ in -(n : ℝ)..(n : ℝ), F ((x : ℂ) + (α : ℂ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (0 : ℝ)..α, F ((n : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (0 : ℝ)..α, F (-(n : ℂ) + (y : ℂ) * Complex.I)) = 0 := fun n ↦ by
    have hdiff : DifferentiableOn ℂ F (uIcc (-(n : ℝ)) (n : ℝ) ×ℂ uIcc (0 : ℝ) α) :=
      ψ.2.comp Complex.differentiable_exp.differentiableOn fun w hw ↦ hF_mem w (hy_lt w.im hw.2)
    simpa [F, Complex.add_re, Complex.add_im] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (-(n : ℝ) : ℂ)
        ((n : ℂ) + (α : ℂ) * Complex.I) (by simpa [Complex.add_re, Complex.add_im] using hdiff)
  have hcomp : ∀ (β : ℝ) (n : ℕ), ∫ x : ℝ in -(n : ℝ)..(n : ℝ), F ((x : ℂ) + (β : ℂ) * Complex.I) =
      ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ), bcfZeroExtend ψ.1 (sectorRay β t) / (t : ℂ) :=
    fun β n ↦ by
      rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
        Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
        (fun x _ ↦ (Real.exp_pos x).le)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [Function.comp_apply, F, Complex.real_smul,
        show Complex.exp ((x : ℂ) + (β : ℂ) * Complex.I) = sectorRay β (Real.exp x) by
          rw [Complex.sectorRay_def, Complex.exp_add, Complex.ofReal_exp]]
      field_simp [(Real.exp_pos x).ne']
  have hint1 : IntegrableOn (fun t : ℝ ↦ bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ)) (Ioi 0) := by
    simpa [Complex.ofReal_one, mul_one] using
      integrableOn_hInftyZero_mul_div hψ (Complex.ofReal_mem_openSector zero_lt_one hθ0)
  have hint2 : IntegrableOn (fun t : ℝ ↦ bcfZeroExtend ψ.1 (sectorRay α t) / (t : ℂ)) (Ioi 0) := by
    simpa [Complex.sectorRay_def, Complex.ofReal_one, one_mul] using
      integrableOn_hInftyZero_mul_div hψ (Complex.sectorRay_mem_openSector zero_lt_one hz_arg)
  have h1 := (tendsto_intervalIntegral_exp_Ioi_local hint1).congr fun n ↦ by
    simpa [Complex.sectorRay_def] using (hcomp 0 n).symm
  have h2 := (tendsto_intervalIntegral_exp_Ioi_local hint2).congr fun n ↦ (hcomp α n).symm
  have hvert : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → Tendsto (fun n : ℕ ↦ Complex.I •
      ∫ y : ℝ in (0 : ℝ)..α, F (((σ * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) :=
    fun σ hσ ↦ by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using
        ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hs))).const_mul (c * |α|)))
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c * Real.exp (-(s * n)))
        fun y hy ↦ ?_).trans_eq (by rw [sub_zero]; ring)
      have hb := hψb _ (hF_mem (((σ * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (by simpa using hy_lt y (uIoc_subset_uIcc hy)))
      rw [show ‖Complex.exp (((σ * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ =
          Real.exp (σ * (n : ℝ)) by rw [Complex.norm_exp]; simp] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left (hσ.elim
        (fun h ↦ h ▸ (min_le_right _ _).trans_eq (by rw [← Real.exp_mul]; congr 1; ring))
        (fun h ↦ h ▸ (min_le_left _ _).trans_eq (by rw [← Real.exp_mul]; congr 1; ring))) hc.le)
  have hvR := hvert 1 (.inl rfl); simp only [one_mul, Complex.ofReal_natCast] at hvR
  have hvr := hvert (-1) (.inr rfl)
  simp only [neg_one_mul, Complex.ofReal_neg, Complex.ofReal_natCast] at hvr
  exact (sub_eq_zero.mp (tendsto_nhds_unique (by
    simpa only [add_zero, sub_zero] using ((h1.sub h2).add hvR).sub hvr)
    (tendsto_const_nhds.congr fun n ↦ (hrect n).symm))).symm

private lemma integral_Ioc_sectorRegularizer_mul_div {θ a b : ℝ} (hθ : θ < Real.pi)
    (ha : 0 < a) (hab : a ≤ b) {z : ℂ} (hz : z ∈ openSector θ) :
    ∫ t in Ioc a b, bcfZeroExtend (sectorRegularizer θ hθ).1 ((t : ℂ) * z) / (t : ℂ) =
      -((a⁻¹ : ℝ) : ℂ) * (-((a⁻¹ : ℝ) : ℂ) - z)⁻¹ -
        -((b⁻¹ : ℝ) : ℂ) * (-((b⁻¹ : ℝ) : ℂ) - z)⁻¹ := by
  have hne : ∀ t : ℝ, 0 < t → (1 : ℂ) + (t : ℂ) * z ≠ 0 := fun t ht h0 ↦
    Complex.neg_ofReal_notMem_closedSector zero_lt_one hθ (by
      simpa [eq_neg_of_add_eq_zero_right h0] using Complex.openSector_subset_closedSector θ
        ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hz))
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_congr (g := fun t : ℝ ↦
      z / (1 + (t : ℂ) * z) ^ 2) fun t ht ↦ by
    rw [uIcc_of_le hab] at ht; have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    rw [Complex.bcfZeroExtend_of_mem _ ((Complex.ofReal_mul_mem_openSector_iff ht0).mpr hz),
      Complex.coe_sectorRegularizer_apply]
    field_simp [Complex.ofReal_ne_zero.mpr ht0.ne', hne t ht0]]
  have hint : IntervalIntegrable (fun t : ℝ ↦ z / (1 + (t : ℂ) * z) ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div ((continuousOn_const.add
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).pow 2)
      fun t ht ↦ by rw [uIcc_of_le hab] at ht; exact pow_ne_zero 2 (hne t (lt_of_lt_of_le ha ht.1)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -(fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) * z)⁻¹)
    (fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) * z) z t := by
        simpa [Complex.ofRealCLM_apply] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).const_add (1 : ℂ)
      simpa only [neg_div, neg_neg] using (h1.inv (hne t (lt_of_lt_of_le ha ht.1))).neg) hint]
  simp only [Pi.neg_apply, Pi.inv_apply]
  have hterm : ∀ r : ℝ, 0 < r → ((1 : ℂ) + (r : ℂ) * z)⁻¹ =
      -((r⁻¹ : ℝ) : ℂ) * (-((r⁻¹ : ℝ) : ℂ) - z)⁻¹ := fun r hr ↦ by
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [show -((r⁻¹ : ℝ) : ℂ) - z = -((r⁻¹ : ℝ) : ℂ) * (1 + (r : ℂ) * z) by
      push_cast; field_simp [hrne]; ring, mul_inv]; push_cast; field_simp [hrne, hne r hr]
  rw [neg_sub_neg, hterm a ha, hterm b (lt_of_lt_of_le ha hab)]

private lemma integral_Ioi_sectorRegularizer_div {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    ∫ t in Ioi (0 : ℝ), bcfZeroExtend (sectorRegularizer θ hθ).1 (t : ℂ) / (t : ℂ) = 1 := by
  have h1 : (1 : ℂ) ∈ openSector θ := by simpa using Complex.ofReal_mem_openSector zero_lt_one hθ0
  have hlim1 := tendsto_intervalIntegral_exp_Ioi_local
    (integrableOn_hInftyZero_mul_div (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ) h1)
  have hterm : ∀ r : ℝ, 0 < r →
      -((r⁻¹ : ℝ) : ℂ) * (-((r⁻¹ : ℝ) : ℂ) - 1)⁻¹ = (((1 + r : ℝ)⁻¹ : ℝ) : ℂ) := fun r hr ↦ by
    have h1c : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [show -((r⁻¹ : ℝ) : ℂ) - 1 = -((r⁻¹ : ℝ) : ℂ) * ((1 + r : ℝ) : ℂ) by
      push_cast; field_simp [hrc]; ring, mul_inv]; push_cast; field_simp [hrc, h1c]
  have hlim2 : Tendsto (fun n : ℕ ↦ (((1 + Real.exp (-(n : ℝ)) : ℝ)⁻¹ : ℝ) : ℂ) -
      (((1 + Real.exp (n : ℝ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hlo : Tendsto (fun n : ℕ ↦ (1 + Real.exp (-(n : ℝ)) : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
        tendsto_natCast_atTop_atTop).const_add 1).inv₀ (by norm_num)
    have hhi : Tendsto (fun n : ℕ ↦ (1 + Real.exp (n : ℝ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1
        (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop))
    simpa only [Function.comp_def, Complex.ofReal_one, Complex.ofReal_zero, sub_zero] using
      ((Complex.continuous_ofReal.tendsto 1).comp hlo).sub
        ((Complex.continuous_ofReal.tendsto 0).comp hhi)
  simpa only [mul_one] using tendsto_nhds_unique hlim1 (hlim2.congr fun _ ↦ by
    rw [← hterm _ (Real.exp_pos _), ← hterm _ (Real.exp_pos _),
      ← integral_Ioc_sectorRegularizer_mul_div hθ (Real.exp_pos _)
        (Real.exp_le_exp.mpr (by linarith)) h1,
      ← intervalIntegral.integral_of_le (Real.exp_le_exp.mpr (by linarith))])

end PrivateHelpers

/-! ### Calderón reproducing formula -/
namespace LinearPMap
namespace IsSectorialOfAngle
section CalderonPrivate
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {A : X →ₗ.[ℂ] X} {ω : ℝ}

private lemma continuousOn_sectorRay_snd (α : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sectorRay α p.2) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
  ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul continuousOn_const).congr
    fun p _ ↦ Complex.sectorRay_def α p.2

private lemma continuousOn_realDilate {θ t : ℝ} (ht : 0 < t) (ψ : HInftyBanachAlg (openSector θ)) :
    ContinuousOn (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w)) (openSector θ) :=
  ψ.2.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun _ hw ↦
    (Complex.ofReal_mul_mem_openSector_iff ht).mpr hw

private lemma isSectorDecay_realDilate {θ t : ℝ} (ht : 0 < t)
    {ψ : HInftyBanachAlg (openSector θ)} (hψ : ψ ∈ HInftyZeroIdeal θ) :
    Complex.IsSectorDecay θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w)) := by
  obtain ⟨s, hs, c, hc, hb⟩ := Complex.isSectorDecay_iff.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hψ))
  exact Complex.isSectorDecay_iff.mpr ⟨s, hs, c, hc, fun w hw ↦ by
    simpa only [Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_hInftyRealDilate_apply,
      ← Complex.bcfZeroExtend_of_mem ψ.1 ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hw)]
      using hb w hw⟩

private lemma exists_ray_resolvent_bound (hA : A.IsSectorialOfAngle ω) {γ : ℝ}
    (hωγ : ω < γ) (hγπ : γ ≤ Real.pi) :
    ∃ M > 0, ∀ α : ℝ, |α| = γ → ∀ t : ℝ, 0 < t →
      ‖sectorRay α t • A.resolvent (sectorRay α t)‖ ≤ M := by
  obtain ⟨K, _, hKb⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2) (by linarith) (by linarith)
  exact ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), fun α hα t ht ↦
    (hKb _ (Complex.sectorRay_notMem_closedSector ht (by linarith) (by linarith))).trans
      (le_max_left K 1)⟩

private lemma integrable_prod_ray_of_bound (hA : A.IsSectorialOfAngle ω) {θ α : ℝ} (hωθ : ω < θ)
    (hθ : θ ≤ Real.pi) (hα : |α| = (ω + θ) / 2) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Ioi (0 : ℝ)) {g : ℝ → ℂ → ℂ}
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 (sectorRay α p.2))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
    {B₁ : ℝ → ℝ} {B₂ : ℝ → ℝ → ℝ} {C : ℝ} (hB₁ : IntegrableOn B₁ S) (hB₁_nn : ∀ t ∈ S, 0 ≤ B₁ t)
    (hB₂_int : ∀ t ∈ S, IntegrableOn (B₂ t) (Ioi 0))
    (hB₂_bound : ∀ t ∈ S, ∫ u in Ioi (0 : ℝ), B₂ t u ≤ C)
    (hpt : ∀ t ∈ S, ∀ u ∈ Ioi (0 : ℝ), ‖g t (sectorRay α u) / (t : ℂ)‖ / u ≤ B₁ t * B₂ t u) :
    Integrable (Function.uncurry fun t u : ℝ ↦
      (g t (sectorRay α u) / (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) •
        A.resolvent (sectorRay α u))
      ((volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let K : ℝ → ℝ → X →L[ℂ] X := fun t u ↦
    (g t (sectorRay α u) / (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) •
      A.resolvent (sectorRay α u)
  obtain ⟨M, hM, hMb⟩ := hA.exists_ray_resolvent_bound (γ := |α|) (by linarith) (by linarith)
  have hcont : ContinuousOn (Function.uncurry K) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    ((hg_cont.div (Complex.continuous_ofReal.comp continuous_fst).continuousOn
      fun _ hp ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hp.1)).mul continuousOn_const).smul
      (hA.continuousOn_resolvent.comp (continuousOn_sectorRay_snd α) fun _ hp ↦
        Complex.sectorRay_notMem_closedSector hp.2 (by linarith) (by linarith))
  have hmeas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    exact (hcont.mono (prod_mono hsub Subset.rfl)).aestronglyMeasurable (hS.prod measurableSet_Ioi)
  have hdom : ∀ t ∈ S, ∀ u ∈ Ioi (0 : ℝ), ‖K t u‖ ≤ (M * B₁ t) * B₂ t u := fun t ht u hu ↦ by
    have hres : ‖A.resolvent (sectorRay α u)‖ ≤ M / u := by
      have h1 := hMb α rfl u hu; rw [norm_smul, Complex.norm_sectorRay α hu.le] at h1
      exact (le_div_iff₀' hu).mpr h1
    dsimp only [K]; rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ((mul_le_mul_of_nonneg_left hres (norm_nonneg _)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (hpt t ht u hu) hM.le).trans_eq (by ring))
  have hint_u : ∀ t ∈ S, IntegrableOn (K t) (Ioi 0) := fun t ht ↦
    Integrable.mono' ((hB₂_int t ht).const_mul (M * B₁ t))
      ((hcont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hu ↦
        ⟨hsub ht, hu⟩).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hdom t ht u hu)
  rw [integrable_prod_iff hmeas]
  refine ⟨ae_restrict_of_forall_mem hS hint_u,
    Integrable.mono' (hB₁.norm.const_mul (M * max C 0)) hmeas.norm.integral_prod_right'
      (ae_restrict_of_forall_mem hS fun t ht ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (((setIntegral_mono_on (hint_u t ht).norm ((hB₂_int t ht).const_mul (M * B₁ t))
    measurableSet_Ioi (hdom t ht)).trans_eq (integral_const_mul _ _)).trans
    (mul_le_mul_of_nonneg_left ((hB₂_bound t ht).trans (le_max_left C 0))
      (mul_nonneg hM.le (hB₁_nn t ht)))).trans_eq (by rw [Real.norm_of_nonneg (hB₁_nn t ht)]; ring)

private lemma sectorCalc_integral_fubini [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Ioi (0 : ℝ)) {g : ℝ → ℂ → ℂ} (hg_dec : ∀ t ∈ S, Complex.IsSectorDecay θ (g t))
    (hg_cont : ∀ t ∈ S, ContinuousOn (g t) (openSector θ))
    (hfub : ∀ α : ℝ, |α| = (ω + θ) / 2 → Integrable (Function.uncurry fun t u : ℝ ↦
        (g t (sectorRay α u) / (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) •
          A.resolvent (sectorRay α u)) ((volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ))))) :
    IntegrableOn (fun t : ℝ ↦ A.sectorCalc ω θ (g t)) S posMulHaar ∧
    ∫ t in S, A.sectorCalc ω θ (g t) ∂posMulHaar =
      A.sectorCalc ω θ (fun z ↦ ∫ t in S, g t z / (t : ℂ)) := by
  let : NormedSpace ℝ (X →L[ℂ] X) := NormedSpace.restrictScalars ℝ ℂ (X →L[ℂ] X)
  let γ : ℝ := (ω + θ) / 2; have hγ0 : 0 < γ := by dsimp only [γ]; linarith [hA.nonneg]
  have hneg : |-γ| = γ := by rw [abs_neg, abs_of_pos hγ0]
  have hpos : |γ| = γ := abs_of_pos hγ0
  let R : ℝ → ℝ → ℂ → X →L[ℂ] X := fun α u c ↦
    (c * Complex.exp ((α : ℂ) * Complex.I)) • A.resolvent (sectorRay α u)
  have hsm : ∀ α t : ℝ, t⁻¹ • ∫ u in Ioi (0 : ℝ), R α u (g t (sectorRay α u)) =
      ∫ u in Ioi (0 : ℝ), R α u (g t (sectorRay α u) / (t : ℂ)) := fun α t ↦ by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      dsimp only [R]; rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
  have hswap : ∀ α : ℝ, |α| = γ → ∫ t in S, t⁻¹ • ∫ u in Ioi (0 : ℝ), R α u (g t (sectorRay α u)) =
      ∫ u in Ioi (0 : ℝ), R α u (∫ t in S, g t (sectorRay α u) / (t : ℂ)) := fun α hα ↦ by
    rw [setIntegral_congr_fun hS fun t _ ↦ hsm α t, integral_integral_swap (hfub α hα)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      dsimp only [R]; rw [integral_smul_const, integral_mul_const]
  have hint_t : ∀ α : ℝ, |α| = γ →
      IntegrableOn (fun t : ℝ ↦ t⁻¹ • ∫ u in Ioi (0 : ℝ), R α u (g t (sectorRay α u))) S :=
    fun α hα ↦ ((hfub α hα).integral_prod_left).congr
      (ae_restrict_of_forall_mem hS fun t _ ↦ (hsm α t).symm)
  have hint_u : ∀ α : ℝ, |α| = γ →
      IntegrableOn (fun u : ℝ ↦ R α u (∫ t in S, g t (sectorRay α u) / (t : ℂ))) (Ioi 0) :=
    fun α hα ↦ ((hfub α hα).integral_prod_right).congr (ae_restrict_of_forall_mem measurableSet_Ioi
      fun _ _ ↦ by dsimp only [R, Function.uncurry]; rw [integral_smul_const, integral_mul_const])
  have hpt_eq : ∀ t ∈ S, t⁻¹ • A.sectorCalc ω θ (g t) = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ((t⁻¹ • ∫ u in Ioi (0 : ℝ), R (-γ) u (g t (sectorRay (-γ) u))) -
        (t⁻¹ • ∫ u in Ioi (0 : ℝ), R γ u (g t (sectorRay γ u)))) := fun t ht ↦ by
    have hray_t : ∀ α : ℝ, |α| = γ → IntegrableOn (fun u : ℝ ↦ R α u (g t (sectorRay α u)))
        (Ioi 0) := fun α hα ↦ hA.integrableOn_dunfordRay (by dsimp only [γ] at hα; linarith)
      (by dsimp only [γ] at hα; linarith) hθ (hg_dec t ht) (hg_cont t ht)
    rw [sectorCalc_def, dunfordSectorIntegral_def, smul_comm, ← smul_sub]; congr 2
    simpa only [R, γ, Complex.ofReal_neg, neg_mul] using
      integral_sub (hray_t (-γ) hneg) (hray_t γ hpos)
  refine ⟨(integrableOn_posMulHaar_iff hS hsub).mpr
      ((((hint_t (-γ) hneg).sub (hint_t γ hpos)).smul (2 * Real.pi * Complex.I : ℂ)⁻¹).congr
        (ae_restrict_of_forall_mem hS fun t ht ↦ (hpt_eq t ht).symm)), ?_⟩
  rw [setIntegral_posMulHaar_eq hS hsub, setIntegral_congr_fun hS hpt_eq, integral_smul,
    integral_sub (hint_t (-γ) hneg) (hint_t γ hpos), hswap (-γ) hneg, hswap γ hpos,
    sectorCalc_def, dunfordSectorIntegral_def, ← integral_sub (hint_u (-γ) hneg) (hint_u γ hpos)]
  simp only [R, γ, Complex.ofReal_neg, neg_mul]

private lemma sectorCalc_integral_Ioc_realDilate [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ a b : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi) (ha : 0 < a) (hab : a ≤ b)
    {ψ : HInftyBanachAlg (openSector θ)} (hψ : ψ ∈ HInftyZeroIdeal θ) :
    ∫ t in Ioc a b, A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w)) ∂posMulHaar =
      A.sectorCalc ω θ (fun z ↦ ∫ t in Ioc a b, bcfZeroExtend ψ.1 ((t : ℂ) * z) / (t : ℂ)) := by
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_trans ha ht.1
  obtain ⟨s, hs, c, hc, hψb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hψ)
  set Kab : ℝ := max (b ^ s) (a ^ (-s))
  have hKab : 0 ≤ Kab := le_trans (Real.rpow_nonneg (lt_of_lt_of_le ha hab).le s) (le_max_left _ _)
  exact (hA.sectorCalc_integral_fubini hωθ hθ measurableSet_Ioc hsub
    (g := fun t w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w))
    (fun _ ht ↦ isSectorDecay_realDilate (hsub ht) hψ)
    (fun _ ht ↦ continuousOn_realDilate (hsub ht) ψ)
    fun α hα ↦ hA.integrable_prod_ray_of_bound hωθ hθ hα measurableSet_Ioc hsub
      (g := fun t w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w))
      (ψ.2.continuousOn.comp (((Complex.continuous_ofReal.comp continuous_fst).continuousOn).mul
        (continuousOn_sectorRay_snd α)) fun _ hp ↦ (Complex.ofReal_mul_mem_openSector_iff hp.1).mpr
          (Complex.sectorRay_mem_openSector hp.2 (by linarith)))
      (B₁ := fun _ ↦ a⁻¹ * c * Kab) (B₂ := fun _ u ↦ min (u ^ s) (u ^ (-s)) / u) (C := 2 / s)
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (fun _ _ ↦ by positivity) (fun _ _ ↦ integrableOn_min_rpow_div_local hs)
      (fun _ _ ↦ (integral_min_rpow_div_local hs).le) fun t ht u (hu : 0 < u) ↦ by
        have ht0 : 0 < t := hsub ht
        have hψu := hψb _ ((Complex.ofReal_mul_mem_openSector_iff ht0).mpr
          (Complex.sectorRay_mem_openSector hu (by linarith)))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
          Complex.norm_sectorRay α hu.le] at hψu
        have hmax : max (t ^ s) (t ^ (-s)) ≤ Kab := max_le
          ((Real.rpow_le_rpow ht0.le ht.2 hs.le).trans (le_max_left _ _))
          (by rw [Real.rpow_neg ht0.le]
              exact (inv_anti₀ (Real.rpow_pos_of_pos ha s)
                (Real.rpow_le_rpow ha.le ht.1.le hs.le)).trans
                ((Real.rpow_neg ha.le s).symm ▸ le_max_right _ _))
        have hψu' : ‖bcfZeroExtend ψ.1 ((t : ℂ) * sectorRay α u)‖ ≤
            c * Kab * min (u ^ s) (u ^ (-s)) :=
          hψu.trans <| (mul_le_mul_of_nonneg_left ((min_rpow_mul_le_local ht0 hu).trans
            (mul_le_mul_of_nonneg_right hmax (le_min (Real.rpow_nonneg hu.le _)
              (Real.rpow_nonneg hu.le _)))) hc.le).trans_eq (by ring)
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_eq_mul_inv, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul hψu' (inv_anti₀ ha ht.1.le)
          (inv_nonneg.mpr ht0.le) (by positivity)) (inv_nonneg.mpr hu.le)).trans_eq (by ring)).2

private lemma exists_norm_integral_Ioc_calderon_le [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    {ψ : HInftyBanachAlg (openSector θ)} (hψ : ψ ∈ HInftyZeroIdeal θ) :
    ∃ M > 0, ∀ a b : ℝ, 0 < a → a ≤ b →
      ‖∫ t in Ioc a b, A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w)) ∂posMulHaar‖ ≤
        M := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  set c₀ : ℂ := ∫ t in Ioi (0 : ℝ), bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ)
  set φ := sectorRegularizer θ hθ
  have hφ : φ ∈ HInftyZeroIdeal θ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ
  set η : HInftyBanachAlg (openSector θ) := ψ - c₀ • φ
  have hη : η ∈ HInftyZeroIdeal θ :=
    Ideal.sub_mem _ hψ (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hφ)
  have hη_int0 : ∫ t in Ioi (0 : ℝ), bcfZeroExtend η.1 (t : ℂ) / (t : ℂ) = 0 := by
    have h1 : (1 : ℂ) ∈ openSector θ := by simpa using Complex.ofReal_mem_openSector zero_lt_one hθ0
    have hψi : IntegrableOn (fun t : ℝ ↦ bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ)) (Ioi 0) := by
      simpa only [mul_one] using integrableOn_hInftyZero_mul_div hψ h1
    have hφi : IntegrableOn (fun t : ℝ ↦ bcfZeroExtend φ.1 (t : ℂ) / (t : ℂ)) (Ioi 0) := by
      simpa only [mul_one] using integrableOn_hInftyZero_mul_div hφ h1
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ ↦
        bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ) - c₀ * (bcfZeroExtend φ.1 (t : ℂ) / (t : ℂ)))
        fun t ht ↦ by
      have hm := Complex.ofReal_mem_openSector ht hθ0
      rw [show η = ψ + (-c₀) • φ by dsimp only [η]; rw [neg_smul]; abel,
        Complex.bcfZeroExtend_add_of_mem _ _ hm, Complex.bcfZeroExtend_smul_of_mem _ _ hm]; ring,
      integral_sub hψi (hφi.const_mul c₀),
      integral_const_mul, integral_Ioi_sectorRegularizer_div hθ0 hθ, mul_one, sub_self]
  obtain ⟨s, hs, c, hc, hηb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hη)
  have hη_pt : ∀ {z : ℂ}, z ∈ openSector θ → ∀ {t : ℝ}, 0 < t → ∀ σ : ℝ, σ = s ∨ σ = -s →
      ‖bcfZeroExtend η.1 ((t : ℂ) * z) / (t : ℂ)‖ ≤ (c * ‖z‖ ^ σ) * t ^ (σ - 1) :=
    fun {z} hz {t} ht σ hσ ↦ by
      have hb := hηb _ ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hz)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hb
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hle : ‖bcfZeroExtend η.1 ((t : ℂ) * z)‖ ≤ c * (t * ‖z‖) ^ σ :=
        hb.trans (mul_le_mul_of_nonneg_left
          (by rcases hσ with rfl | rfl <;> [exact min_le_left _ _; exact min_le_right _ _]) hc.le)
      rw [Real.mul_rpow ht.le (norm_nonneg z)] at hle
      exact (div_le_div_of_nonneg_right hle ht.le).trans_eq (by
        rw [Real.rpow_sub ht, Real.rpow_one]; ring)
  have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := s - 1) (by linarith))
  let E : ℂ → ℂ := fun z ↦ ∫ t in Ioc (0 : ℝ) 1, bcfZeroExtend η.1 ((t : ℂ) * z) / (t : ℂ)
  have hE_bound : ∀ z ∈ openSector θ, ‖E z‖ ≤ (c / s) * min (‖z‖ ^ s) (‖z‖ ^ (-s)) := fun z hz ↦ by
    have hint := integrableOn_hInftyZero_mul_div hη hz
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ c / s)]; refine le_min ?_ ?_
    · refine ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          (hint.mono_set Ioc_subset_Ioi_self).norm (hpow_int.const_mul _)
          measurableSet_Ioc fun _ ht ↦ hη_pt hz ht.1 s (Or.inl rfl))).trans_eq ?_
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1))]
      simp only [sub_add_cancel, Real.one_rpow, Real.zero_rpow hs.ne']; ring
    · have hunion := setIntegral_union (Ioc_disjoint_Ioi (le_refl (1 : ℝ))) measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
      rw [Ioc_union_Ioi_eq_Ioi zero_le_one,
        (integral_hInftyZero_mul_div_eq hη hz).trans hη_int0] at hunion
      rw [show E z = -(∫ t in Ioi (1 : ℝ), bcfZeroExtend η.1 ((t : ℂ) * z) / (t : ℂ))
        from eq_neg_of_add_eq_zero_left hunion.symm, norm_neg]
      refine ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          (hint.mono_set (Ioi_subset_Ioi zero_le_one)).norm
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one).const_mul _)
          measurableSet_Ioi fun _ (ht : 1 < _) ↦
            hη_pt hz (zero_lt_one.trans ht) (-s) (Or.inr rfl))).trans_eq ?_
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one,
        Real.one_rpow]; field_simp [hs.ne']; ring
  have hE_cont : ContinuousOn E (openSector θ) := fun z₀ hz₀ ↦ by
    obtain ⟨r, hr, hball⟩ := isOpen_iff.mp (Complex.isOpen_openSector θ) z₀ hz₀
    exact (continuousAt_of_dominated (x₀ := z₀)
      (bound := fun t : ℝ ↦ (c * (‖z₀‖ + r) ^ s) * t ^ (s - 1))
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (Eventually.mono (ball_mem_nhds z₀ hr) fun _ hz ↦
        ((integrableOn_hInftyZero_mul_div hη (hball hz)).mono_set
          Ioc_subset_Ioi_self).aestronglyMeasurable)
      (Eventually.mono (ball_mem_nhds z₀ hr) fun z hz ↦
        ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦
          (hη_pt (hball hz) ht.1 s (Or.inl rfl)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg z) (by
              have hd := mem_ball.mp hz; rw [dist_eq_norm] at hd
              linarith [norm_sub_norm_le z z₀]) hs.le) hc.le) (Real.rpow_nonneg ht.1.le _)))
      (hpow_int.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        (ContinuousAt.comp (g := bcfZeroExtend η.1) (f := fun z : ℂ ↦ (t : ℂ) * z)
          (η.2.continuousOn.continuousAt ((Complex.isOpen_openSector θ).mem_nhds
            ((Complex.ofReal_mul_mem_openSector_iff ht.1).mpr hz₀)))
          (continuous_const.mul continuous_id).continuousAt).div_const (t : ℂ))).continuousWithinAt
  have hE_scale : ∀ {r : ℝ}, 0 < r → ∀ z ∈ openSector θ,
      ∫ t in Ioc (0 : ℝ) r, bcfZeroExtend η.1 ((t : ℂ) * z) / (t : ℂ) = E ((r : ℂ) * z) :=
    fun {r} hr z _ ↦ by
      dsimp only [E]
      rw [← intervalIntegral.integral_of_le hr.le, ← intervalIntegral.integral_of_le zero_le_one]
      have hcomp := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
        (f := fun t : ℝ ↦ bcfZeroExtend η.1 ((t : ℂ) * z) / (t : ℂ)) hr.ne'
      rw [mul_zero, mul_one] at hcomp
      rw [show ∫ t in (0 : ℝ)..r, bcfZeroExtend η.1 ((t : ℂ) * z) / (t : ℂ) =
          ∫ t in (0 : ℝ)..1, r • (bcfZeroExtend η.1 (((r * t : ℝ) : ℂ) * z) / ((r * t : ℝ) : ℂ))
        by rw [intervalIntegral.integral_smul, hcomp, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le zero_le_one] at ht
      rw [Complex.real_smul,
        show ((r * t : ℝ) : ℂ) * z = (t : ℂ) * ((r : ℂ) * z) by push_cast; ring]
      push_cast; field_simp [hr.ne', ht.1.ne']
  obtain ⟨K₀, hK₀, hK₀b⟩ := hA.exists_neg_ofReal_resolvent_bound
  let γ : ℝ := (ω + θ) / 2; have hγ0 : 0 < γ := by dsimp only [γ]; linarith [hA.nonneg]
  obtain ⟨Mγ, hMγ, hres_γ⟩ := hA.exists_ray_resolvent_bound (γ := γ) (by dsimp only [γ]; linarith)
    (by dsimp only [γ]; linarith)
  refine ⟨2 * ‖c₀‖ * K₀ + 4 * (c / s) * Mγ / (Real.pi * s) + 1, by positivity, fun a b ha hab ↦ ?_⟩
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_trans ha ht.1
  have hsplit_op : ∫ t in Ioc a b, A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w))
        ∂posMulHaar =
      c₀ • (∫ t in Ioc a b, A.sectorCalc ω θ (fun w ↦ bcfZeroExtend φ.1 ((t : ℂ) * w)) ∂posMulHaar)
      + ∫ t in Ioc a b, A.sectorCalc ω θ (fun w ↦ bcfZeroExtend η.1 ((t : ℂ) * w)) ∂posMulHaar := by
    have hsm : IntegrableOn (fun t : ℝ ↦
        c₀ • A.sectorCalc ω θ (fun w ↦ bcfZeroExtend φ.1 ((t : ℂ) * w))) (Ioc a b) posMulHaar :=
      (integrableOn_Ioc_posMulHaar_of_continuousOn ha
        (hA.continuousOn_sectorCalc_realDilate hωθ hθ.le hφ)).smul c₀
    rw [← integral_smul, ← integral_add hsm (integrableOn_Ioc_posMulHaar_of_continuousOn ha
      (hA.continuousOn_sectorCalc_realDilate hωθ hθ.le hη))]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := hsub ht
    rw [sectorCalc_congr hA.nonneg hωθ (g := (fun w ↦ c₀ * bcfZeroExtend φ.1 ((t : ℂ) * w)) +
        fun w ↦ bcfZeroExtend η.1 ((t : ℂ) * w)) fun w hw ↦ by
      have hm := (Complex.ofReal_mul_mem_openSector_iff ht0).mpr hw
      rw [show ψ = c₀ • φ + η by dsimp only [η]; abel, Complex.bcfZeroExtend_add_of_mem _ _ hm,
        Complex.bcfZeroExtend_smul_of_mem _ _ hm]; rfl,
      sectorCalc_add hA hωθ hθ.le (f := fun w ↦ c₀ * bcfZeroExtend φ.1 ((t : ℂ) * w)) (by
        obtain ⟨s', hs', c', hc', hb'⟩ :=
          Complex.isSectorDecay_iff.mp (isSectorDecay_realDilate ht0 hφ)
        exact Complex.isSectorDecay_iff.mpr ⟨s', hs', ‖c₀‖ * c' + 1, by positivity, fun w hw ↦ by
          rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_left (hb' w hw) (norm_nonneg c₀),
            show 0 ≤ ‖w‖ ^ s' / (1 + ‖w‖) ^ (2 * s') by positivity]⟩)
        (continuousOn_const.mul (continuousOn_realDilate ht0 φ))
        (isSectorDecay_realDilate ht0 hη) (continuousOn_realDilate ht0 η), sectorCalc_smul]
  rw [hsplit_op, hA.sectorCalc_integral_Ioc_realDilate hωθ hθ.le ha hab hφ,
    hA.sectorCalc_integral_Ioc_realDilate hωθ hθ.le ha hab hη,
    sectorCalc_congr hA.nonneg hωθ fun _ hz ↦ integral_Ioc_sectorRegularizer_mul_div hθ ha hab hz,
    hA.sectorCalc_neg_resolvent_sub hωθ hθ (inv_pos.mpr ha) (inv_pos.mpr hb)]
  have hE_dec : ∀ {r : ℝ}, 0 < r → Complex.IsSectorDecay θ (fun z : ℂ ↦ E ((r : ℂ) * z)) :=
    fun {r} hr ↦ Complex.isSectorDecay_iff_min_rpow.mpr ⟨s, hs,
      (c / s) * max (r ^ s) (r ^ (-s)) + 1, by
        have : 0 ≤ max (r ^ s) (r ^ (-s)) := le_trans (by positivity) (le_max_left _ _); positivity,
      fun z hz ↦ by
        have h1 := hE_bound _ ((Complex.ofReal_mul_mem_openSector_iff hr).mpr hz)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left (min_rpow_mul_le_local (s := s) hr
          (norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hz).1)) (by positivity))
        nlinarith [show 0 ≤ min (‖z‖ ^ s) (‖z‖ ^ (-s)) by positivity]⟩
  have hE_cont_r : ∀ {r : ℝ}, 0 < r → ContinuousOn (fun z : ℂ ↦ E ((r : ℂ) * z)) (openSector θ) :=
    fun {r} hr ↦ hE_cont.comp (continuousOn_const.mul continuousOn_id) fun _ hz ↦
      (Complex.ofReal_mul_mem_openSector_iff hr).mpr hz
  have hE_norm : ∀ {r : ℝ}, 0 < r →
      ‖A.sectorCalc ω θ (fun z : ℂ ↦ E ((r : ℂ) * z))‖ ≤ 2 * (c / s) * Mγ / (Real.pi * s) :=
    fun {r} hr ↦ by
      rw [sectorCalc_def]
      exact hA.norm_dunfordSectorIntegral_le_of_mul_decay (by linarith) (by linarith) hθ.le hs
        (c := c / s) (by positivity) (a := r) hr (hE_cont_r hr) (fun z hz ↦ by
          simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] using
            hE_bound _ ((Complex.ofReal_mul_mem_openSector_iff hr).mpr hz))
        (hres_γ γ (abs_of_pos hγ0)) (hres_γ (-γ) (by rw [abs_neg, abs_of_pos hγ0]))
  rw [sectorCalc_congr hA.nonneg hωθ (g := (fun z ↦ E ((b : ℂ) * z)) - fun z ↦ E ((a : ℂ) * z))
      fun z hz ↦ by
        have hη_i := integrableOn_hInftyZero_mul_div hη hz
        have hunion := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc
          (hη_i.mono_set Ioc_subset_Ioi_self) (hη_i.mono_set hsub)
        rw [Ioc_union_Ioc_eq_Ioc ha.le hab, hE_scale ha z hz, hE_scale hb z hz] at hunion
        exact eq_sub_of_add_eq' hunion.symm,
    sectorCalc_sub hA hωθ hθ.le (hE_dec hb) (hE_cont_r hb) (hE_dec ha) (hE_cont_r ha)]
  have hr_neg : ∀ {r : ℝ}, 0 < r → ‖-((r⁻¹ : ℝ) : ℂ) • A.resolvent (-((r⁻¹ : ℝ) : ℂ))‖ ≤ K₀ :=
    fun {r} hr ↦ by rw [neg_smul, norm_neg]; exact hK₀b r⁻¹ (inv_pos.mpr hr)
  have hR_norm : ‖c₀ • (-((a⁻¹ : ℝ) : ℂ) • A.resolvent (-((a⁻¹ : ℝ) : ℂ)) -
      -((b⁻¹ : ℝ) : ℂ) • A.resolvent (-((b⁻¹ : ℝ) : ℂ)))‖ ≤ 2 * ‖c₀‖ * K₀ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hr_neg ha) (hr_neg hb)))
      (norm_nonneg c₀)).trans_eq (by ring)
  have hE_diff : ‖A.sectorCalc ω θ (fun z ↦ E ((b : ℂ) * z)) -
      A.sectorCalc ω θ (fun z ↦ E ((a : ℂ) * z))‖ ≤ 4 * (c / s) * Mγ / (Real.pi * s) :=
    ((norm_sub_le _ _).trans (add_le_add (hE_norm hb) (hE_norm ha))).trans_eq (by ring)
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_sectorCalc_mul_dilate_mul_realDilate_le
    (hA : A.IsSectorialOfAngle ω) {θ θ' : ℝ} (hωθ' : ω < θ') (hθ'θ : θ' ≤ θ) (hθ : θ ≤ Real.pi)
    {F H : HInftyBanachAlg (openSector θ)} (hF : F ∈ HInftyZeroIdeal θ)
    (hH : H ∈ HInftyZeroIdeal θ) :
    ∃ (δ M : ℝ), 0 < δ ∧ 0 < M ∧ ∀ (f : HInftyBanachAlg (openSector θ)) {z : ℂ} {u : ℝ},
        z ≠ 0 → 0 < u → (∀ w ∈ openSector θ', z * w ∈ openSector θ) →
        ‖A.sectorCalc ω θ' (fun w ↦ bcfZeroExtend f.1 w *
          bcfZeroExtend F.1 (z * w) * bcfZeroExtend H.1 ((u : ℂ) * w))‖ ≤
          M * ‖f‖ * min ((‖z‖ / u) ^ δ) ((u / ‖z‖) ^ δ) := by
  obtain ⟨sF, hsF, cF, hcF, hFb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hF)
  obtain ⟨sH, hsH, cH, hcH, hHb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hH)
  set s₀ : ℝ := min sF sH; have hs₀ : 0 < s₀ := lt_min hsF hsH
  set δ : ℝ := s₀ / 2; have hδ : 0 < δ := half_pos hs₀
  let γ : ℝ := (ω + θ') / 2; have hγ0 : 0 < γ := by dsimp only [γ]; linarith [hA.nonneg]
  obtain ⟨Mγ, hMγ, hres_γ⟩ := hA.exists_ray_resolvent_bound (γ := γ) (by dsimp only [γ]; linarith)
    (by dsimp only [γ]; linarith)
  refine ⟨δ, 2 * cF * cH * Mγ / (Real.pi * δ), hδ, by positivity, fun f {z} {u} hz hu hmap ↦ ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [sectorCalc_def]
  exact (hA.norm_dunfordSectorIntegral_le_of_mul_decay (by dsimp only [γ]; linarith)
    (by dsimp only [γ]; linarith) (hθ'θ.trans hθ) hδ
    (c := ‖f‖ * cF * cH * min ((‖z‖ / u) ^ δ) ((u / ‖z‖) ^ δ)) (by positivity)
    (a := Real.sqrt (‖z‖ * u)) (Real.sqrt_pos.mpr (mul_pos hzn hu))
    (((f.2.continuousOn.mono (Complex.openSector_mono hθ'θ)).mul
      (F.2.continuousOn.comp (continuousOn_const.mul continuousOn_id) hmap)).mul
      ((continuousOn_realDilate hu H).mono (Complex.openSector_mono hθ'θ)))
    (fun w hw ↦ by
      have hwθ := Complex.openSector_mono hθ'θ hw
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hw).1
      have h2 : ‖bcfZeroExtend F.1 (z * w)‖ ≤
          cF * min ((‖z‖ * ‖w‖) ^ s₀) ((‖z‖ * ‖w‖) ^ (-s₀)) := by
        have hb := hFb _ (hmap w hw); rw [norm_mul] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left
          (min_rpow_mono_exponent (mul_pos hzn hwn) hs₀.le (min_le_left sF sH)) hcF.le)
      have h3 : ‖bcfZeroExtend H.1 ((u : ℂ) * w)‖ ≤
          cH * min ((u * ‖w‖) ^ s₀) ((u * ‖w‖) ^ (-s₀)) := by
        have hb := hHb _ ((Complex.ofReal_mul_mem_openSector_iff hu).mpr hwθ)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left
          (min_rpow_mono_exponent (mul_pos hu hwn) hs₀.le (min_le_right sF sH)) hcH.le)
      dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]; rw [norm_mul, norm_mul]
      have h123 : ‖bcfZeroExtend f.1 w‖ * ‖bcfZeroExtend F.1 (z * w)‖ *
            ‖bcfZeroExtend H.1 ((u : ℂ) * w)‖ ≤ (‖f‖ * cF * cH) *
            (min ((‖z‖ * ‖w‖) ^ s₀) ((‖z‖ * ‖w‖) ^ (-s₀)) *
              min ((u * ‖w‖) ^ s₀) ((u * ‖w‖) ^ (-s₀))) :=
        (mul_le_mul (mul_le_mul (Complex.norm_bcfZeroExtend_le_of_mem_openSector f hwθ) h2
          (norm_nonneg _) (norm_nonneg _)) h3 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact h123.trans ((mul_le_mul_of_nonneg_left (min_rpow_mul_product_le hs₀ hzn hu hwn)
        (by positivity)).trans_eq (by dsimp only [δ]; ring)))
    (hres_γ γ (abs_of_pos hγ0)) (hres_γ (-γ) (by rw [abs_neg, abs_of_pos hγ0]))).trans_eq (by ring)

private lemma integral_Ioi_calderon_mul [CompleteSpace X] (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi) {ψ φ : HInftyBanachAlg (openSector θ)}
    (hψ : ψ ∈ HInftyZeroIdeal θ) (hφ : φ ∈ HInftyZeroIdeal θ) (x : X) :
    IntegrableOn (fun t : ℝ ↦ A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w))
        (A.sectorCalc ω θ (bcfZeroExtend φ.1) x)) (Ioi 0) posMulHaar ∧
    ∫ t in Ioi (0 : ℝ), A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w))
        (A.sectorCalc ω θ (bcfZeroExtend φ.1) x) ∂posMulHaar =
      (∫ t in Ioi (0 : ℝ), bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ)) •
        A.sectorCalc ω θ (bcfZeroExtend φ.1) x := by
  have hcomp_op : ∀ t ∈ Ioi (0 : ℝ),
      (A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w))).comp
        (A.sectorCalc ω θ (bcfZeroExtend φ.1)) =
      A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w) * bcfZeroExtend φ.1 w) :=
    fun t (ht : 0 < t) ↦ by
      rw [← hA.sectorCalc_hInftyRealDilate_eq hωθ ht ψ,
        ← hA.sectorCalc_mul hωθ hθ (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hψ) hφ]
      exact sectorCalc_congr hA.nonneg hωθ fun _ hw ↦ by
        rw [Complex.bcfZeroExtend_mul_of_mem _ _ hw, Complex.bcfZeroExtend_of_mem _ hw,
          Complex.coe_hInftyRealDilate_apply,
          Complex.bcfZeroExtend_of_mem ψ.1 ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hw)]
  obtain ⟨sψ, hsψ, cψ, hcψ, hψb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hψ)
  obtain ⟨sφ, hsφ, cφ, hcφ, hφb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hφ)
  set s₀ : ℝ := min sψ sφ; have hs₀ : 0 < s₀ := lt_min hsψ hsφ
  set δ : ℝ := s₀ / 2; have hδ : 0 < δ := half_pos hs₀
  have hdec : ∀ t ∈ Ioi (0 : ℝ), Complex.IsSectorDecay θ
      (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w) * bcfZeroExtend φ.1 w) := fun t (ht : 0 < t) ↦ by
    obtain ⟨s', hs', c', hc', hb'⟩ := Complex.isSectorDecay_iff.mp
      (Complex.mem_hInftyZeroIdeal_iff.mp (Ideal.mul_mem_right φ _
        (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hψ)))
    exact Complex.isSectorDecay_iff.mpr ⟨s', hs', c', hc', fun w hw ↦ by
      simpa only [Complex.bcfZeroExtend_mul_of_mem _ _ hw, Complex.bcfZeroExtend_of_mem _ hw,
        Complex.coe_hInftyRealDilate_apply,
        ← Complex.bcfZeroExtend_of_mem ψ.1 ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hw)]
        using hb' w hw⟩
  obtain ⟨hint_op, hOp⟩ := hA.sectorCalc_integral_fubini hωθ hθ measurableSet_Ioi Subset.rfl
    hdec (fun _ ht ↦ (continuousOn_realDilate ht ψ).mul φ.2.continuousOn) fun α hα ↦ by
      refine hA.integrable_prod_ray_of_bound hωθ hθ hα measurableSet_Ioi Subset.rfl
        (g := fun t w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w) * bcfZeroExtend φ.1 w)
        ((ψ.2.continuousOn.comp (((Complex.continuous_ofReal.comp
          continuous_fst).continuousOn).mul (continuousOn_sectorRay_snd α)) fun _ hp ↦
            (Complex.ofReal_mul_mem_openSector_iff hp.1).mpr
              (Complex.sectorRay_mem_openSector hp.2 (by linarith))).mul
          (φ.2.continuousOn.comp (continuousOn_sectorRay_snd α) fun _ hp ↦
            Complex.sectorRay_mem_openSector hp.2 (by linarith)))
        (B₁ := fun t ↦ cψ * cφ * (min (t ^ δ) (t ^ (-δ)) / t))
        (B₂ := fun t u ↦ min ((Real.sqrt t * u) ^ δ) ((Real.sqrt t * u) ^ (-δ)) / u) (C := 2 / δ)
        ((integrableOn_min_rpow_div_local hδ).const_mul (cψ * cφ))
        (fun _ (ht : 0 < _) ↦ mul_nonneg (mul_nonneg hcψ.le hcφ.le)
          (div_nonneg (le_min (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)) ht.le))
        (fun _ ht ↦ integrableOn_min_rpow_mul_div_local hδ (Real.sqrt_pos.mpr ht))
        (fun _ ht ↦ (integral_min_rpow_mul_div_local hδ (Real.sqrt_pos.mpr ht)).le)
        fun t (ht : 0 < t) u (hu : 0 < u) ↦ ?_
      have h1 : ‖bcfZeroExtend ψ.1 ((t : ℂ) * sectorRay α u)‖ ≤
          cψ * min ((t * u) ^ s₀) ((t * u) ^ (-s₀)) := by
        have hb := hψb _ ((Complex.ofReal_mul_mem_openSector_iff ht).mpr
          (Complex.sectorRay_mem_openSector hu (by linarith)))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
          Complex.norm_sectorRay α hu.le] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left
          (min_rpow_mono_exponent (mul_pos ht hu) hs₀.le (min_le_left sψ sφ)) hcψ.le)
      have h2 : ‖bcfZeroExtend φ.1 (sectorRay α u)‖ ≤
          cφ * min ((1 * u) ^ s₀) ((1 * u) ^ (-s₀)) := by
        have hb := hφb _ (Complex.sectorRay_mem_openSector hu (by linarith))
        rw [Complex.norm_sectorRay α hu.le] at hb
        simpa only [one_mul] using hb.trans (mul_le_mul_of_nonneg_left
          (min_rpow_mono_exponent hu hs₀.le (min_le_right sψ sφ)) hcφ.le)
      have hprod := min_rpow_mul_product_le hs₀ ht zero_lt_one hu
      rw [div_one, one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, mul_one] at hprod
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have h12 := ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hprod (mul_nonneg hcψ.le hcφ.le))
      exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h12 ht.le) hu.le).trans_eq
        (by ring)
  rw [sectorCalc_congr hA.nonneg hωθ fun z hz ↦ by
      rw [show (fun t : ℝ ↦ bcfZeroExtend ψ.1 ((t : ℂ) * z) * bcfZeroExtend φ.1 z / (t : ℂ)) =
          fun t : ℝ ↦ (bcfZeroExtend ψ.1 ((t : ℂ) * z) / (t : ℂ)) * bcfZeroExtend φ.1 z by
            ext t; ring, integral_mul_const, integral_hInftyZero_mul_div_eq hψ hz],
    sectorCalc_smul] at hOp
  refine ⟨((ContinuousLinearMap.apply ℂ X x).integrable_comp hint_op).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
      rw [← hcomp_op t ht, ContinuousLinearMap.comp_apply]), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ ↦ (A.sectorCalc ω θ
        (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w) * bcfZeroExtend φ.1 w)) x)
      fun t ht ↦ by dsimp only; rw [← hcomp_op t ht, ContinuousLinearMap.comp_apply]]
  change ∫ t in Ioi (0 : ℝ), (ContinuousLinearMap.apply ℂ X x) _ ∂posMulHaar = _
  rw [(ContinuousLinearMap.apply ℂ X x).integral_comp_comm hint_op, hOp]; rfl

end CalderonPrivate

section CalderonPublic
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {A : X →ₗ.[ℂ] X} {ω : ℝ}

private lemma aemeasurable_realDilate_nnnorm (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi) {K : HInftyBanachAlg (openSector θ)}
    (hK : K ∈ HInftyZeroIdeal θ) (v : X) :
    AEMeasurable (fun t : ℝ ↦ (‖if ht : 0 < t then
      A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate ht K).1) v else 0‖₊ : ℝ≥0∞))
      posMulHaar := by
  rw [posMulHaar_def]
  exact ((ENNReal.continuous_coe.comp_continuousOn (continuous_nnNorm.comp_continuousOn
    (hA.continuousOn_sectorCalc_hInftyRealDilate_apply hωθ hθ hK v))).aemeasurable
    (μ := volume) measurableSet_Ioi).mono_ac (withDensity_absolutelyContinuous _ _)

/-- **Calderón reproducing formula (general normalization)**: for a dense-range sectorial operator
$A$ of angle $\omega$ on a complex Banach space $X$, $\omega < \theta < \pi$, and
$\psi \in H^\infty_0(\Sigma_\theta)$, $\int_a^b \psi(t A) x\,\frac{\mathrm{d}t}{t} \to
\bigl(\int_0^\infty \psi(t)\,\frac{\mathrm{d}t}{t}\bigr) x$ as $(a, b) \to (0^+, \infty)$. -/
theorem tendsto_calderon_integral_apply_smul [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (hrange : Dense (LinearMap.range A.toFun : Set X))
    {ψ : HInftyBanachAlg (openSector θ)} (hψ : ψ ∈ HInftyZeroIdeal θ) (x : X) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in Ioc p.1 p.2,
        A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w)) x ∂posMulHaar)
      (𝓝[>] (0 : ℝ) ×ˢ atTop)
      (𝓝 ((∫ t in Ioi (0 : ℝ), bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ)) • x)) := by
  set c : ℂ := ∫ t in Ioi (0 : ℝ), bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ)
  obtain ⟨M, hM, hMb⟩ := hA.exists_norm_integral_Ioc_calderon_le hωθ hθ hψ
  let T : ℝ × ℝ → X →L[ℂ] X := fun p ↦ ∫ t in Ioc p.1 p.2,
    A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w)) ∂posMulHaar
  have hT_apply : ∀ p : ℝ × ℝ, 0 < p.1 → ∀ z : X, T p z = ∫ t in Ioc p.1 p.2,
      A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w)) z ∂posMulHaar := fun p hp z ↦
    ((ContinuousLinearMap.apply ℂ X z).integral_comp_comm
      (integrableOn_Ioc_posMulHaar_of_continuousOn hp
        (hA.continuousOn_sectorCalc_realDilate hωθ hθ.le hψ))).symm
  rw [Metric.tendsto_nhds]; intro ε hε
  set K : ℝ := M + ‖c‖ + 1; have hK : 0 < K := by positivity
  obtain ⟨y, hy_ran, hy_dist⟩ := mem_closure_iff.mp
    (hA.dense_range_sectorCalc_sectorRegularizer hωθ hθ hrange x) (ε / (2 * K)) (by positivity)
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hy_ran
  obtain ⟨hint_u, heq_u⟩ := hA.integral_Ioi_calderon_mul hωθ hθ.le hψ
    (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ) u
  have hlim_u := tendsto_setIntegral_Ioc_of_integrableOn_Ioi hint_u; rw [heq_u] at hlim_u
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) (eventually_ge_atTop (1 : ℝ)),
    Metric.tendsto_nhds.mp hlim_u (ε / 2) (half_pos hε)] with p hp1 hp2
  have hp_pos : 0 < p.1 := hp1.1.1; have hp_le : p.1 ≤ p.2 := hp1.1.2.le.trans hp1.2
  set y := A.sectorCalc ω θ (bcfZeroExtend (sectorRegularizer θ hθ).1) u
  rw [dist_eq_norm, ← hT_apply p hp_pos x, show T p x - c • x =
    T p (x - y) + (T p y - c • y) - c • (x - y) by rw [(T p).map_sub, smul_sub]; abel]
  have hxy : ‖x - y‖ < ε / (2 * K) := by
    simpa only [dist_eq_norm, ContinuousLinearMap.coe_coe, y] using hy_dist
  have hA1 : ‖T p (x - y)‖ ≤ M * ‖x - y‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hMb p.1 p.2 hp_pos hp_le) (norm_nonneg _))
  have hA2 : ‖c • (x - y)‖ = ‖c‖ * ‖x - y‖ := norm_smul c (x - y)
  have hA3 : ‖T p y - c • y‖ < ε / 2 := by
    rw [hT_apply p hp_pos y]; simpa only [dist_eq_norm] using hp2
  have hA4 : (M + ‖c‖) * ‖x - y‖ < ε / 2 :=
    (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hxy hK).trans_eq (by field_simp [hK.ne']))
  linarith [norm_sub_le (T p (x - y) + (T p y - c • y)) (c • (x - y)),
    norm_add_le (T p (x - y)) (T p y - c • y)]

/-- **Calderón reproducing formula**: normalized variant of `tendsto_calderon_integral_apply_smul`
when $\int_0^\infty \psi(t)\,\frac{\mathrm{d}t}{t} = 1$. -/
theorem tendsto_calderon_integral_apply [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (hrange : Dense (LinearMap.range A.toFun : Set X))
    {ψ : HInftyBanachAlg (openSector θ)} (hψ : ψ ∈ HInftyZeroIdeal θ)
    (hψ_norm : ∫ t in Ioi (0 : ℝ), bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ) = 1) (x : X) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in Ioc p.1 p.2,
        A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w)) x ∂posMulHaar)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 x) := by
  simpa only [hψ_norm, one_smul] using hA.tendsto_calderon_integral_apply_smul hωθ hθ hrange hψ x

end CalderonPublic

section HilbertCalderon

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {ω : ℝ}

/-- **Hilbert-space Calderón reproducing pairing**: for an injective sectorial operator $A$ on a
complex Hilbert space $H$ and $F, G \in H^\infty_0(\Sigma_\theta)$ ($\omega < \theta < \pi$),
$\int_a^b \langle G(t A^\dagger) y, F(t A) x \rangle\,\frac{\mathrm{d}t}{t} \to
\bigl(\int_0^\infty F(t)\,\overline{G(t)}\,\frac{\mathrm{d}t}{t}\bigr)\langle y, x \rangle$. -/
theorem tendsto_calderon_inner_eq (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ)
    (hθ : θ < Real.pi) (hker : A.ker = ⊥) {F G : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) (hG : G ∈ HInftyZeroIdeal θ) (x y : H) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in Ioc p.1 p.2,
        ⟪A.adjoint.sectorCalc ω θ (fun w ↦ bcfZeroExtend G.1 ((t : ℂ) * w)) y,
          A.sectorCalc ω θ (fun w ↦ bcfZeroExtend F.1 ((t : ℂ) * w)) x⟫_ℂ ∂posMulHaar)
      (𝓝[>] (0 : ℝ) ×ˢ atTop)
      (𝓝 ((∫ t in Ioi (0 : ℝ), bcfZeroExtend F.1 (t : ℂ) *
        starRingEnd ℂ (bcfZeroExtend G.1 (t : ℂ)) / (t : ℂ)) * ⟪y, x⟫_ℂ)) := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  set Gsharp := hInftyConjReflect θ G
  have hGsharp : Gsharp ∈ HInftyZeroIdeal θ := Complex.hInftyConjReflect_mem_hInftyZeroIdeal hG
  set ψ : HInftyBanachAlg (openSector θ) := Gsharp * F
  have hψ : ψ ∈ HInftyZeroIdeal θ := Ideal.mul_mem_left _ Gsharp hF
  have hc_eq : ∫ t in Ioi (0 : ℝ), bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ) =
      ∫ t in Ioi (0 : ℝ), bcfZeroExtend F.1 (t : ℂ) *
        starRingEnd ℂ (bcfZeroExtend G.1 (t : ℂ)) / (t : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      have hmem := Complex.ofReal_mem_openSector ht hθ0
      rw [Complex.bcfZeroExtend_mul_of_mem _ _ hmem, Complex.bcfZeroExtend_of_mem Gsharp.1 hmem,
        Complex.coe_hInftyConjReflect_apply, show G.1 ⟨starRingEnd ℂ (t : ℂ),
          Complex.conj_mem_openSector_iff.mpr hmem⟩ = bcfZeroExtend G.1 (t : ℂ) by
          rw [Complex.bcfZeroExtend_of_mem G.1 hmem]; congr 1
          exact Subtype.ext (Complex.conj_ofReal t), mul_comm]
  have hlim := ((innerSL ℂ y).continuous.tendsto _).comp
    (hA.tendsto_calderon_integral_apply_smul hωθ hθ (hA.ker_eq_bot_iff_dense_range_hilbert.mp hker)
      hψ x)
  simpa only [Function.comp_apply, innerSL_apply_apply, inner_smul_right, hc_eq] using
    hlim.congr' <| by
      filter_upwards [eventually_fst_pos_nhdsGT_prod_atTop] with p hp
      rw [Function.comp_apply, ← (innerSL ℂ y).integral_comp_comm
        (integrableOn_Ioc_posMulHaar_of_continuousOn (b := p.2) hp
          ((hA.continuousOn_sectorCalc_realDilate hωθ hθ.le hψ).clm_apply continuousOn_const))]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := lt_trans hp ht.1
      change ⟪y, A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((t : ℂ) * w)) x⟫_ℂ = _
      rw [← hA.sectorCalc_hInftyRealDilate_eq hωθ ht0 ψ, map_mul,
        hA.sectorCalc_mul hωθ hθ.le (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht0 hGsharp)
          (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht0 hF), ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, ← hA.sectorCalc_adjoint hωθ hθ.le
          (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht0 hGsharp),
        show hInftyConjReflect θ (hInftyRealDilate ht0 Gsharp) = hInftyRealDilate ht0 G by
          ext z; simp only [Complex.coe_hInftyConjReflect_apply, Complex.coe_hInftyRealDilate_apply,
            Gsharp, starRingEnd_self_apply]
          congr 1; exact Subtype.ext (by simp [map_mul, Complex.conj_ofReal]),
        hA.adjoint.sectorCalc_hInftyRealDilate_eq hωθ ht0 G,
        hA.sectorCalc_hInftyRealDilate_eq hωθ ht0 F]

/-- **Calderón Cauchy–Schwarz pairing bound**: for an injective sectorial operator $A$ on a complex
Hilbert space $H$ and $F, G \in H^\infty_0(\Sigma_\theta)$ ($\omega < \theta < \pi$),
$\bigl|\bigl(\int_0^\infty F(t)\,\overline{G(t)}\,\frac{\mathrm{d}t}{t}\bigr)
\langle y, x \rangle\bigr| \le \|x\|_F \, \|y\|^*_G$ in $[0, \infty]$. -/
theorem norm_inner_le_mul_squareFunction (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ)
    (hθ : θ < Real.pi) (hker : A.ker = ⊥) {F G : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) (hG : G ∈ HInftyZeroIdeal θ) (x y : H) :
    ENNReal.ofReal ‖(∫ t in Ioi (0 : ℝ), bcfZeroExtend F.1 (t : ℂ) *
        starRingEnd ℂ (bcfZeroExtend G.1 (t : ℂ)) / (t : ℂ)) * ⟪y, x⟫_ℂ‖ ≤
      A.sectorialSquareFunction ω θ F x * A.dualSectorialSquareFunction ω θ G y := by
  let u : ℝ → ℝ≥0∞ := fun t ↦ (‖if ht : 0 < t then
    A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate ht F).1) x else 0‖₊ : ℝ≥0∞)
  let v : ℝ → ℝ≥0∞ := fun t ↦ (‖if ht : 0 < t then
    A.adjoint.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate ht G).1) y else 0‖₊ : ℝ≥0∞)
  have hcs : ∫⁻ t, u t * v t ∂posMulHaar ≤
      A.sectorialSquareFunction ω θ F x * A.dualSectorialSquareFunction ω θ G y := by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq posMulHaar Real.HolderConjugate.two_two
      (hA.aemeasurable_realDilate_nnnorm hωθ hθ.le hF x)
      (hA.adjoint.aemeasurable_realDilate_nnnorm hωθ hθ.le hG y)).trans_eq ?_
    rw [sectorialSquareFunction_def, dualSectorialSquareFunction_def, sectorialSquareFunction_def]
    congr 2 <;> exact lintegral_congr fun _ ↦ ENNReal.rpow_two _
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
    (hA.tendsto_calderon_inner_eq hωθ hθ hker hF hG x y).norm) ?_
  filter_upwards [eventually_fst_pos_nhdsGT_prod_atTop] with p hp
  refine ((ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq
    (ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioc_posMulHaar_of_continuousOn (b := p.2) hp
      ((((hA.adjoint.continuousOn_sectorCalc_realDilate hωθ hθ.le hG).clm_apply
        continuousOn_const).inner (𝕜 := ℂ)
        ((hA.continuousOn_sectorCalc_realDilate hωθ hθ.le hF).clm_apply continuousOn_const)).norm))
      (ae_of_all _ fun _ ↦ norm_nonneg _))).trans
    (((setLIntegral_mono' (g := fun t ↦ u t * v t) measurableSet_Ioc fun t ht ↦ by
      have ht0 : 0 < t := lt_trans hp ht.1; dsimp only [u, v]
      simp only [ht0, ↓reduceDIte, hA.sectorCalc_hInftyRealDilate_eq hωθ ht0 F,
        hA.adjoint.sectorCalc_hInftyRealDilate_eq hωθ ht0 G, ← ENNReal.ofReal_coe_nnreal,
        coe_nnNorm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _))).trans
      (setLIntegral_le_lintegral _ _)).trans hcs)

end HilbertCalderon

/-! ### Uniform rotated-ray McIntosh–Yagi multiplier estimate -/
section RotatedRayMultiplier
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- For an injective sectorial operator $A$ of angle $\omega$, $\omega < \theta - \alpha$,
$0 < \alpha$, $\theta < \pi$, $f \in H^\infty(\Sigma_\theta)$, $F \in H^\infty_0(\Sigma_\theta)$,
and $z \in \Sigma_\alpha$, the dilated vector $F(z A) x$ lies in $D(f(A))$. -/
theorem sectorCalc_dilate_mem_domain_unboundedSectorCalc [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ α : ℝ} (hω : ω < θ - α) (hα : 0 < α) (hθ : θ < Real.pi)
    (hker : A.ker = ⊥) (f : HInftyBanachAlg (openSector θ)) {F : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) {z : ℂ} (hz : z ∈ openSector α) (x : X) :
    A.sectorCalc ω (θ - α) (fun w ↦ bcfZeroExtend F.1 (z * w)) x ∈
      (A.unboundedSectorCalc ω θ hθ f).domain := by
  rw [← hA.unboundedSectorCalc_hInftyRestrict hω (by linarith : θ - α ≤ θ) hθ f,
    ← hA.sectorCalc_hInftyDilate_eq (by linarith) hθ.le hz F]
  exact hA.unboundedSectorCalc_mul_sectorCalc_mem_domain hω (by linarith) hker _
    (Complex.hInftyDilate_mem_hInftyZeroIdeal hθ.le hz hF) x

/-- Multiplicative composition law $f(A)(F(z A) x) = (f \cdot F_z)(A) x$ for
$f \in H^\infty(\Sigma_\theta)$, $F \in H^\infty_0(\Sigma_\theta)$, and $z \in \Sigma_\alpha$. -/
theorem unboundedSectorCalc_sectorCalc_dilate_apply [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ α : ℝ} (hω : ω < θ - α) (hα : 0 < α) (hθ : θ < Real.pi)
    (hker : A.ker = ⊥) (f : HInftyBanachAlg (openSector θ)) {F : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) {z : ℂ} (hz : z ∈ openSector α) (x : X) :
    A.unboundedSectorCalc ω θ hθ f
        ⟨A.sectorCalc ω (θ - α) (fun w ↦ bcfZeroExtend F.1 (z * w)) x,
          hA.sectorCalc_dilate_mem_domain_unboundedSectorCalc hω hα hθ hker f hF hz x⟩ =
      A.sectorCalc ω (θ - α) (fun w ↦ bcfZeroExtend f.1 w * bcfZeroExtend F.1 (z * w)) x := by
  have hθ_sub : θ - α ≤ θ := by linarith
  have happly : ∀ {P Q : X →ₗ.[ℂ] X} (_ : P = Q) {u v : X} (hu : u ∈ P.domain)
      (hv : v ∈ Q.domain), u = v → P ⟨u, hu⟩ = Q ⟨v, hv⟩ := by rintro P _ rfl u _ hu hv rfl; rfl
  rw [happly (hA.unboundedSectorCalc_hInftyRestrict hω hθ_sub hθ f).symm _
      (hA.unboundedSectorCalc_mul_sectorCalc_mem_domain hω (by linarith : θ - α < Real.pi) hker
        (hInftyRestrict hθ_sub f) (Complex.hInftyDilate_mem_hInftyZeroIdeal hθ.le hz hF) x)
      (congrArg (fun T : X →L[ℂ] X ↦ T x)
        (hA.sectorCalc_hInftyDilate_eq (by linarith) hθ.le hz F).symm),
    hA.unboundedSectorCalc_sectorCalc_apply hω (by linarith) hker _
      (Complex.hInftyDilate_mem_hInftyZeroIdeal hθ.le hz hF) x]
  refine congrArg (fun T : X →L[ℂ] X ↦ T x) (sectorCalc_congr hA.nonneg hω fun w hw ↦ ?_)
  rw [Complex.bcfZeroExtend_mul_of_mem _ _ hw, Complex.bcfZeroExtend_of_mem _ hw,
    Complex.coe_hInftyRestrict_apply, Complex.bcfZeroExtend_of_mem _ hw,
    Complex.coe_hInftyDilate_apply,
    Complex.bcfZeroExtend_of_mem f.1 (Complex.openSector_mono hθ_sub hw),
    Complex.bcfZeroExtend_of_mem F.1
      (by simpa only [add_sub_cancel] using Complex.mul_mem_openSector_add hz hw (by linarith))]

/-- **Uniform rotated-ray McIntosh–Yagi quadratic multiplier estimate**: for a dense-range
sectorial operator $A$ of angle $\omega$ on a complex Banach space $X$, $\omega < \theta - \alpha$,
$0 < \alpha$, $\theta < \pi$, and $F, G \in H^\infty_0(\Sigma_\theta)$ with $G \neq 0$, there
exists $K > 0$ such that for all $f \in H^\infty(\Sigma_\theta)$, $s \in (-\alpha, \alpha)$, and
$x \in X$, $\bigl(\int_0^\infty \|(f \cdot F_{t e^{is}})(A)\,x\|^2\,\frac{\mathrm{d}t}{t}
\bigr)^{1/2} \le K\,\|f\|_\infty\,\|x\|_G$. -/
theorem exists_lintegral_sectorCalc_mul_rotDilate_le [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ α : ℝ} (hω : ω < θ - α) (hα : 0 < α) (hθ : θ < Real.pi)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) {F G : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) (hG : G ∈ HInftyZeroIdeal θ) (hG_ne : G ≠ 0) :
    ∃ K > 0, ∀ (f : HInftyBanachAlg (openSector θ)) (s : ℝ), s ∈ Ioo (-α) α → ∀ x : X,
      (∫⁻ t, (‖A.sectorCalc ω (θ - α) (fun w ↦ bcfZeroExtend f.1 w *
          bcfZeroExtend F.1 (sectorRay s t * w)) x‖₊ : ℝ≥0∞) ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (K * ‖f‖) * A.sectorialSquareFunction ω θ G x := by
  have hωθ : ω < θ := by linarith
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ; have hθ_sub : θ - α ≤ θ := by linarith
  obtain ⟨H, hH, hGH_int⟩ := Complex.exists_calderon_partner hθ0 hG hG_ne
  set ψ : HInftyBanachAlg (openSector θ) := H * G
  have hψ : ψ ∈ HInftyZeroIdeal θ := Ideal.mul_mem_left _ H hG
  have hψ_int : ∫ t in Ioi (0 : ℝ), bcfZeroExtend ψ.1 (t : ℂ) / (t : ℂ) = 1 :=
    (setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ by
      rw [Complex.bcfZeroExtend_mul_of_mem _ _ (Complex.ofReal_mem_openSector ht hθ0), mul_comm]
    ).trans hGH_int
  obtain ⟨δ, M, hδ, hM, hMb⟩ := hA.norm_sectorCalc_mul_dilate_mul_realDilate_le hω hθ_sub hθ.le
    hF hH
  refine ⟨M * (2 / δ), by positivity, fun f s hs x ↦ ?_⟩
  rw [sectorialSquareFunction_def, show M * (2 / δ) * ‖f‖ = (M * ‖f‖) * (2 / δ) by ring]
  refine rpow_half_lintegral_sq_le_of_le_twoSidedPowerConv hδ
    (mul_nonneg hM.le (norm_nonneg f)) (hA.aemeasurable_realDilate_nnnorm hωθ hθ.le hG x)
    fun t ht ↦ ?_
  set z : ℂ := sectorRay s t
  have hz_mem : z ∈ openSector α := Complex.sectorRay_mem_openSector ht (abs_lt.mpr hs)
  have hz_ne : z ≠ 0 := (Complex.mem_openSector_iff.mp hz_mem).1
  have hzn : ‖z‖ = t := Complex.norm_sectorRay s ht.le
  have hmap : ∀ w ∈ openSector (θ - α), z * w ∈ openSector θ := fun _ hw ↦ by
    simpa only [add_sub_cancel] using Complex.mul_mem_openSector_add hz_mem hw (by linarith)
  let T : X →L[ℂ] X := A.sectorCalc ω (θ - α)
    (fun w ↦ bcfZeroExtend f.1 w * bcfZeroExtend F.1 (z * w))
  have hT_eq : T = A.sectorCalc ω (θ - α) (bcfZeroExtend
      (hInftyRestrict hθ_sub f * hInftyDilate hθ.le hz_mem F).1) :=
    sectorCalc_congr hA.nonneg hω fun w hw ↦ by
      rw [Complex.bcfZeroExtend_mul_of_mem _ _ hw, Complex.bcfZeroExtend_of_mem _ hw,
        Complex.coe_hInftyRestrict_apply, Complex.bcfZeroExtend_of_mem _ hw,
        Complex.coe_hInftyDilate_apply,
        Complex.bcfZeroExtend_of_mem f.1 (Complex.openSector_mono hθ_sub hw),
        Complex.bcfZeroExtend_of_mem F.1 (hmap w hw)]
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp ((T.continuous.tendsto _).comp
    (hA.tendsto_calderon_integral_apply hωθ hθ hrange hψ hψ_int x)).norm) ?_
  filter_upwards [eventually_fst_pos_nhdsGT_prod_atTop] with p hp
  have hint_ψ : IntegrableOn (fun r : ℝ ↦ A.sectorCalc ω θ
      (fun w ↦ bcfZeroExtend ψ.1 ((r : ℂ) * w)) x) (Ioc p.1 p.2) posMulHaar :=
    integrableOn_Ioc_posMulHaar_of_continuousOn (b := p.2) hp
      ((hA.continuousOn_sectorCalc_realDilate hωθ hθ.le hψ).clm_apply continuousOn_const)
  dsimp only [Function.comp_apply]; rw [← T.integral_comp_comm hint_ψ]
  have hpt : ∀ r (hr : r ∈ Ioc p.1 p.2),
      ‖T (A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((r : ℂ) * w)) x)‖ ≤
        (M * ‖f‖) * min ((t / r) ^ δ) ((r / t) ^ δ) *
          ‖A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate (lt_trans hp hr.1) G).1) x‖ :=
    fun r hr ↦ by
      have hr0 : 0 < r := lt_trans hp hr.1
      have hfac : T (A.sectorCalc ω θ (fun w ↦ bcfZeroExtend ψ.1 ((r : ℂ) * w)) x) =
          A.sectorCalc ω (θ - α) (fun w ↦ bcfZeroExtend f.1 w *
            bcfZeroExtend F.1 (z * w) * bcfZeroExtend H.1 ((r : ℂ) * w))
            (A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate hr0 G).1) x) := by
        rw [← hA.sectorCalc_hInftyRealDilate_eq hωθ hr0 ψ, map_mul,
          hA.sectorCalc_mul hωθ hθ.le (Complex.hInftyRealDilate_mem_hInftyZeroIdeal hr0 hH)
            (Complex.hInftyRealDilate_mem_hInftyZeroIdeal hr0 hG), ContinuousLinearMap.comp_apply,
          ← hA.sectorCalc_hInftyRestrict hω hθ_sub hθ.le
            (Complex.hInftyRealDilate_mem_hInftyZeroIdeal hr0 hH), hT_eq,
          ← ContinuousLinearMap.comp_apply, ← hA.sectorCalc_mul hω (hθ_sub.trans hθ.le)
            (Ideal.mul_mem_left _ _ (Complex.hInftyDilate_mem_hInftyZeroIdeal hθ.le hz_mem hF))
            (Complex.hInftyRestrict_mem_hInftyZeroIdeal hθ_sub
              (Complex.hInftyRealDilate_mem_hInftyZeroIdeal hr0 hH))]
        refine congrArg (fun S : X →L[ℂ] X ↦ S _) (sectorCalc_congr hA.nonneg hω fun w hw ↦ ?_)
        have hwθ := Complex.openSector_mono hθ_sub hw
        rw [Complex.bcfZeroExtend_mul_of_mem _ _ hw, Complex.bcfZeroExtend_mul_of_mem _ _ hw,
          Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_hInftyRestrict_apply,
          Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_hInftyDilate_apply,
          Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_hInftyRestrict_apply,
          Complex.coe_hInftyRealDilate_apply, Complex.bcfZeroExtend_of_mem f.1 hwθ,
          Complex.bcfZeroExtend_of_mem F.1 (hmap w hw),
          Complex.bcfZeroExtend_of_mem H.1 ((Complex.ofReal_mul_mem_openSector_iff hr0).mpr hwθ)]
      exact hfac ▸ (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (by simpa only [hzn] using hMb f hz_ne hr0 hmap) (norm_nonneg _))
  refine ((ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq
    (ofReal_integral_eq_lintegral_ofReal (T.integrable_comp hint_ψ).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _))).trans
    (((setLIntegral_mono' measurableSet_Ioc fun r hr ↦ by
      have hr0 : 0 < r := lt_trans hp hr.1
      simp only [hr0, ↓reduceDIte, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      rw [← ENNReal.ofReal_mul (le_min (Real.rpow_nonneg (div_nonneg ht.le hr0.le) _)
          (Real.rpow_nonneg (div_nonneg hr0.le ht.le) _)),
        ← ENNReal.ofReal_mul (mul_nonneg hM.le (norm_nonneg f)), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (hpt r hr)).trans (setLIntegral_le_lintegral _ _)).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))

/-- **Uniform rotated-ray McIntosh–Yagi estimate in `unboundedSectorCalc` form**: restatement of
`exists_lintegral_sectorCalc_mul_rotDilate_le` for $f(A)(F(t e^{is} A) x)$. -/
theorem exists_lintegral_unboundedSectorCalc_rotDilate_le [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ α : ℝ} (hω : ω < θ - α) (hα : 0 < α) (hθ : θ < Real.pi)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) {F G : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) (hG : G ∈ HInftyZeroIdeal θ) (hG_ne : G ≠ 0) :
    ∃ K > 0, ∀ (f : HInftyBanachAlg (openSector θ)) (s : ℝ) (hs : s ∈ Ioo (-α) α) (x : X),
      (∫⁻ t, (‖if ht : 0 < t then
          A.unboundedSectorCalc ω θ hθ f
            ⟨A.sectorCalc ω (θ - α) (fun w ↦ bcfZeroExtend F.1 (sectorRay s t * w)) x,
              hA.sectorCalc_dilate_mem_domain_unboundedSectorCalc hω hα hθ
                (hA.ker_eq_bot_of_dense_range hrange) f hF
                (Complex.sectorRay_mem_openSector ht (abs_lt.mpr hs)) x⟩
        else 0‖₊ : ℝ≥0∞) ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (K * ‖f‖) * A.sectorialSquareFunction ω θ G x := by
  obtain ⟨K, hK, hKb⟩ := hA.exists_lintegral_sectorCalc_mul_rotDilate_le hω hα hθ hrange hF hG hG_ne
  refine ⟨K, hK, fun f s hs x ↦ le_trans (le_of_eq (congrArg (· ^ (1 / 2 : ℝ))
    (lintegral_congr_ae ?_))) (hKb f s hs x)⟩
  filter_upwards [ae_pos_posMulHaar] with t ht
  simp only [ht, ↓reduceDIte, hA.unboundedSectorCalc_sectorCalc_dilate_apply hω hα hθ
    (hA.ker_eq_bot_of_dense_range hrange) f hF (Complex.sectorRay_mem_openSector ht (abs_lt.mpr hs))
    x]

end RotatedRayMultiplier

/-! ### McIntosh–Yagi theorem and square-function equivalence -/

section McIntoshYagiThm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {A : X →ₗ.[ℂ] X} {ω : ℝ}

private lemma hInftyRestrict_ne_zero {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    {F : HInftyBanachAlg (openSector θ₂)} (hF_ne : F ≠ 0) : hInftyRestrict hθ₁₂ F ≠ 0 := fun h0 ↦ by
  have h1 : (1 : ℂ) ∈ openSector θ₁ := by simpa using Complex.ofReal_mem_openSector zero_lt_one hθ₁
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), bcfZeroExtend F.1 z = 0 :=
    (Eventually.mono (nhdsWithin_le_nhds ((Complex.isOpen_openSector θ₁).mem_nhds h1)) fun z hz ↦ by
      rw [Complex.bcfZeroExtend_of_mem F.1 (Complex.openSector_mono hθ₁₂ hz)]
      simpa [Complex.coe_hInftyRestrict_apply] using
        congrArg (fun g : HInftyBanachAlg (openSector θ₁) ↦ g.1 ⟨z, hz⟩) h0).frequently
  have hzero := (F.2.analyticOnNhd
      (Complex.isOpen_openSector θ₂)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (Complex.isPreconnected_openSector θ₂) (Complex.openSector_mono hθ₁₂ h1) hfreq
  exact hF_ne (by ext z; simpa [Complex.bcfZeroExtend_of_mem F.1 z.2] using hzero z.2)

/-- **McIntosh–Yagi quadratic multiplier estimate (general Banach spaces)**: for a dense-range
sectorial operator $A$ of angle $\omega$ on a complex Banach space $X$, $\omega < \theta < \pi$,
and $F, G \in H^\infty_0(\Sigma_\theta)$ with $G \neq 0$, there exists $K > 0$ such that
$\bigl(\int_0^\infty \|f(A)(F(t A) x)\|^2\,\frac{\mathrm{d}t}{t}\bigr)^{1/2} \le
K\,\|f\|_\infty\,\|x\|_G$ for all $f \in H^\infty(\Sigma_\theta)$ and $x \in X$. -/
theorem exists_lintegral_unboundedSectorCalc_realDilate_le [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) {F G : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) (hG : G ∈ HInftyZeroIdeal θ) (hG_ne : G ≠ 0) :
    ∃ K > 0, ∀ (f : HInftyBanachAlg (openSector θ)) (x : X),
      (∫⁻ t, (‖if ht : 0 < t then
          A.unboundedSectorCalc ω θ hθ f
            ⟨A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate ht F).1) x,
              hA.unboundedSectorCalc_mul_sectorCalc_mem_domain hωθ hθ
                (hA.ker_eq_bot_of_dense_range hrange) f
                (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF) x⟩
        else 0‖₊ : ℝ≥0∞) ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (K * ‖f‖) * A.sectorialSquareFunction ω θ G x := by
  let α : ℝ := (θ - ω) / 2; have hα : 0 < α := half_pos (sub_pos.mpr hωθ)
  have hω : ω < θ - α := by dsimp only [α]; linarith
  obtain ⟨K, hK, hKb⟩ := hA.exists_lintegral_sectorCalc_mul_rotDilate_le hω hα hθ hrange hF hG hG_ne
  refine ⟨K, hK, fun f x ↦ le_trans (le_of_eq (congrArg (· ^ (1 / 2 : ℝ))
    (lintegral_congr_ae ?_))) (hKb f 0 ⟨by linarith, hα⟩ x)⟩
  filter_upwards [ae_pos_posMulHaar] with t ht
  simp only [ht, ↓reduceDIte, hA.unboundedSectorCalc_sectorCalc_apply hωθ hθ
    (hA.ker_eq_bot_of_dense_range hrange) f (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF) x]
  rw [← hA.sectorCalc_hInftyRestrict hω (by linarith : θ - α ≤ θ) hθ.le
    (Ideal.mul_mem_left _ f (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF))]
  congr 3; refine congrArg (fun S : X →L[ℂ] X ↦ S x) (sectorCalc_congr hA.nonneg hω fun _ hw ↦ ?_)
  have hwθ := Complex.openSector_mono (by linarith : θ - α ≤ θ) hw
  rw [Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_hInftyRestrict_apply,
    ← Complex.bcfZeroExtend_of_mem _ hwθ, Complex.bcfZeroExtend_mul_of_mem _ _ hwθ,
    Complex.bcfZeroExtend_of_mem (hInftyRealDilate ht F).1 hwθ, Complex.coe_hInftyRealDilate_apply,
    Complex.sectorRay_def, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.bcfZeroExtend_of_mem F.1 ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hwθ)]

/-- **McIntosh–Yagi square-function equivalence across angles (general Banach spaces)**: for a
dense-range sectorial operator $A$ of angle $\omega$, angles $\omega < \theta_1, \theta_2 < \pi$,
and nonzero $F \in H^\infty_0(\Sigma_{\theta_1})$, $G \in H^\infty_0(\Sigma_{\theta_2})$, the
square functions $\|\cdot\|_F$ and $\|\cdot\|_G$ are uniformly equivalent. -/
theorem exists_sectorialSquareFunction_equiv_of_angles [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ₁ θ₂ : ℝ} (hωθ₁ : ω < θ₁) (hθ₁ : θ₁ < Real.pi)
    (hωθ₂ : ω < θ₂) (hθ₂ : θ₂ < Real.pi) (hrange : Dense (LinearMap.range A.toFun : Set X))
    {F : HInftyBanachAlg (openSector θ₁)} (hF : F ∈ HInftyZeroIdeal θ₁) (hF_ne : F ≠ 0)
    {G : HInftyBanachAlg (openSector θ₂)} (hG : G ∈ HInftyZeroIdeal θ₂) (hG_ne : G ≠ 0) :
    ∃ C > 0, ∀ x : X,
      ENNReal.ofReal C⁻¹ * A.sectorialSquareFunction ω θ₂ G x ≤
        A.sectorialSquareFunction ω θ₁ F x ∧
      A.sectorialSquareFunction ω θ₁ F x ≤
        ENNReal.ofReal C * A.sectorialSquareFunction ω θ₂ G x := by
  set θ₀ : ℝ := min θ₁ θ₂; have hωθ₀ : ω < θ₀ := lt_min hωθ₁ hωθ₂
  have hθ₀ : θ₀ < Real.pi := (min_le_left θ₁ θ₂).trans_lt hθ₁
  have hθ₀_pos : 0 < θ₀ := lt_of_le_of_lt hA.nonneg hωθ₀
  set F₀ := hInftyRestrict (min_le_left θ₁ θ₂) F; set G₀ := hInftyRestrict (min_le_right θ₁ θ₂) G
  have h1le : ∀ {K L : HInftyBanachAlg (openSector θ₀)},
      K ∈ HInftyZeroIdeal θ₀ → L ∈ HInftyZeroIdeal θ₀ → L ≠ 0 →
      ∃ C > 0, ∀ x : X, A.sectorialSquareFunction ω θ₀ K x ≤
        ENNReal.ofReal C * A.sectorialSquareFunction ω θ₀ L x := fun {K L} hK hL hL_ne ↦ by
    obtain ⟨M, hM, hMb⟩ := hA.exists_lintegral_unboundedSectorCalc_realDilate_le hωθ₀ hθ₀ hrange
      hK hL hL_ne
    have h1n : ‖(1 : HInftyBanachAlg (openSector θ₀))‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp
    refine ⟨M, hM, fun x ↦ (le_trans (le_of_eq ?_) (hMb 1 x)).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl)⟩
    rw [sectorialSquareFunction_def]; congr 1; refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_posMulHaar] with t ht
    simp only [ht, ↓reduceDIte, hA.unboundedSectorCalc_sectorCalc_apply hωθ₀ hθ₀
      (hA.ker_eq_bot_of_dense_range hrange) 1
      (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hK) x, one_mul]
  obtain ⟨C₁, hC₁, hle₁⟩ := h1le (Complex.hInftyRestrict_mem_hInftyZeroIdeal _ hF)
    (Complex.hInftyRestrict_mem_hInftyZeroIdeal _ hG) (hInftyRestrict_ne_zero hθ₀_pos _ hG_ne)
  obtain ⟨C₂, hC₂, hle₂⟩ := h1le (Complex.hInftyRestrict_mem_hInftyZeroIdeal _ hG)
    (Complex.hInftyRestrict_mem_hInftyZeroIdeal _ hF) (hInftyRestrict_ne_zero hθ₀_pos _ hF_ne)
  set C : ℝ := max C₁ C₂; have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left C₁ C₂)
  exact ⟨C, hC, fun x ↦ by
    rw [← hA.sectorialSquareFunction_hInftyRestrict hωθ₀ (min_le_left θ₁ θ₂) hθ₁.le hF x,
      ← hA.sectorialSquareFunction_hInftyRestrict hωθ₀ (min_le_right θ₁ θ₂) hθ₂.le hG x]
    refine ⟨?_, (hle₁ x).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C₁ C₂)) le_rfl)⟩
    calc ENNReal.ofReal C⁻¹ * A.sectorialSquareFunction ω θ₀ G₀ x
        ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * A.sectorialSquareFunction ω θ₀ F₀ x) :=
          mul_le_mul' le_rfl ((hle₂ x).trans
            (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right C₁ C₂)) le_rfl))
      _ = A.sectorialSquareFunction ω θ₀ F₀ x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le), inv_mul_cancel₀ hC.ne',
            ENNReal.ofReal_one, one_mul]⟩

/-- **McIntosh–Yagi square-function equivalence**: same-angle specialization of
`exists_sectorialSquareFunction_equiv_of_angles`. -/
theorem exists_sectorialSquareFunction_equiv [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (hrange : Dense (LinearMap.range A.toFun : Set X))
    {F G : HInftyBanachAlg (openSector θ)} (hF : F ∈ HInftyZeroIdeal θ) (hF_ne : F ≠ 0)
    (hG : G ∈ HInftyZeroIdeal θ) (hG_ne : G ≠ 0) :
    ∃ C > 0, ∀ x : X,
      ENNReal.ofReal C⁻¹ * A.sectorialSquareFunction ω θ G x ≤ A.sectorialSquareFunction ω θ F x ∧
      A.sectorialSquareFunction ω θ F x ≤ ENNReal.ofReal C * A.sectorialSquareFunction ω θ G x :=
  hA.exists_sectorialSquareFunction_equiv_of_angles hωθ hθ hωθ hθ hrange hF hF_ne hG hG_ne
end McIntoshYagiThm

section HilbertMcIntoshYagi
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {ω : ℝ}

/-- **McIntosh–Yagi quadratic multiplier estimate on Hilbert spaces**: injective specialization of
`exists_lintegral_unboundedSectorCalc_realDilate_le`. -/
theorem exists_lintegral_unboundedSectorCalc_realDilate_le_hilbert (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (hker : A.ker = ⊥)
    {F G : HInftyBanachAlg (openSector θ)} (hF : F ∈ HInftyZeroIdeal θ)
    (hG : G ∈ HInftyZeroIdeal θ) (hG_ne : G ≠ 0) :
    ∃ K > 0, ∀ (f : HInftyBanachAlg (openSector θ)) (x : H),
      (∫⁻ t, (‖if ht : 0 < t then
          A.unboundedSectorCalc ω θ hθ f
            ⟨A.sectorCalc ω θ (bcfZeroExtend (hInftyRealDilate ht F).1) x,
              hA.unboundedSectorCalc_mul_sectorCalc_mem_domain hωθ hθ hker f
                (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF) x⟩
        else 0‖₊ : ℝ≥0∞) ^ 2 ∂posMulHaar) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (K * ‖f‖) * A.sectorialSquareFunction ω θ G x :=
  hA.exists_lintegral_unboundedSectorCalc_realDilate_le hωθ hθ
    (hA.ker_eq_bot_iff_dense_range_hilbert.mp hker) hF hG hG_ne

/-- **McIntosh–Yagi square-function equivalence on Hilbert spaces**: injective specialization of
`exists_sectorialSquareFunction_equiv`. -/
theorem exists_sectorialSquareFunction_equiv_hilbert (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ < Real.pi) (hker : A.ker = ⊥) {F G : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) (hF_ne : F ≠ 0) (hG : G ∈ HInftyZeroIdeal θ) (hG_ne : G ≠ 0) :
    ∃ C > 0, ∀ x : H,
      ENNReal.ofReal C⁻¹ * A.sectorialSquareFunction ω θ G x ≤ A.sectorialSquareFunction ω θ F x ∧
      A.sectorialSquareFunction ω θ F x ≤ ENNReal.ofReal C * A.sectorialSquareFunction ω θ G x :=
  hA.exists_sectorialSquareFunction_equiv hωθ hθ (hA.ker_eq_bot_iff_dense_range_hilbert.mp hker)
    hF hF_ne hG hG_ne

/-- **Dual McIntosh–Yagi square-function equivalence across angles**: uniform equivalence of
$\|\cdot\|^*_F$ and $\|\cdot\|^*_G$ for nonzero $F \in H^\infty_0(\Sigma_{\theta_1})$ and
$G \in H^\infty_0(\Sigma_{\theta_2})$. -/
theorem exists_dualSectorialSquareFunction_equiv_of_angles (hA : A.IsSectorialOfAngle ω)
    {θ₁ θ₂ : ℝ} (hωθ₁ : ω < θ₁) (hθ₁ : θ₁ < Real.pi) (hωθ₂ : ω < θ₂) (hθ₂ : θ₂ < Real.pi)
    (hker : A.ker = ⊥) {F : HInftyBanachAlg (openSector θ₁)} (hF : F ∈ HInftyZeroIdeal θ₁)
    (hF_ne : F ≠ 0) {G : HInftyBanachAlg (openSector θ₂)} (hG : G ∈ HInftyZeroIdeal θ₂)
    (hG_ne : G ≠ 0) :
    ∃ C > 0, ∀ y : H,
      ENNReal.ofReal C⁻¹ * A.dualSectorialSquareFunction ω θ₂ G y ≤
        A.dualSectorialSquareFunction ω θ₁ F y ∧
      A.dualSectorialSquareFunction ω θ₁ F y ≤
        ENNReal.ofReal C * A.dualSectorialSquareFunction ω θ₂ G y := by
  simp only [dualSectorialSquareFunction_def]
  exact hA.adjoint.exists_sectorialSquareFunction_equiv_of_angles hωθ₁ hθ₁ hωθ₂ hθ₂
    (hA.adjoint.ker_eq_bot_iff_dense_range_hilbert.mp (hA.ker_adjoint_eq_bot_of_ker_eq_bot hker))
    hF hF_ne hG hG_ne

/-- **Dual McIntosh–Yagi square-function equivalence**: same-angle specialization of
`exists_dualSectorialSquareFunction_equiv_of_angles`. -/
theorem exists_dualSectorialSquareFunction_equiv (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ < Real.pi) (hker : A.ker = ⊥) {F G : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) (hF_ne : F ≠ 0) (hG : G ∈ HInftyZeroIdeal θ) (hG_ne : G ≠ 0) :
    ∃ C > 0, ∀ y : H,
      ENNReal.ofReal C⁻¹ * A.dualSectorialSquareFunction ω θ G y ≤
        A.dualSectorialSquareFunction ω θ F y ∧
      A.dualSectorialSquareFunction ω θ F y ≤
        ENNReal.ofReal C * A.dualSectorialSquareFunction ω θ G y :=
  hA.exists_dualSectorialSquareFunction_equiv_of_angles hωθ hθ hωθ hθ hker hF hF_ne hG hG_ne

/-- **Square-function pairing bound**: for nonzero $F, G \in H^\infty_0(\Sigma_\theta)$,
there exists $C > 0$ with $|\langle y, x \rangle| \le C\,\|x\|_F\,\|y\|^*_G$. -/
theorem exists_norm_inner_le_mul_squareFunction (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ < Real.pi) (hker : A.ker = ⊥) {F G : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) (hF_ne : F ≠ 0) (hG : G ∈ HInftyZeroIdeal θ) (hG_ne : G ≠ 0) :
    ∃ C > 0, ∀ x y : H, ENNReal.ofReal ‖⟪y, x⟫_ℂ‖ ≤ ENNReal.ofReal C *
      (A.sectorialSquareFunction ω θ F x * A.dualSectorialSquareFunction ω θ G y) := by
  have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
  obtain ⟨K, hK, hFK⟩ := Complex.exists_calderon_partner hθ0 hF hF_ne
  set Ksharp := hInftyConjReflect θ K
  have hKsharp : Ksharp ∈ HInftyZeroIdeal θ := Complex.hInftyConjReflect_mem_hInftyZeroIdeal hK
  have hFK_conj : ∫ t in Ioi (0 : ℝ), bcfZeroExtend F.1 (t : ℂ) *
      starRingEnd ℂ (bcfZeroExtend Ksharp.1 (t : ℂ)) / (t : ℂ) = 1 :=
    (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      have hmem := Complex.ofReal_mem_openSector ht hθ0
      rw [Complex.bcfZeroExtend_of_mem Ksharp.1 hmem, Complex.coe_hInftyConjReflect_apply,
        starRingEnd_self_apply, show K.1 ⟨starRingEnd ℂ (t : ℂ),
          Complex.conj_mem_openSector_iff.mpr hmem⟩ = bcfZeroExtend K.1 (t : ℂ) by
          rw [Complex.bcfZeroExtend_of_mem K.1 hmem]; congr 1
          exact Subtype.ext (Complex.conj_ofReal t)]).trans hFK
  have hKsharp_ne : Ksharp ≠ 0 := fun h0 ↦
    one_ne_zero (hFK_conj.symm.trans (by simp [h0, Complex.bcfZeroExtend_def]))
  obtain ⟨C, hC, hCe⟩ :=
    hA.exists_dualSectorialSquareFunction_equiv hωθ hθ hker hKsharp hKsharp_ne hG hG_ne
  refine ⟨C, hC, fun x y ↦ ?_⟩
  have h1 := hA.norm_inner_le_mul_squareFunction hωθ hθ hker hF hKsharp x y
  rw [hFK_conj, one_mul] at h1
  exact (h1.trans (mul_le_mul' le_rfl (hCe y).2)).trans_eq (by ring)

/-- **Bilinear McIntosh–Yagi functional calculus pairing bound**: for nonzero
$F, G \in H^\infty_0(\Sigma_\theta)$, there exists $C > 0$ such that
$|\langle y, f(A) x \rangle| \le C\,\|f\|_\infty\,\|x\|_F\,\|y\|^*_G$ for all
$f \in H^\infty_0(\Sigma_\theta)$ and $x, y \in H$. -/
theorem exists_norm_inner_sectorCalc_le_mul_squareFunction (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ < Real.pi) (hker : A.ker = ⊥) {F G : HInftyBanachAlg (openSector θ)}
    (hF : F ∈ HInftyZeroIdeal θ) (hF_ne : F ≠ 0) (hG : G ∈ HInftyZeroIdeal θ) (hG_ne : G ≠ 0) :
    ∃ C > 0, ∀ f ∈ HInftyZeroIdeal θ, ∀ x y : H,
      ENNReal.ofReal ‖⟪y, A.sectorCalc ω θ (bcfZeroExtend f.1) x⟫_ℂ‖ ≤ ENNReal.ofReal (C * ‖f‖) *
        (A.sectorialSquareFunction ω θ F x * A.dualSectorialSquareFunction ω θ G y) := by
  obtain ⟨C₁, hC₁, hpair⟩ :=
    hA.exists_norm_inner_le_mul_squareFunction hωθ hθ hker hF hF_ne hG hG_ne
  obtain ⟨K, hK, hmul⟩ :=
    hA.exists_lintegral_unboundedSectorCalc_realDilate_le_hilbert hωθ hθ hker hF hF hF_ne
  refine ⟨C₁ * K, mul_pos hC₁ hK, fun f hf x y ↦ ?_⟩
  have hfx_sq : A.sectorialSquareFunction ω θ F (A.sectorCalc ω θ (bcfZeroExtend f.1) x) ≤
      ENNReal.ofReal (K * ‖f‖) * A.sectorialSquareFunction ω θ F x := by
    refine le_trans (le_of_eq ?_) (hmul f x)
    rw [sectorialSquareFunction_def]; congr 1; refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_posMulHaar] with t ht
    simp only [ht, ↓reduceDIte, hA.unboundedSectorCalc_sectorCalc_apply hωθ hθ hker f
      (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF) x]
    rw [← ContinuousLinearMap.comp_apply,
      ← hA.sectorCalc_mul hωθ hθ.le (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF) hf,
      mul_comm]
  exact ((hpair _ y).trans (mul_le_mul' le_rfl (mul_le_mul' hfx_sq le_rfl))).trans_eq
    (by rw [mul_assoc C₁ K ‖f‖, ENNReal.ofReal_mul hC₁.le]; ring)

end HilbertMcIntoshYagi
end IsSectorialOfAngle

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness for the Calderón reproducing formula and McIntosh–Yagi square-function
equivalence on `LinearPMap.diagOneTwoPMap` with $\varphi(z) = z (1 + z)^{-2}$. -/
theorem diagOneTwoPMap_mcIntoshYagi_witness :
    let φ := sectorRegularizer (Real.pi / 2) (by linarith [Real.pi_pos])
    ∃ x : EuclideanSpace ℂ (Fin 2), x ≠ 0 ∧
      0 < diagOneTwoPMap.sectorialSquareFunction 0 (Real.pi / 2) φ x ∧
      diagOneTwoPMap.sectorialSquareFunction 0 (Real.pi / 2) φ x < ⊤ ∧
      Tendsto (fun p : ℝ × ℝ ↦ ∫ t in Ioc p.1 p.2, diagOneTwoPMap.sectorCalc 0 (Real.pi / 2)
          (fun w ↦ bcfZeroExtend φ.1 ((t : ℂ) * w)) x ∂posMulHaar)
        (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 x) := by
  intro φ
  have hθ0 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have hθ : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hφ : φ ∈ HInftyZeroIdeal (Real.pi / 2) :=
    Complex.sectorRegularizer_mem_hInftyZeroIdeal (Real.pi / 2) hθ
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f : HInftyBanachAlg (openSector (Real.pi / 2)) ↦
      f.1 ⟨1, by simpa using Complex.ofReal_mem_openSector zero_lt_one hθ0⟩) h0
    simp [φ, Complex.coe_sectorRegularizer_apply] at h1
  obtain ⟨F, hF, x, hF_ne, hx_ne, hx_pos, hx_lt⟩ := diagOneTwoPMap_sectorialSquareFunction_witness
  obtain ⟨C, hC, hCe⟩ :=
    isSectorialOfAngle_diagOneTwoPMap.exists_sectorialSquareFunction_equiv_hilbert
      hθ0 hθ ker_diagOneTwoPMap hφ hφ_ne hF hF_ne
  exact ⟨x, hx_ne,
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hC)).ne' hx_pos.ne')
      (hCe x).1, lt_of_le_of_lt (hCe x).2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx_lt),
    isSectorialOfAngle_diagOneTwoPMap.tendsto_calderon_integral_apply hθ0 hθ
      dense_range_diagOneTwoPMap hφ (integral_Ioi_sectorRegularizer_div hθ0 hθ) x⟩
end Witness
end LinearPMap
