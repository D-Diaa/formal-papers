module

public import PaperLib.Analysis.SectorialCalculus.DunfordCalculus
public import PaperLib.Analysis.SectorialCalculus.PosMulHaar

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Sectorial Square Functions, Calderón Partners, and Resolvent-Difference Calculus

This module develops sectorial square functions and analytic ingredients for the Calderón
reproducing formula and McIntosh–Yagi quadratic estimates on complex Banach and Hilbert spaces:

1. **Calderón reproducing partners**: existence of a reproducing partner
   `Complex.exists_calderon_partner` in $H^\infty_0(\Sigma_\theta)$ for any nonzero symbol.
2. **Primal and Hilbert-adjoint sectorial square functions**: `LinearPMap.sectorialSquareFunction`
   and `LinearPMap.dualSectorialSquareFunction` in `[0, ∞]` with respect to
   `MeasureTheory.posMulHaar`, with homogeneity, multiplicative scale invariance, continuity of
   $t \mapsto (F(t\,\cdot))(A)$, Minkowski subadditivity, angle-independence, and sector
   restriction invariance.
3. **Dunford decay bounds and resolvent-difference evaluation**: scale-invariant norm bounds for
   the Dunford integral (`LinearPMap.IsSectorialOfAngle.norm_dunfordSectorIntegral_le_of_mul_decay`)
   and exact evaluation of $(-a)(-a-z)^{-1} - (-b)(-b-z)^{-1}$
   (`LinearPMap.IsSectorialOfAngle.sectorCalc_neg_resolvent_sub`).
4. **Non-vacuity witnesses**: positive finite witness on `LinearPMap.diagOneTwoPMap` and vanishing
   witness on `LinearPMap.projFirstPMap`.

## Main declarations

- `Complex.exists_calderon_partner`: Calderón partner in $H^\infty_0(\Sigma_\theta)$.
- `LinearPMap.sectorialSquareFunction`, `LinearPMap.dualSectorialSquareFunction` and API
  (`_def`, `_sq`, `_zero_symbol`, `_zero_apply`, `_smul_apply`, `_smul_symbol`, `_neg_symbol`,
  `_neg_apply`, `_realDilate_eq`, `continuousOn_sectorCalc_hInftyRealDilate`,
  `continuousOn_sectorCalc_hInftyRealDilate_apply`, `_add_le`, `_symbol_add_le`, `_eq_of_angle`,
  `_hInftyRestrict`).
- `LinearPMap.IsSectorialOfAngle.norm_dunfordSectorIntegral_le_of_mul_decay`,
  `LinearPMap.IsSectorialOfAngle.sectorCalc_neg_resolvent_sub`.
- `LinearPMap.diagOneTwoPMap_sectorialSquareFunction_witness`,
  `LinearPMap.projFirstPMap_sectorialSquareFunction_eq_zero_witness`.

## Source correspondence

- McIntosh (1986), McIntosh–Yagi (1989), Albrecht–Duong–McIntosh (1996), Haase Ch. 5–7;
  Chen–Sun, arXiv:1207.1174, Section 1.3 Eq. (1.5) `eq;SquareFunct` and Theorem 1.8
  `th:SquareFunctEquiv`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Private analytic helpers -/

section PrivateAnalyticHelpers

private lemma integrableOn_min_rpow_div_local {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ min (t ^ s) (t ^ (-s)) / t) (Set.Ioi 0) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := s - 1) (by linarith))).congr_fun
      (fun t ht ↦ by
        dsimp only; rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)),
          Real.rpow_sub ht.1, Real.rpow_one]) measurableSet_Ioc,
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one).congr_fun
      (fun t ht ↦ by
        dsimp only; rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)),
          Real.rpow_sub (zero_lt_one.trans ht), Real.rpow_one]) measurableSet_Ioi⟩

private lemma integral_min_rpow_div_local {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), min (t ^ s) (t ^ (-s)) / t = 2 / s := by
  have hi := integrableOn_min_rpow_div_local hs
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, min (t ^ s) (t ^ (-s)) / t = 1 / s := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t : ℝ ↦ t ^ (s - 1)) fun t ht ↦ by
        dsimp only; rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)),
          Real.rpow_sub ht.1, Real.rpow_one],
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1))]
    simp [Real.zero_rpow hs.ne']
  have h2 : ∫ t in Set.Ioi (1 : ℝ), min (t ^ s) (t ^ (-s)) / t = 1 / s := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ ↦ t ^ (-s - 1))
        fun t (ht : 1 < t) ↦ by
        dsimp only; rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)),
          Real.rpow_sub (zero_lt_one.trans ht), Real.rpow_one],
      integral_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one, Real.one_rpow]
    field_simp [hs.ne']; ring
  rw [h1, h2]; ring

private lemma min_rpow_mul_le {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    min ((r * t) ^ s) ((r * t) ^ (-s)) ≤
      max (r ^ s) (r ^ (-s)) * min (t ^ s) (t ^ (-s)) := by
  rw [mul_min_of_nonneg _ _ (le_trans (by positivity) (le_max_left _ _)),
    Real.mul_rpow hr.le ht.le, Real.mul_rpow hr.le ht.le]
  exact min_le_min (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma rpow_half_lintegral_nnnorm_smul_sq {α : Type*} [MeasurableSpace α]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (μ : Measure α) (c : ℂ)
    (u v : α → E) (huv : ∀ a, u a = c • v a) :
    (∫⁻ a, (‖u a‖₊ : ℝ≥0∞) ^ 2 ∂μ) ^ (1 / 2 : ℝ) =
      (‖c‖₊ : ℝ≥0∞) * (∫⁻ a, (‖v a‖₊ : ℝ≥0∞) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hcongr : (∫⁻ a, (‖u a‖₊ : ℝ≥0∞) ^ 2 ∂μ) =
      (‖c‖₊ : ℝ≥0∞) ^ 2 * ∫⁻ a, (‖v a‖₊ : ℝ≥0∞) ^ 2 ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
    exact lintegral_congr fun a ↦ by rw [huv a, nnNorm_smul, ENNReal.coe_mul, mul_pow]
  rw [hcongr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_two (‖c‖₊ : ℝ≥0∞),
    ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

private lemma norm_one_add_ge_cos_half_local {θ : ℝ} (hθ : θ < Real.pi)
    {z : ℂ} (hz : z ∈ Complex.openSector θ) :
    Real.cos (θ / 2) * (1 + ‖z‖) ≤ ‖1 + z‖ := by
  have hz' := Complex.mem_openSector_iff.mp hz
  have hθ0 : 0 < θ := lt_of_le_of_lt (abs_nonneg z.arg) hz'.2
  have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_le : Real.cos θ ≤ Real.cos z.arg := by
    rw [← Real.cos_abs z.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ.le hz'.2.le
  have hnorm_sq : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, zero_add, Complex.sq_norm, Complex.normSq_apply]; ring
  have hhalf : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have h := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ θ two_ne_zero] at h; linarith
  have hsq : (Real.cos (θ / 2) * (1 + ‖z‖)) ^ 2 ≤ ‖1 + z‖ ^ 2 := by
    rw [hnorm_sq, ← Complex.norm_mul_cos_arg z, mul_pow, hhalf]
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg z))
      (sub_nonneg.mpr hcos_le), mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))
      (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (1 - ‖z‖))]
  nlinarith [norm_nonneg (1 + z), mul_nonneg hcos_pos.le (show (0 : ℝ) ≤ 1 + ‖z‖ by positivity)]

private lemma exp_notMem_closedSector_of_im_mem_Icc {α γ : ℝ} (hγ0 : 0 < γ) (hαγ : α < γ)
    {w : ℂ} (hw : w.im ∈ Set.Icc γ (2 * Real.pi - γ)) :
    Complex.exp w ∉ Complex.closedSector α := by
  have hre : 0 < Real.exp w.re := Real.exp_pos w.re
  rcases le_or_gt w.im Real.pi with hle | hgt
  · rw [show Complex.exp w = Complex.sectorRay w.im (Real.exp w.re) by
      rw [Complex.sectorRay_def, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]]
    exact Complex.sectorRay_notMem_closedSector hre
      (by rw [abs_of_pos (by linarith [hw.1])]; linarith [hw.1])
      (by rw [abs_of_pos (by linarith [hw.1])]; exact hle)
  · rw [show Complex.exp w = Complex.sectorRay (w.im - 2 * Real.pi) (Real.exp w.re) by
      rw [Complex.sectorRay_def, Complex.ofReal_exp, ← Complex.exp_add,
        show (w.re : ℂ) + ((w.im - 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          w - 2 * Real.pi * Complex.I by apply Complex.ext <;> simp,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]]
    have hneg : w.im - 2 * Real.pi < 0 := by linarith [hw.2]
    exact Complex.sectorRay_notMem_closedSector hre
      (by rw [abs_of_neg hneg]; linarith [hw.2]) (by rw [abs_of_neg hneg]; linarith [hgt])

end PrivateAnalyticHelpers

/-! ### Calderón partner on open sectors -/

namespace Complex

/-- **Existence of a Calderón reproducing partner**: for any nonzero
$F \in H^\infty_0(\Sigma_\theta)$ with $\theta > 0$, there exists $G \in H^\infty_0(\Sigma_\theta)$
such that $\int_0^\infty F(t)\,G(t)\,\frac{\mathrm{d}t}{t} = 1$. -/
theorem exists_calderon_partner {θ : ℝ} (hθ0 : 0 < θ)
    {F : HInftyBanachAlg (openSector θ)} (hF : F ∈ HInftyZeroIdeal θ) (hF_ne : F ≠ 0) :
    ∃ G ∈ HInftyZeroIdeal θ,
      ∫ t in Set.Ioi (0 : ℝ),
        (bcfZeroExtend F.1 (t : ℂ) * bcfZeroExtend G.1 (t : ℂ)) / (t : ℂ) = 1 := by
  let Fsharp := hInftyConjReflect θ F
  have hFsharp : Fsharp ∈ HInftyZeroIdeal θ := hInftyConjReflect_mem_hInftyZeroIdeal hF
  have hnot_zero : ∃ t₀ : ℝ, 0 < t₀ ∧ bcfZeroExtend F.1 (t₀ : ℂ) ≠ 0 := by
    by_contra hall; push Not at hall
    have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), bcfZeroExtend F.1 z = 0 := by
      rw [Filter.frequently_iff]; intro U hU
      obtain ⟨V, hVopen, h1V, hVU⟩ := mem_nhdsWithin.mp hU
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVopen 1 h1V
      refine ⟨((1 + r / 2 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hall _ (by linarith)⟩
      · rw [Metric.mem_ball, dist_eq_norm,
          show ((1 + r / 2 : ℝ) : ℂ) - 1 = ((r / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hzero :=
      (F.2.analyticOnNhd (isOpen_openSector θ)).eqOn_zero_of_preconnected_of_frequently_eq_zero
        (isPreconnected_openSector θ) (by simpa using ofReal_mem_openSector zero_lt_one hθ0) hfreq
    exact hF_ne (by ext z; simpa [bcfZeroExtend_of_mem F.1 z.2] using hzero z.2)
  obtain ⟨t₀, ht₀, hFt₀⟩ := hnot_zero
  obtain ⟨s, hs, c, hc, hFb⟩ := isSectorDecay_iff_min_rpow.mp (mem_hInftyZeroIdeal_iff.mp hF)
  let g : ℝ → ℝ := fun t ↦ ‖bcfZeroExtend F.1 (t : ℂ)‖ ^ 2 / t
  have hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)) :=
    ((F.2.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
      ofReal_mem_openSector ht hθ0).norm.pow 2).div continuousOn_id fun _ ht ↦ ne_of_gt ht
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' ((integrableOn_min_rpow_div_local hs).const_mul (c * ‖F‖))
      (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hmem := ofReal_mem_openSector ht hθ0
    have h1 : ‖bcfZeroExtend F.1 (t : ℂ)‖ ≤ c * min (t ^ s) (t ^ (-s)) := by
      simpa only [Complex.norm_real, Real.norm_of_nonneg ht.le] using hFb (t : ℂ) hmem
    dsimp only [g]; rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) ht.le), sq]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul h1 (norm_bcfZeroExtend_le_of_mem_openSector F hmem) (norm_nonneg _)
        (by positivity)) ht.le).trans_eq (by ring)
  set I : ℝ := ∫ t in Set.Ioi (0 : ℝ), g t
  have hI_pos : 0 < I := by
    have hgt₀ : 0 < g t₀ := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hFt₀)) ht₀
    obtain ⟨r, hr, hpos⟩ := Metric.continuousAt_iff.mp
      (hg_cont.continuousAt (isOpen_Ioi.mem_nhds ht₀)) (g t₀ / 2) (half_pos hgt₀)
    let η : ℝ := min r (t₀ / 2); have hη : 0 < η := lt_min hr (half_pos ht₀)
    have hsub : Set.Ioo (t₀ - η) (t₀ + η) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦
      Set.mem_Ioi.mpr (by linarith [ht.1, min_le_right r (t₀ / 2)])
    have h1 : (g t₀ / 2) * (2 * η) ≤ ∫ t in Set.Ioo (t₀ - η) (t₀ + η), g t := by
      calc (g t₀ / 2) * (2 * η)
          = ∫ _ in Set.Ioo (t₀ - η) (t₀ + η), (g t₀ / 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith)]; ring
        _ ≤ ∫ t in Set.Ioo (t₀ - η) (t₀ + η), g t :=
            setIntegral_mono_on (integrableOn_const (hs := by
              rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
              (hg_int.mono_set hsub) measurableSet_Ioo fun t ht ↦ by
                have hdg := hpos (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;>
                  linarith [ht.1, ht.2, min_le_left r (t₀ / 2)])
                rw [Real.dist_eq, abs_lt] at hdg; linarith [hdg.1]
    have h2 : ∫ t in Set.Ioo (t₀ - η) (t₀ + η), g t ≤ I := setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ div_nonneg (sq_nonneg _) ht.le)
      (Eventually.of_forall hsub)
    linarith [mul_pos (half_pos hgt₀) (by positivity : 0 < 2 * η)]
  refine ⟨((I⁻¹ : ℝ) : ℂ) • Fsharp, by
    rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hFsharp, ?_⟩
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (bcfZeroExtend F.1 (t : ℂ) * bcfZeroExtend (((I⁻¹ : ℝ) : ℂ) • Fsharp).1 (t : ℂ)) / (t : ℂ) =
      ((I⁻¹ : ℝ) : ℂ) * ((g t : ℝ) : ℂ) := fun t (ht : 0 < t) ↦ by
    have hmem := ofReal_mem_openSector ht hθ0
    rw [bcfZeroExtend_smul_of_mem _ _ hmem, bcfZeroExtend_of_mem Fsharp.1 hmem,
      coe_hInftyConjReflect_apply,
      show F.1 ⟨starRingEnd ℂ (t : ℂ), conj_mem_openSector_iff.mpr hmem⟩ = bcfZeroExtend F.1 (t : ℂ)
        by rw [bcfZeroExtend_of_mem F.1 hmem]; congr 1; exact Subtype.ext (Complex.conj_ofReal t),
      show bcfZeroExtend F.1 (t : ℂ) *
        (((I⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (bcfZeroExtend F.1 (t : ℂ))) =
        ((I⁻¹ : ℝ) : ℂ) * (bcfZeroExtend F.1 (t : ℂ) *
          starRingEnd ℂ (bcfZeroExtend F.1 (t : ℂ))) by ring,
      Complex.mul_conj', ← Complex.ofReal_pow]
    dsimp only [g]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    show ∫ t in Set.Ioi (0 : ℝ), ((g t : ℝ) : ℂ) = (I : ℂ) by
      simpa [I] using Complex.ofRealCLM.integral_comp_comm hg_int,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hI_pos.ne', Complex.ofReal_one]

end Complex

/-! ### Sectorial square function definitions and API -/

namespace LinearPMap

section SquareFunctionDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma sectorCalc_realDilate_eq_raw (A : X →ₗ.[ℂ] X) {ω θ t : ℝ} (hω : 0 ≤ ω)
    (hωθ : ω < θ) (ht : 0 < t) (F : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F).1) =
      A.sectorCalc ω θ (fun z : ℂ ↦ Complex.bcfZeroExtend F.1 ((t : ℂ) * z)) :=
  sectorCalc_congr hω hωθ fun z hz ↦ by
    rw [Complex.bcfZeroExtend_of_mem _ hz, Complex.coe_hInftyRealDilate_apply,
      Complex.bcfZeroExtend_of_mem _ ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hz)]

section
variable (A : X →ₗ.[ℂ] X) (ω θ : ℝ)

/-- Extended-nonnegative **sectorial square function**
$\|x\|_F = (\int_0^\infty \|(F(t\,\cdot))(A)\,x\|^2\,\mathrm{d}t / t)^{1/2} \in [0, \infty]$
integrated against `MeasureTheory.posMulHaar`. -/
noncomputable def sectorialSquareFunction
    (F : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : X) : ℝ≥0∞ :=
  (∫⁻ t, (‖if ht : 0 < t then
      A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F).1) x
    else 0‖₊ : ℝ≥0∞) ^ 2 ∂MeasureTheory.posMulHaar) ^ (1 / 2 : ℝ)

lemma sectorialSquareFunction_def (F : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : X) :
    A.sectorialSquareFunction ω θ F x = (∫⁻ t, (‖if ht : 0 < t then
        A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F).1) x
      else 0‖₊ : ℝ≥0∞) ^ 2 ∂MeasureTheory.posMulHaar) ^ (1 / 2 : ℝ) := by rfl

lemma sectorialSquareFunction_sq (F : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : X) :
    A.sectorialSquareFunction ω θ F x ^ 2 = ∫⁻ t, (‖if ht : 0 < t then
        A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F).1) x
      else 0‖₊ : ℝ≥0∞) ^ 2 ∂MeasureTheory.posMulHaar := by
  rw [sectorialSquareFunction_def, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]

@[simp, grind =]
lemma sectorialSquareFunction_zero_symbol (x : X) : A.sectorialSquareFunction ω θ 0 x = 0 := by
  rw [sectorialSquareFunction_def]
  have hzero : ∀ t : ℝ, (‖if ht : 0 < t then A.sectorCalc ω θ (Complex.bcfZeroExtend
      (Complex.hInftyRealDilate ht (0 : Complex.HInftyBanachAlg (Complex.openSector θ))).1) x
      else 0‖₊ : ℝ≥0∞) ^ 2 = 0 := fun _ ↦ by
    split_ifs with ht
    · rw [show Complex.bcfZeroExtend (Complex.hInftyRealDilate ht
          (0 : Complex.HInftyBanachAlg (Complex.openSector θ))).1 = 0 by
        ext z; by_cases hz : z ∈ Complex.openSector θ <;> simp [hz]]; simp
    · simp
  simp_rw [hzero]; simp

@[simp, grind =]
lemma sectorialSquareFunction_zero_apply (F : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.sectorialSquareFunction ω θ F 0 = 0 := by
  rw [sectorialSquareFunction_def]
  simp_rw [show ∀ t : ℝ, (‖if ht : 0 < t then A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F).1) 0 else 0‖₊ : ℝ≥0∞) ^ 2 = 0 from
    fun _ ↦ by split_ifs <;> simp]; simp

lemma sectorialSquareFunction_smul_apply (F : Complex.HInftyBanachAlg (Complex.openSector θ))
    (c : ℂ) (x : X) :
    A.sectorialSquareFunction ω θ F (c • x) = (‖c‖₊ : ℝ≥0∞) * A.sectorialSquareFunction ω θ F x :=
  rpow_half_lintegral_nnnorm_smul_sq MeasureTheory.posMulHaar c _ _ fun _ ↦ by split_ifs <;> simp

lemma sectorialSquareFunction_smul_symbol (c : ℂ)
    (F : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : X) :
    A.sectorialSquareFunction ω θ (c • F) x = (‖c‖₊ : ℝ≥0∞) * A.sectorialSquareFunction ω θ F x :=
  rpow_half_lintegral_nnnorm_smul_sq MeasureTheory.posMulHaar c _ _ fun _ ↦ by
    split_ifs with ht
    · have hfun : Complex.bcfZeroExtend (Complex.hInftyRealDilate ht (c • F)).1 =
          fun z : ℂ ↦ c * Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F).1 z := by
        ext z; by_cases hz : z ∈ Complex.openSector θ
        · rw [_root_.map_smul, Complex.bcfZeroExtend_smul_of_mem c _ hz]
        · rw [Complex.bcfZeroExtend_of_notMem _ hz, Complex.bcfZeroExtend_of_notMem _ hz, mul_zero]
      rw [hfun, sectorCalc_smul, _root_.smul_apply]
    · simp

@[simp, grind =]
lemma sectorialSquareFunction_neg_symbol (F : Complex.HInftyBanachAlg (Complex.openSector θ))
    (x : X) : A.sectorialSquareFunction ω θ (-F) x = A.sectorialSquareFunction ω θ F x := by
  rw [show (-F : Complex.HInftyBanachAlg (Complex.openSector θ)) = (-1 : ℂ) • F by simp,
    sectorialSquareFunction_smul_symbol]; simp

@[simp, grind =]
lemma sectorialSquareFunction_neg_apply (F : Complex.HInftyBanachAlg (Complex.openSector θ))
    (x : X) : A.sectorialSquareFunction ω θ F (-x) = A.sectorialSquareFunction ω θ F x := by
  rw [← neg_one_smul ℂ x, sectorialSquareFunction_smul_apply]; simp

end

/-- **Multiplicative scale invariance**: dilating the symbol by $c > 0$ preserves
`LinearPMap.sectorialSquareFunction`. -/
theorem sectorialSquareFunction_realDilate_eq (A : X →ₗ.[ℂ] X) {ω θ c : ℝ}
    (hc : 0 < c) (F : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : X) :
    A.sectorialSquareFunction ω θ (Complex.hInftyRealDilate hc F) x =
      A.sectorialSquareFunction ω θ F x := by
  rw [sectorialSquareFunction_def, sectorialSquareFunction_def]; congr 1
  conv_rhs => rw [← MeasureTheory.lintegral_posMulHaar_mul_right hc]
  refine lintegral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_pos_posMulHaar] with t ht
  have htc : 0 < t * c := mul_pos ht hc
  have hcomp : Complex.hInftyRealDilate ht (Complex.hInftyRealDilate hc F) =
      Complex.hInftyRealDilate htc F := by
    ext z; simp only [Complex.coe_hInftyRealDilate_apply]
    congr 1; apply Subtype.ext; push_cast; ring
  simp only [ht, htc, ↓reduceDIte]
  exact congrArg (fun G ↦ (‖A.sectorCalc ω θ (Complex.bcfZeroExtend G.1) x‖₊ : ℝ≥0∞) ^ 2) hcomp

end SquareFunctionDefs

/-! ### Continuity, Minkowski subadditivity, angle and restriction invariance -/

section SquareFunctionProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

private lemma continuousOn_ray_realDilate (hA : A.IsSectorialOfAngle ω) {θ φ : ℝ}
    (hωφ : ω < |φ|) (hφθ : |φ| < θ) (hθ : θ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ)} (hF : F ∈ Complex.HInftyZeroIdeal θ) :
    ContinuousOn (fun t : ℝ ↦
      ∫ u in Set.Ioi (0 : ℝ),
        (Complex.bcfZeroExtend F.1 ((t : ℂ) * Complex.sectorRay φ u) *
          Complex.exp ((φ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay φ u))
      (Set.Ioi (0 : ℝ)) := by
  let : NormedSpace ℝ (X →L[ℂ] X) := NormedSpace.restrictScalars ℝ ℂ (X →L[ℂ] X)
  intro t₀ (ht₀ : 0 < t₀)
  obtain ⟨s, hs, c, hc, hFb⟩ := Complex.isSectorDecay_iff_min_rpow.mp
    (Complex.mem_hInftyZeroIdeal_iff.mp hF)
  obtain ⟨K, _, hKb⟩ := hA.exists_resolvent_bound (θ := (ω + |φ|) / 2) (by linarith) (by linarith)
  let M : ℝ := max K 1
  have hres : ∀ u : ℝ, 0 < u → ‖A.resolvent (Complex.sectorRay φ u)‖ ≤ M / u := fun u hu ↦ by
    have h1 := (hKb _ (Complex.sectorRay_notMem_closedSector hu (by linarith)
      (hφθ.le.trans hθ))).trans (le_max_left K 1)
    rw [norm_smul, Complex.norm_sectorRay φ hu.le] at h1
    exact (le_div_iff₀' hu).mpr h1
  let K₀ : ℝ := max ((2 * t₀) ^ s) ((t₀ / 2) ^ (-s))
  refine (MeasureTheory.continuousAt_of_dominated (x₀ := t₀)
      (bound := fun u ↦ (c * K₀ * M) * (min (u ^ s) (u ^ (-s)) / u))
      (μ := volume.restrict (Set.Ioi (0 : ℝ))) ?_ ?_
      ((integrableOn_min_rpow_div_local hs).const_mul _) ?_).continuousWithinAt
  · filter_upwards [Metric.ball_mem_nhds t₀ (half_pos ht₀)] with t ht
    have ht_pos : 0 < t := by
      have hd := Metric.mem_ball.mp ht; rw [Real.dist_eq, abs_lt] at hd; linarith
    refine ((hA.integrableOn_dunfordRay hωφ hφθ hθ
      (Complex.mem_hInftyZeroIdeal_iff.mp (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht_pos hF))
      (Complex.hInftyRealDilate ht_pos F).2.continuousOn).congr_fun (fun u (hu : 0 < u) ↦ by
        have hray := Complex.sectorRay_mem_openSector hu hφθ
        rw [Complex.bcfZeroExtend_of_mem _ hray, Complex.coe_hInftyRealDilate_apply,
          Complex.bcfZeroExtend_of_mem _ ((Complex.ofReal_mul_mem_openSector_iff ht_pos).mpr hray)])
      measurableSet_Ioi).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t₀ (half_pos ht₀)] with t ht
    have hd := Metric.mem_ball.mp ht; rw [Real.dist_eq, abs_lt] at hd
    have ht_lo : t₀ / 2 ≤ t := by linarith
    have ht_hi : t ≤ 2 * t₀ := by linarith
    have ht_pos : 0 < t := (half_pos ht₀).trans_le ht_lo
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hF1 : ‖Complex.bcfZeroExtend F.1 ((t : ℂ) * Complex.sectorRay φ u)‖ ≤
        c * (K₀ * min (u ^ s) (u ^ (-s))) := by
      have hb1 := hFb _ ((Complex.ofReal_mul_mem_openSector_iff ht_pos).mpr
        (Complex.sectorRay_mem_openSector hu hφθ))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        Complex.norm_sectorRay φ hu.le] at hb1
      refine hb1.trans (mul_le_mul_of_nonneg_left ((min_rpow_mul_le ht_pos hu).trans
        (mul_le_mul_of_nonneg_right (max_le ((Real.rpow_le_rpow ht_pos.le ht_hi hs.le).trans
          (le_max_left _ _)) ?_) (by positivity))) hc.le)
      rw [Real.rpow_neg ht_pos.le]
      exact (inv_anti₀ (Real.rpow_pos_of_pos (half_pos ht₀) s)
        (Real.rpow_le_rpow (half_pos ht₀).le ht_lo hs.le)).trans
        ((Real.rpow_neg (half_pos ht₀).le s).symm ▸ le_max_right _ _)
    rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (mul_le_mul hF1 (hres u hu) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hmem := (Complex.ofReal_mul_mem_openSector_iff ht₀).mpr
      (Complex.sectorRay_mem_openSector hu hφθ)
    exact ((ContinuousAt.comp (g := Complex.bcfZeroExtend F.1)
      (f := fun t : ℝ ↦ (t : ℂ) * Complex.sectorRay φ u)
      (F.2.continuousOn.continuousAt ((Complex.isOpen_openSector θ).mem_nhds hmem))
      (Complex.continuous_ofReal.mul continuous_const).continuousAt).mul
        continuousAt_const).smul_const (A.resolvent (Complex.sectorRay φ u))

/-- Operator-norm continuity on $(0, \infty)$ of $t \mapsto (F(t\,\cdot))(A)$. -/
theorem continuousOn_sectorCalc_hInftyRealDilate (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ)} (hF : F ∈ Complex.HInftyZeroIdeal θ) :
    ContinuousOn (fun t : ℝ ↦
      if ht : 0 < t then
        A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F).1)
      else 0) (Set.Ioi (0 : ℝ)) := by
  let γ : ℝ := (ω + θ) / 2
  have hγpos : 0 < γ := by dsimp only [γ]; linarith [hA.nonneg]
  have hc_neg := hA.continuousOn_ray_realDilate (φ := -γ)
    (by rw [abs_neg, abs_of_pos hγpos]; dsimp only [γ]; linarith)
    (by rw [abs_neg, abs_of_pos hγpos]; dsimp only [γ]; linarith) hθ hF
  have hc_pos := hA.continuousOn_ray_realDilate (φ := γ)
    (by rw [abs_of_pos hγpos]; dsimp only [γ]; linarith)
    (by rw [abs_of_pos hγpos]; dsimp only [γ]; linarith) hθ hF
  refine ((hc_neg.sub hc_pos).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).congr
    fun t (ht : 0 < t) ↦ ?_
  simp only [ht, ↓reduceDIte]
  rw [sectorCalc_realDilate_eq_raw A hA.nonneg hωθ ht F, sectorCalc_def, dunfordSectorIntegral_def]
  congr 1
  have hray_int : ∀ α : ℝ, |α| = γ → IntegrableOn (fun u : ℝ ↦
      (Complex.bcfZeroExtend F.1 ((t : ℂ) * Complex.sectorRay α u) *
        Complex.exp ((α : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay α u)) (Set.Ioi 0) :=
    fun α hα ↦ by
      have hαθ : |α| < θ := by dsimp only [γ] at hα; linarith
      exact (hA.integrableOn_dunfordRay (by dsimp only [γ] at hα; linarith) hαθ hθ
        (Complex.mem_hInftyZeroIdeal_iff.mp (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF))
        (Complex.hInftyRealDilate ht F).2.continuousOn).congr_fun (fun u (hu : 0 < u) ↦ by
          have hray := Complex.sectorRay_mem_openSector hu hαθ
          dsimp only
          rw [Complex.bcfZeroExtend_of_mem _ hray, Complex.coe_hInftyRealDilate_apply,
            Complex.bcfZeroExtend_of_mem _ ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hray)])
        measurableSet_Ioi
  rw [integral_sub ((hray_int (-γ) (by rw [abs_neg, abs_of_pos hγpos])).congr_fun
      (fun _ _ ↦ by simp only [γ, Complex.ofReal_neg]) measurableSet_Ioi)
      (hray_int γ (abs_of_pos hγpos))]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [γ, Complex.ofReal_neg]

/-- Strong continuity on $(0, \infty)$ of $t \mapsto (F(t\,\cdot))(A)\,x$ for every $x \in X$. -/
theorem continuousOn_sectorCalc_hInftyRealDilate_apply (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ)} (hF : F ∈ Complex.HInftyZeroIdeal θ)
    (x : X) :
    ContinuousOn (fun t : ℝ ↦
      if ht : 0 < t then
        A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F).1) x
      else 0) (Set.Ioi (0 : ℝ)) :=
  ((ContinuousLinearMap.apply ℂ X x).continuous.comp_continuousOn
    (hA.continuousOn_sectorCalc_hInftyRealDilate hωθ hθ hF)).congr fun _ (ht : 0 < _) ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, ht, ↓reduceDIte]

private lemma aemeasurable_realDilate_nnnorm (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ)} (hF : F ∈ Complex.HInftyZeroIdeal θ)
    (x : X) :
    AEMeasurable (fun t : ℝ ↦
      (‖if ht : 0 < t then
          A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F).1) x
        else 0‖₊ : ℝ≥0∞)) MeasureTheory.posMulHaar := by
  have hm := (ENNReal.continuous_coe.comp_continuousOn (continuous_nnNorm.comp_continuousOn
    (hA.continuousOn_sectorCalc_hInftyRealDilate_apply hωθ hθ hF x))).aemeasurable (μ := volume)
    measurableSet_Ioi
  rw [MeasureTheory.posMulHaar_def]
  exact hm.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)

private lemma sectorialSquareFunction_le_add_of_pointwise (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {F₀ F₁ F₂ : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hF₁ : F₁ ∈ Complex.HInftyZeroIdeal θ) (hF₂ : F₂ ∈ Complex.HInftyZeroIdeal θ)
    (x₀ x₁ x₂ : X)
    (hpt : ∀ {t : ℝ} (ht : 0 < t),
      A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F₀).1) x₀ =
        A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F₁).1) x₁ +
          A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F₂).1) x₂) :
    A.sectorialSquareFunction ω θ F₀ x₀ ≤
      A.sectorialSquareFunction ω θ F₁ x₁ + A.sectorialSquareFunction ω θ F₂ x₂ := by
  let u : ℝ → ℝ≥0∞ := fun t ↦ (‖if ht : 0 < t then
    A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F₁).1) x₁ else 0‖₊ : ℝ≥0∞)
  let v : ℝ → ℝ≥0∞ := fun t ↦ (‖if ht : 0 < t then
    A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F₂).1) x₂ else 0‖₊ : ℝ≥0∞)
  have hle : ∫⁻ t, (‖if ht : 0 < t then
        A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F₀).1) x₀
      else 0‖₊ : ℝ≥0∞) ^ 2 ∂MeasureTheory.posMulHaar ≤
      ∫⁻ t, (u + v) t ^ (2 : ℝ) ∂MeasureTheory.posMulHaar := by
    refine lintegral_mono_ae ?_
    filter_upwards [MeasureTheory.ae_pos_posMulHaar] with t ht
    simp only [ht, ↓reduceDIte]
    rw [hpt ht, ← ENNReal.rpow_two, Pi.add_apply]
    refine ENNReal.rpow_le_rpow ?_ zero_le_two
    dsimp only [u, v]; simp only [ht, ↓reduceDIte]
    rw [← ENNReal.coe_add]; exact ENNReal.coe_le_coe.mpr (nnNorm_add_le _ _)
  have hmink : (∫⁻ t, (u + v) t ^ (2 : ℝ) ∂MeasureTheory.posMulHaar) ^ (1 / 2 : ℝ) ≤
      (∫⁻ t, u t ^ (2 : ℝ) ∂MeasureTheory.posMulHaar) ^ (1 / 2 : ℝ) +
        (∫⁻ t, v t ^ (2 : ℝ) ∂MeasureTheory.posMulHaar) ^ (1 / 2 : ℝ) := by
    simpa [one_div] using ENNReal.lintegral_Lp_add_le
      (hA.aemeasurable_realDilate_nnnorm hωθ hθ hF₁ x₁)
      (hA.aemeasurable_realDilate_nnnorm hωθ hθ hF₂ x₂) (by norm_num : (1 : ℝ) ≤ 2)
  have hrp : ∀ w : ℝ → ℝ≥0∞, (∫⁻ t, w t ^ (2 : ℝ) ∂MeasureTheory.posMulHaar) ^ (1 / 2 : ℝ) =
      (∫⁻ t, w t ^ 2 ∂MeasureTheory.posMulHaar) ^ (1 / 2 : ℝ) := fun w ↦ by
    congr 1; exact lintegral_congr fun t ↦ ENNReal.rpow_two (w t)
  exact (ENNReal.rpow_le_rpow hle (by positivity)).trans
    (hmink.trans_eq (by rw [hrp u, hrp v]; rfl))

/-- **Minkowski subadditivity in the vector argument**: $\|x + y\|_F \le \|x\|_F + \|y\|_F$. -/
theorem sectorialSquareFunction_add_le (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ)} (hF : F ∈ Complex.HInftyZeroIdeal θ)
    (x y : X) :
    A.sectorialSquareFunction ω θ F (x + y) ≤
      A.sectorialSquareFunction ω θ F x + A.sectorialSquareFunction ω θ F y :=
  hA.sectorialSquareFunction_le_add_of_pointwise hωθ hθ hF hF (x + y) x y
    fun _ ↦ ContinuousLinearMap.map_add _ x y

/-- **Minkowski subadditivity in the symbol**: $\|x\|_{F_1 + F_2} \le \|x\|_{F_1} + \|x\|_{F_2}$. -/
theorem sectorialSquareFunction_symbol_add_le (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {F₁ F₂ : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hF₁ : F₁ ∈ Complex.HInftyZeroIdeal θ) (hF₂ : F₂ ∈ Complex.HInftyZeroIdeal θ) (x : X) :
    A.sectorialSquareFunction ω θ (F₁ + F₂) x ≤
      A.sectorialSquareFunction ω θ F₁ x + A.sectorialSquareFunction ω θ F₂ x := by
  refine hA.sectorialSquareFunction_le_add_of_pointwise hωθ hθ hF₁ hF₂ x x x fun {t} ht ↦ ?_
  have h1 := Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF₁
  have h2 := Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF₂
  have hadd : A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht (F₁ + F₂)).1) =
      A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F₁).1 +
        Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F₂).1) :=
    sectorCalc_congr hA.nonneg hωθ fun z hz ↦ by
      rw [_root_.map_add, Complex.bcfZeroExtend_add_of_mem _ _ hz, Pi.add_apply]
  rw [hadd, sectorCalc_add hA hωθ hθ (Complex.mem_hInftyZeroIdeal_iff.mp h1)
    (Complex.hInftyRealDilate ht F₁).2.continuousOn (Complex.mem_hInftyZeroIdeal_iff.mp h2)
    (Complex.hInftyRealDilate ht F₂).2.continuousOn, _root_.add_apply]

/-- Independence of `LinearPMap.sectorialSquareFunction` from the sectorial angle parameter. -/
theorem sectorialSquareFunction_eq_of_angle [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {ω' θ : ℝ} (hω : ω ≤ ω') (hωθ : ω < θ) (hω'θ : ω' < θ) (hθ : θ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ)} (hF : F ∈ Complex.HInftyZeroIdeal θ)
    (x : X) :
    A.sectorialSquareFunction ω θ F x = A.sectorialSquareFunction ω' θ F x := by
  rw [sectorialSquareFunction_def, sectorialSquareFunction_def]; congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_pos_posMulHaar] with t ht
  simp only [ht, ↓reduceDIte]
  rw [hA.sectorCalc_eq_of_angle hω hωθ hω'θ le_rfl hθ (Complex.hInftyRealDilate ht F).2
    (Complex.mem_hInftyZeroIdeal_iff.mp (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF))]

/-- Invariance of `LinearPMap.sectorialSquareFunction` under sector restriction. -/
theorem sectorialSquareFunction_hInftyRestrict [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ₁ θ₂ : ℝ} (hωθ₁ : ω < θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ₂)} (hF : F ∈ Complex.HInftyZeroIdeal θ₂)
    (x : X) :
    A.sectorialSquareFunction ω θ₁ (Complex.hInftyRestrict hθ₁₂ F) x =
      A.sectorialSquareFunction ω θ₂ F x := by
  rw [sectorialSquareFunction_def, sectorialSquareFunction_def]; congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_pos_posMulHaar] with t ht
  have hcomm : Complex.hInftyRealDilate ht (Complex.hInftyRestrict hθ₁₂ F) =
      Complex.hInftyRestrict hθ₁₂ (Complex.hInftyRealDilate ht F) := by
    ext z; simp only [Complex.coe_hInftyRealDilate_apply, Complex.coe_hInftyRestrict_apply]
  simp only [ht, ↓reduceDIte]
  rw [hcomm, hA.sectorCalc_hInftyRestrict hωθ₁ hθ₁₂ hθ₂
    (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF)]

end IsSectorialOfAngle

end SquareFunctionProperties

/-! ### Dual (Hilbert-adjoint) sectorial square function -/

section DualSquareFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section
variable (A : H →ₗ.[ℂ] H) (ω θ : ℝ)

/-- Dual sectorial square function $\|x\|^*_G = \|x\|_{A^\dagger, G}$. -/
noncomputable def dualSectorialSquareFunction
    (G : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : H) : ℝ≥0∞ :=
  A.adjoint.sectorialSquareFunction ω θ G x

lemma dualSectorialSquareFunction_def (G : Complex.HInftyBanachAlg (Complex.openSector θ))
    (x : H) : A.dualSectorialSquareFunction ω θ G x = A.adjoint.sectorialSquareFunction ω θ G x :=
  by rfl

lemma dualSectorialSquareFunction_sq (G : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : H) :
    A.dualSectorialSquareFunction ω θ G x ^ 2 = ∫⁻ t, (‖if ht : 0 < t then
        A.adjoint.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht G).1) x
      else 0‖₊ : ℝ≥0∞) ^ 2 ∂MeasureTheory.posMulHaar :=
  A.adjoint.sectorialSquareFunction_sq ω θ G x

@[simp, grind =]
lemma dualSectorialSquareFunction_zero_symbol (x : H) : A.dualSectorialSquareFunction ω θ 0 x = 0 :=
  A.adjoint.sectorialSquareFunction_zero_symbol ω θ x

@[simp, grind =]
lemma dualSectorialSquareFunction_zero_apply (G : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.dualSectorialSquareFunction ω θ G 0 = 0 := A.adjoint.sectorialSquareFunction_zero_apply ω θ G

lemma dualSectorialSquareFunction_smul_apply (G : Complex.HInftyBanachAlg (Complex.openSector θ))
    (c : ℂ) (x : H) :
    A.dualSectorialSquareFunction ω θ G (c • x) =
      (‖c‖₊ : ℝ≥0∞) * A.dualSectorialSquareFunction ω θ G x :=
  A.adjoint.sectorialSquareFunction_smul_apply ω θ G c x

lemma dualSectorialSquareFunction_smul_symbol (c : ℂ)
    (G : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : H) :
    A.dualSectorialSquareFunction ω θ (c • G) x =
      (‖c‖₊ : ℝ≥0∞) * A.dualSectorialSquareFunction ω θ G x :=
  A.adjoint.sectorialSquareFunction_smul_symbol ω θ c G x

@[simp, grind =]
lemma dualSectorialSquareFunction_neg_symbol (G : Complex.HInftyBanachAlg (Complex.openSector θ))
    (x : H) : A.dualSectorialSquareFunction ω θ (-G) x = A.dualSectorialSquareFunction ω θ G x :=
  A.adjoint.sectorialSquareFunction_neg_symbol ω θ G x

@[simp, grind =]
lemma dualSectorialSquareFunction_neg_apply (G : Complex.HInftyBanachAlg (Complex.openSector θ))
    (x : H) : A.dualSectorialSquareFunction ω θ G (-x) = A.dualSectorialSquareFunction ω θ G x :=
  A.adjoint.sectorialSquareFunction_neg_apply ω θ G x

end

theorem dualSectorialSquareFunction_realDilate_eq (A : H →ₗ.[ℂ] H) {ω θ c : ℝ}
    (hc : 0 < c) (G : Complex.HInftyBanachAlg (Complex.openSector θ)) (x : H) :
    A.dualSectorialSquareFunction ω θ (Complex.hInftyRealDilate hc G) x =
      A.dualSectorialSquareFunction ω θ G x :=
  A.adjoint.sectorialSquareFunction_realDilate_eq hc G x

namespace IsSectorialOfAngle

variable {A : H →ₗ.[ℂ] H} {ω : ℝ}

theorem dualSectorialSquareFunction_add_le (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {G : Complex.HInftyBanachAlg (Complex.openSector θ)} (hG : G ∈ Complex.HInftyZeroIdeal θ)
    (x y : H) : A.dualSectorialSquareFunction ω θ G (x + y) ≤
      A.dualSectorialSquareFunction ω θ G x + A.dualSectorialSquareFunction ω θ G y :=
  hA.adjoint.sectorialSquareFunction_add_le hωθ hθ hG x y

theorem dualSectorialSquareFunction_symbol_add_le (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi) {G₁ G₂ : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hG₁ : G₁ ∈ Complex.HInftyZeroIdeal θ) (hG₂ : G₂ ∈ Complex.HInftyZeroIdeal θ) (x : H) :
    A.dualSectorialSquareFunction ω θ (G₁ + G₂) x ≤
      A.dualSectorialSquareFunction ω θ G₁ x + A.dualSectorialSquareFunction ω θ G₂ x :=
  hA.adjoint.sectorialSquareFunction_symbol_add_le hωθ hθ hG₁ hG₂ x

theorem dualSectorialSquareFunction_eq_of_angle (hA : A.IsSectorialOfAngle ω) {ω' θ : ℝ}
    (hω : ω ≤ ω') (hωθ : ω < θ) (hω'θ : ω' < θ) (hθ : θ ≤ Real.pi)
    {G : Complex.HInftyBanachAlg (Complex.openSector θ)} (hG : G ∈ Complex.HInftyZeroIdeal θ)
    (x : H) : A.dualSectorialSquareFunction ω θ G x = A.dualSectorialSquareFunction ω' θ G x :=
  hA.adjoint.sectorialSquareFunction_eq_of_angle hω hωθ hω'θ hθ hG x

theorem dualSectorialSquareFunction_hInftyRestrict (hA : A.IsSectorialOfAngle ω) {θ₁ θ₂ : ℝ}
    (hωθ₁ : ω < θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ Real.pi)
    {G : Complex.HInftyBanachAlg (Complex.openSector θ₂)} (hG : G ∈ Complex.HInftyZeroIdeal θ₂)
    (x : H) : A.dualSectorialSquareFunction ω θ₁ (Complex.hInftyRestrict hθ₁₂ G) x =
      A.dualSectorialSquareFunction ω θ₂ G x :=
  hA.adjoint.sectorialSquareFunction_hInftyRestrict hωθ₁ hθ₁₂ hθ₂ hG x

end IsSectorialOfAngle

end DualSquareFunction

/-! ### Calderón reproducing formula -/

section CalderonReproducing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- Scale-invariant operator-norm bound for `dunfordSectorIntegral` under two-sided power decay
$\|f(z)\| \le c \min((a\|z\|)^s, (a\|z\|)^{-s})$ on $\Sigma_\theta$. -/
theorem norm_dunfordSectorIntegral_le_of_mul_decay (hA : A.IsSectorialOfAngle ω)
    {γ θ s c K a : ℝ} (hωγ : ω < γ) (hγθ : γ < θ) (hθ : θ ≤ Real.pi)
    (hs : 0 < s) (hc : 0 ≤ c) (ha : 0 < a)
    {f : ℂ → ℂ} (hcont : ContinuousOn f (Complex.openSector θ))
    (hf : ∀ z ∈ Complex.openSector θ, ‖f z‖ ≤ c * min ((a * ‖z‖) ^ s) ((a * ‖z‖) ^ (-s)))
    (hres_pos : ∀ t : ℝ, 0 < t →
      ‖Complex.sectorRay γ t • A.resolvent (Complex.sectorRay γ t)‖ ≤ K)
    (hres_neg : ∀ t : ℝ, 0 < t →
      ‖Complex.sectorRay (-γ) t • A.resolvent (Complex.sectorRay (-γ) t)‖ ≤ K) :
    ‖dunfordSectorIntegral A γ f‖ ≤ 2 * c * K / (Real.pi * s) := by
  have hγpos : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hK : 0 ≤ K := (norm_nonneg _).trans (hres_pos 1 zero_lt_one)
  have hdec : Complex.IsSectorDecay θ f := Complex.isSectorDecay_iff_min_rpow.mpr
    ⟨s, hs, c * max (a ^ s) (a ^ (-s)) + 1,
      by linarith [mul_nonneg hc (le_trans (by positivity) (le_max_left (a ^ s) (a ^ (-s))))],
      fun z hz ↦ (hf z hz).trans <| by
        have h1 := mul_le_mul_of_nonneg_left
          (min_rpow_mul_le (s := s) ha (norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hz).1)) hc
        nlinarith [show 0 ≤ min (‖z‖ ^ s) (‖z‖ ^ (-s)) by positivity]⟩
  have hr_int : ∀ α : ℝ, |α| = γ → IntegrableOn (fun t : ℝ ↦
      (f (Complex.sectorRay α t) * Complex.exp ((α : ℂ) * Complex.I)) •
        A.resolvent (Complex.sectorRay α t)) (Set.Ioi 0) := fun α hα ↦
    hA.integrableOn_dunfordRay (by linarith) (by linarith) hθ hdec hcont
  have hint := ((hr_int (-γ) (by rw [abs_neg, abs_of_pos hγpos])).congr_fun
    (fun _ _ ↦ by push_cast; rfl) measurableSet_Ioi).sub (hr_int γ (abs_of_pos hγpos))
  have hchg_int : IntegrableOn (fun t : ℝ ↦ min ((a * t) ^ s) ((a * t) ^ (-s)) / t) (Set.Ioi 0) :=
    Integrable.mono' ((integrableOn_min_rpow_div_local hs).const_mul (max (a ^ s) (a ^ (-s))))
      ((((measurable_const.mul measurable_id).pow_const s).min
        ((measurable_const.mul measurable_id).pow_const (-s))).div
        measurable_id).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          rw [Real.norm_of_nonneg (div_nonneg (by positivity) ht.le)]
          exact (div_le_div_of_nonneg_right
            (min_rpow_mul_le (s := s) ha ht) ht.le).trans_eq (by ring))
  have hchg_val : ∫ t in Set.Ioi (0 : ℝ), min ((a * t) ^ s) ((a * t) ^ (-s)) / t = 2 / s := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        (show min ((a * t) ^ s) ((a * t) ^ (-s)) / t =
          a * (min ((a * t) ^ s) ((a * t) ^ (-s)) / (a * t)) by field_simp [ha.ne']),
      integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ min (u ^ s) (u ^ (-s)) / u) 0 ha,
      mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
      integral_min_rpow_div_local hs]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(f (Complex.sectorRay (-γ) t) * Complex.exp (-(γ : ℂ) * Complex.I)) •
          A.resolvent (Complex.sectorRay (-γ) t) -
        (f (Complex.sectorRay γ t) * Complex.exp ((γ : ℂ) * Complex.I)) •
          A.resolvent (Complex.sectorRay γ t)‖ ≤
      (2 * c * K) * (min ((a * t) ^ s) ((a * t) ^ (-s)) / t) := fun t (ht0 : 0 < t) ↦ by
    have hrb : ∀ (α : ℝ), |α| < θ →
        ‖Complex.sectorRay α t • A.resolvent (Complex.sectorRay α t)‖ ≤ K →
        ‖(f (Complex.sectorRay α t) * Complex.exp ((α : ℂ) * Complex.I)) •
            A.resolvent (Complex.sectorRay α t)‖ ≤
          c * K * (min ((a * t) ^ s) ((a * t) ^ (-s)) / t) := fun α hα hresα ↦ by
      have hn := Complex.norm_sectorRay α ht0.le
      rw [norm_smul, hn] at hresα
      rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (mul_le_mul (by simpa only [hn] using hf _ (Complex.sectorRay_mem_openSector ht0 hα))
        ((le_div_iff₀' ht0).mpr hresα) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 := hrb (-γ) (by rwa [abs_neg, abs_of_pos hγpos]) (hres_neg t ht0)
    have h2 := hrb γ (by rwa [abs_of_pos hγpos]) (hres_pos t ht0)
    push_cast at h1; exact (norm_sub_le _ _).trans (by linarith)
  rw [dunfordSectorIntegral_def, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  exact (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on hint.norm (hchg_int.const_mul _) measurableSet_Ioi hpt).trans_eq
      (by rw [integral_const_mul, hchg_val]))) (by positivity)).trans_eq
    (by field_simp [Real.pi_pos.ne', hs.ne'])

private noncomputable def rectInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (a b c d : ℝ) : E :=
  (∫ x : ℝ in a..b, F ((x : ℂ) + (c : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, F ((x : ℂ) + (d : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in c..d, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in c..d, F ((a : ℂ) + (y : ℂ) * Complex.I))

private lemma rectInt_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {a b c d : ℝ}
    (hF : DifferentiableOn ℂ F (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectInt F a b c d = 0 := by
  simpa [rectInt, Complex.add_re, Complex.add_im] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((a : ℂ) + (c : ℂ) * Complex.I) ((b : ℂ) + (d : ℂ) * Complex.I)
      (by simpa [Complex.add_re, Complex.add_im] using hF)

private lemma rectInt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : ℂ → E} {a b c d : ℝ}
    (hFc : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b)
    (hFd : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b)
    (hFb : IntervalIntegrable (fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d)
    (hFa : IntervalIntegrable (fun y : ℝ ↦ F ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d)
    (hGc : IntervalIntegrable (fun x : ℝ ↦ G ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b)
    (hGd : IntervalIntegrable (fun x : ℝ ↦ G ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b)
    (hGb : IntervalIntegrable (fun y : ℝ ↦ G ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d)
    (hGa : IntervalIntegrable (fun y : ℝ ↦ G ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d) :
    rectInt (fun w ↦ F w + G w) a b c d = rectInt F a b c d + rectInt G a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_add hFc hGc, intervalIntegral.integral_add hFd hGd,
    intervalIntegral.integral_add hFb hGb, intervalIntegral.integral_add hFa hGa,
    smul_add, smul_add]; abel

private lemma rectInt_inv_local {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectInt (fun w : ℂ ↦ w⁻¹) a b c d = 2 * Real.pi * Complex.I := by
  have hh : ∀ {y : ℝ}, y ≠ 0 → ∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      Complex.log ((b : ℂ) + (y : ℂ) * Complex.I) -
        Complex.log ((a : ℂ) + (y : ℂ) * Complex.I) := fun {y} hy ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Complex.log ((x : ℂ) + (y : ℂ) * Complex.I))
      (fun x _ ↦ by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.hasDerivAt_log (Or.inr (by simpa using hy))).comp x
            ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)))
      (((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀ fun _ _ h0 ↦
        hy (by simpa using congrArg Complex.im h0)).intervalIntegrable)
  have hv : ∀ {x : ℝ} {σ : ℂ}, σ = 1 ∨ σ = -1 → 0 < (σ * (x : ℂ)).re →
      Complex.I * (∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        Complex.log (σ * ((x : ℂ) + (d : ℂ) * Complex.I)) -
          Complex.log (σ * ((x : ℂ) + (c : ℂ) * Complex.I)) := fun {x σ} hσ hre ↦ by
    rw [← intervalIntegral.integral_const_mul]
    have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hxne : x ≠ 0 := fun h0 ↦ by simp [h0] at hre
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ Complex.log (σ * ((x : ℂ) + (y : ℂ) * Complex.I)))
      (fun y _ ↦ by
        have hslit : σ * ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := Or.inl (by
          rcases hσ with rfl | rfl <;> simpa using hre)
        have hd1 := (Complex.hasDerivAt_log hslit).comp y
          ((((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add _).const_mul σ)
        have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 ↦
          hxne (by simpa using congrArg Complex.re h0)
        rw [show (σ * ((x : ℂ) + (y : ℂ) * Complex.I))⁻¹ * (σ * (Complex.ofRealCLM 1 * Complex.I)) =
          Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ by
            simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
            field_simp [hσne, hne]] at hd1
        simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hd1)
      ((((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀
        fun _ _ h0 ↦ hxne (by simpa using congrArg Complex.re h0)).intervalIntegrable).const_mul _)
  dsimp only [rectInt]
  rw [hh hc.ne, hh hd.ne', smul_eq_mul, smul_eq_mul, hv (Or.inl rfl) (by simpa using hb),
    hv (Or.inr rfl) (by simp; linarith), one_mul, one_mul, neg_one_mul, neg_one_mul]
  have hp : Complex.log ((a : ℂ) + (d : ℂ) * Complex.I) -
      Complex.log (-((a : ℂ) + (d : ℂ) * Complex.I)) = Real.pi * Complex.I := by
    rw [Complex.log, Complex.log, norm_neg,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using hd)]; push_cast; ring
  have hn : Complex.log ((a : ℂ) + (c : ℂ) * Complex.I) -
      Complex.log (-((a : ℂ) + (c : ℂ) * Complex.I)) = -(Real.pi * Complex.I) := by
    rw [Complex.log, Complex.log, norm_neg,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hc)]; push_cast; ring
  linear_combination hp - hn

private lemma rectInt_inv_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a b c d : ℝ} {w₀ : ℂ} (hx : w₀.re ∈ Set.Ioo a b) (hy : w₀.im ∈ Set.Ioo c d)
    (v : E) :
    rectInt (fun w : ℂ ↦ (w - w₀)⁻¹ • v) a b c d = (2 * Real.pi * Complex.I) • v := by
  have hsub_h : ∀ y : ℝ, ∫ x : ℝ in a..b, (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ • v =
      (∫ x : ℝ in a - w₀.re..b - w₀.re, ((x : ℂ) + ((y - w₀.im : ℝ) : ℂ) * Complex.I)⁻¹) • v :=
    fun y ↦ by
      rw [intervalIntegral.integral_smul_const]; congr 1
      have hc := intervalIntegral.integral_comp_add_left (a := a - w₀.re) (b := b - w₀.re)
        (f := fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹) w₀.re
      simp only [add_sub_cancel] at hc
      rw [← hc]; exact intervalIntegral.integral_congr fun x _ ↦ congrArg Inv.inv (by
        apply Complex.ext <;> simp)
  have hsub_v : ∀ x : ℝ, ∫ y : ℝ in c..d, (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ • v =
      (∫ y : ℝ in c - w₀.im..d - w₀.im, (((x - w₀.re : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹) • v :=
    fun x ↦ by
      rw [intervalIntegral.integral_smul_const]; congr 1
      have hc := intervalIntegral.integral_comp_add_left (a := c - w₀.im) (b := d - w₀.im)
        (f := fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹) w₀.im
      simp only [add_sub_cancel] at hc
      rw [← hc]; exact intervalIntegral.integral_congr fun y _ ↦ congrArg Inv.inv (by
        apply Complex.ext <;> simp)
  rw [show rectInt (fun w : ℂ ↦ (w - w₀)⁻¹ • v) a b c d =
      rectInt (fun w : ℂ ↦ w⁻¹) (a - w₀.re) (b - w₀.re) (c - w₀.im) (d - w₀.im) • v by
        dsimp only [rectInt]
        rw [hsub_h c, hsub_h d, hsub_v b, hsub_v a, smul_smul, smul_smul, ← sub_smul, ← add_smul,
          ← sub_smul, smul_eq_mul, smul_eq_mul],
    rectInt_inv_local (sub_neg.mpr hx.1) (sub_pos.mpr hx.2) (sub_neg.mpr hy.1) (sub_pos.mpr hy.2)]

private lemma tendsto_intervalIntegral_exp_Ioi_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : IntegrableOn g (Set.Ioi 0)) :
    Tendsto (fun n : ℕ ↦ ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ), g t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), g t)) := by
  simp_rw [show ∀ n : ℕ, ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ), g t =
      ∫ t in Set.Ioi (0 : ℝ),
        (Set.Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ))).indicator g t from fun n ↦ by
    rw [intervalIntegral.integral_of_le (Real.exp_le_exp.mpr (by linarith)),
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr fun _ (ht : _ ∈ Set.Ioc _ _) ↦ lt_trans (Real.exp_pos _) ht.1,
      MeasureTheory.integral_indicator measurableSet_Ioc]]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
    (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Set.Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) <;> simp [ht]) hg.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds ht),
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop t)] with n hn1 hn2
  exact (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hn1, hn2⟩) g).symm

private lemma norm_neg_resolvent_sub_le {a b u v : ℝ} {z : ℂ} (hu : 0 < u) (hv : 0 < v)
    (hlu : u ≤ ‖-(a : ℂ) - z‖) (hlv : v ≤ ‖-(b : ℂ) - z‖) :
    ‖-(a : ℂ) * (-(a : ℂ) - z)⁻¹ - -(b : ℂ) * (-(b : ℂ) - z)⁻¹‖ ≤
      |a - b| * (‖z‖ * u⁻¹ * v⁻¹) := by
  have hnea : -(a : ℂ) - z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlu; linarith
  have hneb : -(b : ℂ) - z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlv; linarith
  rw [show -(a : ℂ) * (-(a : ℂ) - z)⁻¹ - -(b : ℂ) * (-(b : ℂ) - z)⁻¹ =
      ((a : ℂ) - (b : ℂ)) * (z * (-(a : ℂ) - z)⁻¹ * (-(b : ℂ) - z)⁻¹) by
      field_simp [hnea, hneb]; ring,
    norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
    show ‖(a : ℂ) - (b : ℂ)‖ = |a - b| by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hu hlu)
    (norm_nonneg _)) (inv_anti₀ hv hlv) (by positivity) (by positivity)) (abs_nonneg _)

private lemma isSectorDecay_neg_resolvent_sub {θ a b : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (ha : 0 < a) (hb : 0 < b) :
    Complex.IsSectorDecay θ
      (fun z : ℂ ↦ -(a : ℂ) * (-(a : ℂ) - z)⁻¹ - -(b : ℂ) * (-(b : ℂ) - z)⁻¹) := by
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hma : 0 < min a 1 := lt_min ha zero_lt_one; have hmb : 0 < min b 1 := lt_min hb zero_lt_one
  refine Complex.isSectorDecay_iff.mpr ⟨1, zero_lt_one,
    (|a - b| + 1) / (Real.cos (θ / 2) ^ 2 * (min a 1 * min b 1)), by positivity, fun z hz ↦ ?_⟩
  have hlb : ∀ {r : ℝ}, 0 < r →
      Real.cos (θ / 2) * min r 1 * (1 + ‖z‖) ≤ ‖-(r : ℂ) - z‖ := fun {r} hr ↦ by
    have h1 := norm_one_add_ge_cos_half_local hθπ
      ((Complex.ofReal_mul_mem_openSector_iff (inv_pos.mpr hr)).mpr hz)
    rw [show -(r : ℂ) - z = -(r : ℂ) * (1 + ((r⁻¹ : ℝ) : ℂ) * z) by
        push_cast; field_simp [hr.ne']; ring,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at h1
    have h2 : Real.cos (θ / 2) * (r + ‖z‖) ≤ r * ‖1 + ((r⁻¹ : ℝ) : ℂ) * z‖ :=
      (show Real.cos (θ / 2) * (r + ‖z‖) = r * (Real.cos (θ / 2) * (1 + r⁻¹ * ‖z‖)) by
        field_simp [hr.ne']).trans_le (mul_le_mul_of_nonneg_left h1 hr.le)
    have h3 : min r 1 * (1 + ‖z‖) ≤ r + ‖z‖ := by
      nlinarith [min_le_left r 1, min_le_right r 1, norm_nonneg z]
    exact ((mul_assoc (Real.cos (θ / 2)) (min r 1) (1 + ‖z‖)).symm ▸
      mul_le_mul_of_nonneg_left h3 hcos.le).trans h2
  have hfb := norm_neg_resolvent_sub_le (mul_pos (mul_pos hcos hma) (by positivity))
    (mul_pos (mul_pos hcos hmb) (by positivity)) (hlb ha) (hlb hb)
  rw [Real.rpow_one, show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine hfb.trans ?_
  rw [show |a - b| * (‖z‖ * (Real.cos (θ / 2) * min a 1 * (1 + ‖z‖))⁻¹ *
      (Real.cos (θ / 2) * min b 1 * (1 + ‖z‖))⁻¹) =
      (|a - b| / (Real.cos (θ / 2) ^ 2 * (min a 1 * min b 1))) * (‖z‖ / (1 + ‖z‖) ^ 2) by
    field_simp [hcos.ne', hma.ne', hmb.ne', (show (0 : ℝ) < 1 + ‖z‖ by positivity).ne']]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
    (by positivity)

/-- For $0 < a, b$ and $\omega < \theta < \pi$, the Dunford calculus evaluates
$z \mapsto (-a)(-a-z)^{-1} - (-b)(-b-z)^{-1}$ to $(-a) R(-a, A) - (-b) R(-b, A)$. -/
theorem sectorCalc_neg_resolvent_sub [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ a b : ℝ} (hωθ : ω < θ) (hθπ : θ < Real.pi) (ha : 0 < a) (hb : 0 < b) :
    A.sectorCalc ω θ (fun z : ℂ ↦ -(a : ℂ) * (-(a : ℂ) - z)⁻¹ - -(b : ℂ) * (-(b : ℂ) - z)⁻¹) =
      -(a : ℂ) • A.resolvent (-(a : ℂ)) - -(b : ℂ) • A.resolvent (-(b : ℂ)) := by
  let γ : ℝ := (ω + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγpos : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ; have hγπ : γ < Real.pi := hγθ.trans hθπ
  set f : ℂ → ℂ := fun z ↦ -(a : ℂ) * (-(a : ℂ) - z)⁻¹ - -(b : ℂ) * (-(b : ℂ) - z)⁻¹
  let Gr : ℝ → ℂ → X →L[ℂ] X := fun r w ↦
    (-(r : ℂ) * (-(r : ℂ) - Complex.exp w)⁻¹ * Complex.exp w) • A.resolvent (Complex.exp w)
  have hrect_single : ∀ {r : ℝ} (hr : 0 < r) (n : ℕ), |Real.log r| < (n : ℝ) →
      rectInt (Gr r) (-(n : ℝ)) (n : ℝ) γ (2 * Real.pi - γ) =
        (2 * Real.pi * Complex.I) • ((r : ℂ) • A.resolvent (-(r : ℂ))) ∧
      (∀ y ∈ ({γ, 2 * Real.pi - γ} : Set ℝ),
        IntervalIntegrable (fun x : ℝ ↦ Gr r ((x : ℂ) + (y : ℂ) * Complex.I))
          volume (-(n : ℝ)) (n : ℝ)) ∧
      (∀ x ∈ ({-(n : ℝ), (n : ℝ)} : Set ℝ),
        IntervalIntegrable (fun y : ℝ ↦ Gr r ((x : ℂ) + (y : ℂ) * Complex.I))
          volume γ (2 * Real.pi - γ)) := by
    intro r hr n hlogn
    set w₀ : ℂ := (Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I
    have hexp_w₀ : Complex.exp w₀ = -(r : ℂ) := by
      dsimp only [w₀]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr,
        Complex.exp_pi_mul_I]; ring
    have hrect_nhds : (Set.uIcc (-(n : ℝ)) (n : ℝ) ×ℂ Set.uIcc γ (2 * Real.pi - γ)) ∈ 𝓝 w₀ := by
      rw [Set.uIcc_of_le (by linarith : -(n : ℝ) ≤ n),
        Set.uIcc_of_le (by linarith : γ ≤ 2 * Real.pi - γ)]
      exact Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
        ⟨by simpa [w₀] using abs_lt.mp hlogn, by simpa [w₀] using ⟨hγπ, by linarith⟩⟩)
        fun _ hw ↦ ⟨Set.Ioo_subset_Icc_self hw.1, Set.Ioo_subset_Icc_self hw.2⟩
    have hdslope_ne : ∀ w ∈ Set.uIcc (-(n : ℝ)) (n : ℝ) ×ℂ Set.uIcc γ (2 * Real.pi - γ),
        dslope Complex.exp w₀ w ≠ 0 := fun w hw h0 ↦ by
      by_cases hweq : w = w₀
      · subst hweq; rw [dslope_same, Complex.deriv_exp] at h0; exact Complex.exp_ne_zero w₀ h0
      · rw [dslope_of_ne _ hweq, slope_def_field, div_eq_zero_iff] at h0
        rcases h0 with hsub | hsub
        · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp hsub)
          have him : w.im - Real.pi = k * (2 * Real.pi) := by
            have := congrArg Complex.im hk; simp [w₀] at this; linarith
          have hwm : w.im ∈ Set.Icc γ (2 * Real.pi - γ) := by
            simpa [Set.uIcc_of_le (by linarith : γ ≤ 2 * Real.pi - γ)] using hw.2
          have hlt : |w.im - Real.pi| < 2 * Real.pi :=
            abs_lt.mpr ⟨by linarith [hwm.1], by linarith [hwm.2]⟩
          rw [him, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
          have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by
            have : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
            exact_mod_cast this)
          exact hweq (by simpa [hk0] using hk)
        · exact hweq (sub_eq_zero.mp hsub)
    set H : ℂ → X →L[ℂ] X := fun w ↦
      ((r : ℂ) * (dslope Complex.exp w₀ w)⁻¹ * Complex.exp w) • A.resolvent (Complex.exp w)
    have hH_diff : DifferentiableOn ℂ H
        (Set.uIcc (-(n : ℝ)) (n : ℝ) ×ℂ Set.uIcc γ (2 * Real.pi - γ)) :=
      (((differentiableOn_const _).mul (((Complex.differentiableOn_dslope hrect_nhds).mpr
        Complex.differentiable_exp.differentiableOn).inv hdslope_ne)).mul
        Complex.differentiable_exp.differentiableOn).smul
        (hA.differentiableOn_resolvent.comp Complex.differentiable_exp.differentiableOn fun w hw ↦
          exp_notMem_closedSector_of_im_mem_Icc hγpos hωγ
            (by simpa [Set.uIcc_of_le (by linarith : γ ≤ 2 * Real.pi - γ)] using hw.2))
    have hHw₀ : H w₀ = (r : ℂ) • A.resolvent (-(r : ℂ)) := by
      dsimp only [H]; rw [dslope_same, Complex.deriv_exp, hexp_w₀, mul_assoc,
        inv_mul_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')), mul_one]
    have hdsH := (Complex.differentiableOn_dslope hrect_nhds).mpr hH_diff
    have hsplit : ∀ w ∈ Set.uIcc (-(n : ℝ)) (n : ℝ) ×ℂ Set.uIcc γ (2 * Real.pi - γ), w ≠ w₀ →
        Gr r w = dslope H w₀ w + (w - w₀)⁻¹ • ((r : ℂ) • A.resolvent (-(r : ℂ))) :=
      fun w hw hweq ↦ by
      rw [dslope_of_ne H hweq, slope_def_module, hHw₀, smul_sub, sub_add_cancel]
      have hsub : -(r : ℂ) - Complex.exp w = -(w - w₀) * dslope Complex.exp w₀ w := by
        rw [dslope_of_ne Complex.exp hweq, slope_def_field, hexp_w₀]
        field_simp [sub_ne_zero.mpr hweq]; ring
      dsimp only [Gr, H]; rw [hsub, smul_smul]; congr 1
      have hne1 := sub_ne_zero.mpr hweq; have hne2 := hdslope_ne w hw; field_simp [hne1, hne2]
    have hds_h : ∀ y ∈ Set.uIcc γ (2 * Real.pi - γ),
        IntervalIntegrable (fun x : ℝ ↦ dslope H w₀ ((x : ℂ) + (y : ℂ) * Complex.I))
          volume (-(n : ℝ)) (n : ℝ) := fun y hy ↦
      (hdsH.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun _ hx ↦ ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
    have hds_v : ∀ x ∈ Set.uIcc (-(n : ℝ)) (n : ℝ),
        IntervalIntegrable (fun y : ℝ ↦ dslope H w₀ ((x : ℂ) + (y : ℂ) * Complex.I))
          volume γ (2 * Real.pi - γ) := fun x hx ↦
      (hdsH.continuousOn.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun _ hy ↦ ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
    have hinv_h : ∀ y : ℝ, y ≠ Real.pi →
        IntervalIntegrable (fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ •
          ((r : ℂ) • A.resolvent (-(r : ℂ)))) volume (-(n : ℝ)) (n : ℝ) := fun y hy ↦
      ((((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
        fun _ _ h0 ↦ hy (by simpa [w₀] using congrArg Complex.im (sub_eq_zero.mp h0))).smul
        continuousOn_const).intervalIntegrable
    have hinv_v : ∀ x : ℝ, x ≠ Real.log r →
        IntervalIntegrable (fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ •
          ((r : ℂ) • A.resolvent (-(r : ℂ)))) volume γ (2 * Real.pi - γ) := fun x hx ↦
      ((((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn.inv₀
        fun _ _ h0 ↦ hx (by simpa [w₀] using congrArg Complex.re (sub_eq_zero.mp h0))).smul
        continuousOn_const).intervalIntegrable
    have hlog1 : -(n : ℝ) ≠ Real.log r := by linarith [(abs_lt.mp hlogn).1]
    have hlog2 : (n : ℝ) ≠ Real.log r := by linarith [(abs_lt.mp hlogn).2]
    have hGr_h : ∀ y ∈ ({γ, 2 * Real.pi - γ} : Set ℝ),
        IntervalIntegrable (fun x : ℝ ↦ Gr r ((x : ℂ) + (y : ℂ) * Complex.I))
          volume (-(n : ℝ)) (n : ℝ) := fun y hy ↦ by
      have hy_mem : y ∈ Set.uIcc γ (2 * Real.pi - γ) := by rcases hy with rfl | rfl <;> simp
      have hy_ne : y ≠ Real.pi := by rcases hy with rfl | rfl <;> linarith
      exact ((hds_h y hy_mem).add (hinv_h y hy_ne)).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ (hsplit _
          ⟨by simpa using Set.uIoc_subset_uIcc hx, by simpa using hy_mem⟩
          fun h ↦ hy_ne (by simpa [w₀] using congrArg Complex.im h)).symm)
    have hGr_v : ∀ x ∈ ({-(n : ℝ), (n : ℝ)} : Set ℝ),
        IntervalIntegrable (fun y : ℝ ↦ Gr r ((x : ℂ) + (y : ℂ) * Complex.I))
          volume γ (2 * Real.pi - γ) := fun x hx ↦ by
      have hx_mem : x ∈ Set.uIcc (-(n : ℝ)) (n : ℝ) := by rcases hx with rfl | rfl <;> simp
      have hx_ne : x ≠ Real.log r := by rcases hx with rfl | rfl <;> assumption
      exact ((hds_v x hx_mem).add (hinv_v x hx_ne)).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun y hy ↦ (hsplit _
          ⟨by simpa using hx_mem, by simpa using Set.uIoc_subset_uIcc hy⟩
          fun h ↦ hx_ne (by simpa [w₀] using congrArg Complex.re h)).symm)
    refine ⟨?_, hGr_h, hGr_v⟩
    have hcongr : rectInt (Gr r) (-(n : ℝ)) (n : ℝ) γ (2 * Real.pi - γ) =
        rectInt (fun w ↦ dslope H w₀ w + (w - w₀)⁻¹ • ((r : ℂ) • A.resolvent (-(r : ℂ))))
          (-(n : ℝ)) (n : ℝ) γ (2 * Real.pi - γ) := by
      dsimp only [rectInt]
      rw [intervalIntegral.integral_congr fun x hx ↦ hsplit _ ⟨by simpa using hx, by simp⟩
            fun h ↦ hγπ.ne (by simpa [w₀] using congrArg Complex.im h),
          intervalIntegral.integral_congr fun x hx ↦ hsplit _ ⟨by simpa using hx, by simp⟩
            fun h ↦ (by linarith : 2 * Real.pi - γ ≠ Real.pi)
              (by simpa [w₀] using congrArg Complex.im h),
          intervalIntegral.integral_congr fun y hy ↦ hsplit _ ⟨by simp, by simpa using hy⟩
            fun h ↦ hlog2 (by simpa [w₀] using congrArg Complex.re h),
          intervalIntegral.integral_congr fun y hy ↦ hsplit _ ⟨by simp, by simpa using hy⟩
            fun h ↦ hlog1 (by simpa [w₀] using congrArg Complex.re h)]
    rw [hcongr, rectInt_add (hds_h γ Set.left_mem_uIcc) (hds_h _ Set.right_mem_uIcc)
      (hds_v n Set.right_mem_uIcc) (hds_v (-n) Set.left_mem_uIcc)
      (hinv_h γ hγπ.ne) (hinv_h _ (by linarith)) (hinv_v n hlog2) (hinv_v (-n) hlog1),
      rectInt_eq_zero hdsH, zero_add]
    exact rectInt_inv_sub_smul (by simpa [w₀] using abs_lt.mp hlogn)
      (by simpa [w₀] using ⟨hγπ, by linarith⟩) _
  set G : ℂ → X →L[ℂ] X := fun w ↦ (f (Complex.exp w) * Complex.exp w) • A.resolvent (Complex.exp w)
  have hrect_G : ∀ᶠ n : ℕ in atTop,
      rectInt G (-(n : ℝ)) (n : ℝ) γ (2 * Real.pi - γ) =
        (2 * Real.pi * Complex.I) •
          ((a : ℂ) • A.resolvent (-(a : ℂ)) - (b : ℂ) • A.resolvent (-(b : ℂ))) := by
    filter_upwards [eventually_gt_atTop (Nat.ceil (max |Real.log a| |Real.log b|))] with n hn
    obtain ⟨ha_r, ha_h, ha_v⟩ := hrect_single ha n
      ((le_max_left _ _).trans_lt ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn)))
    obtain ⟨hb_r, hb_h, hb_v⟩ := hrect_single hb n
      ((le_max_right _ _).trans_lt ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn)))
    have hrect_sub : rectInt G (-(n : ℝ)) (n : ℝ) γ (2 * Real.pi - γ) =
        rectInt (Gr a) (-(n : ℝ)) (n : ℝ) γ (2 * Real.pi - γ) -
          rectInt (Gr b) (-(n : ℝ)) (n : ℝ) γ (2 * Real.pi - γ) := by
      dsimp only [rectInt]
      simp_rw [show ∀ w : ℂ, G w = Gr a w - Gr b w from fun w ↦ by
        dsimp only [G, Gr, f]; rw [sub_mul, sub_smul]]
      rw [intervalIntegral.integral_sub (ha_h _ (Or.inl rfl)) (hb_h _ (Or.inl rfl)),
        intervalIntegral.integral_sub (ha_h _ (Or.inr rfl)) (hb_h _ (Or.inr rfl)),
        intervalIntegral.integral_sub (ha_v _ (Or.inr rfl)) (hb_v _ (Or.inr rfl)),
        intervalIntegral.integral_sub (ha_v _ (Or.inl rfl)) (hb_v _ (Or.inl rfl)),
        smul_sub, smul_sub]; abel
    rw [hrect_sub, ha_r, hb_r, ← smul_sub]
  have hf_dec := isSectorDecay_neg_resolvent_sub (lt_of_le_of_lt hA.nonneg hωθ) hθπ ha hb
  have hf_cont : ContinuousOn f (Complex.openSector θ) := by
    have hne_s : ∀ {r : ℝ}, 0 < r → ∀ z ∈ Complex.openSector θ, -(r : ℂ) - z ≠ 0 :=
      fun {r} hr z hz h0 ↦ Complex.neg_ofReal_notMem_closedSector hr hθπ
        ((show z = -(r : ℂ) by linear_combination -h0) ▸
          Complex.openSector_subset_closedSector θ hz)
    exact (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ (hne_s ha))).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ (hne_s hb)))
  have hcomp : ∀ (y α : ℝ) (n : ℕ),
      Complex.exp ((y : ℂ) * Complex.I) = Complex.exp ((α : ℂ) * Complex.I) →
      ∫ x : ℝ in -(n : ℝ)..(n : ℝ), G ((x : ℂ) + (y : ℂ) * Complex.I) =
      ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ),
        (f (Complex.sectorRay α t) * Complex.exp ((α : ℂ) * Complex.I)) •
          A.resolvent (Complex.sectorRay α t) := fun y α n hyeq ↦ by
    rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg Real.continuous_exp.continuousOn
      (fun x _ ↦ Real.hasDerivAt_exp x) (fun x _ ↦ (Real.exp_pos x).le)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hex : Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) = Complex.sectorRay α (Real.exp x) := by
      rw [Complex.sectorRay_def, Complex.exp_add, hyeq, Complex.ofReal_exp]
    simp only [Function.comp_apply, G]
    rw [hex, ← Complex.coe_smul, smul_smul, Complex.sectorRay_def]; congr 1; ring
  have h1 := (tendsto_intervalIntegral_exp_Ioi_local (hA.integrableOn_dunfordRay
    (by rw [abs_of_pos hγpos]; exact hωγ) (by rw [abs_of_pos hγpos]; exact hγθ) hθπ.le
    hf_dec hf_cont)).congr fun n ↦ (hcomp γ γ n rfl).symm
  have h2_int := hA.integrableOn_dunfordRay (γ := -γ) (by rw [abs_neg, abs_of_pos hγpos]; exact hωγ)
    (by rw [abs_neg, abs_of_pos hγpos]; exact hγθ) hθπ.le hf_dec hf_cont
  have h2 := (tendsto_intervalIntegral_exp_Ioi_local
    (h2_int.congr_fun (fun _ _ ↦ by push_cast; rfl) measurableSet_Ioi)).congr fun n ↦ by
      simpa only [Complex.ofReal_neg] using (hcomp (2 * Real.pi - γ) (-γ) n (by
        rw [show ((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I =
            ((-γ : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])).symm
  obtain ⟨K, _, hKbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2) (by linarith) (by linarith)
  have hvert : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → Tendsto (fun n : ℕ ↦ Complex.I •
      ∫ y : ℝ in γ..(2 * Real.pi - γ),
        G (((σ * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M₁ : ℝ := 4 * (|a - b| + 1) * max (a⁻¹ * b⁻¹) 1 * max K 1
    let C₀ : ℝ := (2 * Real.pi - 2 * γ) * M₁
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
        tendsto_natCast_atTop_atTop).const_mul C₀)
    let N₀ : ℕ := Nat.ceil (max |Real.log (2 * max a b)| |Real.log (min a b / 2)|) + 1
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hcast : max |Real.log (2 * max a b)| |Real.log (min a b / 2)| < (n : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hn; dsimp only [N₀] at this; push_cast at this
      linarith [Nat.le_ceil (max |Real.log (2 * max a b)| |Real.log (min a b / 2)|)]
    rw [norm_smul, Complex.norm_I, one_mul]
    have hbd : ∀ y ∈ Set.uIoc γ (2 * Real.pi - γ),
        ‖G (((σ * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₁ * Real.exp (-(n : ℝ)) := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith : γ ≤ 2 * Real.pi - γ)] at hy
      set z : ℂ := Complex.exp (((σ * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = Real.exp (σ * (n : ℝ)) := by dsimp only [z]; rw [Complex.norm_exp]; simp
      have hz0 : 0 < ‖z‖ := hz_norm ▸ Real.exp_pos _
      have hres_le : ‖z • A.resolvent z‖ ≤ max K 1 :=
        (hKbound z (exp_notMem_closedSector_of_im_mem_Icc hγpos (by linarith)
          ⟨by simpa using hy.1.le, by simpa using hy.2⟩)).trans (le_max_left K 1)
      have hsub_ge : ∀ {r : ℝ}, 0 < r → |‖z‖ - r| ≤ ‖-(r : ℂ) - z‖ := fun {r} hr ↦ by
        have h := abs_norm_sub_norm_le z (-(r : ℂ))
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le,
          show z - -(r : ℂ) = -(-(r : ℂ) - z) by ring, norm_neg] at h; exact h
      have hf_le : ‖f z‖ ≤ 4 * (|a - b| + 1) * max (a⁻¹ * b⁻¹) 1 * Real.exp (-(n : ℝ)) := by
        rcases hσ with rfl | rfl
        · have hexp_gt : 2 * max a b < ‖z‖ := by
            rw [hz_norm, one_mul, ← Real.exp_log (by positivity : 0 < 2 * max a b)]
            exact Real.exp_lt_exp.mpr ((le_abs_self _).trans_lt ((le_max_left _ _).trans_lt hcast))
          have hz_inv : ‖z‖⁻¹ = Real.exp (-(n : ℝ)) := by rw [hz_norm, one_mul, Real.exp_neg]
          calc ‖f z‖ ≤ |a - b| * (‖z‖ * (‖z‖ / 2)⁻¹ * (‖z‖ / 2)⁻¹) :=
                norm_neg_resolvent_sub_le (half_pos hz0) (half_pos hz0)
                  (by linarith [(le_abs_self _).trans (hsub_ge ha), le_max_left a b])
                  (by linarith [(le_abs_self _).trans (hsub_ge hb), le_max_right a b])
            _ = 4 * |a - b| * 1 * Real.exp (-(n : ℝ)) := by
                rw [← hz_inv]; field_simp [hz0.ne']; ring
            _ ≤ 4 * (|a - b| + 1) * max (a⁻¹ * b⁻¹) 1 * Real.exp (-(n : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (le_max_right _ _)
                  zero_le_one (by positivity)) (Real.exp_pos _).le
        · have hexp_lt : ‖z‖ < min a b / 2 := by
            rw [hz_norm, neg_one_mul, ← Real.exp_log (by positivity : 0 < min a b / 2)]
            exact Real.exp_lt_exp.mpr (abs_lt.mp ((le_max_right _ _).trans_lt hcast)).1
          have hz_eq : ‖z‖ = Real.exp (-(n : ℝ)) := by rw [hz_norm, neg_one_mul]
          calc ‖f z‖ ≤ |a - b| * (‖z‖ * (a / 2)⁻¹ * (b / 2)⁻¹) :=
                norm_neg_resolvent_sub_le (half_pos ha) (half_pos hb)
                  (by linarith [(neg_le_abs _).trans (hsub_ge ha), min_le_left a b])
                  (by linarith [(neg_le_abs _).trans (hsub_ge hb), min_le_right a b])
            _ = 4 * |a - b| * (a⁻¹ * b⁻¹) * Real.exp (-(n : ℝ)) := by
                rw [hz_eq]; field_simp [ha.ne', hb.ne']; ring
            _ ≤ 4 * (|a - b| + 1) * max (a⁻¹ * b⁻¹) 1 * Real.exp (-(n : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (le_max_left _ _)
                  (by positivity) (by positivity)) (Real.exp_pos _).le
      dsimp only [G]; change ‖(f z * z) • A.resolvent z‖ ≤ M₁ * Real.exp (-(n : ℝ))
      rw [← smul_smul, norm_smul]
      exact (mul_le_mul hf_le hres_le (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp only [M₁]; ring)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq
      (by rw [abs_of_nonneg (by linarith : 0 ≤ (2 * Real.pi - γ) - γ)]; dsimp only [C₀]; ring)
  have hvR := hvert 1 (Or.inl rfl); simp only [one_mul] at hvR
  have hvr := hvert (-1) (Or.inr rfl); simp only [neg_one_mul] at hvr
  have hlim : Tendsto (fun n : ℕ ↦ rectInt G (-(n : ℝ)) (n : ℝ) γ (2 * Real.pi - γ)) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), (f (Complex.sectorRay γ t) * Complex.exp ((γ : ℂ) * Complex.I)) •
          A.resolvent (Complex.sectorRay γ t)) -
        (∫ t in Set.Ioi (0 : ℝ), (f (Complex.sectorRay (-γ) t) * Complex.exp (-(γ : ℂ) * Complex.I))
          • A.resolvent (Complex.sectorRay (-γ) t)))) := by
    simpa only [rectInt, add_zero, sub_zero] using ((h1.sub h2).add hvR).sub hvr
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hrect_G.mono fun _ h ↦ h.symm))
  rw [sectorCalc_def, dunfordSectorIntegral_def]
  have hsub_int : ∫ t in Set.Ioi (0 : ℝ),
      ((f (Complex.sectorRay (-γ) t) * Complex.exp (-(γ : ℂ) * Complex.I)) •
          A.resolvent (Complex.sectorRay (-γ) t) -
        (f (Complex.sectorRay γ t) * Complex.exp ((γ : ℂ) * Complex.I)) •
          A.resolvent (Complex.sectorRay γ t)) =
      -((2 * Real.pi * Complex.I) •
        ((a : ℂ) • A.resolvent (-(a : ℂ)) - (b : ℂ) • A.resolvent (-(b : ℂ)))) := by
    rw [integral_sub (h2_int.congr_fun (fun _ _ ↦ by push_cast; rfl) measurableSet_Ioi)
        (hA.integrableOn_dunfordRay (by rw [abs_of_pos hγpos]; exact hωγ)
          (by rw [abs_of_pos hγpos]; exact hγθ) hθπ.le hf_dec hf_cont), ← neg_sub, heq]
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  dsimp only [γ] at hsub_int
  rw [show (∫ t in Set.Ioi (0 : ℝ), _) = _ from hsub_int, smul_neg, smul_smul,
    inv_mul_cancel₀ h2pi_ne, one_smul, neg_sub, sub_eq_add_neg, sub_eq_add_neg,
    neg_smul, neg_smul, neg_neg, add_comm]

end IsSectorialOfAngle

end CalderonReproducing

/-! ### Non-vacuity positive and negative witnesses -/

section Witnesses

private noncomputable def negResolventDiffSymbol :
    Complex.HInftyBanachAlg (Complex.openSector (Real.pi / 2)) :=
  (-1 : ℂ) • Complex.sectorResolvent (Real.pi / 2)
      (Complex.neg_ofReal_notMem_closedSector zero_lt_one (by linarith [Real.pi_pos])) -
    (-2 : ℂ) • Complex.sectorResolvent (Real.pi / 2)
      (Complex.neg_ofReal_notMem_closedSector zero_lt_two (by linarith [Real.pi_pos]))

private lemma negResolventDiffSymbol_apply (z : Complex.openSector (Real.pi / 2)) :
    negResolventDiffSymbol.1 z = -(1 : ℂ) * (-(1 : ℂ) - z.1)⁻¹ - -(2 : ℂ) * (-(2 : ℂ) - z.1)⁻¹ := by
  simp [negResolventDiffSymbol, Complex.coe_sectorResolvent_apply]

private lemma negResolventDiffSymbol_ne_zero : negResolventDiffSymbol ≠ 0 := fun h ↦ by
  have h1 : (1 : ℂ) ∈ Complex.openSector (Real.pi / 2) := by
    simpa using Complex.ofReal_mem_openSector zero_lt_one (by linarith [Real.pi_pos])
  have hev := congr_arg (fun F : Complex.HInftyBanachAlg _ ↦ F.1 ⟨1, h1⟩) h
  rw [negResolventDiffSymbol_apply] at hev; norm_num at hev

private lemma negResolventDiffSymbol_mem_hInftyZeroIdeal :
    negResolventDiffSymbol ∈ Complex.HInftyZeroIdeal (Real.pi / 2) := by
  obtain ⟨s, hs, c, hc, hb⟩ := Complex.isSectorDecay_iff.mp
    (IsSectorialOfAngle.isSectorDecay_neg_resolvent_sub (θ := Real.pi / 2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) zero_lt_one zero_lt_two)
  refine Complex.mem_hInftyZeroIdeal_iff.mpr
    (Complex.isSectorDecay_iff.mpr ⟨s, hs, c, hc, fun z hz ↦ ?_⟩)
  simpa [Complex.bcfZeroExtend_of_mem _ hz, negResolventDiffSymbol_apply] using hb z hz

private lemma sectorCalc_hInftyRealDilate_negResolventDiffSymbol {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {A : X →ₗ.[ℂ] X}
    (hA : A.IsSectorialOfAngle 0) {t : ℝ} (ht : 0 < t) :
    A.sectorCalc 0 (Real.pi / 2)
        (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht negResolventDiffSymbol).1) =
      -(t⁻¹ : ℂ) • A.resolvent (-(t⁻¹ : ℂ)) -
        -((2 * t⁻¹ : ℝ) : ℂ) • A.resolvent (-((2 * t⁻¹ : ℝ) : ℂ)) := by
  rw [sectorCalc_congr (A := A) (ω := 0) (θ := Real.pi / 2) le_rfl (by linarith [Real.pi_pos])
      (g := fun z : ℂ ↦ -((t⁻¹ : ℝ) : ℂ) * (-((t⁻¹ : ℝ) : ℂ) - z)⁻¹ -
        -((2 * t⁻¹ : ℝ) : ℂ) * (-((2 * t⁻¹ : ℝ) : ℂ) - z)⁻¹) fun z hz ↦ by
        rw [Complex.bcfZeroExtend_of_mem _ hz, Complex.coe_hInftyRealDilate_apply,
          negResolventDiffSymbol_apply]
        have hs : ∀ r : ℝ, -(r : ℂ) * (-(r : ℂ) - (t : ℂ) * z)⁻¹ =
            -((r * t⁻¹ : ℝ) : ℂ) * (-((r * t⁻¹ : ℝ) : ℂ) - z)⁻¹ := fun r ↦ by
          rw [show -(r : ℂ) - (t : ℂ) * z = (t : ℂ) * (-((r * t⁻¹ : ℝ) : ℂ) - z) by
              push_cast; field_simp [ht.ne'], mul_inv]; push_cast; field_simp [ht.ne']
        have h1 := hs 1; have h2 := hs 2
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at h1 h2; rw [h1, h2]]
  simpa using hA.sectorCalc_neg_resolvent_sub (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (inv_pos.mpr ht) (by positivity : 0 < 2 * t⁻¹)

/-- Positive non-vacuity witness: on `diagOneTwoPMap` (sectorial of angle $0$ and injective),
there exist a nonzero symbol $F \in H^\infty_0(\Sigma_{\pi/2})$ and a nonzero vector
$x \in \mathbb{C}^2$ with finite strictly positive square function $0 < \|x\|_F < \infty$. -/
theorem diagOneTwoPMap_sectorialSquareFunction_witness :
    ∃ (F : Complex.HInftyBanachAlg (Complex.openSector (Real.pi / 2)))
      (_ : F ∈ Complex.HInftyZeroIdeal (Real.pi / 2)) (x : EuclideanSpace ℂ (Fin 2)),
      F ≠ 0 ∧ x ≠ 0 ∧ 0 < diagOneTwoPMap.sectorialSquareFunction 0 (Real.pi / 2) F x ∧
      diagOneTwoPMap.sectorialSquareFunction 0 (Real.pi / 2) F x < ⊤ := by
  have hA := isSectorialOfAngle_diagOneTwoPMap; let R := diagOneTwoPMap.resolvent
  have hres1 : -(1 : ℂ) ∈ diagOneTwoPMap.resolventSet := by
    simpa using hA.neg_ofReal_mem_resolventSet zero_lt_one
  have hres_inj : ∀ {y}, R (-(1 : ℂ)) y = 0 → y = 0 := fun {y} h0 ↦ by
    have h := smul_sub_apply_resolvent hres1 y
    rw [show diagOneTwoPMap ⟨_, resolvent_mem_domain hres1 y⟩ = 0 by
      rw [show (⟨_, resolvent_mem_domain hres1 y⟩ : diagOneTwoPMap.domain) = 0 from Subtype.ext h0,
        map_zero], show diagOneTwoPMap.resolvent (-(1 : ℂ)) y = 0 from h0, smul_zero, sub_zero] at h
    exact h.symm
  let x₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), 0]
  let v := R (-(1 : ℂ)) x₀; have hv := resolvent_mem_domain hres1 x₀
  let u := R (-(1 : ℂ)) v; have hu := resolvent_mem_domain hres1 v
  let x := diagOneTwoPMap ⟨u, hu⟩
  have hx_dom : x ∈ diagOneTwoPMap.domain :=
    (eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp (smul_sub_apply_resolvent hres1 v)).symm :
      x = -(1 : ℂ) • u - v) ▸ Submodule.sub_mem _ (Submodule.smul_mem _ _ hu) hv
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have hu0 : u = 0 := by
      simpa [ker_diagOneTwoPMap] using mem_ker_iff.mpr ⟨⟨u, hu⟩, rfl, hx0⟩
    simpa [x₀] using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) (hres_inj (hres_inj hu0))
  refine ⟨negResolventDiffSymbol, negResolventDiffSymbol_mem_hInftyZeroIdeal, x,
    negResolventDiffSymbol_ne_zero, hx_ne, ?_, ?_⟩
  · let f : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ if ht : 0 < t then
      diagOneTwoPMap.sectorCalc 0 (Real.pi / 2)
        (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht negResolventDiffSymbol).1) x else 0
    have hf1_ne : f 1 ≠ 0 := fun h0 ↦ by
      simp only [f, zero_lt_one, ↓reduceDIte,
        sectorCalc_hInftyRealDilate_negResolventDiffSymbol hA zero_lt_one, Complex.ofReal_one,
        inv_one, mul_one, Complex.ofReal_ofNat, _root_.sub_apply, _root_.smul_apply] at h0
      have hres2 : -(2 : ℂ) ∈ diagOneTwoPMap.resolventSet := by
        simpa using hA.neg_ofReal_mem_resolventSet zero_lt_two
      have hsub : R (-(1 : ℂ)) x = R (-(2 : ℂ)) x := sub_eq_zero.mp <| by
        simpa [ker_diagOneTwoPMap] using mem_ker_iff.mpr
          ⟨⟨_, Submodule.sub_mem _ (resolvent_mem_domain hres1 x) (resolvent_mem_domain hres2 x)⟩,
            rfl, by
            change diagOneTwoPMap (⟨_, resolvent_mem_domain hres1 x⟩ -
              ⟨_, resolvent_mem_domain hres2 x⟩) = 0
            rw [map_sub,
              eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp (smul_sub_apply_resolvent hres1 x)).symm,
              eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp (smul_sub_apply_resolvent hres2 x)).symm,
              sub_sub_sub_cancel_right]; exact h0⟩
      change -(1 : ℂ) • R (-(1 : ℂ)) x - -(2 : ℂ) • R (-(2 : ℂ)) x = 0 at h0
      rw [hsub, ← sub_smul] at h0; norm_num at h0; exact hx_ne (hres_inj (hsub.trans h0))
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
      ((hA.continuousOn_sectorCalc_hInftyRealDilate_apply (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) negResolventDiffSymbol_mem_hInftyZeroIdeal x).continuousAt
        (isOpen_Ioi.mem_nhds zero_lt_one)) (‖f 1‖ / 2) (half_pos (norm_pos_iff.mpr hf1_ne))
    let δ : ℝ := min r (1 / 2); have hδ : 0 < δ := lt_min hr (by norm_num)
    have hsub : Set.Ioo (1 - δ) (1 + δ) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦
      Set.mem_Ioi.mpr (by linarith [ht.1, min_le_right r (1 / 2)])
    have hmeas_pos : 0 < MeasureTheory.posMulHaar (Set.Ioo (1 - δ) (1 + δ)) := by
      rw [MeasureTheory.posMulHaar_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
      refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity : 0 < (1 + δ)⁻¹)).ne'
        (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne')).trans_le
        ((setLIntegral_const _ _).symm.trans_le (setLIntegral_mono' measurableSet_Ioo fun t ht ↦
          ENNReal.ofReal_le_ofReal (inv_anti₀ (hsub ht) ht.2.le)))
    rw [sectorialSquareFunction_def]
    refine ENNReal.rpow_pos_of_nonneg (lt_of_lt_of_le (ENNReal.mul_pos
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (half_pos (norm_pos_iff.mpr hf1_ne)))).ne'
        hmeas_pos.ne')
      ((setLIntegral_const _ _).symm.trans_le ((setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
        have hdt : ‖f 1 - f t‖ < ‖f 1‖ / 2 := by
          rw [norm_sub_rev]; simpa [dist_eq_norm, f] using hball (x := t) (by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left r (1 / 2)])
        rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by
          rw [coe_nnNorm]; change ‖f 1‖ / 2 ≤ ‖f t‖; linarith [norm_sub_norm_le (f 1) (f t)])) 2
      ).trans (setLIntegral_le_lintegral _ _)))) (by positivity)
  · obtain ⟨K, hK, hKb⟩ := hA.exists_neg_ofReal_resolvent_bound
    let Ax := diagOneTwoPMap ⟨x, hx_dom⟩
    let C : ℝ := max (2 * K * ‖Ax‖) (3 * (K + 1) * ‖u‖) + 1
    have hrop : ∀ (a : ℝ), 0 < a → ∀ y, ‖R (-(a : ℂ)) y‖ ≤ K * ‖y‖ / a := fun a ha0 y ↦ by
      have hb := (((a : ℂ) • R (-(a : ℂ))).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hKb a ha0) (norm_nonneg y))
      rw [_root_.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha0.le] at hb
      exact (le_div_iff₀' ha0).mpr hb
    have hres_A : ∀ {a : ℝ}, 0 < a → ∀ w : diagOneTwoPMap.domain,
        R (-(a : ℂ)) (diagOneTwoPMap w) = -(a : ℂ) • R (-(a : ℂ)) w - w := fun ha0 w ↦ by
      have hl := resolvent_smul_sub_apply (hA.neg_ofReal_mem_resolventSet ha0) w
      rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at hl
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hl).symm
    have hpt : ∀ {t : ℝ} (ht : 0 < t),
        ‖diagOneTwoPMap.sectorCalc 0 (Real.pi / 2)
          (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht negResolventDiffSymbol).1) x‖ ≤
        C * min t t⁻¹ := fun {t} ht ↦ by
      rw [sectorCalc_hInftyRealDilate_negResolventDiffSymbol hA ht,
        _root_.sub_apply, _root_.smul_apply, _root_.smul_apply]
      have ha : 0 < t⁻¹ := inv_pos.mpr ht
      rcases le_or_gt t 1 with ht1 | ht1
      · rw [min_eq_left (ht1.trans ((one_le_inv₀ ht).mpr ht1)), ← sub_sub_sub_cancel_right _ _ x]
        have h1 := hres_A ha ⟨x, hx_dom⟩; simp only [Complex.ofReal_inv] at h1
        change ‖(-(t⁻¹ : ℂ) • R (-(t⁻¹ : ℂ)) x - x) -
          (-((2 * t⁻¹ : ℝ) : ℂ) • R (-((2 * t⁻¹ : ℝ) : ℂ)) x - x)‖ ≤ C * t
        rw [← h1, ← hres_A (a := 2 * t⁻¹) (by positivity) ⟨x, hx_dom⟩]
        have hb1 := hrop t⁻¹ ha Ax; simp only [Complex.ofReal_inv, div_inv_eq_mul] at hb1
        have hb2 := hrop (2 * t⁻¹) (by positivity) Ax; rw [div_eq_mul_inv, mul_inv, inv_inv] at hb2
        have hC1 : 2 * K * ‖Ax‖ ≤ C := (le_max_left _ _).trans (by dsimp only [C]; linarith)
        exact (norm_sub_le _ _).trans (by
          linarith [hb1, hb2, mul_le_mul_of_nonneg_right hC1 ht.le, show 0 ≤ K * ‖Ax‖ * t by
            positivity])
      · rw [min_eq_right ((inv_le_one_of_one_le₀ ht1.le).trans ht1.le)]
        have hran : ∀ a : ℝ, 0 < a → ‖-(a : ℂ) • R (-(a : ℂ)) x‖ ≤ a * (K + 1) * ‖u‖ := fun a ha0 ↦
          by
            have hRu : ‖-(a : ℂ) • R (-(a : ℂ)) u‖ ≤ K * ‖u‖ := by
              rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0.le]
              exact (mul_le_mul_of_nonneg_left (hrop a ha0 u) ha0.le).trans_eq
                (mul_div_cancel₀ _ ha0.ne')
            rw [show x = diagOneTwoPMap ⟨u, hu⟩ from rfl, hres_A ha0 ⟨u, hu⟩, norm_smul, norm_neg,
              Complex.norm_real, Real.norm_of_nonneg ha0.le]
            nlinarith [norm_sub_le (-(a : ℂ) • R (-(a : ℂ)) u) u]
        have hb1 := hran t⁻¹ ha; simp only [Complex.ofReal_inv] at hb1
        have hC2 : 3 * (K + 1) * ‖u‖ ≤ C := (le_max_right _ _).trans (by dsimp only [C]; linarith)
        exact (norm_sub_le _ _).trans (by
          nlinarith [hran (2 * t⁻¹) (by positivity), mul_le_mul_of_nonneg_right hC2 ha.le])
    rw [sectorialSquareFunction_def]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt (lt_of_le_of_lt
      (show _ ≤ ENNReal.ofReal (C ^ 2) *
          ∫⁻ t, ENNReal.ofReal (min (t ^ (2 : ℝ)) (t ^ (-2 : ℝ))) ∂MeasureTheory.posMulHaar by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [MeasureTheory.ae_pos_posMulHaar] with t ht
        simp only [ht, ↓reduceDIte]
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg C)]
        refine ENNReal.ofReal_le_ofReal (((pow_le_pow_left₀ (norm_nonneg _) (hpt ht) 2).trans_eq
          (mul_pow _ _ _)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)))
        rcases le_or_gt t 1 with ht1 | ht1
        · rw [min_eq_left (ht1.trans ((one_le_inv₀ ht).mpr ht1)),
            min_eq_left (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)), Real.rpow_two]
        · rw [min_eq_right ((inv_le_one_of_one_le₀ ht1.le).trans ht1.le),
            min_eq_right (Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num)),
            Real.rpow_neg ht.le, Real.rpow_two, inv_pow])
      (by rw [MeasureTheory.lintegral_posMulHaar_twoSidedPower (δ := 2) zero_lt_two]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)))

/-- Negative non-vacuity witness: on the non-injective sectorial operator `projFirstPMap`,
there exist a nonzero symbol $F \in H^\infty_0(\Sigma_{\pi/2})$ and a nonzero vector
$x \in \ker(\mathrm{projFirstPMap})$ whose sectorial square function vanishes identically. -/
theorem projFirstPMap_sectorialSquareFunction_eq_zero_witness :
    ∃ (F : Complex.HInftyBanachAlg (Complex.openSector (Real.pi / 2)))
      (_ : F ∈ Complex.HInftyZeroIdeal (Real.pi / 2)) (x : EuclideanSpace ℂ (Fin 2)),
      F ≠ 0 ∧ x ≠ 0 ∧ projFirstPMap.sectorialSquareFunction 0 (Real.pi / 2) F x = 0 := by
  obtain ⟨x, hx_ker, hx_ne⟩ : ∃ x ∈ projFirstPMap.ker, x ≠ 0 := by
    by_contra hall; push Not at hall
    exact ker_projFirstPMap_ne_bot (eq_bot_iff.mpr fun x hx ↦ by simp [hall x hx])
  refine ⟨negResolventDiffSymbol, negResolventDiffSymbol_mem_hInftyZeroIdeal, x,
    negResolventDiffSymbol_ne_zero, hx_ne, ?_⟩
  rw [sectorialSquareFunction_def]
  have hzero : ∀ t : ℝ, (‖if ht : 0 < t then projFirstPMap.sectorCalc 0 (Real.pi / 2)
      (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht negResolventDiffSymbol).1) x
      else 0‖₊ : ℝ≥0∞) ^ 2 = 0 := fun t ↦ by
    split_ifs with ht
    · rw [sectorCalc_hInftyRealDilate_negResolventDiffSymbol isSectorialOfAngle_projFirstPMap ht,
        _root_.sub_apply, _root_.smul_apply, _root_.smul_apply]
      have h1 := isSectorialOfAngle_projFirstPMap.neg_mul_resolvent_eq_self_of_mem_ker hx_ker
        (inv_pos.mpr ht); simp only [Complex.ofReal_inv] at h1
      rw [h1, isSectorialOfAngle_projFirstPMap.neg_mul_resolvent_eq_self_of_mem_ker hx_ker
        (by positivity : 0 < 2 * t⁻¹), sub_self]; simp
    · simp
  simp_rw [hzero]; simp

end Witnesses

end LinearPMap
