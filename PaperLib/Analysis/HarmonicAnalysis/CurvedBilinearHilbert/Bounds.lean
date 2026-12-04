module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Annular Truncation Bounds and Flat / Endpoint Counterexamples (under standard Lean axioms)

Unconditional standard Lean axioms positive and negative boundedness theorems for curved bilinear
Hilbert
transforms:

1. **Compact-annulus Minkowski bound** (`memLp_bhtAnnulus`, `eLpNorm_bhtAnnulus_le`,
   `isBilinearOperatorBounded_bhtAnnulus`): for every Borel measurable curve $\gamma$,
   $0 < \delta_1 < \delta_2$, and finite-target Hölder triple $(p, q, r)$ ($p, q \ge 1$,
   $1 \le r < \infty$), $H_{\Gamma, \delta_1, \delta_2}$ maps $L^p(\mathbb{R}) \times
   L^q(\mathbb{R}) \to L^r(\mathbb{R})$ with norm at most $2 \log(\delta_2 / \delta_1)$.
2. **Flat-curve unboundedness** (`not_isBHTBounded_neg_id_two_two_one`): $\gamma(t) = -t$ fails
   $L^2(\mathbb{R}) \times L^2(\mathbb{R}) \to L^1(\mathbb{R})$ boundedness.
3. **Endpoint $q = \infty$ unboundedness** (`not_isBHTBoundedOnSchwartz_cube_two_top_two`,
   `not_isBHTBounded_cube_two_top_two`): for the non-flat cubic curve $\gamma(t) = t^3 \in
   \mathcal{NF}$ and the Banach-triangle boundary triple $(2, \infty, 2)$, $H_\Gamma$ is unbounded
   even on $\mathcal{S}(\mathbb{R}) \times \mathcal{S}(\mathbb{R})$.

## Main declarations

* `MeasureTheory.memLp_bhtAnnulus`, `MeasureTheory.eLpNorm_bhtAnnulus_le`,
  `MeasureTheory.isBilinearOperatorBounded_bhtAnnulus`.
* `MeasureTheory.not_isBHTBounded_neg_id_two_two_one`.
* `MeasureTheory.not_isBHTBoundedOnSchwartz_cube_two_top_two`,
  `MeasureTheory.not_isBHTBounded_cube_two_top_two`.
-/

@[expose] public section

namespace MeasureTheory

section CompactAnnulusBound

open Filter Set
open scoped ENNReal NNReal Topology

private lemma bhtAnnulus_ae_eq_of_ae_eq {γ : ℝ → ℝ} (hγ : Measurable γ) (δ₁ δ₂ : ℝ)
    {f f₀ g g₀ : ℝ → ℂ} (hf : f =ᵐ[volume] f₀) (hg : g =ᵐ[volume] g₀) :
    bhtAnnulus γ δ₁ δ₂ f g =ᵐ[volume] bhtAnnulus γ δ₁ δ₂ f₀ g₀ := by
  let Nf : Set ℝ := toMeasurable volume {y : ℝ | f y ≠ f₀ y}
  let Ng : Set ℝ := toMeasurable volume {y : ℝ | g y ≠ g₀ y}
  have hNf_null : volume Nf = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hf
  have hNg_null : volume Ng = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hg
  let B : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 - z.2 ∈ Nf ∨ z.1 + γ z.2 ∈ Ng}
  have hB_meas : MeasurableSet B :=
    ((measurable_fst.sub measurable_snd) (measurableSet_toMeasurable _ _)).union
      ((measurable_fst.add (hγ.comp measurable_snd)) (measurableSet_toMeasurable _ _))
  have hB_zero : (volume.prod volume) B = 0 := by
    rw [Measure.prod_apply_symm hB_meas]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hB_meas) |>.mpr
      (Eventually.of_forall fun t ↦ le_antisymm ?_ bot_le)
    have hpre : (fun x : ℝ ↦ (x, t)) ⁻¹' B =
        (fun x : ℝ ↦ x - t) ⁻¹' Nf ∪ (fun x : ℝ ↦ x + γ t) ⁻¹' Ng := rfl
    dsimp only [Pi.zero_apply]
    rw [hpre]
    calc volume ((fun x : ℝ ↦ x - t) ⁻¹' Nf ∪ (fun x : ℝ ↦ x + γ t) ⁻¹' Ng)
        ≤ volume ((fun x : ℝ ↦ x - t) ⁻¹' Nf) + volume ((fun x : ℝ ↦ x + γ t) ⁻¹' Ng) :=
          measure_union_le _ _
      _ = volume Nf + volume Ng := by
          rw [(measurePreserving_sub_right volume t).measure_preimage
                (measurableSet_toMeasurable _ _).nullMeasurableSet,
              (measurePreserving_add_right volume (γ t)).measure_preimage
                (measurableSet_toMeasurable _ _).nullMeasurableSet]
      _ = 0 := by rw [hNf_null, hNg_null, add_zero]
  have hae : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume, z ∉ B := compl_mem_ae_iff.mpr hB_zero
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  rw [bhtAnnulus_def, bhtAnnulus_def]
  refine setIntegral_congr_ae
    ((measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)) ?_
  filter_upwards [hx] with t ht _
  have hft : f (x - t) = f₀ (x - t) := by
    by_contra hne; exact ht (Or.inl (subset_toMeasurable _ _ hne))
  have hgt : g (x + γ t) = g₀ (x + γ t) := by
    by_contra hne; exact ht (Or.inr (subset_toMeasurable _ _ hne))
  simp only [bhtIntegrand_def, hft, hgt]

private lemma lintegral_annulus_enorm_inv {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ₂) :
    ∫⁻ t in {t : ℝ | δ₁ < |t| ∧ |t| < δ₂}, ‖((t : ℂ))⁻¹‖ₑ =
      ENNReal.ofReal (2 * Real.log (δ₂ / δ₁)) := by
  have hδ₂ : 0 < δ₂ := hδ₁.trans hδ
  have hset : {t : ℝ | δ₁ < |t| ∧ |t| < δ₂} = Set.Ioo (-δ₂) (-δ₁) ∪ Set.Ioo δ₁ δ₂ := by
    ext t; simp only [mem_ofPred, mem_union, mem_Ioo]
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · rw [abs_of_neg hneg]; constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨by linarith, by linarith⟩
        · linarith
    · simp [abs_zero, not_lt.mpr hδ₁.le]
    · rw [abs_of_pos hpos]; constructor
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩
      · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
        · linarith
        · exact ⟨h1, h2⟩
  have hdisj : Disjoint (Set.Ioo (-δ₂) (-δ₁)) (Set.Ioo δ₁ δ₂) := by
    rw [Set.disjoint_iff]; rintro t ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
  have hpos_int : ∫⁻ t in Set.Ioo δ₁ δ₂, ‖((t : ℂ))⁻¹‖ₑ =
      ENNReal.ofReal (Real.log (δ₂ / δ₁)) := by
    have hint_on : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioo δ₁ δ₂) volume := by
      refine (integrableOn_const (C := δ₁⁻¹) measure_Ioo_lt_top.ne).mono'
        measurable_inv.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hδ₁.trans ht.1))]
        exact inv_anti₀ hδ₁ ht.1.le
    have heq_lint : ∫⁻ t in Set.Ioo δ₁ δ₂, ‖((t : ℂ))⁻¹‖ₑ =
        ∫⁻ t in Set.Ioo δ₁ δ₂, ENNReal.ofReal t⁻¹ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hδ₁.trans ht.1)]
    rw [heq_lint, ← ofReal_integral_eq_lintegral_ofReal hint_on
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht ↦ inv_nonneg.mpr (hδ₁.trans ht.1).le)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
      integral_inv_of_pos hδ₁ hδ₂]
  have hneg_int : ∫⁻ t in Set.Ioo (-δ₂) (-δ₁), ‖((t : ℂ))⁻¹‖ₑ =
      ENNReal.ofReal (Real.log (δ₂ / δ₁)) := by
    have hint_on : IntegrableOn (fun t : ℝ ↦ (-t)⁻¹) (Set.Ioo (-δ₂) (-δ₁)) volume := by
      refine (integrableOn_const (C := δ₁⁻¹) measure_Ioo_lt_top.ne).mono'
        (measurable_neg.inv).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ by
        have hnt : δ₁ < -t := by linarith [ht.2]
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hδ₁.trans hnt))]
        exact inv_anti₀ hδ₁ hnt.le
    have heq_lint : ∫⁻ t in Set.Ioo (-δ₂) (-δ₁), ‖((t : ℂ))⁻¹‖ₑ =
        ∫⁻ t in Set.Ioo (-δ₂) (-δ₁), ENNReal.ofReal (-t)⁻¹ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht_neg : t < 0 := by linarith [ht.2]
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht_neg]
    rw [heq_lint, ← ofReal_integral_eq_lintegral_ofReal hint_on
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht ↦ inv_nonneg.mpr (by linarith [ht.2]))),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -δ₂ ≤ -δ₁)]
    have hd : ∀ t ∈ Set.uIcc (-δ₂) (-δ₁), HasDerivAt (fun z : ℝ ↦ -Real.log (-z)) ((-t)⁻¹) t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith : -δ₂ ≤ -δ₁)] at ht
        have ht_pos : 0 < -t := by linarith [ht.2]
        exact (((Real.hasDerivAt_log ht_pos.ne').comp t (hasDerivAt_id t).neg).neg).congr_deriv
          (by ring)
    have hci : ContinuousOn (fun t : ℝ ↦ (-t)⁻¹) (Set.Icc (-δ₂) (-δ₁)) :=
      fun t ht ↦ (ContinuousAt.inv₀ continuous_neg.continuousAt
        (by linarith [ht.2])).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hci.intervalIntegrable_of_Icc (by linarith))]
    simp only [neg_neg, sub_neg_eq_add]
    rw [add_comm, ← sub_eq_add_neg, ← Real.log_div hδ₂.ne' hδ₁.ne']
  have hlog_nn : 0 ≤ Real.log (δ₂ / δ₁) :=
    Real.log_nonneg ((one_le_div hδ₁).mpr hδ.le)
  rw [hset, lintegral_union measurableSet_Ioo hdisj, hneg_int, hpos_int,
    two_mul, ENNReal.ofReal_add hlog_nn hlog_nn]

/-- Compact-annulus Minkowski bound for $H_{\Gamma, \delta_1, \delta_2}$: for every Borel measurable
$\gamma : \mathbb{R} \to \mathbb{R}$, $0 < \delta_1 < \delta_2$, and Hölder triple $(p, q, r)$ with
$1 \le r < \infty$, `bhtAnnulus γ δ₁ δ₂ f g` belongs to $L^r(\mathbb{R})$ with norm bounded by
$2 \log(\delta_2 / \delta_1) \|f\|_{L^p} \|g\|_{L^q}$. -/
theorem memLp_and_eLpNorm_bhtAnnulus_le {γ : ℝ → ℝ} (hγ : Measurable γ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ₂) {p q r : ℝ≥0∞}
    (hr1 : 1 ≤ r) (hrt : r < ⊤) (hpqr : IsHolderTriple p q r)
    {f g : ℝ → ℂ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bhtAnnulus γ δ₁ δ₂ f g) r volume ∧
      eLpNorm (bhtAnnulus γ δ₁ δ₂ f g) r volume ≤
        ENNReal.ofReal (2 * Real.log (δ₂ / δ₁)) * eLpNorm f p volume * eLpNorm g q volume := by
  let f₀ : ℝ → ℂ := hf.aestronglyMeasurable.mk f
  let g₀ : ℝ → ℂ := hg.aestronglyMeasurable.mk g
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hg₀_sm : StronglyMeasurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hae_ann := bhtAnnulus_ae_eq_of_ae_eq hγ δ₁ δ₂ hf.aestronglyMeasurable.ae_eq_mk
    hg.aestronglyMeasurable.ae_eq_mk
  let A : Set ℝ := {t : ℝ | δ₁ < |t| ∧ |t| < δ₂}
  have hF_sm : StronglyMeasurable (fun z : ℝ × ℝ ↦ bhtIntegrand γ f₀ g₀ z.1 z.2) :=
    (((hf₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).mul
      (hg₀_sm.comp_measurable (measurable_fst.add (hγ.comp measurable_snd)))).div
      (Complex.continuous_ofReal.measurable.comp measurable_snd).stronglyMeasurable)
  have hu₀_sm : StronglyMeasurable (bhtAnnulus γ δ₁ δ₂ f₀ g₀) :=
    hF_sm.integral_prod_right'
  have hu_meas : AEStronglyMeasurable (bhtAnnulus γ δ₁ δ₂ f g) volume :=
    hu₀_sm.aestronglyMeasurable.congr hae_ann.symm
  let r' : ℝ≥0∞ := (1 - 1 / r)⁻¹
  have hrr' : 1 / r + 1 / r' = 1 := by
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have h1r_le : 1 / r ≤ 1 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl hr0) (Or.inr one_ne_zero), one_mul]; exact hr1
    rw [div_eq_mul_inv 1 (1 - 1 / r)⁻¹, one_mul, inv_inv]
    exact add_tsub_cancel_of_le h1r_le
  have hpqr' : 1 / p + 1 / q = 1 / r := hpqr
  have : ENNReal.HolderTriple p q r := ⟨by simpa only [one_div] using hpqr'⟩
  have : ENNReal.HolderConjugate r r' := ⟨by simpa only [one_div, inv_one] using hrr'⟩
  set M : ℝ≥0∞ :=
    ENNReal.ofReal (2 * Real.log (δ₂ / δ₁)) * eLpNorm f p volume * eLpNorm g q volume
  have hM : M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne)
      hg.eLpNorm_lt_top.ne
  refine eLpNorm_le_of_forall_enorm_integral_mul_le hr1 hrt.ne hrr' hM hu_meas fun h hh ↦ ?_
  let h₀ : ℝ → ℂ := (hh r').aestronglyMeasurable.mk h
  have hh₀_sm : StronglyMeasurable h₀ := (hh r').aestronglyMeasurable.stronglyMeasurable_mk
  have hint_eq : (∫ x : ℝ, bhtAnnulus γ δ₁ δ₂ f g x * h x) =
      ∫ x : ℝ, bhtAnnulus γ δ₁ δ₂ f₀ g₀ x * h₀ x := by
    refine integral_congr_ae ?_
    filter_upwards [hae_ann, (hh r').aestronglyMeasurable.ae_eq_mk] with x hx₁ hx₂
    rw [hx₁, hx₂]
  rw [hint_eq]
  have hstep1 : ‖∫ x : ℝ, bhtAnnulus γ δ₁ δ₂ f₀ g₀ x * h₀ x‖ₑ ≤
      ∫⁻ x : ℝ, (∫⁻ t in A, ‖bhtIntegrand γ f₀ g₀ x t‖ₑ) * ‖h₀ x‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    rw [eNorm_mul]
    exact mul_le_mul' (eNorm_integral_le_lintegral_eNorm _) le_rfl
  have hstep2 : (∫⁻ x : ℝ, (∫⁻ t in A, ‖bhtIntegrand γ f₀ g₀ x t‖ₑ) * ‖h₀ x‖ₑ) =
      ∫⁻ t in A, ∫⁻ x : ℝ, ‖bhtIntegrand γ f₀ g₀ x t‖ₑ * ‖h₀ x‖ₑ := by
    have hmul : ∀ x : ℝ, (∫⁻ t in A, ‖bhtIntegrand γ f₀ g₀ x t‖ₑ) * ‖h₀ x‖ₑ =
        ∫⁻ t in A, ‖bhtIntegrand γ f₀ g₀ x t‖ₑ * ‖h₀ x‖ₑ := fun x ↦
      (lintegral_mul_const'' _ (hF_sm.eNorm.comp measurable_prodMk_left).aemeasurable).symm
    simp_rw [hmul]
    exact lintegral_lintegral_swap
      ((hF_sm.eNorm.mul (hh₀_sm.eNorm.comp measurable_fst)).aemeasurable)
  have hinner : ∀ t : ℝ, ∫⁻ x : ℝ, ‖bhtIntegrand γ f₀ g₀ x t‖ₑ * ‖h₀ x‖ₑ ≤
      ‖((t : ℂ))⁻¹‖ₑ * (eLpNorm f p volume * eLpNorm g q volume * eLpNorm h r' volume) :=
    fun t ↦ by
      have hrew : (fun x : ℝ ↦ ‖bhtIntegrand γ f₀ g₀ x t‖ₑ * ‖h₀ x‖ₑ) =
          fun x : ℝ ↦ ‖((t : ℂ))⁻¹‖ₑ * ‖(f₀ (x - t) * g₀ (x + γ t)) * h₀ x‖ₑ := by
        ext x; simp only [bhtIntegrand_def, div_eq_mul_inv, eNorm_mul]; ring
      rw [hrew, lintegral_const_mul' _ _ eNorm_ne_top]
      refine mul_le_mul' le_rfl ?_
      let ft : ℝ → ℂ := fun x ↦ f₀ (x - t)
      let gt : ℝ → ℂ := fun x ↦ g₀ (x + γ t)
      have hf₀_mem : MemLp f₀ p volume :=
        (memLp_congr_ae hf.aestronglyMeasurable.ae_eq_mk).mp hf
      have hg₀_mem : MemLp g₀ q volume :=
        (memLp_congr_ae hg.aestronglyMeasurable.ae_eq_mk).mp hg
      have hh₀_mem : MemLp h₀ r' volume :=
        (memLp_congr_ae (hh r').aestronglyMeasurable.ae_eq_mk).mp (hh r')
      have hft_mem : MemLp ft p volume :=
        hf₀_mem.comp_measurePreserving (measurePreserving_sub_right volume t)
      have hgt_mem : MemLp gt q volume :=
        hg₀_mem.comp_measurePreserving (measurePreserving_add_right volume (γ t))
      have hfg_mem : MemLp (ft • gt) r volume := hft_mem.smul hgt_mem
      have hfgh_mem : MemLp ((ft • gt) • h₀) 1 volume := hfg_mem.smul hh₀_mem
      have hft_norm : eLpNorm ft p volume = eLpNorm f p volume :=
        (eLpNorm_comp_measurePreserving hf₀_mem.aestronglyMeasurable
          (measurePreserving_sub_right volume t)).trans
          (eLpNorm_congr_ae hf.aestronglyMeasurable.ae_eq_mk.symm)
      have hgt_norm : eLpNorm gt q volume = eLpNorm g q volume :=
        (eLpNorm_comp_measurePreserving hg₀_mem.aestronglyMeasurable
          (measurePreserving_add_right volume (γ t))).trans
          (eLpNorm_congr_ae hg.aestronglyMeasurable.ae_eq_mk.symm)
      have hh₀_norm : eLpNorm h₀ r' volume = eLpNorm h r' volume :=
        eLpNorm_congr_ae (hh r').aestronglyMeasurable.ae_eq_mk.symm
      rw [show (∫⁻ x : ℝ, ‖(f₀ (x - t) * g₀ (x + γ t)) * h₀ x‖ₑ) =
        eLpNorm ((ft • gt) • h₀) 1 volume from
          (eLpNorm_one_eq_lintegral_eNorm hfgh_mem.aestronglyMeasurable).symm]
      calc eLpNorm ((ft • gt) • h₀) 1 volume
          ≤ eLpNorm (ft • gt) r volume * eLpNorm h₀ r' volume :=
            eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one
        _ ≤ (eLpNorm ft p volume * eLpNorm gt q volume) * eLpNorm h₀ r' volume :=
            mul_le_mul' (eLpNorm_smul_le_mul_eLpNorm_of_pos (zero_lt_one.trans_le hr1)) le_rfl
        _ = eLpNorm f p volume * eLpNorm g q volume * eLpNorm h r' volume := by
            rw [hft_norm, hgt_norm, hh₀_norm]
  calc ‖∫ x : ℝ, bhtAnnulus γ δ₁ δ₂ f₀ g₀ x * h₀ x‖ₑ
      ≤ ∫⁻ t in A, ∫⁻ x : ℝ, ‖bhtIntegrand γ f₀ g₀ x t‖ₑ * ‖h₀ x‖ₑ := hstep1.trans_eq hstep2
    _ ≤ ∫⁻ t in A, ‖((t : ℂ))⁻¹‖ₑ *
          (eLpNorm f p volume * eLpNorm g q volume * eLpNorm h r' volume) := lintegral_mono hinner
    _ = (∫⁻ t in A, ‖((t : ℂ))⁻¹‖ₑ) *
          (eLpNorm f p volume * eLpNorm g q volume * eLpNorm h r' volume) :=
        lintegral_mul_const _ (Complex.continuous_ofReal.measurable.inv.eNorm)
    _ = M * eLpNorm h r' volume := by
        rw [lintegral_annulus_enorm_inv hδ₁ hδ]; dsimp only [M]; ring

theorem memLp_bhtAnnulus {γ : ℝ → ℝ} (hγ : Measurable γ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ₂) {p q r : ℝ≥0∞}
    (hr1 : 1 ≤ r) (hrt : r < ⊤) (hpqr : IsHolderTriple p q r)
    {f g : ℝ → ℂ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (bhtAnnulus γ δ₁ δ₂ f g) r volume :=
  (memLp_and_eLpNorm_bhtAnnulus_le hγ hδ₁ hδ hr1 hrt hpqr hf hg).1

theorem eLpNorm_bhtAnnulus_le {γ : ℝ → ℝ} (hγ : Measurable γ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ₂) {p q r : ℝ≥0∞}
    (hr1 : 1 ≤ r) (hrt : r < ⊤) (hpqr : IsHolderTriple p q r)
    {f g : ℝ → ℂ} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    eLpNorm (bhtAnnulus γ δ₁ δ₂ f g) r volume ≤
      ENNReal.ofReal (2 * Real.log (δ₂ / δ₁)) * eLpNorm f p volume * eLpNorm g q volume :=
  (memLp_and_eLpNorm_bhtAnnulus_le hγ hδ₁ hδ hr1 hrt hpqr hf hg).2

/-- Unconditional standard Lean axioms boundedness of the compact-annulus operator
$H_{\Gamma, \delta_1, \delta_2}$ on every Hölder triple $(p, q, r)$ with $1 \le r < \infty$. -/
theorem isBilinearOperatorBounded_bhtAnnulus {γ : ℝ → ℝ} (hγ : Measurable γ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ₂) {p q r : ℝ≥0∞}
    (hr1 : 1 ≤ r) (hrt : r < ⊤) (hpqr : IsHolderTriple p q r) :
    IsBilinearOperatorBounded (bhtAnnulus γ δ₁ δ₂) p q r := by
  have hlog_nn : 0 ≤ 2 * Real.log (δ₂ / δ₁) :=
    mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hδ₁).mpr hδ.le))
  let C : ℝ≥0 := ⟨2 * Real.log (δ₂ / δ₁), hlog_nn⟩
  refine ⟨C, fun f g hf hg ↦ ?_⟩
  obtain ⟨hm, hbd⟩ := memLp_and_eLpNorm_bhtAnnulus_le hγ hδ₁ hδ hr1 hrt hpqr hf hg
  have hC : ENNReal.ofReal (2 * Real.log (δ₂ / δ₁)) = (C : ℝ≥0∞) :=
    ENNReal.ofReal_coe_nnreal (p := C)
  exact ⟨hm, hC ▸ hbd⟩

end CompactAnnulusBound

section FlatCurveCounterexample

open Filter Set
open scoped ENNReal NNReal

private lemma bhtIntegrand_neg_id_eq_zero_of_abs_lt {g : ℝ → ℂ} {x t : ℝ}
    (ht : |t| < x - 1) :
    bhtIntegrand (fun s : ℝ ↦ -s) ((Set.Icc (-1 : ℝ) 0).indicator 1) g x t = 0 := by
  have hxt : x - t ∉ Set.Icc (-1 : ℝ) 0 := fun hmem ↦ by
    linarith [lt_of_le_of_lt (le_abs_self t) ht, hmem.2]
  simp [bhtIntegrand_def, Set.indicator_of_notMem hxt]

private lemma indicator_bhtIntegrand_neg_id_eq {x ε : ℝ} (hx : 1 < x) (hεx : ε ≤ x - 1) :
    {t : ℝ | ε < |t|}.indicator
      (bhtIntegrand (fun s : ℝ ↦ -s)
        ((Set.Icc (-1 : ℝ) 0).indicator 1)
        ((Set.Icc (-1 : ℝ) 0).indicator 1) x) =
    (Set.Icc x (x + 1)).indicator (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) := by
  ext t
  have hsub : x + -t = x - t := (sub_eq_add_neg x t).symm
  by_cases ht_mem : t ∈ Set.Icc x (x + 1)
  · have ht_pos : 1 < t := lt_of_lt_of_le hx ht_mem.1
    have ht_out : t ∈ {s : ℝ | ε < |s|} := by
      change ε < |t|
      rw [abs_of_pos (zero_lt_one.trans ht_pos)]; linarith [ht_mem.1]
    have hxt_mem : x - t ∈ Set.Icc (-1 : ℝ) 0 :=
      ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
    rw [Set.indicator_of_mem ht_out, Set.indicator_of_mem ht_mem]
    simp [bhtIntegrand_def, hsub, Set.indicator_of_mem hxt_mem]
  · rw [Set.indicator_of_notMem ht_mem]
    by_cases ht_out : t ∈ {s : ℝ | ε < |s|}
    · rw [Set.indicator_of_mem ht_out]
      have hxt_notMem : x - t ∉ Set.Icc (-1 : ℝ) 0 := fun hmem ↦
        ht_mem ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      simp [bhtIntegrand_def, hsub, Set.indicator_of_notMem hxt_notMem]
    · exact Set.indicator_of_notMem ht_out _

private lemma norm_bilinearHilbertTransform_neg_id_ge {x : ℝ} (hx1 : 1 < x) :
    1 / (x + 1) ≤
      ‖bilinearHilbertTransform (fun s : ℝ ↦ -s)
        ((Set.Icc (-1 : ℝ) 0).indicator 1)
        ((Set.Icc (-1 : ℝ) 0).indicator 1) x‖ := by
  have hvan : ∀ t, |t| < x - 1 →
      bhtIntegrand (fun s : ℝ ↦ -s)
        ((Set.Icc (-1 : ℝ) 0).indicator 1)
        ((Set.Icc (-1 : ℝ) 0).indicator 1) x t = 0 :=
    fun _ ht ↦ bhtIntegrand_neg_id_eq_zero_of_abs_lt ht
  have hpv := hasBHTPrincipalValue_of_vanish_near_zero (sub_pos.mpr hx1) hvan
  rw [hpv.bilinearHilbertTransform_eq, bhtTruncated_def,
    ← integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable),
    indicator_bhtIntegrand_neg_id_eq hx1 (by linarith),
    integral_indicator measurableSet_Icc, integral_complex_ofReal, Complex.norm_real]
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Icc x (x + 1)) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
      measurable_inv.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht_pos : 1 < t := lt_of_lt_of_le hx1 ht.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans ht_pos))]
    exact inv_le_one_of_one_le₀ ht_pos.le
  have hge := setIntegral_ge_of_const_le_real (c := 1 / (x + 1)) measurableSet_Icc
    measure_Icc_lt_top.ne (fun t ht ↦ by
      have ht_pos : 0 < t := zero_lt_one.trans (lt_of_lt_of_le hx1 ht.1)
      rw [one_div]; exact inv_anti₀ ht_pos ht.2) hint
  rw [Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left, mul_one] at hge
  rw [Real.norm_eq_abs]
  exact hge.trans (le_abs_self _)

private lemma half_le_setLIntegral_enorm_bht_neg_id (k : ℕ) :
    (1 / 2 : ℝ≥0∞) ≤
      ∫⁻ x in Set.Ioc ((2 : ℝ) ^ (k + 1) - 1) ((2 : ℝ) ^ (k + 2) - 1),
        ‖bilinearHilbertTransform (fun s : ℝ ↦ -s)
          ((Set.Icc (-1 : ℝ) 0).indicator 1)
          ((Set.Icc (-1 : ℝ) 0).indicator 1) x‖ₑ := by
  let f₀ : ℝ → ℂ := (Set.Icc (-1 : ℝ) 0).indicator 1
  let H := bilinearHilbertTransform (fun s : ℝ ↦ -s) f₀ f₀
  let a : ℝ := (2 : ℝ) ^ (k + 1) - 1
  let b : ℝ := (2 : ℝ) ^ (k + 2) - 1
  have hk_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 k))
  have ha1 : 1 ≤ a := by dsimp [a]; linarith
  have h_mono : ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal (1 / (b + 1)) ≤
      ∫⁻ x in Set.Ioc a b, ‖H x‖ₑ := by
    refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
    have hx1 : 1 < x := lt_of_le_of_lt ha1 hx.1
    have hxb : 1 / (b + 1) ≤ 1 / (x + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [hx.2])
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hxb.trans (norm_bilinearHilbertTransform_neg_id_ge hx1))
  rw [setLIntegral_const, Real.volume_Ioc] at h_mono
  have h_ab : b - a = (2 : ℝ) ^ (k + 1) := by dsimp [a, b]; ring
  have h_b1 : b + 1 = (2 : ℝ) ^ (k + 2) := by dsimp [b]; ring
  rw [h_ab, h_b1, ← ENNReal.ofReal_mul (by positivity)] at h_mono
  have h_prod : 1 / (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 1) = 1 / 2 := by
    rw [pow_succ (2 : ℝ) (k + 1)]; field_simp
  rw [h_prod, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] at h_mono
  exact h_mono

/-- For the flat curve $\gamma(t) = -t$, `IsBHTBounded` fails at $(p, q, r) = (2, 2, 1)$. -/
theorem not_isBHTBounded_neg_id_two_two_one :
    ¬ IsBHTBounded (fun t : ℝ ↦ -t) 2 2 1 := by
  rintro ⟨C, hC⟩
  let f₀ : ℝ → ℂ := (Set.Icc (-1 : ℝ) 0).indicator 1
  have hf₀_mem : MemLp f₀ 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_Icc_lt_top.ne)
  let H := bilinearHilbertTransform (fun s : ℝ ↦ -s) f₀ f₀
  have hH_mem : MemLp H 1 volume := (hC f₀ f₀ hf₀_mem hf₀_mem).1
  have h_disj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      Set.Ioc ((2 : ℝ) ^ (k + 1) - 1) ((2 : ℝ) ^ (k + 2) - 1)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨hxi, hxj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ (j + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [hxi.2, hxj.1]
    · have hpow : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (i + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [hxj.2, hxi.1]
  have h_sum_le : ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ≤ eLpNorm H 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hH_mem.aestronglyMeasurable]
    refine (tsum_le_tsum half_le_setLIntegral_enorm_bht_neg_id).trans ?_
    rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioc) h_disj]
    exact setLIntegral_le_lintegral _ _
  have h_sum_top : (∑' _ : ℕ, (1 / 2 : ℝ≥0∞)) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  rw [h_sum_top, top_le_iff] at h_sum_le
  exact hH_mem.eLpNorm_lt_top.ne h_sum_le

end FlatCurveCounterexample

section TopEndpointCounterexample

open Filter Set
open scoped ENNReal NNReal Topology ContDiff

private noncomputable def bumpChi1 (M : ℝ) (hM : 500 ≤ M) : ContDiffBump ((M + 20) / 2) :=
  ⟨(M - 20) / 2, M / 2, by linarith, by linarith⟩

private noncomputable def bumpChi2 (M : ℝ) (hM : 500 ≤ M) : ContDiffBump (-(M ^ 3 + 1) / 2) :=
  ⟨(M ^ 3 - 1) / 2, M ^ 3 / 2,
    by have : (500 : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hM 3; linarith,
    by linarith⟩

private lemma bumpChi1_eq_one {M : ℝ} (hM : 500 ≤ M) {y : ℝ} (hy : y ∈ Set.Icc 20 M) :
    bumpChi1 M hM y = 1 :=
  (bumpChi1 M hM).one_of_mem_closedBall <| by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by dsimp [bumpChi1]; linarith [hy.1], by dsimp [bumpChi1]; linarith [hy.2]⟩

private lemma bumpChi1_eq_zero_of_le_ten {M : ℝ} (hM : 500 ≤ M) {y : ℝ} (hy : y ≤ 10) :
    bumpChi1 M hM y = 0 := by
  by_contra hne
  have hmem : y ∈ Function.support (bumpChi1 M hM) := hne
  rw [(bumpChi1 M hM).support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  have hb := abs_lt.mp hmem
  dsimp [bumpChi1] at hb; linarith

private lemma bumpChi1_support_subset {M : ℝ} (hM : 500 ≤ M) :
    Function.support (bumpChi1 M hM) ⊆ Set.Ioo 10 (M + 10) := fun y hy ↦ by
  rw [(bumpChi1 M hM).support_eq, Metric.mem_ball, Real.dist_eq] at hy
  have hb := abs_lt.mp hy
  dsimp [bumpChi1] at hb
  exact ⟨by linarith, by linarith⟩

private lemma bumpChi2_eq_one {M : ℝ} (hM : 500 ≤ M) {y : ℝ} (hy : y ∈ Set.Icc (-(M ^ 3)) (-1)) :
    bumpChi2 M hM y = 1 :=
  (bumpChi2 M hM).one_of_mem_closedBall <| by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by dsimp [bumpChi2]; linarith [hy.1], by dsimp [bumpChi2]; linarith [hy.2]⟩

private lemma bumpChi2_eq_zero_of_nonneg {M : ℝ} (hM : 500 ≤ M) {y : ℝ} (hy : 0 ≤ y) :
    bumpChi2 M hM y = 0 := by
  by_contra hne
  have hmem : y ∈ Function.support (bumpChi2 M hM) := hne
  rw [(bumpChi2 M hM).support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  have hb := abs_lt.mp hmem
  dsimp [bumpChi2] at hb; linarith

private noncomputable def endpointTestFReal (M : ℝ) (hM : 500 ≤ M) (y : ℝ) : ℝ :=
  if y ≤ 5 then 0 else bumpChi1 M hM y * (Real.sqrt y)⁻¹ * (Real.log y)⁻¹

private lemma endpointTestFReal_eq_zero_of_le_ten {M : ℝ} (hM : 500 ≤ M) {y : ℝ} (hy : y ≤ 10) :
    endpointTestFReal M hM y = 0 := by
  unfold endpointTestFReal
  split_ifs with h
  · rfl
  · rw [bumpChi1_eq_zero_of_le_ten hM hy, zero_mul, zero_mul]

private lemma contDiff_endpointTestFReal {M : ℝ} (hM : 500 ≤ M) :
    ContDiff ℝ (⊤ : ℕ∞) (endpointTestFReal M hM) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y < 9
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hy] with z hz
    exact endpointTestFReal_eq_zero_of_le_ten hM (by linarith)
  · have hy9 : 9 ≤ y := le_of_not_gt hy
    have hev : endpointTestFReal M hM =ᶠ[𝓝 y]
        fun z ↦ bumpChi1 M hM z * (Real.sqrt z)⁻¹ * (Real.log z)⁻¹ := by
      filter_upwards [lt_mem_nhds (by linarith : (5 : ℝ) < y)] with z hz
      simp [endpointTestFReal, not_le.mpr hz]
    have hy_pos : 0 < y := by linarith
    have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
    refine (((bumpChi1 M hM).contDiff.contDiffAt.mul
      ((Real.contDiffAt_sqrt hy_pos.ne').inv (Real.sqrt_pos.mpr hy_pos).ne')).mul
      ((Real.contDiffAt_log.mpr hy_pos.ne').inv hlog_pos.ne')).congr_of_eventuallyEq hev

private lemma hasCompactSupport_endpointTestFReal {M : ℝ} (hM : 500 ≤ M) :
    HasCompactSupport (endpointTestFReal M hM) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 10) (b := M + 10))
    fun y hy ↦ ?_
  have hmem : y ∈ Function.support (bumpChi1 M hM) := fun h0 ↦ hy <| by
    unfold endpointTestFReal; split_ifs <;> simp [h0]
  have hIoo := bumpChi1_support_subset hM hmem
  exact ⟨hIoo.1.le, hIoo.2.le⟩

private noncomputable def endpointSchwartzF (M : ℝ) (hM : 500 ≤ M) : SchwartzMap ℝ ℂ :=
  ((hasCompactSupport_endpointTestFReal hM).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_endpointTestFReal hM))

private noncomputable def endpointSchwartzG (M : ℝ) (hM : 500 ≤ M) : SchwartzMap ℝ ℂ :=
  ((bumpChi2 M hM).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bumpChi2 M hM).contDiff)

private lemma eLpNorm_endpointSchwartzG_top_le {M : ℝ} (hM : 500 ≤ M) :
    eLpNorm (endpointSchwartzG M hM : ℝ → ℂ) ⊤ volume ≤ 1 := by
  rw [eLpNorm_exponent_top ((endpointSchwartzG M hM).memLp ⊤ volume).aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_bound (C := 1) (Eventually.of_forall fun y ↦ ?_)).trans_eq
    ENNReal.ofReal_one
  change ‖(bumpChi2 M hM y : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpChi2 M hM).nonneg]
  exact (bumpChi2 M hM).le_one

private lemma two_le_log_ten : (2 : ℝ) ≤ Real.log 10 := by
  have hexp2 : Real.exp 2 < 10 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlog := Real.log_le_log (Real.exp_pos 2) hexp2.le
  rwa [Real.log_exp] at hlog

private lemma eLpNorm_endpointSchwartzF_two_le_one {M : ℝ} (hM : 500 ≤ M) :
    eLpNorm (endpointSchwartzF M hM : ℝ → ℂ) 2 volume ≤ 1 := by
  have hsm := ((endpointSchwartzF M hM).memLp 2 volume).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hsm]
  simp only [ENNReal.toReal_ofNat]
  suffices hlint : ∫⁻ y : ℝ, ‖(endpointSchwartzF M hM : ℝ → ℂ) y‖ₑ ^ (2 : ℝ) ≤ 1 by
    calc (∫⁻ y : ℝ, ‖(endpointSchwartzF M hM : ℝ → ℂ) y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (1 : ℝ≥0∞) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hlint (by positivity)
      _ = 1 := ENNReal.one_rpow _
  let maj : ℝ → ℝ := (Set.Ioc 10 (M + 10)).indicator fun y ↦ (y * (Real.log y) ^ 2)⁻¹
  have hpt : ∀ y : ℝ,
      ‖(endpointSchwartzF M hM : ℝ → ℂ) y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (maj y) := fun y ↦ by
    change ‖(endpointTestFReal M hM y : ℂ)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (maj y)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy : y ∈ Set.Ioc 10 (M + 10)
    · dsimp only [maj]
      rw [Set.indicator_of_mem hy]
      have hy5 : ¬ y ≤ 5 := by linarith [hy.1]
      have hy_pos : 0 < y := by linarith [hy.1]
      have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith [hy.1])
      simp only [endpointTestFReal, hy5, ↓reduceIte]
      have hchi := (bumpChi1 M hM).le_one (x := y)
      have hchi_nn := (bumpChi1 M hM).nonneg (x := y)
      have hprod_le : bumpChi1 M hM y * (Real.sqrt y)⁻¹ * (Real.log y)⁻¹ ≤
          1 * (Real.sqrt y)⁻¹ * (Real.log y)⁻¹ := by gcongr
      have hprod_nn : 0 ≤ bumpChi1 M hM y * (Real.sqrt y)⁻¹ * (Real.log y)⁻¹ := by positivity
      calc (bumpChi1 M hM y * (Real.sqrt y)⁻¹ * (Real.log y)⁻¹) ^ 2
          ≤ ((Real.sqrt y)⁻¹ * (Real.log y)⁻¹) ^ 2 := by
            nlinarith [one_mul (Real.sqrt y)⁻¹]
        _ = (y * (Real.log y) ^ 2)⁻¹ := by
            rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt hy_pos.le, mul_inv]
    · dsimp only [maj]
      rw [Set.indicator_of_notMem hy]
      have h0 : endpointTestFReal M hM y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support (bumpChi1 M hM) := fun hb0 ↦ hne <| by
          unfold endpointTestFReal; split_ifs <;> simp [hb0]
        have hIoo := bumpChi1_support_subset hM hmem
        exact hy ⟨hIoo.1, hIoo.2.le⟩
      simp [h0]
  have hderiv : ∀ y ∈ Set.uIcc 10 (M + 10),
      HasDerivAt (fun z : ℝ ↦ -(Real.log z)⁻¹) ((y * (Real.log y) ^ 2)⁻¹) y := fun y hy ↦ by
    rw [Set.uIcc_of_le (by linarith : (10 : ℝ) ≤ M + 10)] at hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith [hy.1])
    have hd := ((Real.hasDerivAt_log hy_pos.ne').inv hlog_pos.ne').neg
    refine hd.congr_deriv ?_
    field_simp [hy_pos.ne', hlog_pos.ne']
  have hcont_on : ContinuousOn (fun y : ℝ ↦ (y * (Real.log y) ^ 2)⁻¹) (Set.Icc 10 (M + 10)) :=
    fun y hy ↦ (ContinuousAt.inv₀ (continuous_id.continuousAt.mul
      ((Real.continuousAt_log (by linarith [hy.1])).pow 2))
      (mul_ne_zero (show y ≠ 0 by linarith [hy.1])
        (pow_ne_zero 2 (Real.log_pos (by linarith [hy.1])).ne'))).continuousWithinAt
  have hint_maj : Integrable maj volume := by
    rw [show maj = (Set.Ioc 10 (M + 10)).indicator (fun y ↦ (y * (Real.log y) ^ 2)⁻¹) from rfl,
      integrable_indicator_iff measurableSet_Ioc]
    exact hcont_on.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmaj_nn : ∀ y : ℝ, 0 ≤ maj y := fun y ↦ Set.indicator_nonneg (fun z hz ↦ by
    have hz_pos : 0 < z := by linarith [hz.1]
    positivity) y
  have hint_val : ∫ y : ℝ, maj y ≤ 1 := by
    rw [show maj = (Set.Ioc 10 (M + 10)).indicator (fun y ↦ (y * (Real.log y) ^ 2)⁻¹) from rfl,
      integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (10 : ℝ) ≤ M + 10),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_on.intervalIntegrable_of_Icc (by linarith))]
    have hlogM_pos : 0 < Real.log (M + 10) := Real.log_pos (by linarith)
    have hlog10 : (Real.log 10)⁻¹ ≤ 1 / 2 :=
      (one_div (Real.log 10)) ▸ one_div_le_one_div_of_le two_pos two_le_log_ten
    linarith [inv_nonneg.mpr hlogM_pos.le]
  calc ∫⁻ y : ℝ, ‖(endpointSchwartzF M hM : ℝ → ℂ) y‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ y : ℝ, ENNReal.ofReal (maj y) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ y : ℝ, maj y) :=
        (ofReal_integral_eq_lintegral_ofReal hint_maj (Eventually.of_forall hmaj_nn)).symm
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hint_val
    _ = 1 := ENNReal.ofReal_one

private lemma norm_bht_cube_endpoint_ge {M x : ℝ} (hM : 500 ≤ M)
    (hx : x ∈ Set.Icc 100 (M / 2)) :
    1 / (3 * Real.sqrt (2 * x)) ≤
      ‖bilinearHilbertTransform (fun t : ℝ ↦ t ^ 3)
        (endpointSchwartzF M hM) (endpointSchwartzG M hM) x‖ := by
  let fR : ℝ → ℝ := endpointTestFReal M hM
  let gR : ℝ → ℝ := bumpChi2 M hM
  have hx_pos : 0 < x := by linarith [hx.1]
  have hvan : ∀ t : ℝ, |t| < 4 →
      bhtIntegrand (fun s : ℝ ↦ s ^ 3) (endpointSchwartzF M hM)
        (endpointSchwartzG M hM) x t = 0 := fun t ht ↦ by
    have ht_gt : -4 < t := (abs_lt.mp ht).1
    have ht3 : -64 < t ^ 3 := by nlinarith [sq_nonneg (t - 2)]
    have hxg_nn : 0 ≤ x + t ^ 3 := by linarith [hx.1]
    have hg0 : gR (x + t ^ 3) = 0 := bumpChi2_eq_zero_of_nonneg hM hxg_nn
    change ((fR (x - t) : ℂ) * (gR (x + t ^ 3) : ℂ)) / (t : ℂ) = 0
    simp [hg0]
  have hpv := hasBHTPrincipalValue_of_vanish_near_zero (by norm_num : (0 : ℝ) < 4) hvan
  rw [hpv.bilinearHilbertTransform_eq]
  let hfun : ℝ → ℝ := fun t ↦ if 2 < |t| then fR (x - t) * gR (x + t ^ 3) / t else 0
  have htrunc_eq : bhtTruncated (fun s : ℝ ↦ s ^ 3)
      (endpointSchwartzF M hM) (endpointSchwartzG M hM) (4 / 2) x =
      ((∫ t : ℝ, hfun t : ℝ) : ℂ) := by
    rw [bhtTruncated_def, show (4 : ℝ) / 2 = 2 by norm_num,
      ← integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable),
      ← integral_complex_ofReal]
    congr 1 with t
    by_cases ht : 2 < |t|
    · rw [Set.indicator_of_mem (show t ∈ {s : ℝ | 2 < |s|} from ht)]
      simp only [ht, hfun, ↓reduceIte, bhtIntegrand_def]
      change ((fR (x - t) : ℂ) * (gR (x + t ^ 3) : ℂ)) / (t : ℂ) = _
      push_cast; rfl
    · rw [Set.indicator_of_notMem (show t ∉ {s : ℝ | 2 < |s|} from ht)]
      simp [ht, hfun]
  rw [htrunc_eq, Complex.norm_real, Real.norm_eq_abs]
  have hh_nonpos : ∀ t : ℝ, hfun t ≤ 0 := fun t ↦ by
    dsimp only [hfun]
    split_ifs with ht
    · rcases lt_or_gt_of_ne (fun h0 : t = 0 ↦ by norm_num [h0] at ht) with ht_neg | ht_pos
      · have hf_nn : 0 ≤ fR (x - t) := by
          unfold fR endpointTestFReal; split_ifs with hle
          · exact le_rfl
          · have hy_pos : 0 < x - t := by linarith
            have hlog_pos : 0 < Real.log (x - t) := Real.log_pos (by linarith)
            exact mul_nonneg (mul_nonneg (bumpChi1 M hM).nonneg (by positivity)) (by positivity)
        have hg_nn : 0 ≤ gR (x + t ^ 3) := (bumpChi2 M hM).nonneg
        exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg hf_nn hg_nn) ht_neg.le
      · have hxg_nn : 0 ≤ x + t ^ 3 := by positivity
        rw [show gR (x + t ^ 3) = 0 from bumpChi2_eq_zero_of_nonneg hM hxg_nn,
          mul_zero, zero_div]
    · exact le_rfl
  have hh_int : Integrable hfun volume := by
    have hcont : Continuous (fun t : ℝ ↦ fR (x - t) * gR (x + t ^ 3)) :=
      ((contDiff_endpointTestFReal hM).continuous.comp (continuous_const.sub continuous_id)).mul
        ((bumpChi2 M hM).continuous.comp (continuous_const.add (continuous_pow 3)))
    have hcs : HasCompactSupport (fun t : ℝ ↦ fR (x - t) * gR (x + t ^ 3)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := x - (M + 10)) (b := x)) fun t ht ↦ ?_
      have hf_ne : fR (x - t) ≠ 0 := fun h0 ↦ ht (by simp [h0])
      have hmem : x - t ∈ Function.support (bumpChi1 M hM) := fun hb0 ↦ hf_ne <| by
        unfold fR endpointTestFReal; split_ifs <;> simp [hb0]
      have hIoo := bumpChi1_support_subset hM hmem
      exact ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩
    refine (hcont.integrable_of_hasCompactSupport hcs).norm.const_mul (1 / 2) |>.mono' ?_ ?_
    · have hmeas : MeasurableSet {t : ℝ | 2 < |t|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have heq : hfun = {t : ℝ | 2 < |t|}.indicator (fun t ↦ fR (x - t) * gR (x + t ^ 3) / t) := by
        ext t; dsimp [hfun, Set.indicator]
      rw [heq]
      exact (hcont.measurable.div measurable_id).aestronglyMeasurable.indicator hmeas
    · refine Eventually.of_forall fun t ↦ ?_
      dsimp only [hfun]
      split_ifs with ht
      · rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs, mul_comm (1 / 2 : ℝ), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          ((one_div |t|) ▸ one_div_le_one_div_of_le two_pos ht.le) (abs_nonneg _)
      · simp only [norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _)
  set a : ℝ := 2 * x ^ ((1 : ℝ) / 3)
  have hx_rpow_gt4 : 4 < x ^ ((1 : ℝ) / 3) := by
    have h64 : (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h64]
    exact Real.rpow_lt_rpow (by positivity) (by linarith [hx.1]) (by positivity)
  have ha_gt8 : 8 < a := by dsimp [a]; linarith
  have ha_cube : a ^ 3 = 8 * x := by
    dsimp [a]
    rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hx_pos.le]
    norm_num
  have ha_lt_x : a < x := by
    by_contra hge
    have hge' : x ≤ a := le_of_not_gt hge
    have hpow : x ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hx_pos.le hge' 3
    rw [ha_cube] at hpow
    have hx2 : 100 ≤ x ^ 2 := by nlinarith [hx.1]
    nlinarith
  have hsub_le : ∫ t in Set.Icc (-x) (-a), (-hfun t) ≤ -(∫ t : ℝ, hfun t) := by
    rw [← integral_neg]
    exact setIntegral_le_integral hh_int.neg
      (Eventually.of_forall fun t ↦ neg_nonneg.mpr (hh_nonpos t))
  have hpt_sub : ∀ t ∈ Set.Icc (-x) (-a),
      (1 / (Real.sqrt (2 * x) * Real.log (2 * x))) * (-t)⁻¹ ≤ -hfun t := fun t ht ↦ by
    have ht_lt : t < -8 := by linarith [ht.2, ha_gt8]
    have habs : 2 < |t| := by rw [abs_of_neg (by linarith)]; linarith
    have hxt_Icc : x - t ∈ Set.Icc 20 M := ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.1]⟩
    have hxt_le2x : x - t ≤ 2 * x := by linarith [ht.1]
    have hxt5 : ¬ x - t ≤ 5 := by linarith [hxt_Icc.1]
    have hf_val : fR (x - t) = (Real.sqrt (x - t))⁻¹ * (Real.log (x - t))⁻¹ := by
      simp only [fR, endpointTestFReal, hxt5, ↓reduceIte, bumpChi1_eq_one hM hxt_Icc, one_mul]
    have hs3_ge : a ^ 3 ≤ (-t) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith [ht.2]) 3
    have hs3_le : (-t) ^ 3 ≤ (M / 2) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith [ht.1, hx.2]) 3
    have ht3_eq : t ^ 3 = -((-t) ^ 3) := by ring
    have hxg_Icc : x + t ^ 3 ∈ Set.Icc (-(M ^ 3)) (-1) := by
      rw [ht3_eq]
      refine ⟨?_, ?_⟩
      · nlinarith [hs3_le, hx.1, hM]
      · linarith [hs3_ge, ha_cube, hx.1]
    have hg_val : gR (x + t ^ 3) = 1 := bumpChi2_eq_one hM hxg_Icc
    have hfun_eq : -hfun t = fR (x - t) * (-t)⁻¹ := by
      simp only [hfun, habs, ↓reduceIte, hg_val, mul_one]
      have ht_ne : t ≠ 0 := by linarith
      field_simp [ht_ne]
    rw [hfun_eq, hf_val]
    have hsq_le : Real.sqrt (x - t) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hxt_le2x
    have hlog_le : Real.log (x - t) ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith [hxt_Icc.1]) hxt_le2x
    have hlog_pos : 0 < Real.log (x - t) := Real.log_pos (by linarith [hxt_Icc.1])
    have hsq_pos : 0 < Real.sqrt (x - t) := Real.sqrt_pos.mpr (by linarith [hxt_Icc.1])
    have hfac : 1 / (Real.sqrt (2 * x) * Real.log (2 * x)) ≤
        (Real.sqrt (x - t))⁻¹ * (Real.log (x - t))⁻¹ := by
      rw [← mul_inv, ← one_div]
      exact one_div_le_one_div_of_le (mul_pos hsq_pos hlog_pos)
        (mul_le_mul hsq_le hlog_le hlog_pos.le (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_right hfac (inv_nonneg.mpr (by linarith))
  have hint_inv :
      IntegrableOn (fun t : ℝ ↦ (1 / (Real.sqrt (2 * x) * Real.log (2 * x))) * (-t)⁻¹)
        (Set.Icc (-x) (-a)) volume := by
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul ?_)
    exact fun t ht ↦ (ContinuousAt.inv₀ continuous_neg.continuousAt
      (by linarith [ht.2, ha_gt8])).continuousWithinAt
  have hmono_int := setIntegral_mono_on hint_inv hh_int.neg.integrableOn measurableSet_Icc hpt_sub
  have heval_inv : ∫ t in Set.Icc (-x) (-a), (-t)⁻¹ = Real.log (x / a) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -x ≤ -a)]
    have hd : ∀ t ∈ Set.uIcc (-x) (-a), HasDerivAt (fun z : ℝ ↦ -Real.log (-z)) ((-t)⁻¹) t :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith : -x ≤ -a)] at ht
        have ht_pos : 0 < -t := by linarith [ht.2, ha_gt8]
        have h1 := ((Real.hasDerivAt_log ht_pos.ne').comp t (hasDerivAt_id t).neg).neg
        exact h1.congr_deriv (by ring)
    have hci : ContinuousOn (fun t : ℝ ↦ (-t)⁻¹) (Set.Icc (-x) (-a)) :=
      fun t ht ↦ (ContinuousAt.inv₀ continuous_neg.continuousAt
        (by linarith [ht.2, ha_gt8])).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hci.intervalIntegrable_of_Icc (by linarith))]
    simp only [neg_neg, sub_neg_eq_add]
    rw [add_comm, ← sub_eq_add_neg, ← Real.log_div hx_pos.ne' (by linarith : a ≠ 0)]
  rw [integral_const_mul, heval_inv] at hmono_int
  have hlog_ge : (1 / 3 : ℝ) * Real.log (2 * x) ≤ Real.log (x / a) := by
    have ha_pos : 0 < a := by linarith
    have hx_ne : x ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    rw [Real.log_div hx_pos.ne' ha_pos.ne',
      show a = 2 * x ^ ((1 : ℝ) / 3) from rfl,
      Real.log_mul two_pos.ne' hx_ne, Real.log_rpow hx_pos,
      Real.log_mul two_pos.ne' hx_pos.ne']
    have hlog16 : 4 * Real.log 2 ≤ Real.log x := by
      have h16 : Real.log ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.log x :=
        Real.log_le_log (by positivity) (by norm_num; linarith [hx.1])
      rwa [Real.log_pow, Nat.cast_ofNat] at h16
    linarith
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith [hx.1])
  have hsq2x_pos : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr (by positivity)
  have hlb : 1 / (3 * Real.sqrt (2 * x)) ≤ -(∫ t : ℝ, hfun t) := by
    calc 1 / (3 * Real.sqrt (2 * x))
        = (1 / (Real.sqrt (2 * x) * Real.log (2 * x))) * ((1 / 3) * Real.log (2 * x)) := by
          field_simp [hsq2x_pos.ne', hlog2x_pos.ne']
      _ ≤ (1 / (Real.sqrt (2 * x) * Real.log (2 * x))) * Real.log (x / a) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ ≤ -(∫ t : ℝ, hfun t) := hmono_int.trans hsub_le
  exact hlb.trans (neg_le_abs _)

/-- Endpoint $q = \infty$ counterexample on Schwartz functions: for the non-flat cubic curve
$\gamma(t) = t^3 \in \mathcal{NF}$, `IsBHTBoundedOnSchwartz (fun t ↦ t ^ 3) 2 ⊤ 2` is false. -/
theorem not_isBHTBoundedOnSchwartz_cube_two_top_two :
    ¬ IsBHTBoundedOnSchwartz (fun t : ℝ ↦ t ^ 3) 2 ⊤ 2 := by
  rintro ⟨C, hC⟩
  set M : ℝ := max 500 (200 * Real.exp (18 * (C : ℝ) ^ 2 + 1))
  have hM : 500 ≤ M := le_max_left _ _
  have hM_exp : 200 * Real.exp (18 * (C : ℝ) ^ 2 + 1) ≤ M := le_max_right _ _
  let fS := endpointSchwartzF M hM
  let gS := endpointSchwartzG M hM
  let H := bilinearHilbertTransform (fun t : ℝ ↦ t ^ 3) fS gS
  obtain ⟨hH_mem, hH_bd⟩ := hC fS gS
  have hH_le_C : eLpNorm H 2 volume ≤ (C : ℝ≥0∞) := by
    calc eLpNorm H 2 volume
        ≤ (C : ℝ≥0∞) * eLpNorm (fS : ℝ → ℂ) 2 volume * eLpNorm (gS : ℝ → ℂ) ⊤ volume := hH_bd
      _ ≤ (C : ℝ≥0∞) * 1 * 1 := by
          gcongr
          · exact eLpNorm_endpointSchwartzF_two_le_one hM
          · exact eLpNorm_endpointSchwartzG_top_le hM
      _ = (C : ℝ≥0∞) := by simp
  have hlint_le : ∫⁻ x in Set.Icc 100 (M / 2), ‖H x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((C : ℝ) ^ 2) := by
    have htot : ∫⁻ x : ℝ, ‖H x‖ₑ ^ (2 : ℝ) ≤ ((C : ℝ≥0∞)) ^ (2 : ℝ) := by
      have h1 := ENNReal.rpow_le_rpow hH_le_C zero_le_two
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hH_mem.aestronglyMeasurable, ENNReal.toReal_ofNat,
        ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one] at h1
    refine (setLIntegral_le_lintegral _ _).trans (htot.trans_eq ?_)
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hlint_ge : ENNReal.ofReal ((1 / 18 : ℝ) * Real.log ((M / 2) / 100)) ≤
      ∫⁻ x in Set.Icc 100 (M / 2), ‖H x‖ₑ ^ (2 : ℝ) := by
    have hint_inv : IntegrableOn (fun x : ℝ ↦ (1 / 18 : ℝ) * x⁻¹)
        (Set.Icc 100 (M / 2)) volume := by
      refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul ?_)
      exact fun x hx ↦ (ContinuousAt.inv₀ continuous_id.continuousAt
        (show x ≠ 0 by linarith [hx.1])).continuousWithinAt
    have heval : ∫ x in Set.Icc 100 (M / 2), (1 / 18 : ℝ) * x⁻¹ =
        (1 / 18 : ℝ) * Real.log ((M / 2) / 100) := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : (100 : ℝ) ≤ M / 2),
        integral_inv_of_pos (by positivity) (by linarith)]
    have hnn_inv : ∀ᵐ x ∂volume.restrict (Set.Icc 100 (M / 2)), 0 ≤ (1 / 18 : ℝ) * x⁻¹ :=
      (ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun x hx ↦
          mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith [hx.1])))
    rw [← heval, ofReal_integral_eq_lintegral_ofReal hint_inv hnn_inv]
    refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
    have hpt := norm_bht_cube_endpoint_ge hM hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hsq_pt : (1 / 18 : ℝ) * x⁻¹ ≤ ‖H x‖ ^ 2 := by
      calc (1 / 18 : ℝ) * x⁻¹
          = (1 / (3 * Real.sqrt (2 * x))) ^ 2 := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        _ ≤ ‖H x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hpt 2
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal hsq_pt
  have hreal_le : (1 / 18 : ℝ) * Real.log ((M / 2) / 100) ≤ (C : ℝ) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp (hlint_ge.trans hlint_le)
  have hM_div : Real.exp (18 * (C : ℝ) ^ 2 + 1) ≤ (M / 2) / 100 := by linarith
  have hlog_big : 18 * (C : ℝ) ^ 2 + 1 ≤ Real.log ((M / 2) / 100) := by
    have h := Real.log_le_log (Real.exp_pos _) hM_div
    rwa [Real.log_exp] at h
  linarith

/-- Endpoint $q = \infty$ counterexample on $L^2 \times L^\infty \to L^2$: for the non-flat cubic
curve $\gamma(t) = t^3 \in \mathcal{NF}$, `IsBHTBounded (fun t ↦ t ^ 3) 2 ⊤ 2` is false. -/
theorem not_isBHTBounded_cube_two_top_two :
    ¬ IsBHTBounded (fun t : ℝ ↦ t ^ 3) 2 ⊤ 2 :=
  fun h ↦ not_isBHTBoundedOnSchwartz_cube_two_top_two (isBHTBoundedOnSchwartz_of_isBHTBounded h)

end TopEndpointCounterexample

end MeasureTheory
