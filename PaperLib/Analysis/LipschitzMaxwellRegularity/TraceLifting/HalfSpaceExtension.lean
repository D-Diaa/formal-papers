module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import TauCeti.Analysis.Sobolev.Trace.Extension

import PaperLib.Analysis.LipschitzMaxwellRegularity.TraceLifting.HalfSpaceKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Half-Space Gagliardo Extension from $H^{1/2}(\mathbb{R}^2)$ to $W^{1,2}(\mathbb{R}^3_+)$

This module constructs a bounded right inverse of the half-space Sobolev trace operator
`TauCeti.W1p.halfSpaceTrace` on $\mathbb{R}^3_+ = \{x \in \mathbb{R} \times \mathbb{R}^2 :
x_1 > 0\}$ for boundary data $f \in H^{1/2}(\mathbb{R}^2)$. Using the smooth mollifier lifting
`halfSpaceLift f` from `HalfSpaceKernel`, it proves the $L^2(\mathbb{R}^3_+)$ energy estimate
controlled by $\|f\|_{L^2(\mathbb{R}^2)} + [f]_{H^{1/2}(\mathbb{R}^2)}$ and identifies the
half-space boundary trace via vertical translation continuity in $W^{1,2}(\mathbb{R}^3_+)$.

## Main declarations

* `MeasureTheory.exists_halfSpace_gagliardo_extension`: existence of a uniform constant $C \ge 0$
  such that every $f \in H^{1/2}(\mathbb{R}^2)$ lifts to $u \in W^{1,2}(\mathbb{R}^3_+)$ with
  `TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u =ᵐ[volume] f` and norm controlled by
  $\|f\|_{L^2(\mathbb{R}^2)} + [f]_{H^{1/2}(\mathbb{R}^2)}$.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace

namespace MeasureTheory

private abbrev Euclid2 := EuclideanSpace ℝ (Fin 2)

private abbrev HalfSpaceAmbient := WithLp 2 (ℝ × Euclid2)

/-! ### Measure-theoretic and $L^2$ auxiliary bounds -/

private theorem quasiMeasurePreserving_smul {t : ℝ} (ht : t ≠ 0) :
    QuasiMeasurePreserving (fun z : Euclid2 => t • z) (volume : Measure Euclid2) volume := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_addHaar_smul volume ht]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

private theorem quasiMeasurePreserving_add_smul {t : ℝ} (ht : t ≠ 0) (y : Euclid2) :
    QuasiMeasurePreserving (fun z : Euclid2 => y + t • z) (volume : Measure Euclid2) volume :=
  (measurePreserving_add_left volume y).quasiMeasurePreserving.comp (quasiMeasurePreserving_smul ht)

private theorem quasiMeasurePreserving_shear (t : ℝ) (s : Set Euclid2) :
    QuasiMeasurePreserving (fun p : Euclid2 × Euclid2 => p.1 + t • p.2)
      ((volume : Measure Euclid2).prod ((volume : Measure Euclid2).restrict s)) volume := by
  have hmeas : Measurable (fun p : Euclid2 × Euclid2 => p.1 + t • p.2) := by fun_prop
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_⟩
  rw [Measure.map_apply hmeas hA, Measure.prod_apply_symm (hmeas hA)]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right (hmeas hA))).2 ?_
  refine Eventually.of_forall fun z => ?_
  have hpre : (Prod.mk · z) ⁻¹' ((fun p : Euclid2 × Euclid2 => p.1 + t • p.2) ⁻¹' A) =
      (fun y : Euclid2 => y + t • z) ⁻¹' A := by ext y; rfl
  dsimp only
  rw [hpre]
  exact ((measurePreserving_add_right volume (t • z)).measure_preimage hA.nullMeasurableSet).trans
    hA0

private theorem continuous_ennreal_sq : Continuous (fun a : ℝ≥0∞ => a ^ (2 : ℕ)) :=
  ENNReal.continuous_rpow_const.congr fun a => ENNReal.rpow_two a

private theorem lintegral_Ioi_inv_pow_four {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioi r, ENNReal.ofReal ((t ^ 4)⁻¹) = ENNReal.ofReal ((3 * r ^ 3)⁻¹) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (-4 : ℝ)) (Ioi r) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hr
  have hval : ∫ t in Ioi r, t ^ (-4 : ℝ) = (3 * r ^ 3)⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hr]
    have hpow : r ^ ((-4 : ℝ) + 1) = (r ^ 3)⁻¹ := by
      have h1 : (-4 : ℝ) + 1 = -(3 : ℕ) := by norm_num
      rw [h1, Real.rpow_neg hr.le, Real.rpow_natCast]
    rw [hpow]
    field_simp [hr.ne']
    ring
  have heq : ∫⁻ t in Ioi r, ENNReal.ofReal ((t ^ 4)⁻¹) =
      ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ (-4 : ℝ)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have htpos : 0 < t := hr.trans ht
    congr 1
    have h4 : (-4 : ℝ) = -(4 : ℕ) := by norm_num
    rw [h4, Real.rpow_neg htpos.le, Real.rpow_natCast]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (hr.trans ht).le _),
    hval]

private theorem lintegral_ball_sq_le (g : Euclid2 → ℝ≥0∞) (hg : AEMeasurable g volume) :
    (∫⁻ z in ball (0 : Euclid2) 1, g z) ^ 2 ≤
      volume (ball (0 : Euclid2) 1) * ∫⁻ z in ball (0 : Euclid2) 1, g z ^ 2 := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball (0 : Euclid2) 1)) hpq
    (aemeasurable_const (b := (1 : ℝ≥0∞))) hg.restrict
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
    Measure.restrict_apply, univ_inter] at h1
  have hsq := pow_le_pow_left' h1 2
  have h2 : ∀ a : ℝ≥0∞, (a ^ (1 / (2 : ℝ))) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hrpow2 : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := fun a => ENNReal.rpow_two a
  simpa only [mul_pow, hrpow2, h2] using hsq

/-- Cauchy--Schwarz $L^2$ bound for Bochner integrals supported inside the unit ball of
$\mathbb{R}^2$. -/
private theorem enorm_integral_ball_sq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Euclid2 → V} {h : Euclid2 → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (hh_meas : AEMeasurable h volume)
    (hzero : ∀ z, z ∉ ball (0 : Euclid2) 1 → g z = 0)
    (hle : ∀ z ∈ ball (0 : Euclid2) 1, ‖g z‖ₑ ≤ ENNReal.ofReal M * h z) :
    ‖∫ z : Euclid2, g z‖ₑ ^ 2 ≤
      ENNReal.ofReal (M ^ 2) * volume (ball (0 : Euclid2) 1) *
        ∫⁻ z in ball (0 : Euclid2) 1, h z ^ 2 := by
  have h1 : ‖∫ z : Euclid2, g z‖ₑ ≤
      ENNReal.ofReal M * ∫⁻ z in ball (0 : Euclid2) 1, h z := by
    calc ‖∫ z : Euclid2, g z‖ₑ
        ≤ ∫⁻ z : Euclid2, ‖g z‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ z in ball (0 : Euclid2) 1, ‖g z‖ₑ := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ ball (0 : Euclid2) 1
          · rw [indicator_of_mem hz]
          · rw [indicator_of_notMem hz, hzero z hz, eNorm_zero]
      _ ≤ ∫⁻ z in ball (0 : Euclid2) 1, ENNReal.ofReal M * h z :=
          setLIntegral_mono' measurableSet_ball hle
      _ = ENNReal.ofReal M * ∫⁻ z in ball (0 : Euclid2) 1, h z :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hcs := lintegral_ball_sq_le h hh_meas
  calc ‖∫ z : Euclid2, g z‖ₑ ^ 2
      ≤ (ENNReal.ofReal M * ∫⁻ z in ball (0 : Euclid2) 1, h z) ^ 2 := pow_le_pow_left' h1 2
    _ = ENNReal.ofReal (M ^ 2) * (∫⁻ z in ball (0 : Euclid2) 1, h z) ^ 2 := by
        rw [mul_pow, ← ENNReal.ofReal_pow hM]
    _ ≤ ENNReal.ofReal (M ^ 2) *
          (volume (ball (0 : Euclid2) 1) * ∫⁻ z in ball (0 : Euclid2) 1, h z ^ 2) := by gcongr
    _ = ENNReal.ofReal (M ^ 2) * volume (ball (0 : Euclid2) 1) *
          ∫⁻ z in ball (0 : Euclid2) 1, h z ^ 2 := by ring

private theorem eLpNorm_two_sq_eq {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    {μ : Measure α} {g : α → V} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem eLpNorm_two_le_of_lintegral_sq_le {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] {μ : Measure α} {g : α → V} (hg : AEStronglyMeasurable g μ)
    {B : ℝ≥0∞} (hB : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ ≤ B) :
    eLpNorm g 2 μ ≤ B ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_le_rpow hB (by norm_num)

private theorem setLIntegral_normalHalfSpace_eq {G : HalfSpaceAmbient → ℝ≥0∞}
    (hG : AEMeasurable (fun p : ℝ × Euclid2 => G (WithLp.toLp 2 p))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume)) :
    ∫⁻ x in TauCeti.normalHalfSpace (E := Euclid2) 0, G x =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Euclid2, G (WithLp.toLp 2 (t, y)) := by
  have hH : (TauCeti.normalHalfSpace (E := Euclid2) 0 : Set HalfSpaceAmbient) =
      WithLp.toLp 2 '' (Ioi (0 : ℝ) ×ˢ (univ : Set Euclid2)) := by
    ext x
    simp only [SetLike.mem_coe, TauCeti.mem_normalHalfSpace, mem_image, mem_prod, mem_Ioi,
      mem_univ, and_true, Prod.exists]
    exact ⟨fun h => ⟨x.fst, x.snd, h, WithLp.toLp_ofLp 2 x⟩,
      fun ⟨t, y, ht, hxy⟩ => by rw [← hxy]; exact ht⟩
  rw [hH]
  have hemb := (MeasurableEquiv.toLp 2 (ℝ × Euclid2)).measurableEmbedding
  have hmp := WithLp.volume_preserving_toLp ℝ Euclid2
  have h1 := hmp.setLIntegral_comp_preimage_emb hemb G
    (WithLp.toLp 2 '' (Ioi (0 : ℝ) ×ˢ (univ : Set Euclid2)))
  rw [Set.preimage_image_eq _ (WithLp.toLp_injective 2)] at h1
  rw [← h1, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  exact lintegral_prod _ hG

/-! ### Energy estimates in $L^2(\mathbb{R}^3_+)$ -/

/-- $L^2(\mathbb{R}^3_+)$ gradient energy bound controlled by the $H^{1/2}(\mathbb{R}^2)$
Gagliardo seminorm. -/
private theorem lintegral_sq_mollifierLiftGrad_le :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : Euclid2 → ℝ}, MemLp f 2 volume →
      ∫⁻ x in TauCeti.normalHalfSpace (E := Euclid2) 0,
          ‖mollifierLiftGrad f x‖ₑ ^ 2 ≤
        C * gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f ^ 2 := by
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := exists_bound_extDerivKernel
  let V : ℝ≥0∞ := volume (ball (0 : Euclid2) 1)
  have hV_lt : V < ⊤ := measure_ball_lt_top
  let C : ℝ≥0∞ := ENNReal.ofReal (M₁ ^ 2 / 3) * V
  refine ⟨C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt, fun {f} hf => ?_⟩
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hrank : Module.finrank ℝ Euclid2 = 2 := by simp [Euclid2]
  have hpt : ∀ (t : ℝ), 0 < t → ∀ (y : Euclid2),
      ‖mollifierLiftGrad f (WithLp.toLp 2 (t, y))‖ₑ ^ 2 ≤
        ENNReal.ofReal (M₁ ^ 2) * V *
          ∫⁻ w : Euclid2, (if ‖w - y‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) *
            ‖f w - f y‖ₑ ^ 2 := by
    intro t ht y
    have hdiff := mollifierLiftGrad_eq_diff hfloc (x := WithLp.toLp 2 (t, y)) ht
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hdiff
    have hmeas_z : AEMeasurable (fun z : Euclid2 => ‖f (y + t • z) - f y‖ₑ) volume :=
      ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add_smul ht.ne' y)).sub aestronglyMeasurable_const).eNorm
    have hint_sq : ‖∫ z : Euclid2, (f (y + t • z) - f y) • extDerivKernel z‖ₑ ^ 2 ≤
        ENNReal.ofReal (M₁ ^ 2) * V *
          ∫⁻ z in ball (0 : Euclid2) 1, ‖f (y + t • z) - f y‖ₑ ^ 2 := by
      refine enorm_integral_ball_sq_le hM₁_nonneg hmeas_z (fun z hz => by
        rw [extDerivKernel_eq_zero_of_notMem_ball hz, smul_zero]) (fun z _ => ?_)
      rw [eNorm_smul, mul_comm]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM₁ z)
    let I : ℝ≥0∞ :=
      ∫⁻ w : Euclid2, (if ‖w - y‖ < t then (1 : ℝ≥0∞) else 0) * ‖f w - f y‖ₑ ^ 2
    have hchg : ∫⁻ z in ball (0 : Euclid2) 1, ‖f (y + t • z) - f y‖ₑ ^ 2 =
        ENNReal.ofReal ((t ^ 2)⁻¹) * I := by
      rw [← lintegral_indicator measurableSet_ball]
      have heq : (fun z : Euclid2 => (ball (0 : Euclid2) 1).indicator
            (fun z => ‖f (y + t • z) - f y‖ₑ ^ 2) z) =
          fun z : Euclid2 =>
            (fun u : Euclid2 =>
              (if ‖u‖ < t then (1 : ℝ≥0∞) else 0) * ‖f (y + u) - f y‖ₑ ^ 2)
              (t • z) := by
        ext z
        by_cases hz : z ∈ ball (0 : Euclid2) 1
        · have htz : ‖t • z‖ < t := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
            have hz1 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
            nlinarith [ht]
          simp [indicator_of_mem hz, htz]
        · have htz : ¬ ‖t • z‖ < t := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, not_lt]
            have hz1 : 1 ≤ ‖z‖ := by simpa [mem_ball_zero_iff, not_lt] using hz
            nlinarith [ht]
          simp [indicator_of_notMem hz, htz]
      rw [heq]
      have hsc := Measure.lintegral_comp_smul (volume : Measure Euclid2)
        (fun u : Euclid2 =>
          (if ‖u‖ < t then (1 : ℝ≥0∞) else 0) * ‖f (y + u) - f y‖ₑ ^ 2) ht.ne'
      rw [hrank, abs_of_pos (inv_pos.mpr (pow_pos ht 2))] at hsc
      rw [hsc]
      congr 1
      dsimp only [I]
      rw [← lintegral_add_left_eq_self (fun w : Euclid2 =>
        (if ‖w - y‖ < t then (1 : ℝ≥0∞) else 0) * ‖f w - f y‖ₑ ^ 2) y]
      refine lintegral_congr fun u => ?_
      simp [add_sub_cancel_left]
    have hpow_inv : ENNReal.ofReal (t⁻¹) ^ 2 * ENNReal.ofReal ((t ^ 2)⁻¹) =
        ENNReal.ofReal ((t ^ 4)⁻¹) := by
      rw [← ENNReal.ofReal_pow (inv_nonneg.mpr ht.le),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [ht.ne']
    calc ‖mollifierLiftGrad f (WithLp.toLp 2 (t, y))‖ₑ ^ 2
        = ENNReal.ofReal (t⁻¹) ^ 2 *
            ‖∫ z : Euclid2, (f (y + t • z) - f y) • extDerivKernel z‖ₑ ^ 2 := by
          rw [hdiff, eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (inv_nonneg.mpr ht.le)]
      _ ≤ ENNReal.ofReal (t⁻¹) ^ 2 *
            (ENNReal.ofReal (M₁ ^ 2) * V *
              ∫⁻ z in ball (0 : Euclid2) 1, ‖f (y + t • z) - f y‖ₑ ^ 2) := by gcongr
      _ = ENNReal.ofReal (t⁻¹) ^ 2 *
            (ENNReal.ofReal (M₁ ^ 2) * V * (ENNReal.ofReal ((t ^ 2)⁻¹) * I)) := by rw [hchg]
      _ = ENNReal.ofReal (M₁ ^ 2) * V *
            ((ENNReal.ofReal (t⁻¹) ^ 2 * ENNReal.ofReal ((t ^ 2)⁻¹)) * I) := by ring
      _ = ENNReal.ofReal (M₁ ^ 2) * V * (ENNReal.ofReal ((t ^ 4)⁻¹) * I) := by rw [hpow_inv]
      _ = ENNReal.ofReal (M₁ ^ 2) * V *
            ∫⁻ w : Euclid2, (if ‖w - y‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) *
              ‖f w - f y‖ₑ ^ 2 := by
          congr 1
          dsimp only [I]
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun w => ?_
          split_ifs <;> simp
  have hmeas_g : AEMeasurable (fun p : ℝ × Euclid2 =>
      ‖mollifierLiftGrad f (WithLp.toLp 2 p)‖ₑ ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hcont : ContinuousOn (fun p : ℝ × Euclid2 =>
        ‖mollifierLiftGrad f (WithLp.toLp 2 p)‖ₑ ^ 2)
        (Ioi (0 : ℝ) ×ˢ (univ : Set Euclid2)) := by
      have hcomp : ContinuousOn (fun p : ℝ × Euclid2 => mollifierLiftGrad f (WithLp.toLp 2 p))
          (Ioi (0 : ℝ) ×ˢ (univ : Set Euclid2)) :=
        (continuousOn_mollifierLiftGrad hfloc).comp
          (WithLp.homeomorphProd 2 ℝ Euclid2).symm.continuous.continuousOn
          (fun p hp => (TauCeti.mem_normalHalfSpace 0 _).mpr (mem_Ioi.mp (mem_prod.mp hp).1))
      exact continuous_ennreal_sq.comp_continuousOn hcomp.eNorm
    have hmeas_on := hcont.aemeasurable (μ := volume) (measurableSet_Ioi.prod MeasurableSet.univ)
    rwa [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hmeas_on
  have hprod :=
    setLIntegral_normalHalfSpace_eq (G := fun x => ‖mollifierLiftGrad f x‖ₑ ^ 2) hmeas_g
  have hstep : ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ y : Euclid2, ‖mollifierLiftGrad f (WithLp.toLp 2 (t, y))‖ₑ ^ 2 ≤
      ENNReal.ofReal (M₁ ^ 2) * V *
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Euclid2, ∫⁻ w : Euclid2,
          (if ‖w - y‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) *
            ‖f w - f y‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt).ne]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt).ne]
    exact lintegral_mono fun y => hpt t ht y
  have hmeas_triple : AEMeasurable
      (fun p : ℝ × (Euclid2 × Euclid2) =>
        (if ‖p.2.2 - p.2.1‖ < p.1 then ENNReal.ofReal ((p.1 ^ 4)⁻¹) else 0) *
          ‖f p.2.2 - f p.2.1‖ₑ ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) := by
    have hset : MeasurableSet {p : ℝ × (Euclid2 × Euclid2) | ‖p.2.2 - p.2.1‖ < p.1} :=
      measurableSet_lt ((measurable_snd.comp measurable_snd).sub
        (measurable_fst.comp measurable_snd)).norm measurable_fst
    have h1 : Measurable (fun p : ℝ × (Euclid2 × Euclid2) =>
        if ‖p.2.2 - p.2.1‖ < p.1 then ENNReal.ofReal ((p.1 ^ 4)⁻¹) else 0) :=
      Measurable.ite hset (((measurable_fst.pow_const 4).inv).ennreal_ofReal) measurable_const
    have hq2 : QuasiMeasurePreserving (fun p : ℝ × (Euclid2 × Euclid2) => p.2.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) volume :=
      Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
    have hq1 : QuasiMeasurePreserving (fun p : ℝ × (Euclid2 × Euclid2) => p.2.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) volume :=
      Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
    exact h1.aemeasurable.mul
      (((hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq2).sub
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq1)).eNorm.pow_const 2)
  have hinner_eq : ∀ t : ℝ,
      (∫⁻ y : Euclid2, ∫⁻ w : Euclid2,
        (if ‖w - y‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) * ‖f w - f y‖ₑ ^ 2) =
      ∫⁻ q : Euclid2 × Euclid2,
        (if ‖q.2 - q.1‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) *
          ‖f q.2 - f q.1‖ₑ ^ 2 ∂(volume.prod volume) := fun t => by
    have hmeas_q : AEMeasurable (fun q : Euclid2 × Euclid2 =>
        (if ‖q.2 - q.1‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) *
          ‖f q.2 - f q.1‖ₑ ^ 2) (volume.prod volume) := by
      have hset : MeasurableSet {q : Euclid2 × Euclid2 | ‖q.2 - q.1‖ < t} :=
        measurableSet_lt (measurable_snd.sub measurable_fst).norm measurable_const
      have h1 : Measurable (fun q : Euclid2 × Euclid2 =>
          if ‖q.2 - q.1‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) :=
        Measurable.ite hset measurable_const measurable_const
      exact h1.aemeasurable.mul
        (((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).sub
          (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)).eNorm.pow_const 2)
    exact (lintegral_prod _ hmeas_q).symm
  have hswap : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Euclid2, ∫⁻ w : Euclid2,
        (if ‖w - y‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) * ‖f w - f y‖ₑ ^ 2) =
      ∫⁻ q : Euclid2 × Euclid2,
        (∫⁻ t in Ioi (0 : ℝ),
          if ‖q.2 - q.1‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) *
          ‖f q.2 - f q.1‖ₑ ^ 2 ∂(volume.prod volume) := by
    simp_rw [hinner_eq]
    rw [lintegral_lintegral_swap hmeas_triple]
    refine lintegral_congr fun q => ?_
    exact lintegral_mul_const'' _ (Measurable.ite
      (measurableSet_lt measurable_const measurable_id)
      ((measurable_id.pow_const 4).inv.ennreal_ofReal) measurable_const).aemeasurable
  have hgag : (∫⁻ q : Euclid2 × Euclid2,
        (∫⁻ t in Ioi (0 : ℝ),
          if ‖q.2 - q.1‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) *
          ‖f q.2 - f q.1‖ₑ ^ 2 ∂(volume.prod volume)) =
      ENNReal.ofReal (1 / 3) * gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f ^ 2 := by
    have hgs : gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f ^ 2 =
        ∫⁻ q : Euclid2 × Euclid2,
          ‖gagliardoDiffQuotient 2 (1 / 2) 2 f q‖ₑ ^ 2 ∂(volume.prod volume) := by
      rw [gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm'_eq_lintegral_eNorm]
      have hpow : ∀ a : ℝ≥0∞, (a ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = a := fun a => by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      simp only [hpow, ENNReal.rpow_two]
    rw [hgs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun q => ?_
    by_cases hdist : ‖q.2 - q.1‖ = 0
    · have hqeq : q.2 = q.1 := sub_eq_zero.mp (norm_eq_zero.mp hdist)
      simp [hqeq, gagliardoDiffQuotient_apply]
    · have hr : 0 < ‖q.2 - q.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdist)
      have ht_int : (∫⁻ t in Ioi (0 : ℝ),
            if ‖q.2 - q.1‖ < t then ENNReal.ofReal ((t ^ 4)⁻¹) else 0) =
          ENNReal.ofReal ((3 * ‖q.2 - q.1‖ ^ 3)⁻¹) := by
        rw [← lintegral_Ioi_inv_pow_four hr, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t => ?_
        by_cases hgt : ‖q.2 - q.1‖ < t
        · have htpos : 0 < t := hr.trans hgt
          simp [indicator_of_mem (mem_Ioi.mpr htpos), hgt]
        · by_cases htpos : 0 < t
          · simp [indicator_of_mem (mem_Ioi.mpr htpos), hgt]
          · simp [indicator_of_notMem (show t ∉ Ioi ‖q.2 - q.1‖ from hgt),
              indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from htpos)]
      rw [ht_int]
      have hsymm : ‖q.1 - q.2‖ = ‖q.2 - q.1‖ := norm_sub_rev q.1 q.2
      have hsub_enorm : ‖f q.1 - f q.2‖ₑ = ‖f q.2 - f q.1‖ₑ := by
        rw [← neg_sub (f q.2) (f q.1), eNorm_neg]
      have hexp : ((2 : ℝ) + (1 / 2 : ℝ) * 2) / 2 = 3 / 2 := by norm_num
      have hden_pos : 0 < ‖q.2 - q.1‖ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
      have hden_sq : (‖q.2 - q.1‖ ^ (3 / 2 : ℝ)) ^ 2 = ‖q.2 - q.1‖ ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        norm_num
      have hrhs : ‖gagliardoDiffQuotient 2 (1 / 2) 2 f q‖ₑ ^ 2 =
          ‖f q.2 - f q.1‖ₑ ^ 2 * ENNReal.ofReal ((‖q.2 - q.1‖ ^ 3)⁻¹) := by
        rw [gagliardoDiffQuotient_apply, Nat.cast_ofNat, hexp, hsymm,
          Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hden_pos,
          div_eq_mul_inv, ENNReal.ofReal_mul (abs_nonneg _), mul_pow,
          ← Real.eNorm_eq_ofReal_abs, hsub_enorm,
          ← ENNReal.ofReal_pow (inv_nonneg.mpr hden_pos.le), inv_pow, hden_sq]
      rw [hrhs, ← mul_assoc, mul_comm (ENNReal.ofReal (1 / 3)) (‖f q.2 - f q.1‖ₑ ^ 2),
        mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      have h13 : (3 * ‖q.2 - q.1‖ ^ 3)⁻¹ = 1 / 3 * (‖q.2 - q.1‖ ^ 3)⁻¹ := by ring
      rw [h13, mul_comm]
  calc ∫⁻ x in TauCeti.normalHalfSpace (E := Euclid2) 0, ‖mollifierLiftGrad f x‖ₑ ^ 2
      = ∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ y : Euclid2, ‖mollifierLiftGrad f (WithLp.toLp 2 (t, y))‖ₑ ^ 2 := hprod
    _ ≤ ENNReal.ofReal (M₁ ^ 2) * V *
          (ENNReal.ofReal (1 / 3) * gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f ^ 2) := by
        rw [← hgag, ← hswap]
        exact hstep
    _ = C * gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f ^ 2 := by
        have hC : ENNReal.ofReal (M₁ ^ 2) * V * ENNReal.ofReal (1 / 3) = C := by
          simp only [C]
          rw [mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg M₁)]
          ring_nf
        rw [← mul_assoc, hC]

/-- $L^2((0, 1) \times \mathbb{R}^2)$ bound on `mollifierLift f`. -/
private theorem lintegral_sq_mollifierLift_Ioo_le :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : Euclid2 → ℝ}, MemLp f 2 volume →
      ∫⁻ x in TauCeti.normalHalfSpace (E := Euclid2) 0,
          (if x.fst < 1 then ‖mollifierLift f x‖ₑ ^ 2 else 0) ≤
        C * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := exists_bound_extKernel
  let V : ℝ≥0∞ := volume (ball (0 : Euclid2) 1)
  have hV_lt : V < ⊤ := measure_ball_lt_top
  refine ⟨ENNReal.ofReal (M₀ ^ 2) * V ^ 2,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hV_lt), fun {f} hf => ?_⟩
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hpt : ∀ (t : ℝ), 0 < t → ∀ (y : Euclid2),
      ‖mollifierLift f (WithLp.toLp 2 (t, y))‖ₑ ^ 2 ≤
        ENNReal.ofReal (M₀ ^ 2) * V *
          ∫⁻ z in ball (0 : Euclid2) 1, ‖f (y + t • z)‖ₑ ^ 2 := by
    intro t ht y
    rw [mollifierLift_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    have hmeas_z : AEMeasurable (fun z : Euclid2 => ‖f (y + t • z)‖ₑ) volume :=
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add_smul ht.ne' y)).eNorm
    refine enorm_integral_ball_sq_le hM₀_nonneg hmeas_z (fun z hz => by
      rw [extKernel_eq_zero_of_notMem_ball hz, zero_mul]) (fun z _ => ?_)
    rw [eNorm_mul]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hM₀ z)
  have hy_bound : ∀ t : ℝ, 0 < t →
      ∫⁻ y : Euclid2, ‖mollifierLift f (WithLp.toLp 2 (t, y))‖ₑ ^ 2 ≤
        ENNReal.ofReal (M₀ ^ 2) * V ^ 2 * eLpNorm f 2 volume ^ 2 := by
    intro t ht
    have hmeas_yz : AEMeasurable (fun p : Euclid2 × Euclid2 => ‖f (p.1 + t • p.2)‖ₑ ^ 2)
        (volume.prod (volume.restrict (ball (0 : Euclid2) 1))) :=
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_shear t (ball (0 : Euclid2) 1))).eNorm.pow_const 2
    have hlp2 : ∫⁻ y : Euclid2, ‖f y‖ₑ ^ 2 = eLpNorm f 2 volume ^ 2 :=
      (eLpNorm_two_sq_eq hf.aestronglyMeasurable).symm
    calc ∫⁻ y : Euclid2, ‖mollifierLift f (WithLp.toLp 2 (t, y))‖ₑ ^ 2
        ≤ ∫⁻ y : Euclid2, ENNReal.ofReal (M₀ ^ 2) * V *
            ∫⁻ z in ball (0 : Euclid2) 1, ‖f (y + t • z)‖ₑ ^ 2 :=
          lintegral_mono fun y => hpt t ht y
      _ = ENNReal.ofReal (M₀ ^ 2) * V *
            ∫⁻ y : Euclid2, ∫⁻ z in ball (0 : Euclid2) 1, ‖f (y + t • z)‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt).ne
      _ = ENNReal.ofReal (M₀ ^ 2) * V *
            ∫⁻ z in ball (0 : Euclid2) 1, ∫⁻ y : Euclid2, ‖f (y + t • z)‖ₑ ^ 2 := by
          rw [lintegral_lintegral_swap hmeas_yz]
      _ = ENNReal.ofReal (M₀ ^ 2) * V *
            ∫⁻ _ in ball (0 : Euclid2) 1, eLpNorm f 2 volume ^ 2 := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_ball fun z _ => ?_
          rw [lintegral_add_right_eq_self (fun y : Euclid2 => ‖f y‖ₑ ^ 2) (t • z), hlp2]
      _ = ENNReal.ofReal (M₀ ^ 2) * V ^ 2 * eLpNorm f 2 volume ^ 2 := by
          rw [setLIntegral_const]
          dsimp only [V]
          ring
  have hmeas_g : AEMeasurable (fun p : ℝ × Euclid2 =>
      if p.1 < 1 then ‖mollifierLift f (WithLp.toLp 2 p)‖ₑ ^ 2 else 0)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hcont : ContinuousOn (fun p : ℝ × Euclid2 =>
        ‖mollifierLift f (WithLp.toLp 2 p)‖ₑ ^ 2)
        (Ioi (0 : ℝ) ×ˢ (univ : Set Euclid2)) := by
      have hcomp : ContinuousOn (fun p : ℝ × Euclid2 => mollifierLift f (WithLp.toLp 2 p))
          (Ioi (0 : ℝ) ×ˢ (univ : Set Euclid2)) :=
        (contDiffOn_mollifierLift hfloc).continuousOn.comp
          (WithLp.homeomorphProd 2 ℝ Euclid2).symm.continuous.continuousOn
          (fun p hp => (TauCeti.mem_normalHalfSpace 0 _).mpr (mem_Ioi.mp (mem_prod.mp hp).1))
      exact continuous_ennreal_sq.comp_continuousOn hcomp.eNorm
    have h1 : AEMeasurable (fun p : ℝ × Euclid2 =>
        ‖mollifierLift f (WithLp.toLp 2 p)‖ₑ ^ 2)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hmeas_on := hcont.aemeasurable (μ := volume) (measurableSet_Ioi.prod MeasurableSet.univ)
      rwa [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hmeas_on
    have hset : MeasurableSet {p : ℝ × Euclid2 | p.1 < 1} :=
      measurableSet_lt measurable_fst measurable_const
    have hind : (fun p : ℝ × Euclid2 =>
        if p.1 < 1 then ‖mollifierLift f (WithLp.toLp 2 p)‖ₑ ^ 2 else 0) =
        {p : ℝ × Euclid2 | p.1 < 1}.indicator
          (fun p => ‖mollifierLift f (WithLp.toLp 2 p)‖ₑ ^ 2) := by
      ext p; simp [Set.indicator]
    rw [hind]
    exact h1.indicator hset
  rw [setLIntegral_normalHalfSpace_eq
    (G := fun x => if x.fst < 1 then ‖mollifierLift f x‖ₑ ^ 2 else 0) hmeas_g]
  calc ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : Euclid2,
        (if t < 1 then ‖mollifierLift f (WithLp.toLp 2 (t, y))‖ₑ ^ 2 else 0)
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          if t < 1 then ENNReal.ofReal (M₀ ^ 2) * V ^ 2 * eLpNorm f 2 volume ^ 2 else 0 := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        by_cases ht1 : t < 1
        · simp only [ht1, ↓reduceIte]
          exact hy_bound t ht
        · simp [ht1]
    _ = ∫⁻ _ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (M₀ ^ 2) * V ^ 2 * eLpNorm f 2 volume ^ 2 := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t => ?_
        by_cases ht0 : 0 < t
        · by_cases ht1 : t < 1
          · simp [indicator_of_mem (mem_Ioi.mpr ht0),
              indicator_of_mem (mem_Ioo.mpr ⟨ht0, ht1⟩), ht1]
          · simp [indicator_of_mem (mem_Ioi.mpr ht0), ht1]
        · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
            indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from fun h => ht0 h.1)]
    _ = ENNReal.ofReal (M₀ ^ 2) * V ^ 2 * eLpNorm f 2 volume ^ 2 := by
        rw [setLIntegral_const, Real.volume_Ioo]
        simp

/-! ### Translation continuity in $L^2$ and slice trace convergence -/

private theorem tendsto_translate_halfSpace_lp {V : Type*} [NormedAddCommGroup V]
    {h : ℕ → HalfSpaceAmbient} (hh : Tendsto h atTop (𝓝 0))
    (hmaps : ∀ n, MapsTo (· + h n) (TauCeti.normalHalfSpace (E := Euclid2) 0)
      (TauCeti.normalHalfSpace (E := Euclid2) 0))
    (F : Lp V 2 (volume.restrict (TauCeti.normalHalfSpace (E := Euclid2) 0 : Set HalfSpaceAmbient)))
    (G : ℕ → Lp V 2 (volume.restrict
      (TauCeti.normalHalfSpace (E := Euclid2) 0 : Set HalfSpaceAmbient)))
    (hG : ∀ n, G n =ᵐ[volume.restrict (TauCeti.normalHalfSpace (E := Euclid2) 0)]
      fun x => F (x + h n)) :
    Tendsto G atTop (𝓝 F) := by
  let H : Set HalfSpaceAmbient := TauCeti.normalHalfSpace (E := Euclid2) 0
  have hH : MeasurableSet H := (TauCeti.normalHalfSpace (E := Euclid2) 0).isOpen.measurableSet
  let Fext : HalfSpaceAmbient → V := H.indicator F
  have hFext : MemLp Fext 2 volume :=
    (memLp_indicator_iff_restrict hH.nullMeasurableSet).2 (Lp.memLp F)
  have htend_eLp : Tendsto (fun n => eLpNorm (fun x => Fext (x + h n) - Fext x) 2 volume)
      atTop (𝓝 0) :=
    (hFext.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top).comp hh
  have htend_real : Tendsto (fun n => (eLpNorm (fun x => Fext (x + h n) - Fext x) 2 volume).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_eLp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) htend_real
  have hle : eLpNorm (fun x => (G n - F) x) 2 (volume.restrict H) ≤
      eLpNorm (fun x => Fext (x + h n) - Fext x) 2 volume := by
    have hae : (fun x => (G n - F) x) =ᵐ[volume.restrict H]
        fun x => Fext (x + h n) - Fext x := by
      filter_upwards [Lp.coeFn_sub (G n) F, hG n, ae_restrict_mem hH] with x hsub hg hx
      dsimp only [Fext]
      rw [hsub, Pi.sub_apply, hg, indicator_of_mem (hmaps n hx), indicator_of_mem hx]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hne : eLpNorm (fun x => Fext (x + h n) - Fext x) 2 volume ≠ ⊤ :=
    ((eLpNorm_comp_add_sub_le_two_mul hFext.aestronglyMeasurable one_le_two (h n)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hFext.eLpNorm_lt_top)).ne
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono hne hle

/-- Continuity of $z \mapsto \|f(\cdot + c z) - f\|_{L^2(\mathbb{R}^2)}$ for $f \in L^2$. -/
private theorem continuous_eLpNorm_comp_add_smul_sub {f : Euclid2 → ℝ} (hf : MemLp f 2 volume)
    (c : ℝ) :
    Continuous (fun z : Euclid2 =>
      eLpNorm (fun y : Euclid2 => f (y + c • z) - f y) 2 volume) := by
  let g : Euclid2 → ℝ≥0∞ :=
    fun z => eLpNorm (fun y : Euclid2 => f (y + c • z) - f y) 2 volume
  have hg_ne_top : ∀ z, g z ≠ ⊤ := fun z =>
    ((eLpNorm_comp_add_sub_le_two_mul hf.aestronglyMeasurable one_le_two (c • z)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLpNorm_lt_top)).ne
  have hdiff_eq : ∀ z₀ z : Euclid2,
      eLpNorm (fun y : Euclid2 => f (y + c • z) - f (y + c • z₀)) 2 volume =
        eLpNorm (fun y : Euclid2 => f (y + c • (z - z₀)) - f y) 2 volume := by
    intro z₀ z
    have hmeas : AEStronglyMeasurable (fun y : Euclid2 => f (y + c • (z - z₀)) - f y) volume :=
      (hf.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_add_right volume (c • (z - z₀)))).sub hf.aestronglyMeasurable
    have hcomp := eLpNorm_comp_measurePreserving (p := 2) hmeas
      (measurePreserving_add_right volume (c • z₀))
    refine (eLpNorm_congr_ae (Eventually.of_forall fun y => ?_)).trans hcomp
    simp only [Function.comp_apply, smul_sub]
    congr 2
    abel
  have hreal_cont : Continuous (fun z : Euclid2 => (g z).toReal) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    let δ : Euclid2 → ℝ≥0∞ :=
      fun z => eLpNorm (fun y : Euclid2 => f (y + c • (z - z₀)) - f y) 2 volume
    have hδ_ne : ∀ z, δ z ≠ ⊤ := fun z =>
      ((eLpNorm_comp_add_sub_le_two_mul hf.aestronglyMeasurable one_le_two
          (c • (z - z₀))).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLpNorm_lt_top)).ne
    have hδ_tend : Tendsto (fun z => (δ z).toReal) (𝓝 z₀) (𝓝 0) := by
      have harg :
          Tendsto (fun z : Euclid2 => c • (z - z₀)) (𝓝 z₀) (𝓝 (0 : Euclid2)) := by
        simpa [Function.comp_def, sub_self] using
          ((continuous_const_smul c).comp
            (continuous_id.sub (continuous_const (y := z₀)))).tendsto z₀
      have h1 := (hf.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top).comp harg
      simpa [Function.comp_def, δ] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) hδ_tend
    rw [Real.norm_eq_abs, abs_le]
    have hle1 : g z ≤ g z₀ + δ z := by
      have hsplit : (fun y : Euclid2 => f (y + c • z) - f y) =
          (fun y => f (y + c • z₀) - f y) +
            (fun y => f (y + c • z) - f (y + c • z₀)) := by
        ext y; simp [Pi.add_apply]
      calc g z ≤ g z₀ + eLpNorm (fun y => f (y + c • z) - f (y + c • z₀)) 2 volume := by
            rw [show g z = eLpNorm _ 2 volume from rfl, hsplit]
            exact eLpNorm_add_le one_le_two
        _ = g z₀ + δ z := by rw [hdiff_eq z₀ z]
    have hle2 : g z₀ ≤ g z + δ z := by
      have hsplit : (fun y : Euclid2 => f (y + c • z₀) - f y) =
          (fun y => f (y + c • z) - f y) +
            (fun y => -(f (y + c • z) - f (y + c • z₀))) := by
        ext y; simp [Pi.add_apply]
      calc g z₀ ≤ g z +
            eLpNorm (-(fun y => f (y + c • z) - f (y + c • z₀))) 2 volume := by
            rw [show g z₀ = eLpNorm _ 2 volume from rfl, hsplit]
            exact eLpNorm_add_le one_le_two
        _ = g z + δ z := by rw [eLpNorm_neg, hdiff_eq z₀ z]
    have hr1 : (g z).toReal ≤ (g z₀).toReal + (δ z).toReal := by
      rw [← ENNReal.toReal_add (hg_ne_top z₀) (hδ_ne z)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_ne_top z₀, hδ_ne z⟩) hle1
    have hr2 : (g z₀).toReal ≤ (g z).toReal + (δ z).toReal := by
      rw [← ENNReal.toReal_add (hg_ne_top z) (hδ_ne z)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_ne_top z, hδ_ne z⟩) hle2
    constructor <;> linarith
  have hofReal : (fun z => ENNReal.ofReal (g z).toReal) = g := by
    ext z
    exact ENNReal.ofReal_toReal (hg_ne_top z)
  change Continuous g
  rw [← hofReal]
  exact ENNReal.continuous_ofReal.comp hreal_cont

/-- As $\varepsilon_n \to 0^+$, the mollifications $y \mapsto v(\varepsilon_n, y)$ converge to $f$
in $L^2(\mathbb{R}^2)$. -/
private theorem tendsto_mollifierLift_slice {f : Euclid2 → ℝ} (hf : MemLp f 2 volume)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun y : Euclid2 =>
        mollifierLift f (WithLp.toLp 2 (ε n, y)) - f y) 2 volume) atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := exists_bound_extKernel
  let V : ℝ≥0∞ := volume (ball (0 : Euclid2) 1)
  have hV_lt : V < ⊤ := measure_ball_lt_top
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hsq_le : ∀ n,
      eLpNorm (fun y : Euclid2 => mollifierLift f (WithLp.toLp 2 (ε n, y)) - f y) 2 volume ^ 2 ≤
        ENNReal.ofReal (M₀ ^ 2) * V *
          ∫⁻ z in ball (0 : Euclid2) 1,
            eLpNorm (fun y : Euclid2 => f (y + ε n • z) - f y) 2 volume ^ 2 := by
    intro n
    have hcont_slice : Continuous (fun y : Euclid2 => mollifierLift f (WithLp.toLp 2 (ε n, y))) :=
      (contDiffOn_mollifierLift hfloc).continuousOn.comp_continuous
        ((WithLp.homeomorphProd 2 ℝ Euclid2).symm.continuous.comp
          (continuous_const.prodMk continuous_id))
        (fun y => by simpa [TauCeti.mem_normalHalfSpace] using hεpos n)
    have hmeas_lhs : AEStronglyMeasurable (fun y : Euclid2 =>
        mollifierLift f (WithLp.toLp 2 (ε n, y)) - f y) volume :=
      hcont_slice.aestronglyMeasurable.sub hf.aestronglyMeasurable
    rw [eLpNorm_two_sq_eq hmeas_lhs]
    have hpt : ∀ y : Euclid2,
        ‖mollifierLift f (WithLp.toLp 2 (ε n, y)) - f y‖ₑ ^ 2 ≤
          ENNReal.ofReal (M₀ ^ 2) * V *
            ∫⁻ z in ball (0 : Euclid2) 1, ‖f (y + ε n • z) - f y‖ₑ ^ 2 := by
      intro y
      rw [mollifierLift_sub_eq_diff hfloc (hεpos n) y]
      have hmeas_z : AEMeasurable (fun z : Euclid2 => ‖f (y + ε n • z) - f y‖ₑ) volume :=
        ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_add_smul (hεpos n).ne' y)).sub aestronglyMeasurable_const).eNorm
      refine enorm_integral_ball_sq_le hM₀_nonneg hmeas_z (fun z hz => by
        rw [extKernel_eq_zero_of_notMem_ball hz, zero_mul]) (fun z _ => ?_)
      rw [eNorm_mul]
      gcongr
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hM₀ z)
    have hmeas_yz : AEMeasurable
        (fun p : Euclid2 × Euclid2 => ‖f (p.1 + ε n • p.2) - f p.1‖ₑ ^ 2)
        (volume.prod (volume.restrict (ball (0 : Euclid2) 1))) :=
      (((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_shear (ε n) (ball (0 : Euclid2) 1))).sub
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).eNorm).pow_const 2
    calc ∫⁻ y : Euclid2, ‖mollifierLift f (WithLp.toLp 2 (ε n, y)) - f y‖ₑ ^ 2
        ≤ ∫⁻ y : Euclid2, ENNReal.ofReal (M₀ ^ 2) * V *
            ∫⁻ z in ball (0 : Euclid2) 1, ‖f (y + ε n • z) - f y‖ₑ ^ 2 :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (M₀ ^ 2) * V *
            ∫⁻ y : Euclid2,
              ∫⁻ z in ball (0 : Euclid2) 1, ‖f (y + ε n • z) - f y‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt).ne
      _ = ENNReal.ofReal (M₀ ^ 2) * V *
            ∫⁻ z in ball (0 : Euclid2) 1,
              ∫⁻ y : Euclid2, ‖f (y + ε n • z) - f y‖ₑ ^ 2 := by
          rw [lintegral_lintegral_swap hmeas_yz]
      _ = ENNReal.ofReal (M₀ ^ 2) * V *
            ∫⁻ z in ball (0 : Euclid2) 1,
              eLpNorm (fun y : Euclid2 => f (y + ε n • z) - f y) 2 volume ^ 2 := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_ball fun z _ => ?_
          have hmeas_sub :
              AEStronglyMeasurable (fun y : Euclid2 => f (y + ε n • z) - f y) volume :=
            (hf.aestronglyMeasurable.comp_measurePreserving
              (measurePreserving_add_right volume (ε n • z))).sub hf.aestronglyMeasurable
          exact (eLpNorm_two_sq_eq hmeas_sub).symm
  let F : ℕ → Euclid2 → ℝ≥0∞ :=
    fun n z => eLpNorm (fun y : Euclid2 => f (y + ε n • z) - f y) 2 volume ^ 2
  have hF_meas : ∀ n, Measurable (F n) := fun n =>
    (continuous_ennreal_sq.comp (continuous_eLpNorm_comp_add_smul_sub hf (ε n))).measurable
  let bound : Euclid2 → ℝ≥0∞ := fun _ => (2 * eLpNorm f 2 volume) ^ 2
  have hbound_le :
      ∀ n, ∀ᵐ z ∂(volume.restrict (ball (0 : Euclid2) 1)), F n z ≤ bound z := fun n =>
    Eventually.of_forall fun z => pow_le_pow_left'
      (eLpNorm_comp_add_sub_le_two_mul hf.aestronglyMeasurable one_le_two (ε n • z)) 2
  have hbound_ne : ∫⁻ z in ball (0 : Euclid2) 1, bound z ≠ ⊤ := by
    rw [setLIntegral_const]
    have hlt : (2 * eLpNorm f 2 volume) ^ 2 < ⊤ :=
      ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLpNorm_lt_top)
    exact (ENNReal.mul_lt_top hlt hV_lt).ne
  have hF_lim : ∀ᵐ z ∂(volume.restrict (ball (0 : Euclid2) 1)),
      Tendsto (fun n => F n z) atTop (𝓝 0) := by
    refine Eventually.of_forall fun z => ?_
    have hsmul : Tendsto (fun n => ε n • z) atTop (𝓝 (0 : Euclid2)) := by
      simpa using hε0.smul_const z
    have h1 := (hf.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top).comp hsmul
    simpa [F, Function.comp_def] using (continuous_ennreal_sq.tendsto 0).comp h1
  have hdom := tendsto_lintegral_of_dominated_convergence bound hF_meas hbound_le hbound_ne hF_lim
  simp only [lintegral_zero] at hdom
  have hrhs_tend : Tendsto (fun n => ENNReal.ofReal (M₀ ^ 2) * V *
      ∫⁻ z in ball (0 : Euclid2) 1, F n z) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hdom
      (Or.inr (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt).ne))
  have hsq_tend : Tendsto (fun n =>
      eLpNorm (fun y : Euclid2 => mollifierLift f (WithLp.toLp 2 (ε n, y)) - f y) 2 volume ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
      (fun _ => bot_le) hsq_le
  have hsqrt : Continuous (fun a : ℝ≥0∞ => a ^ (1 / (2 : ℝ))) :=
    ENNReal.continuous_rpow_const
  have hconv := (hsqrt.tendsto 0).comp hsq_tend
  simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hconv
  refine hconv.congr fun n => ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-! ### Assembling the $W^{1,2}$ lifting and identifying its boundary trace -/

private theorem eLpNorm_halfSpaceLift_le {C₀ : ℝ≥0∞}
    (hC₀ : ∀ {f : Euclid2 → ℝ}, MemLp f 2 volume →
      ∫⁻ x in TauCeti.normalHalfSpace (E := Euclid2) 0,
          (if x.fst < 1 then ‖mollifierLift f x‖ₑ ^ 2 else 0) ≤
        C₀ * eLpNorm f 2 volume ^ 2)
    {f : Euclid2 → ℝ} (hf : MemLp f 2 volume) :
    eLpNorm (halfSpaceLift f) 2
        (volume.restrict (TauCeti.normalHalfSpace (E := Euclid2) 0 : Set HalfSpaceAmbient)) ≤
      C₀ ^ (1 / (2 : ℝ)) * eLpNorm f 2 volume := by
  let H : Set HalfSpaceAmbient := TauCeti.normalHalfSpace (E := Euclid2) 0
  have hH_meas : MeasurableSet H := (TauCeti.normalHalfSpace (E := Euclid2) 0).isOpen.measurableSet
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have h1 : ∫⁻ x in H, ‖halfSpaceLift f x‖ₑ ^ 2 ≤ C₀ * eLpNorm f 2 volume ^ 2 := by
    refine (setLIntegral_mono' hH_meas fun x _ => ?_).trans (hC₀ hf)
    rw [halfSpaceLift_apply]
    by_cases hx1 : x.fst < 1
    · simp only [hx1, ↓reduceIte, eNorm_mul]
      have hcut1 : ‖extCutoff x.fst‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal (extCutoff_nonneg x.fst)]
        exact ENNReal.ofReal_le_one.mpr (extCutoff_le_one x.fst)
      calc (‖extCutoff x.fst‖ₑ * ‖mollifierLift f x‖ₑ) ^ 2
          ≤ (1 * ‖mollifierLift f x‖ₑ) ^ 2 := pow_le_pow_left' (by gcongr) 2
        _ = ‖mollifierLift f x‖ₑ ^ 2 := by simp
    · rw [extCutoff_eq_zero_of_one_le (le_of_not_gt hx1)]
      simp [hx1]
  have hmeas : AEStronglyMeasurable (halfSpaceLift f) (volume.restrict H) :=
    (contDiffOn_halfSpaceLift hfloc).continuousOn.aestronglyMeasurable hH_meas
  refine (eLpNorm_two_le_of_lintegral_sq_le hmeas h1).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem eLpNorm_gradient_halfSpaceLift_le {C₀ C₁ : ℝ≥0∞} {Mχ : ℝ}
    (hMχ_nonneg : 0 ≤ Mχ) (hMχ : ∀ t, |deriv extCutoff t| ≤ Mχ)
    (hC₀ : ∀ {f : Euclid2 → ℝ}, MemLp f 2 volume →
      ∫⁻ x in TauCeti.normalHalfSpace (E := Euclid2) 0,
          (if x.fst < 1 then ‖mollifierLift f x‖ₑ ^ 2 else 0) ≤
        C₀ * eLpNorm f 2 volume ^ 2)
    (hC₁ : ∀ {f : Euclid2 → ℝ}, MemLp f 2 volume →
      ∫⁻ x in TauCeti.normalHalfSpace (E := Euclid2) 0, ‖mollifierLiftGrad f x‖ₑ ^ 2 ≤
        C₁ * gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f ^ 2)
    {f : Euclid2 → ℝ} (hf : MemLp f 2 volume) :
    eLpNorm (∇ (halfSpaceLift f)) 2
        (volume.restrict (TauCeti.normalHalfSpace (E := Euclid2) 0 : Set HalfSpaceAmbient)) ≤
      ENNReal.ofReal Mχ * C₀ ^ (1 / (2 : ℝ)) * eLpNorm f 2 volume +
        C₁ ^ (1 / (2 : ℝ)) * gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f := by
  let H : Set HalfSpaceAmbient := TauCeti.normalHalfSpace (E := Euclid2) 0
  have hH_meas : MeasurableSet H := (TauCeti.normalHalfSpace (E := Euclid2) 0).isOpen.measurableSet
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hpow2 : ∀ a : ℝ≥0∞, (a ^ 2) ^ (1 / (2 : ℝ)) = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  let G₁ : HalfSpaceAmbient → HalfSpaceAmbient :=
    fun x => WithLp.toLp 2 (deriv extCutoff x.fst * mollifierLift f x, (0 : Euclid2))
  let G₂ : HalfSpaceAmbient → HalfSpaceAmbient :=
    fun x => extCutoff x.fst • mollifierLiftGrad f x
  have hG₁_eLp : eLpNorm G₁ 2 (volume.restrict H) ≤
      ENNReal.ofReal Mχ * C₀ ^ (1 / (2 : ℝ)) * eLpNorm f 2 volume := by
    have h1 : ∫⁻ x in H, ‖G₁ x‖ₑ ^ 2 ≤
        ENNReal.ofReal (Mχ ^ 2) * (C₀ * eLpNorm f 2 volume ^ 2) := by
      calc ∫⁻ x in H, ‖G₁ x‖ₑ ^ 2
          ≤ ∫⁻ x in H, ENNReal.ofReal (Mχ ^ 2) *
              (if x.fst < 1 then ‖mollifierLift f x‖ₑ ^ 2 else 0) := by
            refine setLIntegral_mono' hH_meas fun x _ => ?_
            have hnorm : ‖G₁ x‖ = |deriv extCutoff x.fst * mollifierLift f x| := by
              have hsq : ‖G₁ x‖ ^ 2 = |deriv extCutoff x.fst * mollifierLift f x| ^ 2 := by
                simp [G₁]
              nlinarith [norm_nonneg (G₁ x),
                abs_nonneg (deriv extCutoff x.fst * mollifierLift f x)]
            by_cases hx1 : x.fst < 1
            · simp only [hx1, ↓reduceIte]
              rw [← ofReal_norm, hnorm, abs_mul,
                ENNReal.ofReal_mul (abs_nonneg _), mul_pow,
                ← ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
              gcongr
              exact hMχ x.fst
            · simp only [hx1, ↓reduceIte, mul_zero]
              have hzero : deriv extCutoff x.fst = 0 :=
                deriv_extCutoff_eq_zero_of_one_le (le_of_not_gt hx1)
              simp [G₁, hzero]
        _ = ENNReal.ofReal (Mχ ^ 2) *
              ∫⁻ x in H, (if x.fst < 1 then ‖mollifierLift f x‖ₑ ^ 2 else 0) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Mχ ^ 2) * (C₀ * eLpNorm f 2 volume ^ 2) := by
            gcongr
            exact hC₀ hf
    have hcont₁ : ContinuousOn G₁ H := by
      have hderiv_cont : Continuous (deriv extCutoff) :=
        contDiff_extCutoff.continuous_deriv (by simp)
      have hmul : ContinuousOn (fun x : HalfSpaceAmbient =>
          deriv extCutoff x.fst * mollifierLift f x) H :=
        (hderiv_cont.comp (WithLp.fstL 2 ℝ ℝ Euclid2).continuous).continuousOn.mul
          (contDiffOn_mollifierLift hfloc).continuousOn
      exact (WithLp.homeomorphProd 2 ℝ Euclid2).symm.continuous.comp_continuousOn
        (hmul.prodMk continuousOn_const)
    have hmeas₁ : AEStronglyMeasurable G₁ (volume.restrict H) :=
      hcont₁.aestronglyMeasurable hH_meas
    refine (eLpNorm_two_le_of_lintegral_sq_le hmeas₁ h1).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_pow hMχ_nonneg, hpow2, hpow2, mul_assoc]
  have hG₂_eLp : eLpNorm G₂ 2 (volume.restrict H) ≤
      C₁ ^ (1 / (2 : ℝ)) * gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f := by
    have h1 : ∫⁻ x in H, ‖G₂ x‖ₑ ^ 2 ≤
        C₁ * gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f ^ 2 := by
      refine (setLIntegral_mono' hH_meas fun x _ => ?_).trans (hC₁ hf)
      simp only [G₂, eNorm_smul]
      have hcut1 : ‖extCutoff x.fst‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal (extCutoff_nonneg x.fst)]
        exact ENNReal.ofReal_le_one.mpr (extCutoff_le_one x.fst)
      calc (‖extCutoff x.fst‖ₑ * ‖mollifierLiftGrad f x‖ₑ) ^ 2
          ≤ (1 * ‖mollifierLiftGrad f x‖ₑ) ^ 2 := pow_le_pow_left' (by gcongr) 2
        _ = ‖mollifierLiftGrad f x‖ₑ ^ 2 := by simp
    have hcont₂ : ContinuousOn G₂ H :=
      (contDiff_extCutoff.continuous.comp
        (WithLp.fstL 2 ℝ ℝ Euclid2).continuous).continuousOn.smul
        (continuousOn_mollifierLiftGrad hfloc)
    have hmeas₂ : AEStronglyMeasurable G₂ (volume.restrict H) :=
      hcont₂.aestronglyMeasurable hH_meas
    refine (eLpNorm_two_le_of_lintegral_sq_le hmeas₂ h1).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpow2]
  have hgrad_ae : ∇ (halfSpaceLift f) =ᵐ[volume.restrict H] G₁ + G₂ := by
    filter_upwards [ae_restrict_mem hH_meas] with x hx
    exact gradient_halfSpaceLift_eq hfloc ((TauCeti.mem_normalHalfSpace 0 x).mp hx)
  rw [eLpNorm_congr_ae hgrad_ae]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add hG₁_eLp hG₂_eLp)

/-- Existence and norm bound for the $W^{1,2}(\mathbb{R}^3_+)$ element representing
`halfSpaceLift f`. -/
private theorem exists_halfSpaceLift_w1p :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Euclid2 → ℝ), MemLp f 2 volume →
        gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f < ⊤ →
        ∃ U : TauCeti.W1p (volume : Measure HalfSpaceAmbient)
            (TauCeti.normalHalfSpace 0) 2,
          (TauCeti.W1p.value U =ᵐ[volume.restrict
              (TauCeti.normalHalfSpace (E := Euclid2) 0 : Set HalfSpaceAmbient)]
            halfSpaceLift f) ∧
          ‖U‖ ≤ C * (eLpNorm f 2 volume +
            gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f).toReal := by
  obtain ⟨C₀, hC₀_lt, hC₀⟩ := lintegral_sq_mollifierLift_Ioo_le
  obtain ⟨C₁, hC₁_lt, hC₁⟩ := lintegral_sq_mollifierLiftGrad_le
  obtain ⟨Mχ, hMχ_nonneg, hMχ⟩ := exists_bound_deriv_extCutoff
  let c₀ : ℝ := Real.sqrt C₀.toReal
  let c₁ : ℝ := Real.sqrt C₁.toReal
  let C : ℝ := (1 + Mχ) * c₀ + c₁
  refine ⟨C, by positivity, fun f hf hgag => ?_⟩
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  let H : Set HalfSpaceAmbient := TauCeti.normalHalfSpace (E := Euclid2) 0
  have hu_eLp := eLpNorm_halfSpaceLift_le hC₀ hf
  have hgrad_eLp := eLpNorm_gradient_halfSpaceLift_le hMχ_nonneg hMχ hC₀ hC₁ hf
  have hC₀_half : C₀ ^ (1 / (2 : ℝ)) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC₀_lt.ne
  have hC₁_half : C₁ ^ (1 / (2 : ℝ)) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC₁_lt.ne
  have hu_memLp : MemLp (halfSpaceLift f) 2 (volume.restrict H) :=
    memLp_iff.mpr (hu_eLp.trans_lt (ENNReal.mul_lt_top hC₀_half hf.eLpNorm_lt_top))
  have hgrad_memLp : MemLp (∇ (halfSpaceLift f)) 2 (volume.restrict H) :=
    memLp_iff.mpr (hgrad_eLp.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC₀_half) hf.eLpNorm_lt_top,
      ENNReal.mul_lt_top hC₁_half hgag⟩))
  obtain ⟨U, hU_val, hU_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn (p := 2)
    (contDiffOn_halfSpaceLift hfloc) hu_memLp hgrad_memLp
  have hC₀_sqrt : (C₀ ^ (1 / (2 : ℝ))).toReal = c₀ := by
    dsimp only [c₀]
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  have hC₁_sqrt : (C₁ ^ (1 / (2 : ℝ))).toReal = c₁ := by
    dsimp only [c₁]
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  have hU_val_norm : ‖TauCeti.W1p.value U‖ ≤ c₀ * (eLpNorm f 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hU_val]
    have hne : C₀ ^ (1 / (2 : ℝ)) * eLpNorm f 2 volume ≠ ⊤ :=
      (ENNReal.mul_lt_top hC₀_half hf.eLpNorm_lt_top).ne
    calc (eLpNorm (halfSpaceLift f) 2 (volume.restrict H)).toReal
        ≤ (C₀ ^ (1 / (2 : ℝ)) * eLpNorm f 2 volume).toReal := ENNReal.toReal_mono hne hu_eLp
      _ = c₀ * (eLpNorm f 2 volume).toReal := by rw [ENNReal.toReal_mul, hC₀_sqrt]
  have hU_grad_norm : ‖TauCeti.W1p.gradient U‖ ≤
      Mχ * c₀ * (eLpNorm f 2 volume).toReal +
        c₁ * (gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hU_grad]
    have hne1 : ENNReal.ofReal Mχ * C₀ ^ (1 / (2 : ℝ)) * eLpNorm f 2 volume ≠ ⊤ :=
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC₀_half) hf.eLpNorm_lt_top).ne
    have hne2 : C₁ ^ (1 / (2 : ℝ)) * gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f ≠ ⊤ :=
      (ENNReal.mul_lt_top hC₁_half hgag).ne
    calc (eLpNorm (∇ (halfSpaceLift f)) 2 (volume.restrict H)).toReal
        ≤ (ENNReal.ofReal Mχ * C₀ ^ (1 / (2 : ℝ)) * eLpNorm f 2 volume +
            C₁ ^ (1 / (2 : ℝ)) * gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hgrad_eLp
      _ = Mχ * c₀ * (eLpNorm f 2 volume).toReal +
            c₁ * (gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f).toReal := by
          rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hMχ_nonneg, hC₀_sqrt, hC₁_sqrt]
  refine ⟨U, hU_val, ?_⟩
  rw [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hgag.ne]
  have hjet : ‖U‖ ≤ ‖TauCeti.W1p.value U‖ + ‖TauCeti.W1p.gradient U‖ :=
    TauCeti.W1p.norm_le_norm_value_add_norm_gradient U
  have hc0 : 0 ≤ (1 + Mχ) * c₀ := by positivity
  have hc1 : 0 ≤ c₁ := Real.sqrt_nonneg _
  have ha : 0 ≤ (eLpNorm f 2 volume).toReal := ENNReal.toReal_nonneg
  have hb : 0 ≤ (gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f).toReal := ENNReal.toReal_nonneg
  calc ‖U‖ ≤ ‖TauCeti.W1p.value U‖ + ‖TauCeti.W1p.gradient U‖ := hjet
    _ ≤ c₀ * (eLpNorm f 2 volume).toReal +
          (Mχ * c₀ * (eLpNorm f 2 volume).toReal +
            c₁ * (gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f).toReal) :=
        add_le_add hU_val_norm hU_grad_norm
    _ = ((1 + Mχ) * c₀) * (eLpNorm f 2 volume).toReal +
          c₁ * (gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f).toReal := by ring
    _ ≤ C * ((eLpNorm f 2 volume).toReal +
          (gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f).toReal) := by
        dsimp only [C]
        nlinarith

/-- Identification of `halfSpaceTrace` for any $W^{1,2}(\mathbb{R}^3_+)$ element agreeing a.e.
with `halfSpaceLift f`. -/
private theorem halfSpaceTrace_halfSpaceLift_ae {f : Euclid2 → ℝ} (hf : MemLp f 2 volume)
    (U : TauCeti.W1p (volume : Measure HalfSpaceAmbient) (TauCeti.normalHalfSpace 0) 2)
    (hU_val : TauCeti.W1p.value U =ᵐ[volume.restrict
        (TauCeti.normalHalfSpace (E := Euclid2) 0 : Set HalfSpaceAmbient)]
      halfSpaceLift f) :
    TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 U =ᵐ[volume] f := by
  have hfloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  let H : Set HalfSpaceAmbient := TauCeti.normalHalfSpace (E := Euclid2) 0
  have hH_meas : MeasurableSet H := (TauCeti.normalHalfSpace (E := Euclid2) 0).isOpen.measurableSet
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n ≤ 1 / 2 := fun n => by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 2)).congr fun n => ?_
    simp only [Function.comp_apply, ε, Nat.cast_add, Nat.cast_ofNat]
    ring
  let hvec : ℕ → HalfSpaceAmbient := fun n => WithLp.toLp 2 (ε n, (0 : Euclid2))
  have hh0 : Tendsto hvec atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (ε n, (0 : Euclid2))) atTop (𝓝 (0, (0 : Euclid2))) :=
      hε0.prodMk_nhds tendsto_const_nhds
    have h0 : (WithLp.homeomorphProd 2 ℝ Euclid2).symm (0, (0 : Euclid2)) = 0 := rfl
    rw [← h0]
    exact ((WithLp.homeomorphProd 2 ℝ Euclid2).symm.continuous.tendsto _).comp h1
  have hmaps : ∀ n, MapsTo (· + hvec n) (TauCeti.normalHalfSpace (E := Euclid2) 0)
      (TauCeti.normalHalfSpace (E := Euclid2) 0) := fun n x hx => by
    have hx' : 0 < x.fst := (TauCeti.mem_normalHalfSpace 0 x).mp hx
    rw [SetLike.mem_coe, TauCeti.mem_normalHalfSpace]
    change 0 < x.fst + ε n
    linarith [hεpos n]
  let Un : ℕ → TauCeti.W1p (volume : Measure HalfSpaceAmbient)
      (TauCeti.normalHalfSpace 0) 2 := fun n => TauCeti.W1p.translate (hmaps n) U
  have hUn_tend : Tendsto Un atTop (𝓝 U) := by
    have hval_tend := tendsto_translate_halfSpace_lp hh0 hmaps (TauCeti.W1p.value U)
      (fun n => TauCeti.W1p.value (Un n)) (fun n => TauCeti.W1p.value_translate_ae (hmaps n) U)
    have hgrad_tend := tendsto_translate_halfSpace_lp hh0 hmaps (TauCeti.W1p.gradient U)
      (fun n => TauCeti.W1p.gradient (Un n))
      (fun n => TauCeti.W1p.gradient_translate_ae (hmaps n) U)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum_tend : Tendsto (fun n => ‖TauCeti.W1p.value (Un n) - TauCeti.W1p.value U‖ +
        ‖TauCeti.W1p.gradient (Un n) - TauCeti.W1p.gradient U‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hval_tend).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hgrad_tend)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum_tend
    simpa only [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply, map_sub] using
      TauCeti.W1p.norm_le_norm_value_add_norm_gradient (Un n - U)
  have htr_tend1 : Tendsto (fun n => TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Un n))
      atTop (𝓝 (TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 U)) :=
    ((TauCeti.W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0).continuous.tendsto U).comp
      hUn_tend
  have htr_slice : ∀ n, TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Un n) =ᵐ[volume]
      fun y : Euclid2 => mollifierLift f (WithLp.toLp 2 (ε n, y)) := fun n => by
    have hcont_n : ContinuousOn (fun x : HalfSpaceAmbient => halfSpaceLift f (x + hvec n))
        {x : HalfSpaceAmbient | (0 : ℝ) ≤ x.fst} := by
      refine (contDiffOn_halfSpaceLift hfloc).continuousOn.comp
        (continuous_id.add continuous_const).continuousOn fun x hx => ?_
      have hx' : 0 ≤ x.fst := hx
      rw [SetLike.mem_coe, TauCeti.mem_normalHalfSpace]
      change 0 < x.fst + ε n
      linarith [hεpos n]
    have hval_n : TauCeti.W1p.value (Un n) =ᵐ[volume.restrict H]
        fun x : HalfSpaceAmbient => halfSpaceLift f (x + hvec n) := by
      have hU' := (ae_restrict_iff' hH_meas).1 hU_val
      have hshift_ae := (measurePreserving_add_right volume (hvec n)).quasiMeasurePreserving.ae hU'
      filter_upwards [TauCeti.W1p.value_translate_ae (hmaps n) U, ae_restrict_of_ae hshift_ae,
        ae_restrict_mem hH_meas] with x hx hsh hxH
      rw [hx]
      exact hsh (hmaps n hxH)
    filter_upwards [TauCeti.W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top 0
      hcont_n hval_n] with y hy
    rw [hy]
    have hadd : WithLp.toLp 2 ((0 : ℝ), y) + hvec n = WithLp.toLp 2 (ε n, y) := by
      apply (WithLp.ext_iff 2).2
      ext <;> simp [hvec]
    rw [hadd, halfSpaceLift_apply, WithLp.toLp_fst,
      extCutoff_eq_one_of_mem_Icc (hεpos n).le (hεle n), one_mul]
  have htr_tend2 : Tendsto (fun n => TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Un n))
      atTop (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := tendsto_mollifierLift_slice hf hεpos hε0
    have h2 : Tendsto (fun n => (eLpNorm (fun y : Euclid2 =>
        mollifierLift f (WithLp.toLp 2 (ε n, y)) - f y) 2 volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    refine h2.congr fun n => ?_
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Un n))
        (hf.toLp f), htr_slice n, hf.coeFn_toLp] with y hsub hsl hf0
    rw [hsub, Pi.sub_apply, hsl, hf0]
  have htr_eq : TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 U = hf.toLp f :=
    tendsto_nhds_unique htr_tend1 htr_tend2
  rw [htr_eq]
  exact hf.coeFn_toLp

/-! ### Main half-space Gagliardo extension theorem -/

/-- **Half-space Gagliardo extension theorem.** There exists a uniform constant $C \ge 0$ such that
every $f \in H^{1/2}(\mathbb{R}^2)$ admits a lifting $u \in W^{1,2}(\mathbb{R}^3_+)$ whose
half-space trace `TauCeti.W1p.halfSpaceTrace` equals $f$ almost everywhere and whose $W^{1,2}$ norm
is bounded by $C (\|f\|_{L^2(\mathbb{R}^2)} + [f]_{H^{1/2}(\mathbb{R}^2)})$. -/
theorem exists_halfSpace_gagliardo_extension :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ),
        MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →
        gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f < ⊤ →
        ∃ u : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))
            (TauCeti.normalHalfSpace 0) 2,
          (TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u =ᵐ[volume] f) ∧
          ‖u‖ ≤ C * (eLpNorm f 2 volume +
            gagliardoSeminorm 2 (1 / 2) 2 Set.univ volume f).toReal := by
  obtain ⟨C, hC_nonneg, hlift⟩ := exists_halfSpaceLift_w1p
  refine ⟨C, hC_nonneg, fun f hf hgag => ?_⟩
  obtain ⟨U, hU_val, hU_norm⟩ := hlift f hf hgag
  exact ⟨U, halfSpaceTrace_halfSpaceLift_ae hf U hU_val, hU_norm⟩

end MeasureTheory
