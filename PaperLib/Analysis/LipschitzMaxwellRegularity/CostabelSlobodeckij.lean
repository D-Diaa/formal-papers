module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fractional Slobodeckij $H^{1/2}(\Omega)$ Translation Embedding and Local Gradient Estimates

This module establishes the elementary fractional Slobodeckij $H^{1/2}(\Omega)$ identities, dyadic
shell integrals on $\mathbb{R}^3$, the $L^2$ translation-difference embedding into
$H^{1/2}(\Omega)$, and the one-dimensional segment and interior-ball weighted-gradient bounds used
by `CostabelWeightedEmbed` to prove the global weighted-gradient embedding on bounded Lipschitz
domains.

## Main declarations

* `MeasureTheory.gagliardoSeminorm_half_two_sq_eq`: double Lebesgue integral formula for
  $[u]_{H^{1/2}(\Omega)}^2$.
* `MeasureTheory.gagliardoSeminorm_half_two_congr_ae`: a.e. invariance of $[u]_{H^{1/2}(\Omega)}$.
* `MeasureTheory.memSlobodeckij_half_two_add`,
  `MeasureTheory.gagliardoSeminorm_half_two_add_toReal_le`: closure of $H^{1/2}(\Omega)$ under
  addition and real triangle inequality.
* `MeasureTheory.gagliardoSeminorm_half_two_sq_le_of_translate`: $L^2$ translation-difference bound
  for $[u]_{H^{1/2}(\Omega)}^2$.
* `MeasureTheory.interior_ball_lintegral_le`, `MeasureTheory.far_pair_lintegral_le`,
  `MeasureTheory.line_diff_sq_le_lintegral`, `MeasureTheory.vertical_diff_sq_le_lintegral`:
  local weighted-gradient ingredients for the global $H^{1/2}(\Omega)$ embedding.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section BasicSlobodeckijHalf

private lemma half_two_exp_eq : (((3 : ℕ) : ℝ) + (1 / 2 : ℝ) * 2) / 2 = 2 := by norm_num

private lemma enorm_gagliardoDiffQuotient_half_two_sq (u : Euclid3 → ℝ) (z : Euclid3 × Euclid3) :
    ‖gagliardoDiffQuotient 3 (1 / 2) 2 u z‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ 4) := by
  simp only [gagliardoDiffQuotient_apply, half_two_exp_eq, Real.eNorm_eq_ofReal_abs,
    ENNReal.rpow_two, Real.rpow_two]
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, div_pow, ← pow_mul]

/-- Almost-everywhere measurability of the squared $H^{1/2}(\Omega)$ difference quotient. -/
theorem aemeasurable_enorm_gagliardo_half_two {Ω : Set Euclid3} {u : Euclid3 → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) :
    AEMeasurable (fun z : Euclid3 × Euclid3 ↦
        ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ 4))
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have h1 : AEMeasurable (fun z : Euclid3 × Euclid3 ↦ u z.1)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : AEMeasurable (fun z : Euclid3 × Euclid3 ↦ u z.2)
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hnum : AEMeasurable (fun z : Euclid3 × Euclid3 ↦ (u z.1 - u z.2) ^ 2)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := (h1.sub h2).pow_const 2
  have hden : Measurable (fun z : Euclid3 × Euclid3 ↦ ‖z.1 - z.2‖ ^ 4) :=
    ((measurable_fst.sub measurable_snd).norm).pow_const 4
  exact (hnum.div hden.aemeasurable).ennreal_ofReal

/-- Squared $H^{1/2}(\Omega)$ Gagliardo seminorm written as a double Lebesgue integral. -/
theorem gagliardoSeminorm_half_two_sq_eq {Ω : Set Euclid3} {u : Euclid3 → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) :
    (gagliardoSeminorm 3 (1 / 2) 2 Ω volume u) ^ 2 =
      ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ 4) := by
  rw [gagliardoSeminorm_apply, eLpNorm'_eq_lintegral_eNorm]
  have hsq : ∀ a : ℝ≥0∞, (a ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = a := fun a ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hsq]
  have heq : (fun z : Euclid3 × Euclid3 ↦ ‖gagliardoDiffQuotient 3 (1 / 2) 2 u z‖ₑ ^ (2 : ℝ)) =
      fun z ↦ ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ 4) :=
    funext (enorm_gagliardoDiffQuotient_half_two_sq u)
  rw [heq]
  exact lintegral_prod _ (aemeasurable_enorm_gagliardo_half_two hu)

/-- Almost-everywhere invariance of the $H^{1/2}(\Omega)$ Gagliardo seminorm. -/
theorem gagliardoSeminorm_half_two_congr_ae {Ω : Set Euclid3} {u v : Euclid3 → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v) :
    gagliardoSeminorm 3 (1 / 2) 2 Ω volume u = gagliardoSeminorm 3 (1 / 2) 2 Ω volume v := by
  rw [gagliardoSeminorm_apply, gagliardoSeminorm_apply]
  refine eLpNorm'_congr_ae ?_
  have h1 : (fun z : Euclid3 × Euclid3 ↦ u z.1) =ᵐ[(volume.restrict Ω).prod (volume.restrict Ω)]
      (fun z ↦ v z.1) := Measure.quasiMeasurePreserving_fst.ae huv
  have h2 : (fun z : Euclid3 × Euclid3 ↦ u z.2) =ᵐ[(volume.restrict Ω).prod (volume.restrict Ω)]
      (fun z ↦ v z.2) := Measure.quasiMeasurePreserving_snd.ae huv
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [gagliardoDiffQuotient_apply, hz1, hz2]

/-- Closure of `MemSlobodeckij 3 (1 / 2) 2 Ω volume` under pointwise addition. -/
theorem memSlobodeckij_half_two_add {Ω : Set Euclid3} {u v : Euclid3 → ℝ}
    (hu : MemSlobodeckij 3 (1 / 2) 2 Ω volume u)
    (hv : MemSlobodeckij 3 (1 / 2) 2 Ω volume v) :
    MemSlobodeckij 3 (1 / 2) 2 Ω volume (u + v) := by
  rw [memSlobodeckij_iff] at hu hv ⊢
  refine ⟨hu.1.add hv.1, ?_⟩
  have hle := gagliardoSeminorm_two_add_le 3 (1 / 2) Ω volume hu.1.aestronglyMeasurable.aemeasurable
    hv.1.aestronglyMeasurable.aemeasurable
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)

/-- Triangle inequality for the real-valued $H^{1/2}(\Omega)$ Gagliardo seminorm. -/
theorem gagliardoSeminorm_half_two_add_toReal_le {Ω : Set Euclid3} {u v : Euclid3 → ℝ}
    (hu : MemSlobodeckij 3 (1 / 2) 2 Ω volume u)
    (hv : MemSlobodeckij 3 (1 / 2) 2 Ω volume v) :
    (gagliardoSeminorm 3 (1 / 2) 2 Ω volume (u + v)).toReal ≤
      (gagliardoSeminorm 3 (1 / 2) 2 Ω volume u).toReal +
        (gagliardoSeminorm 3 (1 / 2) 2 Ω volume v).toReal := by
  rw [memSlobodeckij_iff] at hu hv
  have hle := gagliardoSeminorm_two_add_le 3 (1 / 2) Ω volume hu.1.aestronglyMeasurable.aemeasurable
    hv.1.aestronglyMeasurable.aemeasurable
  calc (gagliardoSeminorm 3 (1 / 2) 2 Ω volume (u + v)).toReal
      ≤ (gagliardoSeminorm 3 (1 / 2) 2 Ω volume u +
          gagliardoSeminorm 3 (1 / 2) 2 Ω volume v).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.2.ne, hv.2.ne⟩) hle
    _ = (gagliardoSeminorm 3 (1 / 2) 2 Ω volume u).toReal +
          (gagliardoSeminorm 3 (1 / 2) 2 Ω volume v).toReal :=
        ENNReal.toReal_add hu.2.ne hv.2.ne

/-- Indicator of a function that is continuous on a measurable set is globally measurable. -/
theorem measurable_indicator_of_continuousOn_borel {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [Zero β] {s : Set α} {f : α → β} (hs : MeasurableSet s) (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  intro t ht
  have hpre : s.indicator f ⁻¹' t = (s ∩ f ⁻¹' t) ∪ (sᶜ ∩ (fun _ : α ↦ (0 : β)) ⁻¹' t) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hpre]
  refine MeasurableSet.union ?_ (hs.compl.inter (measurable_const ht))
  have himg : s ∩ f ⁻¹' t = Subtype.val '' ((s.domRestrict f) ⁻¹' t) := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨x, hx⟩, hfx, rfl⟩
    · rintro ⟨⟨y, hy⟩, hfy, rfl⟩
      exact ⟨hy, hfy⟩
  rw [himg]
  exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hf).measurable ht)

end BasicSlobodeckijHalf

section DyadicShells

private lemma volume_ball_euclid3 (x : Euclid3) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : Euclid3) 1) := by
  have h := Measure.addHaar_ball (volume : Measure Euclid3) x hr
  simpa [finrank_euclideanSpace_fin] using h

private lemma exists_dyadic_shell_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) ≤ t ∧ t < (2 : ℝ)⁻¹ ^ k := by
  classical
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) ≤ t := by
    have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨N, hN⟩ := ((tendsto_order.mp hlim).2 t ht0).exists_forall_of_atTop
    exact ⟨N, (hN (N + 1) (Nat.le_succ N)).le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero => simpa using ht1
  | succ m =>
    have hlt : m < Nat.find hex := by omega
    exact not_le.mp (Nat.find_min hex hlt)

private lemma exists_dyadic_shell_ge {t : ℝ} (ht1 : 1 ≤ t) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ t ∧ t < (2 : ℝ) ^ (k + 1) := by
  classical
  have hex : ∃ n : ℕ, t < (2 : ℝ) ^ (n + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n, hn.trans ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).trans
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => simpa using ht1
  | succ m =>
    have hlt : m < Nat.find hex := by omega
    exact not_lt.mp (Nat.find_min hex hlt)

/-- Dyadic shell bound $\int_{B(0, R)} \|v\|^{-2}\,dv \le 8 R \cdot \mathrm{vol}(B(0, 1))$. -/
theorem lintegral_inv_norm_sq_ball_le {R : ℝ} (hR : 0 < R) :
    ∫⁻ v in ball (0 : Euclid3) R, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (8 * R) * volume (ball (0 : Euclid3) 1) := by
  let S : ℕ → Set Euclid3 := fun k ↦
    {v | R * (2 : ℝ)⁻¹ ^ (k + 1) ≤ ‖v‖ ∧ ‖v‖ < R * (2 : ℝ)⁻¹ ^ k}
  have hsub : ball (0 : Euclid3) R \ {0} ⊆ ⋃ k : ℕ, S k := by
    intro v ⟨hvb, hv0⟩
    rw [mem_ball_zero_iff] at hvb
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨k, hk1, hk2⟩ := exists_dyadic_shell_lt (div_pos hpos hR) ((div_lt_one hR).mpr hvb)
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · exact (le_div_iff₀' hR).mp hk1
    · exact (div_lt_iff₀' hR).mp hk2
  have hzero : volume (ball (0 : Euclid3) R ∩ {0}) = 0 :=
    measure_mono_null inter_subset_right (measure_singleton 0)
  have hdiff : ∫⁻ v in ball (0 : Euclid3) R, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) =
      ∫⁻ v in ball (0 : Euclid3) R \ {0}, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) :=
    (setLIntegral_congr (sdiff_ae_eq_self.mpr hzero)).symm
  rw [hdiff]
  calc ∫⁻ v in ball (0 : Euclid3) R \ {0}, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹)
      ≤ ∫⁻ v in ⋃ k : ℕ, S k, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) :=
        lintegral_mono_set hsub
    _ ≤ ∑' k : ℕ, ∫⁻ v in S k, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) :=
        lintegral_iUnion_le S _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * R * (2 : ℝ)⁻¹ ^ k) * volume (ball (0 : Euclid3) 1) := by
        refine tsum_le_tsum fun k ↦ ?_
        have hSk_sub : S k ⊆ ball (0 : Euclid3) (R * (2 : ℝ)⁻¹ ^ k) := fun v hv ↦ by
          rw [mem_ball_zero_iff]; exact hv.2
        have hbd : ∀ v ∈ S k,
            ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) ≤ ENNReal.ofReal (((R * (2 : ℝ)⁻¹ ^ (k + 1)) ^ 2)⁻¹) := by
          intro v hv
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos : 0 < R * (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
          exact inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hv.1 2)
        calc ∫⁻ v in S k, ENNReal.ofReal ((‖v‖ ^ 2)⁻¹)
            ≤ ∫⁻ _ in S k, ENNReal.ofReal (((R * (2 : ℝ)⁻¹ ^ (k + 1)) ^ 2)⁻¹) :=
              setLIntegral_mono' ((measurableSet_le measurable_const measurable_norm).inter
                (measurableSet_lt measurable_norm measurable_const)) hbd
          _ = ENNReal.ofReal (((R * (2 : ℝ)⁻¹ ^ (k + 1)) ^ 2)⁻¹) * volume (S k) := by
              rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal (((R * (2 : ℝ)⁻¹ ^ (k + 1)) ^ 2)⁻¹) *
                volume (ball (0 : Euclid3) (R * (2 : ℝ)⁻¹ ^ k)) := by
              gcongr
          _ = ENNReal.ofReal (4 * R * (2 : ℝ)⁻¹ ^ k) * volume (ball (0 : Euclid3) 1) := by
              rw [volume_ball_euclid3 0 (by positivity), ← mul_assoc,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              field_simp
              ring
    _ = (∑' k : ℕ, ENNReal.ofReal (4 * R * (2 : ℝ)⁻¹ ^ k)) * volume (ball (0 : Euclid3) 1) := by
        rw [ENNReal.tsum_mul_right]
    _ = ENNReal.ofReal (8 * R) * volume (ball (0 : Euclid3) 1) := by
        congr 1
        have hsum : Summable (fun k : ℕ ↦ 4 * R * (2 : ℝ)⁻¹ ^ k) :=
          (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (4 * R)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum, tsum_mul_left,
          tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        congr 1; ring

/-- Dyadic shell bound
$\int_{\|v\| \ge R} \|v\|^{-7/2}\,dv \le 32 R^{-1/2} \cdot \mathrm{vol}(B_1)$. -/
theorem lintegral_rpow_neg_seven_halves_ge_le {R : ℝ} (hR : 0 < R) :
    ∫⁻ v in {v : Euclid3 | R ≤ ‖v‖}, ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ))) ≤
      ENNReal.ofReal (32 * R ^ (-(1 / 2 : ℝ))) * volume (ball (0 : Euclid3) 1) := by
  let T : ℕ → Set Euclid3 := fun k ↦
    {v | R * (2 : ℝ) ^ k ≤ ‖v‖ ∧ ‖v‖ < R * (2 : ℝ) ^ (k + 1)}
  have hsub : {v : Euclid3 | R ≤ ‖v‖} ⊆ ⋃ k : ℕ, T k := by
    intro v hv
    obtain ⟨k, hk1, hk2⟩ := exists_dyadic_shell_ge ((one_le_div hR).mpr hv)
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · exact (le_div_iff₀' hR).mp hk1
    · exact (div_lt_iff₀' hR).mp hk2
  have h2_le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))]
  calc ∫⁻ v in {v : Euclid3 | R ≤ ‖v‖}, ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ)))
      ≤ ∫⁻ v in ⋃ k : ℕ, T k, ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ))) :=
        lintegral_mono_set hsub
    _ ≤ ∑' k : ℕ, ∫⁻ v in T k, ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ))) :=
        lintegral_iUnion_le T _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (8 * R ^ (-(1 / 2 : ℝ)) * (3 / 4 : ℝ) ^ k) *
          volume (ball (0 : Euclid3) 1) := by
        refine tsum_le_tsum fun k ↦ ?_
        have hTk_sub : T k ⊆ ball (0 : Euclid3) (R * (2 : ℝ) ^ (k + 1)) := fun v hv ↦ by
          rw [mem_ball_zero_iff]; exact hv.2
        have hbd : ∀ v ∈ T k,
            ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ))) ≤
              ENNReal.ofReal ((R * (2 : ℝ) ^ k) ^ (-(7 / 2 : ℝ))) := fun v hv ↦
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) hv.1 (by norm_num))
        calc ∫⁻ v in T k, ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ)))
            ≤ ∫⁻ _ in T k, ENNReal.ofReal ((R * (2 : ℝ) ^ k) ^ (-(7 / 2 : ℝ))) :=
              setLIntegral_mono' ((measurableSet_le measurable_const measurable_norm).inter
                (measurableSet_lt measurable_norm measurable_const)) hbd
          _ = ENNReal.ofReal ((R * (2 : ℝ) ^ k) ^ (-(7 / 2 : ℝ))) * volume (T k) := by
              rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal ((R * (2 : ℝ) ^ k) ^ (-(7 / 2 : ℝ))) *
                volume (ball (0 : Euclid3) (R * (2 : ℝ) ^ (k + 1))) := by
              gcongr
          _ ≤ ENNReal.ofReal (8 * R ^ (-(1 / 2 : ℝ)) * (3 / 4 : ℝ) ^ k) *
                volume (ball (0 : Euclid3) 1) := by
              rw [volume_ball_euclid3 0 (by positivity), ← mul_assoc,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
              have hmul : (R * (2 : ℝ) ^ k) ^ (-(7 / 2 : ℝ)) * (R * (2 : ℝ) ^ (k + 1)) ^ 3 =
                  8 * R ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
                rw [Real.mul_rpow hR.le (by positivity), mul_pow, pow_succ (2 : ℝ) k, mul_pow]
                have hRexp : R ^ (-(7 / 2 : ℝ)) * R ^ (3 : ℕ) = R ^ (-(1 / 2 : ℝ)) := by
                  rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR]; norm_num
                have h2exp : ((2 : ℝ) ^ k) ^ (-(7 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ (3 : ℕ) =
                    ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
                  rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 3, ← Real.rpow_add (by positivity),
                    ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity),
                    ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) k,
                    ← Real.rpow_mul (by positivity)]
                  congr 1; ring
                calc R ^ (-(7 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ (-(7 / 2 : ℝ)) *
                      (R ^ 3 * (((2 : ℝ) ^ k) ^ 3 * 2 ^ 3))
                    = 8 * (R ^ (-(7 / 2 : ℝ)) * R ^ 3) *
                        (((2 : ℝ) ^ k) ^ (-(7 / 2 : ℝ)) * ((2 : ℝ) ^ k) ^ 3) := by ring
                  _ = 8 * R ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
                        rw [hRexp, h2exp]
              rw [hmul]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h2_le k)
                (by positivity)
    _ = (∑' k : ℕ, ENNReal.ofReal (8 * R ^ (-(1 / 2 : ℝ)) * (3 / 4 : ℝ) ^ k)) *
          volume (ball (0 : Euclid3) 1) := by
        rw [ENNReal.tsum_mul_right]
    _ = ENNReal.ofReal (32 * R ^ (-(1 / 2 : ℝ))) * volume (ball (0 : Euclid3) 1) := by
        congr 1
        have hsum : Summable (fun k : ℕ ↦ 8 * R ^ (-(1 / 2 : ℝ)) * (3 / 4 : ℝ) ^ k) :=
          (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum, tsum_mul_left,
          tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        congr 1; ring

end DyadicShells

section TranslationEmbedding

/-- Translation-difference embedding into $H^{1/2}(\Omega)$: if $\Omega \subseteq B(0, R)$ is
measurable and the $L^2(\Omega)$ translation differences of $u$ satisfy
$\int_\Omega |u(x+h)-u(x)|^2\,dx \le A \|h\|^2$ for $\|h\| < 2R$, then
$[u]_{H^{1/2}(\Omega)}^2 \le 16 R A \cdot \mathrm{vol}(B(0, 1))$. -/
theorem gagliardoSeminorm_half_two_sq_le_of_translate {Ω : Set Euclid3} {R A : ℝ}
    (hΩ_meas : MeasurableSet Ω) (hR : 0 < R) (hA : 0 ≤ A) (hΩ_sub : Ω ⊆ ball (0 : Euclid3) R)
    {u : Euclid3 → ℝ} (hu : AEMeasurable u volume)
    (htrans : ∀ h ∈ ball (0 : Euclid3) (2 * R),
      ∫⁻ x in Ω, ENNReal.ofReal ((u (x + h) - u x) ^ 2) ≤ ENNReal.ofReal (A * ‖h‖ ^ 2)) :
    (gagliardoSeminorm 3 (1 / 2) 2 Ω volume u) ^ 2 ≤
      ENNReal.ofReal (16 * R * A) * volume (ball (0 : Euclid3) 1) := by
  rw [gagliardoSeminorm_half_two_sq_eq (hu.mono_measure Measure.restrict_le_self)]
  have hstep1 :
      ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ 4) ≤
        ∫⁻ x in Ω, ∫⁻ h in ball (0 : Euclid3) (2 * R),
          ENNReal.ofReal ((u (x + h) - u x) ^ 2 / ‖h‖ ^ 4) := by
    refine setLIntegral_mono_ae' hΩ_meas (Eventually.of_forall fun x hx ↦ ?_)
    have hΩ_ball : Ω ⊆ ball x (2 * R) := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm]
      have hx' : ‖x‖ < R := mem_ball_zero_iff.mp (hΩ_sub hx)
      have hy' : ‖y‖ < R := mem_ball_zero_iff.mp (hΩ_sub hy)
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ < R + R := add_lt_add hy' hx'
        _ = 2 * R := by ring
    have himg : (fun h : Euclid3 ↦ x + h) '' ball (0 : Euclid3) (2 * R) = ball x (2 * R) := by
      ext y
      constructor
      · rintro ⟨h, hh, rfl⟩
        simpa [mem_ball, dist_eq_norm] using hh
      · intro hy
        refine ⟨y - x, ?_, add_sub_cancel x y⟩
        simpa [mem_ball, dist_eq_norm] using hy
    calc ∫⁻ y in Ω, ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ 4)
        ≤ ∫⁻ y in ball x (2 * R), ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ 4) :=
          lintegral_mono_set hΩ_ball
      _ = ∫⁻ h in ball (0 : Euclid3) (2 * R),
            ENNReal.ofReal ((u x - u (x + h)) ^ 2 / ‖x - (x + h)‖ ^ 4) := by
          rw [← himg]
          exact ((measurePreserving_add_left (volume : Measure Euclid3) x).setLIntegral_comp_emb
            (measurableEmbedding_addLeft x)
            (fun y ↦ ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ 4))
            (ball (0 : Euclid3) (2 * R))).symm
      _ = ∫⁻ h in ball (0 : Euclid3) (2 * R),
            ENNReal.ofReal ((u (x + h) - u x) ^ 2 / ‖h‖ ^ 4) := by
          congr 1; ext h
          rw [show u x - u (x + h) = -(u (x + h) - u x) by ring, neg_sq,
            show x - (x + h) = -h by abel, norm_neg]
  have hmeas_prod :
      AEMeasurable
        (fun p : Euclid3 × Euclid3 ↦ ENNReal.ofReal ((u (p.1 + p.2) - u p.1) ^ 2 / ‖p.2‖ ^ 4))
        ((volume.restrict Ω).prod (volume.restrict (ball (0 : Euclid3) (2 * R)))) := by
    have hqmp_add : QuasiMeasurePreserving (fun p : Euclid3 × Euclid3 ↦ p.1 + p.2)
        (volume.prod volume) volume := quasiMeasurePreserving_add volume volume
    have hu_add : AEMeasurable (fun p : Euclid3 × Euclid3 ↦ u (p.1 + p.2))
        ((volume.restrict Ω).prod (volume.restrict (ball (0 : Euclid3) (2 * R)))) :=
      (hu.comp_quasiMeasurePreserving hqmp_add).mono_measure
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
    have hu_fst : AEMeasurable (fun p : Euclid3 × Euclid3 ↦ u p.1)
        ((volume.restrict Ω).prod (volume.restrict (ball (0 : Euclid3) (2 * R)))) :=
      (hu.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hden : Measurable (fun p : Euclid3 × Euclid3 ↦ ‖p.2‖ ^ 4) :=
      (measurable_snd.norm).pow_const 4
    exact (((hu_add.sub hu_fst).pow_const 2).div hden.aemeasurable).ennreal_ofReal
  calc ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ 4)
      ≤ ∫⁻ x in Ω, ∫⁻ h in ball (0 : Euclid3) (2 * R),
          ENNReal.ofReal ((u (x + h) - u x) ^ 2 / ‖h‖ ^ 4) := hstep1
    _ = ∫⁻ h in ball (0 : Euclid3) (2 * R), ∫⁻ x in Ω,
          ENNReal.ofReal ((u (x + h) - u x) ^ 2 / ‖h‖ ^ 4) :=
        lintegral_lintegral_swap hmeas_prod
    _ ≤ ∫⁻ h in ball (0 : Euclid3) (2 * R),
          ENNReal.ofReal A * ENNReal.ofReal ((‖h‖ ^ 2)⁻¹) := by
        refine setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun h hh ↦ ?_)
        have hpull : ∀ x : Euclid3, ENNReal.ofReal ((u (x + h) - u x) ^ 2 / ‖h‖ ^ 4) =
            ENNReal.ofReal ((‖h‖ ^ 4)⁻¹) * ENNReal.ofReal ((u (x + h) - u x) ^ 2) := fun x ↦ by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
        simp_rw [hpull]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        by_cases h0 : h = 0
        · subst h0; simp
        · calc ENNReal.ofReal ((‖h‖ ^ 4)⁻¹) * ∫⁻ x in Ω, ENNReal.ofReal ((u (x + h) - u x) ^ 2)
              ≤ ENNReal.ofReal ((‖h‖ ^ 4)⁻¹) * ENNReal.ofReal (A * ‖h‖ ^ 2) := by
                have := htrans h hh; gcongr
            _ = ENNReal.ofReal A * ENNReal.ofReal ((‖h‖ ^ 2)⁻¹) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA]
                congr 1
                have hnh : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr h0
                field_simp
    _ = ENNReal.ofReal A * ∫⁻ h in ball (0 : Euclid3) (2 * R), ENNReal.ofReal ((‖h‖ ^ 2)⁻¹) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (8 * (2 * R)) * volume (ball (0 : Euclid3) 1)) := by
        have := lintegral_inv_norm_sq_ball_le (R := 2 * R) (by positivity); gcongr
    _ = ENNReal.ofReal (16 * R * A) * volume (ball (0 : Euclid3) 1) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hA]
        congr 2; ring

end TranslationEmbedding

section WeightedGradientHelpers

private lemma sq_sub_le_two_mul_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

/-- Far-pair contribution ($\|x - y\| \ge \delta$) to the squared $H^{1/2}(\Omega)$ seminorm. -/
theorem far_pair_lintegral_le {Ω : Set Euclid3} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) (h : Euclid3 → ℝ) :
    ∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | δ ≤ ‖x - y‖},
        ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
      ENNReal.ofReal (4 / δ ^ 4) * volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2) := by
  have hinner : ∀ x ∈ Ω,
      ∫⁻ y in Ω ∩ {y | δ ≤ ‖x - y‖}, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
        ENNReal.ofReal (2 / δ ^ 4) *
          (ENNReal.ofReal (h x ^ 2) * volume Ω + ∫⁻ y in Ω, ENNReal.ofReal (h y ^ 2)) := by
    intro x _
    have hpt : ∀ y ∈ Ω ∩ {y | δ ≤ ‖x - y‖},
        ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
          ENNReal.ofReal (2 / δ ^ 4) * (ENNReal.ofReal (h x ^ 2) + ENNReal.ofReal (h y ^ 2)) := by
      intro y hy
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hden : δ ^ 4 ≤ ‖x - y‖ ^ 4 := pow_le_pow_left₀ hδ.le hy.2 4
      calc (h x - h y) ^ 2 / ‖x - y‖ ^ 4
          ≤ (2 * (h x ^ 2 + h y ^ 2)) / δ ^ 4 :=
            div_le_div₀ (by positivity) (sq_sub_le_two_mul_sq _ _) (by positivity) hden
        _ = 2 / δ ^ 4 * (h x ^ 2 + h y ^ 2) := by ring
    have hmeas_y : MeasurableSet (Ω ∩ {y | δ ≤ ‖x - y‖}) :=
      hΩ_meas.inter (measurableSet_le measurable_const (measurable_const.sub measurable_id).norm)
    calc ∫⁻ y in Ω ∩ {y | δ ≤ ‖x - y‖}, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
        ≤ ∫⁻ y in Ω ∩ {y | δ ≤ ‖x - y‖},
            ENNReal.ofReal (2 / δ ^ 4) * (ENNReal.ofReal (h x ^ 2) + ENNReal.ofReal (h y ^ 2)) :=
          setLIntegral_mono' hmeas_y hpt
      _ ≤ ∫⁻ y in Ω,
            ENNReal.ofReal (2 / δ ^ 4) * (ENNReal.ofReal (h x ^ 2) + ENNReal.ofReal (h y ^ 2)) :=
          lintegral_mono_set inter_subset_left
      _ = ENNReal.ofReal (2 / δ ^ 4) *
            ∫⁻ y in Ω, (ENNReal.ofReal (h x ^ 2) + ENNReal.ofReal (h y ^ 2)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (2 / δ ^ 4) *
            (ENNReal.ofReal (h x ^ 2) * volume Ω + ∫⁻ y in Ω, ENNReal.ofReal (h y ^ 2)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const]
  calc ∫⁻ x in Ω, ∫⁻ y in Ω ∩ {y | δ ≤ ‖x - y‖},
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
      ≤ ∫⁻ x in Ω, ENNReal.ofReal (2 / δ ^ 4) *
          (ENNReal.ofReal (h x ^ 2) * volume Ω + ∫⁻ y in Ω, ENNReal.ofReal (h y ^ 2)) :=
        setLIntegral_mono' hΩ_meas hinner
    _ = ENNReal.ofReal (2 / δ ^ 4) *
          ∫⁻ x in Ω, (ENNReal.ofReal (h x ^ 2) * volume Ω +
            ∫⁻ y in Ω, ENNReal.ofReal (h y ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 / δ ^ 4) *
          ((∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2)) * volume Ω +
            (∫⁻ y in Ω, ENNReal.ofReal (h y ^ 2)) * volume Ω) := by
        rw [lintegral_add_right _ measurable_const, lintegral_mul_const' _ _ hΩ_fin,
          setLIntegral_const]
    _ = ENNReal.ofReal (2 / δ ^ 4) *
          (ENNReal.ofReal 2 * (volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2))) := by
        rw [ENNReal.ofReal_ofNat, two_mul, mul_comm (volume Ω)]
    _ = ENNReal.ofReal (4 / δ ^ 4) * volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (h x ^ 2) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show 2 / δ ^ 4 * 2 = 4 / δ ^ 4 by ring]

private lemma sq_integral_unit_le {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, g t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 := by
  set m := ∫ t in (0 : ℝ)..1, g t
  have hi1 : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable_of_Icc zero_le_one
  have hcont2 : ContinuousOn (fun t ↦ g t ^ 2) (Icc 0 1) := hg.pow 2
  have hi2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 1 :=
    hcont2.intervalIntegrable_of_Icc zero_le_one
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (g t - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  have hexp : ∫ t in (0 : ℝ)..1, (g t - m) ^ 2 = (∫ t in (0 : ℝ)..1, g t ^ 2) - m ^ 2 := by
    have hfun : (fun t ↦ (g t - m) ^ 2) = fun t ↦ (g t ^ 2 - (2 * m) * g t) + m ^ 2 := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * m)))
      intervalIntegrable_const, intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul, m]
    ring
  linarith

private lemma sq_integral_weighted_le {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 a)) (hgnn : ∀ s ∈ Icc 0 a, 0 ≤ g s) :
    (∫ s in (0 : ℝ)..a, g s) ^ 2 ≤
      2 * a ^ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..a, s ^ (1 / 2 : ℝ) * g s ^ 2 := by
  set I := ∫ s in (0 : ℝ)..a, g s
  set J := ∫ s in (0 : ℝ)..a, s ^ (1 / 2 : ℝ) * g s ^ 2
  have hInn : 0 ≤ I := intervalIntegral.integral_nonneg ha.le hgnn
  have hJnn : 0 ≤ J := intervalIntegral.integral_nonneg ha.le fun s hs ↦
    mul_nonneg (Real.rpow_nonneg hs.1 _) (sq_nonneg _)
  have hi_g : IntervalIntegrable g volume 0 a := hg.intervalIntegrable_of_Icc ha.le
  have hi_rpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcont_J : ContinuousOn (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * g s ^ 2) (Icc 0 a) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by norm_num)).mul (hg.pow 2)
  have hi_J : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * g s ^ 2) volume 0 a :=
    hcont_J.intervalIntegrable_of_Icc ha.le
  have hval_rpow : ∫ s in (0 : ℝ)..a, s ^ (-(1 / 2 : ℝ)) = 2 * a ^ (1 / 2 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    ring
  have hbound : ∀ t : ℝ, 0 < t → I ≤ t * a ^ (1 / 2 : ℝ) + (2 * t)⁻¹ * J := by
    intro t ht
    have hpt : ∀ s ∈ Ioc (0 : ℝ) a,
        g s ≤ (t / 2) * s ^ (-(1 / 2 : ℝ)) + (2 * t)⁻¹ * (s ^ (1 / 2 : ℝ) * g s ^ 2) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hsq := sq_nonneg (t * s ^ (-(1 / 4 : ℝ)) - s ^ (1 / 4 : ℝ) * g s)
      have h1 : (t * s ^ (-(1 / 4 : ℝ))) ^ 2 = t ^ 2 * s ^ (-(1 / 2 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (s ^ (-(1 / 4 : ℝ))), ← Real.rpow_mul hs0.le]
        norm_num
      have h2 : (s ^ (1 / 4 : ℝ) * g s) ^ 2 = s ^ (1 / 2 : ℝ) * g s ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (s ^ (1 / 4 : ℝ)), ← Real.rpow_mul hs0.le]
        norm_num
      have h3 : (t * s ^ (-(1 / 4 : ℝ))) * (s ^ (1 / 4 : ℝ) * g s) = t * g s := by
        have hmul : s ^ (-(1 / 4 : ℝ)) * s ^ (1 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add hs0]; norm_num
        calc (t * s ^ (-(1 / 4 : ℝ))) * (s ^ (1 / 4 : ℝ) * g s)
            = t * (s ^ (-(1 / 4 : ℝ)) * s ^ (1 / 4 : ℝ)) * g s := by ring
          _ = t * g s := by rw [hmul, mul_one]
      have hineq : 2 * t * g s ≤ t ^ 2 * s ^ (-(1 / 2 : ℝ)) + s ^ (1 / 2 : ℝ) * g s ^ 2 := by
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hineq (by positivity : (0 : ℝ) ≤ 2 * t)
      have hne : 2 * t ≠ 0 := by positivity
      calc g s = (2 * t * g s) / (2 * t) := by field_simp
        _ ≤ (t ^ 2 * s ^ (-(1 / 2 : ℝ)) + s ^ (1 / 2 : ℝ) * g s ^ 2) / (2 * t) := hdiv
        _ = (t / 2) * s ^ (-(1 / 2 : ℝ)) + (2 * t)⁻¹ * (s ^ (1 / 2 : ℝ) * g s ^ 2) := by
              field_simp
    have hae_icc :
        g ≤ᵐ[volume.restrict (Icc 0 a)]
          fun s ↦ (t / 2) * s ^ (-(1 / 2 : ℝ)) + (2 * t)⁻¹ * (s ^ (1 / 2 : ℝ) * g s ^ 2) := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hpt)
    have hint := intervalIntegral.integral_mono_ae_restrict ha.le hi_g
      ((hi_rpow.const_mul (t / 2)).add (hi_J.const_mul (2 * t)⁻¹)) hae_icc
    rw [intervalIntegral.integral_add (hi_rpow.const_mul (t / 2)) (hi_J.const_mul (2 * t)⁻¹),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hval_rpow] at hint
    linarith
  rcases hJnn.eq_or_lt with hJ0 | hJpos
  · have hI0 : I ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have h := hbound (I / (2 * a ^ (1 / 2 : ℝ))) (by positivity)
      rw [← hJ0, mul_zero, add_zero] at h
      have ha_ne : a ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
      have hsimp : I / (2 * a ^ (1 / 2 : ℝ)) * a ^ (1 / 2 : ℝ) = I / 2 := by field_simp
      linarith
    have hIeq : I = 0 := le_antisymm hI0 hInn
    rw [hIeq, ← hJ0]; simp
  · set t := Real.sqrt (J / (2 * a ^ (1 / 2 : ℝ)))
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = J / (2 * a ^ (1 / 2 : ℝ)) := Real.sq_sqrt (by positivity)
    have h := hbound t ht
    have hsq := pow_le_pow_left₀ hInn h 2
    have hne_a : a ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hne_t : t ≠ 0 := ht.ne'
    have hsimp : (t * a ^ (1 / 2 : ℝ) + (2 * t)⁻¹ * J) ^ 2 = 2 * a ^ (1 / 2 : ℝ) * J := by
      have h1 : (2 * t)⁻¹ * J = t * a ^ (1 / 2 : ℝ) := by
        rw [inv_mul_eq_div, div_eq_iff (by positivity)]
        have hre : t * a ^ (1 / 2 : ℝ) * (2 * t) = 2 * a ^ (1 / 2 : ℝ) * t ^ 2 := by ring
        rw [hre, ht_sq]; field_simp
      rw [h1]
      calc (t * a ^ (1 / 2 : ℝ) + t * a ^ (1 / 2 : ℝ)) ^ 2
          = 4 * (a ^ (1 / 2 : ℝ)) ^ 2 * t ^ 2 := by ring
        _ = 4 * (a ^ (1 / 2 : ℝ)) ^ 2 * (J / (2 * a ^ (1 / 2 : ℝ))) := by rw [ht_sq]
        _ = 2 * a ^ (1 / 2 : ℝ) * J := by field_simp; ring
    linarith

/-- Fundamental theorem of calculus + Cauchy--Schwarz along a line segment inside an open set. -/
theorem line_diff_sq_le_lintegral {W : Set Euclid3} (hW : IsOpen W)
    {h : Euclid3 → ℝ} (hh : ContDiffOn ℝ 1 h W) {x v : Euclid3}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ W) :
    ENNReal.ofReal ((h (x + v) - h x) ^ 2) ≤
      ENNReal.ofReal (‖v‖ ^ 2) *
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ h (x + t • v)‖ ^ 2) := by
  let γ : ℝ → Euclid3 := fun t ↦ x + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • v) ((1 : ℝ) • v) t :=
      ((hasDerivAt_id t).smul_const v).const_add x
    simpa [γ, one_smul] using h1
  have hfd_cont : ContinuousOn (fderiv ℝ h) W := hh.continuousOn_fderiv_of_isOpen hW le_rfl
  have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ h (γ s)) (fderiv ℝ h (γ t) v) t := fun t ht ↦ by
    have hd : DifferentiableAt ℝ h (γ t) :=
      (hh.differentiableOn one_ne_zero (γ t) (hseg t ht)).differentiableAt
        (hW.mem_nhds (hseg t ht))
    exact hd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hcont_d : ContinuousOn (fun t ↦ fderiv ℝ h (γ t) v) (Icc 0 1) :=
    (hfd_cont.comp hγ_cont.continuousOn hseg).clm_apply continuousOn_const
  have hcont_n : ContinuousOn (fun t ↦ ‖fderiv ℝ h (γ t)‖) (Icc 0 1) :=
    (hfd_cont.comp hγ_cont.continuousOn hseg).norm
  have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ h (γ t) v = h (x + v) - h x := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hcomp_deriv t (by simpa [uIcc_of_le zero_le_one] using ht))
      (hcont_d.intervalIntegrable_of_Icc zero_le_one)
    simpa [γ] using h0
  have habs : |h (x + v) - h x| ≤ ‖v‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ h (γ t)‖ := by
    rw [← hftc, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    calc ‖∫ t in (0 : ℝ)..1, fderiv ℝ h (γ t) v‖
        ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ h (γ t) v‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ‖v‖ * ‖fderiv ℝ h (γ t)‖ :=
          intervalIntegral.integral_mono_on zero_le_one
            (hcont_d.norm.intervalIntegrable_of_Icc zero_le_one)
            ((hcont_n.const_mul ‖v‖).intervalIntegrable_of_Icc zero_le_one)
            fun t _ ↦ by rw [mul_comm]; exact ContinuousLinearMap.le_opNorm _ v
  have hsq_real : (h (x + v) - h x) ^ 2 ≤ ‖v‖ ^ 2 * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ h (γ t)‖ ^ 2 := by
    calc (h (x + v) - h x) ^ 2
        = |h (x + v) - h x| ^ 2 := (sq_abs _).symm
      _ ≤ (‖v‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ h (γ t)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ‖v‖ ^ 2 * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ h (γ t)‖) ^ 2 := by ring
      _ ≤ ‖v‖ ^ 2 * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ h (γ t)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_integral_unit_le hcont_n) (sq_nonneg _)
  have hcont_sq : ContinuousOn (fun t ↦ ‖fderiv ℝ h (γ t)‖ ^ 2) (Icc 0 1) := hcont_n.pow 2
  have hint_eq : ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖fderiv ℝ h (γ t)‖ ^ 2) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ h (γ t)‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal
        (hcont_sq.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      restrict_Ioo_eq_restrict_Ioc]
  rw [← hint_eq, ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hsq_real

/-- Weighted Cauchy--Schwarz bound along a unit-speed vertical segment of length $a > 0$. -/
theorem vertical_diff_sq_le_lintegral {W : Set Euclid3} (hW : IsOpen W)
    {h : Euclid3 → ℝ} (hh : ContDiffOn ℝ 1 h W) {x v : Euclid3} {a : ℝ}
    (ha : 0 < a) (hv : ‖v‖ = 1) (hseg : ∀ s ∈ Icc (0 : ℝ) a, x + s • v ∈ W) :
    ENNReal.ofReal ((h (x + a • v) - h x) ^ 2) ≤
      ENNReal.ofReal (2 * a ^ (1 / 2 : ℝ)) *
        ∫⁻ s in Ioo (0 : ℝ) a, ENNReal.ofReal (s ^ (1 / 2 : ℝ) * ‖fderiv ℝ h (x + s • v)‖ ^ 2) := by
  let γ : ℝ → Euclid3 := fun s ↦ x + s • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ v s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) ((1 : ℝ) • v) s :=
      ((hasDerivAt_id s).smul_const v).const_add x
    simpa [γ, one_smul] using h1
  have hfd_cont : ContinuousOn (fderiv ℝ h) W := hh.continuousOn_fderiv_of_isOpen hW le_rfl
  have hcomp_deriv : ∀ s ∈ Icc (0 : ℝ) a,
      HasDerivAt (fun t ↦ h (γ t)) (fderiv ℝ h (γ s) v) s := fun s hs ↦ by
    have hd : DifferentiableAt ℝ h (γ s) :=
      (hh.differentiableOn one_ne_zero (γ s) (hseg s hs)).differentiableAt
        (hW.mem_nhds (hseg s hs))
    exact hd.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  have hcont_d : ContinuousOn (fun s ↦ fderiv ℝ h (γ s) v) (Icc 0 a) :=
    (hfd_cont.comp hγ_cont.continuousOn hseg).clm_apply continuousOn_const
  have hcont_n : ContinuousOn (fun s ↦ ‖fderiv ℝ h (γ s)‖) (Icc 0 a) :=
    (hfd_cont.comp hγ_cont.continuousOn hseg).norm
  have hftc : ∫ s in (0 : ℝ)..a, fderiv ℝ h (γ s) v = h (x + a • v) - h x := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hcomp_deriv s (by simpa [uIcc_of_le ha.le] using hs))
      (hcont_d.intervalIntegrable_of_Icc ha.le)
    simpa [γ] using h0
  have habs : |h (x + a • v) - h x| ≤ ∫ s in (0 : ℝ)..a, ‖fderiv ℝ h (γ s)‖ := by
    rw [← hftc, ← Real.norm_eq_abs]
    calc ‖∫ s in (0 : ℝ)..a, fderiv ℝ h (γ s) v‖
        ≤ ∫ s in (0 : ℝ)..a, ‖fderiv ℝ h (γ s) v‖ :=
          intervalIntegral.norm_integral_le_integral_norm ha.le
      _ ≤ ∫ s in (0 : ℝ)..a, ‖fderiv ℝ h (γ s)‖ :=
          intervalIntegral.integral_mono_on ha.le
            (hcont_d.norm.intervalIntegrable_of_Icc ha.le)
            (hcont_n.intervalIntegrable_of_Icc ha.le)
            fun s _ ↦ by simpa [hv] using ContinuousLinearMap.le_opNorm (fderiv ℝ h (γ s)) v
  have hsq_real : (h (x + a • v) - h x) ^ 2 ≤
      2 * a ^ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..a, s ^ (1 / 2 : ℝ) * ‖fderiv ℝ h (γ s)‖ ^ 2 := by
    calc (h (x + a • v) - h x) ^ 2
        = |h (x + a • v) - h x| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ s in (0 : ℝ)..a, ‖fderiv ℝ h (γ s)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ 2 * a ^ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..a, s ^ (1 / 2 : ℝ) * ‖fderiv ℝ h (γ s)‖ ^ 2 :=
          sq_integral_weighted_le ha hcont_n (fun _ _ ↦ norm_nonneg _)
  have hcont_w : ContinuousOn (fun s : ℝ ↦ s ^ (1 / 2 : ℝ) * ‖fderiv ℝ h (γ s)‖ ^ 2) (Icc 0 a) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by norm_num)).mul (hcont_n.pow 2)
  have hint_eq : ENNReal.ofReal (∫ s in (0 : ℝ)..a, s ^ (1 / 2 : ℝ) * ‖fderiv ℝ h (γ s)‖ ^ 2) =
      ∫⁻ s in Ioo (0 : ℝ) a, ENNReal.ofReal (s ^ (1 / 2 : ℝ) * ‖fderiv ℝ h (γ s)‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le ha.le,
      ofReal_integral_eq_lintegral_ofReal
        (hcont_w.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun s hs ↦ mul_nonneg (Real.rpow_nonneg hs.1.le _) (sq_nonneg _))),
      restrict_Ioo_eq_restrict_Ioc]
  rw [← hint_eq, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hsq_real

/-- Interior-ball weighted-gradient bound: if $B(x_0, 4r) \subseteq \Omega$, then the
$H^{1/2}(B(x_0, 2r))$ seminorm is controlled by the $\mathrm{dist}(\cdot, \Omega^c)$-weighted
Dirichlet integral. -/
theorem interior_ball_lintegral_le {Ω : Set Euclid3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {x₀ : Euclid3} {r : ℝ} (hr : 0 < r)
    (hball_sub : ball x₀ (4 * r) ⊆ Ω) {h : Euclid3 → ℝ} (hh : ContDiffOn ℝ 1 h Ω) :
    ∫⁻ x in ball x₀ (2 * r), ∫⁻ y in ball x₀ (2 * r),
        ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
      ENNReal.ofReal 16 * volume (ball (0 : Euclid3) 1) *
        ∫⁻ z in Ω, ENNReal.ofReal (Metric.infDist z Ωᶜ * ‖fderiv ℝ h z‖ ^ 2) := by
  have hB2_sub : ball x₀ (2 * r) ⊆ Ω := (ball_subset_ball (by linarith)).trans hball_sub
  have hcompl_ne : Ωᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall 0
    refine ⟨(max R 0 + 1) • EuclideanSpace.single 0 (1 : ℝ), fun hm ↦ ?_⟩
    have hb := hR hm
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, norm_one, mul_one] at hb
    linarith [le_max_left R 0]
  have hinfDist_ge : ∀ z ∈ ball x₀ (2 * r), 2 * r ≤ Metric.infDist z Ωᶜ := by
    intro z hz
    rw [Metric.le_infDist hcompl_ne]
    intro w hw
    have hwx : 4 * r ≤ dist w x₀ := not_lt.mp fun hlt ↦ hw (hball_sub hlt)
    have hzx : dist z x₀ < 2 * r := mem_ball.mp hz
    have htri := dist_triangle w z x₀
    rw [dist_comm w z] at htri
    linarith
  let F : Euclid3 → ℝ≥0∞ :=
    (ball x₀ (2 * r)).indicator (fun w ↦ ENNReal.ofReal (‖fderiv ℝ h w‖ ^ 2))
  have hfd_meas : Measurable F :=
    measurable_indicator_of_continuousOn_borel measurableSet_ball
      (ENNReal.continuous_ofReal.comp_continuousOn
        (((hh.continuousOn_fderiv_of_isOpen hΩ_open le_rfl).mono hB2_sub).norm.pow 2))
  have hstep1 : ∀ x ∈ ball x₀ (2 * r),
      ∫⁻ y in ball x₀ (2 * r), ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
        ∫⁻ v in ball (0 : Euclid3) (4 * r), ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
          ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • v) := by
    intro x hx
    have hsub_ball : ball x₀ (2 * r) ⊆ ball x (4 * r) := fun y hy ↦ by
      rw [mem_ball] at hx hy ⊢
      calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
        _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
        _ < 2 * r + 2 * r := add_lt_add hy hx
        _ = 4 * r := by ring
    have himg : (fun v : Euclid3 ↦ x + v) '' ball (0 : Euclid3) (4 * r) = ball x (4 * r) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩; simpa [mem_ball, dist_eq_norm] using hv
      · intro hy; refine ⟨y - x, ?_, add_sub_cancel x y⟩; simpa [mem_ball, dist_eq_norm] using hy
    have hpt : ∀ y ∈ ball x₀ (2 * r),
        ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4) ≤
          ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) * ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x)) := by
      intro y hy
      by_cases hxy : y = x
      · subst hxy; simp
      · have hseg_B2 : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ ball x₀ (2 * r) := fun t ht ↦ by
          have hconv : x + t • (y - x) = (1 - t) • x + t • y := by module
          rw [hconv]
          exact (convex_ball x₀ (2 * r)) hx hy (by linarith [ht.2]) ht.1 (by ring)
        have hline := line_diff_sq_le_lintegral hΩ_open hh (x := x) (v := y - x)
          (fun t ht ↦ hB2_sub (hseg_B2 t ht))
        rw [show x + (y - x) = y by abel] at hline
        rw [show h x - h y = -(h y - h x) by ring, neg_sq,
          show x - y = -(y - x) by abel, norm_neg, div_eq_inv_mul,
          ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal ((‖y - x‖ ^ 4)⁻¹) * ENNReal.ofReal ((h y - h x) ^ 2)
            ≤ ENNReal.ofReal ((‖y - x‖ ^ 4)⁻¹) *
                (ENNReal.ofReal (‖y - x‖ ^ 2) *
                  ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ h (x + t • (y - x))‖ ^ 2)) := by
              gcongr
          _ = ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) *
                ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ h (x + t • (y - x))‖ ^ 2) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
              field_simp
          _ = ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) *
                ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x)) := by
              congr 1
              refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
              simp [F, indicator_of_mem (hseg_B2 t (Ioo_subset_Icc_self ht))]
    calc ∫⁻ y in ball x₀ (2 * r), ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
        ≤ ∫⁻ y in ball x₀ (2 * r),
            ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) * ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x)) :=
          setLIntegral_mono' measurableSet_ball hpt
      _ ≤ ∫⁻ y in ball x (4 * r),
            ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) * ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x)) :=
          lintegral_mono_set hsub_ball
      _ = ∫⁻ v in ball (0 : Euclid3) (4 * r),
            ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) * ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • v) := by
          rw [← himg]
          simpa [add_sub_cancel_left] using
            ((measurePreserving_add_left (volume : Measure Euclid3) x).setLIntegral_comp_emb
              (measurableEmbedding_addLeft x)
              (fun y ↦ ENNReal.ofReal ((‖y - x‖ ^ 2)⁻¹) *
                ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • (y - x))) (ball (0 : Euclid3) (4 * r))).symm
  have hmeas_F : Measurable (fun p : (Euclid3 × Euclid3) × ℝ ↦ F (p.1.1 + p.2 • p.1.2)) :=
    hfd_meas.comp (measurable_fst.fst.add (measurable_snd.smul measurable_fst.snd))
  have hmeas_xv : Measurable (fun p : Euclid3 × Euclid3 ↦
      ENNReal.ofReal ((‖p.2‖ ^ 2)⁻¹) * ∫⁻ t in Ioo (0 : ℝ) 1, F (p.1 + t • p.2)) :=
    ((measurable_snd.norm.pow_const 2).inv.ennreal_ofReal).mul
      (Measurable.lintegral_prod_right' hmeas_F)
  have hmeas_inv : Measurable (fun v : Euclid3 ↦ ENNReal.ofReal ((‖v‖ ^ 2)⁻¹)) :=
    (measurable_norm.pow_const 2).inv.ennreal_ofReal
  calc ∫⁻ x in ball x₀ (2 * r), ∫⁻ y in ball x₀ (2 * r),
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 4)
      ≤ ∫⁻ x in ball x₀ (2 * r), ∫⁻ v in ball (0 : Euclid3) (4 * r),
          ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) * ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • v) :=
        setLIntegral_mono' measurableSet_ball hstep1
    _ = ∫⁻ v in ball (0 : Euclid3) (4 * r), ∫⁻ x in ball x₀ (2 * r),
          ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) * ∫⁻ t in Ioo (0 : ℝ) 1, F (x + t • v) :=
        lintegral_lintegral_swap hmeas_xv.aemeasurable
    _ ≤ ∫⁻ v in ball (0 : Euclid3) (4 * r),
          ENNReal.ofReal ((‖v‖ ^ 2)⁻¹) *
            ∫⁻ z in ball x₀ (2 * r), ENNReal.ofReal (‖fderiv ℝ h z‖ ^ 2) := by
        refine setLIntegral_mono' measurableSet_ball fun v _ ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl ?_
        have hmeas_xt : Measurable (fun p : Euclid3 × ℝ ↦ F (p.1 + p.2 • v)) :=
          hfd_meas.comp (measurable_fst.add (measurable_snd.smul measurable_const))
        rw [lintegral_lintegral_swap hmeas_xt.aemeasurable]
        calc ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x in ball x₀ (2 * r), F (x + t • v)
            ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x : Euclid3, F (x + t • v) :=
              setLIntegral_mono' measurableSet_Ioo fun t _ ↦ setLIntegral_le_lintegral _ _
          _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ∫⁻ z : Euclid3, F z := by
              congr 1; ext t
              exact (measurePreserving_add_right (volume : Measure Euclid3)
                (t • v)).lintegral_comp_emb (measurableEmbedding_addRight _) F
          _ = ∫⁻ z in ball x₀ (2 * r), ENNReal.ofReal (‖fderiv ℝ h z‖ ^ 2) := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
                lintegral_indicator measurableSet_ball]
    _ = (∫⁻ v in ball (0 : Euclid3) (4 * r), ENNReal.ofReal ((‖v‖ ^ 2)⁻¹)) *
          ∫⁻ z in ball x₀ (2 * r), ENNReal.ofReal (‖fderiv ℝ h z‖ ^ 2) :=
        lintegral_mul_const _ hmeas_inv
    _ ≤ (ENNReal.ofReal (8 * (4 * r)) * volume (ball (0 : Euclid3) 1)) *
          (ENNReal.ofReal ((2 * r)⁻¹) *
            ∫⁻ z in Ω, ENNReal.ofReal (Metric.infDist z Ωᶜ * ‖fderiv ℝ h z‖ ^ 2)) := by
        refine mul_le_mul' (lintegral_inv_norm_sq_ball_le (by positivity)) ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ∫⁻ z in ball x₀ (2 * r), ENNReal.ofReal (‖fderiv ℝ h z‖ ^ 2)
            ≤ ∫⁻ z in ball x₀ (2 * r),
                ENNReal.ofReal ((2 * r)⁻¹) *
                  ENNReal.ofReal (Metric.infDist z Ωᶜ * ‖fderiv ℝ h z‖ ^ 2) := by
              refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hge := hinfDist_ge z hz
              calc ‖fderiv ℝ h z‖ ^ 2
                  = (2 * r)⁻¹ * ((2 * r) * ‖fderiv ℝ h z‖ ^ 2) := by field_simp
                _ ≤ (2 * r)⁻¹ * (Metric.infDist z Ωᶜ * ‖fderiv ℝ h z‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hge (sq_nonneg _)) (by positivity)
          _ ≤ ∫⁻ z in Ω, ENNReal.ofReal ((2 * r)⁻¹) *
                ENNReal.ofReal (Metric.infDist z Ωᶜ * ‖fderiv ℝ h z‖ ^ 2) :=
              lintegral_mono_set hB2_sub
    _ = ENNReal.ofReal 16 * volume (ball (0 : Euclid3) 1) *
          ∫⁻ z in Ω, ENNReal.ofReal (Metric.infDist z Ωᶜ * ‖fderiv ℝ h z‖ ^ 2) := by
        have hrearr : (ENNReal.ofReal (8 * (4 * r)) * volume (ball (0 : Euclid3) 1)) *
            (ENNReal.ofReal ((2 * r)⁻¹) *
              ∫⁻ z in Ω, ENNReal.ofReal (Metric.infDist z Ωᶜ * ‖fderiv ℝ h z‖ ^ 2)) =
            (ENNReal.ofReal (8 * (4 * r)) * ENNReal.ofReal ((2 * r)⁻¹)) *
              volume (ball (0 : Euclid3) 1) *
              ∫⁻ z in Ω, ENNReal.ofReal (Metric.infDist z Ωᶜ * ‖fderiv ℝ h z‖ ^ 2) := by ring
        rw [hrearr, ← ENNReal.ofReal_mul (by positivity)]
        congr 3
        field_simp; ring

/-- The upward unit vertical vector `(0, 0, 1)` in `Euclid3`. -/
def unitVert3 : Euclid3 := euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)

/-- The upward unit vertical vector has norm `1`. -/
lemma norm_unitVert3 : ‖unitVert3‖ = 1 := by
  have hsq : ‖unitVert3‖ ^ 2 = 1 ^ 2 := by
    simpa [unitVert3] using norm_sq_euclideanSplitJoin (by omega : 0 < 3)
      (0 : EuclideanSpace ℝ (Fin 2)) 1
  nlinarith [norm_nonneg unitVert3]

/-- Shifting along `unitVert3` preserves the tangential coordinates. -/
lemma tangentialCoord_add_smul_unitVert3 (x : Euclid3) (s : ℝ) :
    tangentialCoord (x + s • unitVert3) = tangentialCoord x := by
  ext i
  have hi : i.1 < 2 := i.isLt
  simp [unitVert3, tangentialCoord_apply, hi]

/-- Shifting along `unitVert3` translates the vertical coordinate by `s`. -/
lemma verticalCoord_add_smul_unitVert3 (x : Euclid3) (s : ℝ) :
    verticalCoord (x + s • unitVert3) = verticalCoord x + s := by
  simp [unitVert3]

/-- Finite subadditivity of the set Lebesgue integral over a `Finset`-indexed union. -/
lemma lintegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- Vertical-segment weighted-gradient bound in an epigraph chart cylinder. -/
lemma epigraph_vert_bound {U W : Set Euclid3} {prof : EuclideanSpace ℝ (Fin 2) → ℝ}
    {M δ : ℝ} (hM : 0 < M) (hU_open : IsOpen U) (hW_open : IsOpen W)
    (hU_sub_W : U ⊆ W) (hU_above : ∀ z ∈ U, prof (tangentialCoord z) < verticalCoord z)
    (hW_above : ∀ z ∈ W, prof (tangentialCoord z) < verticalCoord z)
    (hshift_W : ∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) ((M + 2) * δ), x + s • unitVert3 ∈ W)
    {htilde : Euclid3 → ℝ} (hhtilde_cd : ContDiffOn ℝ 1 htilde W) :
    let hW : Euclid3 → ℝ := W.indicator htilde
    ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
        ENNReal.ofReal ((hW x - hW (x + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2 / ‖x - y‖ ^ 4) ≤
      ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
        ∫⁻ z in W, ENNReal.ofReal
          ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) := by
  intro hW
  let G : Euclid3 → ℝ≥0∞ := W.indicator (fun z ↦ ENNReal.ofReal (‖fderiv ℝ htilde z‖ ^ 2))
  have hG_meas : Measurable G :=
    measurable_indicator_of_continuousOn_borel hW_open.measurableSet
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((hhtilde_cd.continuousOn_fderiv_of_isOpen hW_open le_rfl).norm.pow 2))
  let pV1 : Euclid3 → Euclid3 → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal ((hW x - hW (x + ((M + 2) * ‖x - y‖) • unitVert3)) ^ 2 / ‖x - y‖ ^ 4)
  have hinner : ∀ x ∈ U,
      ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV1 x y ≤
        ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
          ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ), G (x + s • unitVert3) := by
    intro x hx
    have hsub_y : U ∩ {y | ‖x - y‖ < δ} ⊆ ball x δ := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hy.2
    have hpt : ∀ y ∈ U ∩ {y | ‖x - y‖ < δ},
        pV1 x y ≤ ENNReal.ofReal (2 * (M + 2) ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (‖y - x‖ ^ (-(7 / 2 : ℝ))) *
            ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
              (Ioo (0 : ℝ) ((M + 2) * ‖y - x‖)).indicator
                (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) s := by
      intro y hy
      have hy_lt : ‖x - y‖ < δ := hy.2
      by_cases hxy : y = x
      · subst hxy; simp [pV1]
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
        have ha_pos : 0 < (M + 2) * ‖x - y‖ := by positivity
        have ha_le : (M + 2) * ‖x - y‖ ≤ (M + 2) * δ := by nlinarith
        have hv := vertical_diff_sq_le_lintegral hW_open hhtilde_cd ha_pos norm_unitVert3
          fun s hs ↦ hshift_W x hx s ⟨hs.1, hs.2.trans ha_le⟩
        have hnr : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
        have hxsW : x + ((M + 2) * ‖x - y‖) • unitVert3 ∈ W :=
          hshift_W x hx _ ⟨ha_pos.le, ha_le⟩
        simp only [pV1, hW, indicator_of_mem (hU_sub_W hx), indicator_of_mem hxsW]
        rw [show htilde x - htilde (x + ((M + 2) * ‖x - y‖) • unitVert3) =
          -(htilde (x + ((M + 2) * ‖x - y‖) • unitVert3) - htilde x) by ring, neg_sq,
          div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal ((‖x - y‖ ^ 4)⁻¹) *
              ENNReal.ofReal ((htilde (x + ((M + 2) * ‖x - y‖) • unitVert3) - htilde x) ^ 2)
            ≤ ENNReal.ofReal ((‖x - y‖ ^ 4)⁻¹) *
                (ENNReal.ofReal (2 * ((M + 2) * ‖x - y‖) ^ (1 / 2 : ℝ)) *
                  ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * ‖x - y‖),
                    ENNReal.ofReal (s ^ (1 / 2 : ℝ) *
                      ‖fderiv ℝ htilde (x + s • unitVert3)‖ ^ 2)) :=
              mul_le_mul' le_rfl hv
          _ = ENNReal.ofReal (2 * (M + 2) ^ (1 / 2 : ℝ)) *
                ENNReal.ofReal (‖y - x‖ ^ (-(7 / 2 : ℝ))) *
                  ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * ‖y - x‖),
                    ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              · congr 1
                rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← hnr]
                have hexp : (‖x - y‖ ^ 4)⁻¹ * ‖x - y‖ ^ (1 / 2 : ℝ) =
                    ‖x - y‖ ^ (-(7 / 2 : ℝ)) := by
                  rw [← Real.rpow_natCast ‖x - y‖ 4, ← Real.rpow_neg (norm_nonneg _),
                    ← Real.rpow_add hpos]
                  norm_num
                calc (‖x - y‖ ^ 4)⁻¹ * (2 * ((M + 2) ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)))
                    = 2 * (M + 2) ^ (1 / 2 : ℝ) *
                        ((‖x - y‖ ^ 4)⁻¹ * ‖x - y‖ ^ (1 / 2 : ℝ)) := by ring
                  _ = 2 * (M + 2) ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (-(7 / 2 : ℝ)) := by rw [hexp]
              · rw [← hnr]
                refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
                have hsW : x + s • unitVert3 ∈ W :=
                  hshift_W x hx s ⟨hs.1.le, hs.2.le.trans ha_le⟩
                simp only [G, indicator_of_mem hsW,
                  ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
          _ = ENNReal.ofReal (2 * (M + 2) ^ (1 / 2 : ℝ)) *
                ENNReal.ofReal (‖y - x‖ ^ (-(7 / 2 : ℝ))) *
                  ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
                    (Ioo (0 : ℝ) ((M + 2) * ‖y - x‖)).indicator
                      (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) s := by
              congr 1
              rw [← lintegral_indicator measurableSet_Ioo,
                ← lintegral_indicator measurableSet_Ioo]
              congr 1; ext s
              rw [indicator_indicator, inter_eq_right.mpr
                (Ioo_subset_Ioo_right (by rw [← hnr]; exact ha_le))]
    have himg : (fun v : Euclid3 ↦ x + v) '' ball (0 : Euclid3) δ = ball x δ := by
      ext y; constructor
      · rintro ⟨v, hv, rfl⟩; simpa [mem_ball, dist_eq_norm] using hv
      · intro hy; refine ⟨y - x, ?_, add_sub_cancel x y⟩; simpa [mem_ball, dist_eq_norm] using hy
    have hmeas_vs : Measurable (fun p : Euclid3 × ℝ ↦
        ENNReal.ofReal (‖p.1‖ ^ (-(7 / 2 : ℝ))) *
          (Ioo (0 : ℝ) ((M + 2) * ‖p.1‖)).indicator
            (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) p.2) := by
      have hset : MeasurableSet {p : Euclid3 × ℝ | 0 < p.2 ∧ p.2 < (M + 2) * ‖p.1‖} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst.norm))
      have heq : (fun p : Euclid3 × ℝ ↦
          ENNReal.ofReal (‖p.1‖ ^ (-(7 / 2 : ℝ))) *
            (Ioo (0 : ℝ) ((M + 2) * ‖p.1‖)).indicator
              (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) p.2) =
          {p : Euclid3 × ℝ | 0 < p.2 ∧ p.2 < (M + 2) * ‖p.1‖}.indicator
            (fun p ↦ ENNReal.ofReal (‖p.1‖ ^ (-(7 / 2 : ℝ))) *
              (ENNReal.ofReal (p.2 ^ (1 / 2 : ℝ)) * G (x + p.2 • unitVert3))) := by
        ext ⟨v, s⟩
        by_cases hs : s ∈ Ioo (0 : ℝ) ((M + 2) * ‖v‖)
        · simp [indicator_of_mem hs, show (v, s) ∈ {p : Euclid3 × ℝ |
            0 < p.2 ∧ p.2 < (M + 2) * ‖p.1‖} from hs]
        · simp [indicator_of_notMem hs, show (v, s) ∉ {p : Euclid3 × ℝ |
            0 < p.2 ∧ p.2 < (M + 2) * ‖p.1‖} from hs]
      rw [heq]
      refine Measurable.indicator ?_ hset
      exact ((measurable_fst.norm.pow_const _).ennreal_ofReal).mul
        (((measurable_snd.pow_const _).ennreal_ofReal).mul
          (hG_meas.comp (measurable_const.add (measurable_snd.smul measurable_const))))
    calc ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV1 x y
        ≤ ∫⁻ y in U ∩ {y | ‖x - y‖ < δ},
            ENNReal.ofReal (2 * (M + 2) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal (‖y - x‖ ^ (-(7 / 2 : ℝ))) *
                ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
                  (Ioo (0 : ℝ) ((M + 2) * ‖y - x‖)).indicator
                    (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) s :=
          setLIntegral_mono'
            (hU_open.measurableSet.inter
              (measurableSet_lt (measurable_const.sub measurable_id).norm measurable_const)) hpt
      _ ≤ ∫⁻ y in ball x δ,
            ENNReal.ofReal (2 * (M + 2) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal (‖y - x‖ ^ (-(7 / 2 : ℝ))) *
                ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
                  (Ioo (0 : ℝ) ((M + 2) * ‖y - x‖)).indicator
                    (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) s :=
          lintegral_mono_set hsub_y
      _ = ENNReal.ofReal (2 * (M + 2) ^ (1 / 2 : ℝ)) *
            ∫⁻ v in ball (0 : Euclid3) δ,
              ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
                ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ))) *
                  (Ioo (0 : ℝ) ((M + 2) * ‖v‖)).indicator
                    (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) s := by
          rw [← himg]
          have htrans := ((measurePreserving_add_left (volume : Measure Euclid3)
            x).setLIntegral_comp_emb (measurableEmbedding_addLeft x)
            (fun y ↦ ENNReal.ofReal (2 * (M + 2) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal (‖y - x‖ ^ (-(7 / 2 : ℝ))) *
                ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
                  (Ioo (0 : ℝ) ((M + 2) * ‖y - x‖)).indicator
                    (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) s)
            (ball (0 : Euclid3) δ)).symm
          rw [htrans]
          simp_rw [add_sub_cancel_left, mul_assoc,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (2 * (M + 2) ^ (1 / 2 : ℝ)) *
            ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
              ∫⁻ v in ball (0 : Euclid3) δ,
                ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ))) *
                  (Ioo (0 : ℝ) ((M + 2) * ‖v‖)).indicator
                    (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) s := by
          rw [lintegral_lintegral_swap hmeas_vs.aemeasurable]
      _ ≤ ENNReal.ofReal (2 * (M + 2) ^ (1 / 2 : ℝ)) *
            ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
              ENNReal.ofReal (32 * (M + 2) ^ (1 / 2 : ℝ)) * volume (ball (0 : Euclid3) 1) *
                G (x + s • unitVert3) := by
          refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_)
          have hmeas_v : Measurable (fun v : Euclid3 ↦ ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ)))) :=
            (measurable_norm.pow_const _).ennreal_ofReal
          have hle_v :
              ∫⁻ v in ball (0 : Euclid3) δ,
                ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ))) *
                  (Ioo (0 : ℝ) ((M + 2) * ‖v‖)).indicator
                    (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) s ≤
              (∫⁻ v in {v : Euclid3 | s / (M + 2) ≤ ‖v‖},
                ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ)))) *
                (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) := by
            rw [← lintegral_mul_const _ hmeas_v]
            have hsub_ind :
                ∫⁻ v in ball (0 : Euclid3) δ,
                  ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ))) *
                    (Ioo (0 : ℝ) ((M + 2) * ‖v‖)).indicator
                      (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) s =
                ∫⁻ v in ball (0 : Euclid3) δ ∩ {v : Euclid3 | s < (M + 2) * ‖v‖},
                  ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ))) *
                    (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) := by
              have hSm : MeasurableSet (ball (0 : Euclid3) δ ∩ {v : Euclid3 | s < (M + 2) * ‖v‖}) :=
                measurableSet_ball.inter
                  (measurableSet_lt measurable_const (measurable_const.mul measurable_norm))
              rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator hSm]
              congr 1; ext v
              by_cases hvb : v ∈ ball (0 : Euclid3) δ
              · by_cases hlt : s < (M + 2) * ‖v‖
                · simp [indicator_of_mem hvb, indicator_of_mem (show s ∈ Ioo 0 ((M + 2) * ‖v‖)
                    from ⟨hs.1, hlt⟩), indicator_of_mem (show v ∈ ball 0 δ ∩
                      {v | s < (M + 2) * ‖v‖} from ⟨hvb, hlt⟩)]
                · simp [indicator_of_mem hvb, indicator_of_notMem (show s ∉ Ioo 0 ((M + 2) * ‖v‖)
                    from fun h ↦ hlt h.2), indicator_of_notMem (show v ∉ ball 0 δ ∩
                      {v | s < (M + 2) * ‖v‖} from fun h ↦ hlt h.2)]
              · simp [indicator_of_notMem hvb,
                  indicator_of_notMem (show v ∉ ball 0 δ ∩ {v | s < (M + 2) * ‖v‖}
                    from fun h ↦ hvb h.1)]
            rw [hsub_ind]
            refine lintegral_mono_set fun v hv ↦ ?_
            have hlt : s < (M + 2) * ‖v‖ := hv.2
            exact (div_le_iff₀' (by linarith : (0 : ℝ) < M + 2)).mpr hlt.le
          calc ∫⁻ v in ball (0 : Euclid3) δ,
                  ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ))) *
                    (Ioo (0 : ℝ) ((M + 2) * ‖v‖)).indicator
                      (fun s ↦ ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) s
              ≤ (∫⁻ v in {v : Euclid3 | s / (M + 2) ≤ ‖v‖},
                  ENNReal.ofReal (‖v‖ ^ (-(7 / 2 : ℝ)))) *
                  (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) := hle_v
            _ ≤ (ENNReal.ofReal (32 * (s / (M + 2)) ^ (-(1 / 2 : ℝ))) *
                  volume (ball (0 : Euclid3) 1)) *
                  (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) :=
                mul_le_mul' (lintegral_rpow_neg_seven_halves_ge_le (div_pos hs.1 (by positivity)))
                  le_rfl
            _ = ENNReal.ofReal (32 * (M + 2) ^ (1 / 2 : ℝ)) * volume (ball (0 : Euclid3) 1) *
                  G (x + s • unitVert3) := by
                have hs0 : 0 < s := hs.1
                have hrearr :
                    (ENNReal.ofReal (32 * (s / (M + 2)) ^ (-(1 / 2 : ℝ))) *
                      volume (ball (0 : Euclid3) 1)) *
                      (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * G (x + s • unitVert3)) =
                    (ENNReal.ofReal (32 * (s / (M + 2)) ^ (-(1 / 2 : ℝ))) *
                      ENNReal.ofReal (s ^ (1 / 2 : ℝ))) *
                      volume (ball (0 : Euclid3) 1) * G (x + s • unitVert3) := by ring
                rw [hrearr, ← ENNReal.ofReal_mul (by positivity)]
                congr 3
                rw [Real.div_rpow hs0.le (by positivity),
                  Real.rpow_neg (by linarith : (0 : ℝ) ≤ M + 2) (1 / 2 : ℝ), div_inv_eq_mul]
                have hcancel : s ^ (-(1 / 2 : ℝ)) * s ^ (1 / 2 : ℝ) = 1 := by
                  rw [← Real.rpow_add hs0]; norm_num
                calc 32 * (s ^ (-(1 / 2 : ℝ)) * (M + 2) ^ (1 / 2 : ℝ)) * s ^ (1 / 2 : ℝ)
                    = 32 * (M + 2) ^ (1 / 2 : ℝ) * (s ^ (-(1 / 2 : ℝ)) * s ^ (1 / 2 : ℝ)) := by
                        ring
                  _ = 32 * (M + 2) ^ (1 / 2 : ℝ) := by rw [hcancel, mul_one]
      _ = ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
            ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ), G (x + s • unitVert3) := by
          have hmeas_Gs : Measurable (fun s : ℝ ↦ G (x + s • unitVert3)) :=
            hG_meas.comp (measurable_const.add (measurable_id.smul measurable_const))
          rw [lintegral_const_mul _ hmeas_Gs, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 3
          have hsq : (M + 2) ^ (1 / 2 : ℝ) * (M + 2) ^ (1 / 2 : ℝ) = M + 2 := by
            rw [← Real.rpow_add (by positivity)]; norm_num
          calc 2 * (M + 2) ^ (1 / 2 : ℝ) * (32 * (M + 2) ^ (1 / 2 : ℝ))
              = 64 * ((M + 2) ^ (1 / 2 : ℝ) * (M + 2) ^ (1 / 2 : ℝ)) := by ring
            _ = 64 * (M + 2) := by rw [hsq]
  have hmeas_xs : Measurable (fun p : Euclid3 × ℝ ↦ G (p.1 + p.2 • unitVert3)) :=
    hG_meas.comp (measurable_fst.add (measurable_snd.smul measurable_const))
  have hmeas_zs : Measurable (fun p : ℝ × Euclid3 ↦
      (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 - p.1 • unitVert3)) * G p.2) :=
    ((measurable_const.indicator hU_open.measurableSet).comp
      (measurable_snd.sub (measurable_fst.smul measurable_const))).mul
      (hG_meas.comp measurable_snd)
  calc ∫⁻ x in U, ∫⁻ y in U ∩ {y | ‖x - y‖ < δ}, pV1 x y
      ≤ ∫⁻ x in U, ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
          ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ), G (x + s • unitVert3) :=
        setLIntegral_mono' hU_open.measurableSet hinner
    _ = ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
          ∫⁻ x in U, ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ), G (x + s • unitVert3) :=
        lintegral_const_mul _ (Measurable.lintegral_prod_right' hmeas_xs)
    _ = ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
          ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ), ∫⁻ x in U, G (x + s • unitVert3) := by
        rw [lintegral_lintegral_swap hmeas_xs.aemeasurable]
    _ ≤ ENNReal.ofReal (64 * (M + 2)) * volume (ball (0 : Euclid3) 1) *
          ∫⁻ z in W, ENNReal.ofReal
            ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) := by
        refine mul_le_mul' le_rfl ?_
        have htrans_s : ∀ s ∈ Ioo (0 : ℝ) ((M + 2) * δ),
            ∫⁻ x in U, G (x + s • unitVert3) =
              ∫⁻ z : Euclid3, (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z - s • unitVert3)) * G z := by
          intro s _
          rw [← lintegral_indicator hU_open.measurableSet]
          have hfun : (fun x : Euclid3 ↦ U.indicator (fun x ↦ G (x + s • unitVert3)) x) =
              fun x ↦ (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x + s • unitVert3) - s • unitVert3)) *
                G (x + s • unitVert3) := by
            ext x; by_cases hx : x ∈ U <;> simp [hx]
          rw [hfun]
          exact (measurePreserving_add_right (volume : Measure Euclid3)
            (s • unitVert3)).lintegral_comp_emb (measurableEmbedding_addRight _)
            (fun z ↦ (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z - s • unitVert3)) * G z)
        rw [setLIntegral_congr_fun measurableSet_Ioo htrans_s,
          lintegral_lintegral_swap hmeas_zs.aemeasurable]
        have hgz_ind : ∀ z : Euclid3,
            ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
                (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z - s • unitVert3)) * G z ≤
              W.indicator (fun z ↦ ENNReal.ofReal
                ((verticalCoord z - prof (tangentialCoord z)) *
                  ‖fderiv ℝ htilde z‖ ^ 2)) z := by
          intro z
          by_cases hz : z ∈ W
          · simp only [indicator_of_mem hz, G]
            have hsub_s : ∀ s ∈ Ioo (0 : ℝ) ((M + 2) * δ),
                U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z - s • unitVert3) ≤
                  (Ioo (0 : ℝ) (verticalCoord z - prof (tangentialCoord z))).indicator
                    (fun _ ↦ (1 : ℝ≥0∞)) s := by
              intro s hs
              by_cases hzs : z - s • unitVert3 ∈ U
              · have hlt : s < verticalCoord z - prof (tangentialCoord z) := by
                  have h1 := hU_above _ hzs
                  have h2 : z - s • unitVert3 = z + (-s) • unitVert3 := by
                    rw [neg_smul, sub_eq_add_neg]
                  rw [h2, tangentialCoord_add_smul_unitVert3,
                    verticalCoord_add_smul_unitVert3] at h1
                  linarith
                have hmem : s ∈ Ioo (0 : ℝ) (verticalCoord z - prof (tangentialCoord z)) :=
                  ⟨hs.1, hlt⟩
                rw [indicator_of_mem hzs, indicator_of_mem hmem]
              · simp [indicator_of_notMem hzs]
            calc ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
                    U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z - s • unitVert3) *
                      ENNReal.ofReal (‖fderiv ℝ htilde z‖ ^ 2)
                ≤ ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
                    (Ioo (0 : ℝ) (verticalCoord z - prof (tangentialCoord z))).indicator
                      (fun _ ↦ (1 : ℝ≥0∞)) s *
                      ENNReal.ofReal (‖fderiv ℝ htilde z‖ ^ 2) :=
                  setLIntegral_mono' measurableSet_Ioo fun s hs ↦
                    mul_le_mul' (hsub_s s hs) le_rfl
              _ ≤ ∫⁻ s : ℝ,
                    (Ioo (0 : ℝ) (verticalCoord z - prof (tangentialCoord z))).indicator
                      (fun _ ↦ (1 : ℝ≥0∞)) s *
                      ENNReal.ofReal (‖fderiv ℝ htilde z‖ ^ 2) :=
                  setLIntegral_le_lintegral _ _
              _ = ENNReal.ofReal ((verticalCoord z - prof (tangentialCoord z)) *
                    ‖fderiv ℝ htilde z‖ ^ 2) := by
                  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
                    lintegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul,
                    Real.volume_Ioo, sub_zero,
                    ← ENNReal.ofReal_mul (sub_nonneg.mpr (hW_above z hz).le)]
          · simp [indicator_of_notMem hz, G]
        calc ∫⁻ z : Euclid3, ∫⁻ s in Ioo (0 : ℝ) ((M + 2) * δ),
                (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z - s • unitVert3)) * G z
            ≤ ∫⁻ z : Euclid3, W.indicator (fun z ↦ ENNReal.ofReal
                ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2)) z :=
              lintegral_mono hgz_ind
          _ = ∫⁻ z in W, ENNReal.ofReal
                ((verticalCoord z - prof (tangentialCoord z)) * ‖fderiv ℝ htilde z‖ ^ 2) :=
              lintegral_indicator hW_open.measurableSet _

end WeightedGradientHelpers

end MeasureTheory
