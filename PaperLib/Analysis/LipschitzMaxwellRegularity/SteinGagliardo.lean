module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinIntegerExt
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Squared Gagliardo Integral, Dyadic Shells, and Fractional Sobolev Embedding

This module develops the fractional Gagliardo-Slobodeckij $H^\sigma$ ($\sigma \in (0, 1)$) tools
used in Stein's fractional Sobolev extension proof:

1. Squared Gagliardo integral `gagliardoSqIntegral`, its equivalence with `gagliardoSeminorm`,
   almost-everywhere invariance, domain monotonicity, quadratic triangle inequality, and shift
   representation on $\mathbb{R}^3$.
2. Logarithm-free dyadic shell integral bounds on both outer ($\|h\| > R$) and inner
   ($0 < \|h\| \le R$) regions.
3. The continuous Sobolev embedding $H^1(\mathbb{R}^3) \hookrightarrow H^\sigma(\mathbb{R}^3)$
   for $\sigma \in (0, 1)$ via unshifted Euclidean mollification and Fatou's lemma.

## Main declarations

* `MeasureTheory.gagliardoSqIntegral`: squared Gagliardo integral on $\Omega \times \Omega$.
* `MeasureTheory.lintegral_outer_shift_le`: dyadic shell bound on $\{h : R < \|h\|\}$.
* `MeasureTheory.lintegral_inner_shift_le`: dyadic shell bound on $\{h : 0 < \|h\| \le R\}$.
* `MeasureTheory.gagliardoSqIntegral_univ_le_of_contDiff_one`: $C^1 \to H^\sigma$ estimate.
* `MeasureTheory.gagliardoSqIntegral_univ_le_of_hasRealSobolevJetOn_one`:
  $H^1(\mathbb{R}^3) \hookrightarrow H^\sigma(\mathbb{R}^3)$ embedding.
-/

public section

noncomputable section

namespace MeasureTheory

section SteinGagliardo

open Filter Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal Topology

/-! ### Part 1: Squared Gagliardo integral and basic properties -/

/-- Squared Gagliardo-Slobodeckij integral
$\iint_{\Omega \times \Omega} \|gagliardoDiffQuotient\, 3\, \sigma\, 2\, u\, (x, y)\|_e^2\,dx\,dy$.
-/
def gagliardoSqIntegral (σ : ℝ) (Ω : Set Euclid3) (u : Euclid3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Euclid3 × Euclid3,
    ‖gagliardoDiffQuotient 3 σ 2 u z‖ₑ ^ (2 : ℝ) ∂((volume.restrict Ω).prod (volume.restrict Ω))

/-- Unfolding characterization of `gagliardoSqIntegral`. -/
@[simp, grind =] theorem gagliardoSqIntegral_apply (σ : ℝ) (Ω : Set Euclid3) (u : Euclid3 → ℝ) :
    gagliardoSqIntegral σ Ω u =
      ∫⁻ z : Euclid3 × Euclid3,
        ‖gagliardoDiffQuotient 3 σ 2 u z‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict Ω).prod (volume.restrict Ω)) := by rfl

/-- Pointwise squared norm of `gagliardoDiffQuotient 3 σ 2 u (x, y)`. -/
theorem enorm_gagliardoDiffQuotient_rpow_two (σ : ℝ) (u : Euclid3 → ℝ) (x y : Euclid3) :
    ‖gagliardoDiffQuotient 3 σ 2 u (x, y)‖ₑ ^ (2 : ℝ) =
      ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ (3 + 2 * σ) := by
  by_cases hxy : x = y
  · subst hxy
    simp [gagliardoDiffQuotient_apply]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hden_pos : 0 < ‖x - y‖ ^ (((3 : ℝ) + σ * 2) / 2) := Real.rpow_pos_of_pos hpos _
    rw [gagliardoDiffQuotient_apply]
    dsimp only
    rw [Nat.cast_ofNat, Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hden_pos,
      ENNReal.ofReal_div_of_pos hden_pos, ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
      ← Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.rpow_mul,
      ofReal_norm]
    congr 2
    ring

/-- Relation between `gagliardoSeminorm` and `gagliardoSqIntegral`. -/
theorem gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral (σ : ℝ) (Ω : Set Euclid3)
    (u : Euclid3 → ℝ) :
    gagliardoSeminorm 3 σ 2 Ω volume u ^ (2 : ℝ) = gagliardoSqIntegral σ Ω u := by
  rw [gagliardoSeminorm_apply, eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul,
    gagliardoSqIntegral_apply]
  norm_num

/-- Square-root formula for `gagliardoSeminorm` in terms of `gagliardoSqIntegral`. -/
theorem gagliardoSeminorm_eq_gagliardoSqIntegral_rpow_half (σ : ℝ) (Ω : Set Euclid3)
    (u : Euclid3 → ℝ) :
    gagliardoSeminorm 3 σ 2 Ω volume u = gagliardoSqIntegral σ Ω u ^ ((2 : ℝ)⁻¹) := by
  rw [gagliardoSeminorm_apply, eLpNorm'_eq_lintegral_eNorm, gagliardoSqIntegral_apply, one_div]

/-- Finiteness equivalence between `gagliardoSqIntegral` and `gagliardoSeminorm`. -/
theorem gagliardoSqIntegral_lt_top_iff (σ : ℝ) (Ω : Set Euclid3) (u : Euclid3 → ℝ) :
    gagliardoSqIntegral σ Ω u < ⊤ ↔ gagliardoSeminorm 3 σ 2 Ω volume u < ⊤ := by
  rw [← gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral]
  exact ⟨fun h ↦ by
    by_contra htop
    have heq : gagliardoSeminorm 3 σ 2 Ω volume u = ⊤ := top_le_iff.mp (not_lt.mp htop)
    rw [heq, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact lt_irrefl ⊤ h,
    fun h ↦ ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne⟩

/-- Real square identity `(gagliardoSeminorm ...).toReal ^ 2 = (gagliardoSqIntegral ...).toReal`.
-/
theorem gagliardoSeminorm_toReal_sq_eq (σ : ℝ) (Ω : Set Euclid3) (u : Euclid3 → ℝ) :
    (gagliardoSeminorm 3 σ 2 Ω volume u).toReal ^ 2 = (gagliardoSqIntegral σ Ω u).toReal := by
  rw [← gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral, ENNReal.rpow_two, ENNReal.toReal_pow]

/-- Almost-everywhere congruence of `gagliardoSqIntegral`. -/
theorem gagliardoSqIntegral_congr_ae (σ : ℝ) {Ω : Set Euclid3} {u v : Euclid3 → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    gagliardoSqIntegral σ Ω u = gagliardoSqIntegral σ Ω v := by
  rw [gagliardoSqIntegral_apply, gagliardoSqIntegral_apply]
  refine lintegral_congr_ae ?_
  have h1 := Measure.quasiMeasurePreserving_fst (μ := volume.restrict Ω) (ν := volume.restrict Ω)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω) (ν := volume.restrict Ω)
  filter_upwards [h1.ae h, h2.ae h] with z hz1 hz2
  simp only [gagliardoDiffQuotient_apply, hz1, hz2]

/-- Domain monotonicity of `gagliardoSqIntegral`. -/
theorem gagliardoSqIntegral_mono_set (σ : ℝ) {Ω₁ Ω₂ : Set Euclid3} (h : Ω₁ ⊆ Ω₂)
    (u : Euclid3 → ℝ) :
    gagliardoSqIntegral σ Ω₁ u ≤ gagliardoSqIntegral σ Ω₂ u := by
  rw [gagliardoSqIntegral_apply, gagliardoSqIntegral_apply]
  exact lintegral_mono' (Measure.prod_mono (Measure.restrict_mono h le_rfl)
    (Measure.restrict_mono h le_rfl)) le_rfl

/-- Elementary quadratic inequality $(a + b)^2 \le 2(a^2 + b^2)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem ennreal_add_rpow_two_le (a b : ℝ≥0∞) :
    (a + b) ^ (2 : ℝ) ≤ 2 * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) := by
  simp only [ENNReal.rpow_two]
  by_cases ha : a = ⊤
  · subst ha; simp
  · by_cases hb : b = ⊤
    · subst hb; simp
    · lift a to NNReal using ha
      lift b to NNReal using hb
      norm_cast
      have h : ((a + b : NNReal) : ℝ) ^ 2 ≤ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
        push_cast; nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
      exact_mod_cast h

/-- Quadratic triangle inequality for `gagliardoSqIntegral`. -/
theorem gagliardoSqIntegral_add_le (σ : ℝ) (Ω : Set Euclid3) {u v : Euclid3 → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) (hv : AEMeasurable v (volume.restrict Ω)) :
    gagliardoSqIntegral σ Ω (u + v) ≤
      2 * gagliardoSqIntegral σ Ω u + 2 * gagliardoSqIntegral σ Ω v := by
  calc gagliardoSqIntegral σ Ω (u + v)
      = gagliardoSeminorm 3 σ 2 Ω volume (u + v) ^ (2 : ℝ) :=
        (gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral σ Ω (u + v)).symm
    _ ≤ (gagliardoSeminorm 3 σ 2 Ω volume u + gagliardoSeminorm 3 σ 2 Ω volume v) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (gagliardoSeminorm_two_add_le 3 σ Ω volume hu hv) (by norm_num)
    _ ≤ 2 * (gagliardoSeminorm 3 σ 2 Ω volume u ^ (2 : ℝ) +
          gagliardoSeminorm 3 σ 2 Ω volume v ^ (2 : ℝ)) := ennreal_add_rpow_two_le _ _
    _ = 2 * gagliardoSqIntegral σ Ω u + 2 * gagliardoSqIntegral σ Ω v := by
        rw [gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral,
          gagliardoSeminorm_rpow_two_eq_gagliardoSqIntegral, mul_add]

/-- Shift representation of `gagliardoSqIntegral` on $\mathbb{R}^3$. -/
theorem gagliardoSqIntegral_univ_eq_shift (σ : ℝ) {u : Euclid3 → ℝ} (hu : AEMeasurable u volume) :
    gagliardoSqIntegral σ univ u =
      ∫⁻ h : Euclid3, (∫⁻ x : Euclid3, ‖u (x + h) - u x‖ₑ ^ (2 : ℝ)) /
        ‖h‖ₑ ^ (3 + 2 * σ) := by
  rw [gagliardoSqIntegral_apply, Measure.restrict_univ]
  have h1 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Euclid3))
    (ν := (volume : Measure Euclid3))
  have h2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Euclid3))
    (ν := (volume : Measure Euclid3))
  have hae_dq : AEMeasurable (fun z : Euclid3 × Euclid3 ↦
      ‖gagliardoDiffQuotient 3 σ 2 u z‖ₑ ^ (2 : ℝ)) (volume.prod volume) := by
    have hsub : AEMeasurable (fun z : Euclid3 × Euclid3 ↦ u z.1 - u z.2) (volume.prod volume) :=
      (hu.comp_quasiMeasurePreserving h1).sub (hu.comp_quasiMeasurePreserving h2)
    have hden : Measurable fun z : Euclid3 × Euclid3 ↦ ‖z.1 - z.2‖ ^ (((3 : ℝ) + σ * 2) / 2) :=
      (measurable_fst.sub measurable_snd).norm.pow_const _
    have hrew : (fun z : Euclid3 × Euclid3 ↦ ‖gagliardoDiffQuotient 3 σ 2 u z‖ₑ ^ (2 : ℝ)) =
        fun z ↦ ‖(u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((3 : ℝ) + σ * 2) / 2)‖ₑ ^ (2 : ℝ) := by
      ext z; simp [gagliardoDiffQuotient_apply]
    rw [hrew]
    exact (hsub.div hden.aemeasurable).eNorm.pow_const _
  rw [lintegral_prod _ hae_dq]
  have hskew : MeasurePreserving (fun p : Euclid3 × Euclid3 ↦ (p.1, p.1 + p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (measurable_fst.add measurable_snd)
      (Eventually.of_forall fun x ↦ (measurePreserving_add_left volume x).map_eq)
  have hswap_meas : AEMeasurable (fun p : Euclid3 × Euclid3 ↦
      ‖u (p.1 + p.2) - u p.1‖ₑ ^ (2 : ℝ) / ‖p.2‖ₑ ^ (3 + 2 * σ)) (volume.prod volume) := by
    have hu_add : AEMeasurable (fun p : Euclid3 × Euclid3 ↦ u (p.1 + p.2)) (volume.prod volume) :=
      (hu.comp_quasiMeasurePreserving h2).comp_quasiMeasurePreserving hskew.quasiMeasurePreserving
    have hu_fst : AEMeasurable (fun p : Euclid3 × Euclid3 ↦ u p.1) (volume.prod volume) :=
      hu.comp_quasiMeasurePreserving h1
    have hden : Measurable fun p : Euclid3 × Euclid3 ↦ ‖p.2‖ₑ ^ (3 + 2 * σ) :=
      measurable_snd.eNorm.pow_const _
    exact ((hu_add.sub hu_fst).eNorm.pow_const _).div hden.aemeasurable
  calc ∫⁻ x : Euclid3, ∫⁻ y : Euclid3, ‖gagliardoDiffQuotient 3 σ 2 u (x, y)‖ₑ ^ (2 : ℝ)
      = ∫⁻ x : Euclid3, ∫⁻ h : Euclid3,
          ‖u (x + h) - u x‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ) := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_add_left_eq_self (fun y ↦ ‖gagliardoDiffQuotient 3 σ 2 u (x, y)‖ₑ ^ (2 : ℝ))
          x]
        refine lintegral_congr fun h ↦ ?_
        rw [enorm_gagliardoDiffQuotient_rpow_two, eNorm_sub_rev]
        have hsub : x - (x + h) = -h := by abel
        rw [hsub, eNorm_neg]
    _ = ∫⁻ h : Euclid3, ∫⁻ x : Euclid3,
          ‖u (x + h) - u x‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ) :=
        lintegral_lintegral_swap hswap_meas
    _ = ∫⁻ h : Euclid3, (∫⁻ x : Euclid3, ‖u (x + h) - u x‖ₑ ^ (2 : ℝ)) /
          ‖h‖ₑ ^ (3 + 2 * σ) := by
        refine lintegral_congr fun h ↦ ?_
        by_cases hh : h = 0
        · subst hh; simp
        · have hne0 : ‖h‖ₑ ≠ 0 := by simpa [eNorm_eq_zero] using hh
          have hpow_ne0 : ‖h‖ₑ ^ (3 + 2 * σ) ≠ 0 := by
            intro h0
            exact hne0 ((ENNReal.rpow_eq_zero_iff.mp h0).elim (fun h1 ↦ h1.1)
              (fun h2 ↦ absurd h2.1 eNorm_ne_top))
          have hinv_top : (‖h‖ₑ ^ (3 + 2 * σ))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hpow_ne0
          simp_rw [div_eq_mul_inv]
          exact lintegral_mul_const' _ _ hinv_top

/-! ### Part 2: Dyadic shell estimates and $C^1$ fractional embedding -/

private lemma finrank_euclid3_frac : Module.finrank ℝ Euclid3 = 3 :=
  finrank_euclideanSpace_fin

/-- Dyadic shell integral bound on the outer region $\{h \in \mathbb{R}^3 : R < \|h\|\}$ for
$\sigma > 0$ and $R > 0$. -/
theorem lintegral_outer_shift_le {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) :
    ∫⁻ h in {h : Euclid3 | R < ‖h‖}, (‖h‖ₑ ^ (3 + 2 * σ))⁻¹ ≤
      ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ) * (1 - (2 : ℝ) ^ (-2 * σ))⁻¹) *
        volume (ball (0 : Euclid3) 1) := by
  let S : ℕ → Set Euclid3 := fun k ↦
    {h : Euclid3 | R * (2 : ℝ) ^ k < ‖h‖ ∧ ‖h‖ ≤ R * (2 : ℝ) ^ (k + 1)}
  have hcov : {h : Euclid3 | R < ‖h‖} ⊆ ⋃ k : ℕ, S k := by
    intro h hh
    have hex : ∃ n : ℕ, ‖h‖ ≤ R * (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := exists_nat_gt (‖h‖ / R)
      refine ⟨n, ?_⟩
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : ‖h‖ / R < (2 : ℝ) ^ n := hn.trans h1
      linarith [(div_lt_iff₀ hR).mp h2]
    classical
    let m := Nat.find hex
    have hm_spec : ‖h‖ ≤ R * (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro h0
      have : ‖h‖ ≤ R := by simpa [h0] using hm_spec
      linarith [mem_ofPred.mp hh]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hmin : ¬ ‖h‖ ≤ R * (2 : ℝ) ^ k := Nat.find_min hex (show k < m by omega)
    rw [hk] at hm_spec
    exact mem_iUnion.mpr ⟨k, not_le.mp hmin, hm_spec⟩
  have h32 : 0 < 3 + 2 * σ := by linarith
  have hq_lt : (2 : ℝ) ^ (-2 * σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_pos : 0 < (2 : ℝ) ^ (-2 * σ) := Real.rpow_pos_of_pos (by norm_num) _
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-2 * σ) := sub_pos.mpr hq_lt
  have hstep : ∀ k : ℕ, ∫⁻ h in S k, (‖h‖ₑ ^ (3 + 2 * σ))⁻¹ ≤
      ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-2 * σ)) ^ k * volume (ball (0 : Euclid3) 1) := by
    intro k
    have hRk_pos : 0 < R * (2 : ℝ) ^ k := by positivity
    have hRk1_pos : 0 < R * (2 : ℝ) ^ (k + 1) := by positivity
    have hsub : S k ⊆ closedBall (0 : Euclid3) (R * (2 : ℝ) ^ (k + 1)) := fun h hh ↦ by
      rw [mem_closedBall, dist_zero_right]; exact hh.2
    have hbd : ∀ h ∈ S k, (‖h‖ₑ ^ (3 + 2 * σ))⁻¹ ≤
        (ENNReal.ofReal (R * (2 : ℝ) ^ k) ^ (3 + 2 * σ))⁻¹ := by
      intro h hh
      refine ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow ?_ h32.le)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hh.1.le
    calc ∫⁻ h in S k, (‖h‖ₑ ^ (3 + 2 * σ))⁻¹
        ≤ ∫⁻ _h in S k, (ENNReal.ofReal (R * (2 : ℝ) ^ k) ^ (3 + 2 * σ))⁻¹ :=
          setLIntegral_mono_ae' (by measurability) (Eventually.of_forall fun h hh ↦ hbd h hh)
      _ = (ENNReal.ofReal (R * (2 : ℝ) ^ k) ^ (3 + 2 * σ))⁻¹ * volume (S k) := by
          rw [setLIntegral_const]
      _ ≤ (ENNReal.ofReal (R * (2 : ℝ) ^ k) ^ (3 + 2 * σ))⁻¹ *
            volume (closedBall (0 : Euclid3) (R * (2 : ℝ) ^ (k + 1))) :=
          mul_le_mul_right (measure_mono hsub) _
      _ = (ENNReal.ofReal ((R * (2 : ℝ) ^ k) ^ (3 + 2 * σ)))⁻¹ *
            (ENNReal.ofReal ((R * (2 : ℝ) ^ (k + 1)) ^ (3 : ℕ)) *
              volume (ball (0 : Euclid3) 1)) := by
          rw [Measure.addHaar_closedBall volume (0 : Euclid3) hRk1_pos.le,
            finrank_euclid3_frac, ENNReal.ofReal_rpow_of_pos hRk_pos]
      _ = ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ)) *
            ENNReal.ofReal ((2 : ℝ) ^ (-2 * σ)) ^ k * volume (ball (0 : Euclid3) 1) := by
          rw [← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hRk_pos _),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_pos_of_pos hRk_pos _).le),
            ← ENNReal.ofReal_pow hq_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1 : (R * (2 : ℝ) ^ k) ^ (3 + 2 * σ) =
              R ^ (3 + 2 * σ) * ((2 : ℝ) ^ k) ^ (3 + 2 * σ) :=
            Real.mul_rpow hR.le (by positivity)
          have h2 : (R * (2 : ℝ) ^ (k + 1)) ^ (3 : ℕ) =
              R ^ (3 : ℝ) * ((2 : ℝ) ^ (3 : ℕ)) * ((2 : ℝ) ^ k) ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
              mul_pow, pow_succ (2 : ℝ) k, mul_pow]
            ring
          have h3 : (R ^ (3 + 2 * σ))⁻¹ * R ^ (3 : ℝ) = R ^ (-2 * σ) := by
            rw [← Real.rpow_neg hR.le, ← Real.rpow_add hR]; congr 1; ring
          have h4 : (((2 : ℝ) ^ k) ^ (3 + 2 * σ))⁻¹ * ((2 : ℝ) ^ k) ^ (3 : ℝ) =
              ((2 : ℝ) ^ (-2 * σ)) ^ k := by
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
              ← Real.rpow_add (by norm_num), ← Real.rpow_natCast _ k,
              ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [h1, h2, mul_inv]
          calc (R ^ (3 + 2 * σ))⁻¹ * (((2 : ℝ) ^ k) ^ (3 + 2 * σ))⁻¹ *
                (R ^ (3 : ℝ) * (2 : ℝ) ^ (3 : ℕ) * ((2 : ℝ) ^ k) ^ (3 : ℝ))
              = ((R ^ (3 + 2 * σ))⁻¹ * R ^ (3 : ℝ)) * (2 : ℝ) ^ (3 : ℕ) *
                  ((((2 : ℝ) ^ k) ^ (3 + 2 * σ))⁻¹ * ((2 : ℝ) ^ k) ^ (3 : ℝ)) := by ring
            _ = R ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ) * ((2 : ℝ) ^ (-2 * σ)) ^ k := by rw [h3, h4]
  calc ∫⁻ h in {h : Euclid3 | R < ‖h‖}, (‖h‖ₑ ^ (3 + 2 * σ))⁻¹
      ≤ ∫⁻ h in ⋃ k : ℕ, S k, (‖h‖ₑ ^ (3 + 2 * σ))⁻¹ := lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ h in S k, (‖h‖ₑ ^ (3 + 2 * σ))⁻¹ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-2 * σ)) ^ k * volume (ball (0 : Euclid3) 1)) :=
        tsum_le_tsum hstep
    _ = ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ)) *
          (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-2 * σ)) ^ k) * volume (ball (0 : Euclid3) 1) := by
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left]
        simp_rw [← mul_assoc]
        rw [ENNReal.tsum_mul_right, mul_assoc]
    _ = ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ) * (1 - (2 : ℝ) ^ (-2 * σ))⁻¹) *
          volume (ball (0 : Euclid3) 1) := by
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ hq_pos.le, ← ENNReal.ofReal_inv_of_pos h1q_pos,
          ← ENNReal.ofReal_mul (by positivity)]

/-- Outer-region Gagliardo integral bound in terms of the $L^2(\mathbb{R}^3)$ norm. -/
theorem lintegral_outer_gagliardo_le {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    {u : Euclid3 → ℝ} (hu : AEMeasurable u volume) :
    ∫⁻ h in {h : Euclid3 | R < ‖h‖},
        (∫⁻ x : Euclid3, ‖u (x + h) - u x‖ₑ ^ (2 : ℝ)) / ‖h‖ₑ ^ (3 + 2 * σ) ≤
      (4 * ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ) * (1 - (2 : ℝ) ^ (-2 * σ))⁻¹) *
        volume (ball (0 : Euclid3) 1)) * ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ) := by
  have hshift : ∀ h : Euclid3,
      ∫⁻ x : Euclid3, ‖u (x + h) - u x‖ₑ ^ (2 : ℝ) ≤ 4 * ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ) := by
    intro h
    have hu_h : AEMeasurable (fun x : Euclid3 ↦ ‖u (x + h)‖ₑ ^ (2 : ℝ)) volume :=
      (hu.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume h).quasiMeasurePreserving).eNorm.pow_const _
    calc ∫⁻ x : Euclid3, ‖u (x + h) - u x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x : Euclid3, 2 * (‖u (x + h)‖ₑ ^ (2 : ℝ) + ‖u x‖ₑ ^ (2 : ℝ)) := by
          refine lintegral_mono fun x ↦ ?_
          exact (ENNReal.rpow_le_rpow eNorm_sub_le (by norm_num)).trans
            (ennreal_add_rpow_two_le _ _)
      _ = 2 * ((∫⁻ x : Euclid3, ‖u (x + h)‖ₑ ^ (2 : ℝ)) + ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ)) := by
          rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num), lintegral_add_left' hu_h]
      _ = 4 * ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_add_right_eq_self (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) h]
          ring
  calc ∫⁻ h in {h : Euclid3 | R < ‖h‖},
          (∫⁻ x : Euclid3, ‖u (x + h) - u x‖ₑ ^ (2 : ℝ)) / ‖h‖ₑ ^ (3 + 2 * σ)
      ≤ ∫⁻ h in {h : Euclid3 | R < ‖h‖},
          (4 * ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ)) * (‖h‖ₑ ^ (3 + 2 * σ))⁻¹ := by
        refine setLIntegral_mono_ae' (by measurability) (Eventually.of_forall fun h _ ↦ ?_)
        rw [div_eq_mul_inv]
        exact mul_le_mul_left (hshift h) _
    _ = (4 * ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ)) *
          ∫⁻ h in {h : Euclid3 | R < ‖h‖}, (‖h‖ₑ ^ (3 + 2 * σ))⁻¹ := by
        have hm : Measurable fun h : Euclid3 ↦ (‖h‖ₑ ^ (3 + 2 * σ))⁻¹ :=
          (measurable_id.eNorm.pow_const _).inv
        exact lintegral_const_mul _ hm
    _ ≤ (4 * ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ)) *
          (ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ) * (1 - (2 : ℝ) ^ (-2 * σ))⁻¹) *
            volume (ball (0 : Euclid3) 1)) :=
        mul_le_mul_right (lintegral_outer_shift_le hσ hR) _
    _ = (4 * ENNReal.ofReal (R ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ) * (1 - (2 : ℝ) ^ (-2 * σ))⁻¹) *
          volume (ball (0 : Euclid3) 1)) * ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ) := by ring

/-- Dyadic shell integral bound on the inner region $\{h \in \mathbb{R}^3 : 0 < \|h\| \le R\}$
for $0 \le \sigma < 1$ and $R > 0$. -/
theorem lintegral_inner_shift_le {σ R : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hR : 0 < R) :
    ∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ R}, ‖h‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ) ≤
      ENNReal.ofReal (R ^ (2 - 2 * σ) * (2 : ℝ) ^ (3 + 2 * σ) *
        (1 - (2 : ℝ) ^ (-(2 - 2 * σ)))⁻¹) * volume (ball (0 : Euclid3) 1) := by
  let A : ℕ → Set Euclid3 := fun k ↦
    {h : Euclid3 | R * ((2 : ℝ) ^ (k + 1))⁻¹ < ‖h‖ ∧ ‖h‖ ≤ R * ((2 : ℝ) ^ k)⁻¹}
  have hcov : {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ R} ⊆ ⋃ k : ℕ, A k := by
    intro h hh
    have hex : ∃ n : ℕ, R * ((2 : ℝ) ^ n)⁻¹ < ‖h‖ := by
      obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖h‖)
      refine ⟨n, ?_⟩
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : R / ‖h‖ < (2 : ℝ) ^ n := hn.trans h1
      have h3 : R < ‖h‖ * (2 : ℝ) ^ n := by linarith [(div_lt_iff₀ hh.1).mp h2]
      calc R * ((2 : ℝ) ^ n)⁻¹ < (‖h‖ * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n)⁻¹ :=
            mul_lt_mul_of_pos_right h3 (by positivity)
        _ = ‖h‖ := by field_simp
    classical
    let m := Nat.find hex
    have hm_spec : R * ((2 : ℝ) ^ m)⁻¹ < ‖h‖ := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro h0
      have : R < ‖h‖ := by simpa [h0] using hm_spec
      linarith [hh.2]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hmin : ¬ R * ((2 : ℝ) ^ k)⁻¹ < ‖h‖ := Nat.find_min hex (show k < m by omega)
    rw [hk] at hm_spec
    exact mem_iUnion.mpr ⟨k, hm_spec, not_lt.mp hmin⟩
  have h32 : 0 < 3 + 2 * σ := by linarith
  have h2σ : 0 < 2 - 2 * σ := by linarith
  have hq_lt : (2 : ℝ) ^ (-(2 - 2 * σ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_pos : 0 < (2 : ℝ) ^ (-(2 - 2 * σ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-(2 - 2 * σ)) := sub_pos.mpr hq_lt
  have hstep : ∀ k : ℕ, ∫⁻ h in A k, ‖h‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ) ≤
      ENNReal.ofReal (R ^ (2 - 2 * σ) * (2 : ℝ) ^ (3 + 2 * σ)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-(2 - 2 * σ))) ^ k * volume (ball (0 : Euclid3) 1) := by
    intro k
    have hrk_pos : 0 < R * ((2 : ℝ) ^ k)⁻¹ := by positivity
    have hrk1_pos : 0 < R * ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
    have hsub : A k ⊆ closedBall (0 : Euclid3) (R * ((2 : ℝ) ^ k)⁻¹) := fun h hh ↦ by
      rw [mem_closedBall, dist_zero_right]; exact hh.2
    have hbd : ∀ h ∈ A k, ‖h‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ) ≤
        ENNReal.ofReal (R * ((2 : ℝ) ^ k)⁻¹) ^ (2 : ℝ) /
          ENNReal.ofReal (R * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (3 + 2 * σ) := by
      intro h hh
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul' ?_ (ENNReal.inv_le_inv.mpr ?_)
      · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hh.2
      · refine ENNReal.rpow_le_rpow ?_ h32.le
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hh.1.le
    calc ∫⁻ h in A k, ‖h‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ)
        ≤ ∫⁻ _h in A k, ENNReal.ofReal (R * ((2 : ℝ) ^ k)⁻¹) ^ (2 : ℝ) /
            ENNReal.ofReal (R * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (3 + 2 * σ) :=
          setLIntegral_mono_ae' (by measurability) (Eventually.of_forall fun h hh ↦ hbd h hh)
      _ = (ENNReal.ofReal (R * ((2 : ℝ) ^ k)⁻¹) ^ (2 : ℝ) /
            ENNReal.ofReal (R * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (3 + 2 * σ)) * volume (A k) := by
          rw [setLIntegral_const]
      _ ≤ (ENNReal.ofReal (R * ((2 : ℝ) ^ k)⁻¹) ^ (2 : ℝ) /
            ENNReal.ofReal (R * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (3 + 2 * σ)) *
            volume (closedBall (0 : Euclid3) (R * ((2 : ℝ) ^ k)⁻¹)) :=
          mul_le_mul_right (measure_mono hsub) _
      _ = ENNReal.ofReal ((R * ((2 : ℝ) ^ k)⁻¹) ^ (2 : ℝ)) /
            ENNReal.ofReal ((R * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (3 + 2 * σ)) *
            (ENNReal.ofReal ((R * ((2 : ℝ) ^ k)⁻¹) ^ (3 : ℕ)) *
              volume (ball (0 : Euclid3) 1)) := by
          rw [Measure.addHaar_closedBall volume (0 : Euclid3) hrk_pos.le, finrank_euclid3_frac,
            ENNReal.ofReal_rpow_of_pos hrk_pos, ENNReal.ofReal_rpow_of_pos hrk1_pos]
      _ = ENNReal.ofReal (R ^ (2 - 2 * σ) * (2 : ℝ) ^ (3 + 2 * σ)) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(2 - 2 * σ))) ^ k * volume (ball (0 : Euclid3) 1) := by
          rw [← mul_assoc]
          congr 1
          rw [div_eq_mul_inv,
            ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hrk1_pos _),
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hrk_pos _).le,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_pow hq_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow1 : (R * ((2 : ℝ) ^ k)⁻¹) ^ (2 : ℝ) * (R * ((2 : ℝ) ^ k)⁻¹) ^ (3 : ℕ) =
              R ^ (5 : ℝ) * (2 : ℝ) ^ (-(5 : ℝ) * (k : ℝ)) := by
            rw [Real.rpow_two, ← pow_add, show (2 : ℕ) + 3 = 5 by norm_num, mul_pow, inv_pow,
              ← Real.rpow_natCast R 5, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast _ 5,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
            congr 2; push_cast; ring
          have h2k1 : (((2 : ℝ) ^ (k + 1))⁻¹ ^ (3 + 2 * σ))⁻¹ =
              (2 : ℝ) ^ (3 + 2 * σ) * (2 : ℝ) ^ ((3 + 2 * σ) * (k : ℝ)) := by
            rw [Real.inv_rpow (by positivity), inv_inv, ← Real.rpow_natCast (2 : ℝ) (k + 1),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_add, Nat.cast_one]
            have hexp : ((k : ℝ) + 1) * (3 + 2 * σ) = (3 + 2 * σ) + (3 + 2 * σ) * (k : ℝ) := by
              ring
            rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have hpow2 : ((R * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (3 + 2 * σ))⁻¹ =
              R ^ (-(3 + 2 * σ)) * (2 : ℝ) ^ (3 + 2 * σ) *
                (2 : ℝ) ^ ((3 + 2 * σ) * (k : ℝ)) := by
            rw [Real.mul_rpow hR.le (by positivity), mul_inv, ← Real.rpow_neg hR.le, h2k1,
              mul_assoc]
          calc (R * ((2 : ℝ) ^ k)⁻¹) ^ (2 : ℝ) *
                ((R * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (3 + 2 * σ))⁻¹ *
                (R * ((2 : ℝ) ^ k)⁻¹) ^ (3 : ℕ)
              = ((R * ((2 : ℝ) ^ k)⁻¹) ^ (2 : ℝ) * (R * ((2 : ℝ) ^ k)⁻¹) ^ (3 : ℕ)) *
                  ((R * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (3 + 2 * σ))⁻¹ := by ring
            _ = (R ^ (5 : ℝ) * R ^ (-(3 + 2 * σ))) * (2 : ℝ) ^ (3 + 2 * σ) *
                  ((2 : ℝ) ^ (-(5 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ ((3 + 2 * σ) * (k : ℝ))) := by
                rw [hpow1, hpow2]; ring
            _ = R ^ (2 - 2 * σ) * (2 : ℝ) ^ (3 + 2 * σ) *
                  ((2 : ℝ) ^ (-(2 - 2 * σ))) ^ k := by
                have hexpR : (5 : ℝ) + -(3 + 2 * σ) = 2 - 2 * σ := by ring
                have hexp2 : -(5 : ℝ) * (k : ℝ) + (3 + 2 * σ) * (k : ℝ) =
                    -(2 - 2 * σ) * (k : ℝ) := by ring
                rw [← Real.rpow_add hR, hexpR, ← Real.rpow_add (by norm_num), hexp2,
                  ← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
  calc ∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ R}, ‖h‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ)
      ≤ ∫⁻ h in ⋃ k : ℕ, A k, ‖h‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ) := lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ h in A k, ‖h‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ) := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal (R ^ (2 - 2 * σ) * (2 : ℝ) ^ (3 + 2 * σ)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(2 - 2 * σ))) ^ k * volume (ball (0 : Euclid3) 1)) :=
        tsum_le_tsum hstep
    _ = ENNReal.ofReal (R ^ (2 - 2 * σ) * (2 : ℝ) ^ (3 + 2 * σ)) *
          (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(2 - 2 * σ))) ^ k) *
            volume (ball (0 : Euclid3) 1) := by
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left]
        simp_rw [← mul_assoc]
        rw [ENNReal.tsum_mul_right, mul_assoc]
    _ = ENNReal.ofReal (R ^ (2 - 2 * σ) * (2 : ℝ) ^ (3 + 2 * σ) *
          (1 - (2 : ℝ) ^ (-(2 - 2 * σ)))⁻¹) * volume (ball (0 : Euclid3) 1) := by
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ hq_pos.le, ← ENNReal.ofReal_inv_of_pos h1q_pos,
          ← ENNReal.ofReal_mul (by positivity)]

/-- Pointwise Hilbert-Schmidt bound $\|Df(x)\|_e^2 \le \sum_{j=0}^2 |\partial_j f(x)|_e^2$. -/
theorem enorm_fderiv_sq_le_sum_partialDerivReal (u : Euclid3 → ℝ) (x : Euclid3) :
    ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ≤ ∑ j : Fin 3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ) := by
  let L := fderiv ℝ u x
  have hbound : ‖L‖ ^ 2 ≤ ∑ j : Fin 3, (partialDerivReal j u x) ^ 2 := by
    have hnorm_le : ‖L‖ ≤ Real.sqrt (∑ j : Fin 3, (partialDerivReal j u x) ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun v ↦ ?_
      have hv_eq : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
        ext i
        simp [Pi.single_apply]
      have hLv : L v = ∑ j : Fin 3, v j * partialDerivReal j u x := by
        conv_lhs => rw [hv_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, partialDerivReal_apply]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
        (fun j ↦ v j) (fun j ↦ partialDerivReal j u x)
      have hv_sq : ∑ j : Fin 3, (v j) ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [← hLv, hv_sq] at hcs
      have hsq : ‖L v‖ ^ 2 ≤
          (Real.sqrt (∑ j : Fin 3, (partialDerivReal j u x) ^ 2) * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _), Real.norm_eq_abs,
          sq_abs]
        linarith
      nlinarith [norm_nonneg (L v),
        mul_nonneg (Real.sqrt_nonneg (∑ j : Fin 3, (partialDerivReal j u x) ^ 2)) (norm_nonneg v)]
    calc ‖L‖ ^ 2 ≤ (Real.sqrt (∑ j : Fin 3, (partialDerivReal j u x) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = ∑ j : Fin 3, (partialDerivReal j u x) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  calc ENNReal.ofReal (‖L‖ ^ 2)
      ≤ ENNReal.ofReal (∑ j : Fin 3, (partialDerivReal j u x) ^ 2) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = ∑ j : Fin 3, ENNReal.ofReal ((partialDerivReal j u x) ^ 2) :=
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _
    _ = ∑ j : Fin 3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs]

/-- Fractional $H^\sigma(\mathbb{R}^3)$ bound for $C^1$ functions in terms of $L^2$ norms of $u$
and $\nabla u$. -/
theorem gagliardoSqIntegral_univ_le_of_contDiff_one {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Euclid3 → ℝ, ContDiff ℝ 1 u →
      gagliardoSqIntegral σ univ u ≤
        C * ((∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ)) +
          ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ)) := by
  let V₁ : ℝ≥0∞ := volume (ball (0 : Euclid3) 1)
  have hV₁_ne : V₁ ≠ ⊤ := measure_ball_lt_top.ne
  let C_out : ℝ≥0∞ := 4 * ENNReal.ofReal
    ((1 : ℝ) ^ (-2 * σ) * (2 : ℝ) ^ (3 : ℕ) * (1 - (2 : ℝ) ^ (-2 * σ))⁻¹) * V₁
  let C_in : ℝ≥0∞ := ENNReal.ofReal
    ((1 : ℝ) ^ (2 - 2 * σ) * (2 : ℝ) ^ (3 + 2 * σ) * (1 - (2 : ℝ) ^ (-(2 - 2 * σ)))⁻¹) * V₁
  let C : ℝ≥0∞ := max C_out C_in
  have hC_ne : C ≠ ⊤ := max_ne_top (by finiteness) (by finiteness)
  refine ⟨C, hC_ne, fun u hu ↦ ?_⟩
  rw [gagliardoSqIntegral_univ_eq_shift σ hu.continuous.aemeasurable]
  let F : Euclid3 → ℝ≥0∞ := fun h ↦
    (∫⁻ x : Euclid3, ‖u (x + h) - u x‖ₑ ^ (2 : ℝ)) / ‖h‖ₑ ^ (3 + 2 * σ)
  have hsplit : ∫⁻ h : Euclid3, F h ≤
      (∫⁻ h in {h : Euclid3 | (1 : ℝ) < ‖h‖}, F h) +
      (∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}, F h) := by
    have hcov : univ ⊆ {h : Euclid3 | (1 : ℝ) < ‖h‖} ∪
        {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)} ∪ {(0 : Euclid3)} := by
      intro h _
      by_cases h0 : h = 0
      · exact Or.inr (mem_singleton_iff.mpr h0)
      · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
        by_cases h1 : (1 : ℝ) < ‖h‖
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr ⟨hpos, not_lt.mp h1⟩)
    calc ∫⁻ h : Euclid3, F h
        = ∫⁻ h in univ, F h := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ h in ({h : Euclid3 | (1 : ℝ) < ‖h‖} ∪
            {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)} ∪ {(0 : Euclid3)}), F h :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ h in ({h : Euclid3 | (1 : ℝ) < ‖h‖} ∪
            {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}), F h) +
          (∫⁻ h in {(0 : Euclid3)}, F h) := lintegral_union_le _ _ _
      _ = ∫⁻ h in ({h : Euclid3 | (1 : ℝ) < ‖h‖} ∪
            {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}), F h := by
          rw [Measure.restrict_eq_zero.mpr (measure_singleton 0), lintegral_zero_measure, add_zero]
      _ ≤ (∫⁻ h in {h : Euclid3 | (1 : ℝ) < ‖h‖}, F h) +
          (∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}, F h) := lintegral_union_le _ _ _
  have hout : ∫⁻ h in {h : Euclid3 | (1 : ℝ) < ‖h‖}, F h ≤
      C_out * ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ) :=
    lintegral_outer_gagliardo_le hσ0 zero_lt_one hu.continuous.aemeasurable
  have hin : ∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}, F h ≤
      C_in * ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ) := by
    have hgrad_le : ∫⁻ x : Euclid3, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ≤
        ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ) := by
      have hm : ∀ j : Fin 3, Measurable fun x : Euclid3 ↦ ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ) :=
        fun j ↦ (((hu.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).eNorm.measurable.pow_const _)
      calc ∫⁻ x : Euclid3, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x : Euclid3, ∑ j : Fin 3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ) :=
            lintegral_mono fun x ↦ enorm_fderiv_sq_le_sum_partialDerivReal u x
        _ = ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ) :=
            lintegral_finsetSum _ fun j _ ↦ hm j
    calc ∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)}, F h
        ≤ ∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)},
            (‖h‖ₑ ^ (2 : ℝ) * ∫⁻ x : Euclid3, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ)) /
              ‖h‖ₑ ^ (3 + 2 * σ) := by
          refine setLIntegral_mono_ae' (by measurability) (Eventually.of_forall fun h _ ↦ ?_)
          exact ENNReal.div_le_div_right (hu.lintegral_enorm_comp_add_sub_rpow_le one_le_two h) _
      _ = (∫⁻ x : Euclid3, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ)) *
            ∫⁻ h in {h : Euclid3 | 0 < ‖h‖ ∧ ‖h‖ ≤ (1 : ℝ)},
              ‖h‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ) := by
          have hrew : ∀ h : Euclid3,
              (‖h‖ₑ ^ (2 : ℝ) * ∫⁻ x : Euclid3, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ)) / ‖h‖ₑ ^ (3 + 2 * σ) =
              (∫⁻ x : Euclid3, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ)) *
                (‖h‖ₑ ^ (2 : ℝ) / ‖h‖ₑ ^ (3 + 2 * σ)) := fun h ↦ by
            rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          simp_rw [hrew]
          exact lintegral_const_mul _ (by measurability)
      _ ≤ (∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ)) * C_in :=
          mul_le_mul' hgrad_le (lintegral_inner_shift_le hσ0.le hσ1 zero_lt_one)
      _ = C_in * ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ) := mul_comm _ _
  calc ∫⁻ h : Euclid3, F h
      ≤ (C_out * ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ)) +
          C_in * ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ) :=
        hsplit.trans (add_le_add hout hin)
    _ ≤ (C * ∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ)) +
          C * ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ) :=
        add_le_add (mul_le_mul_left (le_max_left _ _) _) (mul_le_mul_left (le_max_right _ _) _)
    _ = C * ((∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ)) +
          ∑ j : Fin 3, ∫⁻ x : Euclid3, ‖partialDerivReal j u x‖ₑ ^ (2 : ℝ)) := (mul_add _ _ _).symm

/-! ### Part 3: Sobolev embedding $H^1(\mathbb{R}^3) \hookrightarrow H^\sigma(\mathbb{R}^3)$ -/

/-- Unshifted Euclidean mollifier $f \star K_t$ on $\mathbb{R}^3$. -/
private def euclidMollify (t : ℝ) (f : Euclid3 → ℝ) : Euclid3 → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] steinScaledKernel t

/-- Smoothness of `euclidMollify t f` for $f \in L^2(\mathbb{R}^3)$ and $t > 0$. -/
private lemma contDiff_euclidMollify {t : ℝ} (ht : 0 < t) {f : Euclid3 → ℝ}
    (hf : MemLp f 2 volume) : ContDiff ℝ ∞ (euclidMollify t f) :=
  (hasCompactSupport_steinScaledKernel ht).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (hf.locallyIntegrable one_le_two) (contDiff_steinScaledKernel t)

/-- Partial derivatives commute with `euclidMollify` for weak derivatives on $\mathbb{R}^3$. -/
private lemma partialDerivReal_euclidMollify {t : ℝ} (ht : 0 < t) {u g : Euclid3 → ℝ}
    {j : Fin 3} (hu : MemLp u 2 volume) (hw : HasMultiIndexWeakDeriv univ (unitMultiIndex j) u g) :
    partialDerivReal j (euclidMollify t u) = euclidMollify t g := by
  ext x
  have hK_cd := contDiff_steinScaledKernel t
  have hK_cs := hasCompactSupport_steinScaledKernel ht
  rw [partialDerivReal_apply, euclidMollify,
    hK_cs.fderiv_convolution_right_apply (ContinuousLinearMap.mul ℝ ℝ)
      (hu.locallyIntegrable one_le_two) (hK_cd.of_le (by simp)) x (EuclideanSpace.single j 1)]
  rw [euclidMollify, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  let ψ : Euclid3 → ℝ := fun y ↦ steinScaledKernel t (x - y)
  have hψ_cd : ContDiff ℝ ∞ ψ := hK_cd.comp (contDiff_const.sub contDiff_id)
  have hψ_cs : HasCompactSupport ψ := hK_cs.comp_homeomorph (Homeomorph.subLeft x)
  have hψ_test : IsSmoothCompactSupportedOn univ ψ :=
    ⟨hψ_cs, hψ_cd, subset_univ _⟩
  have hψ_deriv : ∀ y : Euclid3,
      partialDerivReal j ψ y = -fderiv ℝ (steinScaledKernel t) (x - y)
        (EuclideanSpace.single j 1) := by
    intro y
    rw [partialDerivReal_apply]
    have hsub : HasFDerivAt (fun z : Euclid3 ↦ x - z)
        (-(ContinuousLinearMap.id ℝ Euclid3)) y := by
      simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
    have hcomp : HasFDerivAt ψ
        ((fderiv ℝ (steinScaledKernel t) (x - y)).comp (-(ContinuousLinearMap.id ℝ Euclid3))) y :=
      ((hK_cd.differentiable (by simp)) (x - y)).hasFDerivAt.comp y hsub
    rw [hcomp.fderiv]
    simp
  have hweak := hw.2.2 ψ hψ_test
  simp only [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex,
    multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul] at hweak
  have hrew : (fun y ↦ u y * fderiv ℝ (steinScaledKernel t) (x - y) (EuclideanSpace.single j 1)) =
      fun y ↦ -(u y * partialDerivReal j ψ y) := by
    ext y; rw [hψ_deriv y]; ring
  rw [hrew, integral_neg, hweak, neg_neg, convolution_def]
  rfl

/-- Pointwise Jensen bound for `∫ g * K_t` against a nonnegative probability kernel `K_t`. -/
private lemma enorm_integral_kernel_sq_le {t : ℝ} (ht : 0 < t) {g : Euclid3 → ℝ}
    (h1 : Integrable (fun y ↦ |g y| * steinScaledKernel t y) volume)
    (h2 : Integrable (fun y ↦ (g y) ^ 2 * steinScaledKernel t y) volume) :
    ‖∫ y : Euclid3, g y * steinScaledKernel t y‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
  have hK_cd := (contDiff_steinScaledKernel t).continuous
  have hK_cs := hasCompactSupport_steinScaledKernel ht
  have hK_nn := steinScaledKernel_nonneg ht
  have hK_int : ∫ w : Euclid3, steinScaledKernel t w = 1 := integral_steinScaledKernel ht
  have hK_int' : Integrable (steinScaledKernel t) volume :=
    hK_cd.integrable_of_hasCompactSupport hK_cs (μ := volume)
  have hcs_real : (∫ y : Euclid3, g y * steinScaledKernel t y) ^ 2 ≤
      ∫ y : Euclid3, (g y) ^ 2 * steinScaledKernel t y := by
    have habs : |∫ y : Euclid3, g y * steinScaledKernel t y| ≤
        ∫ y : Euclid3, |g y| * steinScaledKernel t y := by
      calc |∫ y : Euclid3, g y * steinScaledKernel t y|
          ≤ ∫ y : Euclid3, |g y * steinScaledKernel t y| := abs_integral_le_integral_abs
        _ = ∫ y : Euclid3, |g y| * steinScaledKernel t y := by
            congr 1; ext y; rw [abs_mul, abs_of_nonneg (hK_nn y)]
    let A : ℝ := ∫ y : Euclid3, |g y| * steinScaledKernel t y
    have hquad : 0 ≤ ∫ y : Euclid3, (|g y| - A) ^ 2 * steinScaledKernel t y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hK_nn y)
    have h1a : Integrable (fun y ↦ (2 * A) * (|g y| * steinScaledKernel t y)) volume :=
      h1.const_mul (2 * A)
    have h12 : Integrable (fun y ↦ (g y) ^ 2 * steinScaledKernel t y -
        (2 * A) * (|g y| * steinScaledKernel t y)) volume := h2.sub h1a
    have h3a : Integrable (fun y ↦ A ^ 2 * steinScaledKernel t y) volume :=
      hK_int'.const_mul (A ^ 2)
    have hexp : (fun y ↦ (|g y| - A) ^ 2 * steinScaledKernel t y) =
        fun y ↦ ((g y) ^ 2 * steinScaledKernel t y -
          (2 * A) * (|g y| * steinScaledKernel t y)) + A ^ 2 * steinScaledKernel t y := by
      ext y; rw [sub_sq, sq_abs]; ring
    rw [hexp, integral_add h12 h3a, integral_sub h2 h1a, integral_const_mul, integral_const_mul,
      hK_int, mul_one] at hquad
    have hsq_le : A ^ 2 ≤ ∫ y : Euclid3, (g y) ^ 2 * steinScaledKernel t y := by
      dsimp only [A] at hquad ⊢; nlinarith
    calc (∫ y : Euclid3, g y * steinScaledKernel t y) ^ 2
        = |∫ y : Euclid3, g y * steinScaledKernel t y| ^ 2 := (sq_abs _).symm
      _ ≤ A ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ ∫ y : Euclid3, (g y) ^ 2 * steinScaledKernel t y := hsq_le
  rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  calc ENNReal.ofReal ((∫ y : Euclid3, g y * steinScaledKernel t y) ^ 2)
      ≤ ENNReal.ofReal (∫ y : Euclid3, (g y) ^ 2 * steinScaledKernel t y) :=
        ENNReal.ofReal_le_ofReal hcs_real
    _ = ∫⁻ y : Euclid3, ENNReal.ofReal ((g y) ^ 2 * steinScaledKernel t y) :=
        ofReal_integral_eq_lintegral_ofReal h2
          (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (hK_nn y))
    _ = ∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nn y), ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs, mul_comm]

/-- Young $L^2$ contraction for `euclidMollify t f` on $\mathbb{R}^3$. -/
private lemma lintegral_enorm_euclidMollify_sq_le {t : ℝ} (ht : 0 < t) {f : Euclid3 → ℝ}
    (hf : MemLp f 2 volume) :
    ∫⁻ x : Euclid3, ‖euclidMollify t f x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ x : Euclid3, ‖f x‖ₑ ^ (2 : ℝ) := by
  have hK_cd := (contDiff_steinScaledKernel t).continuous
  have hK_cs := hasCompactSupport_steinScaledKernel ht
  have hK_nn := steinScaledKernel_nonneg ht
  have hK_int : ∫ w : Euclid3, steinScaledKernel t w = 1 := integral_steinScaledKernel ht
  have hcs_pt : ∀ x : Euclid3,
      ‖euclidMollify t f x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ * ‖f (x - y)‖ₑ ^ (2 : ℝ) := by
    intro x
    have hrew : euclidMollify t f x = ∫ y : Euclid3, f (x - y) * steinScaledKernel t y := by
      rw [euclidMollify, convolution_def]
      simp only [ContinuousLinearMap.mul_apply']
      rw [← integral_sub_left_eq_self (fun w ↦ f w * steinScaledKernel t (x - w)) volume x]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp)
    rw [hrew]
    have hF_shift : MemLp (fun y ↦ f (x - y)) 2 volume :=
      hf.comp_measurePreserving (volume.measurePreserving_sub_left x)
    have hK_lp : MemLp (steinScaledKernel t) 2 volume := hK_cd.memLp_of_hasCompactSupport hK_cs
    have h1 : Integrable (fun y ↦ |f (x - y)| * steinScaledKernel t y) volume :=
      hF_shift.norm.integrable_mul hK_lp
    have h2 : Integrable (fun y ↦ (f (x - y)) ^ 2 * steinScaledKernel t y) volume := by
      obtain ⟨C, hC⟩ := hK_cs.exists_bound_of_continuousOn hK_cd.continuousOn
      refine Integrable.mono' (hF_shift.integrable_sq.const_mul (max C 0))
        ((hF_shift.aestronglyMeasurable.pow 2).mul hK_cd.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hK_nn y)]
      have hKy : steinScaledKernel t y ≤ max C 0 := by
        by_cases hy : y ∈ tsupport (steinScaledKernel t)
        · have hle : |steinScaledKernel t y| ≤ C := by simpa [Real.norm_eq_abs] using hC y hy
          exact (le_abs_self _).trans (hle.trans (le_max_left _ _))
        · rw [image_eq_zero_of_notMem_tsupport hy]; exact le_max_right _ _
      exact (mul_le_mul_of_nonneg_left hKy (sq_nonneg _)).trans_eq (mul_comm _ _)
    exact enorm_integral_kernel_sq_le ht h1 h2
  have hskew : MeasurePreserving (fun p : Euclid3 × Euclid3 ↦ (p.1 - p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
    have h1 : MeasurePreserving (fun p : Euclid3 × Euclid3 ↦ (p.1, p.2 - p.1))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (measurable_snd.sub measurable_fst)
        (Eventually.of_forall fun y ↦ (measurePreserving_sub_right volume y).map_eq)
    exact (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap
  have hm_prod : AEMeasurable (fun p : Euclid3 × Euclid3 ↦
      ‖steinScaledKernel t p.2‖ₑ * ‖f (p.1 - p.2)‖ₑ ^ (2 : ℝ)) (volume.prod volume) := by
    have hK_m : Measurable fun p : Euclid3 × Euclid3 ↦ ‖steinScaledKernel t p.2‖ₑ :=
      (hK_cd.comp continuous_snd).eNorm.measurable
    have hf_m : AEMeasurable (fun p : Euclid3 × Euclid3 ↦ f (p.1 - p.2)) (volume.prod volume) :=
      (hf.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving hskew.quasiMeasurePreserving
    exact hK_m.aemeasurable.mul (hf_m.eNorm.pow_const _)
  have hker_one : ∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal
      (hK_cd.integrable_of_hasCompactSupport hK_cs (μ := volume)) (Eventually.of_forall hK_nn)
    rw [hK_int, ENNReal.ofReal_one] at h1
    rw [h1]
    exact lintegral_congr fun y ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nn y)]
  calc ∫⁻ x : Euclid3, ‖euclidMollify t f x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x : Euclid3, ∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ * ‖f (x - y)‖ₑ ^ (2 : ℝ) :=
        lintegral_mono hcs_pt
    _ = ∫⁻ y : Euclid3, ∫⁻ x : Euclid3, ‖steinScaledKernel t y‖ₑ * ‖f (x - y)‖ₑ ^ (2 : ℝ) :=
        lintegral_lintegral_swap hm_prod
    _ = ∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ * ∫⁻ x : Euclid3, ‖f x‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top,
          lintegral_sub_right_eq_self (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)) y]
    _ = (∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ) * ∫⁻ x : Euclid3, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_mul_const _ hK_cd.eNorm.measurable
    _ = ∫⁻ x : Euclid3, ‖f x‖ₑ ^ (2 : ℝ) := by rw [hker_one, one_mul]

/-- Strong $L^2(\mathbb{R}^3)$ convergence `euclidMollify t u → u` as $t \to 0^+$. -/
private lemma tendsto_eLpNorm_euclidMollify_sub {u : Euclid3 → ℝ} (hu : MemLp u 2 volume) :
    Tendsto (fun n : ℕ ↦ eLpNorm (euclidMollify ((n : ℝ) + 1)⁻¹ u - u) 2 volume) atTop (𝓝 0) := by
  have htend_add := hu.tendsto_eLpNorm_comp_add_sub (by norm_num) ENNReal.ofNat_ne_top
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hnhds : Iio ε ∈ 𝓝 (0 : ℝ≥0∞) := Iio_mem_nhds hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (htend_add hnhds)
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  let t : ℝ := ((n : ℝ) + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  have ht_lt : t < δ := by
    have h1 : δ⁻¹ < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    calc t = ((n : ℝ) + 1)⁻¹ := rfl
      _ < (δ⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hδ_pos) h1
      _ = δ := inv_inv δ
  have hK_cd := (contDiff_steinScaledKernel t).continuous
  have hK_cs := hasCompactSupport_steinScaledKernel ht_pos
  have hK_nn := steinScaledKernel_nonneg ht_pos
  have hK_int : ∫ w : Euclid3, steinScaledKernel t w = 1 := integral_steinScaledKernel ht_pos
  have hpt : ∀ x : Euclid3,
      ‖euclidMollify t u x - u x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ * ‖u (x - y) - u x‖ₑ ^ (2 : ℝ) := by
    intro x
    have hu_sh : MemLp (fun y ↦ u (x - y)) 2 volume :=
      hu.comp_measurePreserving (volume.measurePreserving_sub_left x)
    have hK_int' : Integrable (steinScaledKernel t) volume :=
      hK_cd.integrable_of_hasCompactSupport hK_cs (μ := volume)
    have hrew : euclidMollify t u x - u x =
        ∫ y : Euclid3, (u (x - y) - u x) * steinScaledKernel t y := by
      have h1 : euclidMollify t u x = ∫ y : Euclid3, u (x - y) * steinScaledKernel t y := by
        rw [euclidMollify, convolution_def]
        simp only [ContinuousLinearMap.mul_apply']
        rw [← integral_sub_left_eq_self (fun w ↦ u w * steinScaledKernel t (x - w)) volume x]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp)
      have hi1 : Integrable (fun y ↦ u (x - y) * steinScaledKernel t y) volume :=
        hu_sh.integrable_mul (hK_cd.memLp_of_hasCompactSupport (p := 2) hK_cs)
      have hi2 : Integrable (fun y ↦ u x * steinScaledKernel t y) volume :=
        hK_int'.const_mul (u x)
      rw [h1, show (fun y ↦ (u (x - y) - u x) * steinScaledKernel t y) =
        fun y ↦ u (x - y) * steinScaledKernel t y - u x * steinScaledKernel t y from by
          ext y; ring, integral_sub hi1 hi2, integral_const_mul, hK_int, mul_one]
    rw [hrew]
    have h1 : Integrable (fun y ↦ |u (x - y) - u x| * steinScaledKernel t y) volume := by
      have h1a : Integrable (fun y ↦ |u (x - y)| * steinScaledKernel t y) volume :=
        hu_sh.norm.integrable_mul (hK_cd.memLp_of_hasCompactSupport (p := 2) hK_cs)
      have h1b : Integrable (fun y ↦ |u x| * steinScaledKernel t y) volume :=
        hK_int'.const_mul |u x|
      refine Integrable.mono' (h1a.add h1b)
        (((hu_sh.aestronglyMeasurable.sub aestronglyMeasurable_const).norm).mul
          hK_cd.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hK_nn y)]
      have htri : |u (x - y) - u x| ≤ |u (x - y)| + |u x| := abs_sub _ _
      simp only [Pi.add_apply]
      nlinarith [hK_nn y]
    have h2 : Integrable (fun y ↦ (u (x - y) - u x) ^ 2 * steinScaledKernel t y) volume := by
      obtain ⟨C, hC⟩ := hK_cs.exists_bound_of_continuousOn hK_cd.continuousOn
      have h2a : Integrable (fun y ↦ (2 * max C 0) * (u (x - y)) ^ 2) volume :=
        hu_sh.integrable_sq.const_mul _
      have h2b : Integrable (fun y ↦ (2 * (u x) ^ 2) * steinScaledKernel t y) volume :=
        hK_int'.const_mul _
      refine Integrable.mono' (h2a.add h2b)
        (((hu_sh.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2).mul
          hK_cd.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hK_nn y)]
      have hKy : steinScaledKernel t y ≤ max C 0 := by
        by_cases hy : y ∈ tsupport (steinScaledKernel t)
        · have hle : |steinScaledKernel t y| ≤ C := by simpa [Real.norm_eq_abs] using hC y hy
          exact (le_abs_self _).trans (hle.trans (le_max_left _ _))
        · rw [image_eq_zero_of_notMem_tsupport hy]; exact le_max_right _ _
      have hsq : (u (x - y) - u x) ^ 2 ≤ 2 * (u (x - y)) ^ 2 + 2 * (u x) ^ 2 := by
        nlinarith [sq_nonneg (u (x - y) + u x)]
      have hstep1 : (u (x - y) - u x) ^ 2 * steinScaledKernel t y ≤
          (2 * (u (x - y)) ^ 2 + 2 * (u x) ^ 2) * steinScaledKernel t y :=
        mul_le_mul_of_nonneg_right hsq (hK_nn y)
      have hstep2 : 2 * (u (x - y)) ^ 2 * steinScaledKernel t y ≤
          2 * max C 0 * (u (x - y)) ^ 2 := by
        nlinarith [sq_nonneg (u (x - y)), hKy]
      simp only [Pi.add_apply]
      linarith
    exact enorm_integral_kernel_sq_le ht_pos h1 h2
  have hskew : MeasurePreserving (fun p : Euclid3 × Euclid3 ↦ (p.1 - p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
    have h1 : MeasurePreserving (fun p : Euclid3 × Euclid3 ↦ (p.1, p.2 - p.1))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (measurable_snd.sub measurable_fst)
        (Eventually.of_forall fun y ↦ (measurePreserving_sub_right volume y).map_eq)
    exact (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap
  have hm_prod : AEMeasurable (fun p : Euclid3 × Euclid3 ↦
      ‖steinScaledKernel t p.2‖ₑ * ‖u (p.1 - p.2) - u p.1‖ₑ ^ (2 : ℝ)) (volume.prod volume) := by
    have hK_m : Measurable fun p : Euclid3 × Euclid3 ↦ ‖steinScaledKernel t p.2‖ₑ :=
      (hK_cd.comp continuous_snd).eNorm.measurable
    have hu1 : AEMeasurable (fun p : Euclid3 × Euclid3 ↦ u (p.1 - p.2)) (volume.prod volume) :=
      (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving hskew.quasiMeasurePreserving
    have hu2 : AEMeasurable (fun p : Euclid3 × Euclid3 ↦ u p.1) (volume.prod volume) :=
      hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    exact hK_m.aemeasurable.mul ((hu1.sub hu2).eNorm.pow_const _)
  have hker_one : ∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal
      (hK_cd.integrable_of_hasCompactSupport hK_cs (μ := volume)) (Eventually.of_forall hK_nn)
    rw [hK_int, ENNReal.ofReal_one] at h1
    rw [h1]
    exact lintegral_congr fun y ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nn y)]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hlint_le : ∫⁻ x : Euclid3, ‖euclidMollify t u x - u x‖ₑ ^ (2 : ℝ) ≤ ε ^ (2 : ℝ) := by
    calc ∫⁻ x : Euclid3, ‖euclidMollify t u x - u x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x : Euclid3, ∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ * ‖u (x - y) - u x‖ₑ ^ (2 : ℝ) :=
          lintegral_mono hpt
      _ = ∫⁻ y : Euclid3, ∫⁻ x : Euclid3, ‖steinScaledKernel t y‖ₑ * ‖u (x - y) - u x‖ₑ ^ (2 : ℝ) :=
          lintegral_lintegral_swap hm_prod
      _ ≤ ∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ * ε ^ (2 : ℝ) := by
          refine lintegral_mono fun y ↦ ?_
          rw [lintegral_const_mul' _ _ eNorm_ne_top]
          by_cases hy : ‖y‖ ≤ t
          · refine mul_le_mul_right ?_ _
            have hball : (-y) ∈ ball (0 : Euclid3) δ := by
              rw [mem_ball, dist_zero_right, norm_neg]
              exact hy.trans_lt ht_lt
            have heLp_lt : eLpNorm (fun x ↦ u (x + -y) - u x) 2 volume < ε := hδ hball
            have hasm_y : AEStronglyMeasurable (fun x ↦ u (x + -y) - u x) volume :=
              (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
                (measurePreserving_add_right volume (-y)).quasiMeasurePreserving).sub
                hu.aestronglyMeasurable
            have hsq_eq : ∫⁻ x : Euclid3, ‖u (x - y) - u x‖ₑ ^ (2 : ℝ) =
                (eLpNorm (fun x ↦ u (x + -y) - u x) 2 volume) ^ (2 : ℝ) := by
              have hrew_sub : (fun x : Euclid3 ↦ ‖u (x - y) - u x‖ₑ ^ (2 : ℝ)) =
                  fun x ↦ ‖u (x + -y) - u x‖ₑ ^ (2 : ℝ) := by ext x; rw [sub_eq_add_neg x y]
              rw [hrew_sub, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
                ENNReal.ofNat_ne_top hasm_y, h2, ← ENNReal.rpow_mul]; norm_num
            rw [hsq_eq]
            exact ENNReal.rpow_le_rpow heLp_lt.le (by norm_num)
          · rw [steinScaledKernel_eq_zero_of_norm_gt ht_pos (not_le.mp hy), eNorm_zero, zero_mul,
              zero_mul]
      _ = (∫⁻ y : Euclid3, ‖steinScaledKernel t y‖ₑ) * ε ^ (2 : ℝ) :=
          lintegral_mul_const _ hK_cd.eNorm.measurable
      _ = ε ^ (2 : ℝ) := by rw [hker_one, one_mul]
  have hasm_sub : AEStronglyMeasurable (euclidMollify t u - u) volume :=
    (contDiff_euclidMollify ht_pos hu).continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hasm_sub, h2]
  calc (∫⁻ x : Euclid3, ‖euclidMollify t u x - u x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (ε ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hlint_le (by norm_num)
    _ = ε := by rw [← ENNReal.rpow_mul]; norm_num

/-- Sobolev embedding $H^1(\mathbb{R}^3) \hookrightarrow H^\sigma(\mathbb{R}^3)$ for
$\sigma \in (0, 1)$. -/
theorem gagliardoSqIntegral_univ_le_of_hasRealSobolevJetOn_one {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : Euclid3 → ℝ) (U : multiIndicesLe 3 1 → Euclid3 → ℝ),
      HasRealSobolevJetOn univ 1 u U →
      gagliardoSqIntegral σ univ u ≤
        C * ((∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ)) +
          ∑ j : Fin 3, ∫⁻ x : Euclid3,
            ‖U ⟨unitMultiIndex j, mem_multiIndicesLe.mpr (by simp)⟩ x‖ₑ ^ (2 : ℝ)) := by
  obtain ⟨C, hC_ne, hC1⟩ := gagliardoSqIntegral_univ_le_of_contDiff_one hσ0 hσ1
  refine ⟨C, hC_ne, fun u U hjet ↦ ?_⟩
  obtain ⟨hjet_all, _⟩ := hasRealSobolevJetOn_iff.mp hjet
  have hu_lp : MemLp u 2 volume := by
    simpa [Measure.restrict_univ] using hjet.memLp
  let un : ℕ → Euclid3 → ℝ := fun n ↦ euclidMollify ((n : ℝ) + 1)⁻¹ u
  have ht_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun n ↦ inv_pos.mpr (by positivity)
  have hmeas : TendstoInMeasure volume un atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (tendsto_eLpNorm_euclidMollify_sub hu_lp)
  obtain ⟨ns, _, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  let F : ℕ → Euclid3 × Euclid3 → ℝ≥0∞ := fun i z ↦
    ‖gagliardoDiffQuotient 3 σ 2 (un (ns i)) z‖ₑ ^ (2 : ℝ)
  let G : Euclid3 × Euclid3 → ℝ≥0∞ := fun z ↦
    ‖gagliardoDiffQuotient 3 σ 2 u z‖ₑ ^ (2 : ℝ)
  have hF_meas : ∀ i, AEMeasurable (F i) (volume.prod volume) := fun i ↦ by
    have hcont : Continuous (un (ns i)) := (contDiff_euclidMollify (ht_pos (ns i)) hu_lp).continuous
    have hsub : Measurable fun z : Euclid3 × Euclid3 ↦ un (ns i) z.1 - un (ns i) z.2 :=
      (hcont.comp continuous_fst).measurable.sub (hcont.comp continuous_snd).measurable
    have hden : Measurable fun z : Euclid3 × Euclid3 ↦ ‖z.1 - z.2‖ ^ (((3 : ℝ) + σ * 2) / 2) :=
      (measurable_fst.sub measurable_snd).norm.pow_const _
    have hrew : F i = fun z : Euclid3 × Euclid3 ↦
        ‖(un (ns i) z.1 - un (ns i) z.2) / ‖z.1 - z.2‖ ^ (((3 : ℝ) + σ * 2) / 2)‖ₑ ^ (2 : ℝ) := by
      ext z; simp [F, gagliardoDiffQuotient_apply]
    rw [hrew]
    exact ((hsub.div hden).eNorm.pow_const _).aemeasurable
  have hlim_ae : ∀ᵐ z ∂(volume.prod volume), G z = liminf (fun i ↦ F i z) atTop := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Euclid3))
      (ν := (volume : Measure Euclid3))
    have h2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Euclid3))
      (ν := (volume : Measure Euclid3))
    filter_upwards [h1.ae hns_ae, h2.ae hns_ae] with z hz1 hz2
    have hsub : Tendsto (fun i ↦ gagliardoDiffQuotient 3 σ 2 (un (ns i)) z) atTop
        (𝓝 (gagliardoDiffQuotient 3 σ 2 u z)) := by
      simp only [gagliardoDiffQuotient_apply]
      exact (hz1.sub hz2).div_const _
    have hpow : Tendsto (fun i ↦ F i z) atTop (𝓝 (G z)) :=
      ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
        (continuous_eNorm.tendsto _)).comp hsub
    exact hpow.liminf_eq.symm
  have hbound_i : ∀ i : ℕ, ∫⁻ z : Euclid3 × Euclid3, F i z ∂(volume.prod volume) ≤
      C * ((∫⁻ x : Euclid3, ‖u x‖ₑ ^ (2 : ℝ)) +
        ∑ j : Fin 3, ∫⁻ x : Euclid3,
          ‖U ⟨unitMultiIndex j, mem_multiIndicesLe.mpr (by simp)⟩ x‖ₑ ^ (2 : ℝ)) := by
    intro i
    have hcd_i : ContDiff ℝ 1 (un (ns i)) :=
      (contDiff_euclidMollify (ht_pos (ns i)) hu_lp).of_le (by simp)
    have h1 := hC1 (un (ns i)) hcd_i
    rw [gagliardoSqIntegral_apply, Measure.restrict_univ] at h1
    refine h1.trans (mul_le_mul_right (add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_)) C)
    · exact lintegral_enorm_euclidMollify_sq_le (ht_pos (ns i)) hu_lp
    · let ej : multiIndicesLe 3 1 := ⟨unitMultiIndex j, mem_multiIndicesLe.mpr (by simp)⟩
      have hUej_lp : MemLp (U ej) 2 volume := by
        simpa [Measure.restrict_univ] using (hjet_all ej).2
      rw [partialDerivReal_euclidMollify (ht_pos (ns i)) hu_lp (hjet_all ej).1]
      exact lintegral_enorm_euclidMollify_sq_le (ht_pos (ns i)) hUej_lp
  rw [gagliardoSqIntegral_apply, Measure.restrict_univ, lintegral_congr_ae hlim_ae]
  exact (lintegral_liminf_le' hF_meas).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hbound_i).frequently)

end SteinGagliardo

end MeasureTheory
