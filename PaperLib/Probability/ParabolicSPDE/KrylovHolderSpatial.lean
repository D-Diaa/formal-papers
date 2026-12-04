module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import PaperLib.Probability.ParabolicSPDE.KrylovMollifier
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Probability.ParabolicSPDE.KrylovBesselCalculus
import PaperLib.Probability.ParabolicSPDE.KrylovMartingaleBDG
import PaperLib.Probability.ParabolicSPDE.KrylovParabolicMorrey
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spatial Modulus, Mollification, and Convolution Helpers for Krylov's Embedding

Provides the reusable analytic and measure-theoretic building blocks for the pure-proof in Lean with
standard axioms of
`ProbabilityTheory.krylov_parabolic_sobolev_holder`:
1. Elementary `ℝ≥0∞` power inequalities, measurable representatives, Bessel-kernel measurability,
   and time-window Tonelli / convolution bounds for both drift and stochastic-integral terms.
2. Spatial $L^p$ increment modulus of order $s \in (0, 1)$ from a Bessel-potential lift
   $v = G_s * g$ with $g \in L^p(\Omega \times (0, T] \times \mathbb{R}^d)$.
3. Smooth radial spatial mollification error $\|v - v * \eta_\varepsilon\|_{L^p}^p \le
   C_x \varepsilon^{p s}$.

## Main declarations

* `ProbabilityTheory.lintegral_drift_conv_rpow_le`: space-time drift convolution bound.
* `ProbabilityTheory.lintegral_stoch_conv_rpow_le`: space-time stochastic convolution bound.
* `ProbabilityTheory.spatial_modulus_of_besselPotentialLift`: spatial $L^p$ modulus of order $s$.
* `ProbabilityTheory.mollification_error_of_spatial_modulus`: radial mollification error bound.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal Laplacian NNReal Topology

namespace ProbabilityTheory

/-! ### Elementary `ℝ≥0∞` power, measurability, and time-window helpers -/

section AuxBounds

/-- Quasi-subadditivity `(a + b)^p ≤ 2^p (a^p + b^p)` in `ℝ≥0∞` for `0 ≤ p`. -/
theorem ennreal_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow h1 hp
    _ = 2 ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

/-- Four-term `ℝ≥0∞` power inequality `(a + b + c + d)^p ≤ 4^p (a^p + b^p + c^p + d^p)`. -/
theorem ennreal_add_four_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b c d : ℝ≥0∞) :
    (a + b + c + d) ^ p ≤ (4 : ℝ≥0∞) ^ p * (a ^ p + b ^ p + c ^ p + d ^ p) := by
  have h24 : (2 : ℝ≥0∞) ^ p * (2 : ℝ≥0∞) ^ p = (4 : ℝ≥0∞) ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp]; norm_num
  have h1 := ennreal_add_rpow_le hp (a + b) (c + d)
  have h2 := ennreal_add_rpow_le hp a b
  have h3 := ennreal_add_rpow_le hp c d
  calc (a + b + c + d) ^ p
      = ((a + b) + (c + d)) ^ p := by rw [add_assoc]
    _ ≤ 2 ^ p * ((a + b) ^ p + (c + d) ^ p) := h1
    _ ≤ 2 ^ p * (2 ^ p * (a ^ p + b ^ p) + 2 ^ p * (c ^ p + d ^ p)) := by gcongr
    _ = (2 ^ p * 2 ^ p) * (a ^ p + b ^ p + c ^ p + d ^ p) := by ring
    _ = 4 ^ p * (a ^ p + b ^ p + c ^ p + d ^ p) := by rw [h24]

/-- Four-term extended-norm power inequality in `ℝ`. -/
theorem enorm_add_four_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b c d : ℝ) :
    ‖a + b + c + d‖ₑ ^ p ≤
      (4 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p + ‖c‖ₑ ^ p + ‖d‖ₑ ^ p) := by
  have htri : ‖a + b + c + d‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ + ‖c‖ₑ + ‖d‖ₑ :=
    calc ‖a + b + c + d‖ₑ
        ≤ ‖a + b + c‖ₑ + ‖d‖ₑ := eNorm_add_le _ _
      _ ≤ (‖a + b‖ₑ + ‖c‖ₑ) + ‖d‖ₑ := add_le_add (eNorm_add_le _ _) le_rfl
      _ ≤ ‖a‖ₑ + ‖b‖ₑ + ‖c‖ₑ + ‖d‖ₑ :=
        add_le_add (add_le_add (eNorm_add_le _ _) le_rfl) le_rfl
  exact (ENNReal.rpow_le_rpow htri hp).trans (ennreal_add_four_rpow_le hp _ _ _ _)

/-- Extracts a strictly measurable representative from a jointly `AEStronglyMeasurable` field on
`ℝ≥0 × Ω × ℝ^d` that agrees a.e. in the `P → nnvolume → volume` iterated order. -/
theorem ae_mk_of_aestronglyMeasurable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [SFinite P]
    {F : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : AEStronglyMeasurable F (nnvolume.prod (P.prod volume))) :
    ∃ F' : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) → ℝ,
      StronglyMeasurable F' ∧
      ∀ᵐ ω ∂P, ∀ᵐ r ∂nnvolume, ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume,
        F (r, ω, z) = F' (r, ω, z) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F' : ℝ≥0 × Ω × E → ℝ := hF.mk F
  refine ⟨F', hF.stronglyMeasurable_mk, ?_⟩
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Ω) (β := ℝ≥0) (γ := E)).symm
      (P.prod (nnvolume.prod volume)) ((P.prod nnvolume).prod volume) :=
    (measurePreserving_prodAssoc P nnvolume volume).symm
  have h2 : MeasurePreserving (Prod.map Prod.swap (id : E → E))
      ((P.prod nnvolume).prod volume) ((nnvolume.prod P).prod volume) :=
    (Measure.measurePreserving_swap (μ := P) (ν := nnvolume)).prod (MeasurePreserving.id volume)
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ≥0) (β := Ω) (γ := E))
      ((nnvolume.prod P).prod volume) (nnvolume.prod (P.prod volume)) :=
    measurePreserving_prodAssoc nnvolume P volume
  have hae : ∀ᵐ q ∂(P.prod (nnvolume.prod volume)),
      F (q.2.1, q.1, q.2.2) = F' (q.2.1, q.1, q.2.2) :=
    ((h3.comp h2).comp h1).quasiMeasurePreserving.ae hF.ae_eq_mk
  exact (Measure.ae_ae_of_ae_prod hae).mono fun ω hω ↦ Measure.ae_ae_of_ae_prod hω

/-- Sequence version of `ae_mk_of_aestronglyMeasurable` for `ℕ`-indexed noise fields. -/
theorem ae_mk_seq_of_aestronglyMeasurable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [SFinite P]
    {G : ℕ → ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ∀ k : ℕ, AEStronglyMeasurable (G k) (nnvolume.prod (P.prod volume))) :
    ∃ G' : ℕ → ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ k : ℕ, StronglyMeasurable (G' k)) ∧
      ∀ᵐ ω ∂P, ∀ᵐ r ∂nnvolume, ∀ k : ℕ, ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume,
        G k (r, ω, z) = G' k (r, ω, z) := by
  choose G' hG'_sm hG'_ae using fun k ↦ ae_mk_of_aestronglyMeasurable (hG k)
  refine ⟨G', hG'_sm, ?_⟩
  filter_upwards [ae_all_iff.mpr hG'_ae] with ω hω
  exact ae_all_iff.mpr hω

/-- Strict measurability of `besselKernel s` on any real inner product space. -/
theorem measurable_besselKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (s : ℝ) :
    Measurable (besselKernel (E := E) s) := by
  have h1 : Measurable (fun p : ℝ × E ↦ p.1 ^ (s / 2 - 1) * Real.exp (-p.1)) :=
    (measurable_fst.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_fst.neg)
  have h2 : Measurable (fun p : ℝ × E ↦ TauCeti.heatKernel p.1 p.2) := by
    have heq : (fun p : ℝ × E ↦ TauCeti.heatKernel p.1 p.2) = fun p : ℝ × E ↦
        (4 * Real.pi * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) := funext fun p ↦ TauCeti.heatKernel_apply p.1 p.2
    rw [heq]
    exact ((measurable_const.mul measurable_fst).pow_const _).mul
      (Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
          (measurable_const.mul measurable_fst)))
  have hsm : StronglyMeasurable (fun x : E ↦
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) :=
    (h1.mul h2).stronglyMeasurable.integral_prod_left'
  exact measurable_const.mul hsm.measurable

/-- Strict measurability of `besselPotentialOp s φ` whenever `φ` is measurable. -/
theorem measurable_besselPotentialOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) {φ : E → ℝ} (hφ : Measurable φ) :
    Measurable (besselPotentialOp s φ) := by
  have hprod : StronglyMeasurable (fun q : E × E ↦ besselKernel s (q.1 - q.2) * φ q.2) :=
    (((measurable_besselKernel (E := E) s).comp (measurable_fst.sub measurable_snd)).mul
      (hφ.comp measurable_snd)).stronglyMeasurable
  exact hprod.integral_prod_right'.measurable

/-- Joint measurability of `(r, ω, x) ↦ ∫⁻ z, ‖K (x - z)‖ₑ * ‖F' (r, ω, z)‖ₑ`. -/
theorem measurable_conv_enorm {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K)
    {F' : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) → ℝ} (hF' : Measurable F') :
    Measurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ z : EuclideanSpace ℝ (Fin d), ‖K (q.2.2 - z)‖ₑ * ‖F' (q.1, q.2.1, z)‖ₑ ∂volume) :=
  (((hK.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub
    measurable_snd)).eNorm).mul
    ((hF'.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd))).eNorm)).lintegral_prod_right'

/-- Joint measurability of the `ℓ²`-squared convolution sum
`(r, ω, x) ↦ ∑' k, (∫⁻ z, ‖K (x - z)‖ₑ * ‖G' k (r, ω, z)‖ₑ) ^ 2`. -/
private lemma measurable_tsum_conv_enorm {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K)
    {G' : ℕ → ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) → ℝ} (hG' : ∀ k, Measurable (G' k)) :
    Measurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦
      ∑' k : ℕ, (∫⁻ z : EuclideanSpace ℝ (Fin d),
        ‖K (q.2.2 - z)‖ₑ * ‖G' k (q.1, q.2.1, z)‖ₑ ∂volume) ^ (2 : ℝ)) :=
  Measurable.tsum fun k ↦ (measurable_conv_enorm hK (hG' k)).pow_const (2 : ℝ)

/-- Joint measurability in `(t, x)` of `∫⁻ ω, (∫⁻ r in (t, t + τ], G r ω x)^q ∂P`. -/
theorem measurable_lintegral_Ioc_rpow {E : Type*} [MeasurableSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [SFinite P]
    {τ : ℝ≥0} {q : ℝ} {G : ℝ≥0 → Ω → E → ℝ≥0∞}
    (hG : Measurable (fun u : ℝ≥0 × Ω × E ↦ G u.1 u.2.1 u.2.2)) :
    Measurable (fun p : ℝ≥0 × E ↦
      ∫⁻ ω, (∫⁻ r in Ioc p.1 (p.1 + τ), G r ω p.2 ∂nnvolume) ^ q ∂P) := by
  have hset : MeasurableSet {u : ((ℝ≥0 × E) × Ω) × ℝ≥0 | u.2 ∈ Ioc u.1.1.1 (u.1.1.1 + τ)} :=
    (measurableSet_lt (measurable_fst.comp (measurable_fst.comp measurable_fst))
      measurable_snd).inter
      (measurableSet_le measurable_snd
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).add measurable_const))
  have hind : Measurable (fun u : ((ℝ≥0 × E) × Ω) × ℝ≥0 ↦
      {v : ((ℝ≥0 × E) × Ω) × ℝ≥0 | v.2 ∈ Ioc v.1.1.1 (v.1.1.1 + τ)}.indicator
        (fun v ↦ G v.2 v.1.2 v.1.1.2) u) :=
    (hG.comp (measurable_snd.prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_fst))))).indicator hset
  have hinner : Measurable (fun w : (ℝ≥0 × E) × Ω ↦
      (∫⁻ r in Ioc w.1.1 (w.1.1 + τ), G r w.2 w.1.2 ∂nnvolume) ^ q) := by
    have heq : (fun w : (ℝ≥0 × E) × Ω ↦
        ∫⁻ r in Ioc w.1.1 (w.1.1 + τ), G r w.2 w.1.2 ∂nnvolume) =
        fun w ↦ ∫⁻ r, {v : ((ℝ≥0 × E) × Ω) × ℝ≥0 | v.2 ∈ Ioc v.1.1.1 (v.1.1.1 + τ)}.indicator
          (fun v ↦ G v.2 v.1.2 v.1.1.2) (w, r) ∂nnvolume := by
      ext ⟨⟨t, x⟩, ω⟩
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Ioc t (t + τ) <;>
        simp only [Set.indicator, Set.mem_ofPred_eq, hr, ↓reduceIte]
    refine Measurable.pow_const ?_ q
    rw [heq]
    exact hind.lintegral_prod_right'
  exact hinner.lintegral_prod_right'

/-- Right time-shift monotonicity for `nnvolume` on `(0, T - τ]`. -/
theorem setLIntegral_add_right_Ioc_le {T τ : ℝ≥0} (hτT : τ ≤ T)
    {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), F (t + τ) ∂nnvolume ≤
      ∫⁻ u in Ioc (0 : ℝ≥0) T, F u ∂nnvolume := by
  calc ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), F (t + τ) ∂nnvolume
      = ∫⁻ t, (Ioc (0 : ℝ≥0) (T - τ)).indicator (fun t ↦ F (τ + t)) t ∂nnvolume := by
        rw [show (fun t ↦ F (t + τ)) = (fun t ↦ F (τ + t)) from funext fun t ↦ by rw [add_comm],
          ← lintegral_indicator measurableSet_Ioc]
    _ ≤ ∫⁻ t, (Ioc (0 : ℝ≥0) T).indicator F (τ + t) ∂nnvolume := by
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : t ∈ Ioc (0 : ℝ≥0) (T - τ)
        · have hmem : τ + t ∈ Ioc (0 : ℝ≥0) T :=
            ⟨lt_of_lt_of_le ht.1 le_add_self, by
              rw [add_comm]; exact add_le_of_le_tsub_right_of_le hτT ht.2⟩
          rw [indicator_of_mem ht, indicator_of_mem hmem]
        · rw [indicator_of_notMem ht]; exact zero_le (a := _)
    _ = ∫⁻ u in Ici τ, (Ioc (0 : ℝ≥0) T).indicator F u ∂nnvolume :=
        (lintegral_nnvolume_Ici τ (hF.indicator measurableSet_Ioc)).symm
    _ ≤ ∫⁻ u, (Ioc (0 : ℝ≥0) T).indicator F u ∂nnvolume := setLIntegral_le_lintegral _ _
    _ = ∫⁻ u in Ioc (0 : ℝ≥0) T, F u ∂nnvolume := lintegral_indicator measurableSet_Ioc _

/-- Tonelli sliding-window bound on `(0, T - τ]`:
`∫⁻ t in (0, T - τ], ∫⁻ r in (t, t + τ], F r ≤ τ * ∫⁻ r in (0, T], F r`. -/
theorem lintegral_time_window_le {T τ : ℝ≥0} (hτT : τ ≤ T)
    {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ r in Ioc t (t + τ), F r ∂nnvolume ∂nnvolume ≤
      (τ : ℝ≥0∞) * ∫⁻ r in Ioc (0 : ℝ≥0) T, F r ∂nnvolume := by
  let S : Set (ℝ≥0 × ℝ≥0) := {p : ℝ≥0 × ℝ≥0 | p.1 < p.2 ∧ p.2 ≤ p.1 + τ}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
  let G : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun t r ↦ S.indicator (fun p ↦ F p.2) (t, r)
  have hG : Measurable (Function.uncurry G) := (hF.comp measurable_snd).indicator hS
  have hrew : ∀ t ∈ Ioc (0 : ℝ≥0) (T - τ),
      ∫⁻ r in Ioc t (t + τ), F r ∂nnvolume = ∫⁻ r in Ioc (0 : ℝ≥0) T, G t r ∂nnvolume := by
    intro t ht
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : r ∈ Ioc t (t + τ)
    · have hrT : r ∈ Ioc (0 : ℝ≥0) T :=
        ⟨lt_trans ht.1 hr.1, hr.2.trans (add_le_of_le_tsub_right_of_le hτT ht.2)⟩
      have hmem : (t, r) ∈ S := hr
      rw [indicator_of_mem hr, indicator_of_mem hrT]
      simp only [G, indicator_of_mem hmem]
    · by_cases hrT : r ∈ Ioc (0 : ℝ≥0) T
      · have hnot : (t, r) ∉ S := hr
        rw [indicator_of_notMem hr, indicator_of_mem hrT]
        simp only [G, indicator_of_notMem hnot]
      · rw [indicator_of_notMem hr, indicator_of_notMem hrT]
  calc ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ r in Ioc t (t + τ), F r ∂nnvolume ∂nnvolume
      = ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ r in Ioc (0 : ℝ≥0) T, G t r ∂nnvolume ∂nnvolume :=
        setLIntegral_congr_fun measurableSet_Ioc hrew
    _ = ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), G t r ∂nnvolume ∂nnvolume :=
        lintegral_lintegral_swap hG.aemeasurable
    _ ≤ ∫⁻ r in Ioc (0 : ℝ≥0) T, (τ : ℝ≥0∞) * F r ∂nnvolume := by
        refine setLIntegral_mono' measurableSet_Ioc fun r _ ↦ ?_
        calc ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), G t r ∂nnvolume
            ≤ ∫⁻ t, G t r ∂nnvolume := setLIntegral_le_lintegral _ _
          _ ≤ ∫⁻ t in Ico (r - τ) r, F r ∂nnvolume := by
              rw [← lintegral_indicator measurableSet_Ico]
              refine lintegral_mono fun t ↦ ?_
              by_cases hmem : (t, r) ∈ S
              · have ht_co : t ∈ Ico (r - τ) r :=
                  ⟨tsub_le_iff_right.mpr hmem.2, hmem.1⟩
                simp only [G, indicator_of_mem hmem, indicator_of_mem ht_co, le_rfl]
              · simp only [G, indicator_of_notMem hmem, zero_le]
          _ = nnvolume (Ico (r - τ) r) * F r := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ (τ : ℝ≥0∞) * F r := by
              rw [TauCeti.nnvolume_Ico]
              refine mul_le_mul_of_nonneg_right ?_ (zero_le (a := _))
              exact ENNReal.coe_le_coe.mpr tsub_tsub_le
    _ = (τ : ℝ≥0∞) * ∫⁻ r in Ioc (0 : ℝ≥0) T, F r ∂nnvolume :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- Translation equivariance of `besselPotentialOp s (Δ (mollifierTest E ε x))`. -/
theorem besselPotentialOp_laplacian_mollifierTest {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s ε : ℝ} (x z : E) :
    besselPotentialOp s (Δ (KrylovBessel.mollifierTest E ε x)) z =
      besselPotentialOp s (Δ (KrylovBessel.mollifier E ε)) (x - z) := by
  have hη_even : ∀ w : E, KrylovBessel.mollifier E ε (-w) = KrylovBessel.mollifier E ε w :=
    KrylovBessel.mollifier_neg E ε
  have hΔeven : ∀ u : E, Δ (KrylovBessel.mollifier E ε) (-u) =
      Δ (KrylovBessel.mollifier E ε) u := fun u ↦ by
    have hneg : (fun w : E ↦ KrylovBessel.mollifier E ε ((-1 : ℝ) • w)) =
        KrylovBessel.mollifier E ε := funext fun w ↦ by rw [neg_one_smul]; exact hη_even w
    have h := congrFun (laplacian_comp_smul_right (-1 : ℝ) (KrylovBessel.mollifier E ε)) u
    rw [hneg] at h
    simpa only [neg_one_sq, one_smul, neg_one_smul] using h.symm
  have hΔ : ∀ y : E, Δ (KrylovBessel.mollifierTest E ε x) y =
      Δ (KrylovBessel.mollifier E ε) (x - y) := fun y ↦ by
    have hfun : KrylovBessel.mollifierTest E ε x = fun w ↦ KrylovBessel.mollifier E ε (w + (-x)) :=
      funext fun w ↦ by
        simp only [KrylovBessel.mollifierTest_apply]
        rw [← hη_even (x - w)]; congr 1; abel
    rw [hfun, laplacian_comp_add_right (KrylovBessel.mollifier E ε) (-x)]
    dsimp only
    rw [show y + (-x) = -(x - y) by abel, hΔeven (x - y)]
  rw [besselPotentialOp_def, besselPotentialOp_def,
    ← integral_sub_left_eq_self
      (fun y : E ↦ besselKernel s (z - y) * Δ (KrylovBessel.mollifierTest E ε x) y) volume x]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [hΔ (x - w), sub_sub_cancel, show z - (x - w) = -((x - z) - w) by abel, besselKernel_neg]

/-- Abstract Tonelli swap `∫⁻ x, ∫⁻ ω, ∫⁻ r in (t, t + τ], G r ω x` to
`∫⁻ ω, ∫⁻ r in (t, t + τ], ∫⁻ x, G r ω x`. -/
private lemma lintegral_swap_x_ω_r {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [SFinite P]
    {t τ : ℝ≥0} {G : ℝ≥0 → Ω → E → ℝ≥0∞}
    (hG : Measurable (fun q : ℝ≥0 × Ω × E ↦ G q.1 q.2.1 q.2.2)) :
    (∫⁻ x : E, ∫⁻ ω, ∫⁻ r in Ioc t (t + τ), G r ω x ∂nnvolume ∂P ∂μ) =
      ∫⁻ ω, ∫⁻ r in Ioc t (t + τ), ∫⁻ x : E, G r ω x ∂μ ∂nnvolume ∂P := by
  have hm1 : Measurable (Function.uncurry fun x ω ↦
      ∫⁻ r in Ioc t (t + τ), G r ω x ∂nnvolume) :=
    (hG.comp (measurable_snd.prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_fst)))).lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun x ω ↦ ∫⁻ r in Ioc t (t + τ), G r ω x ∂nnvolume)
    hm1.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  have hm2 : Measurable (Function.uncurry fun x r ↦ G r ω x) :=
    hG.comp (measurable_snd.prodMk ((measurable_const (a := ω)).prodMk measurable_fst))
  exact lintegral_lintegral_swap (f := fun x r ↦ G r ω x) hm2.aemeasurable

/-- Abstract time-window Tonelli aggregation combining a slice bound
`∫⁻ x, G r ω x ≤ C * ∫⁻ z, N r ω z` with `lintegral_time_window_le`. -/
private lemma lintegral_window_mul_bound {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [SFinite P]
    {T τ : ℝ≥0} {q : ℝ} (hτT : τ ≤ T) (hq : 1 ≤ q) {C : ℝ≥0∞}
    {S : ℝ≥0 → Ω → E → ℝ≥0∞}
    (hS : Measurable (fun u : ℝ≥0 × Ω × E ↦ S u.1 u.2.1 u.2.2))
    {N : ℝ≥0 → Ω → E → ℝ≥0∞}
    (hN_sp : Measurable (fun u : ℝ≥0 × Ω ↦ ∫⁻ z : E, N u.1 u.2 z ∂μ))
    (hyoung : ∀ r ω, ∫⁻ x : E, S r ω x ^ q ∂μ ≤ C * ∫⁻ z : E, N r ω z ∂μ) :
    (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
      (∫⁻ r in Ioc t (t + τ), S r ω x ∂nnvolume) ^ q ∂P ∂μ ∂nnvolume) ≤
      (τ : ℝ≥0∞) ^ q * C *
        ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂P := by
  have hholder : ∀ t x ω,
      (∫⁻ r in Ioc t (t + τ), S r ω x ∂nnvolume) ^ q ≤
        (τ : ℝ≥0∞) ^ (q - 1) * ∫⁻ r in Ioc t (t + τ), S r ω x ^ q ∂nnvolume := fun t x ω ↦ by
    have h1 := lintegral_mul_rpow_le (μ := nnvolume.restrict (Ioc t (t + τ))) hq
      (K := fun _ ↦ (1 : ℝ≥0∞)) (F := fun r ↦ S r ω x) aemeasurable_const
      (hS.comp (measurable_id.prodMk (measurable_const (a := (ω, x))))).aemeasurable
    simpa only [one_mul, setLIntegral_const, TauCeti.nnvolume_Ioc, add_tsub_cancel_left] using h1
  have hτ_ne : (τ : ℝ≥0∞) ^ (q - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top
  have hstep1 : (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
        (∫⁻ r in Ioc t (t + τ), S r ω x ∂nnvolume) ^ q ∂P ∂μ ∂nnvolume) ≤
      (τ : ℝ≥0∞) ^ (q - 1) *
        ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ ω, ∫⁻ r in Ioc t (t + τ),
          ∫⁻ x : E, S r ω x ^ q ∂μ ∂nnvolume ∂P ∂nnvolume := by
    calc ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
          (∫⁻ r in Ioc t (t + τ), S r ω x ∂nnvolume) ^ q ∂P ∂μ ∂nnvolume
        ≤ ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
            (τ : ℝ≥0∞) ^ (q - 1) * ∫⁻ r in Ioc t (t + τ), S r ω x ^ q ∂nnvolume
            ∂P ∂μ ∂nnvolume :=
          setLIntegral_mono' measurableSet_Ioc fun t _ ↦
            lintegral_mono fun x ↦ lintegral_mono fun ω ↦ hholder t x ω
      _ = (τ : ℝ≥0∞) ^ (q - 1) *
            ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
              ∫⁻ r in Ioc t (t + τ), S r ω x ^ q ∂nnvolume ∂P ∂μ ∂nnvolume := by
          simp_rw [lintegral_const_mul' _ _ hτ_ne]
      _ = (τ : ℝ≥0∞) ^ (q - 1) *
            ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ ω, ∫⁻ r in Ioc t (t + τ),
              ∫⁻ x : E, S r ω x ^ q ∂μ ∂nnvolume ∂P ∂nnvolume := by
          congr 1
          exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦
            lintegral_swap_x_ω_r (hS.pow_const q)
  have hset_win : MeasurableSet {u : (ℝ≥0 × Ω) × ℝ≥0 | u.2 ∈ Ioc u.1.1 (u.1.1 + τ)} :=
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd
        ((measurable_fst.comp measurable_fst).add measurable_const))
  have hwin_m : Measurable (fun u : ℝ≥0 × Ω ↦
      ∫⁻ r in Ioc u.1 (u.1 + τ), ∫⁻ z : E, N r u.2 z ∂μ ∂nnvolume) := by
    have heq : (fun u : ℝ≥0 × Ω ↦
        ∫⁻ r in Ioc u.1 (u.1 + τ), ∫⁻ z : E, N r u.2 z ∂μ ∂nnvolume) =
        fun u : ℝ≥0 × Ω ↦ ∫⁻ r, {v : (ℝ≥0 × Ω) × ℝ≥0 | v.2 ∈ Ioc v.1.1 (v.1.1 + τ)}.indicator
          (fun v ↦ ∫⁻ z : E, N v.2 v.1.2 z ∂μ) (u, r) ∂nnvolume := by
      ext ⟨t, ω⟩
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Ioc t (t + τ) <;>
        simp only [Set.indicator, Set.mem_ofPred_eq, hr, ↓reduceIte]
    rw [heq]
    exact ((hN_sp.comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst))).indicator hset_win).lintegral_prod_right'
  have hstep2 : (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ ω, ∫⁻ r in Ioc t (t + τ),
        ∫⁻ x : E, S r ω x ^ q ∂μ ∂nnvolume ∂P ∂nnvolume) ≤
      C * ((τ : ℝ≥0∞) *
        ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂P) := by
    calc ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ ω, ∫⁻ r in Ioc t (t + τ),
          ∫⁻ x : E, S r ω x ^ q ∂μ ∂nnvolume ∂P ∂nnvolume
        ≤ ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ ω, ∫⁻ r in Ioc t (t + τ),
            C * (∫⁻ z : E, N r ω z ∂μ) ∂nnvolume ∂P ∂nnvolume :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ lintegral_mono fun ω ↦
            setLIntegral_mono' measurableSet_Ioc fun r _ ↦ hyoung r ω
      _ = C * ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ ω, ∫⁻ r in Ioc t (t + τ),
            ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂P ∂nnvolume := by
          have h1 : ∀ t ω, (∫⁻ r in Ioc t (t + τ), C * (∫⁻ z : E, N r ω z ∂μ) ∂nnvolume) =
              C * ∫⁻ r in Ioc t (t + τ), ∫⁻ z : E, N r ω z ∂μ ∂nnvolume := fun t ω ↦
            lintegral_const_mul'' _
              (hN_sp.comp (measurable_id.prodMk (measurable_const (a := ω)))).aemeasurable
          simp_rw [h1]
          have h2 : ∀ t, (∫⁻ ω, C * ∫⁻ r in Ioc t (t + τ),
              ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂P) =
              C * ∫⁻ ω, ∫⁻ r in Ioc t (t + τ), ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂P := fun t ↦
            lintegral_const_mul'' _
              (hwin_m.comp ((measurable_const (a := t)).prodMk measurable_id)).aemeasurable
          simp_rw [h2]
          exact lintegral_const_mul'' _ hwin_m.lintegral_prod_right'.aemeasurable
      _ = C * ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ r in Ioc t (t + τ),
            ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂nnvolume ∂P := by
          congr 1
          exact lintegral_lintegral_swap hwin_m.aemeasurable
      _ ≤ C * ∫⁻ ω, (τ : ℝ≥0∞) * ∫⁻ r in Ioc (0 : ℝ≥0) T,
            ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂P := by
          gcongr with ω
          exact lintegral_time_window_le hτT
            (hN_sp.comp (measurable_id.prodMk (measurable_const (a := ω))))
      _ = C * ((τ : ℝ≥0∞) *
            ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  calc ∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : E, ∫⁻ ω,
        (∫⁻ r in Ioc t (t + τ), S r ω x ∂nnvolume) ^ q ∂P ∂μ ∂nnvolume
      ≤ (τ : ℝ≥0∞) ^ (q - 1) * (C * ((τ : ℝ≥0∞) *
          ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂P)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (zero_le (a := _)))
    _ = ((τ : ℝ≥0∞) ^ (q - 1) * (τ : ℝ≥0∞)) * C *
          ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂P := by ring
    _ = (τ : ℝ≥0∞) ^ q * C *
          ∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, N r ω z ∂μ ∂nnvolume ∂P := by
        congr 2
        conv_lhs => arg 2; rw [← ENNReal.rpow_one (τ : ℝ≥0∞)]
        rw [← ENNReal.rpow_add_of_nonneg (q - 1) 1 (by linarith) zero_le_one, sub_add_cancel]

/-- Unified drift space-time convolution estimate via Hölder in time, Young in space, and
sliding-window Tonelli. -/
theorem lintegral_drift_conv_rpow_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [SFinite P] {T τ : ℝ≥0} {p : ℝ}
    (hτT : τ ≤ T) (hp : 1 ≤ p)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K)
    {F' : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) → ℝ} (hF' : Measurable F') :
    (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : EuclideanSpace ℝ (Fin d), ∫⁻ ω,
      (∫⁻ r in Ioc t (t + τ),
        ∫⁻ z : EuclideanSpace ℝ (Fin d), ‖K (x - z)‖ₑ * ‖F' (r, ω, z)‖ₑ ∂volume ∂nnvolume) ^ p
      ∂P ∂volume ∂nnvolume) ≤
    (τ : ℝ≥0∞) ^ p * (∫⁻ u : EuclideanSpace ℝ (Fin d), ‖K u‖ₑ ∂volume) ^ p *
      (∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T,
        ∫⁻ z : EuclideanSpace ℝ (Fin d), ‖F' (r, ω, z)‖ₑ ^ p ∂volume ∂nnvolume ∂P) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hN_m : Measurable (fun u : (ℝ≥0 × Ω) × E ↦ ‖F' (u.1.1, u.1.2, u.2)‖ₑ ^ p) :=
    (hF'.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const p
  exact lintegral_window_mul_bound hτT hp (measurable_conv_enorm hK hF')
    hN_m.lintegral_prod_right' fun r ω ↦ lintegral_conv_rpow_le hp hK.eNorm
      (hF'.comp ((measurable_const (a := r)).prodMk
        ((measurable_const (a := ω)).prodMk measurable_id))).eNorm.aemeasurable

/-- Unified stochastic-integral space-time convolution estimate via Hölder in time (`p / 2 ≥ 1`),
`ℓ²`-valued Young in space (`2 ≤ p`), and sliding-window Tonelli. -/
theorem lintegral_stoch_conv_rpow_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [SFinite P] {T τ : ℝ≥0} {p : ℝ}
    (hτT : τ ≤ T) (hp : 2 ≤ p)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K)
    {G' : ℕ → ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) → ℝ} (hG' : ∀ k, Measurable (G' k)) :
    (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : EuclideanSpace ℝ (Fin d), ∫⁻ ω,
      (∫⁻ r in Ioc t (t + τ),
        (∑' k : ℕ, (∫⁻ z : EuclideanSpace ℝ (Fin d),
          ‖K (x - z)‖ₑ * ‖G' k (r, ω, z)‖ₑ ∂volume) ^ (2 : ℝ)) ∂nnvolume) ^ (p / 2)
      ∂P ∂volume ∂nnvolume) ≤
    (τ : ℝ≥0∞) ^ (p / 2) * (∫⁻ u : EuclideanSpace ℝ (Fin d), ‖K u‖ₑ ∂volume) ^ p *
      (∫⁻ ω, ∫⁻ r in Ioc (0 : ℝ≥0) T,
        ∫⁻ z : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖G' k (r, ω, z)‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hN_m : Measurable (fun u : (ℝ≥0 × Ω) × E ↦
      (∑' k : ℕ, ‖G' k (u.1.1, u.1.2, u.2)‖ₑ ^ (2 : ℝ)) ^ (p / 2)) :=
    (Measurable.tsum fun k ↦
      ((hG' k).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const
        (2 : ℝ)).pow_const (p / 2)
  exact lintegral_window_mul_bound hτT (by linarith : 1 ≤ p / 2)
    (measurable_tsum_conv_enorm hK hG') hN_m.lintegral_prod_right' fun r ω ↦
      lintegral_tsum_sq_conv_rpow_le hp hK.eNorm fun k ↦
        ((hG' k).comp ((measurable_const (a := r)).prodMk
          ((measurable_const (a := ω)).prodMk measurable_id))).eNorm.aemeasurable

end AuxBounds

/-! ### Spatial $L^p$ modulus and smooth radial mollification error -/

section SpatialAndMollification

/-- Spatial $L^p$ increment modulus of order $s$ for a field lifted as `v =ᵐ besselPotentialOp s g`
with `g ∈ L^p(Ω × (0, T] × ℝ^d)` (`s ∈ (0, 1)`, `1 ≤ p`). -/
theorem spatial_modulus_of_besselPotentialLift {d : ℕ} {T : ℝ≥0} {p s : ℝ}
    (hp : 1 ≤ p) (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [SFinite P]
    {v g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ g q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hg_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖g t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) < ⊤)
    (hvg : ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, v t ω x = besselPotentialOp s (g t ω) x) :
    ∃ C_x : ℝ≥0∞, C_x ≠ ⊤ ∧ ∀ h : EuclideanSpace ℝ (Fin d),
      (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖v t ω (x + h) - v t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ≤
      C_x * (ENNReal.ofReal ‖h‖) ^ (p * s) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨g', hg'_sm, hg'_ae⟩ := ae_mk_of_aestronglyMeasurable hg_joint
  have hg'_lp_eq : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, ‖g' (t, ω, z)‖ₑ ^ p
      ∂volume ∂nnvolume ∂P) =
      ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, ‖g t ω z‖ₑ ^ p ∂volume ∂nnvolume ∂P := by
    refine lintegral_congr_ae (hg'_ae.mono fun ω hω ↦ lintegral_congr_ae ?_)
    exact (ae_restrict_of_ae hω).mono fun t ht ↦
      lintegral_congr_ae (ht.mono fun z hz ↦ by dsimp only; rw [hz])
  have hg'_lp : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, ‖g' (t, ω, z)‖ₑ ^ p
      ∂volume ∂nnvolume ∂P) < ⊤ := hg'_lp_eq.symm ▸ hg_lp
  have hg'_fin_ae : ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)),
      ∫⁻ z : E, ‖g' (t, ω, z)‖ₑ ^ p ∂volume < ⊤ := by
    have hm1 : Measurable (fun q : (Ω × ℝ≥0) × E ↦ ‖g' (q.1.2, q.1.1, q.2)‖ₑ ^ p) :=
      (hg'_sm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const p
    have hm2 : Measurable (fun q : Ω × ℝ≥0 ↦ ∫⁻ z : E, ‖g' (q.2, q.1, z)‖ₑ ^ p ∂volume) :=
      hm1.lintegral_prod_right'
    have hω_fin : ∀ᵐ ω ∂P, ∫⁻ t in Ioc (0 : ℝ≥0) T,
        ∫⁻ z : E, ‖g' (t, ω, z)‖ₑ ^ p ∂volume ∂nnvolume < ⊤ :=
      ae_lt_top hm2.lintegral_prod_right' hg'_lp.ne
    exact hω_fin.mono fun ω hω ↦
      ae_lt_top (hm2.comp ((measurable_const (a := ω)).prodMk measurable_id)) hω.ne
  have hK1 : ∫⁻ u : E, ‖besselKernel s u‖ₑ ∂volume = 1 := by
    have heq : (fun u : E ↦ ‖besselKernel s u‖ₑ) = fun u : E ↦ ENNReal.ofReal (besselKernel s u) :=
      funext fun u ↦ Real.eNorm_eq_ofReal (besselKernel_nonneg hs₀ u)
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrable_besselKernel hs₀)
      (.of_forall fun u ↦ besselKernel_nonneg hs₀ u), integral_besselKernel hs₀, ENNReal.ofReal_one]
  obtain ⟨C₀, hC₀0, hC₀⟩ := KrylovBessel.exists_integral_abs_besselKernel_sub_le (E := E) hs₀ hs₁
  let M_g : ℝ≥0∞ := ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ z : E, ‖g' (t, ω, z)‖ₑ ^ p
    ∂volume ∂nnvolume ∂P
  refine ⟨(ENNReal.ofReal C₀) ^ p * M_g,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) hg'_lp.ne,
    fun h ↦ ?_⟩
  let Kh : E → ℝ := fun u ↦ besselKernel s (u + h) - besselKernel s u
  have hKh_m : Measurable Kh :=
    ((measurable_besselKernel (E := E) s).comp (measurable_id.add measurable_const)).sub
      (measurable_besselKernel (E := E) s)
  have hKh_int : Integrable Kh volume :=
    ((integrable_besselKernel hs₀).comp_add_right h).sub (integrable_besselKernel hs₀)
  have hKh_l1 : ∫⁻ u : E, ‖Kh u‖ₑ ∂volume ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal ‖h‖) ^ s := by
    have heq : ∫⁻ u : E, ‖Kh u‖ₑ ∂volume = ENNReal.ofReal (∫ u : E, |Kh u|) := by
      simp_rw [Real.eNorm_eq_ofReal_abs]
      exact (ofReal_integral_eq_lintegral_ofReal hKh_int.abs (.of_forall fun _ ↦ abs_nonneg _)).symm
    rw [heq, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg h) hs₀.le, ← ENNReal.ofReal_mul hC₀0]
    exact ENNReal.ofReal_le_ofReal (hC₀ h)
  have hKh_pow : (∫⁻ u : E, ‖Kh u‖ₑ ∂volume) ^ p ≤
      (ENNReal.ofReal C₀) ^ p * (ENNReal.ofReal ‖h‖) ^ (p * s) := by
    calc (∫⁻ u : E, ‖Kh u‖ₑ ∂volume) ^ p
        ≤ (ENNReal.ofReal C₀ * (ENNReal.ofReal ‖h‖) ^ s) ^ p :=
          ENNReal.rpow_le_rpow hKh_l1 hp0.le
      _ = (ENNReal.ofReal C₀) ^ p * ((ENNReal.ofReal ‖h‖) ^ s) ^ p :=
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = (ENNReal.ofReal C₀) ^ p * (ENNReal.ofReal ‖h‖) ^ (p * s) := by
          rw [← ENNReal.rpow_mul, mul_comm s p]
  have hslice : ∀ᵐ ω ∂P, ∀ᵐ t ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)),
      ∫⁻ x : E, ‖v t ω (x + h) - v t ω x‖ₑ ^ p ∂volume ≤
        (∫⁻ u : E, ‖Kh u‖ₑ ∂volume) ^ p * ∫⁻ z : E, ‖g' (t, ω, z)‖ₑ ^ p ∂volume := by
    filter_upwards [hvg, hg'_ae, hg'_fin_ae] with ω hω_v hω_g hω_fin
    filter_upwards [hω_v, ae_restrict_of_ae hω_g, hω_fin] with t ht_v ht_g ht_fin
    have hg'_sm_t : StronglyMeasurable (fun y : E ↦ g' (t, ω, y)) :=
      hg'_sm.comp_measurable ((measurable_const (a := t)).prodMk
        ((measurable_const (a := ω)).prodMk measurable_id))
    have hconv_fin : ∫⁻ x : E,
        (∫⁻ y : E, ‖besselKernel s (x - y)‖ₑ * ‖g' (t, ω, y)‖ₑ ∂volume) ^ p ∂volume < ⊤ := by
      have h1 := lintegral_conv_rpow_le (μ := volume) hp (measurable_besselKernel (E := E) s).eNorm
        hg'_sm_t.measurable.eNorm.aemeasurable
      rw [hK1, ENNReal.one_rpow, one_mul] at h1
      exact h1.trans_lt ht_fin
    have hconv_m : Measurable (fun x : E ↦
        (∫⁻ y : E, ‖besselKernel s (x - y)‖ₑ * ‖g' (t, ω, y)‖ₑ ∂volume) ^ p) :=
      (((measurable_besselKernel (E := E) s).comp (measurable_fst.sub measurable_snd)).eNorm.mul
        (hg'_sm_t.measurable.comp measurable_snd).eNorm).lintegral_prod_right'.pow_const p
    have hint_ae : ∀ᵐ x : E ∂volume,
        Integrable (fun y : E ↦ besselKernel s (x - y) * g' (t, ω, y)) volume := by
      filter_upwards [ae_lt_top hconv_m hconv_fin.ne] with x hx
      refine ⟨(((measurable_besselKernel (E := E) s).comp
        (measurable_const.sub measurable_id)).mul hg'_sm_t.measurable).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      simp_rw [eNorm_mul]
      exact (ENNReal.rpow_lt_top_iff_of_pos hp0).mp hx
    have hint_shift : ∀ᵐ x : E ∂volume,
        Integrable (fun y : E ↦ besselKernel s (x + h - y) * g' (t, ω, y)) volume :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hint_ae
    have ht_v_shift : ∀ᵐ x : E ∂volume, v t ω (x + h) = besselPotentialOp s (g t ω) (x + h) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae ht_v
    have hpt_ae : ∀ᵐ x : E ∂volume,
        ‖v t ω (x + h) - v t ω x‖ₑ ^ p ≤
          (∫⁻ y : E, ‖Kh (x - y)‖ₑ * ‖g' (t, ω, y)‖ₑ ∂volume) ^ p := by
      filter_upwards [ht_v, ht_v_shift, hint_ae, hint_shift] with x hxv hxvh hix hixh
      have heq1 : besselPotentialOp s (g t ω) x =
          ∫ y : E, besselKernel s (x - y) * g' (t, ω, y) :=
        integral_congr_ae (ht_g.mono fun y hy ↦ by dsimp only; rw [hy])
      have heq2 : besselPotentialOp s (g t ω) (x + h) =
          ∫ y : E, besselKernel s (x + h - y) * g' (t, ω, y) :=
        integral_congr_ae (ht_g.mono fun y hy ↦ by dsimp only; rw [hy])
      rw [hxvh, hxv, heq2, heq1, ← integral_sub hixh hix]
      refine ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm _).trans ?_) hp0.le
      refine lintegral_mono fun y ↦ ?_
      rw [← sub_mul, eNorm_mul, show x + h - y = (x - y) + h by abel]
    exact (lintegral_mono_ae hpt_ae).trans
      (lintegral_conv_rpow_le hp hKh_m.eNorm hg'_sm_t.measurable.eNorm.aemeasurable)
  calc ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ‖v t ω (x + h) - v t ω x‖ₑ ^ p
        ∂volume ∂nnvolume ∂P
      ≤ ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T,
          (∫⁻ u : E, ‖Kh u‖ₑ ∂volume) ^ p *
            ∫⁻ z : E, ‖g' (t, ω, z)‖ₑ ^ p ∂volume ∂nnvolume ∂P :=
        lintegral_mono_ae (hslice.mono fun ω hω ↦ lintegral_mono_ae hω)
    _ = (∫⁻ u : E, ‖Kh u‖ₑ ∂volume) ^ p * M_g := by
        have hne : (∫⁻ u : E, ‖Kh u‖ₑ ∂volume) ^ p ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hp0.le
            (hKh_l1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.rpow_lt_top_of_nonneg hs₀.le ENNReal.ofReal_ne_top))).ne
        simp_rw [lintegral_const_mul' _ _ hne]; rfl
    _ ≤ ((ENNReal.ofReal C₀) ^ p * (ENNReal.ofReal ‖h‖) ^ (p * s)) * M_g :=
        mul_le_mul_of_nonneg_right hKh_pow (zero_le (a := _))
    _ = ((ENNReal.ofReal C₀) ^ p * M_g) * (ENNReal.ofReal ‖h‖) ^ (p * s) := by ring

/-- Smooth radial spatial mollification error bound: if `v` has spatial $L^p$ modulus of order `s`
with constant `C_x`, then `‖v - v * η_ε‖_{L^p}^p ≤ C_x * ε^{p s}` for all `ε > 0`. -/
theorem mollification_error_of_spatial_modulus {d : ℕ} {T : ℝ≥0} {p s : ℝ}
    (hp : 1 ≤ p) (hs₀ : 0 < s)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [SFinite P]
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_sm : StronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) ↦ v q.1 q.2.1 q.2.2))
    (hv_int : ∀ ε > 0, ∀ t ≤ T, ∀ ω (x : EuclideanSpace ℝ (Fin d)),
      Integrable (fun y ↦ v t ω y * KrylovBessel.mollifierTest _ ε x y) volume)
    {C_x : ℝ≥0∞}
    (hspatial : ∀ h : EuclideanSpace ℝ (Fin d),
      (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖v t ω (x + h) - v t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) ≤
      C_x * (ENNReal.ofReal ‖h‖) ^ (p * s))
    {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖v t ω x - ∫ y : EuclideanSpace ℝ (Fin d),
        v t ω y * KrylovBessel.mollifierTest _ ε x y‖ₑ ^ p ∂volume ∂nnvolume ∂P) ≤
    C_x * (ENNReal.ofReal ε) ^ (p * s) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let η : E → ℝ := KrylovBessel.mollifier E ε
  have hη_cont : Continuous η := (KrylovBessel.contDiff_mollifier E ε).continuous
  have hη_int : Integrable η volume := KrylovBessel.integrable_mollifier E hε
  have hη_l1 : ∫⁻ u : E, ‖η u‖ₑ ∂volume = 1 := by
    have heq : (fun u : E ↦ ‖η u‖ₑ) = fun u : E ↦ ENNReal.ofReal (η u) :=
      funext fun u ↦ Real.eNorm_eq_ofReal (KrylovBessel.mollifier_nonneg E hε u)
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hη_int
      (.of_forall fun u ↦ KrylovBessel.mollifier_nonneg E hε u),
      KrylovBessel.integral_mollifier E hε, ENNReal.ofReal_one]
  have hpt : ∀ t ∈ Ioc (0 : ℝ≥0) T, ∀ ω (x : E),
      ‖v t ω x - ∫ y : E, v t ω y * KrylovBessel.mollifierTest E ε x y‖ₑ ^ p ≤
        ∫⁻ u : E, ‖η u‖ₑ * ‖v t ω x - v t ω (x - u)‖ₑ ^ p ∂volume := by
    intro t ht ω x
    have hconv_eq : ∫ y : E, v t ω y * KrylovBessel.mollifierTest E ε x y =
        ∫ u : E, η u * v t ω (x - u) := by
      rw [← integral_sub_left_eq_self
        (fun y : E ↦ v t ω y * KrylovBessel.mollifierTest E ε x y) volume x]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      simp only [KrylovBessel.mollifierTest_apply, η, sub_sub_cancel, mul_comm]
    have hint1 : Integrable (fun u : E ↦ η u * v t ω x) volume := hη_int.mul_const (v t ω x)
    have hint2 : Integrable (fun u : E ↦ η u * v t ω (x - u)) volume := by
      have hsub := (hv_int ε hε t ht.2 ω x).comp_sub_left x
      refine hsub.congr (.of_forall fun u ↦ ?_)
      simp only [KrylovBessel.mollifierTest_apply, η, sub_sub_cancel, mul_comm]; rfl
    have hv_eq : v t ω x = ∫ u : E, η u * v t ω x := by
      rw [integral_mul_const, KrylovBessel.integral_mollifier E hε, one_mul]
    have hdiff : v t ω x - ∫ y : E, v t ω y * KrylovBessel.mollifierTest E ε x y =
        ∫ u : E, η u * (v t ω x - v t ω (x - u)) := by
      calc v t ω x - ∫ y : E, v t ω y * KrylovBessel.mollifierTest E ε x y
          = (∫ u : E, η u * v t ω x) - ∫ u : E, η u * v t ω (x - u) := by
            rw [hconv_eq]; congr 1
        _ = ∫ u : E, (η u * v t ω x - η u * v t ω (x - u)) := (integral_sub hint1 hint2).symm
        _ = ∫ u : E, η u * (v t ω x - v t ω (x - u)) :=
            integral_congr_ae (.of_forall fun u ↦ (mul_sub _ _ _).symm)
    rw [hdiff]
    have h1 : ‖∫ u : E, η u * (v t ω x - v t ω (x - u))‖ₑ ≤
        ∫⁻ u : E, ‖η u‖ₑ * ‖v t ω x - v t ω (x - u)‖ₑ ∂volume := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u ↦ ?_)
      rw [eNorm_mul]
    have hmeas_v : Measurable (fun u : E ↦ ‖v t ω x - v t ω (x - u)‖ₑ) :=
      (measurable_const.sub (hv_sm.measurable.comp
        ((measurable_const (a := t)).prodMk ((measurable_const (a := ω)).prodMk
          (measurable_const.sub measurable_id))))).eNorm
    have h2 := lintegral_mul_rpow_le (μ := volume) hp hη_cont.measurable.eNorm.aemeasurable
      hmeas_v.aemeasurable
    rw [hη_l1, ENNReal.one_rpow, one_mul] at h2
    exact (ENNReal.rpow_le_rpow h1 hp0.le).trans h2
  have hm_full : Measurable (fun q : ((Ω × ℝ≥0) × E) × E ↦
      ‖η q.2‖ₑ * ‖v q.1.1.2 q.1.1.1 q.1.2 - v q.1.1.2 q.1.1.1 (q.1.2 - q.2)‖ₑ ^ p) :=
    ((hη_cont.measurable.comp measurable_snd).eNorm).mul
      (((hv_sm.measurable.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)))).sub
        (hv_sm.measurable.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp measurable_fst).sub measurable_snd))))).eNorm.pow_const p)
  have hm_x : Measurable (fun q : (Ω × ℝ≥0) × E ↦
      ∫⁻ x : E, ‖η q.2‖ₑ * ‖v q.1.2 q.1.1 x - v q.1.2 q.1.1 (x - q.2)‖ₑ ^ p ∂volume) :=
    (hm_full.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))).lintegral_prod_right'
  have hm_t : Measurable (fun q : Ω × E ↦
      ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
        ‖η q.2‖ₑ * ‖v t q.1 x - v t q.1 (x - q.2)‖ₑ ^ p ∂volume ∂nnvolume) :=
    (hm_x.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))).lintegral_prod_right'
  have hswap : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ∫⁻ u : E,
        ‖η u‖ₑ * ‖v t ω x - v t ω (x - u)‖ₑ ^ p ∂volume ∂volume ∂nnvolume ∂P) =
      ∫⁻ u : E, ‖η u‖ₑ * (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
        ‖v t ω x - v t ω (x - u)‖ₑ ^ p ∂volume ∂nnvolume ∂P) ∂volume := by
    have h1 : ∀ ω t, (∫⁻ x : E, ∫⁻ u : E,
        ‖η u‖ₑ * ‖v t ω x - v t ω (x - u)‖ₑ ^ p ∂volume ∂volume) =
        ∫⁻ u : E, ∫⁻ x : E,
          ‖η u‖ₑ * ‖v t ω x - v t ω (x - u)‖ₑ ^ p ∂volume ∂volume := fun ω t ↦
      lintegral_lintegral_swap
        (hm_full.comp (((measurable_const (a := (ω, t))).prodMk measurable_fst).prodMk
          measurable_snd)).aemeasurable
    simp_rw [h1]
    have h2 : ∀ ω, (∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ u : E, ∫⁻ x : E,
        ‖η u‖ₑ * ‖v t ω x - v t ω (x - u)‖ₑ ^ p ∂volume ∂volume ∂nnvolume) =
        ∫⁻ u : E, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
          ‖η u‖ₑ * ‖v t ω x - v t ω (x - u)‖ₑ ^ p ∂volume ∂nnvolume ∂volume := fun ω ↦
      lintegral_lintegral_swap
        (hm_x.comp (((measurable_const (a := ω)).prodMk measurable_fst).prodMk
          measurable_snd)).aemeasurable
    simp_rw [h2]
    rw [lintegral_lintegral_swap hm_t.aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    simp_rw [lintegral_const_mul' _ _ (eNorm_ne_top : ‖η u‖ₑ ≠ ⊤)]
  calc ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
        ‖v t ω x - ∫ y : E, v t ω y * KrylovBessel.mollifierTest E ε x y‖ₑ ^ p
        ∂volume ∂nnvolume ∂P
      ≤ ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ∫⁻ u : E,
          ‖η u‖ₑ * ‖v t ω x - v t ω (x - u)‖ₑ ^ p ∂volume ∂volume ∂nnvolume ∂P :=
        lintegral_mono fun ω ↦ setLIntegral_mono' measurableSet_Ioc fun t ht ↦
          lintegral_mono fun x ↦ hpt t ht ω x
    _ = ∫⁻ u : E, ‖η u‖ₑ * (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
          ‖v t ω x - v t ω (x - u)‖ₑ ^ p ∂volume ∂nnvolume ∂P) ∂volume := hswap
    _ ≤ ∫⁻ u : E, ‖η u‖ₑ * (C_x * (ENNReal.ofReal ε) ^ (p * s)) ∂volume := by
        refine lintegral_mono fun u ↦ ?_
        by_cases hu : u ∈ closedBall (0 : E) (ε / 2)
        · have hnorm : ‖u‖ ≤ ε := by
            have h1 : ‖u‖ ≤ ε / 2 := mem_closedBall_zero_iff.mp hu
            linarith
          have hshift : (∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
              ‖v t ω x - v t ω (x - u)‖ₑ ^ p ∂volume ∂nnvolume ∂P) =
              ∫⁻ ω, ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
                ‖v t ω (y + u) - v t ω y‖ₑ ^ p ∂volume ∂nnvolume ∂P := by
            refine lintegral_congr fun ω ↦ setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
            rw [← lintegral_add_right_eq_self (fun x : E ↦ ‖v t ω x - v t ω (x - u)‖ₑ ^ p) u]
            exact lintegral_congr fun y ↦ by simp only [add_sub_cancel_right]
          rw [hshift]
          refine mul_le_mul_of_nonneg_left ((hspatial u).trans ?_) (zero_le (a := _))
          exact mul_le_mul_of_nonneg_left
            (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnorm) (mul_pos hp0 hs₀).le)
            (zero_le (a := _))
        · have hη0 : η u = 0 := by
            by_contra hne
            exact hu (KrylovBessel.tsupport_mollifier_subset E hε (subset_tsupport η hne))
          simp [hη0]
    _ = C_x * (ENNReal.ofReal ε) ^ (p * s) := by
        rw [lintegral_mul_const'' _ hη_cont.measurable.eNorm.aemeasurable, hη_l1, one_mul]

end SpatialAndMollification

end ProbabilityTheory
