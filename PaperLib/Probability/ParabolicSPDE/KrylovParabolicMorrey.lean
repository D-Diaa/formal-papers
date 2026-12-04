module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Deterministic Parabolic Morrey–Slobodeckij Embedding

Proves a self-contained deterministic parabolic Morrey–Slobodeckij embedding on `[0, T] × ℝ^d`
(working uniformly for all dimensions `d : ℕ`, including `d = 0`, with no polar coordinates or
Vitali coverings): if `w : ℝ≥0 × ℝ^d → ℝ` is continuous, lies in `L^p((0, T] × ℝ^d)`, and has
finite parabolic Slobodeckij seminorm of order `(p, (d + 2) / p + 2 * α)`, then `w` is uniformly
bounded and space-time `α`-Hölder continuous on `[0, T] × ℝ^d`.

## Main declarations

* `dPar`, `parabolicSlobodeckij`: parabolic quasi-distance `√|t₁ - t₂| + ‖x₁ - x₂‖` and
  parabolic Slobodeckij seminorm of order `(p, γ)` on `(0, T] × ℝ^d`.
* `hasFiniteSpaceTimeHolder_of_parabolicSlobodeckij_lt_top`: deterministic parabolic Morrey
  theorem yielding uniform boundedness and `α`-Hölder continuity from continuity, finite `L^p`
  norm, and finite parabolic Slobodeckij seminorm.
-/

@[expose] public section

open MeasureTheory Metric Set Filter TauCeti
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Auxiliary `nnvolume`, Jensen, and product-integral lemmas -/

section AuxMeasure

/-- Left translation `τ ↦ a + τ` maps `nnvolume` to `nnvolume.restrict (Ici a)`. -/
theorem map_add_left_nnvolume (a : ℝ≥0) :
    nnvolume.map (fun τ : ℝ≥0 ↦ a + τ) = nnvolume.restrict (Ici a) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_add a) hs, Measure.restrict_apply hs,
    nnvolume_apply, nnvolume_apply]
  have hpre : (((a : ℝ) + ·) ⁻¹' (((↑) : ℝ≥0 → ℝ) '' (s ∩ Ici a))) =
      ((↑) : ℝ≥0 → ℝ) '' ((a + ·) ⁻¹' s) := by
    ext u
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_Ici]
    constructor
    · rintro ⟨t, ⟨hts, hat⟩, htu⟩
      have hu : 0 ≤ u := by
        have hat' : (a : ℝ) ≤ (t : ℝ) := hat
        linarith
      let u' : ℝ≥0 := ⟨u, hu⟩
      refine ⟨u', ?_, rfl⟩
      have heq : a + u' = t := NNReal.eq (by rw [NNReal.coe_add, htu]; rfl)
      simpa [heq] using hts
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨a + τ, ⟨hτ, le_self_add⟩, by simp⟩
  rw [← hpre, measure_preimage_add volume (a : ℝ)]

/-- Change of variables `t = a + τ` for `nnvolume` on `Ici a`. -/
theorem lintegral_nnvolume_Ici (a : ℝ≥0) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in Ici a, f t ∂nnvolume = ∫⁻ τ, f (a + τ) ∂nnvolume := by
  rw [← map_add_left_nnvolume a, lintegral_map hf (measurable_const_add a)]

/-- Change of variables `t = a + τ` for `nnvolume` on `s ∩ Ici a`. -/
private theorem lintegral_nnvolume_inter_Ici (a : ℝ≥0) {s : Set ℝ≥0} (hs : MeasurableSet s)
    {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in s ∩ Ici a, f t ∂nnvolume = ∫⁻ τ in (a + ·) ⁻¹' s, f (a + τ) ∂nnvolume := by
  rw [← Measure.restrict_restrict hs, ← lintegral_indicator hs,
    lintegral_nnvolume_Ici a (hf.indicator hs),
    ← lintegral_indicator (hs.preimage (measurable_const_add a))]
  refine lintegral_congr fun τ ↦ ?_
  by_cases h : a + τ ∈ s
  · have h' : τ ∈ (a + ·) ⁻¹' s := h
    rw [indicator_of_mem h, indicator_of_mem h']
  · have h' : τ ∉ (a + ·) ⁻¹' s := h
    rw [indicator_of_notMem h, indicator_of_notMem h']

/-- Removing `{0}` from any subset of `ℝ≥0` does not change it `nnvolume`-a.e. -/
private theorem ae_eq_inter_Ioi_zero (A : Set ℝ≥0) :
    (A ∩ Ioi (0 : ℝ≥0) : Set ℝ≥0) =ᵐ[nnvolume] A := by
  have hdiff1 : (A ∩ Ioi (0 : ℝ≥0)) \ A = ∅ := Set.sdiff_eq_empty.mpr inter_subset_left
  have hdiff2 : A \ (A ∩ Ioi (0 : ℝ≥0)) ⊆ {0} := fun t ht ↦ by
    rw [mem_singleton_iff]
    by_contra hne
    exact ht.2 ⟨ht.1, show (0 : ℝ≥0) < t from pos_iff_ne_zero.mpr hne⟩
  exact ae_eq_set.mpr ⟨by simp [hdiff1], measure_mono_null hdiff2 (by simp)⟩

/-- Pullback identity comparing `nnvolume` on `(0, a]` with real Lebesgue measure on `(0, a]`. -/
theorem lintegral_nnvolume_Ioc_coe (a : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in Ioc (0 : ℝ≥0) a, f (t : ℝ) ∂nnvolume =
      ∫⁻ u in Ioc (0 : ℝ) (a : ℝ), f u ∂volume := by
  rw [← lintegral_indicator measurableSet_Ioc]
  have hind : (Ioc (0 : ℝ≥0) a).indicator (fun t : ℝ≥0 ↦ f (t : ℝ)) =
      fun t : ℝ≥0 ↦ (Ioc (0 : ℝ) (a : ℝ)).indicator f (t : ℝ) := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ≥0) a
    · have ht' : (t : ℝ) ∈ Ioc (0 : ℝ) (a : ℝ) := by simpa [mem_Ioc] using ht
      rw [indicator_of_mem ht, indicator_of_mem ht']
    · have ht' : (t : ℝ) ∉ Ioc (0 : ℝ) (a : ℝ) := by simpa [mem_Ioc] using ht
      rw [indicator_of_notMem ht, indicator_of_notMem ht']
  rw [hind, ← lintegral_map (hf.indicator measurableSet_Ioc) NNReal.continuous_coe.measurable,
    map_coe_nnvolume, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Ioc (0 : ℝ) (a : ℝ) ∩ Ici (0 : ℝ) = Ioc (0 : ℝ) (a : ℝ) :=
    inter_eq_left.mpr fun u hu ↦ hu.1.le
  rw [hinter]

/-- Extended Jensen inequality on any measure space: `‖∫ f‖ₑ ^ p ≤ μ(univ)^{p - 1} * ∫⁻ ‖f‖ₑ^p`. -/
private theorem enorm_integral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ‖∫ a, f a ∂μ‖ₑ ^ p ≤ (μ univ) ^ (p - 1) * ∫⁻ a, ‖f a‖ₑ ^ p ∂μ := by
  have h0 : 0 < p := zero_lt_one.trans_le hp
  refine (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm f) h0.le).trans ?_
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  · let q : ℝ := p / (p - 1)
    have hp1' : 0 < p - 1 := sub_pos.mpr hp1
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      exact ⟨hp1, by dsimp only [q]; field_simp [h0.ne', hp1'.ne']; ring⟩
    have h1 : ∫⁻ a, ‖f a‖ₑ ∂μ = ∫⁻ a, ‖f a‖ₑ * (1 : ℝ≥0∞) ∂μ := by simp
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.eNorm
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    rw [h1]
    refine (ENNReal.rpow_le_rpow hH h0.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel h0.ne', ENNReal.rpow_one]
    simp only [ENNReal.one_rpow, lintegral_const, one_mul]
    rw [mul_comm]
    have hqp : (1 / q) * p = p - 1 := by
      dsimp only [q]; field_simp [h0.ne', hp1'.ne']
    rw [hqp]

/-- Fubini factorization for `lintegral` of coordinate products on `Fin n → ℝ`. -/
theorem lintegral_fin_nat_prod_volume {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂volume = ∏ i, ∫⁻ u : ℝ, f i u ∂volume := by
  induction n with
  | zero =>
    simp [volume]
  | succ n ih =>
    have he : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
        (volume.prod (volume : Measure (Fin n → ℝ)))
        (volume : Measure (Fin (n + 1) → ℝ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
    rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hcomp : (fun q : ℝ × (Fin n → ℝ) ↦
        ∏ i : Fin (n + 1), f i
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm q i)) =
        fun q : ℝ × (Fin n → ℝ) ↦ f 0 q.1 * ∏ i : Fin n, f i.succ (q.2 i) := by
      ext ⟨u, y⟩
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hprod_m : Measurable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, f i.succ (y i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    rw [hcomp,
      lintegral_prod_mul (f := f 0) (g := fun y : Fin n → ℝ ↦ ∏ i : Fin n, f i.succ (y i))
        (hf 0).aemeasurable hprod_m.aemeasurable,
      ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]

/-- One-dimensional integrability of `u ^ (-a)` on `(0, b]` for `a < 1`. -/
theorem lintegral_Ioc_rpow_neg_lt_top {b a : ℝ} (hb : 0 ≤ b) (ha : a < 1) :
    ∫⁻ u in Ioc (0 : ℝ) b, (ENNReal.ofReal u) ^ (-a) ∂volume < ⊤ := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-a)) (Ioc 0 b) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hcongr : ∫⁻ u in Ioc (0 : ℝ) b, (ENNReal.ofReal u) ^ (-a) ∂volume =
      ∫⁻ u in Ioc (0 : ℝ) b, ENNReal.ofReal (u ^ (-a)) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ENNReal.ofReal_rpow_of_pos hu.1
  rw [hcongr]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) b)] fun u : ℝ ↦ u ^ (-a) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ Real.rpow_nonneg hu.1.le _
  exact (hasFiniteIntegral_iff_ofReal hnn).mp hint.hasFiniteIntegral

/-- Symmetric one-dimensional integrability of `|u| ^ (-a)` on `[-1, 1]` for `a < 1`. -/
theorem lintegral_Icc_abs_rpow_neg_lt_top {a : ℝ} (ha : a < 1) :
    ∫⁻ u in Icc (-1 : ℝ) 1, (ENNReal.ofReal |u|) ^ (-a) ∂volume < ⊤ := by
  have hsub : Icc (-1 : ℝ) 1 ⊆ Ico (-1 : ℝ) 0 ∪ ({0} ∪ Ioc (0 : ℝ) 1) := by
    intro u hu
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · exact Or.inl ⟨hu.1, hlt⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hgt, hu.2⟩)
  have hpos : ∫⁻ u in Ioc (0 : ℝ) 1, (ENNReal.ofReal |u|) ^ (-a) ∂volume < ⊤ := by
    have hcongr : ∫⁻ u in Ioc (0 : ℝ) 1, (ENNReal.ofReal |u|) ^ (-a) ∂volume =
        ∫⁻ u in Ioc (0 : ℝ) 1, (ENNReal.ofReal u) ^ (-a) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [abs_of_pos hu.1]
    rw [hcongr]
    exact lintegral_Ioc_rpow_neg_lt_top zero_le_one ha
  have hneg : ∫⁻ u in Ico (-1 : ℝ) 0, (ENNReal.ofReal |u|) ^ (-a) ∂volume =
      ∫⁻ u in Ioc (0 : ℝ) 1, (ENNReal.ofReal |u|) ^ (-a) ∂volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    rw [← lintegral_indicator measurableSet_Ico,
      ← hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding,
      ← lintegral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hu : u ∈ Ioc (0 : ℝ) 1
    · have hu' : -u ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp [indicator_of_mem hu, indicator_of_mem hu']
    · have hu' : -u ∉ Ico (-1 : ℝ) 0 := fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [indicator_of_notMem hu, indicator_of_notMem hu']
  calc ∫⁻ u in Icc (-1 : ℝ) 1, (ENNReal.ofReal |u|) ^ (-a) ∂volume
      ≤ ∫⁻ u in Ico (-1 : ℝ) 0 ∪ ({0} ∪ Ioc (0 : ℝ) 1),
          (ENNReal.ofReal |u|) ^ (-a) ∂volume :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ u in Ico (-1 : ℝ) 0, (ENNReal.ofReal |u|) ^ (-a) ∂volume) +
          ((∫⁻ u in ({0} : Set ℝ), (ENNReal.ofReal |u|) ^ (-a) ∂volume) +
            ∫⁻ u in Ioc (0 : ℝ) 1, (ENNReal.ofReal |u|) ^ (-a) ∂volume) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ = (∫⁻ u in Ioc (0 : ℝ) 1, (ENNReal.ofReal |u|) ^ (-a) ∂volume) +
          ∫⁻ u in Ioc (0 : ℝ) 1, (ENNReal.ofReal |u|) ^ (-a) ∂volume := by
        rw [hneg, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
          lintegral_zero_measure, zero_add]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hpos, hpos⟩

end AuxMeasure

/-! ### Parabolic distance, Slobodeckij seminorm, and unified double-integral estimate -/

section ParabolicDefinitions

/-- Parabolic quasi-distance `√|t₁ - t₂| + ‖x₁ - x₂‖` on `ℝ≥0 × ℝ^d`. -/
noncomputable def dPar {d : ℕ} (z₁ z₂ : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt |(z₁.1 : ℝ) - (z₂.1 : ℝ)| + ‖z₁.2 - z₂.2‖

/-- Definitional formula for `dPar`. -/
theorem dPar_def {d : ℕ} (z₁ z₂ : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    dPar z₁ z₂ = Real.sqrt |(z₁.1 : ℝ) - (z₂.1 : ℝ)| + ‖z₁.2 - z₂.2‖ := rfl

/-- `dPar` is nonnegative. -/
theorem dPar_nonneg {d : ℕ} (z₁ z₂ : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : 0 ≤ dPar z₁ z₂ :=
  add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- `dPar` is symmetric. -/
theorem dPar_symm {d : ℕ} (z₁ z₂ : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    dPar z₁ z₂ = dPar z₂ z₁ := by
  simp only [dPar_def, abs_sub_comm, norm_sub_rev]

/-- `dPar` vanishes on the diagonal. -/
theorem dPar_self {d : ℕ} (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : dPar z z = 0 := by
  simp [dPar_def]

/-- Triangle inequality for `dPar`. -/
theorem dPar_triangle {d : ℕ} (z₁ z₂ z₃ : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    dPar z₁ z₃ ≤ dPar z₁ z₂ + dPar z₂ z₃ := by
  simp only [dPar_def]
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    exact Real.sqrt_le_sqrt (by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b])
  have h1 : Real.sqrt |(z₁.1 : ℝ) - (z₃.1 : ℝ)| ≤
      Real.sqrt |(z₁.1 : ℝ) - (z₂.1 : ℝ)| + Real.sqrt |(z₂.1 : ℝ) - (z₃.1 : ℝ)| :=
    (Real.sqrt_le_sqrt (abs_sub_le (z₁.1 : ℝ) (z₂.1 : ℝ) (z₃.1 : ℝ))).trans
      (hsqrt_add _ _ (abs_nonneg _) (abs_nonneg _))
  have h2 : ‖z₁.2 - z₃.2‖ ≤ ‖z₁.2 - z₂.2‖ + ‖z₂.2 - z₃.2‖ :=
    norm_sub_le_norm_sub_add_norm_sub z₁.2 z₂.2 z₃.2
  linarith

/-- Parabolic Slobodeckij seminorm of order `(p, γ)` on `(0, T] × ℝ^d`. -/
noncomputable def parabolicSlobodeckij {d : ℕ} (T : ℝ≥0) (p γ : ℝ)
    (w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T),
    ∫⁻ h in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-(p * γ + (d : ℝ) + 2)) *
        (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖w (t + τ, x + h) - w (t, x)‖ₑ ^ p ∂volume ∂nnvolume)
      ∂volume ∂nnvolume

/-- Definitional formula for `parabolicSlobodeckij`. -/
theorem parabolicSlobodeckij_def {d : ℕ} (T : ℝ≥0) (p γ : ℝ)
    (w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ) :
    parabolicSlobodeckij T p γ w =
      ∫⁻ τ in Ioc (0 : ℝ≥0) (min 1 T),
        ∫⁻ h in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-(p * γ + (d : ℝ) + 2)) *
            (∫⁻ t in Ioc (0 : ℝ≥0) (T - τ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖w (t + τ, x + h) - w (t, x)‖ₑ ^ p ∂volume ∂nnvolume)
          ∂volume ∂nnvolume := rfl

/-- One-sided (`t₁ ≤ t₂`) double-integral control by `parabolicSlobodeckij`. -/
private theorem lintegral_double_enorm_sub_rpow_le_of_le {d : ℕ} {T : ℝ≥0} {p γ ρ : ℝ}
    (hp : 0 < p) (hγ : 0 ≤ γ) (hρ : 0 < ρ)
    {w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hw : Measurable w)
    {A₁ B₁ : Set ℝ≥0} {A₂ B₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hA₁ : MeasurableSet A₁) (hB₁ : MeasurableSet B₁)
    (hA₂ : MeasurableSet A₂) (hB₂ : MeasurableSet B₂)
    (hB₁T : B₁ ⊆ Icc (0 : ℝ≥0) T)
    (ht_le : ∀ t₁ ∈ A₁, ∀ t₂ ∈ B₁, |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1)
    (hx_le : ∀ x₁ ∈ A₂, ∀ x₂ ∈ B₂, ‖x₁ - x₂‖ ≤ 1)
    (hpar : ∀ t₁ ∈ A₁, ∀ t₂ ∈ B₁, ∀ x₁ ∈ A₂, ∀ x₂ ∈ B₂, dPar (t₁, x₁) (t₂, x₂) ≤ ρ) :
    ∫⁻ t₁ in A₁, ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁ ∩ Ici t₁, ∫⁻ x₂ in B₂,
      ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume ≤
    (ENNReal.ofReal ρ) ^ (p * γ + (d : ℝ) + 2) * parabolicSlobodeckij T p γ w := by
  let E := EuclideanSpace ℝ (Fin d)
  let q : ℝ := p * γ + (d : ℝ) + 2
  have hq0 : 0 ≤ q := by positivity
  have hρ_ne : (ENNReal.ofReal ρ) ^ q ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top
  have hshift_in : ∀ t₁ x₁,
      (∫⁻ t₂ in B₁ ∩ Ici t₁, ∫⁻ x₂ in B₂,
        ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume) =
      ∫⁻ τ in ((t₁ + ·) ⁻¹' B₁) ∩ Ioi (0 : ℝ≥0), ∫⁻ h in (x₁ + ·) ⁻¹' B₂,
        ‖w (t₁ + τ, x₁ + h) - w (t₁, x₁)‖ₑ ^ p ∂volume ∂nnvolume := by
    intro t₁ x₁
    have hm1 : Measurable (fun t₂ : ℝ≥0 ↦
        ∫⁻ x₂ in B₂, ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume) :=
      Measurable.lintegral_prod_right'
        (((hw.comp (measurable_const.prodMk measurable_const)).sub
          (hw.comp (measurable_fst.prodMk measurable_snd))).eNorm.pow_const p)
    rw [lintegral_nnvolume_inter_Ici t₁ hB₁ hm1,
      ← setLIntegral_congr (ae_eq_inter_Ioi_zero ((t₁ + ·) ⁻¹' B₁))]
    refine setLIntegral_congr_fun ((hB₁.preimage (measurable_const_add t₁)).inter
      measurableSet_Ioi) fun τ _ ↦ ?_
    rw [← lintegral_indicator hB₂,
      ← lintegral_add_left_eq_self (fun x₂ : E ↦
        B₂.indicator (fun x₂ ↦ ‖w (t₁, x₁) - w (t₁ + τ, x₂)‖ₑ ^ p) x₂) x₁,
      ← lintegral_indicator (hB₂.preimage (measurable_const_add x₁))]
    congr 1; ext h
    by_cases hh : x₁ + h ∈ B₂
    · have hh' : h ∈ (x₁ + ·) ⁻¹' B₂ := hh
      rw [indicator_of_mem hh, indicator_of_mem hh', eNorm_sub_rev]
    · have hh' : h ∉ (x₁ + ·) ⁻¹' B₂ := hh
      rw [indicator_of_notMem hh, indicator_of_notMem hh']
  rw [← setLIntegral_congr (ae_eq_inter_Ioi_zero A₁)]
  let K : ℝ≥0 → E → ℝ≥0 → E → ℝ≥0∞ := fun τ h t₁ x₁ ↦
    (Ioc (0 : ℝ≥0) (min 1 T)).indicator (fun τ ↦
      (closedBall (0 : E) 1).indicator (fun h ↦
        (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-q) *
          (Ioc (0 : ℝ≥0) (T - τ)).indicator (fun t₁ ↦
            ‖w (t₁ + τ, x₁ + h) - w (t₁, x₁)‖ₑ ^ p) t₁) h) τ
  have hK_meas : Measurable (fun z : (ℝ≥0 × E) × (ℝ≥0 × E) ↦ K z.1.1 z.1.2 z.2.1 z.2.2) := by
    have hw_diff : Measurable (fun z : (ℝ≥0 × E) × (ℝ≥0 × E) ↦
        ‖w (z.2.1 + z.1.1, z.2.2 + z.1.2) - w (z.2.1, z.2.2)‖ₑ ^ p) :=
      ((hw.comp (((measurable_fst.comp measurable_snd).add
        (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_snd).add
          (measurable_snd.comp measurable_fst)))).sub
        (hw.comp measurable_snd)).eNorm.pow_const p
    have hwt : Measurable (fun z : (ℝ≥0 × E) × (ℝ≥0 × E) ↦
        (ENNReal.ofReal (Real.sqrt (z.1.1 : ℝ) + ‖z.1.2‖)) ^ (-q)) :=
      (ENNReal.measurable_ofReal.comp
        ((Real.continuous_sqrt.measurable.comp
          (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst))).add
          (continuous_norm.measurable.comp
            (measurable_snd.comp measurable_fst)))).pow_const (-q)
    have hset1 : MeasurableSet {z : (ℝ≥0 × E) × (ℝ≥0 × E) |
        z.1.1 ∈ Ioc (0 : ℝ≥0) (min 1 T)} :=
      measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)
    have hset2 : MeasurableSet {z : (ℝ≥0 × E) × (ℝ≥0 × E) |
        z.1.2 ∈ closedBall (0 : E) 1} :=
      measurableSet_closedBall.preimage (measurable_snd.comp measurable_fst)
    have hset3 : MeasurableSet {z : (ℝ≥0 × E) × (ℝ≥0 × E) |
        z.2.1 ∈ Ioc (0 : ℝ≥0) (T - z.1.1)} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le (measurable_fst.comp measurable_snd)
          (measurable_const.sub (measurable_fst.comp measurable_fst)))
    have heq : (fun z : (ℝ≥0 × E) × (ℝ≥0 × E) ↦ K z.1.1 z.1.2 z.2.1 z.2.2) =
        {z | z.1.1 ∈ Ioc (0 : ℝ≥0) (min 1 T)}.indicator
          ({z | z.1.2 ∈ closedBall (0 : E) 1}.indicator
            (fun z ↦ (ENNReal.ofReal (Real.sqrt (z.1.1 : ℝ) + ‖z.1.2‖)) ^ (-q) *
              {z | z.2.1 ∈ Ioc (0 : ℝ≥0) (T - z.1.1)}.indicator
                (fun z ↦ ‖w (z.2.1 + z.1.1, z.2.2 + z.1.2) - w (z.2.1, z.2.2)‖ₑ ^ p) z)) := by
      ext ⟨⟨τ, h⟩, ⟨t₁, x₁⟩⟩
      by_cases h1 : τ ∈ Ioc (0 : ℝ≥0) (min 1 T) <;>
        by_cases h2 : h ∈ closedBall (0 : E) 1 <;>
        by_cases h3 : t₁ ∈ Ioc (0 : ℝ≥0) (T - τ) <;>
        simp only [K, Set.indicator, Set.mem_ofPred_eq, h1, h2, h3, ↓reduceIte]
    rw [heq]
    exact ((hwt.mul (hw_diff.indicator hset3)).indicator hset2).indicator hset1
  have hpt : ∀ t₁ ∈ A₁ ∩ Ioi (0 : ℝ≥0), ∀ x₁ ∈ A₂,
      (∫⁻ t₂ in B₁ ∩ Ici t₁, ∫⁻ x₂ in B₂,
        ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume) ≤
      (ENNReal.ofReal ρ) ^ q * ∫⁻ τ, ∫⁻ h, K τ h t₁ x₁ ∂volume ∂nnvolume := by
    intro t₁ ht₁ x₁ hx₁
    rw [hshift_in t₁ x₁, ← lintegral_const_mul' _ _ hρ_ne,
      ← lintegral_indicator ((hB₁.preimage (measurable_const_add t₁)).inter measurableSet_Ioi)]
    refine lintegral_mono fun τ ↦ ?_
    by_cases hτ : τ ∈ ((t₁ + ·) ⁻¹' B₁) ∩ Ioi (0 : ℝ≥0)
    · rw [indicator_of_mem hτ, ← lintegral_indicator (hB₂.preimage (measurable_const_add x₁)),
        ← lintegral_const_mul' _ _ hρ_ne]
      refine lintegral_mono fun h ↦ ?_
      by_cases hh : h ∈ (x₁ + ·) ⁻¹' B₂
      · rw [indicator_of_mem hh]
        have ht₂ : t₁ + τ ∈ B₁ := hτ.1
        have hτ0 : (0 : ℝ≥0) < τ := hτ.2
        have hx₂ : x₁ + h ∈ B₂ := hh
        have hτ_le1 : τ ≤ 1 := by
          have h1 := ht_le t₁ ht₁.1 (t₁ + τ) ht₂
          have heq : |(t₁ : ℝ) - ((t₁ + τ : ℝ≥0) : ℝ)| = (τ : ℝ) := by
            rw [NNReal.coe_add, sub_add_cancel_left, abs_neg, abs_of_nonneg (NNReal.coe_nonneg τ)]
          rw [heq] at h1
          exact_mod_cast h1
        have hτ_leT : τ ≤ T := (le_add_left le_rfl).trans (hB₁T ht₂).2
        have hτ_mem : τ ∈ Ioc (0 : ℝ≥0) (min 1 T) := ⟨hτ0, le_min hτ_le1 hτ_leT⟩
        have hh_mem : h ∈ closedBall (0 : E) 1 := by
          rw [mem_closedBall_zero_iff]
          have h1 := hx_le x₁ hx₁ (x₁ + h) hx₂
          simpa [sub_add_cancel_left, norm_neg] using h1
        have ht₁_mem : t₁ ∈ Ioc (0 : ℝ≥0) (T - τ) :=
          ⟨ht₁.2, le_tsub_of_add_le_right (hB₁T ht₂).2⟩
        have hr_pos : 0 < Real.sqrt (τ : ℝ) + ‖h‖ :=
          add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hτ0)) (norm_nonneg h)
        have hr_le : Real.sqrt (τ : ℝ) + ‖h‖ ≤ ρ := by
          have h1 := hpar t₁ ht₁.1 (t₁ + τ) ht₂ x₁ hx₁ (x₁ + h) hx₂
          simpa [dPar_def, NNReal.coe_add, sub_add_cancel_left, abs_neg,
            abs_of_nonneg (NNReal.coe_nonneg τ), norm_neg] using h1
        have h1_le : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal ρ) ^ q *
            (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-q) := by
          rw [ENNReal.ofReal_rpow_of_pos hρ, ENNReal.ofReal_rpow_of_pos hr_pos,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (1 : ℝ) = ρ ^ q * ρ ^ (-q) := by
                rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
            _ ≤ ρ ^ q * (Real.sqrt (τ : ℝ) + ‖h‖) ^ (-q) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ.le _)
                rw [Real.rpow_neg hρ.le, Real.rpow_neg hr_pos.le]
                exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos q)
                  (Real.rpow_le_rpow hr_pos.le hr_le hq0)
        simp only [K, indicator_of_mem hτ_mem, indicator_of_mem hh_mem, indicator_of_mem ht₁_mem]
        calc ‖w (t₁ + τ, x₁ + h) - w (t₁, x₁)‖ₑ ^ p
            = 1 * ‖w (t₁ + τ, x₁ + h) - w (t₁, x₁)‖ₑ ^ p := (one_mul _).symm
          _ ≤ ((ENNReal.ofReal ρ) ^ q *
                (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-q)) *
                ‖w (t₁ + τ, x₁ + h) - w (t₁, x₁)‖ₑ ^ p :=
              mul_le_mul_of_nonneg_right h1_le (zero_le (a := _))
          _ = (ENNReal.ofReal ρ) ^ q *
                ((ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-q) *
                  ‖w (t₁ + τ, x₁ + h) - w (t₁, x₁)‖ₑ ^ p) := mul_assoc _ _ _
      · rw [indicator_of_notMem hh]; exact zero_le (a := _)
    · rw [indicator_of_notMem hτ]; exact zero_le (a := _)
  have hswap_gen : ∀ (G : ℝ≥0 → E → ℝ≥0 → E → ℝ≥0∞),
      Measurable (fun z : (ℝ≥0 × E) × (ℝ≥0 × E) ↦ G z.1.1 z.1.2 z.2.1 z.2.2) →
      (∫⁻ t₁, ∫⁻ x₁, ∫⁻ τ, ∫⁻ h, G τ h t₁ x₁ ∂volume ∂nnvolume ∂volume ∂nnvolume) =
      ∫⁻ τ, ∫⁻ h, ∫⁻ t₁, ∫⁻ x₁, G τ h t₁ x₁ ∂volume ∂nnvolume ∂volume ∂nnvolume := by
    intro G hG
    let μ : Measure (ℝ≥0 × E) := nnvolume.prod volume
    have hG_swap : Measurable (fun z : (ℝ≥0 × E) × (ℝ≥0 × E) ↦ G z.2.1 z.2.2 z.1.1 z.1.2) :=
      hG.comp measurable_swap
    have h1 : (∫⁻ t₁, ∫⁻ x₁, ∫⁻ τ, ∫⁻ h, G τ h t₁ x₁ ∂volume ∂nnvolume ∂volume ∂nnvolume) =
        ∫⁻ u : ℝ≥0 × E, ∫⁻ r : ℝ≥0 × E, G r.1 r.2 u.1 u.2 ∂μ ∂μ := by
      rw [lintegral_prod (fun u : ℝ≥0 × E ↦ ∫⁻ r : ℝ≥0 × E, G r.1 r.2 u.1 u.2 ∂μ)
        hG_swap.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr fun t₁ ↦ lintegral_congr fun x₁ ↦ ?_
      exact (lintegral_prod (fun r : ℝ≥0 × E ↦ G r.1 r.2 t₁ x₁)
        (show Measurable (fun r : ℝ≥0 × E ↦ G r.1 r.2 t₁ x₁) from
          hG.comp (measurable_id.prodMk (measurable_const (a := (t₁, x₁))))).aemeasurable).symm
    have h2 : (∫⁻ τ, ∫⁻ h, ∫⁻ t₁, ∫⁻ x₁, G τ h t₁ x₁ ∂volume ∂nnvolume ∂volume ∂nnvolume) =
        ∫⁻ r : ℝ≥0 × E, ∫⁻ u : ℝ≥0 × E, G r.1 r.2 u.1 u.2 ∂μ ∂μ := by
      rw [lintegral_prod (fun r : ℝ≥0 × E ↦ ∫⁻ u : ℝ≥0 × E, G r.1 r.2 u.1 u.2 ∂μ)
        hG.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr fun τ ↦ lintegral_congr fun h ↦ ?_
      exact (lintegral_prod (fun u : ℝ≥0 × E ↦ G τ h u.1 u.2)
        (show Measurable (fun u : ℝ≥0 × E ↦ G τ h u.1 u.2) from
          hG.comp ((measurable_const (a := (τ, h))).prodMk measurable_id)).aemeasurable).symm
    rw [h1, h2]
    exact lintegral_lintegral_swap
      (show AEMeasurable (Function.uncurry fun u r : ℝ≥0 × E ↦ G r.1 r.2 u.1 u.2)
        (μ.prod μ) from hG_swap.aemeasurable)
  calc ∫⁻ t₁ in A₁ ∩ Ioi (0 : ℝ≥0), ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁ ∩ Ici t₁, ∫⁻ x₂ in B₂,
        ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume
      ≤ ∫⁻ t₁ in A₁ ∩ Ioi (0 : ℝ≥0), ∫⁻ x₁ in A₂,
          (ENNReal.ofReal ρ) ^ q *
            ∫⁻ τ, ∫⁻ h, K τ h t₁ x₁ ∂volume ∂nnvolume ∂volume ∂nnvolume :=
        setLIntegral_mono' (hA₁.inter measurableSet_Ioi) fun t₁ ht₁ ↦
          setLIntegral_mono' hA₂ fun x₁ hx₁ ↦ hpt t₁ ht₁ x₁ hx₁
    _ ≤ ∫⁻ t₁, ∫⁻ x₁,
          (ENNReal.ofReal ρ) ^ q *
            ∫⁻ τ, ∫⁻ h, K τ h t₁ x₁ ∂volume ∂nnvolume ∂volume ∂nnvolume :=
        (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _)
    _ = (ENNReal.ofReal ρ) ^ q *
          ∫⁻ t₁, ∫⁻ x₁, ∫⁻ τ, ∫⁻ h, K τ h t₁ x₁ ∂volume ∂nnvolume ∂volume ∂nnvolume := by
        simp_rw [lintegral_const_mul' _ _ hρ_ne]
    _ = (ENNReal.ofReal ρ) ^ q *
          ∫⁻ τ, ∫⁻ h, ∫⁻ t₁, ∫⁻ x₁, K τ h t₁ x₁ ∂volume ∂nnvolume ∂volume ∂nnvolume := by
        rw [hswap_gen K hK_meas]
    _ = (ENNReal.ofReal ρ) ^ q * parabolicSlobodeckij T p γ w := by
        congr 1
        rw [parabolicSlobodeckij_def, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun τ ↦ ?_
        by_cases hτ : τ ∈ Ioc (0 : ℝ≥0) (min 1 T)
        · rw [indicator_of_mem hτ, ← lintegral_indicator measurableSet_closedBall]
          refine lintegral_congr fun h ↦ ?_
          by_cases hh : h ∈ closedBall (0 : E) 1
          · rw [indicator_of_mem hh]
            have hr_pos : 0 < Real.sqrt (τ : ℝ) + ‖h‖ :=
              add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hτ.1)) (norm_nonneg h)
            have hw_ne : (ENNReal.ofReal (Real.sqrt (τ : ℝ) + ‖h‖)) ^ (-q) ≠ ⊤ := by
              rw [ENNReal.ofReal_rpow_of_pos hr_pos]; exact ENNReal.ofReal_ne_top
            simp only [K, indicator_of_mem hτ, indicator_of_mem hh]
            simp_rw [lintegral_const_mul' _ _ hw_ne]
            congr 1
            rw [← lintegral_indicator measurableSet_Ioc]
            refine lintegral_congr fun t₁ ↦ ?_
            by_cases ht₁ : t₁ ∈ Ioc (0 : ℝ≥0) (T - τ)
            · simp [indicator_of_mem ht₁]; rfl
            · simp [indicator_of_notMem ht₁]
          · simp [K, indicator_of_notMem hh]
        · simp [K, indicator_of_notMem hτ]

/-- Unified two-sided double-integral control on any pair of measurable boxes `A₁ × A₂` and
`B₁ × B₂` inside `[0, T] × ℝ^d` with pairwise parabolic separation `≤ ρ`. -/
private theorem lintegral_double_enorm_sub_rpow_le {d : ℕ} {T : ℝ≥0} {p γ ρ : ℝ}
    (hp : 0 < p) (hγ : 0 ≤ γ) (hρ : 0 < ρ)
    {w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hw : Measurable w)
    {A₁ B₁ : Set ℝ≥0} {A₂ B₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hA₁ : MeasurableSet A₁) (hB₁ : MeasurableSet B₁)
    (hA₂ : MeasurableSet A₂) (hB₂ : MeasurableSet B₂)
    (hA₁T : A₁ ⊆ Icc (0 : ℝ≥0) T) (hB₁T : B₁ ⊆ Icc (0 : ℝ≥0) T)
    (ht_le : ∀ t₁ ∈ A₁, ∀ t₂ ∈ B₁, |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1)
    (hx_le : ∀ x₁ ∈ A₂, ∀ x₂ ∈ B₂, ‖x₁ - x₂‖ ≤ 1)
    (hpar : ∀ t₁ ∈ A₁, ∀ t₂ ∈ B₁, ∀ x₁ ∈ A₂, ∀ x₂ ∈ B₂, dPar (t₁, x₁) (t₂, x₂) ≤ ρ) :
    ∫⁻ t₁ in A₁, ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁, ∫⁻ x₂ in B₂,
      ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume ≤
    2 * (ENNReal.ofReal ρ) ^ (p * γ + (d : ℝ) + 2) * parabolicSlobodeckij T p γ w := by
  let E := EuclideanSpace ℝ (Fin d)
  let μA : Measure (ℝ≥0 × E) := (nnvolume.restrict A₁).prod (volume.restrict A₂)
  let μB : Measure (ℝ≥0 × E) := (nnvolume.restrict B₁).prod (volume.restrict B₂)
  have hsplit : ∀ t₁ x₁,
      (∫⁻ t₂ in B₁, ∫⁻ x₂ in B₂, ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume) ≤
      (∫⁻ t₂ in B₁ ∩ Ici t₁, ∫⁻ x₂ in B₂, ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume) +
      (∫⁻ t₂ in B₁ ∩ Iic t₁, ∫⁻ x₂ in B₂, ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume) := by
    intro t₁ x₁
    have hsub : B₁ ⊆ (B₁ ∩ Ici t₁) ∪ (B₁ ∩ Iic t₁) := fun t₂ ht₂ ↦ by
      rcases le_total t₁ t₂ with hle | hle
      · exact Or.inl ⟨ht₂, hle⟩
      · exact Or.inr ⟨ht₂, hle⟩
    exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
  have h1 := lintegral_double_enorm_sub_rpow_le_of_le hp hγ hρ hw hA₁ hB₁ hA₂ hB₂
    hB₁T ht_le hx_le hpar
  have h2_swap : (∫⁻ t₁ in A₁, ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁ ∩ Iic t₁, ∫⁻ x₂ in B₂,
      ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume) =
      ∫⁻ t₂ in B₁, ∫⁻ x₂ in B₂, ∫⁻ t₁ in A₁ ∩ Ici t₂, ∫⁻ x₁ in A₂,
        ‖w (t₂, x₂) - w (t₁, x₁)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume := by
    let F : (ℝ≥0 × E) × (ℝ≥0 × E) → ℝ≥0∞ := fun z ↦
      {z : (ℝ≥0 × E) × (ℝ≥0 × E) | z.2.1 ≤ z.1.1}.indicator
        (fun z ↦ ‖w z.1 - w z.2‖ₑ ^ p) z
    have hF_meas : Measurable F :=
      (((hw.comp measurable_fst).sub (hw.comp measurable_snd)).eNorm.pow_const p).indicator
        (measurableSet_le (measurable_fst.comp measurable_snd)
          (measurable_fst.comp measurable_fst))
    have hF_swap : Measurable (fun z : (ℝ≥0 × E) × (ℝ≥0 × E) ↦ F (z.2, z.1)) :=
      hF_meas.comp measurable_swap
    have hL : (∫⁻ t₁ in A₁, ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁ ∩ Iic t₁, ∫⁻ x₂ in B₂,
        ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume) =
        ∫⁻ z₁, ∫⁻ z₂, F (z₁, z₂) ∂μB ∂μA := by
      rw [lintegral_prod (fun z₁ : ℝ≥0 × E ↦ ∫⁻ z₂ : ℝ≥0 × E, F (z₁, z₂) ∂μB)
        hF_meas.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr fun t₁ ↦ lintegral_congr fun x₁ ↦ ?_
      rw [lintegral_prod (fun z₂ : ℝ≥0 × E ↦ F ((t₁, x₁), z₂))
          (show Measurable (fun z₂ : ℝ≥0 × E ↦ F ((t₁, x₁), z₂)) from
            hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable,
        inter_comm B₁ (Iic t₁), ← Measure.restrict_restrict measurableSet_Iic,
        ← lintegral_indicator measurableSet_Iic]
      refine lintegral_congr fun t₂ ↦ ?_
      by_cases hle : t₂ ≤ t₁
      · rw [indicator_of_mem (show t₂ ∈ Iic t₁ from hle)]
        refine lintegral_congr fun y ↦ ?_
        simp [F, hle]
      · rw [indicator_of_notMem (show t₂ ∉ Iic t₁ from hle)]
        symm
        calc ∫⁻ y in B₂, F ((t₁, x₁), (t₂, y)) ∂volume
            = ∫⁻ _y in B₂, (0 : ℝ≥0∞) ∂volume := lintegral_congr fun y ↦ by simp [F, hle]
          _ = 0 := lintegral_zero
    have hR : (∫⁻ t₂ in B₁, ∫⁻ x₂ in B₂, ∫⁻ t₁ in A₁ ∩ Ici t₂, ∫⁻ x₁ in A₂,
        ‖w (t₂, x₂) - w (t₁, x₁)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume) =
        ∫⁻ z₂, ∫⁻ z₁, F (z₁, z₂) ∂μA ∂μB := by
      rw [lintegral_prod (fun z₂ : ℝ≥0 × E ↦ ∫⁻ z₁ : ℝ≥0 × E, F (z₁, z₂) ∂μA)
        hF_swap.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr fun t₂ ↦ lintegral_congr fun x₂ ↦ ?_
      rw [lintegral_prod (fun z₁ : ℝ≥0 × E ↦ F (z₁, (t₂, x₂)))
          (show Measurable (fun z₁ : ℝ≥0 × E ↦ F (z₁, (t₂, x₂))) from
            hF_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable,
        inter_comm A₁ (Ici t₂), ← Measure.restrict_restrict measurableSet_Ici,
        ← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun t₁ ↦ ?_
      by_cases hle : t₂ ≤ t₁
      · rw [indicator_of_mem (show t₁ ∈ Ici t₂ from hle)]
        refine lintegral_congr fun y ↦ ?_
        simp [F, hle, eNorm_sub_rev]
      · rw [indicator_of_notMem (show t₁ ∉ Ici t₂ from hle)]
        symm
        calc ∫⁻ y in A₂, F ((t₁, y), (t₂, x₂)) ∂volume
            = ∫⁻ _y in A₂, (0 : ℝ≥0∞) ∂volume := lintegral_congr fun y ↦ by simp [F, hle]
          _ = 0 := lintegral_zero
    rw [hL, hR]
    exact lintegral_lintegral_swap
      (show AEMeasurable (Function.uncurry fun z₁ z₂ : ℝ≥0 × E ↦ F (z₁, z₂))
        (μA.prod μB) from hF_meas.aemeasurable)
  have h2 : (∫⁻ t₂ in B₁, ∫⁻ x₂ in B₂, ∫⁻ t₁ in A₁ ∩ Ici t₂, ∫⁻ x₁ in A₂,
      ‖w (t₂, x₂) - w (t₁, x₁)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume) ≤
      (ENNReal.ofReal ρ) ^ (p * γ + (d : ℝ) + 2) * parabolicSlobodeckij T p γ w :=
    lintegral_double_enorm_sub_rpow_le_of_le hp hγ hρ hw hB₁ hA₁ hB₂ hA₂ hA₁T
      (fun t₂ ht₂ t₁ ht₁ ↦ by rw [abs_sub_comm]; exact ht_le t₁ ht₁ t₂ ht₂)
      (fun x₂ hx₂ x₁ hx₁ ↦ by rw [norm_sub_rev]; exact hx_le x₁ hx₁ x₂ hx₂)
      (fun t₂ ht₂ t₁ ht₁ x₂ hx₂ x₁ hx₁ ↦ by
        rw [dPar_symm]; exact hpar t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂)
  have hsum_meas : ∀ t₁ : ℝ≥0,
      Measurable (fun x₁ : E ↦
        ∫⁻ t₂ in B₁ ∩ Ici t₁, ∫⁻ x₂ in B₂, ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume) :=
    fun t₁ ↦ Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
      (((hw.comp (measurable_const.prodMk (measurable_fst.comp measurable_fst))).sub
        (hw.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const p))
  have hsum_meas' : Measurable (fun t₁ : ℝ≥0 ↦ ∫⁻ x₁ in A₂,
      ∫⁻ t₂ in B₁ ∩ Ici t₁, ∫⁻ x₂ in B₂, ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume
        ∂volume) := by
    have heq : (fun t₁ : ℝ≥0 ↦ ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁ ∩ Ici t₁, ∫⁻ x₂ in B₂,
        ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume ∂volume) =
        fun t₁ : ℝ≥0 ↦ ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁, (Ici t₁).indicator
          (fun t₂ ↦ ∫⁻ x₂ in B₂, ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume) t₂ ∂nnvolume ∂volume := by
      ext t₁; refine lintegral_congr fun x₁ ↦ ?_
      rw [inter_comm B₁ (Ici t₁), ← Measure.restrict_restrict measurableSet_Ici,
        ← lintegral_indicator measurableSet_Ici]
    rw [heq]
    have hinner : Measurable (fun u : (ℝ≥0 × E) × ℝ≥0 ↦
        (Ici u.1.1).indicator
          (fun t₂ ↦ ∫⁻ x₂ in B₂, ‖w (u.1.1, u.1.2) - w (t₂, x₂)‖ₑ ^ p ∂volume) u.2) := by
      have hm_in : Measurable (fun u : (ℝ≥0 × E) × ℝ≥0 ↦
          ∫⁻ x₂ in B₂, ‖w (u.1.1, u.1.2) - w (u.2, x₂)‖ₑ ^ p ∂volume) :=
        Measurable.lintegral_prod_right'
          (((hw.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp (measurable_fst.comp measurable_fst)))).sub
            (hw.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const
            p)
      have heq' : (fun u : (ℝ≥0 × E) × ℝ≥0 ↦
          (Ici u.1.1).indicator
            (fun t₂ ↦ ∫⁻ x₂ in B₂, ‖w (u.1.1, u.1.2) - w (t₂, x₂)‖ₑ ^ p ∂volume) u.2) =
          {u : (ℝ≥0 × E) × ℝ≥0 | u.1.1 ≤ u.2}.indicator
            (fun u ↦ ∫⁻ x₂ in B₂, ‖w (u.1.1, u.1.2) - w (u.2, x₂)‖ₑ ^ p ∂volume) := by
        ext ⟨⟨t₁, x₁⟩, t₂⟩; simp [Set.indicator]
      rw [heq']
      exact hm_in.indicator (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd)
    exact hinner.lintegral_prod_right'.lintegral_prod_right'
  calc ∫⁻ t₁ in A₁, ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁, ∫⁻ x₂ in B₂,
        ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume
      ≤ ∫⁻ t₁ in A₁, ∫⁻ x₁ in A₂,
          ((∫⁻ t₂ in B₁ ∩ Ici t₁, ∫⁻ x₂ in B₂,
              ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume) +
           (∫⁻ t₂ in B₁ ∩ Iic t₁, ∫⁻ x₂ in B₂,
              ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume)) ∂volume ∂nnvolume :=
        lintegral_mono fun t₁ ↦ lintegral_mono fun x₁ ↦ hsplit t₁ x₁
    _ = (∫⁻ t₁ in A₁, ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁ ∩ Ici t₁, ∫⁻ x₂ in B₂,
          ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume) +
        (∫⁻ t₁ in A₁, ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁ ∩ Iic t₁, ∫⁻ x₂ in B₂,
          ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume) := by
        rw [lintegral_congr fun t₁ ↦ lintegral_add_left (hsum_meas t₁) _]
        exact lintegral_add_left hsum_meas' _
    _ ≤ (ENNReal.ofReal ρ) ^ (p * γ + (d : ℝ) + 2) * parabolicSlobodeckij T p γ w +
        (ENNReal.ofReal ρ) ^ (p * γ + (d : ℝ) + 2) * parabolicSlobodeckij T p γ w := by
        rw [h2_swap]; exact add_le_add h1 h2
    _ = 2 * (ENNReal.ofReal ρ) ^ (p * γ + (d : ℝ) + 2) * parabolicSlobodeckij T p γ w := by
        rw [two_mul, add_mul]

end ParabolicDefinitions

/-! ### Deterministic parabolic Morrey–Slobodeckij embedding -/

section DeterministicMorrey

/-- Time interval of length `r²` inside `[0, T]` anchored at `t ≤ T`, nested monotonically in `r`.
-/
private noncomputable def parTimeInt (T t : ℝ≥0) (r : ℝ) : Set ℝ≥0 :=
  if (t : ℝ) ≤ (T : ℝ) / 2 then
    Icc t (t + ⟨r ^ 2, sq_nonneg r⟩)
  else
    Icc (t - ⟨r ^ 2, sq_nonneg r⟩) t

/-- `parTimeInt T t r` is compact (and hence measurable). -/
private theorem isCompact_parTimeInt (T t : ℝ≥0) (r : ℝ) : IsCompact (parTimeInt T t r) := by
  unfold parTimeInt; split_ifs <;> exact isCompact_Icc

/-- `parTimeInt T t r` is measurable. -/
private theorem measurableSet_parTimeInt (T t : ℝ≥0) (r : ℝ) :
    MeasurableSet (parTimeInt T t r) :=
  (isCompact_parTimeInt T t r).measurableSet

/-- `parTimeInt T t r ⊆ [0, T]` whenever `t ≤ T` and `r² ≤ T / 2`. -/
private theorem parTimeInt_subset_Icc {T t : ℝ≥0} {r : ℝ} (ht : t ≤ T)
    (hr : r ^ 2 ≤ (T : ℝ) / 2) : parTimeInt T t r ⊆ Icc (0 : ℝ≥0) T := by
  unfold parTimeInt
  split_ifs with h
  · intro s hs
    refine ⟨zero_le (a := s), ?_⟩
    have h1 : (s : ℝ) ≤ (t : ℝ) + r ^ 2 := by exact_mod_cast hs.2
    have h2 : (s : ℝ) ≤ (T : ℝ) := by linarith
    exact_mod_cast h2
  · intro s hs
    exact ⟨zero_le (a := s), hs.2.trans ht⟩

/-- `nnvolume (parTimeInt T t r) = ENNReal.ofReal (r²)` whenever `t ≤ T` and `r² ≤ T / 2`. -/
private theorem nnvolume_parTimeInt {T t : ℝ≥0} {r : ℝ} (hr : r ^ 2 ≤ (T : ℝ) / 2) :
    nnvolume (parTimeInt T t r) = ENNReal.ofReal (r ^ 2) := by
  let a : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
  have ha_coe : (a : ℝ≥0∞) = ENNReal.ofReal (r ^ 2) :=
    (ENNReal.ofReal_eq_coe_nnreal (sq_nonneg r)).symm
  unfold parTimeInt
  split_ifs with h
  · rw [nnvolume_Icc, show (t + a : ℝ≥0) - t = a from add_tsub_cancel_left t a, ha_coe]
  · push Not at h
    have hle : a ≤ t := by exact_mod_cast (hr.trans h.le)
    rw [nnvolume_Icc, show t - (t - a) = a from tsub_tsub_cancel_of_le hle, ha_coe]

/-- Every `s ∈ parTimeInt T t r` satisfies `|(s : ℝ) - (t : ℝ)| ≤ r²`. -/
private theorem abs_sub_le_of_mem_parTimeInt {T t : ℝ≥0} {r : ℝ} (hr : r ^ 2 ≤ (T : ℝ) / 2)
    {s : ℝ≥0} (hs : s ∈ parTimeInt T t r) : |(s : ℝ) - (t : ℝ)| ≤ r ^ 2 := by
  unfold parTimeInt at hs
  split_ifs at hs with h
  · have h1 : (t : ℝ) ≤ (s : ℝ) := hs.1
    have h2 : (s : ℝ) ≤ (t : ℝ) + r ^ 2 := by exact_mod_cast hs.2
    rw [abs_of_nonneg (by linarith)]; linarith
  · push Not at h
    have hle : (⟨r ^ 2, sq_nonneg r⟩ : ℝ≥0) ≤ t := by exact_mod_cast (hr.trans h.le)
    have h1 : (t : ℝ) - r ^ 2 ≤ (s : ℝ) := by
      have := NNReal.coe_le_coe.mpr hs.1
      rwa [NNReal.coe_sub hle] at this
    have h2 : (s : ℝ) ≤ (t : ℝ) := hs.2
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Parabolic cylinder average of `w` over `parTimeInt T z.1 r × closedBall z.2 r`. -/
private noncomputable def parAvg {d : ℕ} (T : ℝ≥0)
    (w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  (∫ t in parTimeInt T z.1 r, ∫ x in closedBall z.2 r, w (t, x) ∂volume ∂nnvolume) /
    ((volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ (d + 2))

/-- Product measure of the parabolic cylinder `parTimeInt T z.1 r × closedBall z.2 r`. -/
private theorem measure_parCyl {d : ℕ} {T t : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr0 : 0 ≤ r) (hrT : r ^ 2 ≤ (T : ℝ) / 2) :
    ((nnvolume.restrict (parTimeInt T t r)).prod (volume.restrict (closedBall x r))) univ =
      ENNReal.ofReal ((volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        r ^ (d + 2)) := by
  rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    nnvolume_parTimeInt hrT, Measure.addHaar_closedBall' volume x hr0, finrank_euclideanSpace_fin]
  have hfin : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_mul (pow_nonneg hr0 d), ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1; ring

/-- Comparison of two parabolic cylinder averages via the unified double-integral bound. -/
private theorem abs_parAvg_sub_le {d : ℕ} {T : ℝ≥0} {p γ ρ r₁ r₂ : ℝ}
    (hp : 1 ≤ p) (hγ : 0 ≤ γ) (hρ : 0 < ρ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₁T : r₁ ^ 2 ≤ (T : ℝ) / 2) (hr₂T : r₂ ^ 2 ≤ (T : ℝ) / 2)
    {w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hw : Continuous w)
    (hJ : parabolicSlobodeckij T p γ w < ⊤)
    {z₁ z₂ : ℝ≥0 × EuclideanSpace ℝ (Fin d)} (hz₁ : z₁.1 ≤ T) (hz₂ : z₂.1 ≤ T)
    (ht_le : ∀ t₁ ∈ parTimeInt T z₁.1 r₁, ∀ t₂ ∈ parTimeInt T z₂.1 r₂,
      |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1)
    (hx_le : ∀ x₁ ∈ closedBall z₁.2 r₁, ∀ x₂ ∈ closedBall z₂.2 r₂, ‖x₁ - x₂‖ ≤ 1)
    (hpar : ∀ t₁ ∈ parTimeInt T z₁.1 r₁, ∀ t₂ ∈ parTimeInt T z₂.1 r₂,
      ∀ x₁ ∈ closedBall z₁.2 r₁, ∀ x₂ ∈ closedBall z₂.2 r₂, dPar (t₁, x₁) (t₂, x₂) ≤ ρ) :
    |parAvg T w z₁ r₁ - parAvg T w z₂ r₂| ^ p ≤
      (((volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r₁ ^ (d + 2)) *
        ((volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r₂ ^ (d + 2)))⁻¹ *
        (2 * ρ ^ (p * γ + (d : ℝ) + 2) * (parabolicSlobodeckij T p γ w).toReal) := by
  let E := EuclideanSpace ℝ (Fin d)
  let V₁ : ℝ := (volume (closedBall (0 : E) 1)).toReal
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos
    ((Metric.measure_ball_pos volume (0 : E) zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let A₁ := parTimeInt T z₁.1 r₁
  let B₁ := parTimeInt T z₂.1 r₂
  let A₂ := closedBall z₁.2 r₁
  let B₂ := closedBall z₂.2 r₂
  let μA : Measure (ℝ≥0 × E) := (nnvolume.restrict A₁).prod (volume.restrict A₂)
  let μB : Measure (ℝ≥0 × E) := (nnvolume.restrict B₁).prod (volume.restrict B₂)
  have hμA_univ : μA univ = ENNReal.ofReal (V₁ * r₁ ^ (d + 2)) :=
    measure_parCyl hr₁.le hr₁T
  have hμB_univ : μB univ = ENNReal.ofReal (V₁ * r₂ ^ (d + 2)) :=
    measure_parCyl hr₂.le hr₂T
  have hM₁_pos : 0 < V₁ * r₁ ^ (d + 2) := by positivity
  have hM₂_pos : 0 < V₁ * r₂ ^ (d + 2) := by positivity
  have hμA_fin : IsFiniteMeasure μA :=
    ⟨by rw [hμA_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμB_fin : IsFiniteMeasure μB :=
    ⟨by rw [hμB_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμA_toReal : (μA univ).toReal = V₁ * r₁ ^ (d + 2) := by
    rw [hμA_univ, ENNReal.toReal_ofReal hM₁_pos.le]
  have hμB_toReal : (μB univ).toReal = V₁ * r₂ ^ (d + 2) := by
    rw [hμB_univ, ENNReal.toReal_ofReal hM₂_pos.le]
  have hwA_int : Integrable w μA := by
    have hcomp : IsCompact (A₁ ×ˢ A₂) :=
      (isCompact_parTimeInt T z₁.1 r₁).prod (isCompact_closedBall z₁.2 r₁)
    rw [show μA = (nnvolume.prod volume).restrict (A₁ ×ˢ A₂) from Measure.prod_restrict A₁ A₂]
    exact hw.continuousOn.integrableOn_compact hcomp
  have hwB_int : Integrable w μB := by
    have hcomp : IsCompact (B₁ ×ˢ B₂) :=
      (isCompact_parTimeInt T z₂.1 r₂).prod (isCompact_closedBall z₂.2 r₂)
    rw [show μB = (nnvolume.prod volume).restrict (B₁ ×ˢ B₂) from Measure.prod_restrict B₁ B₂]
    exact hw.continuousOn.integrableOn_compact hcomp
  have hprod_int : Integrable (fun q : (ℝ≥0 × E) × (ℝ≥0 × E) ↦ w q.1 - w q.2) (μA.prod μB) :=
    (hwA_int.comp_fst (ν := μB)).sub (hwB_int.comp_snd (μ := μA))
  have hdiff_eq : (∫ q : (ℝ≥0 × E) × (ℝ≥0 × E), (w q.1 - w q.2) ∂(μA.prod μB)) =
      (V₁ * r₁ ^ (d + 2)) * (V₁ * r₂ ^ (d + 2)) * (parAvg T w z₁ r₁ - parAvg T w z₂ r₂) := by
    rw [integral_prod _ hprod_int]
    have hinner : ∀ u : ℝ≥0 × E, (∫ v, (w u - w v) ∂μB) =
        (V₁ * r₂ ^ (d + 2)) * w u - ∫ v, w v ∂μB := fun u ↦ by
      rw [integral_sub (integrable_const (w u)) hwB_int, integral_const, smul_eq_mul,
        Measure.real, hμB_toReal]
    simp_rw [hinner]
    rw [integral_sub (hwA_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real, hμA_toReal]
    have hIA : ∫ u, w u ∂μA =
        ∫ t in A₁, ∫ x in A₂, w (t, x) ∂volume ∂nnvolume := integral_prod w hwA_int
    have hIB : ∫ v, w v ∂μB =
        ∫ t in B₁, ∫ x in B₂, w (t, x) ∂volume ∂nnvolume := integral_prod w hwB_int
    rw [hIA, hIB]
    dsimp only [parAvg, A₁, A₂, B₁, B₂, V₁]
    field_simp [hM₁_pos.ne', hM₂_pos.ne']
  have hjensen := enorm_integral_rpow_le hp hprod_int.aestronglyMeasurable
  have hdouble : (∫⁻ q : (ℝ≥0 × E) × (ℝ≥0 × E), ‖w q.1 - w q.2‖ₑ ^ p ∂(μA.prod μB)) ≤
      2 * (ENNReal.ofReal ρ) ^ (p * γ + (d : ℝ) + 2) * parabolicSlobodeckij T p γ w := by
    have hlhs : (∫⁻ q : (ℝ≥0 × E) × (ℝ≥0 × E), ‖w q.1 - w q.2‖ₑ ^ p ∂(μA.prod μB)) =
        ∫⁻ t₁ in A₁, ∫⁻ x₁ in A₂, ∫⁻ t₂ in B₁, ∫⁻ x₂ in B₂,
          ‖w (t₁, x₁) - w (t₂, x₂)‖ₑ ^ p ∂volume ∂nnvolume ∂volume ∂nnvolume := by
      have hm : Measurable (fun q : (ℝ≥0 × E) × (ℝ≥0 × E) ↦ ‖w q.1 - w q.2‖ₑ ^ p) :=
        (((hw.measurable.comp measurable_fst).sub
          (hw.measurable.comp measurable_snd)).eNorm).pow_const p
      rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr fun t₁ ↦ lintegral_congr fun x₁ ↦ ?_
      exact lintegral_prod (fun v : ℝ≥0 × E ↦ ‖w (t₁, x₁) - w v‖ₑ ^ p)
        (show Measurable (fun v : ℝ≥0 × E ↦ ‖w (t₁, x₁) - w v‖ₑ ^ p) from
          hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    rw [hlhs]
    exact lintegral_double_enorm_sub_rpow_le hp0 hγ hρ hw.measurable
      (measurableSet_parTimeInt T z₁.1 r₁) (measurableSet_parTimeInt T z₂.1 r₂)
      measurableSet_closedBall measurableSet_closedBall
      (parTimeInt_subset_Icc hz₁ hr₁T) (parTimeInt_subset_Icc hz₂ hr₂T) ht_le hx_le hpar
  have hprod_univ : (μA.prod μB) univ =
      ENNReal.ofReal ((V₁ * r₁ ^ (d + 2)) * (V₁ * r₂ ^ (d + 2))) := by
    rw [← univ_prod_univ, Measure.prod_prod, hμA_univ, hμB_univ, ENNReal.ofReal_mul hM₁_pos.le]
  let M : ℝ := (V₁ * r₁ ^ (d + 2)) * (V₁ * r₂ ^ (d + 2))
  have hM_pos : 0 < M := mul_pos hM₁_pos hM₂_pos
  have henn : ENNReal.ofReal ((M * |parAvg T w z₁ r₁ - parAvg T w z₂ r₂|) ^ p) ≤
      ENNReal.ofReal (M ^ (p - 1) * (2 * ρ ^ (p * γ + (d : ℝ) + 2) *
        (parabolicSlobodeckij T p γ w).toReal)) := by
    have hL : ENNReal.ofReal ((M * |parAvg T w z₁ r₁ - parAvg T w z₂ r₂|) ^ p) =
        ‖∫ q : (ℝ≥0 × E) × (ℝ≥0 × E), (w q.1 - w q.2) ∂(μA.prod μB)‖ₑ ^ p := by
      rw [hdiff_eq, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos hM_pos,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM_pos.le (abs_nonneg _)) hp0.le]
    have hR : (μA.prod μB) univ ^ (p - 1) *
        (2 * (ENNReal.ofReal ρ) ^ (p * γ + (d : ℝ) + 2) * parabolicSlobodeckij T p γ w) =
        ENNReal.ofReal (M ^ (p - 1) * (2 * ρ ^ (p * γ + (d : ℝ) + 2) *
          (parabolicSlobodeckij T p γ w).toReal)) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hJ.ne]
      rw [hprod_univ, ENNReal.ofReal_rpow_of_pos hM_pos, ENNReal.ofReal_rpow_of_pos hρ,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg hρ.le _)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_pos.le _)]
    rw [hL, ← hR]
    exact hjensen.trans (mul_le_mul_of_nonneg_left hdouble (zero_le (a := _)))
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
  rw [Real.mul_rpow hM_pos.le (abs_nonneg _)] at hreal
  have hMp_pos : 0 < M ^ p := Real.rpow_pos_of_pos hM_pos p
  have hdiv : M ^ (p - 1) / M ^ p = M⁻¹ := by
    rw [← Real.rpow_sub hM_pos, show p - 1 - p = -1 by ring, Real.rpow_neg_one]
  calc |parAvg T w z₁ r₁ - parAvg T w z₂ r₂| ^ p
      = (M ^ p)⁻¹ * (M ^ p * |parAvg T w z₁ r₁ - parAvg T w z₂ r₂| ^ p) := by
        field_simp [hMp_pos.ne']
    _ ≤ (M ^ p)⁻¹ * (M ^ (p - 1) * (2 * ρ ^ (p * γ + (d : ℝ) + 2) *
          (parabolicSlobodeckij T p γ w).toReal)) :=
        mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hMp_pos.le)
    _ = (M ^ (p - 1) / M ^ p) * (2 * ρ ^ (p * γ + (d : ℝ) + 2) *
          (parabolicSlobodeckij T p γ w).toReal) := by ring
    _ = M⁻¹ * (2 * ρ ^ (p * γ + (d : ℝ) + 2) * (parabolicSlobodeckij T p γ w).toReal) := by
        rw [hdiv]

/-- Continuity of `w` implies `parAvg T w z (r / 2^k) → w z` as `k → ∞`. -/
private theorem tendsto_parAvg_dyadic {d : ℕ} {T : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hrT : r ^ 2 ≤ (T : ℝ) / 2)
    {w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hw : Continuous w)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun k : ℕ ↦ parAvg T w z (r / (2 : ℝ) ^ k)) atTop (𝓝 (w z)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let V₁ : ℝ := (volume (closedBall (0 : E) 1)).toReal
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos
    ((Metric.measure_ball_pos volume (0 : E) zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (hw.continuousAt (x := z)) (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun k : ℕ ↦ r / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, one_div, inv_pow] using h0.const_mul r
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  let rk : ℝ := r / (2 : ℝ) ^ k
  have hrk_pos : 0 < rk := by positivity
  have hrk_le_r : rk ≤ r := div_le_self hr.le (one_le_pow₀ one_le_two)
  have hrk_le1 : rk ≤ 1 := hrk_le_r.trans hr1
  have hrk_lt_δ : rk < δ := by
    have hdist := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_pos hrk_pos] at hdist
  have hrkT : rk ^ 2 ≤ (T : ℝ) / 2 :=
    (sq_le_sq' (by linarith) hrk_le_r).trans hrT
  let A₁ := parTimeInt T z.1 rk
  let A₂ := closedBall z.2 rk
  let μA : Measure (ℝ≥0 × E) := (nnvolume.restrict A₁).prod (volume.restrict A₂)
  have hμA_univ : μA univ = ENNReal.ofReal (V₁ * rk ^ (d + 2)) := measure_parCyl hrk_pos.le hrkT
  have hM_pos : 0 < V₁ * rk ^ (d + 2) := by positivity
  have hμA_fin : IsFiniteMeasure μA := ⟨by rw [hμA_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμA_toReal : (μA univ).toReal = V₁ * rk ^ (d + 2) := by
    rw [hμA_univ, ENNReal.toReal_ofReal hM_pos.le]
  have hwA_int : Integrable w μA := by
    rw [show μA = (nnvolume.prod volume).restrict (A₁ ×ˢ A₂) from Measure.prod_restrict A₁ A₂]
    exact hw.continuousOn.integrableOn_compact
      ((isCompact_parTimeInt T z.1 rk).prod (isCompact_closedBall z.2 rk))
  have hdiff : parAvg T w z rk - w z = (∫ u, (w u - w z) ∂μA) / (V₁ * rk ^ (d + 2)) := by
    rw [integral_sub hwA_int (integrable_const (w z)), integral_const, smul_eq_mul,
      Measure.real, hμA_toReal, integral_prod w hwA_int]
    dsimp only [parAvg, A₁, A₂, V₁]
    have hVne : (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ≠ 0 := hV₁_pos.ne'
    field_simp [hVne, (pow_pos hrk_pos (d + 2)).ne']
  have hbound_ae : ∀ᵐ u ∂μA, ‖w u - w z‖ ≤ ε / 2 := by
    rw [show μA = (nnvolume.prod volume).restrict (A₁ ×ˢ A₂) from Measure.prod_restrict A₁ A₂]
    filter_upwards [ae_restrict_mem
      ((measurableSet_parTimeInt T z.1 rk).prod measurableSet_closedBall)] with u hu
    have ht_dist : dist u.1 z.1 ≤ rk ^ 2 := by
      rw [NNReal.dist_eq]; exact abs_sub_le_of_mem_parTimeInt hrkT hu.1
    have hx_dist : dist u.2 z.2 ≤ rk := mem_closedBall.mp hu.2
    have hsq_le : rk ^ 2 ≤ rk := by nlinarith
    have hu_dist : dist u z < δ :=
      (max_le (ht_dist.trans hsq_le) hx_dist).trans_lt hrk_lt_δ
    exact (hcont hu_dist).le
  have hnorm_le : ‖∫ u, (w u - w z) ∂μA‖ ≤ (ε / 2) * (V₁ * rk ^ (d + 2)) := by
    calc ‖∫ u, (w u - w z) ∂μA‖
        ≤ ∫ u, ‖w u - w z‖ ∂μA := norm_integral_le_integral_norm _
      _ ≤ ∫ _u, (ε / 2) ∂μA := integral_mono_ae (hwA_int.sub (integrable_const _)).norm
            (integrable_const _) hbound_ae
      _ = (ε / 2) * (V₁ * rk ^ (d + 2)) := by
            rw [integral_const, smul_eq_mul, Measure.real, hμA_toReal, mul_comm]
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hM_pos]
  calc |∫ u, (w u - w z) ∂μA| / (V₁ * rk ^ (d + 2))
      ≤ ((ε / 2) * (V₁ * rk ^ (d + 2))) / (V₁ * rk ^ (d + 2)) :=
        div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hnorm_le) hM_pos.le
    _ = ε / 2 := mul_div_cancel_right₀ _ hM_pos.ne'
    _ < ε := half_lt_self hε

/-- **Deterministic parabolic Morrey–Slobodeckij embedding**: if `w : ℝ≥0 × ℝ^d → ℝ` is continuous,
has finite `L^p` norm on `(0, T] × ℝ^d`, and has finite parabolic Slobodeckij seminorm of order
`(p, (d + 2)/p + 2α)`, then `w` is uniformly bounded and space-time `α`-Hölder continuous on
`[0, T] × ℝ^d`. -/
theorem hasFiniteSpaceTimeHolder_of_parabolicSlobodeckij_lt_top
    (d : ℕ) {p : ℝ} {T α : ℝ≥0}
    (hp : 1 ≤ p) (hT : 0 < T) (hα : (0 : ℝ) < α)
    {w : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hw : Continuous w)
    (hLp : (∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖w (t, x)‖ₑ ^ p ∂volume ∂nnvolume) < ⊤)
    (hJ : parabolicSlobodeckij T p (((d : ℝ) + 2) / p + 2 * (α : ℝ)) w < ⊤) :
    (∃ M : ℝ, ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), z.1 ≤ T → |w z| ≤ M) ∧
      (∃ L : ℝ, ∀ z₁ z₂ : ℝ≥0 × EuclideanSpace ℝ (Fin d), z₁.1 ≤ T → z₂.1 ≤ T →
        |w z₁ - w z₂| ≤ L * (dist z₁.1 z₂.1 + dist z₁.2 z₂.2) ^ (α : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : ℝ := ((d : ℝ) + 2) / p + 2 * (α : ℝ)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hγ0 : 0 ≤ γ := by positivity
  let q : ℝ := p * γ + (d : ℝ) + 2
  have hq_eq : q = 2 * p * (α : ℝ) + 2 * ((d : ℝ) + 2) := by
    dsimp only [q, γ]; field_simp [hp0.ne']; ring
  let V₁ : ℝ := (volume (closedBall (0 : E) 1)).toReal
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos
    ((Metric.measure_ball_pos volume (0 : E) zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  let r₀ : ℝ := min (1 / 10) (Real.sqrt ((T : ℝ) / 2))
  have hr₀_pos : 0 < r₀ :=
    lt_min (by norm_num) (Real.sqrt_pos.mpr (half_pos (NNReal.coe_pos.mpr hT)))
  have hr₀_le_tenth : r₀ ≤ 1 / 10 := min_le_left _ _
  have hr₀_sq : r₀ ^ 2 ≤ (T : ℝ) / 2 := by
    have h1 : r₀ ≤ Real.sqrt ((T : ℝ) / 2) := min_le_right _ _
    have h2 : r₀ ^ 2 ≤ (Real.sqrt ((T : ℝ) / 2)) ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg ((T : ℝ) / 2)]) h1
    rwa [Real.sq_sqrt (half_pos (NNReal.coe_pos.mpr hT)).le] at h2
  let Jval : ℝ := (parabolicSlobodeckij T p γ w).toReal
  have hJval0 : 0 ≤ Jval := ENNReal.toReal_nonneg
  -- Step 1: Dyadic step bound `|parAvg(z, r/2) - parAvg(z, r)| ≤ C_step * r^(2α)`
  let C_step : ℝ := ((2 ^ (d + 3 : ℝ) * 3 ^ q / V₁ ^ 2) * Jval) ^ (1 / p)
  have hC_step0 : 0 ≤ C_step := Real.rpow_nonneg (by positivity) _
  have hdyadic : ∀ z : ℝ≥0 × E, z.1 ≤ T → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      |parAvg T w z (r / 2) - parAvg T w z r| ≤ C_step * r ^ (2 * (α : ℝ)) := by
    intro z hz r hr hr_le
    have hr2_pos : 0 < r / 2 := half_pos hr
    have hrT : r ^ 2 ≤ (T : ℝ) / 2 := (sq_le_sq' (by linarith) hr_le).trans hr₀_sq
    have hr2T : (r / 2) ^ 2 ≤ (T : ℝ) / 2 :=
      (sq_le_sq' (by linarith) (by linarith : r / 2 ≤ r)).trans hrT
    have hr_tenth : r ≤ 1 / 10 := hr_le.trans hr₀_le_tenth
    have hstep := abs_parAvg_sub_le hp hγ0 (by positivity : 0 < 3 * r)
      hr2_pos hr hr2T hrT hw hJ hz hz
      (fun t₁ ht₁ t₂ ht₂ ↦ by
        have h1 := abs_sub_le_of_mem_parTimeInt hr2T ht₁
        have h2 := abs_sub_le_of_mem_parTimeInt hrT ht₂
        have htri : |(t₁ : ℝ) - (t₂ : ℝ)| ≤
            |(t₁ : ℝ) - (z.1 : ℝ)| + |(t₂ : ℝ) - (z.1 : ℝ)| := by
          rw [abs_sub_comm (t₂ : ℝ) (z.1 : ℝ)]; exact abs_sub_le _ _ _
        nlinarith)
      (fun x₁ hx₁ x₂ hx₂ ↦ by
        have h1 : ‖x₁ - z.2‖ ≤ r / 2 := mem_closedBall_iff_norm.mp hx₁
        have h2 : ‖x₂ - z.2‖ ≤ r := mem_closedBall_iff_norm.mp hx₂
        have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - z.2‖ + ‖x₂ - z.2‖ := by
          rw [norm_sub_rev x₂ z.2]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith)
      (fun t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂ ↦ by
        have h1 : dPar (t₁, x₁) z ≤ r := by
          simp only [dPar_def]
          have ha : Real.sqrt |(t₁ : ℝ) - (z.1 : ℝ)| ≤ r / 2 := by
            rw [← Real.sqrt_sq hr2_pos.le]
            exact Real.sqrt_le_sqrt (abs_sub_le_of_mem_parTimeInt hr2T ht₁)
          have hb : ‖x₁ - z.2‖ ≤ r / 2 := mem_closedBall_iff_norm.mp hx₁
          linarith
        have h2 : dPar z (t₂, x₂) ≤ 2 * r := by
          rw [dPar_symm]; simp only [dPar_def]
          have ha : Real.sqrt |(t₂ : ℝ) - (z.1 : ℝ)| ≤ r := by
            rw [← Real.sqrt_sq hr.le]
            exact Real.sqrt_le_sqrt (abs_sub_le_of_mem_parTimeInt hrT ht₂)
          have hb : ‖x₂ - z.2‖ ≤ r := mem_closedBall_iff_norm.mp hx₂
          linarith
        exact (dPar_triangle (t₁, x₁) z (t₂, x₂)).trans (by linarith))
    have halg : ((V₁ * (r / 2) ^ (d + 2)) * (V₁ * r ^ (d + 2)))⁻¹ *
          (2 * (3 * r) ^ q * Jval) =
        ((2 ^ (d + 3 : ℝ) * 3 ^ q / V₁ ^ 2) * Jval) * (r ^ (2 * (α : ℝ))) ^ p := by
      have hpow_d : ((r / 2) ^ (d + 2) * r ^ (d + 2) : ℝ) =
          (2 : ℝ) ^ (-((d : ℝ) + 2)) * r ^ (2 * ((d : ℝ) + 2)) := by
        rw [div_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          show ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast,
          show (2 : ℝ) * ((d + 2 : ℕ) : ℝ) = ((2 * (d + 2) : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_mul', sq]
        ring
      have h3r : (3 * r) ^ q = 3 ^ q * r ^ (2 * p * (α : ℝ)) * r ^ (2 * ((d : ℝ) + 2)) := by
        rw [Real.mul_rpow (by norm_num) hr.le, hq_eq, Real.rpow_add hr, ← mul_assoc]
      have h2exp : (2 : ℝ) ^ (d + 3 : ℝ) = 2 * (2 : ℝ) ^ ((d : ℝ) + 2) := by
        rw [show (d : ℝ) + 3 = 1 + ((d : ℝ) + 2) by ring, Real.rpow_add (by norm_num),
          Real.rpow_one]
      have h2inv : ((2 : ℝ) ^ (-((d : ℝ) + 2)))⁻¹ = (2 : ℝ) ^ ((d : ℝ) + 2) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
      have hrα : (r ^ (2 * (α : ℝ))) ^ p = r ^ (2 * p * (α : ℝ)) := by
        rw [← Real.rpow_mul hr.le]; congr 1; ring
      have hr2d_ne : r ^ (2 * ((d : ℝ) + 2)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      rw [show (V₁ * (r / 2) ^ (d + 2)) * (V₁ * r ^ (d + 2)) =
            V₁ ^ 2 * ((r / 2) ^ (d + 2) * r ^ (d + 2)) by ring,
        hpow_d, h3r, hrα, h2exp, mul_inv, mul_inv, h2inv]
      field_simp [hV₁_pos.ne', hr2d_ne]
    rw [halg] at hstep
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hstep
      (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (Real.rpow_nonneg hr.le _) p),
      ← Real.rpow_mul (Real.rpow_nonneg hr.le _), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at hpow
    exact hpow
  -- Step 2: Telescoping oscillation bound `|w z - parAvg(z, r)| ≤ C_osc * r^(2α)`
  let q_geo : ℝ := (2 : ℝ) ^ (-(2 * (α : ℝ)))
  have hq_geo_pos : 0 < q_geo := Real.rpow_pos_of_pos two_pos _
  have hq_geo_lt1 : q_geo < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C_osc : ℝ := C_step * (1 - q_geo)⁻¹
  have hC_osc0 : 0 ≤ C_osc := mul_nonneg hC_step0 (inv_nonneg.mpr (sub_pos.mpr hq_geo_lt1).le)
  have hosc : ∀ z : ℝ≥0 × E, z.1 ≤ T → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      |w z - parAvg T w z r| ≤ C_osc * r ^ (2 * (α : ℝ)) := by
    intro z hz r hr hr_le
    let a : ℕ → ℝ := fun k ↦ parAvg T w z (r / (2 : ℝ) ^ k)
    have ha0 : a 0 = parAvg T w z r := by simp [a]
    have ha_lim : Tendsto a atTop (𝓝 (w z)) :=
      tendsto_parAvg_dyadic hr (hr_le.trans (hr₀_le_tenth.trans (by norm_num)))
        ((sq_le_sq' (by linarith) hr_le).trans hr₀_sq) hw z
    have hpartial : ∀ N : ℕ, |a N - a 0| ≤ C_osc * r ^ (2 * (α : ℝ)) := by
      intro N
      have htel : a N - a 0 = ∑ k ∈ Finset.range N, (a (k + 1) - a k) :=
        (Finset.sum_range_sub a N).symm
      rw [htel]
      calc |∑ k ∈ Finset.range N, (a (k + 1) - a k)|
          ≤ ∑ k ∈ Finset.range N, |a (k + 1) - a k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, (C_step * r ^ (2 * (α : ℝ))) * q_geo ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hrk_pos : 0 < r / (2 : ℝ) ^ k := by positivity
            have hrk_le : r / (2 : ℝ) ^ k ≤ r₀ :=
              (div_le_self hr.le (one_le_pow₀ one_le_two)).trans hr_le
            have hstep_k := hdyadic z hz (r / (2 : ℝ) ^ k) hrk_pos hrk_le
            have ha_eq : a (k + 1) = parAvg T w z ((r / (2 : ℝ) ^ k) / 2) := by
              dsimp only [a]; congr 1; rw [pow_succ]; ring
            rw [ha_eq]
            refine hstep_k.trans_eq ?_
            rw [Real.div_rpow hr.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k),
              ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg two_pos.le,
              show -((k : ℝ) * (2 * (α : ℝ))) = -(2 * (α : ℝ)) * (k : ℝ) by ring,
              Real.rpow_mul two_pos.le, Real.rpow_natCast]
            dsimp only [q_geo]; ring
        _ = (C_step * r ^ (2 * (α : ℝ))) * ∑ k ∈ Finset.range N, q_geo ^ k :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (C_step * r ^ (2 * (α : ℝ))) * (1 - q_geo)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_step0 (Real.rpow_nonneg hr.le _))
            rw [geom_sum_eq hq_geo_lt1.ne, show (q_geo ^ N - 1) / (q_geo - 1) =
              (1 - q_geo ^ N) / (1 - q_geo) by
              have hne : 1 - q_geo ≠ 0 := (sub_pos.mpr hq_geo_lt1).ne'
              have hne' : q_geo - 1 ≠ 0 := (sub_neg.mpr hq_geo_lt1).ne
              field_simp [hne, hne']; ring, div_eq_mul_inv]
            exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_geo_pos.le N))
              (inv_nonneg.mpr (sub_pos.mpr hq_geo_lt1).le)).trans_eq (one_mul _)
        _ = C_osc * r ^ (2 * (α : ℝ)) := by dsimp only [C_osc]; ring
    have htend : Tendsto (fun N ↦ |a N - a 0|) atTop (𝓝 |w z - a 0|) :=
      (continuous_abs.tendsto _).comp (ha_lim.sub_const (a 0))
    simpa [ha0] using le_of_tendsto htend (.of_forall hpartial)
  -- Step 3: Uniform bound `|w z| ≤ M`
  let Lpval : ℝ :=
    (∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ‖w (t, x)‖ₑ ^ p ∂volume ∂nnvolume).toReal
  have hLpval0 : 0 ≤ Lpval := ENNReal.toReal_nonneg
  let M : ℝ := C_osc * r₀ ^ (2 * (α : ℝ)) + ((V₁ * r₀ ^ (d + 2))⁻¹ * Lpval) ^ (1 / p)
  have hM_bound : ∀ z : ℝ≥0 × E, z.1 ≤ T → |w z| ≤ M := by
    intro z hz
    have hosc0 := hosc z hz r₀ hr₀_pos le_rfl
    have havg0 : |parAvg T w z r₀| ≤ ((V₁ * r₀ ^ (d + 2))⁻¹ * Lpval) ^ (1 / p) := by
      let A₁ := parTimeInt T z.1 r₀
      let A₂ := closedBall z.2 r₀
      let μA : Measure (ℝ≥0 × E) := (nnvolume.restrict A₁).prod (volume.restrict A₂)
      have hμA_univ : μA univ = ENNReal.ofReal (V₁ * r₀ ^ (d + 2)) :=
        measure_parCyl hr₀_pos.le hr₀_sq
      have hM₀_pos : 0 < V₁ * r₀ ^ (d + 2) := by positivity
      have hwA_int : Integrable w μA := by
        rw [show μA = (nnvolume.prod volume).restrict (A₁ ×ˢ A₂) from Measure.prod_restrict A₁ A₂]
        exact hw.continuousOn.integrableOn_compact
          ((isCompact_parTimeInt T z.1 r₀).prod (isCompact_closedBall z.2 r₀))
      have hj := enorm_integral_rpow_le hp hwA_int.aestronglyMeasurable
      have hint_le : (∫⁻ u, ‖w u‖ₑ ^ p ∂μA) ≤
          ∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ‖w (t, x)‖ₑ ^ p ∂volume ∂nnvolume := by
        rw [lintegral_prod _ (hw.measurable.eNorm.pow_const p).aemeasurable]
        have hae : (Ioc (0 : ℝ≥0) T : Set ℝ≥0) =ᵐ[nnvolume] Icc (0 : ℝ≥0) T := by
          simpa [show Icc (0 : ℝ≥0) T ∩ Ioi (0 : ℝ≥0) = Ioc (0 : ℝ≥0) T by
            ext t; simp [and_comm]] using ae_eq_inter_Ioi_zero (Icc (0 : ℝ≥0) T)
        rw [setLIntegral_congr hae]
        exact (lintegral_mono_set (parTimeInt_subset_Icc hz hr₀_sq)).trans
          (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _)
      have henn : ENNReal.ofReal (((V₁ * r₀ ^ (d + 2)) * |parAvg T w z r₀|) ^ p) ≤
          ENNReal.ofReal ((V₁ * r₀ ^ (d + 2)) ^ (p - 1) * Lpval) := by
        have hL : ENNReal.ofReal (((V₁ * r₀ ^ (d + 2)) * |parAvg T w z r₀|) ^ p) =
            ‖∫ u, w u ∂μA‖ₑ ^ p := by
          rw [integral_prod w hwA_int, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
          congr 2
          dsimp only [parAvg, A₁, A₂, V₁]
          rw [abs_div, abs_of_pos hM₀_pos, mul_div_cancel₀ _ hM₀_pos.ne']
        have hR : (μA univ) ^ (p - 1) *
            (∫⁻ t in Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ‖w (t, x)‖ₑ ^ p ∂volume ∂nnvolume) =
            ENNReal.ofReal ((V₁ * r₀ ^ (d + 2)) ^ (p - 1) * Lpval) := by
          rw [hμA_univ, ENNReal.ofReal_rpow_of_pos hM₀_pos, ← ENNReal.ofReal_toReal hLp.ne,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hM₀_pos.le _)]
        rw [hL, ← hR]
        exact hj.trans (mul_le_mul_of_nonneg_left hint_le (zero_le (a := _)))
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
      rw [Real.mul_rpow hM₀_pos.le (abs_nonneg _)] at hreal
      have hMp_pos : 0 < (V₁ * r₀ ^ (d + 2)) ^ p := Real.rpow_pos_of_pos hM₀_pos p
      have hdiv : (V₁ * r₀ ^ (d + 2)) ^ (p - 1) / (V₁ * r₀ ^ (d + 2)) ^ p =
          (V₁ * r₀ ^ (d + 2))⁻¹ := by
        rw [← Real.rpow_sub hM₀_pos, show p - 1 - p = -1 by ring, Real.rpow_neg_one]
      have hpow_le : |parAvg T w z r₀| ^ p ≤ (V₁ * r₀ ^ (d + 2))⁻¹ * Lpval := by
        calc |parAvg T w z r₀| ^ p
            = ((V₁ * r₀ ^ (d + 2)) ^ p)⁻¹ *
                ((V₁ * r₀ ^ (d + 2)) ^ p * |parAvg T w z r₀| ^ p) := by
              field_simp [hMp_pos.ne']
          _ ≤ ((V₁ * r₀ ^ (d + 2)) ^ p)⁻¹ * ((V₁ * r₀ ^ (d + 2)) ^ (p - 1) * Lpval) :=
              mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hMp_pos.le)
          _ = ((V₁ * r₀ ^ (d + 2)) ^ (p - 1) / (V₁ * r₀ ^ (d + 2)) ^ p) * Lpval := by ring
          _ = (V₁ * r₀ ^ (d + 2))⁻¹ * Lpval := by rw [hdiv]
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hpow_le
        (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrp
    have htri : |w z| ≤ |w z - parAvg T w z r₀| + |parAvg T w z r₀| := by
      simpa [sub_add_cancel] using abs_add_le (w z - parAvg T w z r₀) (parAvg T w z r₀)
    linarith
  -- Step 4: Parabolic Hölder bound on `0 < dPar z₁ z₂ ≤ r₀ / 2`
  let C_mid : ℝ := ((2 * 5 ^ q / V₁ ^ 2) * Jval) ^ (1 / p)
  have hC_mid0 : 0 ≤ C_mid := Real.rpow_nonneg (by positivity) _
  let C_par : ℝ := 2 * C_osc + C_mid
  have hC_par0 : 0 ≤ C_par := by positivity
  have hpar_holder : ∀ z₁ z₂ : ℝ≥0 × E, z₁.1 ≤ T → z₂.1 ≤ T →
      dPar z₁ z₂ ≤ r₀ / 2 → |w z₁ - w z₂| ≤ C_par * (dPar z₁ z₂) ^ (2 * (α : ℝ)) := by
    intro z₁ z₂ hz₁ hz₂ hd_le
    rcases (dPar_nonneg z₁ z₂).eq_or_lt with hd0 | hd_pos
    · have hEq : z₁ = z₂ := by
        have h1 : Real.sqrt |(z₁.1 : ℝ) - (z₂.1 : ℝ)| = 0 := by
          have := dPar_def z₁ z₂
          linarith [Real.sqrt_nonneg |(z₁.1 : ℝ) - (z₂.1 : ℝ)|, norm_nonneg (z₁.2 - z₂.2)]
        have h2 : ‖z₁.2 - z₂.2‖ = 0 := by
          have := dPar_def z₁ z₂
          linarith [Real.sqrt_nonneg |(z₁.1 : ℝ) - (z₂.1 : ℝ)|, norm_nonneg (z₁.2 - z₂.2)]
        have ht_eq : z₁.1 = z₂.1 := NNReal.eq (sub_eq_zero.mp (abs_eq_zero.mp
          ((Real.sqrt_eq_zero (abs_nonneg _)).mp h1)))
        have hx_eq : z₁.2 = z₂.2 := sub_eq_zero.mp (norm_eq_zero.mp h2)
        exact Prod.ext ht_eq hx_eq
      subst hEq
      simp [dPar_self, Real.zero_rpow (by positivity : (2 * (α : ℝ)) ≠ 0)]
    · let r : ℝ := dPar z₁ z₂
      have hr_pos : 0 < r := hd_pos
      have hr_le : r ≤ r₀ := hd_le.trans (half_le_self hr₀_pos.le)
      have hr_tenth : r ≤ 1 / 10 := hr_le.trans hr₀_le_tenth
      have hrT : r ^ 2 ≤ (T : ℝ) / 2 := (sq_le_sq' (by linarith) hr_le).trans hr₀_sq
      have hosc1 := hosc z₁ hz₁ r hr_pos hr_le
      have hosc2 := hosc z₂ hz₂ r hr_pos hr_le
      have hz12_t : |(z₁.1 : ℝ) - (z₂.1 : ℝ)| ≤ r ^ 2 := by
        have hsq : Real.sqrt |(z₁.1 : ℝ) - (z₂.1 : ℝ)| ≤ r :=
          le_add_of_nonneg_right (norm_nonneg _)
        simpa [Real.sq_sqrt (abs_nonneg _)] using
          sq_le_sq' (by linarith [Real.sqrt_nonneg |(z₁.1 : ℝ) - (z₂.1 : ℝ)|]) hsq
      have hz12_x : ‖z₁.2 - z₂.2‖ ≤ r := le_add_of_nonneg_left (Real.sqrt_nonneg _)
      have hmid_pow := abs_parAvg_sub_le hp hγ0 (by positivity : 0 < 5 * r)
        hr_pos hr_pos hrT hrT hw hJ hz₁ hz₂
        (fun t₁ ht₁ t₂ ht₂ ↦ by
          have h1 := abs_sub_le_of_mem_parTimeInt hrT ht₁
          have h2 := abs_sub_le_of_mem_parTimeInt hrT ht₂
          have htri : |(t₁ : ℝ) - (t₂ : ℝ)| ≤
              |(t₁ : ℝ) - (z₁.1 : ℝ)| + |(z₁.1 : ℝ) - (z₂.1 : ℝ)| + |(t₂ : ℝ) - (z₂.1 : ℝ)| := by
            have ha := abs_sub_le (t₁ : ℝ) (z₁.1 : ℝ) (t₂ : ℝ)
            have hb := abs_sub_le (z₁.1 : ℝ) (z₂.1 : ℝ) (t₂ : ℝ)
            rw [abs_sub_comm (z₂.1 : ℝ) (t₂ : ℝ)] at hb
            linarith
          nlinarith)
        (fun x₁ hx₁ x₂ hx₂ ↦ by
          have h1 : ‖x₁ - z₁.2‖ ≤ r := mem_closedBall_iff_norm.mp hx₁
          have h2 : ‖x₂ - z₂.2‖ ≤ r := mem_closedBall_iff_norm.mp hx₂
          have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - z₁.2‖ + ‖z₁.2 - z₂.2‖ + ‖x₂ - z₂.2‖ := by
            have ha := norm_sub_le_norm_sub_add_norm_sub x₁ z₁.2 x₂
            have hb := norm_sub_le_norm_sub_add_norm_sub z₁.2 z₂.2 x₂
            rw [norm_sub_rev z₂.2 x₂] at hb
            linarith
          linarith)
        (fun t₁ ht₁ t₂ ht₂ x₁ hx₁ x₂ hx₂ ↦ by
          have h1 : dPar (t₁, x₁) z₁ ≤ 2 * r := by
            simp only [dPar_def]
            have ha : Real.sqrt |(t₁ : ℝ) - (z₁.1 : ℝ)| ≤ r := by
              rw [← Real.sqrt_sq hr_pos.le]
              exact Real.sqrt_le_sqrt (abs_sub_le_of_mem_parTimeInt hrT ht₁)
            have hb : ‖x₁ - z₁.2‖ ≤ r := mem_closedBall_iff_norm.mp hx₁
            linarith
          have h2 : dPar z₂ (t₂, x₂) ≤ 2 * r := by
            rw [dPar_symm]; simp only [dPar_def]
            have ha : Real.sqrt |(t₂ : ℝ) - (z₂.1 : ℝ)| ≤ r := by
              rw [← Real.sqrt_sq hr_pos.le]
              exact Real.sqrt_le_sqrt (abs_sub_le_of_mem_parTimeInt hrT ht₂)
            have hb : ‖x₂ - z₂.2‖ ≤ r := mem_closedBall_iff_norm.mp hx₂
            linarith
          have h3 : dPar z₁ (t₂, x₂) ≤ 3 * r :=
            (dPar_triangle z₁ z₂ (t₂, x₂)).trans (by dsimp only [r] at *; linarith)
          exact (dPar_triangle (t₁, x₁) z₁ (t₂, x₂)).trans (by linarith))
      have halg : ((V₁ * r ^ (d + 2)) * (V₁ * r ^ (d + 2)))⁻¹ * (2 * (5 * r) ^ q * Jval) =
          ((2 * 5 ^ q / V₁ ^ 2) * Jval) * (r ^ (2 * (α : ℝ))) ^ p := by
        have hpow_d : r ^ (d + 2) * r ^ (d + 2) = r ^ (2 * ((d : ℝ) + 2)) := by
          rw [show (2 : ℝ) * ((d : ℝ) + 2) = ((2 * (d + 2) : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, pow_mul', sq]
        have h5r : (5 * r) ^ q = 5 ^ q * r ^ (2 * p * (α : ℝ)) * r ^ (2 * ((d : ℝ) + 2)) := by
          rw [Real.mul_rpow (by norm_num) hr_pos.le, hq_eq, Real.rpow_add hr_pos, ← mul_assoc]
        have hrα : (r ^ (2 * (α : ℝ))) ^ p = r ^ (2 * p * (α : ℝ)) := by
          rw [← Real.rpow_mul hr_pos.le]; congr 1; ring
        have hr2d_ne : r ^ (2 * ((d : ℝ) + 2)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
        rw [show (V₁ * r ^ (d + 2)) * (V₁ * r ^ (d + 2)) =
              V₁ ^ 2 * (r ^ (d + 2) * r ^ (d + 2)) by ring, hpow_d, h5r, hrα]
        field_simp [hV₁_pos.ne', hr2d_ne]
      rw [halg] at hmid_pow
      have hmid := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hmid_pow
        (one_div_nonneg.mpr hp0.le)
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (Real.rpow_nonneg hr_pos.le _) p),
        ← Real.rpow_mul (Real.rpow_nonneg hr_pos.le _), mul_one_div_cancel hp0.ne',
        Real.rpow_one] at hmid
      have htri : |w z₁ - w z₂| ≤
          |w z₁ - parAvg T w z₁ r| + |parAvg T w z₁ r - parAvg T w z₂ r| +
            |w z₂ - parAvg T w z₂ r| := by
        have h1 := abs_sub_le (w z₁) (parAvg T w z₁ r) (w z₂)
        have h2 := abs_sub_le (parAvg T w z₁ r) (parAvg T w z₂ r) (w z₂)
        rw [abs_sub_comm (parAvg T w z₂ r) (w z₂)] at h2
        linarith
      calc |w z₁ - w z₂|
          ≤ C_osc * r ^ (2 * (α : ℝ)) + C_mid * r ^ (2 * (α : ℝ)) +
              C_osc * r ^ (2 * (α : ℝ)) := by linarith
        _ = C_par * r ^ (2 * (α : ℝ)) := by dsimp only [C_par]; ring
  -- Step 5: Convert `dPar^(2α)` to `(dist z₁.1 z₂.1 + dist z₁.2 z₂.2)^α`
  let δ₀ : ℝ := min 1 ((r₀ / 4) ^ 2)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (sq_pos_of_pos (by positivity))
  let L : ℝ := max (C_par * (2 : ℝ) ^ (2 * (α : ℝ))) (2 * max M 0 * δ₀ ^ (-(α : ℝ)))
  refine ⟨⟨M, hM_bound⟩, ⟨L, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩⟩
  let D : ℝ := dist z₁.1 z₂.1 + dist z₁.2 z₂.2
  have hD0 : 0 ≤ D := add_nonneg dist_nonneg dist_nonneg
  by_cases hD_small : D ≤ δ₀
  · have hD_le1 : D ≤ 1 := hD_small.trans (min_le_left _ _)
    have hD_le_r : D ≤ (r₀ / 4) ^ 2 := hD_small.trans (min_le_right _ _)
    have hd_le_sqrt : dPar z₁ z₂ ≤ 2 * Real.sqrt D := by
      simp only [dPar_def]
      have h1 : Real.sqrt |(z₁.1 : ℝ) - (z₂.1 : ℝ)| ≤ Real.sqrt D :=
        Real.sqrt_le_sqrt (by
          rw [← NNReal.dist_eq]
          exact le_add_of_nonneg_right dist_nonneg)
      have h2 : ‖z₁.2 - z₂.2‖ ≤ Real.sqrt D := by
        have hleD : ‖z₁.2 - z₂.2‖ ≤ D := by
          rw [← dist_eq_norm]
          exact le_add_of_nonneg_left dist_nonneg
        have hDsq : D ≤ Real.sqrt D := calc
          D = Real.sqrt (D ^ 2) := (Real.sqrt_sq hD0).symm
          _ ≤ Real.sqrt D := Real.sqrt_le_sqrt (by nlinarith)
        exact hleD.trans hDsq
      linarith
    have hd_le_r0 : dPar z₁ z₂ ≤ r₀ / 2 := by
      have hs : Real.sqrt D ≤ r₀ / 4 := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ r₀ / 4)]
        exact Real.sqrt_le_sqrt hD_le_r
      linarith
    calc |w z₁ - w z₂|
        ≤ C_par * (dPar z₁ z₂) ^ (2 * (α : ℝ)) := hpar_holder z₁ z₂ hz₁ hz₂ hd_le_r0
      _ ≤ C_par * (2 * Real.sqrt D) ^ (2 * (α : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (dPar_nonneg z₁ z₂) hd_le_sqrt (by positivity)) hC_par0
      _ = (C_par * (2 : ℝ) ^ (2 * (α : ℝ))) * D ^ (α : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg D), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hD0,
            show (1 / 2 : ℝ) * (2 * (α : ℝ)) = (α : ℝ) by ring, mul_assoc]
      _ ≤ L * D ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hD0 _)
  · push Not at hD_small
    have hM1 : |w z₁| ≤ max M 0 := (hM_bound z₁ hz₁).trans (le_max_left _ _)
    have hM2 : |w z₂| ≤ max M 0 := (hM_bound z₂ hz₂).trans (le_max_left _ _)
    have hdiff_le : |w z₁ - w z₂| ≤ 2 * max M 0 :=
      (abs_sub (w z₁) (w z₂)).trans (by linarith)
    have hD_pow : δ₀ ^ (α : ℝ) ≤ D ^ (α : ℝ) :=
      Real.rpow_le_rpow hδ₀_pos.le hD_small.le hα.le
    calc |w z₁ - w z₂|
        ≤ 2 * max M 0 := hdiff_le
      _ = (2 * max M 0 * δ₀ ^ (-(α : ℝ))) * δ₀ ^ (α : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hδ₀_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ (2 * max M 0 * δ₀ ^ (-(α : ℝ))) * D ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left hD_pow (by positivity)
      _ ≤ L * D ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hD0 _)

end DeterministicMorrey

end ProbabilityTheory
