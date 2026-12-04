module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.WienerOseen

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Weighted Oseen–Duhamel Path Operator and Asymmetric Picard Contraction

This module builds the time-dependent weighted Oseen–Duhamel bilinear operator
`weightedOseenBilinear` on the Banach space
`WienerPath = C(Set.Icc (0 : ℝ) 1, Fin 3 → Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))))`
and proves the asymmetric Picard fixed-point theorem `exists_fixedPoint_weightedOseen` on a closed
Hermitian ball `‖Y t 0‖ ≤ R₀`, `‖Y t 1‖ + ‖Y t 2‖ ≤ ρ`.

## Main declarations

* `MeasureTheory.clamp01`, `MeasureTheory.WienerPath`, `MeasureTheory.IsHermitianPath`.
* `MeasureTheory.weightedOseenTerm`, `MeasureTheory.weightedOseenBilinear`,
  `MeasureTheory.norm_weightedOseenTerm_le`, `MeasureTheory.norm_weightedOseenTerm_gain_le`,
  `MeasureTheory.norm_weightedOseenTerm_one_le`,
  `MeasureTheory.isHermitianPath_weightedOseenBilinear`,
  `MeasureTheory.evalUnweightedFourierInvCLM_weightedOseenBilinear`.
* `MeasureTheory.exists_fixedPoint_weightedOseen`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Clamping, `WienerPath`, and Hermitian Bochner integration -/

section PathBasics

/-- Clamp a real number into `[0, 1]`. -/
def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)

theorem clamp01_mem (s : ℝ) : clamp01 s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_eq_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp01 s = s := by
  simp only [clamp01, min_eq_right hs.2, max_eq_right hs.1]

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Clamping viewed as a continuous map `ℝ → Set.Icc (0 : ℝ) 1`. -/
def clamp01Icc (s : ℝ) : Set.Icc (0 : ℝ) 1 := ⟨clamp01 s, clamp01_mem s⟩

theorem continuous_clamp01Icc : Continuous clamp01Icc :=
  continuous_clamp01.subtype_mk clamp01_mem

/-- The Banach space of continuous paths `t ∈ [0, 1] ↦ (U_0(t), U_1(t), U_2(t)) ∈ (L¹(ℝ³, ℂ))³`. -/
abbrev WienerPath :=
  C(Set.Icc (0 : ℝ) 1, Fin 3 → Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))))

/-- A `WienerPath` is Hermitian-symmetric if every component at every time satisfies
`IsHermitianFreq`. -/
def IsHermitianPath (F : WienerPath) : Prop :=
  ∀ (t : Set.Icc (0 : ℝ) 1) (j : Fin 3), IsHermitianFreq (F t j)

theorem isHermitianPath_zero : IsHermitianPath (0 : WienerPath) := fun _ _ ↦
  isHermitianFreq_zero.congr_ae (Lp.coeFn_zero ℂ 1 volume).symm

theorem IsHermitianPath.add {F G : WienerPath} (hF : IsHermitianPath F) (hG : IsHermitianPath G) :
    IsHermitianPath (F + G) := fun t j ↦
  ((hF t j).add (hG t j)).congr_ae (Lp.coeFn_add (F t j) (G t j)).symm

theorem IsHermitianPath.sub {F G : WienerPath} (hF : IsHermitianPath F) (hG : IsHermitianPath G) :
    IsHermitianPath (F - G) := fun t j ↦
  ((hF t j).sub (hG t j)).congr_ae (Lp.coeFn_sub (F t j) (G t j)).symm

theorem isHermitianPath_of_tendsto {F : ℕ → WienerPath} {G : WienerPath}
    (hF : ∀ n, IsHermitianPath (F n)) (ht : Tendsto F atTop (𝓝 G)) : IsHermitianPath G := by
  intro t j
  have hev : Tendsto (fun n ↦ F n t j) atTop (𝓝 (G t j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
    refine squeeze_zero_norm' (.of_forall fun n ↦ ?_) ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_le_pi_norm (F n t - G t) j).trans (ContinuousMap.norm_coe_le_norm (F n - G) t)
  exact isHermitianFreq_of_tendsto_lp (fun n ↦ hF n t j) hev

private lemma memLp_hermDiff (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ f (-ξ) - star (f ξ)) 1 volume :=
  memLp_one_iff_integrable.mpr <|
    (L1.integrable_coeFn f).comp_neg.sub
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp (L1.integrable_coeFn f))

private noncomputable def hermDiffFun
    (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  (memLp_hermDiff f).toLp (fun ξ ↦ f (-ξ) - star (f ξ))

private lemma hermDiffFun_coeFn (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    (hermDiffFun f : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ ↦ f (-ξ) - star (f ξ) :=
  (memLp_hermDiff f).coeFn_toLp

private lemma hermDiffFun_add (f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    hermDiffFun (f + g) = hermDiffFun f + hermDiffFun g := by
  apply Lp.ext
  have hneg : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (f + g : Lp ℂ 1 volume) (-ξ)) =ᵐ[volume]
      fun ξ ↦ f (-ξ) + g (-ξ) :=
    ((Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_add f g)).mono fun ξ hξ ↦ by simpa using hξ
  filter_upwards [hermDiffFun_coeFn (f + g),
    Lp.coeFn_add (hermDiffFun f) (hermDiffFun g),
    hermDiffFun_coeFn f, hermDiffFun_coeFn g, Lp.coeFn_add f g, hneg] with ξ h1 hadd h2 h3 hfg hnegξ
  rw [h1, hadd, Pi.add_apply, h2, h3, hfg, Pi.add_apply, hnegξ, star_add]; ring

private lemma hermDiffFun_smul (c : ℝ)
    (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    hermDiffFun (c • f) = c • hermDiffFun f := by
  apply Lp.ext
  have hneg : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (c • f : Lp ℂ 1 volume) (-ξ)) =ᵐ[volume]
      fun ξ ↦ c • f (-ξ) :=
    ((Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_smul c f)).mono fun ξ hξ ↦ by simpa using hξ
  filter_upwards [hermDiffFun_coeFn (c • f),
    Lp.coeFn_smul c (hermDiffFun f), hermDiffFun_coeFn f, Lp.coeFn_smul c f, hneg]
    with ξ h1 hsm h2 hcf hnegξ
  rw [h1, hsm, Pi.smul_apply, h2, hcf, Pi.smul_apply, hnegξ, Complex.real_smul,
    Complex.real_smul, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

private lemma norm_hermDiffFun_le (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ‖hermDiffFun f‖ ≤ 2 * ‖f‖ := by
  rw [L1.norm_eq_integral_norm (hermDiffFun f), L1.norm_eq_integral_norm f]
  have hf := L1.integrable_coeFn f
  have h1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ‖f (-ξ)‖) volume := hf.comp_neg.norm
  have hsub_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ f (-ξ) - star (f ξ)) volume :=
    memLp_one_iff_integrable.mp (memLp_hermDiff f)
  calc ∫ ξ, ‖(hermDiffFun f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖
    _ = ∫ ξ, ‖f (-ξ) - star (f ξ)‖ :=
        integral_congr_ae ((hermDiffFun_coeFn f).mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    _ ≤ ∫ ξ, (‖f (-ξ)‖ + ‖f ξ‖) :=
        integral_mono_ae hsub_int.norm (h1.add hf.norm)
          (.of_forall fun ξ ↦ by
            calc ‖f (-ξ) - star (f ξ)‖ ≤ ‖f (-ξ)‖ + ‖star (f ξ)‖ := norm_sub_le _ _
              _ = ‖f (-ξ)‖ + ‖f ξ‖ := by rw [norm_star])
    _ = (∫ ξ, ‖f (-ξ)‖) + ∫ ξ, ‖f ξ‖ := integral_add h1 hf.norm
    _ = 2 * ∫ ξ, ‖f ξ‖ := by
        rw [integral_neg_eq_self (fun ξ ↦ ‖f ξ‖) volume]; ring

/-- Continuous `ℝ`-linear map `f ↦ (ξ ↦ f (-ξ) - star (f ξ))` on `Lp ℂ 1`, whose kernel is
precisely the Hermitian-symmetric subspace. -/
private noncomputable def hermDiffCLM :
    Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℝ]
      Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  LinearMap.mkContinuous
    { toFun := hermDiffFun
      map_add' := hermDiffFun_add
      map_smul' := fun c f ↦ by simpa only [RingHom.id_apply] using hermDiffFun_smul c f }
    2 norm_hermDiffFun_le

private lemma hermDiffCLM_coeFn (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    (hermDiffCLM f : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ ↦ f (-ξ) - star (f ξ) :=
  hermDiffFun_coeFn f

private lemma hermDiffCLM_eq_zero_iff (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    hermDiffCLM f = 0 ↔ IsHermitianFreq f := by
  constructor
  · intro h
    have hae : (hermDiffCLM f : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 0 := by
      rw [h]; exact Lp.coeFn_zero ℂ 1 volume
    filter_upwards [hermDiffCLM_coeFn f, hae] with ξ h1 h2
    have : f (-ξ) - star (f ξ) = 0 := by rw [← h1, h2]; rfl
    exact sub_eq_zero.mp this
  · intro hf
    apply Lp.ext
    filter_upwards [hermDiffCLM_coeFn f, Lp.coeFn_zero ℂ 1 volume, hf] with ξ h1 h0 hξ
    rw [h1, h0, Pi.zero_apply, hξ, sub_self]

/-- Bochner integrals in `Lp ℂ 1` preserve Hermitian frequency symmetry. -/
theorem isHermitianFreq_setIntegral {S : Set ℝ}
    {φ : ℝ → Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hφ_int : IntegrableOn φ S volume) (hφ_herm : ∀ s ∈ S, IsHermitianFreq (φ s))
    (hS : MeasurableSet S) :
    IsHermitianFreq (∫ s in S, φ s : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
  rw [← hermDiffCLM_eq_zero_iff, ← hermDiffCLM.integral_comp_comm hφ_int]
  have hzero : ∫ s in S, hermDiffCLM (φ s) = ∫ s in S, (0 : Lp ℂ 1 volume) :=
    setIntegral_congr_fun hS fun s hs ↦ (hermDiffCLM_eq_zero_iff (φ s)).mpr (hφ_herm s hs)
  rw [hzero, integral_zero]

end PathBasics

/-! ### 2. Weighted Oseen–Duhamel path operator -/

section WeightedPathOp

private lemma integral_sub_rpow_Ioo {t p : ℝ} (ht : 0 ≤ t) (hp : -1 < p) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ p) (Ioo (0 : ℝ) t) volume ∧
    ∫ s in Ioo (0 : ℝ) t, (t - s) ^ p = t ^ (p + 1) / (p + 1) := by
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ p) (Ioo (0 : ℝ) t) volume :=
    (intervalIntegral.intervalIntegrable_rpow' hp).1.mono_set Ioo_subset_Ioc_self
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ioo (0 : ℝ) t = Ioo (0 : ℝ) t := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hmap : MeasurePreserving (fun s : ℝ ↦ t - s) (volume.restrict (Ioo (0 : ℝ) t))
      (volume.restrict (Ioo (0 : ℝ) t)) := by
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage_emb
      (Homeomorph.subLeft t).measurableEmbedding (Ioo (0 : ℝ) t)
    rwa [hpre] at h
  refine ⟨(hmap.integrable_comp_emb (Homeomorph.subLeft t).measurableEmbedding).mpr hint_u, ?_⟩
  rw [hmap.integral_comp (Homeomorph.subLeft t).measurableEmbedding (fun u : ℝ ↦ u ^ p),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

/-- Pointwise-in-time evaluation of the `(j, k, l)` weighted Oseen–Duhamel term. -/
def weightedOseenTermFun (β : ℝ) (j k l : Fin 3) (F G : WienerPath) (t : Set.Icc (0 : ℝ) 1) :
    Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  ∫ s in Ioo (0 : ℝ) t.1, weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l)

theorem integrableOn_weightedOseenSlice_Ioo {β : ℝ} (hβ : 0 ≤ β) (j k l : Fin 3)
    (F G : WienerPath) (t : Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun s : ℝ ↦
      weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l))
      (Ioo (0 : ℝ) t.1) volume := by
  have hcont : ContinuousOn (fun s : ℝ ↦
      weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l))
      (Ioo (0 : ℝ) t.1) := by
    intro s hs
    have hs2 : s ≤ 2 := hs.2.le.trans (t.2.2.trans (by norm_num))
    let Φ : (ℝ × ℝ) × (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
          Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) →
        Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
      fun p ↦ weightedOseenSlice β j k l p.1.1 p.1.2 p.2.1 p.2.2
    let γ : ℝ → (ℝ × ℝ) × (Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ×
          Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :=
      fun u ↦ ((t.1, u), (F (clamp01Icc u) k, G (clamp01Icc u) l))
    have h1 : ContinuousWithinAt Φ {p | p.1.2 ≤ 2 ∧ p.1.2 < p.1.1} (γ s) :=
      continuousAt_weightedOseenSlice hβ hs2 hs.2 j k l
        (F (clamp01Icc s) k) (G (clamp01Icc s) l)
    have h2 : ContinuousWithinAt γ (Ioo (0 : ℝ) t.1) s :=
      (((continuous_const.prodMk continuous_id).prodMk
        (((continuous_apply k).comp (F.continuous.comp continuous_clamp01Icc)).prodMk
          ((continuous_apply l).comp (G.continuous.comp continuous_clamp01Icc)))
        ).continuousWithinAt)
    exact h1.comp h2 (fun u hu ↦ ⟨hu.2.le.trans (t.2.2.trans (by norm_num)), hu.2⟩)
  have ⟨hrpow_int, _⟩ := integral_sub_rpow_Ioo t.2.1 (p := -1 / 2) (by norm_num)
  refine ((hrpow_int.const_mul (‖F‖ * ‖G‖)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_))
  have hs2 : s ≤ 2 := hs.2.le.trans (t.2.2.trans (by norm_num))
  have hFk : ‖F (clamp01Icc s) k‖ ≤ ‖F‖ :=
    (norm_le_pi_norm (F (clamp01Icc s)) k).trans (ContinuousMap.norm_coe_le_norm F _)
  have hGl : ‖G (clamp01Icc s) l‖ ≤ ‖G‖ :=
    (norm_le_pi_norm (G (clamp01Icc s)) l).trans (ContinuousMap.norm_coe_le_norm G _)
  calc ‖weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l)‖
    _ ≤ (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) k‖ * ‖G (clamp01Icc s) l‖ :=
        norm_weightedOseenSlice_le hβ hs2 hs.2 j k l _ _
    _ ≤ (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F‖ * ‖G‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hFk (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
          hGl (norm_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg F))
    _ = ‖F‖ * ‖G‖ * (t.1 - s) ^ (-1 / 2 : ℝ) := by ring

theorem continuous_weightedOseenTermFun {β : ℝ} (hβ : 0 ≤ β) (j k l : Fin 3) (F G : WienerPath) :
    Continuous (weightedOseenTermFun β j k l F G) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀.1 = 0
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : weightedOseenTermFun β j k l F G t₀ = 0 := by
      simp [weightedOseenTermFun, ht₀]
    rw [h0]
    have hlim : Tendsto (fun t : Set.Icc (0 : ℝ) 1 ↦ 2 * ‖F‖ * ‖G‖ * Real.sqrt t.1)
        (𝓝 t₀) (𝓝 0) := by
      have hc : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ 2 * ‖F‖ * ‖G‖ * Real.sqrt t.1) := by
        fun_prop
      have hv : 2 * ‖F‖ * ‖G‖ * Real.sqrt t₀.1 = 0 := by simp [ht₀]
      simpa only [hv] using hc.continuousAt (x := t₀) |>.tendsto
    refine squeeze_zero_norm' (.of_forall fun t ↦ ?_) hlim
    rw [sub_zero, Real.norm_of_nonneg (norm_nonneg _), weightedOseenTermFun]
    have ⟨hrpow_int, hrpow_eq⟩ := integral_sub_rpow_Ioo t.2.1 (p := -1 / 2) (by norm_num)
    calc ‖∫ s in Ioo (0 : ℝ) t.1,
            weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l)‖
      _ ≤ ∫ s in Ioo (0 : ℝ) t.1,
            ‖weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioo (0 : ℝ) t.1, (‖F‖ * ‖G‖) * (t.1 - s) ^ (-1 / 2 : ℝ) := by
          refine integral_mono_ae (integrableOn_weightedOseenSlice_Ioo hβ j k l F G t).norm
            (hrpow_int.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
          have hs2 : s ≤ 2 := hs.2.le.trans (t.2.2.trans (by norm_num))
          have hFk : ‖F (clamp01Icc s) k‖ ≤ ‖F‖ :=
            (norm_le_pi_norm (F (clamp01Icc s)) k).trans (ContinuousMap.norm_coe_le_norm F _)
          have hGl : ‖G (clamp01Icc s) l‖ ≤ ‖G‖ :=
            (norm_le_pi_norm (G (clamp01Icc s)) l).trans (ContinuousMap.norm_coe_le_norm G _)
          calc ‖weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l)‖
            _ ≤ (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) k‖ * ‖G (clamp01Icc s) l‖ :=
                norm_weightedOseenSlice_le hβ hs2 hs.2 j k l _ _
            _ ≤ (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F‖ * ‖G‖ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hFk
                  (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)) hGl (norm_nonneg _)
                  (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg F))
            _ = ‖F‖ * ‖G‖ * (t.1 - s) ^ (-1 / 2 : ℝ) := by ring
      _ = 2 * ‖F‖ * ‖G‖ * Real.sqrt t.1 := by
          rw [integral_const_mul, hrpow_eq, Real.sqrt_eq_rpow]
          have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
          rw [hhalf]; ring
  · have ht₀_pos : 0 < t₀.1 := lt_of_le_of_ne t₀.2.1 (Ne.symm ht₀)
    have hchg (t : Set.Icc (0 : ℝ) 1) (ht : 0 < t.1) :
        weightedOseenTermFun β j k l F G t =
          ∫ u in Ioo (0 : ℝ) 1, t.1 • weightedOseenSlice β j k l t.1 (t.1 * u)
            (F (clamp01Icc (t.1 * u)) k) (G (clamp01Icc (t.1 * u)) l) := by
      have hsmulSet : t.1 • Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) t.1 := by
        ext s; simp only [mem_smul_set, mem_Ioo, smul_eq_mul]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ ⟨mul_pos ht hu.1, by nlinarith⟩,
          fun hs ↦ ⟨t.1⁻¹ * s, ⟨mul_pos (inv_pos.mpr ht) hs.1, (inv_mul_lt_iff₀ ht).mpr
            (by linarith)⟩, mul_inv_cancel_left₀ ht.ne' s⟩⟩
      have h := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure ℝ))
        (fun s ↦ weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l))
        (Ioo (0 : ℝ) 1) ht
      simp only [Module.finrank_self, pow_one, hsmulSet, smul_eq_mul] at h
      rw [weightedOseenTermFun, integral_smul, h, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have hnear : ∀ᶠ t : Set.Icc (0 : ℝ) 1 in 𝓝 t₀, 0 < t.1 :=
      (isOpen_lt continuous_const continuous_subtype_val).mem_nhds ht₀_pos
    rw [ContinuousAt, hchg t₀ ht₀_pos]
    refine (tendsto_congr' (hnear.mono fun t ht ↦ (hchg t ht).symm)).mp ?_
    have ⟨hdom_int, _⟩ := integral_sub_rpow_Ioo (t := (1 : ℝ)) zero_le_one (p := -1 / 2)
      (by norm_num)
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ ↦ (‖F‖ * ‖G‖) * (1 - u) ^ (-1 / 2 : ℝ)) ?_ ?_ (hdom_int.const_mul _) ?_
    · exact hnear.mono fun t ht ↦ by
        have hcont_u : ContinuousOn (fun u : ℝ ↦ t.1 • weightedOseenSlice β j k l t.1 (t.1 * u)
            (F (clamp01Icc (t.1 * u)) k) (G (clamp01Icc (t.1 * u)) l)) (Ioo (0 : ℝ) 1) := by
          intro u hu
          have htu2 : t.1 * u ≤ 2 := by nlinarith [t.2.2, hu.2]
          have htu_lt : t.1 * u < t.1 := by nlinarith [ht, hu.2]
          exact (((continuousAt_weightedOseenSlice hβ htu2 htu_lt
            j k l (F (clamp01Icc (t.1 * u)) k) (G (clamp01Icc (t.1 * u)) l)).comp
            (f := fun v : ℝ ↦ ((t.1, t.1 * v), (F (clamp01Icc (t.1 * v)) k,
              G (clamp01Icc (t.1 * v)) l)))
            (((continuous_const.prodMk (continuous_const.mul continuous_id)).prodMk
              (((continuous_apply k).comp (F.continuous.comp (continuous_clamp01Icc.comp
                (continuous_const.mul continuous_id)))).prodMk
              ((continuous_apply l).comp (G.continuous.comp (continuous_clamp01Icc.comp
                (continuous_const.mul continuous_id)))))).continuousWithinAt)
            (fun v (hv : v ∈ Ioo (0 : ℝ) 1) ↦ ⟨by nlinarith [t.2.2, hv.2], by nlinarith [ht, hv.2]⟩)
            ).const_smul t.1)
        exact hcont_u.aestronglyMeasurable measurableSet_Ioo
    · exact hnear.mono fun t ht ↦ (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        have htu2 : t.1 * u ≤ 2 := by nlinarith [t.2.2, hu.2]
        have htu_lt : t.1 * u < t.1 := by nlinarith [ht, hu.2]
        have hFk : ‖F (clamp01Icc (t.1 * u)) k‖ ≤ ‖F‖ :=
          (norm_le_pi_norm (F (clamp01Icc (t.1 * u))) k).trans (ContinuousMap.norm_coe_le_norm F _)
        have hGl : ‖G (clamp01Icc (t.1 * u)) l‖ ≤ ‖G‖ :=
          (norm_le_pi_norm (G (clamp01Icc (t.1 * u))) l).trans (ContinuousMap.norm_coe_le_norm G _)
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        calc t.1 * ‖weightedOseenSlice β j k l t.1 (t.1 * u)
                (F (clamp01Icc (t.1 * u)) k) (G (clamp01Icc (t.1 * u)) l)‖
          _ ≤ t.1 * ((t.1 - t.1 * u) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc (t.1 * u)) k‖ *
                ‖G (clamp01Icc (t.1 * u)) l‖) :=
              mul_le_mul_of_nonneg_left (norm_weightedOseenSlice_le hβ htu2 htu_lt j k l _ _) ht.le
          _ ≤ t.1 * ((t.1 - t.1 * u) ^ (-1 / 2 : ℝ) * ‖F‖ * ‖G‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul
                (mul_le_mul_of_nonneg_left hFk (Real.rpow_nonneg (sub_pos.mpr htu_lt).le _))
                hGl (norm_nonneg _)
                (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr htu_lt).le _) (norm_nonneg F))) ht.le
          _ = (Real.sqrt t.1) * ((‖F‖ * ‖G‖) * (1 - u) ^ (-1 / 2 : ℝ)) := by
              rw [show t.1 - t.1 * u = t.1 * (1 - u) by ring,
                Real.mul_rpow ht.le (sub_pos.mpr hu.2).le, Real.sqrt_eq_rpow]
              have htp : t.1 * t.1 ^ (-1 / 2 : ℝ) = t.1 ^ (1 / 2 : ℝ) := by
                have h1 := (Real.rpow_add ht (1 : ℝ) (-1 / 2)).symm
                rw [Real.rpow_one] at h1
                simpa [show (1 : ℝ) + (-1 / 2) = 1 / 2 by norm_num] using h1
              calc t.1 * (t.1 ^ (-1 / 2 : ℝ) * (1 - u) ^ (-1 / 2 : ℝ) * ‖F‖ * ‖G‖)
                _ = (t.1 * t.1 ^ (-1 / 2 : ℝ)) * ((‖F‖ * ‖G‖) * (1 - u) ^ (-1 / 2 : ℝ)) := by ring
                _ = t.1 ^ (1 / 2 : ℝ) * ((‖F‖ * ‖G‖) * (1 - u) ^ (-1 / 2 : ℝ)) := by rw [htp]
          _ ≤ 1 * ((‖F‖ * ‖G‖) * (1 - u) ^ (-1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr t.2.2)
                (mul_nonneg (mul_nonneg (norm_nonneg F) (norm_nonneg G))
                  (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))
          _ = (‖F‖ * ‖G‖) * (1 - u) ^ (-1 / 2 : ℝ) := one_mul _
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        have ht₀u2 : t₀.1 * u ≤ 2 := by nlinarith [t₀.2.2, hu.2]
        have ht₀u_lt : t₀.1 * u < t₀.1 := by nlinarith [ht₀_pos, hu.2]
        have hslice : Tendsto (fun t : Set.Icc (0 : ℝ) 1 ↦
            weightedOseenSlice β j k l t.1 (t.1 * u)
              (F (clamp01Icc (t.1 * u)) k) (G (clamp01Icc (t.1 * u)) l))
            (𝓝 t₀)
            (𝓝 (weightedOseenSlice β j k l t₀.1 (t₀.1 * u)
              (F (clamp01Icc (t₀.1 * u)) k) (G (clamp01Icc (t₀.1 * u)) l))) := by
          have hmem : ∀ᶠ t : Set.Icc (0 : ℝ) 1 in 𝓝 t₀,
              t.1 * u ≤ 2 ∧ t.1 * u < t.1 :=
            hnear.mono fun t ht ↦ ⟨by nlinarith [t.2.2, hu.2], by nlinarith [ht, hu.2]⟩
          have hf_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
              ((t.1, t.1 * u), (F (clamp01Icc (t.1 * u)) k, G (clamp01Icc (t.1 * u)) l))) := by
            refine (continuous_subtype_val.prodMk (continuous_subtype_val.mul continuous_const)
              ).prodMk ?_
            exact ((continuous_apply k).comp (F.continuous.comp (continuous_clamp01Icc.comp
              (continuous_subtype_val.mul continuous_const)))).prodMk
              ((continuous_apply l).comp (G.continuous.comp (continuous_clamp01Icc.comp
                (continuous_subtype_val.mul continuous_const))))
          exact (continuousAt_weightedOseenSlice hβ ht₀u2 ht₀u_lt j k l _ _).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf_cont.continuousAt.tendsto
              hmem)
        exact continuous_subtype_val.continuousAt.tendsto.smul hslice

/-- The `(j, k, l)` weighted Oseen–Duhamel term as a continuous path `[0, 1] → Lp ℂ 1`. -/
def weightedOseenTerm {β : ℝ} (hβ : 0 ≤ β) (j k l : Fin 3) (F G : WienerPath) :
    C(Set.Icc (0 : ℝ) 1, Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨weightedOseenTermFun β j k l F G, continuous_weightedOseenTermFun hβ j k l F G⟩

@[simp] theorem weightedOseenTerm_apply {β : ℝ} (hβ : 0 ≤ β) (j k l : Fin 3) (F G : WienerPath)
    (t : Set.Icc (0 : ℝ) 1) :
    weightedOseenTerm hβ j k l F G t =
      ∫ s in Ioo (0 : ℝ) t.1,
        weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l) := rfl

/-- The full weighted Oseen–Duhamel bilinear operator on `WienerPath`. -/
def weightedOseenBilinear {β : ℝ} (hβ : 0 ≤ β) (F G : WienerPath) : WienerPath :=
  ⟨fun t j ↦ ∑ k : Fin 3, ∑ l : Fin 3, weightedOseenTerm hβ j k l F G t,
    continuous_pi fun j ↦ by fun_prop⟩

@[simp] theorem weightedOseenBilinear_apply {β : ℝ} (hβ : 0 ≤ β) (F G : WienerPath)
    (t : Set.Icc (0 : ℝ) 1) (j : Fin 3) :
    weightedOseenBilinear hβ F G t j =
      ∑ k : Fin 3, ∑ l : Fin 3, weightedOseenTerm hβ j k l F G t := rfl

/-- Universal `(t - s)^{-1/2}` integral norm bound on `weightedOseenTerm`. -/
theorem norm_weightedOseenTerm_le {β : ℝ} (hβ : 0 ≤ β) (j k l : Fin 3) (F G : WienerPath)
    (t : Set.Icc (0 : ℝ) 1) :
    ‖weightedOseenTerm hβ j k l F G t‖ ≤
      ∫ s in Ioo (0 : ℝ) t.1,
        (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) k‖ * ‖G (clamp01Icc s) l‖ := by
  rw [weightedOseenTerm_apply]
  have ⟨hrpow_int, _⟩ := integral_sub_rpow_Ioo t.2.1 (p := -1 / 2) (by norm_num)
  have hint_rhs : IntegrableOn (fun s : ℝ ↦
      (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) k‖ * ‖G (clamp01Icc s) l‖)
      (Ioo (0 : ℝ) t.1) volume := by
    have hcont : ContinuousOn (fun s : ℝ ↦
        (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) k‖ * ‖G (clamp01Icc s) l‖)
        (Ioo (0 : ℝ) t.1) := by
      intro s hs
      have h1 : ContinuousAt (fun u : ℝ ↦ (t.1 - u) ^ (-1 / 2 : ℝ)) s :=
        ContinuousAt.rpow_const (continuous_const.sub continuous_id).continuousAt
          (Or.inl (sub_pos.mpr hs.2).ne')
      have h2 : Continuous (fun u : ℝ ↦ ‖F (clamp01Icc u) k‖) :=
        continuous_norm.comp ((continuous_apply k).comp (F.continuous.comp continuous_clamp01Icc))
      have h3 : Continuous (fun u : ℝ ↦ ‖G (clamp01Icc u) l‖) :=
        continuous_norm.comp ((continuous_apply l).comp (G.continuous.comp continuous_clamp01Icc))
      exact ((h1.mul h2.continuousAt).mul h3.continuousAt).continuousWithinAt
    refine (hrpow_int.const_mul (‖F‖ * ‖G‖)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hFk : ‖F (clamp01Icc s) k‖ ≤ ‖F‖ :=
      (norm_le_pi_norm (F (clamp01Icc s)) k).trans (ContinuousMap.norm_coe_le_norm F _)
    have hGl : ‖G (clamp01Icc s) l‖ ≤ ‖G‖ :=
      (norm_le_pi_norm (G (clamp01Icc s)) l).trans (ContinuousMap.norm_coe_le_norm G _)
    rw [Real.norm_of_nonneg (by positivity [sub_pos.mpr hs.2])]
    calc (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) k‖ * ‖G (clamp01Icc s) l‖
      _ ≤ (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F‖ * ‖G‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hFk (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
            hGl (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg F))
      _ = ‖F‖ * ‖G‖ * (t.1 - s) ^ (-1 / 2 : ℝ) := by ring
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (integrableOn_weightedOseenSlice_Ioo hβ j k l F G t).norm hint_rhs
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_))
  exact norm_weightedOseenSlice_le hβ (hs.2.le.trans (t.2.2.trans (by norm_num))) hs.2 j k l _ _

/-- Strengthened `4 √(2π / β)` bound on `weightedOseenTerm` whenever `l = 0 ∨ (j ≠ 0 ∧ k = 0)`. -/
theorem norm_weightedOseenTerm_gain_le {j k l : Fin 3} (hjk : l = 0 ∨ (j ≠ 0 ∧ k = 0))
    {β : ℝ} (hβ : 0 < β) {F G : WienerPath} {MF MG : ℝ}
    (hF : ∀ t, ‖F t k‖ ≤ MF) (hG : ∀ t, ‖G t l‖ ≤ MG) (t : Set.Icc (0 : ℝ) 1) :
    ‖weightedOseenTerm hβ.le j k l F G t‖ ≤ 4 * Real.sqrt (2 * Real.pi / β) * MF * MG := by
  have hMF : 0 ≤ MF := (norm_nonneg _).trans (hF t)
  have hMG : 0 ≤ MG := (norm_nonneg _).trans (hG t)
  have ⟨hrpow_int, hrpow_eq⟩ := integral_sub_rpow_Ioo t.2.1 (p := -3 / 4) (by norm_num)
  rw [weightedOseenTerm_apply]
  calc ‖∫ s in Ioo (0 : ℝ) t.1,
          weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l)‖
    _ ≤ ∫ s in Ioo (0 : ℝ) t.1,
          ‖weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioo (0 : ℝ) t.1,
          (Real.sqrt (2 * Real.pi / β) * MF * MG) * (t.1 - s) ^ (-3 / 4 : ℝ) := by
        refine integral_mono_ae (integrableOn_weightedOseenSlice_Ioo hβ.le j k l F G t).norm
          (hrpow_int.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
        have hs2 : s ≤ 2 := hs.2.le.trans (t.2.2.trans (by norm_num))
        have hpos : 0 ≤ Real.sqrt (2 * Real.pi / β) * (t.1 - s) ^ (-3 / 4 : ℝ) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        calc ‖weightedOseenSlice β j k l t.1 s (F (clamp01Icc s) k) (G (clamp01Icc s) l)‖
          _ ≤ Real.sqrt (2 * Real.pi / β) * (t.1 - s) ^ (-3 / 4 : ℝ) *
                ‖F (clamp01Icc s) k‖ * ‖G (clamp01Icc s) l‖ :=
              norm_weightedOseenSlice_gain_le hjk hβ hs2 hs.2 _ _
          _ ≤ Real.sqrt (2 * Real.pi / β) * (t.1 - s) ^ (-3 / 4 : ℝ) * MF * MG :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hF _) hpos) (hG _) (norm_nonneg _)
                (mul_nonneg hpos hMF)
          _ = (Real.sqrt (2 * Real.pi / β) * MF * MG) * (t.1 - s) ^ (-3 / 4 : ℝ) := by ring
    _ = (Real.sqrt (2 * Real.pi / β) * MF * MG) * (4 * t.1 ^ (1 / 4 : ℝ)) := by
        rw [integral_const_mul, hrpow_eq]
        have hq : (-3 / 4 : ℝ) + 1 = 1 / 4 := by norm_num
        rw [hq]; ring
    _ ≤ (Real.sqrt (2 * Real.pi / β) * MF * MG) * (4 * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (by positivity)
        exact Real.rpow_le_one t.2.1 t.2.2 (by norm_num)
    _ = 4 * Real.sqrt (2 * Real.pi / β) * MF * MG := by ring

/-- Singularity-free `l = 1` integral norm bound on `weightedOseenTerm`. -/
theorem norm_weightedOseenTerm_one_le {β : ℝ} (hβ : 0 ≤ β) (j k : Fin 3) (F G : WienerPath)
    (t : Set.Icc (0 : ℝ) 1) {b : ℝ → ℝ} (hb_int : IntegrableOn b (Ioo (0 : ℝ) t.1) volume)
    (hF1 : ∀ s ∈ Ioo (0 : ℝ) t.1,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ((|ξ 1| : ℝ) : ℂ) * F (clamp01Icc s) k ξ)
        volume)
    (hG1 : ∀ s ∈ Ioo (0 : ℝ) t.1,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ((|ξ 1| : ℝ) : ℂ) * G (clamp01Icc s) 1 ξ)
        volume)
    (hb : ∀ s ∈ Ioo (0 : ℝ) t.1,
      2 * Real.pi * ((∫ ξ, |ξ 1| * ‖F (clamp01Icc s) k ξ‖) * ‖G (clamp01Icc s) 1‖ +
        ‖F (clamp01Icc s) k‖ * (∫ ξ, |ξ 1| * ‖G (clamp01Icc s) 1 ξ‖)) ≤ b s) :
    ‖weightedOseenTerm hβ j k 1 F G t‖ ≤ ∫ s in Ioo (0 : ℝ) t.1, b s := by
  rw [weightedOseenTerm_apply]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (integrableOn_weightedOseenSlice_Ioo hβ j k 1 F G t).norm hb_int
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_))
  have hs2 : s ≤ 2 := hs.2.le.trans (t.2.2.trans (by norm_num))
  exact (norm_weightedOseenSlice_one_le hβ hs2 hs.2 j k (hF1 s hs) (hG1 s hs)).trans (hb s hs)

theorem weightedOseenTerm_add_left {β : ℝ} (hβ : 0 ≤ β) (j k l : Fin 3) (F₁ F₂ G : WienerPath) :
    weightedOseenTerm hβ j k l (F₁ + F₂) G =
      weightedOseenTerm hβ j k l F₁ G + weightedOseenTerm hβ j k l F₂ G := by
  refine ContinuousMap.ext fun t ↦ ?_
  simp only [weightedOseenTerm_apply, ContinuousMap.add_apply, Pi.add_apply]
  rw [← integral_add (integrableOn_weightedOseenSlice_Ioo hβ j k l F₁ G t)
    (integrableOn_weightedOseenSlice_Ioo hβ j k l F₂ G t)]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
    weightedOseenSlice_add_left β j k l t.1 s _ _ _

theorem weightedOseenTerm_add_right {β : ℝ} (hβ : 0 ≤ β) (j k l : Fin 3) (F G₁ G₂ : WienerPath) :
    weightedOseenTerm hβ j k l F (G₁ + G₂) =
      weightedOseenTerm hβ j k l F G₁ + weightedOseenTerm hβ j k l F G₂ := by
  refine ContinuousMap.ext fun t ↦ ?_
  simp only [weightedOseenTerm_apply, ContinuousMap.add_apply, Pi.add_apply]
  rw [← integral_add (integrableOn_weightedOseenSlice_Ioo hβ j k l F G₁ t)
    (integrableOn_weightedOseenSlice_Ioo hβ j k l F G₂ t)]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
    weightedOseenSlice_add_right β j k l t.1 s _ _ _

theorem weightedOseenBilinear_add_left {β : ℝ} (hβ : 0 ≤ β) (F₁ F₂ G : WienerPath) :
    weightedOseenBilinear hβ (F₁ + F₂) G =
      weightedOseenBilinear hβ F₁ G + weightedOseenBilinear hβ F₂ G := by
  refine ContinuousMap.ext fun t ↦ funext fun j ↦ ?_
  simp only [weightedOseenBilinear_apply, ContinuousMap.add_apply, Pi.add_apply,
    weightedOseenTerm_add_left, Finset.sum_add_distrib]

theorem weightedOseenBilinear_add_right {β : ℝ} (hβ : 0 ≤ β) (F G₁ G₂ : WienerPath) :
    weightedOseenBilinear hβ F (G₁ + G₂) =
      weightedOseenBilinear hβ F G₁ + weightedOseenBilinear hβ F G₂ := by
  refine ContinuousMap.ext fun t ↦ funext fun j ↦ ?_
  simp only [weightedOseenBilinear_apply, ContinuousMap.add_apply, Pi.add_apply,
    weightedOseenTerm_add_right, Finset.sum_add_distrib]

theorem weightedOseenBilinear_sub_left {β : ℝ} (hβ : 0 ≤ β) (F₁ F₂ G : WienerPath) :
    weightedOseenBilinear hβ (F₁ - F₂) G =
      weightedOseenBilinear hβ F₁ G - weightedOseenBilinear hβ F₂ G := by
  have h := weightedOseenBilinear_add_left hβ (F₁ - F₂) F₂ G
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

theorem weightedOseenBilinear_sub_right {β : ℝ} (hβ : 0 ≤ β) (F G₁ G₂ : WienerPath) :
    weightedOseenBilinear hβ F (G₁ - G₂) =
      weightedOseenBilinear hβ F G₁ - weightedOseenBilinear hβ F G₂ := by
  have h := weightedOseenBilinear_add_right hβ F (G₁ - G₂) G₂
  rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

private lemma isHermitianFreq_lp_add
    {f g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hf : IsHermitianFreq (f : EuclideanSpace ℝ (Fin 3) → ℂ))
    (hg : IsHermitianFreq (g : EuclideanSpace ℝ (Fin 3) → ℂ)) :
    IsHermitianFreq ((f + g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
      EuclideanSpace ℝ (Fin 3) → ℂ) :=
  (hf.add hg).congr_ae (Lp.coeFn_add f g).symm

theorem isHermitianPath_weightedOseenBilinear {β : ℝ} (hβ : 0 ≤ β) {F G : WienerPath}
    (hF : IsHermitianPath F) (hG : IsHermitianPath G) :
    IsHermitianPath (weightedOseenBilinear hβ F G) := by
  intro t j
  rw [weightedOseenBilinear_apply]
  have hterm (k l : Fin 3) : IsHermitianFreq (weightedOseenTerm hβ j k l F G t) :=
    isHermitianFreq_setIntegral (integrableOn_weightedOseenSlice_Ioo hβ j k l F G t)
      (fun s _ ↦ isHermitianFreq_weightedOseenSlice β j k l t.1 s (hF _ k) (hG _ l))
      measurableSet_Ioo
  have hsum (k : Fin 3) :
      IsHermitianFreq ((∑ l : Fin 3, weightedOseenTerm hβ j k l F G t :
        Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
          EuclideanSpace ℝ (Fin 3) → ℂ) := by
    rw [Fin.sum_univ_three]
    exact isHermitianFreq_lp_add (isHermitianFreq_lp_add (hterm k 0) (hterm k 1)) (hterm k 2)
  rw [Fin.sum_univ_three]
  exact isHermitianFreq_lp_add (isHermitianFreq_lp_add (hsum 0) (hsum 1)) (hsum 2)

/-- Exact spatial Oseen–Duhamel representation of `evalUnweightedFourierInvCLM` applied to
`weightedOseenBilinear`. -/
theorem evalUnweightedFourierInvCLM_weightedOseenBilinear {β : ℝ} (hβ : 0 ≤ β)
    {F G : WienerPath} (hF : IsHermitianPath F) (hG : IsHermitianPath G)
    (t : Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    (evalUnweightedFourierInvCLM hβ (t.2.2.trans (by norm_num)) x
      (weightedOseenBilinear hβ F G t j)).re =
    -∫ s in Ioo (0 : ℝ) t.1, ∫ y : EuclideanSpace ℝ (Fin 3),
      ∑ k : Fin 3, ∑ l : Fin 3,
        oseenTensorKernel j k l (t.1 - s) (x - y) *
          ((evalUnweightedFourierInvCLM hβ ((clamp01Icc s).2.2.trans (by norm_num)) y
              (F (clamp01Icc s) k)).re *
            (evalUnweightedFourierInvCLM hβ ((clamp01Icc s).2.2.trans (by norm_num)) y
              (G (clamp01Icc s) l)).re) := by
  have ht2 : t.1 ≤ 2 := t.2.2.trans (by norm_num)
  set L := evalUnweightedFourierInvCLM hβ ht2 x
  set uF : ℝ → EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun s y k ↦
    (evalUnweightedFourierInvCLM hβ ((clamp01Icc s).2.2.trans (by norm_num)) y
      (F (clamp01Icc s) k)).re
  set uG : ℝ → EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun s y l ↦
    (evalUnweightedFourierInvCLM hβ ((clamp01Icc s).2.2.trans (by norm_num)) y
      (G (clamp01Icc s) l)).re
  have hcont_u (P : WienerPath) (s : ℝ) (k : Fin 3) :
      Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (evalUnweightedFourierInvCLM hβ ((clamp01Icc s).2.2.trans (by norm_num)) y
          (P (clamp01Icc s) k)).re) := by
    simp only [evalUnweightedFourierInvCLM_apply]
    exact Complex.continuous_re.comp
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (-innerSL ℝ).continuous₂
        (integrable_unweightFun hβ ((clamp01Icc s).2.2.trans (by norm_num))
          (L1.integrable_coeFn (P (clamp01Icc s) k))))
  have hbd_u (P : WienerPath) (s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
      |(evalUnweightedFourierInvCLM hβ ((clamp01Icc s).2.2.trans (by norm_num)) y
        (P (clamp01Icc s) k)).re| ≤ ‖P‖ :=
    (Complex.abs_re_le_norm _).trans ((norm_evalUnweightedFourierInvCLM_apply_le _ _ _ _).trans
      ((norm_le_pi_norm _ k).trans (ContinuousMap.norm_coe_le_norm P _)))
  have hterm_eq (k l : Fin 3) : (L (weightedOseenTerm hβ j k l F G t)).re =
      -∫ s in Ioo (0 : ℝ) t.1, ∫ y : EuclideanSpace ℝ (Fin 3),
        oseenTensorKernel j k l (t.1 - s) (x - y) * (uF s y k * uG s y l) := by
    have hL_comm := L.integral_comp_comm (integrableOn_weightedOseenSlice_Ioo hβ j k l F G t)
    have hre_comm := Complex.reCLM.integral_comp_comm
      (L.integrable_comp (integrableOn_weightedOseenSlice_Ioo hβ j k l F G t))
    rw [weightedOseenTerm_apply, ← hL_comm,
      show (∫ s in Ioo (0 : ℝ) t.1, L (weightedOseenSlice β j k l t.1 s
        (F (clamp01Icc s) k) (G (clamp01Icc s) l))).re =
        Complex.reCLM (∫ s in Ioo (0 : ℝ) t.1, L (weightedOseenSlice β j k l t.1 s
          (F (clamp01Icc s) k) (G (clamp01Icc s) l))) from rfl, ← hre_comm, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    simpa [L, uF, uG, hcl] using evalUnweightedFourierInvCLM_weightedOseenSlice hβ ht2 hs.2 j k l
      (hF (clamp01Icc s) k) (hG (clamp01Icc s) l) x
  have hint_s (k l : Fin 3) : IntegrableOn (fun s : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin 3),
      oseenTensorKernel j k l (t.1 - s) (x - y) * (uF s y k * uG s y l))
      (Ioo (0 : ℝ) t.1) volume := by
    refine ((Complex.reCLM.comp (L.restrictScalars ℝ)).integrable_comp
      (integrableOn_weightedOseenSlice_Ioo hβ j k l F G t)).neg.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    have hslice := evalUnweightedFourierInvCLM_weightedOseenSlice hβ ht2 hs.2 j k l
      (hF (clamp01Icc s) k) (hG (clamp01Icc s) l) x
    change -((evalUnweightedFourierInvCLM hβ ht2 x (weightedOseenSlice β j k l t.1 s
      (F (clamp01Icc s) k) (G (clamp01Icc s) l))).re) = _
    rw [hslice, neg_neg]; simp [uF, uG, hcl]
  have hint_y (k l : Fin 3) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) t.1) :
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        oseenTensorKernel j k l (t.1 - s) (x - y) * (uF s y k * uG s y l)) volume := by
    have hK := (integrable_oseenTensorKernel j k l (sub_pos.mpr hs.2)).comp_sub_left x
    refine (hK.norm.const_mul (‖F‖ * ‖G‖)).mono'
      (hK.aestronglyMeasurable.mul ((hcont_u F s k).mul (hcont_u G s l)).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (‖F‖ * ‖G‖)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hbd_u F s y k) (hbd_u G s y l) (abs_nonneg _) (norm_nonneg F)) (abs_nonneg _)
  simp only [weightedOseenBilinear_apply, map_sum, Complex.re_sum, hterm_eq, Finset.sum_neg_distrib]
  congr 1
  simp_rw [← integral_finsetSum _ fun l _ ↦ hint_s _ l]
  rw [← integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_s k l]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  simp_rw [← integral_finsetSum _ fun l _ ↦ hint_y _ l hs]
  rw [← integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_y k l hs]

end WeightedPathOp

/-! ### 3. Asymmetric Picard fixed-point theorem -/

section AsymmetricPicard

private lemma integrableOn_rpow_half_mul_cont {f : Set.Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f)
    (t : Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun s : ℝ ↦ (t.1 - s) ^ (-1 / 2 : ℝ) * f (clamp01Icc s))
      (Ioo (0 : ℝ) t.1) volume := by
  have ⟨hrpow_int, _⟩ := integral_sub_rpow_Ioo t.2.1 (p := -1 / 2) (by norm_num)
  have hcont : ContinuousOn (fun s : ℝ ↦ (t.1 - s) ^ (-1 / 2 : ℝ) * f (clamp01Icc s))
      (Ioo (0 : ℝ) t.1) := fun s hs ↦
    ((ContinuousAt.rpow_const (continuous_const.sub continuous_id).continuousAt
      (Or.inl (sub_pos.mpr hs.2).ne')).mul (hf.comp continuous_clamp01Icc).continuousAt
      ).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun s : Set.Icc (0 : ℝ) 1 ↦ f s) hf.continuousOn
  refine (hrpow_int.const_mul (max M 0)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (by positivity [sub_pos.mpr hs.2]), mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left ((hM _ (mem_univ _)).trans (le_max_left M 0))
    (by positivity [sub_pos.mpr hs.2])

/-- Componentwise norm bounds on `weightedOseenBilinear hβ F G` separating coordinate `0` from
coordinates `(1, 2)` and using the `β^{-1/2}` gain on all terms with `l = 0 ∨ (j ≠ 0 ∧ k = 0)`. -/
theorem norm_weightedOseenBilinear_components_le {β : ℝ} (hβ : 0 < β) (F G : WienerPath)
    {MF0 MF12 MG0 MG12 IF0 IF12 IG12 : ℝ}
    (hMF0 : ∀ t, ‖F t 0‖ ≤ MF0) (hMF12 : ∀ t, ‖F t 1‖ + ‖F t 2‖ ≤ MF12)
    (hMG0 : ∀ t, ‖G t 0‖ ≤ MG0) (hMG12 : ∀ t, ‖G t 1‖ + ‖G t 2‖ ≤ MG12)
    (hIF0 : ∀ t : Set.Icc (0 : ℝ) 1,
      ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) 0‖ ≤ IF0)
    (hIF12 : ∀ t : Set.Icc (0 : ℝ) 1,
      ∫ s in Ioo (0 : ℝ) t.1,
        (t.1 - s) ^ (-1 / 2 : ℝ) * (‖F (clamp01Icc s) 1‖ + ‖F (clamp01Icc s) 2‖) ≤ IF12)
    (hIG12 : ∀ t : Set.Icc (0 : ℝ) 1,
      ∫ s in Ioo (0 : ℝ) t.1,
        (t.1 - s) ^ (-1 / 2 : ℝ) * (‖G (clamp01Icc s) 1‖ + ‖G (clamp01Icc s) 2‖) ≤ IG12)
    (t : Set.Icc (0 : ℝ) 1) :
    let cβ := 4 * Real.sqrt (2 * Real.pi / β)
    ‖weightedOseenBilinear hβ.le F G t 0‖ ≤
      2 * cβ * (MF0 + MF12) * MG0 + min (IF0 * MG12) (MF0 * IG12) +
        min (IF12 * MG12) (MF12 * IG12) ∧
    ‖weightedOseenBilinear hβ.le F G t 1‖ + ‖weightedOseenBilinear hβ.le F G t 2‖ ≤
      4 * cβ * ((MF0 + MF12) * MG0 + MF0 * MG12) + 2 * min (IF12 * MG12) (MF12 * IG12) := by
  intro cβ
  have hcβ_nn : 0 ≤ cβ := by positivity
  have hMF0_nn : 0 ≤ MF0 := (norm_nonneg _).trans (hMF0 t)
  have hMG0_nn : 0 ≤ MG0 := (norm_nonneg _).trans (hMG0 t)
  have hMF12_nn : 0 ≤ MF12 := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hMF12 t)
  have hMG12_nn : 0 ≤ MG12 := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hMG12 t)
  have hMF1 (s : Set.Icc (0 : ℝ) 1) : ‖F s 1‖ ≤ MF12 := by linarith [hMF12 s, norm_nonneg (F s 2)]
  have hMF2 (s : Set.Icc (0 : ℝ) 1) : ‖F s 2‖ ≤ MF12 := by linarith [hMF12 s, norm_nonneg (F s 1)]
  have hMG1 (s : Set.Icc (0 : ℝ) 1) : ‖G s 1‖ ≤ MG12 := by linarith [hMG12 s, norm_nonneg (G s 2)]
  have hMG2 (s : Set.Icc (0 : ℝ) 1) : ‖G s 2‖ ≤ MG12 := by linarith [hMG12 s, norm_nonneg (G s 1)]
  have hint_prod (k l : Fin 3) : IntegrableOn (fun s : ℝ ↦
      (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) k‖ * ‖G (clamp01Icc s) l‖)
      (Ioo (0 : ℝ) t.1) volume :=
    (integrableOn_rpow_half_mul_cont (f := fun s ↦ ‖F s k‖ * ‖G s l‖)
      ((continuous_norm.comp ((continuous_apply k).comp F.continuous)).mul
        (continuous_norm.comp ((continuous_apply l).comp G.continuous))) t).congr
      (.of_forall fun _ ↦ by ring)
  have hint_F (k : Fin 3) : IntegrableOn (fun s : ℝ ↦
      (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) k‖) (Ioo (0 : ℝ) t.1) volume :=
    integrableOn_rpow_half_mul_cont
      (continuous_norm.comp ((continuous_apply k).comp F.continuous)) t
  have hint_G (l : Fin 3) : IntegrableOn (fun s : ℝ ↦
      (t.1 - s) ^ (-1 / 2 : ℝ) * ‖G (clamp01Icc s) l‖) (Ioo (0 : ℝ) t.1) volume :=
    integrableOn_rpow_half_mul_cont
      (continuous_norm.comp ((continuous_apply l).comp G.continuous)) t
  have h0_12 (j : Fin 3) :
      ‖weightedOseenTerm hβ.le j 0 1 F G t‖ + ‖weightedOseenTerm hβ.le j 0 2 F G t‖ ≤
        min (IF0 * MG12) (MF0 * IG12) := by
    have hsum_le : ‖weightedOseenTerm hβ.le j 0 1 F G t‖ + ‖weightedOseenTerm hβ.le j 0 2 F G t‖ ≤
        ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) 0‖ *
          (‖G (clamp01Icc s) 1‖ + ‖G (clamp01Icc s) 2‖) := by
      refine (add_le_add (norm_weightedOseenTerm_le hβ.le j 0 1 F G t)
        (norm_weightedOseenTerm_le hβ.le j 0 2 F G t)).trans ?_
      rw [← integral_add (hint_prod 0 1) (hint_prod 0 2)]
      exact (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring).le
    refine le_min ?_ ?_
    · refine hsum_le.trans ?_
      have h1 : ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) 0‖ *
            (‖G (clamp01Icc s) 1‖ + ‖G (clamp01Icc s) 2‖) ≤
          ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) 0‖ * MG12 :=
        integral_mono_ae ((hint_prod 0 1).add (hint_prod 0 2) |>.congr
            (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring))
          ((hint_F 0).mul_const MG12) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
            mul_le_mul_of_nonneg_left (hMG12 _) (by positivity [sub_pos.mpr hs.2]))
      rw [integral_mul_const] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hIF0 t) hMG12_nn)
    · refine hsum_le.trans ?_
      have h1 : ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) 0‖ *
            (‖G (clamp01Icc s) 1‖ + ‖G (clamp01Icc s) 2‖) ≤
          ∫ s in Ioo (0 : ℝ) t.1, MF0 * ((t.1 - s) ^ (-1 / 2 : ℝ) *
            (‖G (clamp01Icc s) 1‖ + ‖G (clamp01Icc s) 2‖)) :=
        integral_mono_ae ((hint_prod 0 1).add (hint_prod 0 2) |>.congr
            (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring))
          (((hint_G 1).add (hint_G 2) |>.congr
            (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)).const_mul MF0)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            have h := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hMF0 (clamp01Icc s))
                (Real.rpow_nonneg (sub_pos.mpr hs.2).le (-1 / 2 : ℝ)))
              (add_nonneg (norm_nonneg (G (clamp01Icc s) 1)) (norm_nonneg (G (clamp01Icc s) 2)))
            dsimp only; linarith)
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hIG12 t) hMF0_nn)
  have h12_12 (j : Fin 3) :
      ‖weightedOseenTerm hβ.le j 1 1 F G t‖ + ‖weightedOseenTerm hβ.le j 1 2 F G t‖ +
        (‖weightedOseenTerm hβ.le j 2 1 F G t‖ + ‖weightedOseenTerm hβ.le j 2 2 F G t‖) ≤
        min (IF12 * MG12) (MF12 * IG12) := by
    have hsum_le : ‖weightedOseenTerm hβ.le j 1 1 F G t‖ + ‖weightedOseenTerm hβ.le j 1 2 F G t‖ +
          (‖weightedOseenTerm hβ.le j 2 1 F G t‖ + ‖weightedOseenTerm hβ.le j 2 2 F G t‖) ≤
        ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
          (‖F (clamp01Icc s) 1‖ + ‖F (clamp01Icc s) 2‖) *
          (‖G (clamp01Icc s) 1‖ + ‖G (clamp01Icc s) 2‖) := by
      refine (add_le_add (add_le_add (norm_weightedOseenTerm_le hβ.le j 1 1 F G t)
        (norm_weightedOseenTerm_le hβ.le j 1 2 F G t))
        (add_le_add (norm_weightedOseenTerm_le hβ.le j 2 1 F G t)
        (norm_weightedOseenTerm_le hβ.le j 2 2 F G t))).trans ?_
      have h12 : IntegrableOn (fun s ↦
          (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) 1‖ * ‖G (clamp01Icc s) 1‖ +
          (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) 1‖ * ‖G (clamp01Icc s) 2‖)
          (Ioo (0 : ℝ) t.1) volume := (hint_prod 1 1).add (hint_prod 1 2)
      have h21 : IntegrableOn (fun s ↦
          (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) 2‖ * ‖G (clamp01Icc s) 1‖ +
          (t.1 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) 2‖ * ‖G (clamp01Icc s) 2‖)
          (Ioo (0 : ℝ) t.1) volume := (hint_prod 2 1).add (hint_prod 2 2)
      rw [← integral_add (hint_prod 1 1) (hint_prod 1 2),
        ← integral_add (hint_prod 2 1) (hint_prod 2 2), ← integral_add h12 h21]
      exact (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring).le
    have hint_lhs : IntegrableOn (fun s : ℝ ↦ (t.1 - s) ^ (-1 / 2 : ℝ) *
        (‖F (clamp01Icc s) 1‖ + ‖F (clamp01Icc s) 2‖) *
        (‖G (clamp01Icc s) 1‖ + ‖G (clamp01Icc s) 2‖)) (Ioo (0 : ℝ) t.1) volume :=
      (((hint_prod 1 1).add (hint_prod 1 2)).add ((hint_prod 2 1).add (hint_prod 2 2))).congr
        (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
    refine le_min ?_ ?_
    · refine hsum_le.trans ?_
      have h1 : ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
            (‖F (clamp01Icc s) 1‖ + ‖F (clamp01Icc s) 2‖) *
            (‖G (clamp01Icc s) 1‖ + ‖G (clamp01Icc s) 2‖) ≤
          ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
            (‖F (clamp01Icc s) 1‖ + ‖F (clamp01Icc s) 2‖) * MG12 :=
        integral_mono_ae hint_lhs
          ((((hint_F 1).add (hint_F 2)).congr
            (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)).mul_const MG12)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
            mul_le_mul_of_nonneg_left (hMG12 _) (by positivity [sub_pos.mpr hs.2]))
      rw [integral_mul_const] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hIF12 t) hMG12_nn)
    · refine hsum_le.trans ?_
      have h1 : ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) *
            (‖F (clamp01Icc s) 1‖ + ‖F (clamp01Icc s) 2‖) *
            (‖G (clamp01Icc s) 1‖ + ‖G (clamp01Icc s) 2‖) ≤
          ∫ s in Ioo (0 : ℝ) t.1, MF12 * ((t.1 - s) ^ (-1 / 2 : ℝ) *
            (‖G (clamp01Icc s) 1‖ + ‖G (clamp01Icc s) 2‖)) :=
        integral_mono_ae hint_lhs
          ((((hint_G 1).add (hint_G 2)).congr
            (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)).const_mul MF12)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            have h := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hMF12 (clamp01Icc s))
                (Real.rpow_nonneg (sub_pos.mpr hs.2).le (-1 / 2 : ℝ)))
              (add_nonneg (norm_nonneg (G (clamp01Icc s) 1)) (norm_nonneg (G (clamp01Icc s) 2)))
            dsimp only; linarith)
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hIG12 t) hMF12_nn)
  have hl0 (j : Fin 3) :
      ‖weightedOseenTerm hβ.le j 0 0 F G t‖ + ‖weightedOseenTerm hβ.le j 1 0 F G t‖ +
        ‖weightedOseenTerm hβ.le j 2 0 F G t‖ ≤ 2 * cβ * (MF0 + MF12) * MG0 := by
    have h00 := norm_weightedOseenTerm_gain_le (j := j) (k := 0) (l := 0) (Or.inl rfl)
      hβ hMF0 hMG0 t
    have h10 := norm_weightedOseenTerm_gain_le (j := j) (k := 1) (l := 0) (Or.inl rfl)
      hβ hMF1 hMG0 t
    have h20 := norm_weightedOseenTerm_gain_le (j := j) (k := 2) (l := 0) (Or.inl rfl)
      hβ hMF2 hMG0 t
    have hnn : 0 ≤ cβ * MF0 * MG0 := by positivity
    linarith
  have h0_12_gain {j : Fin 3} (hj : j ≠ 0) :
      ‖weightedOseenTerm hβ.le j 0 1 F G t‖ + ‖weightedOseenTerm hβ.le j 0 2 F G t‖ ≤
        2 * cβ * MF0 * MG12 := by
    have h01 := norm_weightedOseenTerm_gain_le (j := j) (k := 0) (l := 1)
      (Or.inr ⟨hj, rfl⟩) hβ hMF0 hMG1 t
    have h02 := norm_weightedOseenTerm_gain_le (j := j) (k := 0) (l := 2)
      (Or.inr ⟨hj, rfl⟩) hβ hMF0 hMG2 t
    linarith
  have hsum_tri (j : Fin 3) : ‖weightedOseenBilinear hβ.le F G t j‖ ≤
      (‖weightedOseenTerm hβ.le j 0 0 F G t‖ + ‖weightedOseenTerm hβ.le j 1 0 F G t‖ +
        ‖weightedOseenTerm hβ.le j 2 0 F G t‖) +
      (‖weightedOseenTerm hβ.le j 0 1 F G t‖ + ‖weightedOseenTerm hβ.le j 0 2 F G t‖) +
      (‖weightedOseenTerm hβ.le j 1 1 F G t‖ + ‖weightedOseenTerm hβ.le j 1 2 F G t‖ +
        (‖weightedOseenTerm hβ.le j 2 1 F G t‖ + ‖weightedOseenTerm hβ.le j 2 2 F G t‖)) := by
    rw [weightedOseenBilinear_apply]
    have h1 := (norm_sum_le (Finset.univ : Finset (Fin 3))
        (fun k ↦ ∑ l : Fin 3, weightedOseenTerm hβ.le j k l F G t)).trans
      (Finset.sum_le_sum fun k _ ↦ norm_sum_le (Finset.univ : Finset (Fin 3))
        (fun l ↦ weightedOseenTerm hβ.le j k l F G t))
    simp only [Fin.sum_univ_three] at h1 ⊢
    linarith
  refine ⟨?_, ?_⟩
  · linarith [hsum_tri 0, hl0 0, h0_12 0, h12_12 0]
  · have hb1 := hsum_tri 1
    have hb2 := hsum_tri 2
    linarith [hl0 1, hl0 2, h0_12_gain (by decide : (1 : Fin 3) ≠ 0),
      h0_12_gain (by decide : (2 : Fin 3) ≠ 0), h12_12 1, h12_12 2]

private lemma integral_rpow_half_mul_const_le {c : ℝ} (hc : 0 ≤ c) {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf_cont : Continuous f) (hf_le : ∀ t, f t ≤ c) (t : Set.Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * f (clamp01Icc s) ≤ 2 * c := by
  have ⟨hrpow_int, hrpow_eq⟩ := integral_sub_rpow_Ioo t.2.1 (p := -1 / 2) (by norm_num)
  calc ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * f (clamp01Icc s)
    _ ≤ ∫ s in Ioo (0 : ℝ) t.1, c * (t.1 - s) ^ (-1 / 2 : ℝ) :=
        integral_mono_ae (integrableOn_rpow_half_mul_cont hf_cont t) (hrpow_int.const_mul c)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            dsimp only; rw [mul_comm c]
            exact mul_le_mul_of_nonneg_left (hf_le _)
              (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
    _ = 2 * c * Real.sqrt t.1 := by
        rw [integral_const_mul, hrpow_eq, Real.sqrt_eq_rpow]
        have hq : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
        rw [hq]; ring
    _ ≤ 2 * c * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr t.2.2) (by positivity)
    _ = 2 * c := mul_one _

/-- **Asymmetric Picard fixed-point theorem** for `Y = weightedOseenBilinear hβ (U₁ + Y) (U₁ + Y)`
on the closed Hermitian ball `‖Y t 0‖ ≤ R₀`, `‖Y t 1‖ + ‖Y t 2‖ ≤ ρ`. -/
theorem exists_fixedPoint_weightedOseen {β : ℝ} (hβ : 0 < β) {U₁ : WienerPath}
    (hU₁_herm : IsHermitianPath U₁)
    {M₀ M₁₂ I₀ I₁₂ B₀ B₁₂ R₀ ρ Λ : ℝ}
    (hR₀ : 0 ≤ R₀) (hρ : 0 ≤ ρ) (hΛ : 1 ≤ Λ)
    (hM₀ : ∀ t, ‖U₁ t 0‖ ≤ M₀) (hM₁₂ : ∀ t, ‖U₁ t 1‖ + ‖U₁ t 2‖ ≤ M₁₂)
    (hI₀ : ∀ t : Set.Icc (0 : ℝ) 1,
      ∫ s in Ioo (0 : ℝ) t.1, (t.1 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 0‖ ≤ I₀)
    (hI₁₂ : ∀ t : Set.Icc (0 : ℝ) 1,
      ∫ s in Ioo (0 : ℝ) t.1,
        (t.1 - s) ^ (-1 / 2 : ℝ) * (‖U₁ (clamp01Icc s) 1‖ + ‖U₁ (clamp01Icc s) 2‖) ≤ I₁₂)
    (hB₀ : ∀ t, ‖weightedOseenBilinear hβ.le U₁ U₁ t 0‖ ≤ B₀)
    (hB₁₂ : ∀ t, ‖weightedOseenBilinear hβ.le U₁ U₁ t 1‖ +
      ‖weightedOseenBilinear hβ.le U₁ U₁ t 2‖ ≤ B₁₂)
    (hself0 : let cβ := 4 * Real.sqrt (2 * Real.pi / β)
      B₀ + 2 * cβ * ((M₀ + M₁₂) * R₀ + (R₀ + ρ) * (M₀ + R₀)) +
        (I₀ + 2 * I₁₂ + 2 * R₀ + 2 * ρ) * ρ + R₀ * I₁₂ ≤ R₀)
    (hself12 : let cβ := 4 * Real.sqrt (2 * Real.pi / β)
      B₁₂ + 4 * cβ * ((M₀ + M₁₂) * R₀ + M₀ * ρ + (R₀ + ρ) * (M₀ + R₀) + R₀ * (M₁₂ + ρ)) +
        4 * (I₁₂ + ρ) * ρ ≤ ρ)
    (hcon0 : let cβ := 4 * Real.sqrt (2 * Real.pi / β)
      2 * cβ * (2 * M₀ + 2 * R₀ + M₁₂ + ρ) + I₁₂ + 2 * ρ +
        Λ * (8 * cβ * (M₀ + R₀ + M₁₂ + ρ)) ≤ 1 / 2)
    (hcon12 : let cβ := 4 * Real.sqrt (2 * Real.pi / β)
      2 * cβ * (M₀ + R₀) + I₀ + 2 * R₀ + 2 * I₁₂ + 4 * ρ +
        Λ * (8 * cβ * (M₀ + R₀) + 4 * (I₁₂ + 2 * ρ)) ≤ Λ / 2) :
    ∃ Y : WienerPath,
      IsHermitianPath Y ∧
      (∀ t, ‖Y t 0‖ ≤ R₀) ∧
      (∀ t, ‖Y t 1‖ + ‖Y t 2‖ ≤ ρ) ∧
      Y = weightedOseenBilinear hβ.le (U₁ + Y) (U₁ + Y) ∧
      (∀ t, ‖Y t 0 - weightedOseenBilinear hβ.le U₁ U₁ t 0‖ ≤
        2 * (4 * Real.sqrt (2 * Real.pi / β)) * ((M₀ + M₁₂) * R₀ + (R₀ + ρ) * (M₀ + R₀)) +
          (I₀ + 2 * I₁₂ + 2 * R₀ + 2 * ρ) * ρ + R₀ * I₁₂) := by
  set cβ := 4 * Real.sqrt (2 * Real.pi / β)
  have hcβ_nn : 0 ≤ cβ := by positivity
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ ⟨0, le_rfl, zero_le_one⟩)
  have hM₁₂_nn : 0 ≤ M₁₂ :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hM₁₂ ⟨0, le_rfl, zero_le_one⟩)
  set Φ : WienerPath → WienerPath := fun Y ↦ weightedOseenBilinear hβ.le (U₁ + Y) (U₁ + Y)
  set D : WienerPath → ℝ := fun Z ↦ ⨆ t : Set.Icc (0 : ℝ) 1, ‖Z t 0‖
  set E : WienerPath → ℝ := fun Z ↦ ⨆ t : Set.Icc (0 : ℝ) 1, (‖Z t 1‖ + ‖Z t 2‖)
  have hbddD (Z : WienerPath) : BddAbove (range fun t : Set.Icc (0 : ℝ) 1 ↦ ‖Z t 0‖) :=
    ⟨‖Z‖, by
      rintro _ ⟨t, rfl⟩
      exact (norm_le_pi_norm _ 0).trans (ContinuousMap.norm_coe_le_norm Z t)⟩
  have hbddE (Z : WienerPath) :
      BddAbove (range fun t : Set.Icc (0 : ℝ) 1 ↦ ‖Z t 1‖ + ‖Z t 2‖) :=
    ⟨2 * ‖Z‖, by
      rintro _ ⟨t, rfl⟩
      have h1 : ‖Z t 1‖ ≤ ‖Z‖ := (norm_le_pi_norm _ 1).trans (ContinuousMap.norm_coe_le_norm Z t)
      have h2 : ‖Z t 2‖ ≤ ‖Z‖ := (norm_le_pi_norm _ 2).trans (ContinuousMap.norm_coe_le_norm Z t)
      linarith⟩
  have hD_le (Z : WienerPath) (t : Set.Icc (0 : ℝ) 1) : ‖Z t 0‖ ≤ D Z := le_ciSup (hbddD Z) t
  have hE_le (Z : WienerPath) (t : Set.Icc (0 : ℝ) 1) : ‖Z t 1‖ + ‖Z t 2‖ ≤ E Z :=
    le_ciSup (hbddE Z) t
  have hD_nn (Z : WienerPath) : 0 ≤ D Z :=
    (norm_nonneg _).trans (hD_le Z ⟨0, le_rfl, zero_le_one⟩)
  have hE_nn (Z : WienerPath) : 0 ≤ E Z :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hE_le Z ⟨0, le_rfl, zero_le_one⟩)
  have hnorm_le_W (Z : WienerPath) : ‖Z‖ ≤ D Z + Λ * E Z := by
    have hW_nn : 0 ≤ D Z + Λ * E Z := add_nonneg (hD_nn Z) (mul_nonneg (by linarith) (hE_nn Z))
    rw [ContinuousMap.norm_le _ hW_nn]
    intro t; rw [pi_norm_le_iff_of_nonneg hW_nn]
    intro j
    match j with
    | 0 => linarith [hD_le Z t, mul_nonneg (show (0 : ℝ) ≤ Λ by linarith) (hE_nn Z)]
    | 1 =>
      have h1 : ‖Z t 1‖ ≤ E Z := by linarith [hE_le Z t, norm_nonneg (Z t 2)]
      nlinarith [hD_nn Z, hE_nn Z]
    | 2 =>
      have h2 : ‖Z t 2‖ ≤ E Z := by linarith [hE_le Z t, norm_nonneg (Z t 1)]
      nlinarith [hD_nn Z, hE_nn Z]
  have hrem (Y : WienerPath) (hY0 : ∀ t, ‖Y t 0‖ ≤ R₀) (hY12 : ∀ t, ‖Y t 1‖ + ‖Y t 2‖ ≤ ρ)
      (t : Set.Icc (0 : ℝ) 1) :
      ‖Φ Y t 0 - weightedOseenBilinear hβ.le U₁ U₁ t 0‖ ≤
        2 * cβ * ((M₀ + M₁₂) * R₀ + (R₀ + ρ) * (M₀ + R₀)) +
          (I₀ + 2 * I₁₂ + 2 * R₀ + 2 * ρ) * ρ + R₀ * I₁₂ ∧
      ‖Φ Y t 1 - weightedOseenBilinear hβ.le U₁ U₁ t 1‖ +
        ‖Φ Y t 2 - weightedOseenBilinear hβ.le U₁ U₁ t 2‖ ≤
        4 * cβ * ((M₀ + M₁₂) * R₀ + M₀ * ρ + (R₀ + ρ) * (M₀ + R₀) + R₀ * (M₁₂ + ρ)) +
          4 * (I₁₂ + ρ) * ρ := by
    have hsplit : Φ Y - weightedOseenBilinear hβ.le U₁ U₁ =
        weightedOseenBilinear hβ.le U₁ Y + weightedOseenBilinear hβ.le Y U₁ +
        weightedOseenBilinear hβ.le Y Y := by
      dsimp only [Φ]
      rw [weightedOseenBilinear_add_left, weightedOseenBilinear_add_right,
        weightedOseenBilinear_add_right]; abel
    have hIY0 (s : Set.Icc (0 : ℝ) 1) :
        ∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) * ‖Y (clamp01Icc u) 0‖ ≤ 2 * R₀ :=
      integral_rpow_half_mul_const_le hR₀
        (continuous_norm.comp ((continuous_apply 0).comp Y.continuous)) hY0 s
    have hIY12 (s : Set.Icc (0 : ℝ) 1) :
        ∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) *
          (‖Y (clamp01Icc u) 1‖ + ‖Y (clamp01Icc u) 2‖) ≤ 2 * ρ :=
      integral_rpow_half_mul_const_le hρ ((continuous_norm.comp ((continuous_apply 1).comp
        Y.continuous)).add (continuous_norm.comp ((continuous_apply 2).comp Y.continuous))) hY12 s
    have hUY := norm_weightedOseenBilinear_components_le hβ U₁ Y hM₀ hM₁₂ hY0 hY12 hI₀ hI₁₂ hIY12 t
    have hYU := norm_weightedOseenBilinear_components_le hβ Y U₁ hY0 hY12 hM₀ hM₁₂ hIY0 hIY12 hI₁₂ t
    have hYY := norm_weightedOseenBilinear_components_le hβ Y Y hY0 hY12 hY0 hY12 hIY0 hIY12 hIY12 t
    have hpt (j : Fin 3) : ‖Φ Y t j - weightedOseenBilinear hβ.le U₁ U₁ t j‖ ≤
        ‖weightedOseenBilinear hβ.le U₁ Y t j‖ + ‖weightedOseenBilinear hβ.le Y U₁ t j‖ +
        ‖weightedOseenBilinear hβ.le Y Y t j‖ := by
      have heq : Φ Y t j - weightedOseenBilinear hβ.le U₁ U₁ t j =
          weightedOseenBilinear hβ.le U₁ Y t j + weightedOseenBilinear hβ.le Y U₁ t j +
          weightedOseenBilinear hβ.le Y Y t j := by
        simpa using congrArg (fun P : WienerPath ↦ P t j) hsplit
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    refine ⟨?_, ?_⟩
    · have h1 := hUY.1; have h2 := hYU.1; have h3 := hYY.1
      have hm1 : min (I₀ * ρ) (M₀ * (2 * ρ)) ≤ I₀ * ρ := min_le_left _ _
      have hm2 : min (I₁₂ * ρ) (M₁₂ * (2 * ρ)) ≤ I₁₂ * ρ := min_le_left _ _
      have hm3 : min (2 * R₀ * M₁₂) (R₀ * I₁₂) ≤ R₀ * I₁₂ := min_le_right _ _
      have hm4 : min (2 * ρ * M₁₂) (ρ * I₁₂) ≤ ρ * I₁₂ := min_le_right _ _
      have hm5 : min (2 * R₀ * ρ) (R₀ * (2 * ρ)) ≤ 2 * R₀ * ρ := min_le_left _ _
      have hm6 : min (2 * ρ * ρ) (ρ * (2 * ρ)) ≤ 2 * ρ * ρ := min_le_left _ _
      linarith [hpt 0]
    · have h1 := hUY.2; have h2 := hYU.2; have h3 := hYY.2
      have hm1 : min (I₁₂ * ρ) (M₁₂ * (2 * ρ)) ≤ I₁₂ * ρ := min_le_left _ _
      have hm2 : min (2 * ρ * M₁₂) (ρ * I₁₂) ≤ ρ * I₁₂ := min_le_right _ _
      have hm3 : min (2 * ρ * ρ) (ρ * (2 * ρ)) ≤ 2 * ρ * ρ := min_le_left _ _
      linarith [hpt 1, hpt 2]
  have hself (Y : WienerPath) (hYh : IsHermitianPath Y)
      (hY0 : ∀ t, ‖Y t 0‖ ≤ R₀) (hY12 : ∀ t, ‖Y t 1‖ + ‖Y t 2‖ ≤ ρ) :
      IsHermitianPath (Φ Y) ∧ (∀ t, ‖Φ Y t 0‖ ≤ R₀) ∧ (∀ t, ‖Φ Y t 1‖ + ‖Φ Y t 2‖ ≤ ρ) := by
    refine ⟨isHermitianPath_weightedOseenBilinear hβ.le (hU₁_herm.add hYh) (hU₁_herm.add hYh),
      fun t ↦ ?_, fun t ↦ ?_⟩
    · have htri : ‖Φ Y t 0‖ ≤ ‖weightedOseenBilinear hβ.le U₁ U₁ t 0‖ +
          ‖Φ Y t 0 - weightedOseenBilinear hβ.le U₁ U₁ t 0‖ := by
        simpa using norm_add_le (weightedOseenBilinear hβ.le U₁ U₁ t 0)
          (Φ Y t 0 - weightedOseenBilinear hβ.le U₁ U₁ t 0)
      linarith [hB₀ t, (hrem Y hY0 hY12 t).1, hself0]
    · have htri1 : ‖Φ Y t 1‖ ≤ ‖weightedOseenBilinear hβ.le U₁ U₁ t 1‖ +
          ‖Φ Y t 1 - weightedOseenBilinear hβ.le U₁ U₁ t 1‖ := by
        simpa using norm_add_le (weightedOseenBilinear hβ.le U₁ U₁ t 1)
          (Φ Y t 1 - weightedOseenBilinear hβ.le U₁ U₁ t 1)
      have htri2 : ‖Φ Y t 2‖ ≤ ‖weightedOseenBilinear hβ.le U₁ U₁ t 2‖ +
          ‖Φ Y t 2 - weightedOseenBilinear hβ.le U₁ U₁ t 2‖ := by
        simpa using norm_add_le (weightedOseenBilinear hβ.le U₁ U₁ t 2)
          (Φ Y t 2 - weightedOseenBilinear hβ.le U₁ U₁ t 2)
      linarith [hB₁₂ t, (hrem Y hY0 hY12 t).2, hself12]
  have hcontr (Y Y' : WienerPath) (hY0 : ∀ t, ‖Y t 0‖ ≤ R₀) (hY12 : ∀ t, ‖Y t 1‖ + ‖Y t 2‖ ≤ ρ)
      (hY'0 : ∀ t, ‖Y' t 0‖ ≤ R₀) (hY'12 : ∀ t, ‖Y' t 1‖ + ‖Y' t 2‖ ≤ ρ) :
      D (Φ Y - Φ Y') + Λ * E (Φ Y - Φ Y') ≤ (1 / 2 : ℝ) * (D (Y - Y') + Λ * E (Y - Y')) := by
    set Z := Y - Y'
    have hdiff : Φ Y - Φ Y' = weightedOseenBilinear hβ.le (U₁ + Y) Z +
        weightedOseenBilinear hβ.le Z (U₁ + Y') := by
      dsimp only [Φ, Z]
      rw [weightedOseenBilinear_sub_right, weightedOseenBilinear_sub_left]
      simp only [weightedOseenBilinear_add_left, weightedOseenBilinear_add_right]
      abel
    have hUY0 (t : Set.Icc (0 : ℝ) 1) : ‖(U₁ + Y) t 0‖ ≤ M₀ + R₀ :=
      (norm_add_le _ _).trans (add_le_add (hM₀ t) (hY0 t))
    have hUY12 (t : Set.Icc (0 : ℝ) 1) : ‖(U₁ + Y) t 1‖ + ‖(U₁ + Y) t 2‖ ≤ M₁₂ + ρ := by
      simp only [ContinuousMap.add_apply, Pi.add_apply]
      linarith [norm_add_le (U₁ t 1) (Y t 1), norm_add_le (U₁ t 2) (Y t 2), hM₁₂ t, hY12 t]
    have hUY'0 (t : Set.Icc (0 : ℝ) 1) : ‖(U₁ + Y') t 0‖ ≤ M₀ + R₀ :=
      (norm_add_le _ _).trans (add_le_add (hM₀ t) (hY'0 t))
    have hUY'12 (t : Set.Icc (0 : ℝ) 1) : ‖(U₁ + Y') t 1‖ + ‖(U₁ + Y') t 2‖ ≤ M₁₂ + ρ := by
      simp only [ContinuousMap.add_apply, Pi.add_apply]
      linarith [norm_add_le (U₁ t 1) (Y' t 1), norm_add_le (U₁ t 2) (Y' t 2), hM₁₂ t, hY'12 t]
    have hIUY0 (s : Set.Icc (0 : ℝ) 1) :
        ∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) * ‖(U₁ + Y) (clamp01Icc u) 0‖ ≤
          I₀ + 2 * R₀ := by
      have hYint := integral_rpow_half_mul_const_le hR₀
        (continuous_norm.comp ((continuous_apply 0).comp Y.continuous)) hY0 s
      have hint (P : WienerPath) := integrableOn_rpow_half_mul_cont
        (continuous_norm.comp ((continuous_apply 0).comp P.continuous)) s
      calc ∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) * ‖(U₁ + Y) (clamp01Icc u) 0‖
        _ ≤ ∫ u in Ioo (0 : ℝ) s.1, ((s.1 - u) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc u) 0‖ +
              (s.1 - u) ^ (-1 / 2 : ℝ) * ‖Y (clamp01Icc u) 0‖) :=
            integral_mono_ae (hint (U₁ + Y)) ((hint U₁).add (hint Y))
              ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
                simp only [ContinuousMap.add_apply, Pi.add_apply]
                have h := mul_le_mul_of_nonneg_left (norm_add_le (U₁ (clamp01Icc u) 0)
                  (Y (clamp01Icc u) 0)) (Real.rpow_nonneg (sub_pos.mpr hu.2).le (-1 / 2 : ℝ))
                linarith)
        _ = (∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc u) 0‖) +
            (∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) * ‖Y (clamp01Icc u) 0‖) :=
            integral_add (hint U₁) (hint Y)
        _ ≤ I₀ + 2 * R₀ := add_le_add (hI₀ s) hYint
    have hIUY12 (P : WienerPath) (hP12 : ∀ t, ‖P t 1‖ + ‖P t 2‖ ≤ ρ) (s : Set.Icc (0 : ℝ) 1) :
        ∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) *
          (‖(U₁ + P) (clamp01Icc u) 1‖ + ‖(U₁ + P) (clamp01Icc u) 2‖) ≤ I₁₂ + 2 * ρ := by
      have hPint := integral_rpow_half_mul_const_le hρ
        ((continuous_norm.comp ((continuous_apply 1).comp P.continuous)).add
          (continuous_norm.comp ((continuous_apply 2).comp P.continuous))) hP12 s
      have hint (Q : WienerPath) := integrableOn_rpow_half_mul_cont
        ((continuous_norm.comp ((continuous_apply 1).comp Q.continuous)).add
          (continuous_norm.comp ((continuous_apply 2).comp Q.continuous))) s
      calc ∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) *
            (‖(U₁ + P) (clamp01Icc u) 1‖ + ‖(U₁ + P) (clamp01Icc u) 2‖)
        _ ≤ ∫ u in Ioo (0 : ℝ) s.1, ((s.1 - u) ^ (-1 / 2 : ℝ) *
              (‖U₁ (clamp01Icc u) 1‖ + ‖U₁ (clamp01Icc u) 2‖) +
              (s.1 - u) ^ (-1 / 2 : ℝ) * (‖P (clamp01Icc u) 1‖ + ‖P (clamp01Icc u) 2‖)) :=
            integral_mono_ae (hint (U₁ + P)) ((hint U₁).add (hint P))
              ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
                simp only [ContinuousMap.add_apply, Pi.add_apply]
                have hsum : ‖U₁ (clamp01Icc u) 1 + P (clamp01Icc u) 1‖ +
                    ‖U₁ (clamp01Icc u) 2 + P (clamp01Icc u) 2‖ ≤
                    (‖U₁ (clamp01Icc u) 1‖ + ‖U₁ (clamp01Icc u) 2‖) +
                    (‖P (clamp01Icc u) 1‖ + ‖P (clamp01Icc u) 2‖) := by
                  linarith [norm_add_le (U₁ (clamp01Icc u) 1) (P (clamp01Icc u) 1),
                    norm_add_le (U₁ (clamp01Icc u) 2) (P (clamp01Icc u) 2)]
                have hm := mul_le_mul_of_nonneg_left hsum
                  (Real.rpow_nonneg (sub_pos.mpr hu.2).le (-1 / 2 : ℝ))
                linarith)
        _ = (∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) *
              (‖U₁ (clamp01Icc u) 1‖ + ‖U₁ (clamp01Icc u) 2‖)) +
            (∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) *
              (‖P (clamp01Icc u) 1‖ + ‖P (clamp01Icc u) 2‖)) := integral_add (hint U₁) (hint P)
        _ ≤ I₁₂ + 2 * ρ := add_le_add (hI₁₂ s) hPint
    have hIZ0 (s : Set.Icc (0 : ℝ) 1) :
        ∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) * ‖Z (clamp01Icc u) 0‖ ≤ 2 * D Z :=
      integral_rpow_half_mul_const_le (hD_nn Z)
        (continuous_norm.comp ((continuous_apply 0).comp Z.continuous)) (hD_le Z) s
    have hIZ12 (s : Set.Icc (0 : ℝ) 1) :
        ∫ u in Ioo (0 : ℝ) s.1, (s.1 - u) ^ (-1 / 2 : ℝ) *
          (‖Z (clamp01Icc u) 1‖ + ‖Z (clamp01Icc u) 2‖) ≤ 2 * E Z :=
      integral_rpow_half_mul_const_le (hE_nn Z)
        ((continuous_norm.comp ((continuous_apply 1).comp Z.continuous)).add
          (continuous_norm.comp ((continuous_apply 2).comp Z.continuous))) (hE_le Z) s
    have htri_diff (t : Set.Icc (0 : ℝ) 1) (j : Fin 3) :
        ‖(Φ Y - Φ Y') t j‖ ≤ ‖weightedOseenBilinear hβ.le (U₁ + Y) Z t j‖ +
          ‖weightedOseenBilinear hβ.le Z (U₁ + Y') t j‖ := by
      rw [hdiff, ContinuousMap.add_apply, Pi.add_apply]; exact norm_add_le _ _
    have hD_bound : D (Φ Y - Φ Y') ≤
        (2 * cβ * (2 * M₀ + 2 * R₀ + M₁₂ + ρ) + I₁₂ + 2 * ρ) * D Z +
        (2 * cβ * (M₀ + R₀) + I₀ + 2 * R₀ + 2 * I₁₂ + 4 * ρ) * E Z := by
      refine ciSup_le fun t ↦ ?_
      have h1 := norm_weightedOseenBilinear_components_le hβ (U₁ + Y) Z
        hUY0 hUY12 (hD_le Z) (hE_le Z) hIUY0 (hIUY12 Y hY12) hIZ12 t
      have h2 := norm_weightedOseenBilinear_components_le hβ Z (U₁ + Y')
        (hD_le Z) (hE_le Z) hUY'0 hUY'12 hIZ0 hIZ12 (hIUY12 Y' hY'12) t
      have hm1 : min ((I₀ + 2 * R₀) * E Z) ((M₀ + R₀) * (2 * E Z)) ≤ (I₀ + 2 * R₀) * E Z :=
        min_le_left _ _
      have hm2 : min ((I₁₂ + 2 * ρ) * E Z) ((M₁₂ + ρ) * (2 * E Z)) ≤ (I₁₂ + 2 * ρ) * E Z :=
        min_le_left _ _
      have hm3 : min (2 * D Z * (M₁₂ + ρ)) (D Z * (I₁₂ + 2 * ρ)) ≤ D Z * (I₁₂ + 2 * ρ) :=
        min_le_right _ _
      have hm4 : min (2 * E Z * (M₁₂ + ρ)) (E Z * (I₁₂ + 2 * ρ)) ≤ E Z * (I₁₂ + 2 * ρ) :=
        min_le_right _ _
      linarith [h1.1, h2.1, htri_diff t 0]
    have hE_bound : E (Φ Y - Φ Y') ≤
        (8 * cβ * (M₀ + R₀ + M₁₂ + ρ)) * D Z +
        (8 * cβ * (M₀ + R₀) + 4 * (I₁₂ + 2 * ρ)) * E Z := by
      refine ciSup_le fun t ↦ ?_
      have h1 := norm_weightedOseenBilinear_components_le hβ (U₁ + Y) Z
        hUY0 hUY12 (hD_le Z) (hE_le Z) hIUY0 (hIUY12 Y hY12) hIZ12 t
      have h2 := norm_weightedOseenBilinear_components_le hβ Z (U₁ + Y')
        (hD_le Z) (hE_le Z) hUY'0 hUY'12 hIZ0 hIZ12 (hIUY12 Y' hY'12) t
      have hm1 : min ((I₁₂ + 2 * ρ) * E Z) ((M₁₂ + ρ) * (2 * E Z)) ≤ (I₁₂ + 2 * ρ) * E Z :=
        min_le_left _ _
      have hm2 : min (2 * E Z * (M₁₂ + ρ)) (E Z * (I₁₂ + 2 * ρ)) ≤ E Z * (I₁₂ + 2 * ρ) :=
        min_le_right _ _
      linarith [h1.2, h2.2, htri_diff t 1, htri_diff t 2]
    have hΛ_pos : 0 ≤ Λ := by linarith
    have hD_term := mul_le_mul_of_nonneg_right hcon0 (hD_nn Z)
    have hE_term := mul_le_mul_of_nonneg_right hcon12 (hE_nn Z)
    have hmulE := mul_le_mul_of_nonneg_left hE_bound hΛ_pos
    linarith
  -- Picard iteration `Y_0 = 0`, `Y_{n+1} = Φ (Y_n)`:
  let seq : ℕ → WienerPath := fun n ↦ Nat.rec 0 (fun _ prev ↦ Φ prev) n
  have hseq_mem (n : ℕ) :
      IsHermitianPath (seq n) ∧ (∀ t, ‖seq n t 0‖ ≤ R₀) ∧ (∀ t, ‖seq n t 1‖ + ‖seq n t 2‖ ≤ ρ) := by
    induction n with
    | zero =>
      exact ⟨isHermitianPath_zero,
        fun _ ↦ by change ‖(0 : WienerPath) _ 0‖ ≤ R₀; simpa using hR₀,
        fun _ ↦ by change ‖(0 : WienerPath) _ 1‖ + ‖(0 : WienerPath) _ 2‖ ≤ ρ; simpa using hρ⟩
    | succ k ih => exact hself (seq k) ih.1 ih.2.1 ih.2.2
  have hW_geom (n : ℕ) :
      D (seq (n + 1) - seq n) + Λ * E (seq (n + 1) - seq n) ≤
        (1 / 2 : ℝ) ^ n * (D (seq 1 - seq 0) + Λ * E (seq 1 - seq 0)) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hc := hcontr (seq (k + 1)) (seq k)
        (hseq_mem (k + 1)).2.1 (hseq_mem (k + 1)).2.2 (hseq_mem k).2.1 (hseq_mem k).2.2
      calc D (seq (k + 2) - seq (k + 1)) + Λ * E (seq (k + 2) - seq (k + 1))
        _ ≤ (1 / 2 : ℝ) * (D (seq (k + 1) - seq k) + Λ * E (seq (k + 1) - seq k)) := hc
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (D (seq 1 - seq 0) + Λ * E (seq 1 - seq 0))) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * (D (seq 1 - seq 0) + Λ * E (seq 1 - seq 0)) := by
            rw [pow_succ']; ring
  have hcauchy : CauchySeq seq := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (D (seq 1 - seq 0) + Λ * E (seq 1 - seq 0))
      (by norm_num) fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact (hnorm_le_W (seq (n + 1) - seq n)).trans (by simpa [mul_comm] using hW_geom n)
  obtain ⟨Y, hY_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hY_herm : IsHermitianPath Y := isHermitianPath_of_tendsto (fun n ↦ (hseq_mem n).1) hY_tend
  have heval_tend (t : Set.Icc (0 : ℝ) 1) (j : Fin 3) :
      Tendsto (fun n ↦ ‖seq n t j‖) atTop (𝓝 ‖Y t j‖) := by
    have h1 : Tendsto (fun n ↦ seq n t j) atTop (𝓝 (Y t j)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hY_tend ⊢
      refine squeeze_zero_norm' (.of_forall fun n ↦ ?_) hY_tend
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_le_pi_norm (seq n t - Y t) j).trans (ContinuousMap.norm_coe_le_norm (seq n - Y) t)
    exact h1.norm
  have hY0 (t : Set.Icc (0 : ℝ) 1) : ‖Y t 0‖ ≤ R₀ :=
    le_of_tendsto (heval_tend t 0) (.of_forall fun n ↦ (hseq_mem n).2.1 t)
  have hY12 (t : Set.Icc (0 : ℝ) 1) : ‖Y t 1‖ + ‖Y t 2‖ ≤ ρ :=
    le_of_tendsto ((heval_tend t 1).add (heval_tend t 2)) (.of_forall fun n ↦ (hseq_mem n).2.2 t)
  have hY_fix : Y = Φ Y := by
    have hΦ_tend : Tendsto (fun n ↦ Φ (seq n)) atTop (𝓝 (Φ Y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : Tendsto (fun n ↦ ((1 + 2 * Λ) / 2) * ‖seq n - Y‖) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hY_tend).const_mul ((1 + 2 * Λ) / 2)
      refine squeeze_zero_norm' (.of_forall fun n ↦ ?_) hbound
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hc := hcontr (seq n) Y (hseq_mem n).2.1 (hseq_mem n).2.2 hY0 hY12
      have hD_n : D (seq n - Y) ≤ ‖seq n - Y‖ :=
        ciSup_le fun t ↦ (norm_le_pi_norm _ 0).trans (ContinuousMap.norm_coe_le_norm _ t)
      have hE_n : E (seq n - Y) ≤ 2 * ‖seq n - Y‖ := ciSup_le fun t ↦ by
        have h1 : ‖(seq n - Y) t 1‖ ≤ ‖seq n - Y‖ :=
          (norm_le_pi_norm _ 1).trans (ContinuousMap.norm_coe_le_norm _ t)
        have h2 : ‖(seq n - Y) t 2‖ ≤ ‖seq n - Y‖ :=
          (norm_le_pi_norm _ 2).trans (ContinuousMap.norm_coe_le_norm _ t)
        linarith
      calc ‖Φ (seq n) - Φ Y‖
        _ ≤ D (Φ (seq n) - Φ Y) + Λ * E (Φ (seq n) - Φ Y) := hnorm_le_W _
        _ ≤ (1 / 2 : ℝ) * (D (seq n - Y) + Λ * E (seq n - Y)) := hc
        _ ≤ (1 / 2 : ℝ) * (‖seq n - Y‖ + Λ * (2 * ‖seq n - Y‖)) := by nlinarith
        _ = ((1 + 2 * Λ) / 2) * ‖seq n - Y‖ := by ring
    have hshift : Tendsto (fun n ↦ Φ (seq n)) atTop (𝓝 Y) :=
      hY_tend.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hshift hΦ_tend
  refine ⟨Y, hY_herm, hY0, hY12, hY_fix, fun t ↦ ?_⟩
  simpa only [← hY_fix] using (hrem Y hY0 hY12 t).1

end AsymmetricPicard

end MeasureTheory
