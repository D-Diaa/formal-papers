module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
public import PaperLib.Analysis.Sobolev.CompactBesselPotential.RestrictionBridge
public import PaperLib.Analysis.Sobolev.PeriodicBox.Compactness

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Upper Kolmogorov Number Bounds for Fractional Sobolev Restrictions

Proves the upper power-law bounds `d_n(·) ≤ C * (n + 1) ^ (-α / d)` for:

1. the `L²(T)` embedding `RealFracSobolevOn E s T →L[ℝ] Lp ℝ 2 (volume.restrict T)`
   (`α = s`)
   for `d / 2 < s`, and
2. the Sobolev order embedding `RealFracSobolevOn E s T →L[ℝ] RealFracSobolevOn E r T`
   (`α = s - r`) for `d / 2 < r < s`,

on any bounded measurable set `T ⊆ E` in a `d`-dimensional (`1 ≤ d`) real inner product space
`E`.

## Main declarations

* `TauCeti.RealFracSobolevOn.exists_kolmogorovNumber_toLpCLM_le`:
  upper `O((n + 1) ^ (-s / d))` bound for `toLpCLM`.
* `TauCeti.RealFracSobolevOn.exists_kolmogorovNumber_embCLM_le`:
  upper `O((n + 1) ^ (-(s - r) / d))` bound for `embCLM`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti

namespace RealFracSobolevOn

section Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Periodic Box Pullback & Upper Kolmogorov Bounds -/

section UpperBounds

/-- Pullback of `χ * f` (supported in `coordEquiv b ⁻¹' boxDomain a b'`) to
`PeriodicBoxSobolev L s`
for `s ≥ 0`. -/
private lemma exists_periodicBox_of_cutoff {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {a b' : Fin d → ℝ} (hab : ∀ j, a j < b' j) {χ : E → ℝ}
    (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_cs : HasCompactSupport χ)
    (hχ_supp : ∀ x, χ x ≠ 0 → coordEquiv b x ∈ PeriodicBox.boxDomain a b')
    {s : ℝ} (hs0 : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : RealFracSobolev E s,
      ∃ v : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b' j - a j) s,
        (∀ k, v.coeff k = PeriodicBox.boxFourierCoeff a b'
          (fun y ↦ ((χ ((coordEquiv b).symm y) *
            f.toLp ((coordEquiv b).symm y) : ℝ) : ℂ)) k) ∧
        ‖v‖ ≤ C * ‖f‖ := by
  set L : Fin d → ℝ := fun j ↦ b' j - a j
  set V : ℝ := PeriodicBox.boxVol L
  have hV : 0 < V := PeriodicBox.boxVol_pos L
  have hχC_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ (χ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ_cd
  have hχC_cs : HasCompactSupport (fun x : E ↦ (χ x : ℂ)) :=
    hχ_cs.comp_left Complex.ofReal_zero
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_tsum_jb_mul_fourier_sample_le b L hχC_cd hχC_cs s
  set C : ℝ := Real.sqrt V⁻¹ * (2 * π) ^ s * C₀ * (2 : ℝ) ^ (s / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  let c : (Fin d → ℤ) → ℂ := fun k ↦ PeriodicBox.boxFourierCoeff a b'
    (fun y ↦ ((χ ((coordEquiv b).symm y) * f.toLp ((coordEquiv b).symm y) : ℝ) : ℂ)) k
  have hmem_le (k : Fin d → ℤ) :
      V * (1 + PeriodicBox.freqSq L k) ^ s * ‖c k‖ ^ 2 ≤
        V⁻¹ * (2 * π) ^ (2 * s) * ((1 + ‖latticeFreq b L k‖ ^ 2) ^ s *
          ‖𝓕 (fun x : E ↦ (χ x : ℂ) * (f.toLp x : ℂ)) (latticeFreq b L k)‖ ^ 2) := by
    have hck := boxFourierCoeff_cutoff_eq b hab hχ_supp f.toLp k
    have hnorm_ck : ‖c k‖ = V⁻¹ *
        ‖𝓕 (fun x : E ↦ (χ x : ℂ) * (f.toLp x : ℂ)) (latticeFreq b L k)‖ := by
      dsimp only [c]
      rw [hck, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hV.le,
        Complex.norm_conj, norm_boxPhase, mul_one]
    have hfq : (1 + PeriodicBox.freqSq L k) ^ s ≤
        (2 * π) ^ (2 * s) * (1 + ‖latticeFreq b L k‖ ^ 2) ^ s := by
      calc (1 + PeriodicBox.freqSq L k) ^ s
          ≤ ((2 * π) ^ 2 * (1 + ‖latticeFreq b L k‖ ^ 2)) ^ s :=
            Real.rpow_le_rpow (by linarith [PeriodicBox.freqSq_nonneg L k])
              (one_add_freqSq_le_mul_latticeFreq b L k) hs0
        _ = ((2 * π) ^ 2) ^ s * (1 + ‖latticeFreq b L k‖ ^ 2) ^ s :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (2 * π) ^ (2 * s) * (1 + ‖latticeFreq b L k‖ ^ 2) ^ s := by
            rw [← Real.rpow_natCast (2 * π) 2, ← Real.rpow_mul (by positivity)]
            ring_nf
    rw [hnorm_ck, mul_pow]
    calc V * (1 + PeriodicBox.freqSq L k) ^ s * (V⁻¹ ^ 2 *
            ‖𝓕 (fun x : E ↦ (χ x : ℂ) * (f.toLp x : ℂ)) (latticeFreq b L k)‖ ^ 2)
        ≤ V * ((2 * π) ^ (2 * s) * (1 + ‖latticeFreq b L k‖ ^ 2) ^ s) * (V⁻¹ ^ 2 *
            ‖𝓕 (fun x : E ↦ (χ x : ℂ) * (f.toLp x : ℂ))
              (latticeFreq b L k)‖ ^ 2) := by
          gcongr
      _ = V⁻¹ * (2 * π) ^ (2 * s) * ((1 + ‖latticeFreq b L k‖ ^ 2) ^ s *
            ‖𝓕 (fun x : E ↦ (χ x : ℂ) * (f.toLp x : ℂ))
              (latticeFreq b L k)‖ ^ 2) := by
          rw [inv_pow]
          field_simp [hV.ne']
  obtain ⟨hsamp, htsum⟩ := hC₀ f
  have hdom : Summable fun k : Fin d → ℤ ↦
      V⁻¹ * (2 * π) ^ (2 * s) * ((1 + ‖latticeFreq b L k‖ ^ 2) ^ s *
        ‖𝓕 (fun x : E ↦ (χ x : ℂ) * (f.toLp x : ℂ)) (latticeFreq b L k)‖ ^ 2) :=
    hsamp.mul_left _
  have hsum_sq : Summable fun k : Fin d → ℤ ↦
      ‖PeriodicBox.normWeight L s k • c k‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hdom
    rw [norm_smul, Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg L s k), mul_pow,
      PeriodicBox.normWeight_sq]
    exact hmem_le k
  have hmem : Memℓp (fun k : Fin d → ℤ ↦ PeriodicBox.normWeight L s k • c k) 2 :=
    (memℓp_gen_iff (p := 2) (by norm_num)).2 (by simpa [Real.rpow_two] using hsum_sq)
  let v : PeriodicBox.PeriodicBoxSobolev L s := ⟨c, hmem⟩
  refine ⟨v, fun _ ↦ rfl, ?_⟩
  have hv_sq : ‖v‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    have htsum_v : ‖v‖ ^ 2 = ∑' k, V * (1 + PeriodicBox.freqSq L k) ^ s * ‖c k‖ ^ 2 :=
      (PeriodicBox.hasSum_norm_sq v).tsum_eq.symm
    have hsum_v : Summable fun k : Fin d → ℤ ↦
        V * (1 + PeriodicBox.freqSq L k) ^ s * ‖c k‖ ^ 2 :=
      (PeriodicBox.hasSum_norm_sq v).summable
    have hbes : ‖f.toBessel‖ ≤ (2 : ℝ) ^ (s / 2) * ‖f‖ := by
      have hle := RealFracSobolev.norm_toBessel_le hs0 f
      calc ‖f.toBessel‖ = (2 : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-s / 2) * ‖f.toBessel‖) := by
            rw [← mul_assoc, show -s / 2 = -(s / 2) by ring, Real.rpow_neg zero_le_two,
              mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ (2 : ℝ) ^ (s / 2) * ‖f‖ := by gcongr
    have hC_sq : C ^ 2 = V⁻¹ * (2 * π) ^ (2 * s) * C₀ ^ 2 * ((2 : ℝ) ^ (s / 2)) ^ 2 := by
      dsimp [C]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast ((2 * π) ^ s) 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring_nf
    calc ‖v‖ ^ 2
        = ∑' k, V * (1 + PeriodicBox.freqSq L k) ^ s * ‖c k‖ ^ 2 := htsum_v
      _ ≤ ∑' k, V⁻¹ * (2 * π) ^ (2 * s) * ((1 + ‖latticeFreq b L k‖ ^ 2) ^ s *
            ‖𝓕 (fun x : E ↦ (χ x : ℂ) * (f.toLp x : ℂ)) (latticeFreq b L k)‖ ^ 2) :=
          Summable.tsum_le_tsum hmem_le hsum_v hdom
      _ = V⁻¹ * (2 * π) ^ (2 * s) * ∑' k, (1 + ‖latticeFreq b L k‖ ^ 2) ^ s *
            ‖𝓕 (fun x : E ↦ (χ x : ℂ) * (f.toLp x : ℂ)) (latticeFreq b L k)‖ ^ 2 :=
          tsum_mul_left
      _ ≤ V⁻¹ * (2 * π) ^ (2 * s) * (C₀ ^ 2 * ‖f.toBessel‖ ^ 2) := by gcongr
      _ ≤ V⁻¹ * (2 * π) ^ (2 * s) *
            (C₀ ^ 2 * ((2 : ℝ) ^ (s / 2) * ‖f‖) ^ 2) := by gcongr
      _ = (C * ‖f‖) ^ 2 := by
          rw [mul_pow (C : ℝ) ‖f‖ 2, hC_sq]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg v) (by positivity) two_ne_zero).1 hv_sq

/-- `toL2` of `inclusion hs0 v` agrees a.e. on `boxDomain a b'` with
`(χ * f) ∘ (coordEquiv b).symm`. -/
private lemma toL2_inclusion_cutoff_ae_eq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {a b' : Fin d → ℝ} (hab : ∀ j, a j < b' j) {χ : E → ℝ}
    (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) {s : ℝ} (hs0 : 0 ≤ s)
    (f : RealFracSobolev E s) (v : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b' j - a j) s)
    (hv : ∀ k, v.coeff k = PeriodicBox.boxFourierCoeff a b'
      (fun y ↦ ((χ ((coordEquiv b).symm y) * f.toLp ((coordEquiv b).symm y) : ℝ) : ℂ)) k) :
    (PeriodicBox.toL2 a b' hab (PeriodicBox.inclusion hs0 v) : (Fin d → ℝ) → ℂ) =ᵐ[
        volume.restrict (PeriodicBox.boxDomain a b')]
      fun y ↦ ((χ ((coordEquiv b).symm y) * f.toLp ((coordEquiv b).symm y) : ℝ) : ℂ) := by
  have : IsFiniteMeasure (volume.restrict (PeriodicBox.boxDomain a b')) :=
    PeriodicBox.isFiniteMeasure_boxDomain hab
  let g : (Fin d → ℝ) → ℂ := fun y ↦
    ((χ ((coordEquiv b).symm y) * f.toLp ((coordEquiv b).symm y) : ℝ) : ℂ)
  have hg_mem : MemLp g 2 (volume.restrict (PeriodicBox.boxDomain a b')) := by
    have hK_bd : ∃ M : ℝ,
        ∀ y ∈ PeriodicBox.boxDomain a b', ‖χ ((coordEquiv b).symm y)‖ ≤ M := by
      have hcomp : IsCompact (Set.univ.pi fun j ↦ Set.Icc (a j) (b' j)) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      obtain ⟨M, hM⟩ := hcomp.bddAbove_image
        (hχ_cd.continuous.comp (continuous_coordEquiv_symm b)).norm.continuousOn
      refine ⟨M, fun y hy ↦ hM ?_⟩
      rw [PeriodicBox.mem_boxDomain] at hy
      exact ⟨y, fun j _ ↦ ⟨(hy j).1.le, (hy j).2.le⟩, rfl⟩
    obtain ⟨M, hM⟩ := hK_bd
    have hf_comp : MemLp (fun y ↦ (f.toLp ((coordEquiv b).symm y) : ℂ)) 2
        (volume.restrict (PeriodicBox.boxDomain a b')) := by
      have h0 : MemLp (fun y ↦ f.toLp ((coordEquiv b).symm y)) 2
          (volume.restrict (PeriodicBox.boxDomain a b')) :=
        ((Lp.memLp f.toLp).comp_measurePreserving
          (measurePreserving_coordEquiv_symm b)).restrict _
      exact h0.of_le_mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable h0.aestronglyMeasurable)
        (.of_forall fun y ↦ by rw [Complex.norm_real, one_mul])
    have hcont_χ : Continuous fun y : Fin d → ℝ ↦ (χ ((coordEquiv b).symm y) : ℂ) :=
      Complex.continuous_ofReal.comp (hχ_cd.continuous.comp (continuous_coordEquiv_symm b))
    refine hf_comp.of_le_mul (c := max M 0)
      (hcont_χ.aestronglyMeasurable.mul hf_comp.aestronglyMeasurable |>.congr
        (.of_forall fun y ↦ by simp [g])) ?_
    filter_upwards [ae_restrict_mem (PeriodicBox.measurableSet_boxDomain a b')] with y hy
    change ‖((χ ((coordEquiv b).symm y) * f.toLp ((coordEquiv b).symm y) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left M 0)) (abs_nonneg _)
  have hL2 : PeriodicBox.toL2 a b' hab (PeriodicBox.inclusion hs0 v) = hg_mem.toLp g := by
    apply (PeriodicBox.toL2 a b' hab).symm.injective
    ext k
    rw [LinearIsometryEquiv.symm_apply_apply, PeriodicBox.inclusion_coeff,
      PeriodicBox.toL2_symm_coeff, hv k, PeriodicBox.boxFourierCoeff_def,
      PeriodicBox.boxFourierCoeff_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with y hy
    rw [hy]
  rw [hL2]
  exact hg_mem.coeFn_toLp

/-- Continuous agreement on `boxDomain a b'` for `s > d / 2`. -/
private lemma eval_periodicBox_cutoff_eq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {a b' : Fin d → ℝ} (hab : ∀ j, a j < b' j) {χ : E → ℝ}
    (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hd : Module.finrank ℝ E = d)
    (f : RealFracSobolev E s) (v : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b' j - a j) s)
    (hv : ∀ k, v.coeff k = PeriodicBox.boxFourierCoeff a b'
      (fun y ↦ ((χ ((coordEquiv b).symm y) * f.toLp ((coordEquiv b).symm y) : ℝ) : ℂ)) k)
    {y : Fin d → ℝ} (hy : y ∈ PeriodicBox.boxDomain a b') :
    PeriodicBox.eval a b' v y =
      ((χ ((coordEquiv b).symm y) *
        RealFracSobolev.toZeroAtInftyCLM (by rw [hd]; exact hs) f
          ((coordEquiv b).symm y) : ℝ) : ℂ) := by
  have hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs
  have hsE : (Module.finrank ℝ E : ℝ) / 2 < s := by rw [hd]; exact hs
  have h1 := PeriodicBox.toL2_inclusion_ae_eq_eval a b' hab hs v
  have h2 := toL2_inclusion_cutoff_ae_eq b hab hχ_cd hs0 f v hv
  have hf_ae : (f.toLp : E → ℝ) =ᵐ[volume] RealFracSobolev.toZeroAtInftyCLM hsE f :=
    RealFracSobolev.toLp_ae_eq_toZeroAtInftyCLM hsE f
  have hf_comp : (fun z ↦ f.toLp ((coordEquiv b).symm z)) =ᵐ[
      volume.restrict (PeriodicBox.boxDomain a b')]
      fun z ↦ RealFracSobolev.toZeroAtInftyCLM hsE f ((coordEquiv b).symm z) :=
    ae_restrict_of_ae
      ((measurePreserving_coordEquiv_symm b).quasiMeasurePreserving.ae_eq_comp hf_ae)
  have hae : PeriodicBox.eval a b' v =ᵐ[volume.restrict (PeriodicBox.boxDomain a b')]
      fun z ↦ ((χ ((coordEquiv b).symm z) *
        RealFracSobolev.toZeroAtInftyCLM hsE f ((coordEquiv b).symm z) : ℝ) : ℂ) := by
    filter_upwards [h1, h2, hf_comp] with z hz1 hz2 hfz
    rw [← hz1, hz2, hfz]
  have hcont_l : Continuous (PeriodicBox.eval a b' v) := PeriodicBox.continuous_eval a b' hs v
  have hcont_r : Continuous fun z ↦ ((χ ((coordEquiv b).symm z) *
      RealFracSobolev.toZeroAtInftyCLM hsE f ((coordEquiv b).symm z) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((hχ_cd.continuous.comp (continuous_coordEquiv_symm b)).mul
        ((RealFracSobolev.toZeroAtInftyCLM hsE f).continuous.comp (continuous_coordEquiv_symm b)))
  have hopen := PeriodicBox.isOpen_boxDomain a b'
  have hne_open : IsOpen {z : Fin d → ℝ | PeriodicBox.eval a b' v z ≠
      ((χ ((coordEquiv b).symm z) *
        RealFracSobolev.toZeroAtInftyCLM hsE f ((coordEquiv b).symm z) : ℝ) : ℂ)} :=
    isOpen_ne_fun hcont_l hcont_r
  have hdiff_null : volume ((PeriodicBox.boxDomain a b') ∩
      {z | PeriodicBox.eval a b' v z ≠ ((χ ((coordEquiv b).symm z) *
        RealFracSobolev.toZeroAtInftyCLM hsE f ((coordEquiv b).symm z) : ℝ) : ℂ)}) = 0 := by
    change (volume.restrict (PeriodicBox.boxDomain a b'))
        {z | ¬ (PeriodicBox.eval a b' v z = ((χ ((coordEquiv b).symm z) *
          RealFracSobolev.toZeroAtInftyCLM hsE f ((coordEquiv b).symm z) : ℝ) : ℂ))} = 0 at hae
    rwa [Measure.restrict_apply hne_open.measurableSet, Set.inter_comm] at hae
  by_contra hne
  have hpos := (hopen.inter hne_open).measure_pos volume ⟨y, hy, hne⟩
  exact hpos.ne' hdiff_null

/-- **Upper Kolmogorov bound for `toLpCLM`**: `d_n(toLpCLM) ≤ C * (n + 1) ^ (-s / d)` for any
bounded measurable `T ⊆ E` and `d / 2 < s` (`1 ≤ d`). -/
theorem exists_kolmogorovNumber_toLpCLM_le {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    {T : Set E} (hT_bd : Bornology.IsBounded T) (hTm : MeasurableSet T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ((toLpCLM (E := E) (s := s) hTm).kolmogorovNumber n : ℝ) ≤
        C * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := by
  have hs_d : (d : ℝ) / 2 < s := by rw [← hd]; exact Fact.out
  have hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs_d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E |>.reindex (finCongr hd)
  obtain ⟨R, hR_pos, hTR⟩ : ∃ R : ℝ, 0 < R ∧ T ⊆ closedBall 0 R := by
    obtain ⟨R₀, hR₀⟩ := hT_bd.subset_closedBall 0
    exact ⟨max R₀ 1, by positivity,
      hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  let a : Fin d → ℝ := fun _ ↦ -(R + 2)
  let b' : Fin d → ℝ := fun _ ↦ R + 2
  let c₀ : Fin d → ℝ := fun _ ↦ -(R + 1)
  let d₀ : Fin d → ℝ := fun _ ↦ R + 1
  have hab : ∀ j, a j < b' j := fun j ↦ by dsimp [a, b']; linarith
  have hca : ∀ j, a j < c₀ j := fun j ↦ by dsimp [a, c₀]; linarith
  have hcd : ∀ j, c₀ j ≤ d₀ j := fun j ↦ by dsimp [c₀, d₀]; linarith
  have hdb : ∀ j, d₀ j < b' j := fun j ↦ by dsimp [d₀, b']; linarith
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_01, hχ_one, hχ_supp⟩ :=
    exists_box_cutoff b a b' c₀ d₀ hca hcd hdb
  have hχ_one_T (x : E) (hx : x ∈ T) : χ x = 1 := by
    refine hχ_one x fun j ↦ ?_
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hTR hx)
    have hcoord_le : |coordEquiv b x j| ≤ R := by
      rw [← abs_of_pos hR_pos, ← sq_le_sq]
      calc (coordEquiv b x j) ^ 2 ≤ ∑ i : Fin d, (coordEquiv b x i) ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        _ = ‖x‖ ^ 2 := (norm_sq_eq_sum_coordEquiv_sq b x).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
    rw [abs_le] at hcoord_le
    dsimp [c₀, d₀]; constructor <;> linarith [hcoord_le.1, hcoord_le.2]
  let L : Fin d → ℝ := fun j ↦ b' j - a j
  obtain ⟨C_pb, hC_pb_pos, h_pb⟩ :=
    exists_periodicBox_of_cutoff b hab hχ_cd hχ_cs hχ_supp hs0
  let C_len : ℝ := (PeriodicBox.maxLen L / π) ^ s
  have hC_len_nn : 0 ≤ C_len := by
    have := PeriodicBox.maxLen_nonneg L; have := Real.pi_pos; positivity
  let C_big : ℝ := (C_len * C_pb + 1) * (10 : ℝ) ^ s
  have hC_big_pos : 0 < C_big := by positivity
  refine ⟨C_big, hC_big_pos, fun n ↦ ?_⟩
  by_cases hn : n < 2 * 3 ^ d
  · have h1 : ((toLpCLM (E := E) (s := s) hTm).kolmogorovNumber n : ℝ) ≤ 1 := by
      have := (toLpCLM (E := E) (s := s) hTm).kolmogorovNumber_le_nnnorm n
      exact_mod_cast (this.trans (by exact_mod_cast norm_toLpCLM_le (E := E) (s := s) hTm))
    have hn_le : (n : ℝ) + 1 ≤ 2 * 3 ^ d := by exact_mod_cast (by omega : n + 1 ≤ 2 * 3 ^ d)
    have hpow : (6 : ℝ) ^ (-s) ≤ ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := by
      have h6_eq : (6 : ℝ) ^ (-s) = ((6 : ℝ) ^ (d : ℝ)) ^ (-s / (d : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1; field_simp [hd_pos.ne']
      rw [h6_eq]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by
        rw [neg_div, neg_nonpos]; positivity)
      rw [Real.rpow_natCast]
      have h2d : (2 : ℝ) ≤ 2 ^ d := by
        exact_mod_cast Nat.le_self_pow (by omega : d ≠ 0) 2
      calc (n : ℝ) + 1 ≤ 2 * 3 ^ d := hn_le
        _ ≤ 2 ^ d * 3 ^ d := by gcongr
        _ = (2 * 3 : ℝ) ^ d := (mul_pow 2 3 d).symm
        _ = (6 : ℝ) ^ d := by norm_num
    have h6d : (1 : ℝ) ≤ (10 : ℝ) ^ s * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := by
      have h610 : (6 : ℝ) ^ s ≤ (10 : ℝ) ^ s :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) hs0
      have h1_eq : (1 : ℝ) = (6 : ℝ) ^ s * (6 : ℝ) ^ (-s) := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (6 : ℝ) ^ s * (6 : ℝ) ^ (-s) := h1_eq
        _ ≤ (10 : ℝ) ^ s * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) :=
            mul_le_mul h610 hpow (by positivity) (by positivity)
    calc ((toLpCLM (E := E) (s := s) hTm).kolmogorovNumber n : ℝ) ≤ 1 := h1
      _ ≤ (10 : ℝ) ^ s * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := h6d
      _ ≤ C_big * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          dsimp [C_big]
          nlinarith [show (0 : ℝ) ≤ C_len * C_pb from by positivity,
            show (0 : ℝ) ≤ (10 : ℝ) ^ s from by positivity]
  · push Not at hn
    let K : ℕ := Nat.floor (((((n : ℝ) / 2) ^ ((d : ℝ)⁻¹)) - 1) / 2)
    have h3_le : (3 : ℝ) ≤ ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) := by
      have hn3 : (3 : ℝ) ^ (d : ℝ) ≤ (n : ℝ) / 2 := by
        rw [Real.rpow_natCast]
        have : (2 : ℝ) * 3 ^ d ≤ n := by exact_mod_cast hn
        linarith
      calc (3 : ℝ) = ((3 : ℝ) ^ (d : ℝ)) ^ ((d : ℝ)⁻¹) := by
            rw [← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]
        _ ≤ ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hn3 (by positivity)
    have hK_ge1 : 1 ≤ K := by
      rw [Nat.one_le_floor_iff]; linarith
    let N : ℕ := 2 * K
    have hN_ge1 : 1 ≤ N := by omega
    have hcard_le : 2 * (PeriodicBox.modeBox d N).card ≤ n := by
      rw [PeriodicBox.card_modeBox, show N / 2 = K by omega]
      have hK_le : (2 * (K : ℝ) + 1) ≤ ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) := by
        have := Nat.floor_le
          (show 0 ≤ (((((n : ℝ) / 2) ^ ((d : ℝ)⁻¹)) - 1) / 2) by linarith)
        linarith
      have hpow_le : (2 * (K : ℝ) + 1) ^ d ≤ (n : ℝ) / 2 := by
        calc (2 * (K : ℝ) + 1) ^ d
            = (2 * (K : ℝ) + 1) ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (((n : ℝ) / 2) ^ ((d : ℝ)⁻¹)) ^ (d : ℝ) :=
              Real.rpow_le_rpow (by positivity) hK_le hd_pos.le
          _ = (n : ℝ) / 2 := by
              rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
      have : (2 * (2 * K + 1) ^ d : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hN_ge_pow : ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) ≤ 10 * (N : ℝ) := by
      have hlt : ((((n : ℝ) / 2) ^ ((d : ℝ)⁻¹)) - 1) / 2 < (K : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h1 : ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) < 2 * (K : ℝ) + 3 := by linarith
      have h2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have hpos_n : (1 : ℝ) ≤ n := by
          have : 1 ≤ 2 * 3 ^ d := by
            have := Nat.one_le_pow d 3 (by norm_num)
            omega
          exact_mod_cast (this.trans hn)
        linarith
      have h3 : ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) ≤
          (4 : ℝ) ^ ((d : ℝ)⁻¹) * ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) := by
        calc ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) ≤ (2 * (n : ℝ)) ^ ((d : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by positivity) h2 (by positivity)
          _ = (4 * ((n : ℝ) / 2)) ^ ((d : ℝ)⁻¹) := by ring_nf
          _ = (4 : ℝ) ^ ((d : ℝ)⁻¹) * ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) :=
              Real.mul_rpow (by norm_num) (by positivity)
      have h4_le : (4 : ℝ) ^ ((d : ℝ)⁻¹) ≤ 4 := by
        refine Real.rpow_le_self_of_one_le (by norm_num) ?_
        exact inv_le_one_of_one_le₀ (by exact_mod_cast hd1)
      have hKN : 2 * (K : ℝ) + 3 ≤ 5 / 2 * (N : ℝ) := by
        have hN_eq : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast rfl
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK_ge1
        linarith
      calc ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹)
          ≤ (4 : ℝ) ^ ((d : ℝ)⁻¹) * ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) := h3
        _ ≤ 4 * (2 * (K : ℝ) + 3) := mul_le_mul h4_le h1.le (by positivity) (by norm_num)
        _ ≤ 10 * (N : ℝ) := by linarith
    have hchar_cd (k : Fin d → ℤ) :
        ContDiff ℝ (⊤ : ℕ∞)
          (fun x : E ↦ PeriodicBox.boxChar a b' k (coordEquiv b x)) := by
      simp_rw [boxChar_coordEquiv_eq b hab k]
      refine contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul ?_))
      exact Complex.ofRealCLM.contDiff.comp (innerSL ℝ (latticeFreq b L k)).contDiff
    have hbasis_re (k : Fin d → ℤ) :
        ContDiff ℝ (⊤ : ℕ∞)
          (fun x : E ↦ χ x * (PeriodicBox.boxChar a b' k (coordEquiv b x)).re) ∧
        HasCompactSupport (fun x : E ↦ χ x * (PeriodicBox.boxChar a b' k (coordEquiv b x)).re) :=
      ⟨hχ_cd.mul (Complex.reCLM.contDiff.comp (hchar_cd k)), hχ_cs.mul_right⟩
    have hbasis_im (k : Fin d → ℤ) :
        ContDiff ℝ (⊤ : ℕ∞)
          (fun x : E ↦ χ x * (PeriodicBox.boxChar a b' k (coordEquiv b x)).im) ∧
        HasCompactSupport (fun x : E ↦ χ x * (PeriodicBox.boxChar a b' k (coordEquiv b x)).im) :=
      ⟨hχ_cd.mul (Complex.imCLM.contDiff.comp (hchar_cd k)), hχ_cs.mul_right⟩
    let gen : (Fin d → ℤ) ⊕ (Fin d → ℤ) → Lp ℝ 2 (volume.restrict T)
      | Sum.inl k => toLpCLM (E := E) (s := s) hTm
          (mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s
            (RealFracSobolev.ofCompactSupport (hbasis_re k).1 (hbasis_re k).2)))
      | Sum.inr k => toLpCLM (E := E) (s := s) hTm
          (mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s
            (RealFracSobolev.ofCompactSupport (hbasis_im k).1 (hbasis_im k).2)))
    let S_idx : Finset ((Fin d → ℤ) ⊕ (Fin d → ℤ)) :=
      (PeriodicBox.modeBox d N).disjSum (PeriodicBox.modeBox d N)
    classical
    let V : Submodule ℝ (Lp ℝ 2 (volume.restrict T)) :=
      Submodule.span ℝ (S_idx.image gen : Set _)
    have hcard_img : (S_idx.image gen).card ≤ n := by
      refine Finset.card_image_le.trans ?_
      dsimp [S_idx]
      rw [Finset.card_disjSum, ← two_mul]
      exact hcard_le
    have hV_rank : Module.rank ℝ V ≤ n :=
      (rank_span_finset_le _).trans (Nat.cast_le.mpr hcard_img)
    have hk_le := (toLpCLM (E := E) (s := s) hTm).kolmogorovNumber_le hV_rank
    have hop_le : ‖V.mkQL ∘L toLpCLM (E := E) (s := s) hTm‖ ≤
        C_big * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      let f : RealFracSobolev E s := (minNormExtCLM T u).toSobolev
      have hf_norm : ‖f‖ = ‖u‖ := norm_minNormExtCLM T u
      obtain ⟨v, hv_coeff, hv_norm⟩ := h_pb f
      let p_re : E → ℝ := fun x ↦
        χ x * (∑ k ∈ PeriodicBox.modeBox d N,
          v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re
      let u_proj : Lp ℝ 2 (volume.restrict T) :=
        ∑ k ∈ PeriodicBox.modeBox d N,
          ((v.coeff k).re • gen (Sum.inl k) - (v.coeff k).im • gen (Sum.inr k))
      have hu_proj_mem : u_proj ∈ V := by
        refine Submodule.sum_mem _ fun k hk ↦ Submodule.sub_mem _ ?_ ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨Sum.inl k,
              Finset.mem_disjSum.2 (Or.inl ⟨k, hk, rfl⟩), rfl⟩)))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨Sum.inr k,
              Finset.mem_disjSum.2 (Or.inr ⟨k, hk, rfl⟩), rfl⟩)))
      have hu_proj_ae : (u_proj : E → ℝ) =ᵐ[volume.restrict T] p_re := by
        have hstep (F : Finset (Fin d → ℤ)) :
            ((∑ k ∈ F,
              ((v.coeff k).re • gen (Sum.inl k) - (v.coeff k).im • gen (Sum.inr k)) :
                Lp ℝ 2 (volume.restrict T)) : E → ℝ) =ᵐ[volume.restrict T]
              fun x ↦ χ x *
                (∑ k ∈ F, v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re := by
          classical
          induction F using Finset.induction_on with
          | empty =>
              filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict T)] with x hx
              rw [Finset.sum_empty, hx]; simp
          | insert k s' hk ih =>
              rw [Finset.sum_insert hk]
              have hre_k : (gen (Sum.inl k) : E → ℝ) =ᵐ[volume.restrict T]
                  fun x ↦ χ x * (PeriodicBox.boxChar a b' k (coordEquiv b x)).re := by
                have hmk := toLpCLM_mk_ae hTm
                  (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s
                    (RealFracSobolev.ofCompactSupport (hbasis_re k).1 (hbasis_re k).2))
                filter_upwards [hmk,
                  ae_restrict_of_ae (RealFracSobolev.ofCompactSupport_toLp_ae
                    (hbasis_re k).1 (hbasis_re k).2)] with x h1 h2
                rw [RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ] at h1
                exact h1.trans h2
              have him_k : (gen (Sum.inr k) : E → ℝ) =ᵐ[volume.restrict T]
                  fun x ↦ χ x * (PeriodicBox.boxChar a b' k (coordEquiv b x)).im := by
                have hmk := toLpCLM_mk_ae hTm
                  (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s
                    (RealFracSobolev.ofCompactSupport (hbasis_im k).1 (hbasis_im k).2))
                filter_upwards [hmk,
                  ae_restrict_of_ae (RealFracSobolev.ofCompactSupport_toLp_ae
                    (hbasis_im k).1 (hbasis_im k).2)] with x h1 h2
                rw [RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ] at h1
                exact h1.trans h2
              filter_upwards [Lp.coeFn_add ((v.coeff k).re • gen (Sum.inl k) -
                  (v.coeff k).im • gen (Sum.inr k)) _,
                Lp.coeFn_sub ((v.coeff k).re • gen (Sum.inl k))
                  ((v.coeff k).im • gen (Sum.inr k)),
                Lp.coeFn_smul (v.coeff k).re (gen (Sum.inl k)),
                Lp.coeFn_smul (v.coeff k).im (gen (Sum.inr k)),
                hre_k, him_k, ih] with x hadd hsub hsm1 hsm2 hre_x him_x hs_x
              rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hsm1, hsm2,
                Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hre_x, him_x, hs_x]
              rw [Finset.sum_insert hk, Complex.add_re, Complex.mul_re]
              ring
        exact hstep (PeriodicBox.modeBox d N)
      have hdiff_le : ‖toLpCLM (E := E) (s := s) hTm u - u_proj‖ ≤
          ‖PeriodicBox.inclusion hs0 (v - PeriodicBox.proj L s N v)‖ := by
        have hcomp_err : ‖toLpCLM (E := E) (s := s) hTm u - u_proj‖ ^ 2 ≤
            ‖PeriodicBox.inclusion hs0 (v - PeriodicBox.proj L s N v)‖ ^ 2 := by
          let g₂ : (Fin d → ℝ) → ℂ := fun y ↦
            (PeriodicBox.toL2 a b' hab (PeriodicBox.inclusion hs0 (v - PeriodicBox.proj L s N v)) y)
          have hu_ae : (toLpCLM (E := E) (s := s) hTm u : E → ℝ) =ᵐ[volume.restrict T]
              fun x ↦ f.toLp x := by
            have heq : u = mkCLM T (minNormExtCLM T u) := (mkCLM_minNormExtCLM T u).symm
            conv_lhs => rw [heq]
            exact toLpCLM_mk_ae hTm (minNormExtCLM T u)
          have hT_dom : ∀ x ∈ T, coordEquiv b x ∈ PeriodicBox.boxDomain a b' := by
            intro x hx
            rw [PeriodicBox.mem_boxDomain]
            have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hTR hx)
            intro j
            have hcoord_le : |coordEquiv b x j| ≤ R := by
              rw [← abs_of_pos hR_pos, ← sq_le_sq]
              calc (coordEquiv b x j) ^ 2 ≤ ∑ i : Fin d, (coordEquiv b x i) ^ 2 :=
                    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
                _ = ‖x‖ ^ 2 := (norm_sq_eq_sum_coordEquiv_sq b x).symm
                _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
            rw [abs_le] at hcoord_le
            dsimp [a, b']; constructor <;> linarith [hcoord_le.1, hcoord_le.2]
          have hg₂_ae : g₂ =ᵐ[volume.restrict (PeriodicBox.boxDomain a b')]
              fun y ↦
                ((χ ((coordEquiv b).symm y) * f.toLp ((coordEquiv b).symm y) : ℝ) : ℂ) -
                ∑ k ∈ PeriodicBox.modeBox d N, v.coeff k * PeriodicBox.boxChar a b' k y := by
            have hsub_ae : (PeriodicBox.toL2 a b' hab
                (PeriodicBox.inclusion hs0 (v - PeriodicBox.proj L s N v)) :
                  (Fin d → ℝ) → ℂ) =ᵐ[
                volume.restrict (PeriodicBox.boxDomain a b')]
                fun y ↦ PeriodicBox.toL2 a b' hab (PeriodicBox.inclusion hs0 v) y -
                  PeriodicBox.toL2 a b' hab
                    (PeriodicBox.proj L 0 N (PeriodicBox.inclusion hs0 v)) y := by
              rw [map_sub, map_sub, PeriodicBox.proj_comm_inclusion L hs0 N v]
              exact Lp.coeFn_sub _ _
            filter_upwards [hsub_ae, toL2_inclusion_cutoff_ae_eq b hab hχ_cd hs0 f v hv_coeff,
              PeriodicBox.toL2_proj_ae_eq_sum a b' hab N
                (PeriodicBox.inclusion hs0 v)] with y h1 h2 h3
            simp only [g₂, h1, h2]
            rw [h3]
            simp only [PeriodicBox.inclusion_coeff]
          have hnorm_T : ‖toLpCLM (E := E) (s := s) hTm u - u_proj‖ ^ 2 =
              ∫ x in T, (toLpCLM (E := E) (s := s) hTm u x - u_proj x) ^ 2 := by
            have hre := L2.inner_def (𝕜 := ℝ) (toLpCLM (E := E) (s := s) hTm u - u_proj)
              (toLpCLM (E := E) (s := s) hTm u - u_proj)
            rw [real_inner_self_eq_norm_sq] at hre
            rw [hre]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (toLpCLM (E := E) (s := s) hTm u) u_proj] with x hx
            rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, ← sq]
          have hnorm_B : ‖PeriodicBox.inclusion hs0 (v - PeriodicBox.proj L s N v)‖ ^ 2 =
              ∫ y in PeriodicBox.boxDomain a b', ‖g₂ y‖ ^ 2 := by
            rw [← PeriodicBox.norm_toL2 a b' hab]
            have hre := congrArg Complex.re
              (L2.inner_def (PeriodicBox.toL2 a b' hab
                  (PeriodicBox.inclusion hs0 (v - PeriodicBox.proj L s N v)))
                (PeriodicBox.toL2 a b' hab
                  (PeriodicBox.inclusion hs0 (v - PeriodicBox.proj L s N v))))
            rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, RCLike.re_eq_complex_re] at hre
            rw [hre, ← Complex.reCLM_apply,
              ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            simp [g₂, ← Complex.ofReal_pow]
          let e : E ≃ₜ (Fin d → ℝ) :=
            { toEquiv := (coordEquiv b).toEquiv
              continuous_toFun := continuous_coordEquiv b
              continuous_invFun := continuous_coordEquiv_symm b }
          let h_sub : E → ℝ := fun x ↦ ‖g₂ (coordEquiv b x)‖ ^ 2
          have hmp := (measurePreserving_coordEquiv b).restrict_preimage_emb
            e.toMeasurableEquiv.measurableEmbedding (PeriodicBox.boxDomain a b')
          have hh_int : Integrable h_sub
              (volume.restrict (coordEquiv b ⁻¹' PeriodicBox.boxDomain a b')) := by
            have hg₂_int : Integrable (fun y ↦ ‖g₂ y‖ ^ 2)
                (volume.restrict (PeriodicBox.boxDomain a b')) :=
              (Lp.memLp _).integrable_norm_pow two_ne_zero
            exact (hmp.integrable_comp_of_integrable hg₂_int).congr (.of_forall fun _ ↦ rfl)
          have hT_sub_B : T ⊆ coordEquiv b ⁻¹' PeriodicBox.boxDomain a b' :=
            fun x hx ↦ hT_dom x hx
          have hle_on_T : (fun x : E ↦ (toLpCLM (E := E) (s := s) hTm u x - u_proj x) ^ 2) ≤ᵐ[
              volume.restrict T] h_sub := by
            have hg₂_pre : (fun x : E ↦ g₂ (coordEquiv b x)) =ᵐ[
                volume.restrict (coordEquiv b ⁻¹' PeriodicBox.boxDomain a b')]
                fun x ↦ ((χ x * f.toLp x : ℝ) : ℂ) -
                  ∑ k ∈ PeriodicBox.modeBox d N,
                    v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x) := by
              have hq := hmp.quasiMeasurePreserving.ae_eq_comp hg₂_ae
              refine hq.mono fun x hx ↦ ?_
              simpa [e, (coordEquiv b).symm_apply_apply] using hx
            have hg₂_T : (fun x : E ↦ g₂ (coordEquiv b x)) =ᵐ[volume.restrict T]
                fun x ↦ ((χ x * f.toLp x : ℝ) : ℂ) -
                  ∑ k ∈ PeriodicBox.modeBox d N,
                    v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x) :=
              ae_restrict_of_ae_restrict_of_subset hT_sub_B hg₂_pre
            filter_upwards [hu_ae, hu_proj_ae, hg₂_T, ae_restrict_mem hTm] with x h2 h3 h4 hxT
            rw [h2, h3]
            dsimp only [p_re, h_sub]
            rw [h4, hχ_one_T x hxT, one_mul, one_mul]
            let z : ℂ := ((f.toLp x : ℝ) : ℂ) -
              ∑ k ∈ PeriodicBox.modeBox d N,
                v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x)
            have hz_re : z.re = f.toLp x - (∑ k ∈ PeriodicBox.modeBox d N,
                v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re := by
              simp [z]
            rw [← hz_re]
            exact (pow_le_pow_left₀ (abs_nonneg z.re) (Complex.abs_re_le_norm z) 2).trans_eq'
              (sq_abs z.re)
          have hint_T : Integrable (fun x : E ↦
              (toLpCLM (E := E) (s := s) hTm u x - u_proj x) ^ 2) (volume.restrict T) := by
            refine (Lp.memLp (toLpCLM (E := E) (s := s) hTm u - u_proj)).integrable_norm_pow
              two_ne_zero |>.congr ?_
            filter_upwards [Lp.coeFn_sub (toLpCLM (E := E) (s := s) hTm u) u_proj] with x hx
            rw [hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
          have hB_eq : (∫ x in coordEquiv b ⁻¹' PeriodicBox.boxDomain a b', h_sub x) =
              ∫ y in PeriodicBox.boxDomain a b', ‖g₂ y‖ ^ 2 :=
            hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding (fun y ↦ ‖g₂ y‖ ^ 2)
          calc ‖toLpCLM (E := E) (s := s) hTm u - u_proj‖ ^ 2
              = ∫ x in T, (toLpCLM (E := E) (s := s) hTm u x - u_proj x) ^ 2 := hnorm_T
            _ ≤ ∫ x in T, h_sub x :=
                integral_mono_ae hint_T
                  (hh_int.mono_measure (Measure.restrict_mono hT_sub_B le_rfl)) hle_on_T
            _ ≤ ∫ x in coordEquiv b ⁻¹' PeriodicBox.boxDomain a b', h_sub x :=
                setIntegral_mono_set hh_int (.of_forall fun x ↦ sq_nonneg _)
                  (Filter.Eventually.of_forall hT_sub_B)
            _ = ∫ y in PeriodicBox.boxDomain a b', ‖g₂ y‖ ^ 2 := hB_eq
            _ = ‖PeriodicBox.inclusion hs0 (v - PeriodicBox.proj L s N v)‖ ^ 2 := hnorm_B.symm
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hcomp_err
      have hmkQ : ‖(V.mkQL ∘L toLpCLM (E := E) (s := s) hTm) u‖ ≤
          ‖toLpCLM (E := E) (s := s) hTm u - u_proj‖ := by
        rw [ContinuousLinearMap.comp_apply, V.mkQL_apply]
        have heq : (Submodule.Quotient.mk (toLpCLM (E := E) (s := s) hTm u) :
              (Lp ℝ 2 (volume.restrict T)) ⧸ V) =
            Submodule.Quotient.mk (toLpCLM (E := E) (s := s) hTm u - u_proj) := by
          rw [Submodule.Quotient.eq]
          have hsub : toLpCLM (E := E) (s := s) hTm u -
              (toLpCLM (E := E) (s := s) hTm u - u_proj) = u_proj := by abel
          rw [hsub]
          exact hu_proj_mem
        change ‖(Submodule.Quotient.mk (toLpCLM (E := E) (s := s) hTm u) :
            (Lp ℝ 2 (volume.restrict T)) ⧸ V)‖ ≤ _
        rw [heq]
        change ‖V.mkQL (toLpCLM (E := E) (s := s) hTm u - u_proj)‖ ≤ _
        exact (V.mkQL.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (Submodule.norm_mkQL_le V))
      have hproj_err := PeriodicBox.norm_inclusion_sub_proj_le hs0 hN_ge1 v
      have hN_pow : (N : ℝ) ^ (-s) ≤ (10 : ℝ) ^ s * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := by
        have hposN : (0 : ℝ) < N := by exact_mod_cast hN_ge1
        calc (N : ℝ) ^ (-s)
            = ((N : ℝ)⁻¹) ^ s := by rw [Real.rpow_neg hposN.le, Real.inv_rpow hposN.le]
          _ ≤ (10 * (((n : ℝ) + 1) ^ ((d : ℝ)⁻¹))⁻¹) ^ s := by
              refine Real.rpow_le_rpow (by positivity) ?_ hs0
              rw [← div_eq_mul_inv, inv_le_comm₀ hposN (by positivity), inv_div]
              calc ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) / 10 ≤ (10 * (N : ℝ)) / 10 := by gcongr
                _ = N := by ring
          _ = (10 : ℝ) ^ s * ((((n : ℝ) + 1) ^ ((d : ℝ)⁻¹))⁻¹) ^ s :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (10 : ℝ) ^ s * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := by
              congr 1
              rw [← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
              congr 1; ring
      calc ‖(V.mkQL ∘L toLpCLM (E := E) (s := s) hTm) u‖
          ≤ ‖toLpCLM (E := E) (s := s) hTm u - u_proj‖ := hmkQ
        _ ≤ ‖PeriodicBox.inclusion hs0 (v - PeriodicBox.proj L s N v)‖ := hdiff_le
        _ ≤ C_len * (N : ℝ) ^ (-s) * ‖v‖ := by
            simpa only [C_len, sub_zero] using hproj_err
        _ ≤ C_len * (N : ℝ) ^ (-s) * (C_pb * ‖f‖) := by gcongr
        _ = C_len * C_pb * (N : ℝ) ^ (-s) * ‖u‖ := by rw [hf_norm]; ring
        _ ≤ C_len * C_pb * ((10 : ℝ) ^ s * ((n : ℝ) + 1) ^ (-s / (d : ℝ))) * ‖u‖ := by
            gcongr
        _ = C_len * C_pb * (10 : ℝ) ^ s * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) * ‖u‖ := by ring
        _ ≤ C_big * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) * ‖u‖ := by
            have hcoeff : C_len * C_pb * (10 : ℝ) ^ s ≤ C_big := by
              dsimp [C_big]
              nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ s from by positivity]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff
              (Real.rpow_nonneg (by positivity) _)) (norm_nonneg _)
    have hk_real : ((toLpCLM (E := E) (s := s) hTm).kolmogorovNumber n : ℝ) ≤
        ‖V.mkQL ∘L toLpCLM (E := E) (s := s) hTm‖ := by exact_mod_cast hk_le
    exact hk_real.trans hop_le

/-- **Upper Kolmogorov bound for `embCLM`**: `d_n(embCLM) ≤ C * (n + 1) ^ (-(s - r) / d)` for any
bounded set `T ⊆ E` and `d / 2 < r < s` (`1 ≤ d`). -/
theorem exists_kolmogorovNumber_embCLM_le {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {r s : ℝ}
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)] [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (hrs : r < s) {T : Set E} (hT_bd : Bornology.IsBounded T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ((embCLM (E := E) (r := r) (s := s) T hrs.le).kolmogorovNumber n : ℝ) ≤
        C * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) := by
  have hr_d : (d : ℝ) / 2 < r := by rw [← hd]; exact Fact.out
  have hs_d : (d : ℝ) / 2 < s := by rw [← hd]; exact Fact.out
  have hr0 : 0 ≤ r := PeriodicBox.nonneg_of_div_two_lt hr_d
  have hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs_d
  have hsr0 : 0 ≤ s - r := sub_nonneg.mpr hrs.le
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E |>.reindex (finCongr hd)
  obtain ⟨R, hR_pos, hTR⟩ : ∃ R : ℝ, 0 < R ∧ T ⊆ closedBall 0 R := by
    obtain ⟨R₀, hR₀⟩ := hT_bd.subset_closedBall 0
    exact ⟨max R₀ 1, by positivity,
      hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  let a : Fin d → ℝ := fun _ ↦ -(R + 2)
  let b' : Fin d → ℝ := fun _ ↦ R + 2
  let c₀ : Fin d → ℝ := fun _ ↦ -(R + 1)
  let d₀ : Fin d → ℝ := fun _ ↦ R + 1
  have hab : ∀ j, a j < b' j := fun j ↦ by dsimp [a, b']; linarith
  have hca : ∀ j, a j < c₀ j := fun j ↦ by dsimp [a, c₀]; linarith
  have hcd : ∀ j, c₀ j ≤ d₀ j := fun j ↦ by dsimp [c₀, d₀]; linarith
  have hdb : ∀ j, d₀ j < b' j := fun j ↦ by dsimp [d₀, b']; linarith
  obtain ⟨χ, hχ_cd, hχ_cs, _, hχ_one, hχ_supp⟩ :=
    exists_box_cutoff b a b' c₀ d₀ hca hcd hdb
  have hχ_one_T (x : E) (hx : x ∈ T) : χ x = 1 := by
    refine hχ_one x fun j ↦ ?_
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hTR hx)
    have hcoord_le : |coordEquiv b x j| ≤ R := by
      rw [← abs_of_pos hR_pos, ← sq_le_sq]
      calc (coordEquiv b x j) ^ 2 ≤ ∑ i : Fin d, (coordEquiv b x i) ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        _ = ‖x‖ ^ 2 := (norm_sq_eq_sum_coordEquiv_sq b x).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
    rw [abs_le] at hcoord_le
    dsimp [c₀, d₀]; constructor <;> linarith [hcoord_le.1, hcoord_le.2]
  have hT_dom : ∀ x ∈ T, coordEquiv b x ∈ PeriodicBox.boxDomain a b' := by
    intro x hx
    rw [PeriodicBox.mem_boxDomain]
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hTR hx)
    intro j
    have hcoord_le : |coordEquiv b x j| ≤ R := by
      rw [← abs_of_pos hR_pos, ← sq_le_sq]
      calc (coordEquiv b x j) ^ 2 ≤ ∑ i : Fin d, (coordEquiv b x i) ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        _ = ‖x‖ ^ 2 := (norm_sq_eq_sum_coordEquiv_sq b x).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
    rw [abs_le] at hcoord_le
    dsimp [a, b']; constructor <;> linarith [hcoord_le.1, hcoord_le.2]
  let L : Fin d → ℝ := fun j ↦ b' j - a j
  have hV_pos : 0 < PeriodicBox.boxVol L := PeriodicBox.boxVol_pos L
  obtain ⟨C_pb, hC_pb_pos, h_pb⟩ :=
    exists_periodicBox_of_cutoff b hab hχ_cd hχ_cs hχ_supp hs0
  obtain ⟨C_tr, hC_tr_pos, h_tr⟩ := exists_norm_cutoff_trig_poly_le b hab hχ_cd hχ_cs hr0
  let C_len : ℝ := (PeriodicBox.maxLen L / π) ^ (s - r)
  have hC_len_nn : 0 ≤ C_len := by
    have := PeriodicBox.maxLen_nonneg L; have := Real.pi_pos; positivity
  let C_emb : ℝ := ‖embCLM (E := E) (r := r) (s := s) T hrs.le‖
  let C_big : ℝ :=
    (C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ * C_len * C_pb + C_emb + 1) * (10 : ℝ) ^ (s - r)
  have hC_big_pos : 0 < C_big := by
    have : 0 ≤ C_emb := norm_nonneg _
    positivity
  refine ⟨C_big, hC_big_pos, fun n ↦ ?_⟩
  by_cases hn : n < 2 * 3 ^ d
  · have h1 :
        ((embCLM (E := E) (r := r) (s := s) T hrs.le).kolmogorovNumber n : ℝ) ≤
          C_emb := by
      exact_mod_cast (embCLM (E := E) (r := r) (s := s) T hrs.le).kolmogorovNumber_le_nnnorm n
    have hn_le : (n : ℝ) + 1 ≤ 2 * 3 ^ d := by exact_mod_cast (by omega : n + 1 ≤ 2 * 3 ^ d)
    have hpow : (6 : ℝ) ^ (-(s - r)) ≤ ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) := by
      have h6_eq : (6 : ℝ) ^ (-(s - r)) = ((6 : ℝ) ^ (d : ℝ)) ^ (-(s - r) / (d : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1; field_simp [hd_pos.ne']
      rw [h6_eq]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by
        rw [neg_div, neg_nonpos]; positivity)
      rw [Real.rpow_natCast]
      have h2d : (2 : ℝ) ≤ 2 ^ d := by
        exact_mod_cast Nat.le_self_pow (by omega : d ≠ 0) 2
      calc (n : ℝ) + 1 ≤ 2 * 3 ^ d := hn_le
        _ ≤ 2 ^ d * 3 ^ d := by gcongr
        _ = (2 * 3 : ℝ) ^ d := (mul_pow 2 3 d).symm
        _ = (6 : ℝ) ^ d := by norm_num
    have h6d : (1 : ℝ) ≤ (10 : ℝ) ^ (s - r) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) := by
      have h610 : (6 : ℝ) ^ (s - r) ≤ (10 : ℝ) ^ (s - r) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) hsr0
      have h1_eq : (1 : ℝ) = (6 : ℝ) ^ (s - r) * (6 : ℝ) ^ (-(s - r)) := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (6 : ℝ) ^ (s - r) * (6 : ℝ) ^ (-(s - r)) := h1_eq
        _ ≤ (10 : ℝ) ^ (s - r) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) :=
            mul_le_mul h610 hpow (by positivity) (by positivity)
    calc ((embCLM (E := E) (r := r) (s := s) T hrs.le).kolmogorovNumber n : ℝ) ≤ C_emb := h1
      _ = C_emb * 1 := (mul_one _).symm
      _ ≤ C_emb * ((10 : ℝ) ^ (s - r) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left h6d (norm_nonneg _)
      _ ≤ C_big * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) := by
          have heq : C_emb * ((10 : ℝ) ^ (s - r) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ))) =
              (C_emb * (10 : ℝ) ^ (s - r)) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) := by ring
          rw [heq]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          dsimp [C_big]
          have : 0 ≤ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ * C_len * C_pb := by positivity
          nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ (s - r) from by positivity]
  · push Not at hn
    let K : ℕ := Nat.floor (((((n : ℝ) / 2) ^ ((d : ℝ)⁻¹)) - 1) / 2)
    have h3_le : (3 : ℝ) ≤ ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) := by
      have hn3 : (3 : ℝ) ^ (d : ℝ) ≤ (n : ℝ) / 2 := by
        rw [Real.rpow_natCast]
        have : (2 : ℝ) * 3 ^ d ≤ n := by exact_mod_cast hn
        linarith
      calc (3 : ℝ) = ((3 : ℝ) ^ (d : ℝ)) ^ ((d : ℝ)⁻¹) := by
            rw [← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]
        _ ≤ ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hn3 (by positivity)
    have hK_ge1 : 1 ≤ K := by
      rw [Nat.one_le_floor_iff]; linarith
    let N : ℕ := 2 * K
    have hN_ge1 : 1 ≤ N := by omega
    have hcard_le : 2 * (PeriodicBox.modeBox d N).card ≤ n := by
      rw [PeriodicBox.card_modeBox, show N / 2 = K by omega]
      have hK_le : (2 * (K : ℝ) + 1) ≤ ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) := by
        have := Nat.floor_le
          (show 0 ≤ (((((n : ℝ) / 2) ^ ((d : ℝ)⁻¹)) - 1) / 2) by linarith)
        linarith
      have hpow_le : (2 * (K : ℝ) + 1) ^ d ≤ (n : ℝ) / 2 := by
        calc (2 * (K : ℝ) + 1) ^ d
            = (2 * (K : ℝ) + 1) ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (((n : ℝ) / 2) ^ ((d : ℝ)⁻¹)) ^ (d : ℝ) :=
              Real.rpow_le_rpow (by positivity) hK_le hd_pos.le
          _ = (n : ℝ) / 2 := by
              rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
      have : (2 * (2 * K + 1) ^ d : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hN_ge_pow : ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) ≤ 10 * (N : ℝ) := by
      have hlt : ((((n : ℝ) / 2) ^ ((d : ℝ)⁻¹)) - 1) / 2 < (K : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h1 : ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) < 2 * (K : ℝ) + 3 := by linarith
      have h2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have hpos_n : (1 : ℝ) ≤ n := by
          have : 1 ≤ 2 * 3 ^ d := by
            have := Nat.one_le_pow d 3 (by norm_num)
            omega
          exact_mod_cast (this.trans hn)
        linarith
      have h3 : ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) ≤
          (4 : ℝ) ^ ((d : ℝ)⁻¹) * ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) := by
        calc ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) ≤ (2 * (n : ℝ)) ^ ((d : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by positivity) h2 (by positivity)
          _ = (4 * ((n : ℝ) / 2)) ^ ((d : ℝ)⁻¹) := by ring_nf
          _ = (4 : ℝ) ^ ((d : ℝ)⁻¹) * ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) :=
              Real.mul_rpow (by norm_num) (by positivity)
      have h4_le : (4 : ℝ) ^ ((d : ℝ)⁻¹) ≤ 4 := by
        refine Real.rpow_le_self_of_one_le (by norm_num) ?_
        exact inv_le_one_of_one_le₀ (by exact_mod_cast hd1)
      calc ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹)
          ≤ (4 : ℝ) ^ ((d : ℝ)⁻¹) * ((n : ℝ) / 2) ^ ((d : ℝ)⁻¹) := h3
        _ ≤ 4 * (2 * (K : ℝ) + 3) := mul_le_mul h4_le h1.le (by positivity) (by norm_num)
        _ ≤ 10 * (N : ℝ) := by
            have hN_eq : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast rfl
            have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK_ge1
            linarith
    have hchar_cd (k : Fin d → ℤ) :
        ContDiff ℝ (⊤ : ℕ∞)
          (fun x : E ↦ PeriodicBox.boxChar a b' k (coordEquiv b x)) := by
      simp_rw [boxChar_coordEquiv_eq b hab k]
      refine contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul ?_))
      exact Complex.ofRealCLM.contDiff.comp (innerSL ℝ (latticeFreq b L k)).contDiff
    have hbasis_re (k : Fin d → ℤ) :
        ContDiff ℝ (⊤ : ℕ∞)
          (fun x : E ↦ χ x * (PeriodicBox.boxChar a b' k (coordEquiv b x)).re) ∧
        HasCompactSupport (fun x : E ↦ χ x * (PeriodicBox.boxChar a b' k (coordEquiv b x)).re) :=
      ⟨hχ_cd.mul (Complex.reCLM.contDiff.comp (hchar_cd k)), hχ_cs.mul_right⟩
    have hbasis_im (k : Fin d → ℤ) :
        ContDiff ℝ (⊤ : ℕ∞)
          (fun x : E ↦ χ x * (PeriodicBox.boxChar a b' k (coordEquiv b x)).im) ∧
        HasCompactSupport (fun x : E ↦ χ x * (PeriodicBox.boxChar a b' k (coordEquiv b x)).im) :=
      ⟨hχ_cd.mul (Complex.imCLM.contDiff.comp (hchar_cd k)), hχ_cs.mul_right⟩
    let gen : (Fin d → ℤ) ⊕ (Fin d → ℤ) → RealFracSobolevOn E r T
      | Sum.inl k => mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E r
          (RealFracSobolev.ofCompactSupport (hbasis_re k).1 (hbasis_re k).2))
      | Sum.inr k => mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E r
          (RealFracSobolev.ofCompactSupport (hbasis_im k).1 (hbasis_im k).2))
    let S_idx : Finset ((Fin d → ℤ) ⊕ (Fin d → ℤ)) :=
      (PeriodicBox.modeBox d N).disjSum (PeriodicBox.modeBox d N)
    classical
    let V : Submodule ℝ (RealFracSobolevOn E r T) := Submodule.span ℝ (S_idx.image gen : Set _)
    have hcard_img : (S_idx.image gen).card ≤ n := by
      refine Finset.card_image_le.trans ?_
      dsimp [S_idx]
      rw [Finset.card_disjSum, ← two_mul]
      exact hcard_le
    have hV_rank : Module.rank ℝ V ≤ n :=
      (rank_span_finset_le _).trans (Nat.cast_le.mpr hcard_img)
    have hk_le := (embCLM (E := E) (r := r) (s := s) T hrs.le).kolmogorovNumber_le hV_rank
    have hop_le : ‖V.mkQL ∘L embCLM (E := E) (r := r) (s := s) T hrs.le‖ ≤
        C_big * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      let f : RealFracSobolev E s := (minNormExtCLM T u).toSobolev
      have hf_norm : ‖f‖ = ‖u‖ := norm_minNormExtCLM T u
      obtain ⟨v, hv_coeff, hv_norm⟩ := h_pb f
      let u_proj : RealFracSobolevOn E r T :=
        ∑ k ∈ PeriodicBox.modeBox d N,
          ((v.coeff k).re • gen (Sum.inl k) - (v.coeff k).im • gen (Sum.inr k))
      have hu_proj_mem : u_proj ∈ V := by
        refine Submodule.sum_mem _ fun k hk ↦ Submodule.sub_mem _ ?_ ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨Sum.inl k,
              Finset.mem_disjSum.2 (Or.inl ⟨k, hk, rfl⟩), rfl⟩)))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨Sum.inr k,
              Finset.mem_disjSum.2 (Or.inr ⟨k, hk, rfl⟩), rfl⟩)))
      have hu_proj_val (x : T) : u_proj x =
          χ x.1 * (∑ k ∈ PeriodicBox.modeBox d N,
            v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x.1)).re := by
        have hstep (F : Finset (Fin d → ℤ)) :
            (∑ k ∈ F,
              ((v.coeff k).re • gen (Sum.inl k) - (v.coeff k).im • gen (Sum.inr k)) :
                RealFracSobolevOn E r T) x =
              χ x.1 * (∑ k ∈ F,
                v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x.1)).re := by
          classical
          induction F using Finset.induction_on with
          | empty => simp
          | insert k s' hk ih =>
              rw [Finset.sum_insert hk, RKHS.coe_add, Pi.add_apply, RKHS.coe_sub, Pi.sub_apply,
                RKHS.coe_smul, RKHS.coe_smul, Pi.smul_apply, Pi.smul_apply,
                smul_eq_mul, smul_eq_mul]
              have hre_k : gen (Sum.inl k) x =
                  χ x.1 * (PeriodicBox.boxChar a b' k (coordEquiv b x.1)).re := by
                simp only [gen, mkCLM_apply, RealFracSobolevRKHS.coe_apply,
                  RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
                  RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
              have him_k : gen (Sum.inr k) x =
                  χ x.1 * (PeriodicBox.boxChar a b' k (coordEquiv b x.1)).im := by
                simp only [gen, mkCLM_apply, RealFracSobolevRKHS.coe_apply,
                  RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
                  RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
              rw [hre_k, him_k, ih, Finset.sum_insert hk, Complex.add_re, Complex.mul_re]
              ring
        exact hstep (PeriodicBox.modeBox d N)
      let tail (M : ℕ) : RealFracSobolev E r :=
        let F : Finset (Fin d → ℤ) := PeriodicBox.modeBox d M \ PeriodicBox.modeBox d N
        let g : E → ℝ := fun x ↦
          χ x * (∑ k ∈ F, v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re
        have hg_cd := (h_tr F v.coeff).choose
        have hg_cs := (h_tr F v.coeff).choose_spec.choose
        RealFracSobolev.ofCompactSupport (s := r) hg_cd hg_cs
      have htail_bound (M₁ M₂ : ℕ) (hM₁ : N ≤ M₁) (hM₂ : M₁ ≤ M₂) :
          ‖tail M₂ - tail M₁‖ ≤ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
            ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M₁ v)‖ := by
        let F₁ := PeriodicBox.modeBox d M₁ \ PeriodicBox.modeBox d N
        let F₂ := PeriodicBox.modeBox d M₂ \ PeriodicBox.modeBox d N
        let Fdiff := PeriodicBox.modeBox d M₂ \ PeriodicBox.modeBox d M₁
        have hF_sub : F₁ ⊆ F₂ :=
          Finset.sdiff_subset_sdiff (PeriodicBox.modeBox_mono hM₂) Subset.rfl
        have hF_sdiff : F₂ \ F₁ = Fdiff := by
          ext k
          simp only [F₂, F₁, Fdiff, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hk₂, hkN⟩, hnot⟩
            refine ⟨hk₂, fun hk₁ ↦ hnot ⟨hk₁, hkN⟩⟩
          · rintro ⟨hk₂, hk₁⟩
            refine ⟨⟨hk₂, fun hkN ↦ hk₁ (PeriodicBox.modeBox_mono hM₁ hkN)⟩,
              fun h ↦ hk₁ h.1⟩
        obtain ⟨hg_cd, hg_cs, hg_norm⟩ := h_tr Fdiff v.coeff
        let w : RealFracSobolev E r := RealFracSobolev.ofCompactSupport (s := r) hg_cd hg_cs
        have hdiff_eq : tail M₂ - tail M₁ = w := by
          apply RealFracSobolev.toLp_injective
          refine Lp.ext ?_
          rw [RealFracSobolev.toLp_sub]
          filter_upwards [Lp.coeFn_sub (tail M₂).toLp (tail M₁).toLp,
            RealFracSobolev.ofCompactSupport_toLp_ae (s := r)
              (h_tr F₂ v.coeff).choose (h_tr F₂ v.coeff).choose_spec.choose,
            RealFracSobolev.ofCompactSupport_toLp_ae (s := r)
              (h_tr F₁ v.coeff).choose (h_tr F₁ v.coeff).choose_spec.choose,
            RealFracSobolev.ofCompactSupport_toLp_ae (s := r) hg_cd hg_cs] with x hsub h2 h1 hw
          rw [hsub, Pi.sub_apply, h2, h1, hw]
          rw [← mul_sub, ← Complex.sub_re, ← Finset.sum_sdiff hF_sub,
            hF_sdiff, add_sub_cancel_right]
        rw [hdiff_eq]
        have hsum_le :
            ∑ k ∈ Fdiff, (1 + PeriodicBox.freqSq L k) ^ r * ‖v.coeff k‖ ^ 2 ≤
              (PeriodicBox.boxVol L)⁻¹ *
                ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M₁ v)‖ ^ 2 := by
          have h1 : PeriodicBox.boxVol L *
              ∑ k ∈ Fdiff, (1 + PeriodicBox.freqSq L k) ^ r * ‖v.coeff k‖ ^ 2 ≤
              ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M₁ v)‖ ^ 2 := by
            let u_tail := PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M₁ v)
            have hsum_tail := (PeriodicBox.hasSum_norm_sq u_tail).summable
            have hle_sum : ∑ k ∈ Fdiff,
                PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ r *
                  ‖u_tail.coeff k‖ ^ 2 ≤
                ‖u_tail‖ ^ 2 := by
              rw [← (PeriodicBox.hasSum_norm_sq u_tail).tsum_eq]
              exact hsum_tail.sum_le_tsum Fdiff fun k _ ↦ by
                have := PeriodicBox.freqSq_nonneg L k; positivity
            calc PeriodicBox.boxVol L *
                  ∑ k ∈ Fdiff, (1 + PeriodicBox.freqSq L k) ^ r * ‖v.coeff k‖ ^ 2
                = ∑ k ∈ Fdiff,
                    PeriodicBox.boxVol L * (1 + PeriodicBox.freqSq L k) ^ r *
                      ‖u_tail.coeff k‖ ^ 2 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k hk ↦ ?_
                  have hnot : k ∉ PeriodicBox.modeBox d M₁ := (Finset.mem_sdiff.mp hk).2
                  simp [u_tail, hnot, mul_assoc]
              _ ≤ ‖u_tail‖ ^ 2 := hle_sum
          calc ∑ k ∈ Fdiff, (1 + PeriodicBox.freqSq L k) ^ r * ‖v.coeff k‖ ^ 2
              = (PeriodicBox.boxVol L)⁻¹ *
                  (PeriodicBox.boxVol L *
                    ∑ k ∈ Fdiff, (1 + PeriodicBox.freqSq L k) ^ r * ‖v.coeff k‖ ^ 2) := by
                rw [← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]
            _ ≤ (PeriodicBox.boxVol L)⁻¹ *
                  ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M₁ v)‖ ^ 2 := by
                gcongr
        have hsq : ‖w‖ ^ 2 ≤ (C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
            ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M₁ v)‖) ^ 2 := by
          calc ‖w‖ ^ 2
              ≤ C_tr ^ 2 * ∑ k ∈ Fdiff,
                  (1 + PeriodicBox.freqSq L k) ^ r * ‖v.coeff k‖ ^ 2 :=
                hg_norm
            _ ≤ C_tr ^ 2 * ((PeriodicBox.boxVol L)⁻¹ *
                  ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M₁ v)‖ ^ 2) := by
                gcongr
            _ = (C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
                  ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M₁ v)‖) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
      have htail_cauchy : CauchySeq tail := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have hinc_cont : Continuous (PeriodicBox.inclusion (L := L) hrs.le) :=
          (PeriodicBox.inclusion (L := L) hrs.le).continuous
        have htend : Tendsto
            (fun M ↦ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
              ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M v)‖) atTop
              (𝓝 0) := by
          have hv_sub : Tendsto (fun M ↦ v - PeriodicBox.proj L s M v) atTop (𝓝 (v - v)) :=
            tendsto_const_nhds.sub (PeriodicBox.tendsto_proj L s v)
          rw [sub_self] at hv_sub
          have hv_lim : Tendsto
              (fun M ↦ PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M v))
              atTop (𝓝 0) := by
            have h0 : PeriodicBox.inclusion (L := L) hrs.le 0 = 0 := map_zero _
            rw [← h0]
            exact (hinc_cont.tendsto 0).comp hv_sub
          simpa only [norm_zero, mul_zero] using hv_lim.norm.const_mul _
        obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend ε hε
        refine ⟨max M₀ N, fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩
        rcases le_total M₁ M₂ with h12 | h21
        · rw [dist_comm, dist_eq_norm]
          calc ‖tail M₂ - tail M₁‖
              ≤ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
                  ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M₁ v)‖ :=
                htail_bound M₁ M₂ ((le_max_right M₀ N).trans hM₁) h12
            _ < ε := by
                have hlt := hM₀ M₁ ((le_max_left M₀ N).trans hM₁)
                rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hlt
                exact hlt
        · rw [dist_eq_norm]
          calc ‖tail M₁ - tail M₂‖
              ≤ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
                  ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s M₂ v)‖ :=
                htail_bound M₂ M₁ ((le_max_right M₀ N).trans hM₂) h21
            _ < ε := by
                have hlt := hM₀ M₂ ((le_max_left M₀ N).trans hM₂)
                rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hlt
                exact hlt
      obtain ⟨w_lim, hw_tend⟩ := cauchySeq_tendsto_of_complete htail_cauchy
      have hw_norm_le : ‖w_lim‖ ≤ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
          ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s N v)‖ := by
        have htail_N : tail N = 0 := by
          apply RealFracSobolev.toLp_injective
          refine Lp.ext ?_
          rw [RealFracSobolev.toLp_zero]
          filter_upwards [RealFracSobolev.ofCompactSupport_toLp_ae (s := r)
              (h_tr (PeriodicBox.modeBox d N \ PeriodicBox.modeBox d N) v.coeff).choose
              (h_tr (PeriodicBox.modeBox d N \ PeriodicBox.modeBox d N) v.coeff).choose_spec.choose,
            Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx h0
          rw [hx, h0]
          simp
        have hM_le (M : ℕ) (hMN : N ≤ M) :
            ‖tail M‖ ≤ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
              ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s N v)‖ := by
          simpa only [htail_N, sub_zero] using htail_bound N M le_rfl hMN
        exact le_of_tendsto hw_tend.norm
          (eventually_atTop.2 ⟨N, hM_le⟩)
      have hw_val (x : T) :
          RealFracSobolev.toZeroAtInftyCLM (by rw [hd]; exact hr_d) w_lim x.1 =
            embCLM (E := E) (r := r) (s := s) T hrs.le u x - u_proj x := by
        have hrE : (Module.finrank ℝ E : ℝ) / 2 < r := by rw [hd]; exact hr_d
        have hsE : (Module.finrank ℝ E : ℝ) / 2 < s := by rw [hd]; exact hs_d
        have hpt_lim : Tendsto
            (fun M ↦ RealFracSobolev.toZeroAtInftyCLM hrE (tail M) x.1) atTop
            (𝓝 (RealFracSobolev.toZeroAtInftyCLM hrE w_lim x.1)) := by
          have hev_eval : Continuous fun g : ZeroAtInftyContinuousMap E ℝ ↦ g x.1 :=
            (continuous_apply x.1).comp (BoundedContinuousFunction.continuous_coe.comp
              ZeroAtInftyContinuousMap.isometry_toBCF.continuous)
          exact ((hev_eval.comp (RealFracSobolev.toZeroAtInftyCLM hrE).continuous).tendsto
            w_lim).comp hw_tend
        have hpt_sum : Tendsto
            (fun M ↦ RealFracSobolev.toZeroAtInftyCLM hrE (tail M) x.1) atTop
            (𝓝 (embCLM (E := E) (r := r) (s := s) T hrs.le u x - u_proj x)) := by
          have hEval_lim : Tendsto
              (fun M ↦ ∑ k ∈ PeriodicBox.modeBox d M,
                v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x.1)) atTop
              (𝓝 (PeriodicBox.eval a b' v (coordEquiv b x.1))) := by
            have hnorm_ev : Tendsto
                (fun M ↦ PeriodicBox.eval a b' (PeriodicBox.proj L s M v - v) (coordEquiv b x.1))
                atTop (𝓝 0) := by
              have hC := PeriodicBox.tendsto_proj L s v
              rw [Metric.tendsto_atTop]
              intro ε hε
              have hC_pos := PeriodicBox.embeddingConst_pos L hs_d
              obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hC
                (ε / PeriodicBox.embeddingConst L s) (div_pos hε hC_pos)
              refine ⟨M₀, fun M hM ↦ ?_⟩
              rw [dist_zero_right]
              calc ‖PeriodicBox.eval a b' (PeriodicBox.proj L s M v - v) (coordEquiv b x.1)‖
                  ≤ PeriodicBox.embeddingConst L s * ‖PeriodicBox.proj L s M v - v‖ :=
                    PeriodicBox.norm_eval_le a b' hs_d _ _
                _ < PeriodicBox.embeddingConst L s * (ε / PeriodicBox.embeddingConst L s) := by
                    gcongr; simpa [dist_eq_norm] using hM₀ M hM
                _ = ε := mul_div_cancel₀ ε hC_pos.ne'
            have hdiff : Tendsto
                (fun M ↦ PeriodicBox.eval a b' v (coordEquiv b x.1) +
                  PeriodicBox.eval a b' (PeriodicBox.proj L s M v - v) (coordEquiv b x.1))
                atTop (𝓝 (PeriodicBox.eval a b' v (coordEquiv b x.1))) := by
              simpa only [add_zero] using tendsto_const_nhds.add hnorm_ev
            refine hdiff.congr fun M ↦ ?_
            rw [PeriodicBox.eval_sub a b' hs_d, add_sub_cancel]
            exact PeriodicBox.projLift_same L s M v ▸
              PeriodicBox.eval_projLift a b' s s M v (coordEquiv b x.1)
          have hEval_eq : (PeriodicBox.eval a b' v (coordEquiv b x.1)).re = u x := by
            have he := eval_periodicBox_cutoff_eq b hab hχ_cd hs_d hd f v hv_coeff
              (hT_dom x.1 x.2)
            rw [(coordEquiv b).symm_apply_apply x.1] at he
            have hre := congrArg Complex.re he
            rw [Complex.ofReal_re, hχ_one_T x.1 x.2, one_mul] at hre
            have hux : RealFracSobolev.toZeroAtInftyCLM hsE f x.1 = u x := by
              have hm := minNormExtCLM_apply T u x
              simpa only [f, RealFracSobolevRKHS.coe_apply] using hm
            exact hre.trans hux
          have hfin_eq : ∀ M ≥ N,
              RealFracSobolev.toZeroAtInftyCLM hrE (tail M) x.1 =
                χ x.1 * ((∑ k ∈ PeriodicBox.modeBox d M,
                    v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x.1)).re -
                  (∑ k ∈ PeriodicBox.modeBox d N,
                    v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x.1)).re) := by
            intro M hMN
            rw [RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
            rw [← Complex.sub_re, ← Finset.sum_sdiff (PeriodicBox.modeBox_mono hMN),
              add_sub_cancel_right]
          have hre_lim : Tendsto
              (fun M ↦ χ x.1 * ((∑ k ∈ PeriodicBox.modeBox d M,
                  v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x.1)).re -
                (∑ k ∈ PeriodicBox.modeBox d N,
                  v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x.1)).re)) atTop
              (𝓝 (embCLM (E := E) (r := r) (s := s) T hrs.le u x - u_proj x)) := by
            have h1 := ((Complex.continuous_re.tendsto _).comp hEval_lim).sub_const
              (∑ k ∈ PeriodicBox.modeBox d N,
                v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x.1)).re
            have h2 := h1.const_mul (χ x.1)
            have h2_eq : χ x.1 * ((PeriodicBox.eval a b' v (coordEquiv b x.1)).re -
                (∑ k ∈ PeriodicBox.modeBox d N,
                  v.coeff k * PeriodicBox.boxChar a b' k (coordEquiv b x.1)).re) =
                embCLM (E := E) (r := r) (s := s) T hrs.le u x - u_proj x := by
              rw [hχ_one_T x.1 x.2, one_mul, embCLM_apply, hEval_eq, hu_proj_val x,
                hχ_one_T x.1 x.2, one_mul]
            exact h2_eq ▸ h2
          exact hre_lim.congr' (eventually_atTop.2 ⟨N, fun M hM ↦ (hfin_eq M hM).symm⟩)
        exact tendsto_nhds_unique hpt_lim hpt_sum
      let u_rem : RealFracSobolevOn E r T :=
        mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E r w_lim)
      have hu_rem_eq : u_rem = embCLM (E := E) (r := r) (s := s) T hrs.le u - u_proj := by
        ext x
        rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply,
          RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ, RKHS.coe_sub, Pi.sub_apply]
        exact hw_val x
      have hmkQ : ‖(V.mkQL ∘L embCLM (E := E) (r := r) (s := s) T hrs.le) u‖ ≤
          ‖w_lim‖ := by
        rw [ContinuousLinearMap.comp_apply, V.mkQL_apply]
        have heq : (Submodule.Quotient.mk (embCLM (E := E) (r := r) (s := s) T hrs.le u) :
              RealFracSobolevOn E r T ⧸ V) =
            Submodule.Quotient.mk u_rem := by
          rw [hu_rem_eq, Submodule.Quotient.eq]
          have hsub : embCLM (E := E) (r := r) (s := s) T hrs.le u -
              (embCLM (E := E) (r := r) (s := s) T hrs.le u - u_proj) = u_proj := by abel
          rw [hsub]
          exact hu_proj_mem
        change ‖(Submodule.Quotient.mk (embCLM (E := E) (r := r) (s := s) T hrs.le u) :
            RealFracSobolevOn E r T ⧸ V)‖ ≤ _
        rw [heq]
        change ‖V.mkQL u_rem‖ ≤ ‖w_lim‖
        have hq_le : ‖V.mkQL u_rem‖ ≤ ‖u_rem‖ :=
          (V.mkQL.le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (Submodule.norm_mkQL_le V))
        have hur_le : ‖u_rem‖ ≤ ‖w_lim‖ := by
          dsimp [u_rem]
          let K := RKHS.pullbackKer (RealFracSobolevRKHS E r)
            (Subtype.val : T → E)
          rw [mkCLM_def]
          exact (K.mkQL.le_opNorm (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E r w_lim)).trans
            ((mul_le_of_le_one_left (norm_nonneg _) (Submodule.norm_mkQL_le K)).trans_eq
              ((RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E r).norm_map w_lim))
        exact hq_le.trans hur_le
      have hproj_err := PeriodicBox.norm_inclusion_sub_proj_le hrs.le hN_ge1 v
      have hN_pow : (N : ℝ) ^ (-(s - r)) ≤
          (10 : ℝ) ^ (s - r) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) := by
        have hposN : (0 : ℝ) < N := by exact_mod_cast hN_ge1
        calc (N : ℝ) ^ (-(s - r))
            = ((N : ℝ)⁻¹) ^ (s - r) := by rw [Real.rpow_neg hposN.le, Real.inv_rpow hposN.le]
          _ ≤ (10 * (((n : ℝ) + 1) ^ ((d : ℝ)⁻¹))⁻¹) ^ (s - r) := by
              refine Real.rpow_le_rpow (by positivity) ?_ hsr0
              rw [← div_eq_mul_inv, inv_le_comm₀ hposN (by positivity), inv_div]
              calc ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) / 10 ≤ (10 * (N : ℝ)) / 10 := by gcongr
                _ = N := by ring
          _ = (10 : ℝ) ^ (s - r) * ((((n : ℝ) + 1) ^ ((d : ℝ)⁻¹))⁻¹) ^ (s - r) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (10 : ℝ) ^ (s - r) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) := by
              congr 1
              rw [← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
              congr 1; ring
      calc ‖(V.mkQL ∘L embCLM (E := E) (r := r) (s := s) T hrs.le) u‖
          ≤ ‖w_lim‖ := hmkQ
        _ ≤ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
              ‖PeriodicBox.inclusion hrs.le (v - PeriodicBox.proj L s N v)‖ := hw_norm_le
        _ ≤ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
              (C_len * (N : ℝ) ^ (-(s - r)) * ‖v‖) := by
            gcongr
        _ ≤ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ *
              (C_len * (N : ℝ) ^ (-(s - r)) * (C_pb * ‖f‖)) := by gcongr
        _ = C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ * C_len * C_pb *
              (N : ℝ) ^ (-(s - r)) * ‖u‖ := by
            rw [hf_norm]; ring
        _ ≤ C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ * C_len * C_pb *
              ((10 : ℝ) ^ (s - r) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ))) * ‖u‖ := by
            gcongr
        _ = C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ * C_len * C_pb * (10 : ℝ) ^ (s - r) *
              ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) * ‖u‖ := by ring
        _ ≤ C_big * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) * ‖u‖ := by
            have hcoeff : C_tr * Real.sqrt (PeriodicBox.boxVol L)⁻¹ * C_len * C_pb *
                (10 : ℝ) ^ (s - r) ≤ C_big := by
              dsimp [C_big]
              have : 0 ≤ C_emb := norm_nonneg _
              nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ (s - r) from by positivity]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff
              (Real.rpow_nonneg (by positivity) _)) (norm_nonneg _)
    have hk_real : ((embCLM (E := E) (r := r) (s := s) T hrs.le).kolmogorovNumber n : ℝ) ≤
        ‖V.mkQL ∘L embCLM (E := E) (r := r) (s := s) T hrs.le‖ := by exact_mod_cast hk_le
    exact hk_real.trans hop_le

end UpperBounds

end Asymptotics

end RealFracSobolevOn

end TauCeti
