module

public import PaperLib.Analysis.NonlinearKineticDecoupling.LpDecoupling
public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidFourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.NonlinearKineticDecoupling.BourgainGuth
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Bourgain–Demeter `ℓ^2` Paraboloid Decoupling

Curved paraboloid caps, flat hyperplane caps, Fourier-supported packet spaces, exact `p = 2`
Plancherel orthogonality, trivial scale-`1` and Hölder decoupling ceilings, sharpness in Lean with
standard axioms
counterexamples (flat-hyperplane failure for every `2 < p < ∞` and paraboloid supercritical
exponent failure for every `2(d + 2)/d < p < ∞`), the (under standard Lean axioms) Bourgain–Demeter
`ℓ^2` paraboloid
decoupling theorem, and its standard corollaries.

## Main declarations

* `MeasureTheory.paraboloidCriticalExponent`, `MeasureTheory.paraboloidCap`,
  `MeasureTheory.flatCap`, `MeasureTheory.fourierSupportedIn`,
  `MeasureTheory.exists_mem_fourierSupportedIn_paraboloidCap`,
  `MeasureTheory.exists_not_mem_fourierSupportedIn_paraboloidCap`.
* `MeasureTheory.eLpNorm_sum_eq_finsetLpMixedNorm_two_of_disjoint_fourierSupport`,
  `MeasureTheory.hasLpDecoupling_paraboloidCap_two`,
  `MeasureTheory.decouplingConst_paraboloidCap_two_eq_one`,
  `MeasureTheory.hasLpDecoupling_flatCap_two`,
  `MeasureTheory.hasLpDecoupling_paraboloidCap_one`,
  `MeasureTheory.hasLpDecoupling_paraboloidCap_trivial`.
* `MeasureTheory.le_decouplingConst_flatCap`, `MeasureTheory.not_bourgainDemeter_flatCap`,
  `MeasureTheory.le_decouplingConst_paraboloidCap_supercritical`,
  `MeasureTheory.not_bourgainDemeter_paraboloidCap_supercritical`.
* `MeasureTheory.bourgainDemeter_paraboloid_decoupling`.
* `MeasureTheory.decouplingConst_paraboloidCap_le`,
  `MeasureTheory.bourgainDemeter_paraboloid_decoupling_critical`,
  `MeasureTheory.bourgainDemeter_parabola_decoupling_six`,
  `MeasureTheory.bourgainDemeter_paraboloid_decoupling_four`,
  `MeasureTheory.bourgainDemeter_paraboloid_decoupling_of_exponent_le`,
  `MeasureTheory.bourgainDemeter_paraboloid_decoupling_lp`,
  `MeasureTheory.bourgainDemeter_paraboloid_decoupling_real`,
  `MeasureTheory.bourgainDemeter_paraboloid_eLpNorm_sum_le`.
-/

@[expose] public section

open Set Function Finset Filter
open scoped ENNReal NNReal FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### Schwartz wave packets, anisotropic scaling, and parabolic shear helpers -/

section WavePacketHelpers

private noncomputable def stdBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d + 1))) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def stdBumpSchwartz (d : ℕ) :
    SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℂ :=
  ((stdBump d).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (stdBump d).contDiff)

private noncomputable def stdWavePacket (d : ℕ) :
    SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℂ :=
  𝓕⁻ (stdBumpSchwartz d)

private lemma stdBumpSchwartz_apply_eq_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1))}
    (hu : (1 / 4 : ℝ) ≤ ‖u‖) : stdBumpSchwartz d u = 0 := by
  change (stdBump d u : ℂ) = 0
  have h0 : stdBump d u = 0 := by
    by_contra hne
    have hmem : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (1 / 4) :=
      (stdBump d).support_eq ▸ Function.mem_support.2 hne
    exact hu.not_gt (by simpa [Metric.mem_ball, dist_zero_right] using hmem)
  simp [h0]

private lemma stdWavePacket_zero (d : ℕ) : ∃ m₀ > (0 : ℝ), stdWavePacket d 0 = (m₀ : ℂ) := by
  refine ⟨∫ u, stdBump d u ∂volume, (stdBump d).integral_pos, ?_⟩
  rw [stdWavePacket, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul]; exact integral_ofReal

private lemma stdWavePacket_eLpNorm_ne_zero (d : ℕ) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm (⇑(stdWavePacket d)) p volume ≠ 0 := by
  intro h0
  have hzero : ⇑(stdWavePacket d) = (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :=
    ((stdWavePacket d).continuous.ae_eq_iff_eq volume continuous_const).1
      ((eLpNorm_eq_zero_iff hp0).1 h0)
  obtain ⟨m₀, hm₀, hval⟩ := stdWavePacket_zero d
  exact hm₀.ne' (Complex.ofReal_eq_zero.1 (hval.symm.trans (congrFun hzero 0)))

private noncomputable def capCoord {d N : ℕ} (k : Fin d → Fin N) : Fin d → ℝ :=
  fun i ↦ (((k i : ℕ) : ℝ) + 1 / 2) / N

private lemma capCoord_bounds {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N) (i : Fin d) :
    0 ≤ capCoord k i ∧ capCoord k i ≤ 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨by simp only [capCoord]; positivity, ?_⟩
  simp only [capCoord]; rw [div_le_one hN_pos]
  have hkr : ((k i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (k i).isLt
  linarith

private lemma grid_interval_of_scaled_dist_lt {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N)
    {x : ℝ} {i : Fin d} (h : |(N : ℝ) * (x - capCoord k i)| < 1 / 4) :
    ((k i : ℕ) : ℝ) / N ≤ x ∧ x < (((k i : ℕ) + 1 : ℕ) : ℝ) / N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [abs_mul, abs_of_pos hN_pos] at h
  have hdiff := abs_lt.1 ((lt_div_iff₀' hN_pos).2 h); simp only [capCoord] at hdiff
  constructor
  · have h1 : (((k i : ℕ) : ℝ) + 1 / 2) / N - (1 / 4) / N = (((k i : ℕ) : ℝ) + 1 / 4) / N := by
      ring
    have h2 := div_lt_div_of_pos_right
      (show ((k i : ℕ) : ℝ) < ((k i : ℕ) : ℝ) + 1 / 4 by linarith) hN_pos
    linarith
  · have h1 : (((k i : ℕ) : ℝ) + 1 / 2) / N + (1 / 4) / N = (((k i : ℕ) : ℝ) + 3 / 4) / N := by
      ring
    have h2 : (((k i : ℕ) : ℝ) + 3 / 4) / N < ((((k i : ℕ) + 1 : ℕ) : ℝ)) / N := by
      push_cast; exact div_lt_div_of_pos_right (by linarith) hN_pos
    linarith

private noncomputable def paraboloidCenter {d N : ℕ} (k : Fin d → Fin N) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (∑ i : Fin d, (capCoord k i) ^ 2) (capCoord k))

private noncomputable def flatCenter {d N : ℕ} (k : Fin d → Fin N) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.lastCases 0 (capCoord k))

private noncomputable def modPacket {d : ℕ} (a : EuclideanSpace ℝ (Fin (d + 1)))
    (B : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
  fun x ↦ 𝐞 ⟪x, a⟫_ℝ • stdWavePacket d (B x)

private lemma continuous_modPacket {d : ℕ} (a : EuclideanSpace ℝ (Fin (d + 1)))
    (B : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    Continuous (modPacket a B) :=
  (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((stdWavePacket d).continuous.comp B.continuous)

private lemma memLp_modPacket {d : ℕ} (a : EuclideanSpace ℝ (Fin (d + 1)))
    (B : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (p : ℝ≥0∞) :
    MemLp (modPacket a B) p volume :=
  ((memLp_comp_measurableEquiv_iff_of_map_eq_smul B.toHomeomorph.toMeasurableEquiv
    (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2 B.toLinearEquiv.isUnit_det'.ne_zero))).ne'
    ENNReal.ofReal_ne_top (map_cle_volume B)).2 ((stdWavePacket d).memLp p volume)).mono
    (continuous_modPacket a B).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp [modPacket, Circle.norm_smul])

private lemma eLpNorm_modPacket {d : ℕ} (a : EuclideanSpace ℝ (Fin (d + 1)))
    (B : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (p : ℝ≥0∞) :
    eLpNorm (modPacket a B) p volume =
      ENNReal.ofReal |B.toLinearEquiv.toLinearMap.det|⁻¹ ^ (1 / p.toReal) *
        eLpNorm (⇑(stdWavePacket d)) p volume := by
  rw [eLpNorm_congr_norm_ae (continuous_modPacket a B).aestronglyMeasurable
    ((stdWavePacket d).continuous.comp B.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp [modPacket, Circle.norm_smul])]
  exact eLpNorm_comp_measurableEquiv_of_map_eq_smul B.toHomeomorph.toMeasurableEquiv
    (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2 B.toLinearEquiv.isUnit_det'.ne_zero))).ne'
    ENNReal.ofReal_ne_top (map_cle_volume B) p ⇑(stdWavePacket d)

private lemma fourier_modPacket {d : ℕ} (a : EuclideanSpace ℝ (Fin (d + 1)))
    (B : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    𝓕 (modPacket a B) ξ = |B.toLinearEquiv.toLinearMap.det|⁻¹ •
      stdBumpSchwartz d (ContinuousLinearMap.adjoint
        (B.symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) (ξ - a)) := by
  change 𝓕 (fun x ↦ 𝐞 ⟪x, a⟫_ℝ • (⇑(stdWavePacket d) ∘ ⇑B) x) ξ = _
  rw [TauCeti.fourier_fourierChar_smul, B.fourier_comp,
    show 𝓕 ⇑(stdWavePacket d) = ⇑(stdBumpSchwartz d) by
      rw [← SchwartzMap.fourier_coe]
      exact congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq (stdBumpSchwartz d))]

private lemma anisoScaleCLE_symm_adjoint {d N : ℕ} (hN : 1 ≤ N) :
    ContinuousLinearMap.adjoint ((anisoScaleCLE d hN).symm.toContinuousLinearMap) =
      (anisoScaleCLE d hN).symm.toContinuousLinearMap :=
  diagCLE_symm_adjoint _ _

private lemma anisoScaleCLE_symm_castSucc {d N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    (anisoScaleCLE d hN).symm x (Fin.castSucc i) = (N : ℝ) * x (Fin.castSucc i) := by
  change (diagCLE _ _).symm x (Fin.castSucc i) = _
  rw [diagCLE_symm_apply]; simp [Fin.castSucc_ne_last]

private lemma anisoScaleCLE_symm_last {d N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (anisoScaleCLE d hN).symm x (Fin.last d) = (N : ℝ) ^ 2 * x (Fin.last d) := by
  change (diagCLE _ _).symm x (Fin.last d) = _
  rw [diagCLE_symm_apply]; simp

private lemma anisoScaleCLE_castSucc {d N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    anisoScaleCLE d hN x (Fin.castSucc i) = (N : ℝ)⁻¹ * x (Fin.castSucc i) := by
  change diagCLE _ _ x (Fin.castSucc i) = _
  rw [diagCLE_apply]; simp [Fin.castSucc_ne_last]

private lemma anisoScaleCLE_last {d N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    anisoScaleCLE d hN x (Fin.last d) = ((N : ℝ)⁻¹) ^ 2 * x (Fin.last d) := by
  change diagCLE _ _ x (Fin.last d) = _
  rw [diagCLE_apply]; simp

private lemma modPacket_mem_fourierSupportedIn_paraboloidCap {d N : ℕ} (hN : 1 ≤ N)
    (k : Fin d → Fin N) :
    modPacket (paraboloidCenter k) (packetCLE hN (capCoord k)) ∈
      fourierSupportedIn (paraboloidCap d N k) := by
  refine ⟨memLp_one_iff_integrable.1 (memLp_modPacket _ _ 1), fun ξ hξ ↦ ?_⟩
  rw [fourier_modPacket]
  set u := ContinuousLinearMap.adjoint
    ((packetCLE hN (capCoord k)).symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _)
    (ξ - paraboloidCenter k)
  suffices hge : (1 / 4 : ℝ) ≤ ‖u‖ by rw [stdBumpSchwartz_apply_eq_zero hge, smul_zero]
  by_contra! hlt; apply hξ
  have hu_eq : u = (anisoScaleCLE d hN).symm (WithLp.toLp 2 (Fin.lastCases
      ((ξ - paraboloidCenter k) (Fin.last d) -
        2 * ∑ i : Fin d, capCoord k i * (ξ - paraboloidCenter k) (Fin.castSucc i))
      fun i ↦ (ξ - paraboloidCenter k) (Fin.castSucc i))) := by
    have hclm : ((packetCLE hN (capCoord k)).symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) =
        ((parabolicShearCLE (capCoord k)).symm.toContinuousLinearMap).comp
          ((anisoScaleCLE d hN).symm.toContinuousLinearMap) := by ext x; rfl
    simp only [u, hclm, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      parabolicShearCLE_symm_adjoint_apply, anisoScaleCLE_symm_adjoint]
    rfl
  have hu_coord : ∀ i : Fin d,
      u (Fin.castSucc i) = (N : ℝ) * (ξ (Fin.castSucc i) - capCoord k i) := fun i ↦ by
    rw [hu_eq, anisoScaleCLE_symm_castSucc]
    simp [paraboloidCenter]
  have hu_last : u (Fin.last d) = (N : ℝ) ^ 2 *
      ((ξ (Fin.last d) - ∑ i : Fin d, (capCoord k i) ^ 2) -
        2 * ∑ i : Fin d, capCoord k i * (ξ (Fin.castSucc i) - capCoord k i)) := by
    rw [hu_eq, anisoScaleCLE_symm_last]
    simp [paraboloidCenter]
  rw [mem_paraboloidCap_iff]
  refine ⟨fun i ↦ grid_interval_of_scaled_dist_lt hN k
    (hu_coord i ▸ (PiLp.norm_apply_le u (Fin.castSucc i)).trans_lt hlt), ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hquad : ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 =
      (u (Fin.last d) - ∑ i : Fin d, (u (Fin.castSucc i)) ^ 2) / (N : ℝ) ^ 2 := by
    rw [eq_div_iff (by positivity : (N : ℝ) ^ 2 ≠ 0), hu_last]
    simp_rw [hu_coord, mul_pow]; rw [← Finset.mul_sum]
    have hsum : ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 =
        ∑ i : Fin d, (capCoord k i) ^ 2 +
          2 * ∑ i : Fin d, capCoord k i * (ξ (Fin.castSucc i) - capCoord k i) +
          ∑ i : Fin d, (ξ (Fin.castSucc i) - capCoord k i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring
  rw [hquad, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2), inv_pow, ← one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsum_sq : ∑ i : Fin d, (u (Fin.castSucc i)) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (u (Fin.last d))]
  calc
    |u (Fin.last d) - ∑ i : Fin d, (u (Fin.castSucc i)) ^ 2|
      ≤ |u (Fin.last d)| + |∑ i : Fin d, (u (Fin.castSucc i)) ^ 2| := abs_sub _ _
    _ = |u (Fin.last d)| + ∑ i : Fin d, (u (Fin.castSucc i)) ^ 2 := by
          rw [abs_of_nonneg (a := ∑ i : Fin d, (u (Fin.castSucc i)) ^ 2)
            (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    _ ≤ ‖u‖ + ‖u‖ ^ 2 := add_le_add (PiLp.norm_apply_le u (Fin.last d)) hsum_sq
    _ ≤ 1 / 4 + (1 / 4) ^ 2 := add_le_add hlt.le (sq_le_sq' (by linarith [norm_nonneg u]) hlt.le)
    _ ≤ 1 := by norm_num

private lemma modPacket_mem_fourierSupportedIn_flatCap {d N : ℕ} (hN : 1 ≤ N)
    (k : Fin d → Fin N) :
    modPacket (flatCenter k) (anisoScaleCLE d hN) ∈ fourierSupportedIn (flatCap d N k) := by
  refine ⟨memLp_one_iff_integrable.1 (memLp_modPacket _ _ 1), fun ξ hξ ↦ ?_⟩
  rw [fourier_modPacket]
  set u := ContinuousLinearMap.adjoint
    ((anisoScaleCLE d hN).symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) (ξ - flatCenter k)
  suffices hge : (1 / 4 : ℝ) ≤ ‖u‖ by rw [stdBumpSchwartz_apply_eq_zero hge, smul_zero]
  by_contra! hlt; apply hξ
  have hadj : u = (anisoScaleCLE d hN).symm (ξ - flatCenter k) := by
    change ContinuousLinearMap.adjoint
      ((anisoScaleCLE d hN).symm.toContinuousLinearMap) (ξ - flatCenter k) = _
    rw [anisoScaleCLE_symm_adjoint]
    rfl
  rw [mem_flatCap_iff]
  refine ⟨fun i ↦ grid_interval_of_scaled_dist_lt hN k ?_, ?_⟩
  · have hu_i : u (Fin.castSucc i) = (N : ℝ) * (ξ (Fin.castSucc i) - capCoord k i) := by
      rw [hadj, anisoScaleCLE_symm_castSucc]; simp [flatCenter]
    rw [← hu_i]; exact (PiLp.norm_apply_le u (Fin.castSucc i)).trans_lt hlt
  · have hu_last : u (Fin.last d) = (N : ℝ) ^ 2 * ξ (Fin.last d) := by
      rw [hadj, anisoScaleCLE_symm_last]; simp [flatCenter]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have habs : |u (Fin.last d)| ≤ 1 :=
      ((PiLp.norm_apply_le u (Fin.last d)).trans hlt.le).trans (by norm_num)
    rw [hu_last, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)] at habs
    rw [inv_pow, ← one_div]; exact (le_div_iff₀' (by positivity)).2 habs

/-- Non-vacuity witness: every scale-`N⁻¹` paraboloid cap (`1 ≤ N`) admits a nonzero `L^p`
Fourier-supported Schwartz wave packet (`p ≠ 0`). -/
theorem exists_mem_fourierSupportedIn_paraboloidCap {d N : ℕ} (hN : 1 ≤ N)
    (k : Fin d → Fin N) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    ∃ g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ,
      g ∈ fourierSupportedIn (paraboloidCap d N k) ∧ MemLp g p volume ∧
        eLpNorm g p volume ≠ 0 := by
  refine ⟨modPacket (paraboloidCenter k) (packetCLE hN (capCoord k)),
    modPacket_mem_fourierSupportedIn_paraboloidCap hN k, memLp_modPacket _ _ p, ?_⟩
  rw [eLpNorm_modPacket, packetCLE_det]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  exact mul_ne_zero (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2
    (by positivity)))) ENNReal.ofReal_ne_top).ne' (stdWavePacket_eLpNorm_ne_zero d hp0)

/-- Non-tautology witness: on every nontrivial space `ℝ^{d + 1}` (`1 ≤ N`), there exists a Schwartz
function not Fourier-supported in `paraboloidCap d N k`. -/
theorem exists_not_mem_fourierSupportedIn_paraboloidCap {d N : ℕ} (hN : 1 ≤ N)
    (k : Fin d → Fin N) :
    ∃ g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ, g ∉ fourierSupportedIn (paraboloidCap d N k) := by
  let a : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.lastCases (2 : ℝ) fun _ ↦ (0 : ℝ))
  refine ⟨modPacket a (ContinuousLinearEquiv.refl ℝ _), fun hmem ↦ ?_⟩
  have hnot : a ∉ paraboloidCap d N k := by
    rw [mem_paraboloidCap_iff]; rintro ⟨_, hlast⟩
    have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
    rw [show a (Fin.last d) - ∑ i : Fin d, (a (Fin.castSucc i)) ^ 2 = 2 by simp [a],
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlast
    nlinarith [inv_nonneg.2 (show (0 : ℝ) ≤ N by positivity)]
  have hzero := hmem.2 a hnot
  rw [fourier_modPacket] at hzero
  have hdet : (ContinuousLinearEquiv.refl ℝ
      (EuclideanSpace ℝ (Fin (d + 1)))).toLinearEquiv.toLinearMap.det = 1 := LinearMap.det_id
  simp only [sub_self, map_zero, hdet, abs_one, inv_one, one_smul] at hzero
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have h1 : stdBumpSchwartz d 0 = (1 : ℂ) := by
    change (b 0 : ℂ) = 1
    simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
  exact one_ne_zero (h1.symm.trans hzero)

end WavePacketHelpers

/-! ### Base cases (under standard Lean axioms): Plancherel orthogonality, `N = 1`, and Hölder
ceiling -/

section BaseCases

/-- For `1 ≤ N`, the exact optimal `(ℓ^2, L^2)` paraboloid decoupling constant equals `1`. -/
theorem decouplingConst_paraboloidCap_two_eq_one {d N : ℕ} (hN : 1 ≤ N) :
    decouplingConst Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 2 volume = 1 := by
  classical
  refine le_antisymm (sInf_le (hasLpDecoupling_paraboloidCap_two d N)) ?_
  let k₀ : Fin d → Fin N := fun _ ↦ ⟨0, hN⟩
  obtain ⟨g, hgV, hg2, hg0⟩ := exists_mem_fourierSupportedIn_paraboloidCap hN k₀ two_ne_zero
  let f : (Fin d → Fin N) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun k ↦ if k = k₀ then g else 0
  have hD := hasLpDecoupling_decouplingConst Finset.univ
    (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) two_ne_zero 2 volume f
    (fun k _ ↦ by by_cases hk : k = k₀ <;> simp [f, hk, hg2])
    (fun k _ ↦ by
      by_cases hk : k = k₀
      · subst hk; simpa [f] using hgV
      · simpa [f, hk] using zero_mem_fourierSupportedIn (paraboloidCap d N k))
  rw [show ∑ k : Fin d → Fin N, f k = g by
        rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [f, hk]) (by simp)]; simp [f],
      show finsetLpMixedNorm Finset.univ 2 2 f volume = eLpNorm g 2 volume by
        rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
          Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [f, hk]) (by simp)]
        simp only [f, ↓reduceIte, show (2 : ℝ≥0∞).toReal = 2 by simp]
        rw [← ENNReal.rpow_mul, mul_one_div_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]] at hD
  have hinv := mul_le_mul_left hD (eLpNorm g 2 volume)⁻¹
  rwa [mul_assoc, ENNReal.mul_inv_cancel hg0 hg2.eLpNorm_lt_top.ne, mul_one] at hinv

end BaseCases

/-! ### Sharpness counterexamples (under standard Lean axioms): flat caps (`p > 2`) and
  supercritical
paraboloid -/

section SharpnessCounterexamples

private lemma ofReal_mul_measure_rpow_le_eLpNorm {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {g : E → ℂ} (hg : AEStronglyMeasurable g μ) {S : Set E} (hS : MeasurableSet S)
    {a : ℝ} (hle : ∀ x ∈ S, a ≤ ‖g x‖) :
    ENNReal.ofReal a * μ S ^ (1 / p.toReal) ≤ eLpNorm g p μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg,
    show ENNReal.ofReal a * μ S ^ (1 / p.toReal) =
      (ENNReal.ofReal a ^ p.toReal * μ S) ^ (1 / p.toReal) by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp_pos).le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]]
  refine ENNReal.rpow_le_rpow ?_ (one_div_pos.2 hp_pos).le
  calc
    ENNReal.ofReal a ^ p.toReal * μ S
      = ∫⁻ _ in S, ENNReal.ofReal a ^ p.toReal ∂μ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in S, ‖g x‖ₑ ^ p.toReal ∂μ := by
          refine setLIntegral_mono' hS fun x hx ↦ ENNReal.rpow_le_rpow ?_ hp_pos.le
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hle x hx)
    _ ≤ ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral S _

private lemma not_subpolynomial_of_polynomial_lower {F : ℕ → ℝ≥0∞} {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hlower : ∀ N : ℕ, 1 ≤ N → ENNReal.ofReal (c * (N : ℝ) ^ α) ≤ F N) :
    ¬ (∀ ε > (0 : ℝ), ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      F N ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) := by
  intro hdec; obtain ⟨C, hC⟩ := hdec (α / 4) (by linarith)
  have hbound : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (α / 2) ≤ (C : ℝ) / c := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h1 := (hlower N hN).trans (hC N hN)
    rw [show 2 * (α / 4) = α / 2 by ring, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)] at h1
    have h2 : c * (N : ℝ) ^ α ≤ (C : ℝ) * (N : ℝ) ^ (α / 2) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    rw [show (N : ℝ) ^ α = (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (α / 2) by
      rw [← Real.rpow_add hN_pos]; ring_nf, ← mul_assoc] at h2
    exact (le_div_iff₀' hc).2 (le_of_mul_le_mul_right h2 (by positivity))
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (α / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hgt, hN1⟩ :=
    ((tendsto_atTop.1 ht ((C : ℝ) / c + 1)).and (Filter.eventually_ge_atTop 1)).exists
  linarith [hbound N hN1]

private lemma exists_radius_re_mod_mul_ge (d : ℕ) :
    ∃ r₀ > (0 : ℝ), ∃ m₀ > (0 : ℝ),
      ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))), |t| < r₀ → ‖y‖ < r₀ →
        m₀ / 2 ≤ (𝐞 t • stdWavePacket d y).re := by
  obtain ⟨m₀, hm₀, hψ0⟩ := stdWavePacket_zero d
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.1
    ((stdWavePacket d).continuous.continuousAt (x := 0)) (m₀ / 4) (by linarith)
  have he_cont : ContinuousAt (fun t : ℝ ↦ (𝐞 t : ℂ)) 0 :=
    (continuous_subtype_val.comp Real.continuous_fourierChar).continuousAt
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.1 he_cont (1 / 4) (by norm_num)
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, m₀, hm₀, fun t y ht hy ↦ ?_⟩
  have h1 : ‖stdWavePacket d y - stdWavePacket d 0‖ < m₀ / 4 := by
    simpa [dist_eq_norm] using hr₁
      (by simpa [dist_zero_right] using lt_of_lt_of_le hy (min_le_left _ _))
  have h2 : ‖(𝐞 t : ℂ) - 1‖ < 1 / 4 := by
    simpa [dist_eq_norm, Real.norm_eq_abs, AddChar.map_zero_eq_one] using
      hr₂ (by simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _))
  have hdiff : ‖𝐞 t • stdWavePacket d y - (m₀ : ℂ)‖ ≤ m₀ / 2 := by
    rw [show 𝐞 t • stdWavePacket d y - (m₀ : ℂ) =
      𝐞 t • (stdWavePacket d y - stdWavePacket d 0) + ((𝐞 t : ℂ) - 1) * (m₀ : ℂ) by
        rw [hψ0, Circle.smul_def, Circle.smul_def]; ring]
    calc
      ‖𝐞 t • (stdWavePacket d y - stdWavePacket d 0) + ((𝐞 t : ℂ) - 1) * (m₀ : ℂ)‖
        ≤ ‖𝐞 t • (stdWavePacket d y - stdWavePacket d 0)‖ +
            ‖((𝐞 t : ℂ) - 1) * (m₀ : ℂ)‖ := norm_add_le _ _
      _ = ‖stdWavePacket d y - stdWavePacket d 0‖ + ‖(𝐞 t : ℂ) - 1‖ * m₀ := by
            rw [Circle.norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm₀]
      _ ≤ m₀ / 2 := by nlinarith
  have hre : |(𝐞 t • stdWavePacket d y - (m₀ : ℂ)).re| ≤ m₀ / 2 :=
    (Complex.abs_re_le_norm _).trans hdiff
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hre; linarith

private lemma le_decouplingConst_of_coherent_packets {d N : ℕ} (hN : 1 ≤ N)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {V : (Fin d → Fin N) → Set (EuclideanSpace ℝ (Fin (d + 1)) → ℂ)}
    (a : (Fin d → Fin N) → EuclideanSpace ℝ (Fin (d + 1)))
    (B : (Fin d → Fin N) →
      (EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))))
    (hdet : ∀ k, (B k).toLinearEquiv.toLinearMap.det = ((N : ℝ)⁻¹) ^ (d + 2))
    (hV : ∀ k, modPacket (a k) (B k) ∈ V k)
    {S : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hS : MeasurableSet S)
    {β V₀ m₀ r₀ : ℝ} (hV₀ : 0 < V₀) (hm₀ : 0 < m₀)
    (hvol : volume S = ENNReal.ofReal ((N : ℝ) ^ β * V₀))
    (hphase : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin (d + 1))), |t| < r₀ → ‖y‖ < r₀ →
      m₀ / 2 ≤ (𝐞 t • stdWavePacket d y).re)
    (hcoh : ∀ x ∈ S, ∀ k, |⟪x, a k⟫_ℝ| < r₀ ∧ ‖B k x‖ < r₀) :
    ENNReal.ofReal (((m₀ / 2) * V₀ ^ (1 / p.toReal) /
        (eLpNorm (⇑(stdWavePacket d)) p volume).toReal) *
        (N : ℝ) ^ ((d : ℝ) / 2 + (β - ((d + 2 : ℕ) : ℝ)) / p.toReal)) ≤
      decouplingConst Finset.univ V 2 p volume := by
  let f : (Fin d → Fin N) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun k ↦ modPacket (a k) (B k)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hψ_top : eLpNorm (⇑(stdWavePacket d)) p volume ≠ ∞ :=
    ((stdWavePacket d).memLp p volume).eLpNorm_lt_top.ne
  set Mψ := (eLpNorm (⇑(stdWavePacket d)) p volume).toReal
  have hMψ_pos : 0 < Mψ := ENNReal.toReal_pos (stdWavePacket_eLpNorm_ne_zero d hp0) hψ_top
  have hf_mem : ∀ k ∈ (Finset.univ : Finset (Fin d → Fin N)), MemLp (f k) p volume :=
    fun k _ ↦ memLp_modPacket _ _ p
  have hnorm : ∀ k : Fin d → Fin N, eLpNorm (f k) p volume =
      ENNReal.ofReal ((N : ℝ) ^ (((d + 2 : ℕ) : ℝ) / p.toReal)) *
        eLpNorm (⇑(stdWavePacket d)) p volume := fun k ↦ by
    rw [eLpNorm_modPacket, hdet k, abs_of_pos (by positivity), inv_pow, inv_inv,
      ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hN_pos.le, mul_one_div]
  have hmix : finsetLpMixedNorm Finset.univ 2 p f volume =
      ENNReal.ofReal ((N : ℝ) ^ ((d : ℝ) / 2 + ((d + 2 : ℕ) : ℝ) / p.toReal) * Mψ) := by
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
    simp_rw [hnorm, show (2 : ℝ≥0∞).toReal = 2 by simp]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel (two_ne_zero' ℝ), ENNReal.rpow_one, ← ENNReal.ofReal_toReal hψ_top,
      ← mul_assoc, show ((N ^ d : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal ((N : ℝ) ^ ((d : ℝ) / 2)) by
          rw [Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hN_pos.le,
            ENNReal.ofReal_rpow_of_pos (pow_pos hN_pos d), ← Real.rpow_natCast,
            ← Real.rpow_mul hN_pos.le, mul_one_div],
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hN_pos,
      ← ENNReal.ofReal_mul (by positivity)]
  have hpt : ∀ x ∈ S, (m₀ / 2) * (N : ℝ) ^ d ≤ ‖(∑ k : Fin d → Fin N, f k) x‖ := fun x hx ↦ by
    calc
      (m₀ / 2) * (N : ℝ) ^ d
        = ∑ _k : Fin d → Fin N, (m₀ / 2) := by simp [Finset.sum_const, Fintype.card_fin, mul_comm]
      _ ≤ ∑ k : Fin d → Fin N, (f k x).re := Finset.sum_le_sum fun k _ ↦
            hphase _ _ (hcoh x hx k).1 (hcoh x hx k).2
      _ = ((∑ k : Fin d → Fin N, f k) x).re := by simp [Finset.sum_apply, Complex.re_sum]
      _ ≤ ‖(∑ k : Fin d → Fin N, f k) x‖ := Complex.re_le_norm _
  have hL := ofReal_mul_measure_rpow_le_eLpNorm hp0 hp_top
    (aestronglyMeasurable_sum Finset.univ fun k hk ↦ (hf_mem k hk).aestronglyMeasurable) hS hpt
  rw [hvol, ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hN_pos β) hV₀),
    ← ENNReal.ofReal_mul (by positivity)] at hL
  set R := ENNReal.ofReal ((N : ℝ) ^ ((d : ℝ) / 2 + ((d + 2 : ℕ) : ℝ) / p.toReal) * Mψ)
  have hD := hasLpDecoupling_decouplingConst Finset.univ V two_ne_zero p volume f hf_mem
    (fun k _ ↦ hV k)
  rw [hmix] at hD
  have hC : ENNReal.ofReal (((m₀ / 2) * V₀ ^ (1 / p.toReal) / Mψ) *
      (N : ℝ) ^ ((d : ℝ) / 2 + (β - ((d + 2 : ℕ) : ℝ)) / p.toReal)) * R ≤
      ENNReal.ofReal (m₀ / 2 * (N : ℝ) ^ d * ((N : ℝ) ^ β * V₀) ^ (1 / p.toReal)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg hN_pos.le β) hV₀.le, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_natCast (N : ℝ) d]
    have hexp : ((d : ℝ) / 2 + (β - ((d + 2 : ℕ) : ℝ)) / p.toReal) +
        ((d : ℝ) / 2 + ((d + 2 : ℕ) : ℝ) / p.toReal) = (d : ℝ) + β * (1 / p.toReal) := by ring
    calc
      (m₀ / 2 * V₀ ^ (1 / p.toReal) / Mψ *
          (N : ℝ) ^ ((d : ℝ) / 2 + (β - ((d + 2 : ℕ) : ℝ)) / p.toReal)) *
          ((N : ℝ) ^ ((d : ℝ) / 2 + ((d + 2 : ℕ) : ℝ) / p.toReal) * Mψ)
        = (m₀ / 2 * V₀ ^ (1 / p.toReal) / Mψ * Mψ) *
            ((N : ℝ) ^ ((d : ℝ) / 2 + (β - ((d + 2 : ℕ) : ℝ)) / p.toReal) *
              (N : ℝ) ^ ((d : ℝ) / 2 + ((d + 2 : ℕ) : ℝ) / p.toReal)) := by ring
      _ = (m₀ / 2 * V₀ ^ (1 / p.toReal)) * (N : ℝ) ^ ((d : ℝ) + β * (1 / p.toReal)) := by
            rw [div_mul_cancel₀ _ hMψ_pos.ne', ← Real.rpow_add hN_pos, hexp]
      _ = m₀ / 2 * (N : ℝ) ^ (d : ℝ) * ((N : ℝ) ^ (β * (1 / p.toReal)) * V₀ ^ (1 / p.toReal)) := by
            rw [Real.rpow_add hN_pos]; ring
  have hinv := mul_le_mul_left (hC.trans (hL.trans hD)) R⁻¹
  rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top, mul_one, mul_one] at hinv

private lemma sum_capCoord_sq_le {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N) :
    ∑ i : Fin d, (capCoord k i) ^ 2 ≤ d :=
  (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
    nlinarith [(capCoord_bounds hN k i).1, (capCoord_bounds hN k i).2]).trans (by simp)

/-- **Flat hyperplane sharpness bound (`2 < p < ∞`)**: for every `d` and `2 < p < ∞`, the optimal
`(ℓ^2, L^p)` flat-cap decoupling constant grows at least like `c * N^{d (1/2 - 1/p)}`. -/
theorem le_decouplingConst_flatCap (d : ℕ) {p : ℝ≥0∞} (hp₂ : 2 < p) (hp_top : p ≠ ∞) :
    ∃ c > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ENNReal.ofReal (c * (N : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p.toReal))) ≤
        decouplingConst Finset.univ
          (fun k : Fin d → Fin N ↦ fourierSupportedIn (flatCap d N k)) 2 p volume := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp₂).ne'
  obtain ⟨r₀, hr₀_pos, m₀, hm₀_pos, hphase⟩ := exists_radius_re_mod_mul_ge d
  let r : ℝ := r₀ / ((d : ℝ) + 1)
  have hB_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r) ≠ ∞ :=
    measure_ball_lt_top.ne
  set V₀ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r)).toReal
  have hV₀_pos : 0 < V₀ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (div_pos hr₀_pos (by positivity))).ne' hB_top
  set Mψ := (eLpNorm (⇑(stdWavePacket d)) p volume).toReal
  have hMψ_pos : 0 < Mψ := ENNReal.toReal_pos
    (stdWavePacket_eLpNorm_ne_zero d hp0) ((stdWavePacket d).memLp p volume).eLpNorm_lt_top.ne
  refine ⟨(m₀ / 2) * V₀ ^ (1 / p.toReal) / Mψ, by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let S_N := diagCLE (d := d) (fun j : Fin (d + 1) ↦ if j = Fin.last d then ((N : ℝ)⁻¹) ^ 2 else 1)
    fun j ↦ by split_ifs <;> positivity
  have hSN_det : S_N.toLinearEquiv.toLinearMap.det = ((N : ℝ)⁻¹) ^ 2 := by
    rw [diagCLE_det, Fin.prod_univ_castSucc]; simp [Fin.castSucc_ne_last]
  have hvol : volume (S_N ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r) =
      ENNReal.ofReal ((N : ℝ) ^ (2 : ℝ) * V₀) := by
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) S_N.toLinearEquiv.isUnit_det'.ne_zero
    rw [hSN_det, abs_of_pos (by positivity), inv_pow, inv_inv] at hm
    rw [← Measure.map_apply S_N.continuous.measurable Metric.isOpen_ball.measurableSet,
      show Measure.map S_N volume = ENNReal.ofReal ((N : ℝ) ^ 2) • volume from by simpa using hm,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal hB_top,
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_two]
  have hbound := le_decouplingConst_of_coherent_packets hN hp0 hp_top flatCenter
    (fun _ ↦ anisoScaleCLE d hN) (fun _ ↦ anisoScaleCLE_det d hN)
    (fun k ↦ modPacket_mem_fourierSupportedIn_flatCap hN k)
    (Metric.isOpen_ball.measurableSet.preimage S_N.continuous.measurable) hV₀_pos hm₀_pos hvol
    hphase fun x hx k ↦ by
      have hSx : ‖S_N x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
      refine ⟨?_, ?_⟩
      · have hinner : ⟪x, flatCenter k⟫_ℝ = ⟪S_N x, flatCenter k⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, dotProduct, Fin.sum_univ_castSucc, flatCenter,
            Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [S_N, diagCLE_apply, Fin.castSucc_ne_last, ↓reduceIte, one_mul]
        rw [hinner]
        have hck : ‖flatCenter k‖ ≤ (d : ℝ) + 1 := by
          refine le_of_sq_le_sq ?_ (by positivity)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          simp only [flatCenter, Fin.lastCases_last, Fin.lastCases_castSucc,
            Real.norm_eq_abs, abs_zero, sq_abs, zero_pow two_ne_zero, add_zero]
          nlinarith [sum_capCoord_sq_le hN k, show (0 : ℝ) ≤ d by positivity]
        calc
          |⟪S_N x, flatCenter k⟫_ℝ| ≤ ‖S_N x‖ * ‖flatCenter k‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖S_N x‖ * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hck (norm_nonneg _)
          _ < r * ((d : ℝ) + 1) := mul_lt_mul_of_pos_right hSx (by positivity)
          _ = r₀ := div_mul_cancel₀ r₀ (by positivity)
      · have hsq : ‖anisoScaleCLE d hN x‖ ^ 2 ≤ ‖S_N x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [Real.norm_eq_abs, sq_abs]
          change ((if j = Fin.last d then ((N : ℝ)⁻¹) ^ 2 else (N : ℝ)⁻¹) * x j) ^ 2 ≤
            ((if j = Fin.last d then ((N : ℝ)⁻¹) ^ 2 else 1) * x j) ^ 2
          by_cases hj : j = Fin.last d
          · simp [hj]
          · simp only [hj, ↓reduceIte, one_mul, mul_pow]
            have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
            have hinv2 : ((N : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.2 hN_pos.le]
            nlinarith [sq_nonneg (x j)]
        have hle : ‖anisoScaleCLE d hN x‖ ≤ ‖S_N x‖ := le_of_sq_le_sq hsq (norm_nonneg _)
        have hr_le : r ≤ r₀ := div_le_self hr₀_pos.le (by linarith [show (0 : ℝ) ≤ d by positivity])
        linarith
  rwa [show (d : ℝ) * (1 / 2 - 1 / p.toReal) =
    (d : ℝ) / 2 + ((2 : ℝ) - ((d + 2 : ℕ) : ℝ)) / p.toReal by push_cast; ring]

/-- **Curvature is necessary (`2 < p < ∞`)**: subpolynomial `δ^{-ε}` `(ℓ^2, L^p)` decoupling FAILS
for flat hyperplane caps in every dimension `d ≥ 1` and every `2 < p < ∞`. -/
theorem not_bourgainDemeter_flatCap {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp₂ : 2 < p) (hp_top : p ≠ ∞) :
    ¬ (∀ ε > (0 : ℝ), ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (flatCap d N k))
        2 p ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) volume) := by
  obtain ⟨c, hc, hlow⟩ := le_decouplingConst_flatCap d hp₂ hp_top
  have hpr : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp_top).2 hp₂
  have hα : 0 < (d : ℝ) * (1 / 2 - 1 / p.toReal) :=
    mul_pos (Nat.cast_pos.2 hd) (sub_pos.2 (one_div_lt_one_div_of_lt zero_lt_two hpr))
  intro hdec
  refine not_subpolynomial_of_polynomial_lower hc hα hlow fun ε hε ↦ ?_
  obtain ⟨C, hC⟩ := hdec ε hε
  exact ⟨C, fun N hN ↦ (decouplingConst_le_iff two_ne_zero).2 (hC N hN)⟩

private lemma packetCLE_norm_le {d N : ℕ} (hN : 1 ≤ N) (k : Fin d → Fin N)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖packetCLE hN (capCoord k) x‖ ≤ 3 * ((d : ℝ) + 1) * ‖x‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN_inv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : Fin d,
      (packetCLE hN (capCoord k) x (Fin.castSucc i)) ^ 2 ≤ 9 * ‖x‖ ^ 2 := fun i ↦ by
    rw [show packetCLE hN (capCoord k) x (Fin.castSucc i) =
      (N : ℝ)⁻¹ * (x (Fin.castSucc i) + 2 * capCoord k i * x (Fin.last d)) by
        change anisoScaleCLE d hN (parabolicShearCLE (capCoord k) x) (Fin.castSucc i) = _
        rw [anisoScaleCLE_castSucc, parabolicShearCLE_castSucc]]
    have habs : |(N : ℝ)⁻¹ * (x (Fin.castSucc i) + 2 * capCoord k i * x (Fin.last d))| ≤
        3 * ‖x‖ := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hN_pos)]
      have hx1 : |x (Fin.castSucc i)| ≤ ‖x‖ := PiLp.norm_apply_le x (Fin.castSucc i)
      have hx2 : |x (Fin.last d)| ≤ ‖x‖ := PiLp.norm_apply_le x (Fin.last d)
      calc
        (N : ℝ)⁻¹ * |x (Fin.castSucc i) + 2 * capCoord k i * x (Fin.last d)|
          ≤ 1 * (|x (Fin.castSucc i)| + |2 * capCoord k i * x (Fin.last d)|) :=
              mul_le_mul hN_inv (abs_add_le _ _) (abs_nonneg _) zero_le_one
        _ ≤ 3 * ‖x‖ := by
              rw [one_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_nonneg (capCoord_bounds hN k i).1]
              nlinarith [(capCoord_bounds hN k i).2, norm_nonneg x, abs_nonneg (x (Fin.last d))]
    nlinarith [abs_nonneg ((N : ℝ)⁻¹ * (x (Fin.castSucc i) + 2 * capCoord k i * x (Fin.last d))),
      sq_abs ((N : ℝ)⁻¹ * (x (Fin.castSucc i) + 2 * capCoord k i * x (Fin.last d))), norm_nonneg x]
  have hlast : (packetCLE hN (capCoord k) x (Fin.last d)) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [show packetCLE hN (capCoord k) x (Fin.last d) = ((N : ℝ)⁻¹) ^ 2 * x (Fin.last d) by
      change anisoScaleCLE d hN (parabolicShearCLE (capCoord k) x) (Fin.last d) = _
      rw [anisoScaleCLE_last, parabolicShearCLE_last]]
    have hx2 : |x (Fin.last d)| ≤ ‖x‖ := PiLp.norm_apply_le x (Fin.last d)
    have h1 : ((N : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.2 hN_pos.le]
    have h2 : |((N : ℝ)⁻¹) ^ 2 * x (Fin.last d)| ≤ ‖x‖ := by
      rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [abs_nonneg (x (Fin.last d))]
    nlinarith [abs_nonneg (((N : ℝ)⁻¹) ^ 2 * x (Fin.last d)),
      sq_abs (((N : ℝ)⁻¹) ^ 2 * x (Fin.last d)), norm_nonneg x]
  have hsum_le : ∑ i : Fin d, (packetCLE hN (capCoord k) x (Fin.castSucc i)) ^ 2 ≤
      (d : ℝ) * (9 * ‖x‖ ^ 2) :=
    (Finset.sum_le_sum (g := fun _ ↦ 9 * ‖x‖ ^ 2) fun i _ ↦ hterm i).trans (by simp)
  nlinarith [show (0 : ℝ) ≤ d by positivity, sq_nonneg ‖x‖]

/-- **Paraboloid supercritical sharpness bound (`p > 2(d + 2) / d`)**: for every `1 ≤ d` and every
supercritical finite exponent `paraboloidCriticalExponent d < p < ∞`, the optimal `(ℓ^2, L^p)`
paraboloid decoupling constant grows at least like `c * N^{d/2 - (d + 2)/p}`. -/
theorem le_decouplingConst_paraboloidCap_supercritical {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hpp : paraboloidCriticalExponent d < p) (hp_top : p ≠ ∞) :
    ∃ c > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ENNReal.ofReal (c * (N : ℝ) ^ ((d : ℝ) / 2 - ((d + 2 : ℕ) : ℝ) / p.toReal)) ≤
        decouplingConst Finset.univ
          (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 p volume := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans ((two_lt_paraboloidCriticalExponent hd).trans hpp)).ne'
  obtain ⟨r₀, hr₀_pos, m₀, hm₀_pos, hphase⟩ := exists_radius_re_mod_mul_ge d
  let r : ℝ := r₀ / (3 * ((d : ℝ) + 1))
  have hB_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r) ≠ ∞ :=
    measure_ball_lt_top.ne
  set V₀ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r)).toReal
  have hV₀_pos : 0 < V₀ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (div_pos hr₀_pos (by positivity))).ne' hB_top
  set Mψ := (eLpNorm (⇑(stdWavePacket d)) p volume).toReal
  have hMψ_pos : 0 < Mψ := ENNReal.toReal_pos
    (stdWavePacket_eLpNorm_ne_zero d hp0) ((stdWavePacket d).memLp p volume).eLpNorm_lt_top.ne
  refine ⟨(m₀ / 2) * V₀ ^ (1 / p.toReal) / Mψ, by positivity, fun N hN ↦ ?_⟩
  have hvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r) =
      ENNReal.ofReal ((N : ℝ) ^ (0 : ℝ) * V₀) := by
    rw [Real.rpow_zero, one_mul, ENNReal.ofReal_toReal hB_top]
  have hbound := le_decouplingConst_of_coherent_packets hN hp0 hp_top paraboloidCenter
    (fun k ↦ packetCLE hN (capCoord k)) (fun k ↦ packetCLE_det hN (capCoord k))
    (fun k ↦ modPacket_mem_fourierSupportedIn_paraboloidCap hN k)
    Metric.isOpen_ball.measurableSet hV₀_pos hm₀_pos hvol hphase fun x hx k ↦ by
      have hxr : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
      refine ⟨?_, ?_⟩
      · have hak : ‖paraboloidCenter k‖ ≤ (d : ℝ) + 1 := by
          refine le_of_sq_le_sq ?_ (by positivity)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          simp only [paraboloidCenter, Fin.lastCases_last, Fin.lastCases_castSucc,
            Real.norm_eq_abs, sq_abs]
          have hsum_nn : 0 ≤ ∑ i : Fin d, (capCoord k i) ^ 2 :=
            Finset.sum_nonneg fun i _ ↦ sq_nonneg _
          nlinarith [sum_capCoord_sq_le hN k, show (0 : ℝ) ≤ d by positivity]
        calc
          |⟪x, paraboloidCenter k⟫_ℝ| ≤ ‖x‖ * ‖paraboloidCenter k‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖x‖ * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hak (norm_nonneg _)
          _ < r * (3 * ((d : ℝ) + 1)) := by nlinarith [norm_nonneg x]
          _ = r₀ := div_mul_cancel₀ r₀ (by positivity)
      · calc
          ‖packetCLE hN (capCoord k) x‖ ≤ 3 * ((d : ℝ) + 1) * ‖x‖ := packetCLE_norm_le hN k x
          _ < 3 * ((d : ℝ) + 1) * r := mul_lt_mul_of_pos_left hxr (by positivity)
          _ = r₀ := mul_div_cancel₀ r₀ (by positivity)
  rwa [show (d : ℝ) / 2 - ((d + 2 : ℕ) : ℝ) / p.toReal =
    (d : ℝ) / 2 + ((0 : ℝ) - ((d + 2 : ℕ) : ℝ)) / p.toReal by ring]

/-- **Critical exponent sharpness (`p > 2(d + 2) / d`)**: subpolynomial `δ^{-ε}` `(ℓ^2, L^p)`
paraboloid decoupling FAILS for every supercritical finite exponent `p > 2(d + 2) / d`. -/
theorem not_bourgainDemeter_paraboloidCap_supercritical {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hpp : paraboloidCriticalExponent d < p) (hp_top : p ≠ ∞) :
    ¬ (∀ ε > (0 : ℝ), ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
        2 p ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) volume) := by
  obtain ⟨c, hc, hlow⟩ := le_decouplingConst_paraboloidCap_supercritical hd hpp hp_top
  have hpr : (2 * (d + 2) : ℝ) / d < p.toReal := by
    rw [← paraboloidCriticalExponent_toReal]
    exact (ENNReal.toReal_lt_toReal (paraboloidCriticalExponent_ne_top hd) hp_top).2 hpp
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos
    (zero_lt_two.trans ((two_lt_paraboloidCriticalExponent hd).trans hpp)).ne' hp_top
  have hα : 0 < (d : ℝ) / 2 - ((d + 2 : ℕ) : ℝ) / p.toReal := by
    rw [sub_pos, div_lt_div_iff₀ hp_pos zero_lt_two]
    have hmul : (2 * (d + 2) : ℝ) < p.toReal * d := (div_lt_iff₀ (Nat.cast_pos.2 hd)).1 hpr
    push_cast; linarith
  intro hdec
  refine not_subpolynomial_of_polynomial_lower hc hα hlow fun ε hε ↦ ?_
  obtain ⟨C, hC⟩ := hdec ε hε
  exact ⟨C, fun N hN ↦ (decouplingConst_le_iff two_ne_zero).2 (hC N hN)⟩

end SharpnessCounterexamples

/-! ### Bourgain–Demeter theorem (2015) and standard corollaries -/

section BourgainDemeter

/-- **Bourgain–Demeter `ℓ^2` paraboloid decoupling theorem** (Bourgain–Demeter, Ann. of Math. 2015):
for every `d ≥ 1`, every exponent `2 ≤ p ≤ 2(d + 2) / d`, and every `ε > 0`, there exists a
constant `C : ℝ≥0` such that the scale-`N⁻¹` paraboloid caps in `ℝ^{d + 1}` satisfy `(ℓ^2, L^p)`
decoupling with constant `C * N^{2ε}` (`= C * δ^{-ε}` at `δ = N⁻²`) for all `N ≥ 1`. -/
theorem bourgainDemeter_paraboloid_decoupling {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp₂ : 2 ≤ p) (hpp : p ≤ paraboloidCriticalExponent d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
        2 p ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) volume :=
  bourgainDemeter_paraboloid_decoupling_proved hd hp₂ hpp hε

/-- Optimal `(ℓ^2, L^p)` paraboloid decoupling constant bound for `2 ≤ p ≤ 2(d + 2) / d`. -/
theorem decouplingConst_paraboloidCap_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp₂ : 2 ≤ p) (hpp : p ≤ paraboloidCriticalExponent d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      decouplingConst Finset.univ
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
        2 p volume ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) := by
  obtain ⟨C, hC⟩ := bourgainDemeter_paraboloid_decoupling hd hp₂ hpp hε
  exact ⟨C, fun N hN ↦ (decouplingConst_le_iff two_ne_zero).2 (hC N hN)⟩

/-- Critical-exponent `(ℓ^2, L^{2(d + 2)/d})` Bourgain–Demeter paraboloid decoupling. -/
theorem bourgainDemeter_paraboloid_decoupling_critical {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
        2 (paraboloidCriticalExponent d)
        ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) volume :=
  bourgainDemeter_paraboloid_decoupling hd (two_lt_paraboloidCriticalExponent hd).le le_rfl hε

/-- Planar parabola (`d = 1`, `p = 6`) Bourgain–Demeter `(ℓ^2, L^6)` decoupling. -/
theorem bourgainDemeter_parabola_decoupling_six {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun k : Fin 1 → Fin N ↦ fourierSupportedIn (paraboloidCap 1 N k))
        2 6 ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) volume :=
  paraboloidCriticalExponent_one ▸ bourgainDemeter_paraboloid_decoupling_critical le_rfl hε

/-- Three-dimensional paraboloid (`d = 2`, `p = 4`) Bourgain–Demeter `(ℓ^2, L^4)` decoupling. -/
theorem bourgainDemeter_paraboloid_decoupling_four {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun k : Fin 2 → Fin N ↦ fourierSupportedIn (paraboloidCap 2 N k))
        2 4 ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) volume :=
  paraboloidCriticalExponent_two ▸ bourgainDemeter_paraboloid_decoupling_critical (by decide) hε

/-- Monotonicity transfer of Bourgain–Demeter decoupling to `(ℓ^q, L^p)` for `0 < q ≤ 2`. -/
theorem bourgainDemeter_paraboloid_decoupling_of_exponent_le {d : ℕ} (hd : 1 ≤ d)
    {q p : ℝ≥0∞} (hq0 : 0 < q) (hq₂ : q ≤ 2)
    (hp₂ : 2 ≤ p) (hpp : p ≤ paraboloidCriticalExponent d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
        q p ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) volume := by
  obtain ⟨C, hC⟩ := bourgainDemeter_paraboloid_decoupling hd hp₂ hpp hε
  exact ⟨C, fun N hN ↦ (hC N hN).of_exponent_le hq0 hq₂⟩

/-- Reverse-Hölder `(ℓ^p, L^p)` paraboloid decoupling with factor `N^{d(1/2 - 1/p) + 2ε}`. -/
theorem bourgainDemeter_paraboloid_decoupling_lp {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp₂ : 2 ≤ p) (hpp : p ≤ paraboloidCriticalExponent d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
        p p ((C : ℝ≥0∞) * ENNReal.ofReal
          ((N : ℝ) ^ ((d : ℝ) * (1 / 2 - 1 / p.toReal) + 2 * ε))) volume := by
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top (paraboloidCriticalExponent_ne_top hd) hpp
  obtain ⟨C, hC⟩ := bourgainDemeter_paraboloid_decoupling hd hp₂ hpp hε
  refine ⟨C, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ((hC N hN).card_rpow_mul_of_exponent_le zero_lt_two hp₂ hp_top).mono_const (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  rw [← mul_assoc, mul_comm _ (C : ℝ≥0∞), mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hN_pos.le,
    ENNReal.ofReal_rpow_of_pos (pow_pos hN_pos d), ← Real.rpow_natCast,
    ← Real.rpow_mul hN_pos.le, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hN_pos]

/-- Real-exponent Bourgain–Demeter paraboloid decoupling for `2 ≤ p ≤ 2(d + 2) / d`. -/
theorem bourgainDemeter_paraboloid_decoupling_real {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp₂ : 2 ≤ p) (hpp : p ≤ (2 * (d + 2) : ℝ) / d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
        2 (ENNReal.ofReal p) ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) volume := by
  refine bourgainDemeter_paraboloid_decoupling hd ?_ ?_ hε
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hp₂
  · rw [ENNReal.ofReal_le_iff_le_toReal (paraboloidCriticalExponent_ne_top hd),
      paraboloidCriticalExponent_toReal]; exact hpp

/-- Direct `eLpNorm` inequality form of Bourgain–Demeter paraboloid decoupling. -/
theorem bourgainDemeter_paraboloid_eLpNorm_sum_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp₂ : 2 ≤ p) (hpp : p ≤ paraboloidCriticalExponent d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      ∀ f : (Fin d → Fin N) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ,
        (∀ k, MemLp (f k) p volume) →
        (∀ k, f k ∈ fourierSupportedIn (paraboloidCap d N k)) →
        eLpNorm (∑ k : Fin d → Fin N, f k) p volume ≤
          (C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) *
            finsetLpMixedNorm Finset.univ 2 p f volume := by
  obtain ⟨C, hC⟩ := bourgainDemeter_paraboloid_decoupling hd hp₂ hpp hε
  exact ⟨C, fun N hN f hf hV ↦ hC N hN f (fun k _ ↦ hf k) (fun k _ ↦ hV k)⟩

end BourgainDemeter

end MeasureTheory
