/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticCriticalSet.Doubling
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.EllipticCriticalSet.Counterexample
import PaperLib.Analysis.EllipticCriticalSet.HuangJiang
import PaperLib.Analysis.EllipticCriticalSet.Pushforward
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Topology.ContinuousOn.ClosedCover

/-!
# Planar Harmonic Functions, Odd Reflection, Conformal Pullback, and Critical Sets

This module connects harmonic functions on domains in `ℂ` with the Euclidean critical-set and
$L^2$-oscillation doubling machinery on `EuclideanSpace ℝ (Fin 2)`:

1. **Planar Euclidean bridge and disk critical-set bound**: transport across
   `Complex.orthonormalBasisOneI.repr` and a scale-independent planar disk critical-set bound.
2. **Odd Schwarz reflection across `ℝ`**: `Complex.oddReflection` preserves continuity,
   harmonicity, interior and closure-relative critical points, and conjugate $L^2$ doubling.
3. **Conformal and holomorphic pullback**: pullback of harmonicity, critical sets, and subball or
   normalized-ball $L^2$-oscillation doubling under holomorphic maps and inverses.
4. **Planar half-disk & conformal-cap bounds and Hopf nondegeneracy**: finiteness and cardinality
   bounds on half-disks and conformal caps, plus Hopf-lemma boundary derivative nonvanishing.

## Main declarations

- `Complex.harmonicOnNhd_comp_orthonormalBasisOneI_symm_iff`,
  `Complex.isWeakDivFormSolutionOn_one_of_harmonicOnNhd`,
  `Complex.image_orthonormalBasisOneI_ellipticCriticalSet`,
  `Complex.hasNormalizedBallL2DoublingOn_comp_orthonormalBasisOneI_iff`,
  `Complex.finite_ellipticCriticalSet_and_ncard_le_of_harmonicOnNhd`.
- `Complex.oddReflection`, `Complex.oddReflection_def`, `Complex.oddReflection_of_im_nonneg`,
  `Complex.oddReflection_of_im_neg`, `Complex.oddReflection_of_im_nonpos`,
  `Complex.oddReflection_conj`, `Complex.continuousOn_oddReflection`,
  `Complex.harmonicOnNhd_oddReflection`,
  `Complex.ellipticCriticalSet_oddReflection_inter_upperHalfPlane`,
  `Complex.boundaryCriticalSet_oddReflection_inter_im_nonneg`,
  `Complex.hasNormalizedBallL2DoublingOn_oddReflection_of_conjugate_doubling`,
  `Complex.setIntegral_ball_oddReflection_sq_eq_two_mul_upperHalfBall`,
  `Complex.harmonicOnNhd_oddReflection_im_mul_re`,
  `Complex.not_harmonicOnNhd_oddReflection_const_one`.
- `Complex.harmonicAt_comp_analyticAt`, `Complex.harmonicAt_comp_differentiableAt`,
  `Complex.harmonicOnNhd_comp_differentiableOn`, `Complex.harmonicOnNhd_comp_invFunOn`,
  `Complex.image_ellipticCriticalSet_comp_differentiableOn`,
  `Complex.setIntegral_ball_sub_sq_comp_le_of_bilipschitz`,
  `Complex.setIntegral_ball_sub_sq_le_comp_of_bilipschitz`,
  `Complex.hasSubballL2DoublingOn_comp_of_bilipschitz`,
  `Complex.hasNormalizedBallL2DoublingOn_comp_of_bilipschitz`.
- `Complex.finite_ellipticCriticalSet_halfBall_and_ncard_le`,
  `Complex.finite_boundaryCriticalSet_halfBall_and_ncard_le`,
  `Complex.finite_ellipticCriticalSet_conformalCap_and_ncard_le`,
  `Complex.finite_boundaryCriticalSet_conformalCap_and_ncard_le`,
  `Complex.fderiv_im_neg_of_harmonicOnNhd_im_pos`,
  `Complex.norm_deriv_pos_of_harmonicOnNhd_im_pos`.
-/

@[expose] public section

noncomputable section

namespace Complex

open ComplexConjugate Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Laplacian NNReal

section PlanarEuclideanBridge

private abbrev planarEquiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

private lemma image_planarEquiv_ball (z₀ : ℂ) (R : ℝ) :
    planarEquiv '' ball z₀ R = ball (planarEquiv z₀) R := by
  ext x; refine ⟨fun ⟨z, hz, hx⟩ ↦ hx ▸ by simpa [mem_ball, planarEquiv.dist_map] using hz,
    fun hx ↦ ⟨planarEquiv.symm x, ?_, planarEquiv.apply_symm_apply x⟩⟩
  rw [mem_ball] at hx ⊢; simpa [← planarEquiv.symm.dist_map, planarEquiv.symm_apply_apply] using hx

private lemma setIntegral_planarEquiv_symm_ball (f : ℂ → ℝ) (z : ℂ) (r : ℝ) :
    (∫ y in ball (planarEquiv z) r, f (planarEquiv.symm y)) = ∫ w in ball z r, f w := by
  have hpre : planarEquiv.symm ⁻¹' ball z r = ball (planarEquiv z) r := by
    ext y; simp only [mem_preimage, mem_ball, dist_eq_norm]
    rw [← planarEquiv.symm.norm_map (y - planarEquiv z), map_sub,
      LinearIsometryEquiv.symm_apply_apply]
  rw [← hpre, ← planarEquiv.symm.measurePreserving.setIntegral_preimage_emb
    planarEquiv.symm.toHomeomorph.measurableEmbedding f (ball z r)]

/-- Harmonicity on `U ⊆ ℂ` is equivalent to harmonicity on `planarEquiv '' U ⊆ ℝ²` of
`u ∘ planarEquiv.symm`. -/
theorem harmonicOnNhd_comp_orthonormalBasisOneI_symm_iff {u : ℂ → ℝ} {U : Set ℂ} :
    HarmonicOnNhd (u ∘ Complex.orthonormalBasisOneI.repr.symm)
        (Complex.orthonormalBasisOneI.repr '' U) ↔ HarmonicOnNhd u U := by
  have himg : planarEquiv.symm ⁻¹' U = planarEquiv '' U := by
    ext x; simp only [mem_preimage, mem_image]
    exact ⟨fun h ↦ ⟨_, h, planarEquiv.apply_symm_apply x⟩,
      fun ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ by simpa using hz⟩
  rw [← himg]; exact TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff planarEquiv.symm

/-- Any `u : ℂ → ℝ` harmonic on open `U ⊆ ℂ` transports via `orthonormalBasisOneI.repr` to a weak
solution of `div(I₂ ∇v) = 0` on `planarEquiv '' U`. -/
theorem isWeakDivFormSolutionOn_one_of_harmonicOnNhd {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hu : HarmonicOnNhd u U) :
    IsWeakDivFormSolutionOn (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (u ∘ Complex.orthonormalBasisOneI.repr.symm)
      (Complex.orthonormalBasisOneI.repr '' U) := by
  have hharm := harmonicOnNhd_comp_orthonormalBasisOneI_symm_iff.mpr hu
  refine isWeakDivFormSolutionOn_one_of_laplacian_eq_zero
    (planarEquiv.toHomeomorph.isOpenMap U hU) hharm.contDiffOn fun x hx ↦ ?_
  have hx_lap : Δ (u ∘ planarEquiv.symm) x = 0 := (hharm x hx).2.eq_of_nhds
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (u ∘ planarEquiv.symm)) x :=
    ((hharm x hx).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsum := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
    (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff
  simp only [EuclideanSpace.basisFun_apply] at hsum; rw [← hsum, hx_lap]

/-- Pushforward of the interior critical set from `ℂ` to `ℝ²` along `orthonormalBasisOneI.repr`. -/
theorem image_orthonormalBasisOneI_ellipticCriticalSet (u : ℂ → ℝ) (U : Set ℂ) :
    Complex.orthonormalBasisOneI.repr '' ellipticCriticalSet u U =
      ellipticCriticalSet (u ∘ Complex.orthonormalBasisOneI.repr.symm)
        (Complex.orthonormalBasisOneI.repr '' U) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := planarEquiv.symm.toContinuousLinearMap
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩; refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    by_cases hdu : DifferentiableAt ℝ u z
    · have hdu' : DifferentiableAt ℝ u (planarEquiv.symm (planarEquiv z)) := by simpa using hdu
      have hfd := (hdu'.hasFDerivAt.comp (planarEquiv z) L.hasFDerivAt).fderiv
      rw [planarEquiv.symm_apply_apply] at hfd; rw [hfd, hz.2, ContinuousLinearMap.zero_comp]
    · refine fderiv_zero_of_not_differentiableAt fun hc ↦ hdu ?_
      have hc' := hc.comp z planarEquiv.toContinuousLinearMap.differentiableAt
      rwa [show (u ∘ planarEquiv.symm) ∘ planarEquiv = u by ext w; simp] at hc'
  · rintro ⟨⟨z, hzU, rfl⟩, hx0⟩; refine ⟨z, ⟨hzU, ?_⟩, rfl⟩
    by_cases hdu : DifferentiableAt ℝ u z
    · have hdu' : DifferentiableAt ℝ u (planarEquiv.symm (planarEquiv z)) := by simpa using hdu
      have hfd := (hdu'.hasFDerivAt.comp (planarEquiv z) L.hasFDerivAt).fderiv
      rw [planarEquiv.symm_apply_apply, hx0] at hfd
      ext v; simpa [L] using (DFunLike.congr_fun hfd (planarEquiv v)).symm
    · exact fderiv_zero_of_not_differentiableAt hdu

/-- Equivalence between `HasNormalizedBallL2DoublingOn` for `u ∘ planarEquiv.symm` and direct
`ℂ`-ball $L^2$-oscillation doubling of `u` at `(z₀, r₀)` with parameter `N₀`. -/
theorem hasNormalizedBallL2DoublingOn_comp_orthonormalBasisOneI_iff
    {u : ℂ → ℝ} {z₀ : ℂ} {r₀ N₀ : ℝ} :
    HasNormalizedBallL2DoublingOn (u ∘ Complex.orthonormalBasisOneI.repr.symm)
        (Complex.orthonormalBasisOneI.repr z₀) r₀ N₀ ↔
      0 < r₀ ∧ 0 ≤ N₀ ∧ ∀ z ∈ ball z₀ (2 * r₀), ∀ r ∈ Ioo 0 r₀,
        (∫ w in ball z (2 * r), (u w - u z) ^ 2) ≤
          (2 : ℝ) ^ (2 + 2 * N₀) * ∫ w in ball z r, (u w - u z) ^ 2 := by
  have hint_eq : ∀ (z : ℂ) (r : ℝ),
      (∫ y in ball (planarEquiv z) r,
        ((u ∘ planarEquiv.symm) y - (u ∘ planarEquiv.symm) (planarEquiv z)) ^ 2) =
      ∫ w in ball z r, (u w - u z) ^ 2 := fun z r ↦ by
    simpa [Function.comp_apply] using
      setIntegral_planarEquiv_symm_ball (fun w ↦ (u w - u z) ^ 2) z r
  rw [hasNormalizedBallL2DoublingOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h z hz r hr ↦ ?_, fun h x hx r hr ↦ ?_⟩
  · have hstep := h (planarEquiv z) (by simpa [mem_ball, planarEquiv.dist_map] using hz) r hr
    rw [hint_eq z (2 * r), hint_eq z r] at hstep; simpa [Nat.cast_ofNat] using hstep
  · obtain ⟨z, rfl⟩ := planarEquiv.surjective x
    have hstep := h z (by simpa [mem_ball, planarEquiv.dist_map] using hx) r hr
    rw [← hint_eq z (2 * r), ← hint_eq z r] at hstep; simpa [Nat.cast_ofNat] using hstep

/-- **Planar harmonic disk critical-set cardinality bound**: for `N₀ ≥ 0`, there exists `C > 0`
such that any non-constant harmonic `u` on `ball z₀ (4 * r₀)` (`r₀ > 0`) with $L^2$-oscillation
doubling `N₀` has `(ellipticCriticalSet u (ball z₀ (4 * r₀)) ∩ ball z₀ r₀).ncard ≤ ⌊C⌋₊`. -/
theorem finite_ellipticCriticalSet_and_ncard_le_of_harmonicOnNhd {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z₀ : ℂ) {r₀ : ℝ} (u : ℂ → ℝ), 0 < r₀ →
      HarmonicOnNhd u (ball z₀ (4 * r₀)) →
      HasNormalizedBallL2DoublingOn (u ∘ Complex.orthonormalBasisOneI.repr.symm)
        (Complex.orthonormalBasisOneI.repr z₀) r₀ N₀ →
      (∃ z ∈ ball z₀ (4 * r₀), ∃ w ∈ ball z₀ (4 * r₀), u z ≠ u w) →
      (ellipticCriticalSet u (ball z₀ (4 * r₀)) ∩ ball z₀ r₀).Finite ∧
        (ellipticCriticalSet u (ball z₀ (4 * r₀)) ∩ ball z₀ r₀).ncard ≤ ⌊C⌋₊ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.Analysis.EllipticCriticalSet.exists_scaleNorm_ball_criticalSet_bound (d := 2) le_rfl
    zero_lt_one le_rfl zero_lt_one le_rfl le_rfl hN₀
  refine ⟨C, hC_pos, fun z₀ r₀ u hr₀ hu hdoub ⟨z₁, hz₁, z₂, hz₂, hne⟩ ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := planarEquiv z₀
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := u ∘ planarEquiv.symm
  have hsol : IsWeakDivFormSolutionOn (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) v
      (ball x₀ (4 * r₀)) := by
    rw [← image_planarEquiv_ball z₀ (4 * r₀)]
    exact isWeakDivFormSolutionOn_one_of_harmonicOnNhd isOpen_ball hu
  have hnc_v : ∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), v x ≠ v y :=
    ⟨planarEquiv z₁, by simpa [x₀, mem_ball, planarEquiv.dist_map] using hz₁,
      planarEquiv z₂, by simpa [x₀, mem_ball, planarEquiv.dist_map] using hz₂,
      by simpa [v] using hne⟩
  have hhol : HasHolderMatrixBound 1 (0 * (r₀ ^ (1 : ℝ))⁻¹)
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (ball x₀ (4 * r₀)) := by
    rw [zero_mul]; exact hasHolderMatrixBound_const zero_lt_one le_rfl 1 (ball x₀ (4 * r₀))
  have hmeas := hC x₀ r₀ hr₀ (fun _ ↦ 1) v
    (isUniformlyEllipticMatrixField_one 2 (ball x₀ (4 * r₀))) hhol hsol hdoub hnc_v
  rw [show r₀ ^ ((2 : ℕ) - 2 : ℝ) = 1 by simp, mul_one] at hmeas
  obtain ⟨hfin_euc, hcard_euc⟩ := finite_and_ncard_le_of_hausdorffMeasure_planar_le hC_pos.le hmeas
  have himg : planarEquiv '' (ellipticCriticalSet u (ball z₀ (4 * r₀)) ∩ ball z₀ r₀) =
      ellipticCriticalSet v (ball x₀ (4 * r₀)) ∩ ball x₀ r₀ := by
    rw [Set.image_inter planarEquiv.injective, image_orthonormalBasisOneI_ellipticCriticalSet,
      image_planarEquiv_ball z₀ (4 * r₀), image_planarEquiv_ball z₀ r₀]
  refine ⟨Set.Finite.of_finite_image (himg ▸ hfin_euc) planarEquiv.injective.injOn, ?_⟩
  rwa [← Set.ncard_image_of_injective _ planarEquiv.injective, himg]

end PlanarEuclideanBridge

section OddSchwarzReflection

/-- Odd Schwarz reflection of `u : ℂ → ℝ` across `ℝ`: `u z` on `{0 ≤ z.im}` and `-u (conj z)` on
`{z.im < 0}`. -/
def oddReflection (u : ℂ → ℝ) (z : ℂ) : ℝ := if 0 ≤ z.im then u z else -u (conj z)

/-- Definitional equality for `Complex.oddReflection`. -/
theorem oddReflection_def (u : ℂ → ℝ) (z : ℂ) :
    oddReflection u z = if 0 ≤ z.im then u z else -u (conj z) := rfl

/-- On `{0 ≤ z.im}`, `oddReflection u z = u z`. -/
@[simp, grind =]
theorem oddReflection_of_im_nonneg {u : ℂ → ℝ} {z : ℂ} (hz : 0 ≤ z.im) :
    oddReflection u z = u z := by rw [oddReflection_def, ite_eq_left hz]

/-- On `{z.im < 0}`, `oddReflection u z = -u (conj z)`. -/
@[simp, grind =]
theorem oddReflection_of_im_neg {u : ℂ → ℝ} {z : ℂ} (hz : z.im < 0) :
    oddReflection u z = -u (conj z) := by rw [oddReflection_def, ite_eq_right (not_le.mpr hz)]

/-- On `{z.im ≤ 0}`, if `u` vanishes when `z.im = 0`, then `oddReflection u z = -u (conj z)`. -/
theorem oddReflection_of_im_nonpos {u : ℂ → ℝ} {z : ℂ} (hz : z.im ≤ 0)
    (hzero : z.im = 0 → u z = 0) : oddReflection u z = -u (conj z) := by
  rcases lt_or_eq_of_le hz with hlt | h0
  · exact oddReflection_of_im_neg hlt
  · rw [oddReflection_of_im_nonneg h0.ge, conj_eq_iff_im.mpr h0, hzero h0, neg_zero]

/-- Antisymmetry of `oddReflection u` under complex conjugation when `u z = 0` on `z.im = 0`. -/
theorem oddReflection_conj {u : ℂ → ℝ} {z : ℂ} (hzero : z.im = 0 → u z = 0) :
    oddReflection u (conj z) = -oddReflection u z := by
  rcases lt_trichotomy z.im 0 with hlt | h0 | hgt
  · rw [oddReflection_of_im_neg hlt, oddReflection_of_im_nonneg (by simpa using hlt.le), neg_neg]
  · rw [conj_eq_iff_im.mpr h0, oddReflection_of_im_nonneg h0.ge, hzero h0, neg_zero]
  · rw [oddReflection_of_im_nonneg hgt.le, oddReflection_of_im_neg (by simpa using hgt), conj_conj]

private lemma mapsTo_conj_ball_of_im_zero {z₀ : ℂ} (hz₀ : z₀.im = 0) (r : ℝ) :
    MapsTo conj (ball z₀ r) (ball z₀ r) := fun w hw ↦ by
  rwa [mem_ball, ← Complex.conj_eq_iff_im.mpr hz₀, dist_conj_conj]

/-- Continuity of `oddReflection u` on a conjugation-symmetric open set `U ⊆ ℂ` when `u` is
continuous on `{0 ≤ z.im} ∩ U` and vanishes on `{z.im = 0} ∩ U`. -/
theorem continuousOn_oddReflection {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : MapsTo conj U U) (hu_cont : ContinuousOn u ({z | 0 ≤ z.im} ∩ U))
    (hu_zero : ∀ z ∈ U, z.im = 0 → u z = 0) : ContinuousOn (oddReflection u) U := by
  rw [hU.continuousOn_iff]; intro z hzU
  have h1 : 0 ≤ z.im → ContinuousWithinAt (oddReflection u) {w | 0 ≤ w.im} z := fun hz ↦
    ((continuousWithinAt_inter (hU.mem_nhds hzU)).mp (hu_cont z ⟨hz, hzU⟩)).congr
      (fun w hw ↦ oddReflection_of_im_nonneg hw) (oddReflection_of_im_nonneg hz)
  have h2 : z.im ≤ 0 → ContinuousWithinAt (oddReflection u) {w | w.im ≤ 0} z := fun hz ↦ by
    have hu_conj : ContinuousWithinAt (fun w ↦ -u (conj w)) ({w | w.im ≤ 0} ∩ U) z :=
      (hu_cont (conj z) ⟨by simpa using hz, hUc hzU⟩).neg.comp continuous_conj.continuousWithinAt
        fun w hw ↦ ⟨by simpa using hw.1, hUc hw.2⟩
    rw [continuousWithinAt_inter (hU.mem_nhds hzU)] at hu_conj
    refine hu_conj.congr_of_eventuallyEq ?_ (oddReflection_of_im_nonpos hz (hu_zero z hzU))
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (hU.mem_nhds hzU)] with w hw_le hwU
    exact oddReflection_of_im_nonpos hw_le (hu_zero w hwU)
  exact TauCeti.continuousAt_of_isClosed_of_union_eq_univ
    (isClosed_le continuous_const continuous_im) (isClosed_le continuous_im continuous_const)
    (eq_univ_of_forall fun w ↦ le_total 0 w.im) h1 h2

private lemma volume_setOf_im_eq_zero : (volume : Measure ℂ) {z : ℂ | z.im = 0} = 0 := by
  let S : Submodule ℝ ℂ := LinearMap.ker Complex.imCLM.toLinearMap
  have hS_ne : S ≠ ⊤ := fun htop ↦ by have h : I ∈ S := htop ▸ Submodule.mem_top; simp [S] at h
  rw [show {z : ℂ | z.im = 0} = (S : Set ℂ) by ext z; simp [S]]
  exact Measure.addHaar_submodule volume S hS_ne

private lemma measurePreserving_conj : MeasurePreserving (conj : ℂ → ℂ) volume volume :=
  Complex.conjLIE.measurePreserving

/-- **Odd Schwarz reflection principle for planar harmonic functions**: if `U ⊆ ℂ` is open and
conjugation-symmetric, `u` is continuous on `{0 ≤ z.im} ∩ U`, harmonic on `{0 < z.im} ∩ U`, and
vanishes on `{z.im = 0} ∩ U`, then `oddReflection u` is harmonic on `U`. -/
theorem harmonicOnNhd_oddReflection {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : MapsTo conj U U) (hu_cont : ContinuousOn u ({z | 0 ≤ z.im} ∩ U))
    (hu_harm : HarmonicOnNhd u ({z | 0 < z.im} ∩ U))
    (hu_zero : ∀ z ∈ U, z.im = 0 → u z = 0) : HarmonicOnNhd (oddReflection u) U := by
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) hU
    (continuousOn_oddReflection hU hUc hu_cont hu_zero) fun z hzU ↦ ?_
  rcases lt_trichotomy z.im 0 with hz_neg | hz_zero | hz_pos
  · have hopen : IsOpen ({w : ℂ | w.im < 0} ∩ U) :=
      (isOpen_lt continuous_im continuous_const).inter hU
    have hharm_neg : HarmonicOnNhd (oddReflection u) ({w : ℂ | w.im < 0} ∩ U) := by
      have hpre : Complex.conjLIE ⁻¹' ({w : ℂ | 0 < w.im} ∩ U) = {w : ℂ | w.im < 0} ∩ U := by
        ext w; simp only [mem_preimage, Complex.conjLIE_apply, mem_inter_iff, Set.mem_ofPred_eq,
          Complex.conj_im, neg_pos]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa using hUc h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hUc h2⟩⟩
      have hc : HarmonicOnNhd (u ∘ Complex.conjLIE) ({w : ℂ | w.im < 0} ∩ U) := by
        rw [← hpre]
        exact (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff
          Complex.conjLIE).mpr hu_harm
      intro w hw
      exact (harmonicAt_congr_nhds <| eventually_of_mem (hopen.mem_nhds hw) fun y hy ↦
        oddReflection_of_im_neg hy.1).mpr (hc w hw).neg
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen z ⟨hz_neg, hzU⟩
    refine (eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun r hr ↦ ?_).frequently
    exact HarmonicOnNhd.setAverage_ball_eq
      (hharm_neg.mono ((closedBall_subset_ball hr.2).trans hr₀_sub)) hr.1
  · obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU z hzU
    refine (eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun r hr ↦ ?_).frequently
    have hball_sub : ball z r ⊆ U := (ball_subset_ball hr.2.le).trans hr₀_sub
    have hconj_ball : conj ⁻¹' ball z r = ball z r := by
      ext w; rw [mem_preimage, mem_ball, mem_ball, ← dist_conj_conj w z,
        Complex.conj_eq_iff_im.mpr hz_zero]
    have hint_neg : (∫ w in ball z r, oddReflection u (conj w)) =
        -∫ w in ball z r, oddReflection u w := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_ball fun w hw ↦
        oddReflection_conj (hu_zero w (hball_sub hw))
    have hint_conj : (∫ w in ball z r, oddReflection u (conj w)) =
        ∫ w in ball z r, oddReflection u w := by
      simpa [hconj_ball] using measurePreserving_conj.setIntegral_preimage_emb
        Complex.conjLIE.toHomeomorph.measurableEmbedding (oddReflection u) (ball z r)
    have hint0 : (∫ w in ball z r, oddReflection u w) = 0 := by linarith
    rw [setAverage_eq, hint0, smul_zero, oddReflection_of_im_nonneg hz_zero.ge,
      hu_zero z hzU hz_zero]
  · have hopen : IsOpen ({w : ℂ | 0 < w.im} ∩ U) :=
      (isOpen_lt continuous_const continuous_im).inter hU
    have hharm_pos : HarmonicOnNhd (oddReflection u) ({w : ℂ | 0 < w.im} ∩ U) := fun w hw ↦
      (harmonicAt_congr_nhds <| eventually_of_mem (hopen.mem_nhds hw) fun y hy ↦
        oddReflection_of_im_nonneg hy.1.le).mpr (hu_harm w hw)
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen z ⟨hz_pos, hzU⟩
    refine (eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun r hr ↦ ?_).frequently
    exact HarmonicOnNhd.setAverage_ball_eq
      (hharm_pos.mono ((closedBall_subset_ball hr.2).trans hr₀_sub)) hr.1

/-- On `{0 < z.im}`, the interior critical set of `oddReflection u` coincides with that of `u`. -/
theorem ellipticCriticalSet_oddReflection_inter_upperHalfPlane (u : ℂ → ℝ) (U : Set ℂ) :
    ellipticCriticalSet (oddReflection u) U ∩ {z : ℂ | 0 < z.im} =
      ellipticCriticalSet u U ∩ {z : ℂ | 0 < z.im} := by
  ext z
  refine ⟨fun ⟨⟨hzU, hfd⟩, hz_pos⟩ ↦ ⟨⟨hzU, ?_⟩, hz_pos⟩,
      fun ⟨⟨hzU, hfd⟩, hz_pos⟩ ↦ ⟨⟨hzU, ?_⟩, hz_pos⟩⟩ <;>
    have hev : oddReflection u =ᶠ[𝓝 z] u :=
      eventually_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds hz_pos)
        fun w hw ↦ oddReflection_of_im_nonneg hw.le
  · rwa [hev.fderiv_eq] at hfd
  · rwa [← hev.fderiv_eq] at hfd

/-- Every closure-relative critical point of `u` on `closure ({0 < z.im} ∩ U)` lying in
`{0 ≤ z.im} ∩ U` is an interior critical point of `oddReflection u` on `U`. -/
theorem boundaryCriticalSet_oddReflection_inter_im_nonneg {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : MapsTo conj U U) (hu_cont : ContinuousOn u ({z | 0 ≤ z.im} ∩ U))
    (hu_harm : HarmonicOnNhd u ({z | 0 < z.im} ∩ U))
    (hu_zero : ∀ z ∈ U, z.im = 0 → u z = 0) :
    boundaryCriticalSet u ({z : ℂ | 0 < z.im} ∩ U) ∩ ({z : ℂ | 0 ≤ z.im} ∩ U) ⊆
      ellipticCriticalSet (oddReflection u) U := by
  rintro z ⟨hz_bdy, hz_im, hzU⟩; refine ⟨hzU, ?_⟩
  have hdiff : DifferentiableAt ℝ (oddReflection u) z :=
    ((harmonicOnNhd_oddReflection hU hUc hu_cont hu_harm hu_zero z hzU).1.differentiableAt
      two_ne_zero)
  have hsub : {w : ℂ | 0 ≤ w.im} ∩ U ⊆ closure ({w : ℂ | 0 < w.im} ∩ U) := fun w hw ↦ by
    rw [inter_comm]; exact hU.inter_closure ⟨hw.2, by rw [closure_setOfPred_lt_im]; exact hw.1⟩
  have huniq : UniqueDiffWithinAt ℝ ({w : ℂ | 0 ≤ w.im} ∩ U) z :=
    ((TauCeti.uniqueDiffOn_setOfPred_le_im 0).inter hU) z ⟨hz_im, hzU⟩
  have heq_on : EqOn u (oddReflection u) ({w : ℂ | 0 ≤ w.im} ∩ U) := fun w hw ↦
    (oddReflection_of_im_nonneg hw.1).symm
  have hu_hfd := hdiff.hasFDerivAt.hasFDerivWithinAt.congr heq_on (heq_on ⟨hz_im, hzU⟩)
  have hcl_nhds : closure ({w : ℂ | 0 < w.im} ∩ U) =ᶠ[𝓝 z] ({w : ℂ | 0 ≤ w.im} ∩ U) := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    have hcl_sub : closure ({y : ℂ | 0 < y.im} ∩ U) ⊆ {y : ℂ | 0 ≤ y.im} :=
      closure_minimal (inter_subset_left.trans (ofPred_subset_ofPred.mpr fun _ h ↦ h.le))
        (isClosed_le continuous_const continuous_im)
    exact ⟨fun hmem ↦ ⟨hcl_sub hmem, hw⟩, fun hmem ↦ hsub ⟨hmem.1, hw⟩⟩
  rw [← hu_hfd.fderivWithin huniq, ← fderivWithin_congr_set hcl_nhds, hz_bdy.2]

/-- **Conjugate-symmetric doubling transfer for `oddReflection`**: if `z₀.im = 0`, `r₀ > 0`,
`N₀ ≥ 0`, `u` vanishes on `{z.im = 0} ∩ ball z₀ (4 * r₀)`, and `oddReflection u` satisfies
subball $L^2$-oscillation doubling at every center `w ∈ ball z₀ (2 * r₀)` with `0 ≤ w.im`, then
`oddReflection u` satisfies `HasNormalizedBallL2DoublingOn` on the full ball. -/
theorem hasNormalizedBallL2DoublingOn_oddReflection_of_conjugate_doubling
    {u : ℂ → ℝ} {z₀ : ℂ} {r₀ N₀ : ℝ} (hz₀ : z₀.im = 0) (hr₀ : 0 < r₀) (hN₀ : 0 ≤ N₀)
    (hu_zero : ∀ z ∈ ball z₀ (4 * r₀), z.im = 0 → u z = 0)
    (hdoub : ∀ w ∈ ball z₀ (2 * r₀), 0 ≤ w.im → ∀ r ∈ Ioo 0 r₀,
      (∫ y in ball w (2 * r), (oddReflection u y - oddReflection u w) ^ 2) ≤
        (2 : ℝ) ^ (2 + 2 * N₀) *
          ∫ y in ball w r, (oddReflection u y - oddReflection u w) ^ 2) :
    HasNormalizedBallL2DoublingOn (oddReflection u ∘ Complex.orthonormalBasisOneI.repr.symm)
      (Complex.orthonormalBasisOneI.repr z₀) r₀ N₀ := by
  rw [hasNormalizedBallL2DoublingOn_comp_orthonormalBasisOneI_iff]
  refine ⟨hr₀, hN₀, fun w hw r hr ↦ ?_⟩
  by_cases hw_im : 0 ≤ w.im
  · exact hdoub w hw hw_im r hr
  · push Not at hw_im
    have hc_step := hdoub (conj w) (mapsTo_conj_ball_of_im_zero hz₀ (2 * r₀) hw)
      (by simpa using hw_im.le) r hr
    have hint_conj : ∀ ρ : ℝ, ρ < 2 * r₀ →
        (∫ y in ball (conj w) ρ, (oddReflection u y - oddReflection u (conj w)) ^ 2) =
        ∫ y in ball w ρ, (oddReflection u y - oddReflection u w) ^ 2 := fun ρ hρ_lt ↦ by
      have hsub : ball w ρ ⊆ ball z₀ (4 * r₀) := fun y hy ↦ by
        rw [mem_ball] at hw hy ⊢; linarith [dist_triangle y w z₀]
      have hpre : conj ⁻¹' ball (conj w) ρ = ball w ρ := by
        ext y; rw [mem_preimage, mem_ball, mem_ball, dist_conj_conj]
      have hmeas := measurePreserving_conj.setIntegral_preimage_emb
        Complex.conjLIE.toHomeomorph.measurableEmbedding
        (fun y ↦ (oddReflection u y - oddReflection u (conj w)) ^ 2) (ball (conj w) ρ)
      rw [hpre] at hmeas; rw [← hmeas]
      refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      rw [oddReflection_conj (hu_zero y (hsub hy)),
        oddReflection_conj (fun h ↦ absurd h hw_im.ne)]; ring
    rwa [hint_conj (2 * r) (by linarith [hr.2]), hint_conj r (by linarith [hr.2, hr.1])] at hc_step

/-- At any center `z₀` on `ℝ` (`z₀.im = 0`), the full-ball $L^2$ norm of `oddReflection u` on
`ball z₀ r` is twice its integral on `ball z₀ r ∩ {w | 0 < w.im}`. -/
theorem setIntegral_ball_oddReflection_sq_eq_two_mul_upperHalfBall
    {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ} (hz₀ : z₀.im = 0)
    (hint : IntegrableOn (fun y ↦ (u y) ^ 2) (ball z₀ r ∩ {w : ℂ | 0 < w.im}) volume) :
    (∫ y in ball z₀ r, (oddReflection u y) ^ 2) =
      2 * ∫ y in ball z₀ r ∩ {w : ℂ | 0 < w.im}, (u y) ^ 2 := by
  let Upos : Set ℂ := ball z₀ r ∩ {w : ℂ | 0 < w.im}
  let Uneg : Set ℂ := ball z₀ r ∩ {w : ℂ | w.im < 0}
  have hdisj : Disjoint Upos Uneg := Set.disjoint_left.mpr fun w h1 h2 ↦ by
    have hp : 0 < w.im := h1.2; have hn : w.im < 0 := h2.2; linarith
  have hmeas_pos : MeasurableSet Upos :=
    measurableSet_ball.inter (isOpen_lt continuous_const continuous_im).measurableSet
  have hmeas_neg : MeasurableSet Uneg :=
    measurableSet_ball.inter (isOpen_lt continuous_im continuous_const).measurableSet
  have hpre_neg : conj ⁻¹' Upos = Uneg := by
    ext w; simp only [Upos, Uneg, mem_preimage, mem_inter_iff, mem_ball, Set.mem_ofPred_eq,
      Complex.conj_im, neg_pos]
    have hcz : conj z₀ = z₀ := Complex.conj_eq_iff_im.mpr hz₀
    exact ⟨fun ⟨hw, hi⟩ ↦ ⟨by rwa [← hcz, dist_conj_conj] at hw, hi⟩,
      fun ⟨hw, hi⟩ ↦ ⟨by rwa [← hcz, dist_conj_conj], hi⟩⟩
  have hconj_eq : EqOn (fun y ↦ (oddReflection u y) ^ 2) (fun y ↦ (u (conj y)) ^ 2) Uneg :=
    fun y hy ↦ by simp [oddReflection_of_im_neg hy.2]
  have hneg_int : (∫ y in Uneg, (oddReflection u y) ^ 2) = ∫ y in Upos, (u y) ^ 2 := by
    rw [setIntegral_congr_fun hmeas_neg hconj_eq, ← hpre_neg]
    simpa using measurePreserving_conj.setIntegral_preimage_emb
      Complex.conjLIE.toHomeomorph.measurableEmbedding (fun y ↦ (u y) ^ 2) Upos
  have hint_neg : IntegrableOn (fun y ↦ (oddReflection u y) ^ 2) Uneg volume := by
    have hc : IntegrableOn (fun y ↦ (u (conj y)) ^ 2) (conj ⁻¹' Upos) volume :=
      (measurePreserving_conj.integrableOn_comp_preimage
        Complex.conjLIE.toHomeomorph.measurableEmbedding).mpr hint
    rw [hpre_neg] at hc; exact hc.congr_fun hconj_eq.symm hmeas_neg
  have hpos_eq : (∫ y in Upos, (oddReflection u y) ^ 2) = ∫ y in Upos, (u y) ^ 2 :=
    setIntegral_congr_fun hmeas_pos fun y hy ↦ by simp [oddReflection_of_im_nonneg hy.2.le]
  have hint_pos : IntegrableOn (fun y ↦ (oddReflection u y) ^ 2) Upos volume :=
    hint.congr_fun (fun y hy ↦ by simp [oddReflection_of_im_nonneg hy.2.le]) hmeas_pos
  have hae_eq : (ball z₀ r : Set ℂ) =ᵐ[volume] Upos ∪ Uneg := by
    have hdiff : (ball z₀ r \ (Upos ∪ Uneg)) ⊆ {w : ℂ | w.im = 0} := fun w ⟨hw, hnot⟩ ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inr ⟨hw, hlt⟩)
      · exact hnot (Or.inl ⟨hw, hgt⟩)
    have hsub : Upos ∪ Uneg ⊆ ball z₀ r := union_subset inter_subset_left inter_subset_left
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null hdiff volume_setOf_im_eq_zero,
      measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp)⟩
  rw [setIntegral_congr_set hae_eq,
    setIntegral_union hdisj hmeas_neg hint_pos hint_neg, hpos_eq, hneg_int, two_mul]

/-- Active positive witness for `oddReflection`: `u(z) = (z ^ 2).im` (`= 2 * z.re * z.im`) vanishes
on `ℝ`, equals its own `oddReflection`, is harmonic on `ℂ`, and has critical set `{0}`. -/
theorem harmonicOnNhd_oddReflection_im_mul_re :
    let u : ℂ → ℝ := fun z ↦ (z ^ 2).im
    oddReflection u = u ∧ HarmonicOnNhd (oddReflection u) univ ∧
      ellipticCriticalSet (oddReflection u) univ = {0} := by
  intro u
  have hu_eq : ∀ z : ℂ, u z = 2 * z.re * z.im := fun z ↦ by simp [u, sq, Complex.mul_im]; ring
  have hodd : oddReflection u = u := by
    ext z; by_cases hz : 0 ≤ z.im
    · exact oddReflection_of_im_nonneg hz
    · push Not at hz; rw [oddReflection_of_im_neg hz, hu_eq (conj z), hu_eq z]; simp
  have hharm : HarmonicOnNhd u univ := fun z _ ↦ AnalyticAt.harmonicAt_im (analyticAt_id.pow 2)
  refine ⟨hodd, hodd.symm ▸ hharm, ?_⟩
  rw [hodd]; ext z
  simp only [mem_ellipticCriticalSet_iff, mem_univ, true_and, mem_singleton_iff]
  have hd : HasFDerivAt u ((2 * z.im) • Complex.reCLM + (2 * z.re) • Complex.imCLM) z := by
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    refine (Complex.imCLM.hasFDerivAt.comp z hsq.complexToReal_fderiv).congr_fderiv ?_
    ext v; simp [Complex.mul_im]; ring
  rw [hd.fderiv]; refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; ext v; simp⟩
  have h1 : 2 * z.im = 0 := by simpa using DFunLike.congr_fun h0 1
  have hI : 2 * z.re = 0 := by simpa using DFunLike.congr_fun h0 I
  exact Complex.ext (by simp; linarith) (by simp; linarith)

/-- Sharpness counterexample for `harmonicOnNhd_oddReflection`: without `u = 0` on `{z.im = 0}`,
`oddReflection (fun _ ↦ 1)` fails to be harmonic on `ball (0 : ℂ) 1`. -/
theorem not_harmonicOnNhd_oddReflection_const_one :
    ¬ HarmonicOnNhd (oddReflection (fun _ : ℂ ↦ (1 : ℝ))) (ball (0 : ℂ) 1) := by
  intro hharm
  have hcont : ContinuousAt (oddReflection (fun _ : ℂ ↦ (1 : ℝ))) 0 :=
    (hharm 0 (mem_ball_self zero_lt_one)).1.continuousAt
  let a : ℕ → ℝ := fun n ↦ -(((n : ℝ) + 1)⁻¹)
  let seq : ℕ → ℂ := fun n ↦ (a n) • I
  have hseq : Tendsto seq atTop (𝓝 0) := by
    have ha : Tendsto a atTop (𝓝 0) := by
      simpa [a, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    simpa [seq] using ha.smul_const I
  have hlim := hcont.tendsto.comp hseq
  have hval : (oddReflection (fun _ : ℂ ↦ (1 : ℝ)) ∘ seq) = fun _ : ℕ ↦ (-1 : ℝ) := by
    ext n
    have him : (seq n).im < 0 := by
      have ha_neg : a n < 0 := neg_lt_zero.mpr (by positivity)
      simpa [seq] using ha_neg
    exact oddReflection_of_im_neg him
  rw [hval, oddReflection_of_im_nonneg (by simp : (0 : ℝ) ≤ (0 : ℂ).im)] at hlim
  have heq : (-1 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at heq

end OddSchwarzReflection

section HolomorphicPullback

/-- Pointwise pullback of harmonicity under a complex-analytic map `g : ℂ → ℂ`. -/
theorem harmonicAt_comp_analyticAt {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hu : HarmonicAt u (g z)) (hg : AnalyticAt ℂ g z) : HarmonicAt (u ∘ g) z := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) (g z) hu
  obtain ⟨F, hFa, hFre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hru
  exact (harmonicAt_congr_nhds <| eventually_of_mem
    (hg.continuousAt.preimage_mem_nhds (ball_mem_nhds (g z) hr)) fun _ hw ↦ hFre hw).1
    (AnalyticAt.harmonicAt_re ((hFa (g z) (mem_ball_self hr)).comp hg))

/-- Pointwise pullback of harmonicity on open `U ⊆ ℂ` under `DifferentiableOn ℂ Φ U`. -/
theorem harmonicAt_comp_differentiableAt {u : ℂ → ℝ} {Φ : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hz : z ∈ U) (hΦ : DifferentiableOn ℂ Φ U) (hu : HarmonicAt u (Φ z)) :
    HarmonicAt (u ∘ Φ) z :=
  harmonicAt_comp_analyticAt hu (hΦ.analyticAt (hU.mem_nhds hz))

/-- Holomorphic pullback of `HarmonicOnNhd`: if `Φ` is holomorphic on open `U ⊆ ℂ` and maps `U`
into `V`, and `u` is harmonic on `V`, then `u ∘ Φ` is harmonic on `U`. -/
theorem harmonicOnNhd_comp_differentiableOn {u : ℂ → ℝ} {Φ : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (hmaps : MapsTo Φ U V)
    (hu : HarmonicOnNhd u V) : HarmonicOnNhd (u ∘ Φ) U :=
  fun z hz ↦ harmonicAt_comp_differentiableAt hU hz hΦ (hu (Φ z) (hmaps hz))

/-- Pushforward of `HarmonicOnNhd` along `Function.invFunOn Φ U` of an injective holomorphic map
`Φ` on open `U ⊆ ℂ`: `u ∘ Function.invFunOn Φ U` is harmonic on `Φ '' U`. -/
theorem harmonicOnNhd_comp_invFunOn {u : ℂ → ℝ} {Φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) (hinj : InjOn Φ U)
    (hu : HarmonicOnNhd u U) : HarmonicOnNhd (u ∘ Function.invFunOn Φ U) (Φ '' U) := by
  refine harmonicOnNhd_comp_differentiableOn
    (TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hΦ hinj)
    (DifferentiableOn.invFunOn hΦ hU hinj) ?_ hu
  rintro _ ⟨z, hz, rfl⟩; rwa [hinj.leftInvOn_invFunOn hz]

private lemma bijective_fderiv_real_of_deriv_ne_zero {Φ : ℂ → ℂ} {z : ℂ}
    (hΦ : DifferentiableAt ℂ Φ z) (hderiv : deriv Φ z ≠ 0) :
    Function.Bijective (fderiv ℝ Φ z) := by
  rw [(hΦ.hasDerivAt.complexToReal_fderiv).fderiv]
  exact ⟨fun v₁ v₂ hv ↦ mul_left_cancel₀ hderiv (by simpa using hv),
    fun w ↦ ⟨(deriv Φ z)⁻¹ * w, by simp [mul_inv_cancel_left₀ hderiv]⟩⟩

/-- Unconditional holomorphic immersion pushforward of interior critical sets on `ℂ`: if `Φ` is
holomorphic on open `U ⊇ S` with `deriv Φ z ≠ 0` on `S` and `u₀ = u ∘ Φ` on `U`, then
`Φ '' (ellipticCriticalSet u₀ U ∩ S) = ellipticCriticalSet u (Φ '' U) ∩ Φ '' S`. -/
theorem image_ellipticCriticalSet_comp_differentiableOn {Φ : ℂ → ℂ} {u u₀ : ℂ → ℝ} {U S : Set ℂ}
    (hU : IsOpen U) (hSU : S ⊆ U) (hΦ : DifferentiableOn ℂ Φ U)
    (hderiv : ∀ z ∈ S, deriv Φ z ≠ 0) (hu₀ : EqOn u₀ (u ∘ Φ) U) :
    Φ '' (ellipticCriticalSet u₀ U ∩ S) = ellipticCriticalSet u (Φ '' U) ∩ Φ '' S := by
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    planarEquiv ∘ Φ ∘ planarEquiv.symm
  let U_euc : Set (EuclideanSpace ℝ (Fin 2)) := planarEquiv '' U
  let S_euc : Set (EuclideanSpace ℝ (Fin 2)) := planarEquiv '' S
  have hU_euc : IsOpen U_euc := planarEquiv.toHomeomorph.isOpenMap U hU
  have hΦ_c1 : ContDiffOn ℝ 1 Φ U :=
    ContDiffOn.restrict_scalars ℝ (((hΦ.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).of_le le_top)
  have hG_c1 : ContDiffOn ℝ 1 G U_euc :=
    planarEquiv.contDiff.contDiffOn.comp
      (hΦ_c1.comp planarEquiv.symm.contDiff.contDiffOn fun _ ⟨z, hz, hx⟩ ↦ hx ▸ by simpa using hz)
      (mapsTo_univ _ _)
  have hbij : ∀ x ∈ S_euc, Function.Bijective (fderiv ℝ G x) := by
    rintro _ ⟨z, hzS, rfl⟩
    have hdΦ : DifferentiableAt ℂ Φ z := hΦ.differentiableAt (hU.mem_nhds (hSU hzS))
    have hd' : DifferentiableAt ℝ Φ (planarEquiv.symm (planarEquiv z)) :=
      by simpa using hdΦ.restrictScalars ℝ
    have h1 := hd'.hasFDerivAt.comp (planarEquiv z)
      planarEquiv.symm.toContinuousLinearMap.hasFDerivAt
    have hfdG : fderiv ℝ G (planarEquiv z) = planarEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ Φ z).comp planarEquiv.symm.toContinuousLinearMap) := by
      simpa [G, Function.comp_def] using
        (planarEquiv.toContinuousLinearMap.hasFDerivAt.comp (planarEquiv z) h1).fderiv
    rw [hfdG]
    exact planarEquiv.bijective.comp
      ((bijective_fderiv_real_of_deriv_ne_zero hdΦ (hderiv z hzS)).comp planarEquiv.symm.bijective)
  have hu₀_euc : EqOn (u₀ ∘ planarEquiv.symm) ((u ∘ planarEquiv.symm) ∘ G) U_euc := by
    rintro _ ⟨z, hzU, rfl⟩; simpa [G] using hu₀ hzU
  have heuc := image_ellipticCriticalSet_inter_of_contDiffOn hU_euc (image_mono hSU) hG_c1 hbij
    hu₀_euc
  have hG_img : ∀ T : Set ℂ, G '' (planarEquiv '' T) = planarEquiv '' (Φ '' T) := fun T ↦ by
    ext y; simp only [G, mem_image, Function.comp_apply]; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨Φ z, ⟨z, hz, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨planarEquiv z, ⟨z, hz, rfl⟩, by simp⟩
  have hlhs : G '' (ellipticCriticalSet (u₀ ∘ planarEquiv.symm) U_euc ∩ S_euc) =
      planarEquiv '' (Φ '' (ellipticCriticalSet u₀ U ∩ S)) := by
    rw [← image_orthonormalBasisOneI_ellipticCriticalSet u₀ U,
      ← Set.image_inter planarEquiv.injective, hG_img]
  have hrhs : ellipticCriticalSet (u ∘ planarEquiv.symm) (G '' U_euc) ∩ G '' S_euc =
      planarEquiv '' (ellipticCriticalSet u (Φ '' U) ∩ Φ '' S) := by
    rw [hG_img U, hG_img S, ← image_orthonormalBasisOneI_ellipticCriticalSet u (Φ '' U),
      ← Set.image_inter planarEquiv.injective]
  rw [hlhs, hrhs] at heuc; exact Set.image_injective.mpr planarEquiv.injective heuc

private lemma abs_det_fderiv_real_of_differentiableAt_complex {Φ : ℂ → ℂ} {z : ℂ}
    (hΦ : DifferentiableAt ℂ Φ z) : |(fderiv ℝ Φ z).det| = ‖deriv Φ z‖ ^ 2 := by
  let a : ℂ := deriv Φ z
  let M := LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
    ((a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap)
  rw [hΦ.hasDerivAt.complexToReal_fderiv.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix Complex.basisOneI, show LinearMap.toMatrix Complex.basisOneI
      Complex.basisOneI ((a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap) = M from rfl, Matrix.det_fin_two]
  have hM : M 0 0 = a.re ∧ M 0 1 = -a.im ∧ M 1 0 = a.im ∧ M 1 1 = a.re :=
    ⟨by simp [M, LinearMap.toMatrix_apply], by simp [M, LinearMap.toMatrix_apply],
      by simp [M, LinearMap.toMatrix_apply], by simp [M, LinearMap.toMatrix_apply]⟩
  rw [hM.1, hM.2.1, hM.2.2.1, hM.2.2.2,
    show a.re * a.re - (-a.im) * a.im = ‖a‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
    abs_of_nonneg (sq_nonneg _)]

private lemma integrableOn_comp_ball_of_deriv_lo {Φ : ℂ → ℂ} {g : ℂ → ℝ} {U : Set ℂ}
    {z : ℂ} {r c : ℝ} (hU : IsOpen U) (hball : ball z r ⊆ U) (hc : 0 < c)
    (hΦ : DifferentiableOn ℂ Φ U) (hinj : InjOn Φ U)
    (hderiv_lo : ∀ w ∈ ball z r, c ≤ ‖deriv Φ w‖) (hg_nonneg : ∀ y, 0 ≤ g y)
    (hint_img : IntegrableOn g (Φ '' ball z r) volume) :
    IntegrableOn (fun w ↦ g (Φ w)) (ball z r) volume ∧
      IntegrableOn (fun w ↦ |(fderiv ℝ Φ w).det| * g (Φ w)) (ball z r) volume := by
  have hfderiv : ∀ w ∈ ball z r, HasFDerivWithinAt Φ (fderiv ℝ Φ w) (ball z r) w := fun w hw ↦
    ((hΦ.differentiableAt
      (hU.mem_nhds (hball hw))).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hint_jac : IntegrableOn (fun w ↦ |(fderiv ℝ Φ w).det| * g (Φ w)) (ball z r) volume := by
    simpa only [smul_eq_mul] using
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball
        hfderiv (hinj.mono hball) g).mp hint_img
  have hdet_eq : ∀ w ∈ ball z r, |(fderiv ℝ Φ w).det| = ‖deriv Φ w‖ ^ 2 := fun w hw ↦
    abs_det_fderiv_real_of_differentiableAt_complex (hΦ.differentiableAt (hU.mem_nhds (hball hw)))
  have hdet_cont : ContinuousOn (fun w ↦ (|(fderiv ℝ Φ w).det|)⁻¹) (ball z r) := by
    have hd_cont : ContinuousOn (fun w ↦ (‖deriv Φ w‖ ^ 2)⁻¹) (ball z r) :=
      (((hΦ.analyticOnNhd hU).deriv.continuousOn.mono hball).norm.pow 2).inv₀ fun w hw ↦
        (pow_pos (hc.trans_le (hderiv_lo w hw)) 2).ne'
    exact hd_cont.congr fun w hw ↦ by rw [hdet_eq w hw]
  have hmeas_g : AEStronglyMeasurable (fun w ↦ g (Φ w)) (volume.restrict (ball z r)) := by
    refine ((hdet_cont.aestronglyMeasurable measurableSet_ball).mul
      hint_jac.aestronglyMeasurable).congr
      ((ae_restrict_mem measurableSet_ball).mono fun w hw ↦ ?_)
    have hpos : 0 < |(fderiv ℝ Φ w).det| := by
      rw [hdet_eq w hw]; exact pow_pos (hc.trans_le (hderiv_lo w hw)) 2
    exact inv_mul_cancel_left₀ hpos.ne' (g (Φ w))
  refine ⟨Integrable.mono' (hint_jac.const_mul (c ^ 2)⁻¹) hmeas_g ?_, hint_jac⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  rw [Real.norm_of_nonneg (hg_nonneg (Φ w)), hdet_eq w hw]
  calc g (Φ w) = (c ^ 2)⁻¹ * (c ^ 2 * g (Φ w)) := by field_simp [(pow_ne_zero 2 hc.ne')]
    _ ≤ (c ^ 2)⁻¹ * (‖deriv Φ w‖ ^ 2 * g (Φ w)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hderiv_lo w hw) 2)
            (hg_nonneg (Φ w))) (inv_nonneg.mpr (sq_nonneg c))

/-- Upper $L^2$-oscillation pullback bound under a holomorphic injection `Φ` with
`0 < c ≤ ‖deriv Φ‖` and `Φ '' ball z r ⊆ ball (Φ z) R`. -/
theorem setIntegral_ball_sub_sq_comp_le_of_bilipschitz
    {Φ : ℂ → ℂ} {u : ℂ → ℝ} {U : Set ℂ} {z : ℂ} {r c R : ℝ}
    (hU : IsOpen U) (hball : ball z r ⊆ U) (hc : 0 < c) (hΦ : DifferentiableOn ℂ Φ U)
    (hinj : InjOn Φ U) (hderiv_lo : ∀ w ∈ ball z r, c ≤ ‖deriv Φ w‖)
    (hsub_hi : Φ '' ball z r ⊆ ball (Φ z) R)
    (hint_hi : IntegrableOn (fun y ↦ (u y - u (Φ z)) ^ 2) (ball (Φ z) R) volume) :
    c ^ 2 * (∫ w in ball z r, (u (Φ w) - u (Φ z)) ^ 2) ≤
      ∫ y in ball (Φ z) R, (u y - u (Φ z)) ^ 2 := by
  let g : ℂ → ℝ := fun y ↦ (u y - u (Φ z)) ^ 2
  have hfderiv : ∀ w ∈ ball z r, HasFDerivWithinAt Φ (fderiv ℝ Φ w) (ball z r) w := fun w hw ↦
    ((hΦ.differentiableAt (hU.mem_nhds (hball hw))).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) measurableSet_ball
    hfderiv (hinj.mono hball) g
  simp only [smul_eq_mul] at hjac
  obtain ⟨hint_comp, hint_jac⟩ := integrableOn_comp_ball_of_deriv_lo hU hball hc hΦ hinj
    hderiv_lo (fun _ ↦ sq_nonneg _) (hint_hi.mono_set hsub_hi)
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (hint_comp.const_mul _) hint_jac measurableSet_ball
    fun w hw ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (hjac.symm.trans_le <|
      setIntegral_mono_set hint_hi (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hsub_hi))
  rw [abs_det_fderiv_real_of_differentiableAt_complex
    (hΦ.differentiableAt (hU.mem_nhds (hball hw)))]
  exact pow_le_pow_left₀ hc.le (hderiv_lo w hw) 2

/-- Lower $L^2$-oscillation pullback bound under a holomorphic injection `Φ` with
`0 < c ≤ ‖deriv Φ‖ ≤ L` and `ball (Φ z) ρ ⊆ Φ '' ball z r`. -/
theorem setIntegral_ball_sub_sq_le_comp_of_bilipschitz
    {Φ : ℂ → ℂ} {u : ℂ → ℝ} {U : Set ℂ} {z : ℂ} {r c L ρ : ℝ}
    (hU : IsOpen U) (hball : ball z r ⊆ U) (hc : 0 < c) (hΦ : DifferentiableOn ℂ Φ U)
    (hinj : InjOn Φ U) (hderiv_lo : ∀ w ∈ ball z r, c ≤ ‖deriv Φ w‖)
    (hderiv_hi : ∀ w ∈ ball z r, ‖deriv Φ w‖ ≤ L) (hsub_lo : ball (Φ z) ρ ⊆ Φ '' ball z r)
    (hint_img : IntegrableOn (fun y ↦ (u y - u (Φ z)) ^ 2) (Φ '' ball z r) volume) :
    (∫ y in ball (Φ z) ρ, (u y - u (Φ z)) ^ 2) ≤
      L ^ 2 * ∫ w in ball z r, (u (Φ w) - u (Φ z)) ^ 2 := by
  let g : ℂ → ℝ := fun y ↦ (u y - u (Φ z)) ^ 2
  have hfderiv : ∀ w ∈ ball z r, HasFDerivWithinAt Φ (fderiv ℝ Φ w) (ball z r) w := fun w hw ↦
    ((hΦ.differentiableAt (hU.mem_nhds (hball hw))).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) measurableSet_ball
    hfderiv (hinj.mono hball) g
  simp only [smul_eq_mul] at hjac
  obtain ⟨hint_comp, hint_jac⟩ := integrableOn_comp_ball_of_deriv_lo hU hball hc hΦ hinj
    hderiv_lo (fun _ ↦ sq_nonneg _) hint_img
  refine (setIntegral_mono_set hint_img (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hsub_lo)).trans (hjac.trans_le ?_)
  rw [← integral_const_mul]
  refine setIntegral_mono_on hint_jac (hint_comp.const_mul _) measurableSet_ball
    fun w hw ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [abs_det_fderiv_real_of_differentiableAt_complex
    (hΦ.differentiableAt (hU.mem_nhds (hball hw)))]
  exact pow_le_pow_left₀ (norm_nonneg _) (hderiv_hi w hw) 2

/-- **Pullback of contained-subball $L^2$-oscillation doubling under bi-Lipschitz holomorphic
maps**: transfers `HasSubballL2DoublingOn` with constant `D₀ ≥ 1` on `V` to `(L / c) ^ 2 * D₀ ^ k`
on `U` when `0 < c ≤ ‖deriv Φ‖ ≤ L` and `2 * L ≤ 2 ^ k * c`. -/
theorem hasSubballL2DoublingOn_comp_of_bilipschitz
    {Φ : ℂ → ℂ} {u : ℂ → ℝ} {U V : Set ℂ} {c L D₀ : ℝ} {k : ℕ}
    (hU : IsOpen U) (hc : 0 < c) (hcL : c ≤ L) (hD₀ : 1 ≤ D₀) (hk : 2 * L ≤ (2 : ℝ) ^ k * c)
    (hΦ : DifferentiableOn ℂ Φ U) (hinj : InjOn Φ U)
    (hderiv_lo : ∀ w ∈ U, c ≤ ‖deriv Φ w‖) (hderiv_hi : ∀ w ∈ U, ‖deriv Φ w‖ ≤ L)
    (hballs : ∀ z ∈ U, ∀ r : ℝ, 0 < r → ball z (2 * r) ⊆ U →
      ball (Φ z) (c * r) ⊆ Φ '' ball z r ∧ Φ '' ball z (2 * r) ⊆ ball (Φ z) (2 * L * r) ∧
        closedBall (Φ z) ((2 : ℝ) ^ k * (c * r)) ⊆ V)
    (hu_cont : ContinuousOn u V)
    (hdoub : HasSubballL2DoublingOn (u ∘ Complex.orthonormalBasisOneI.repr.symm)
      (Complex.orthonormalBasisOneI.repr '' V) D₀) :
    HasSubballL2DoublingOn ((u ∘ Φ) ∘ Complex.orthonormalBasisOneI.repr.symm)
      (Complex.orthonormalBasisOneI.repr '' U) ((L / c) ^ 2 * D₀ ^ k) := by
  have hD₀_pos : 0 < D₀ := zero_lt_one.trans_le hD₀
  rw [hasSubballL2DoublingOn_iff]
  refine ⟨mul_pos (pow_pos (div_pos (hc.trans_le hcL) hc) 2) (pow_pos hD₀_pos k), ?_⟩
  rintro _ ⟨z, hzU, rfl⟩ r hr hball_euc
  have hball_U : ball z (2 * r) ⊆ U := fun w hw ↦ planarEquiv.injective.mem_set_image.mp
    (hball_euc (by simpa [mem_ball, planarEquiv.dist_map] using hw))
  obtain ⟨hsub_cr, hsub_2Lr, hcb_V⟩ := hballs z hzU r hr hball_U
  have hball_r_U : ball z r ⊆ U := (ball_subset_ball (by linarith)).trans hball_U
  have h2L_le : 2 * L * r ≤ (2 : ℝ) ^ k * (c * r) := by
    linarith [mul_le_mul_of_nonneg_right hk hr.le]
  have hint_V : ∀ ρ : ℝ, ρ ≤ (2 : ℝ) ^ k * (c * r) →
      IntegrableOn (fun y ↦ (u y - u (Φ z)) ^ 2) (ball (Φ z) ρ) volume := fun ρ hρ ↦
    (((hu_cont.mono ((closedBall_subset_closedBall hρ).trans hcb_V)).sub
      continuousOn_const).pow 2 |>.integrableOn_compact
      (isCompact_closedBall (Φ z) ρ)).mono_set ball_subset_closedBall
  have h_upper := setIntegral_ball_sub_sq_comp_le_of_bilipschitz hU hball_U hc hΦ hinj
    (fun w hw ↦ hderiv_lo w (hball_U hw)) hsub_2Lr (hint_V (2 * L * r) h2L_le)
  have h_lower := setIntegral_ball_sub_sq_le_comp_of_bilipschitz hU hball_r_U hc hΦ hinj
    (fun w hw ↦ hderiv_lo w (hball_r_U hw)) (fun w hw ↦ hderiv_hi w (hball_r_U hw)) hsub_cr
    ((hint_V (2 * L * r) h2L_le).mono_set ((image_mono (ball_subset_ball (by linarith))).trans
      hsub_2Lr))
  have hiter : ∀ j : ℕ, j ≤ k →
      (∫ y in ball (Φ z) ((2 : ℝ) ^ j * (c * r)), (u y - u (Φ z)) ^ 2) ≤
        D₀ ^ j * ∫ y in ball (Φ z) (c * r), (u y - u (Φ z)) ^ 2 := by
    intro j hj; induction j with
    | zero => simp
    | succ m ih =>
      have h2ρ_le : 2 * ((2 : ℝ) ^ m * (c * r)) ≤ (2 : ℝ) ^ k * (c * r) :=
        (by ring : 2 * ((2 : ℝ) ^ m * (c * r)) = (2 : ℝ) ^ (m + 1) * (c * r)).trans_le
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (by positivity))
      have hball_V : ball (Φ z) (2 * ((2 : ℝ) ^ m * (c * r))) ⊆ V :=
        (ball_subset_closedBall.trans (closedBall_subset_closedBall h2ρ_le)).trans hcb_V
      have hstep := hdoub.2 (planarEquiv (Φ z))
        (mem_image_of_mem _ (hball_V (mem_ball_self (by positivity)))) ((2 : ℝ) ^ m * (c * r))
        (by positivity) (by rw [← image_planarEquiv_ball]; exact image_mono hball_V)
      simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at hstep
      rw [setIntegral_planarEquiv_symm_ball (fun y ↦ (u y - u (Φ z)) ^ 2) (Φ z)
          (2 * ((2 : ℝ) ^ m * (c * r))),
        setIntegral_planarEquiv_symm_ball (fun y ↦ (u y - u (Φ z)) ^ 2) (Φ z)
          ((2 : ℝ) ^ m * (c * r))] at hstep
      rw [show (2 : ℝ) ^ (m + 1) * (c * r) = 2 * ((2 : ℝ) ^ m * (c * r)) by ring]
      exact hstep.trans ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj))
        hD₀_pos.le).trans_eq (by ring))
  have hmid := (setIntegral_mono_set (hint_V ((2 : ℝ) ^ k * (c * r)) le_rfl)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall (ball_subset_ball h2L_le))).trans (hiter k le_rfl)
  simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [setIntegral_planarEquiv_symm_ball (fun w ↦ (u (Φ w) - u (Φ z)) ^ 2) z (2 * r),
    setIntegral_planarEquiv_symm_ball (fun w ↦ (u (Φ w) - u (Φ z)) ^ 2) z r]
  have hc2_pos : 0 < c ^ 2 := pow_pos hc 2
  have hdiv := mul_le_mul_of_nonneg_left
    (h_upper.trans (hmid.trans (mul_le_mul_of_nonneg_left h_lower (pow_nonneg hD₀_pos.le k))))
    (inv_nonneg.mpr hc2_pos.le)
  rwa [inv_mul_cancel_left₀ hc2_pos.ne' _, show
    (c ^ 2)⁻¹ * (D₀ ^ k * (L ^ 2 * ∫ w in ball z r, (u (Φ w) - u (Φ z)) ^ 2)) =
      (L / c) ^ 2 * D₀ ^ k * ∫ w in ball z r, (u (Φ w) - u (Φ z)) ^ 2 by field_simp [hc.ne']]
    at hdiv

/-- **Normalized-ball $L^2$-oscillation doubling pullback on a disk**: `u ∘ Φ` satisfies
`HasNormalizedBallL2DoublingOn` at `(z₀, r₀)` with `doublingFreqOfConst ((L / c) ^ 2 * D₀ ^ k)`. -/
theorem hasNormalizedBallL2DoublingOn_comp_of_bilipschitz
    {Φ : ℂ → ℂ} {u : ℂ → ℝ} {V : Set ℂ} {z₀ : ℂ} {r₀ c L D₀ : ℝ} {k : ℕ}
    (hr₀ : 0 < r₀) (hc : 0 < c) (hcL : c ≤ L) (hD₀ : 1 ≤ D₀) (hk : 2 * L ≤ (2 : ℝ) ^ k * c)
    (hΦ : DifferentiableOn ℂ Φ (ball z₀ (4 * r₀))) (hinj : InjOn Φ (ball z₀ (4 * r₀)))
    (hderiv_lo : ∀ w ∈ ball z₀ (4 * r₀), c ≤ ‖deriv Φ w‖)
    (hderiv_hi : ∀ w ∈ ball z₀ (4 * r₀), ‖deriv Φ w‖ ≤ L)
    (hballs : ∀ z ∈ ball z₀ (4 * r₀), ∀ r : ℝ, 0 < r → ball z (2 * r) ⊆ ball z₀ (4 * r₀) →
      ball (Φ z) (c * r) ⊆ Φ '' ball z r ∧ Φ '' ball z (2 * r) ⊆ ball (Φ z) (2 * L * r) ∧
        closedBall (Φ z) ((2 : ℝ) ^ k * (c * r)) ⊆ V)
    (hu_cont : ContinuousOn u V)
    (hdoub : HasSubballL2DoublingOn (u ∘ Complex.orthonormalBasisOneI.repr.symm)
      (Complex.orthonormalBasisOneI.repr '' V) D₀) :
    HasNormalizedBallL2DoublingOn ((u ∘ Φ) ∘ Complex.orthonormalBasisOneI.repr.symm)
      (Complex.orthonormalBasisOneI.repr z₀) r₀
      (doublingFreqOfConst ((L / c) ^ 2 * D₀ ^ k)) := by
  have hsub := hasSubballL2DoublingOn_comp_of_bilipschitz isOpen_ball hc hcL hD₀ hk hΦ hinj
    hderiv_lo hderiv_hi hballs hu_cont hdoub
  rw [image_planarEquiv_ball] at hsub; exact hsub.hasNormalizedBallL2DoublingOn hr₀

end HolomorphicPullback

section PlanarHalfBallAndConformalCap

private lemma oddReflection_halfBall_harm_and_nc {z₀ : ℂ} {r₀ : ℝ} {u : ℂ → ℝ}
    (hz₀ : z₀.im = 0) (hu_cont : ContinuousOn u ({z : ℂ | 0 ≤ z.im} ∩ ball z₀ (4 * r₀)))
    (hu_harm : HarmonicOnNhd u ({z : ℂ | 0 < z.im} ∩ ball z₀ (4 * r₀)))
    (hu_zero : ∀ z ∈ ball z₀ (4 * r₀), z.im = 0 → u z = 0)
    (hnc : ∃ z ∈ {w : ℂ | 0 < w.im} ∩ ball z₀ (4 * r₀),
      ∃ w ∈ {y : ℂ | 0 < y.im} ∩ ball z₀ (4 * r₀), u z ≠ u w) :
    HarmonicOnNhd (oddReflection u) (ball z₀ (4 * r₀)) ∧
      ∃ z ∈ ball z₀ (4 * r₀), ∃ w ∈ ball z₀ (4 * r₀), oddReflection u z ≠ oddReflection u w := by
  refine ⟨harmonicOnNhd_oddReflection isOpen_ball (mapsTo_conj_ball_of_im_zero hz₀ (4 * r₀))
    hu_cont hu_harm hu_zero, ?_⟩
  obtain ⟨z, ⟨hz_im, hz_b⟩, w, ⟨hw_im, hw_b⟩, hne⟩ := hnc
  exact ⟨z, hz_b, w, hw_b,
    by rwa [oddReflection_of_im_nonneg hz_im.le, oddReflection_of_im_nonneg hw_im.le]⟩

/-- **Planar half-disk interior critical-set cardinality bound**: for `N₀ ≥ 0`, there exists `C > 0`
bounding `(ellipticCriticalSet u ({0 < z.im} ∩ ball z₀ (4 * r₀)) ∩ ball z₀ r₀).ncard ≤ ⌊C⌋₊`
whenever `z₀.im = 0`, `r₀ > 0`, `u` is continuous on `{0 ≤ z.im} ∩ ball z₀ (4 * r₀)`, harmonic and
non-constant on `{0 < z.im} ∩ ball z₀ (4 * r₀)`, zero on `z.im = 0`, with doubling `N₀`. -/
theorem finite_ellipticCriticalSet_halfBall_and_ncard_le {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z₀ : ℂ) {r₀ : ℝ} (u : ℂ → ℝ), z₀.im = 0 → 0 < r₀ →
      ContinuousOn u ({z : ℂ | 0 ≤ z.im} ∩ ball z₀ (4 * r₀)) →
      HarmonicOnNhd u ({z : ℂ | 0 < z.im} ∩ ball z₀ (4 * r₀)) →
      (∀ z ∈ ball z₀ (4 * r₀), z.im = 0 → u z = 0) →
      HasNormalizedBallL2DoublingOn (oddReflection u ∘ Complex.orthonormalBasisOneI.repr.symm)
        (Complex.orthonormalBasisOneI.repr z₀) r₀ N₀ →
      (∃ z ∈ {w : ℂ | 0 < w.im} ∩ ball z₀ (4 * r₀),
        ∃ w ∈ {y : ℂ | 0 < y.im} ∩ ball z₀ (4 * r₀), u z ≠ u w) →
      (ellipticCriticalSet u ({z : ℂ | 0 < z.im} ∩ ball z₀ (4 * r₀)) ∩ ball z₀ r₀).Finite ∧
        (ellipticCriticalSet u ({z : ℂ | 0 < z.im} ∩ ball z₀ (4 * r₀)) ∩ ball z₀ r₀).ncard ≤
          ⌊C⌋₊ := by
  obtain ⟨C, hC_pos, hC⟩ := finite_ellipticCriticalSet_and_ncard_le_of_harmonicOnNhd hN₀
  refine ⟨C, hC_pos, fun z₀ r₀ u hz₀ hr₀ hu_cont hu_harm hu_zero hdoub hnc ↦ ?_⟩
  obtain ⟨hharm_odd, hnc_odd⟩ := oddReflection_halfBall_harm_and_nc hz₀ hu_cont hu_harm hu_zero hnc
  obtain ⟨hfin_odd, hcard_odd⟩ := hC z₀ (oddReflection u) hr₀ hharm_odd hdoub hnc_odd
  have hsub : ellipticCriticalSet u ({z : ℂ | 0 < z.im} ∩ ball z₀ (4 * r₀)) ∩ ball z₀ r₀ ⊆
      ellipticCriticalSet (oddReflection u) (ball z₀ (4 * r₀)) ∩ ball z₀ r₀ := by
    rintro z ⟨⟨⟨hz_im, hz_4⟩, hfd⟩, hz_r⟩
    have hz_eq : z ∈ ellipticCriticalSet u (ball z₀ (4 * r₀)) ∩ {w : ℂ | 0 < w.im} :=
      ⟨⟨hz_4, hfd⟩, hz_im⟩
    rw [← ellipticCriticalSet_oddReflection_inter_upperHalfPlane] at hz_eq; exact ⟨hz_eq.1, hz_r⟩
  exact ⟨hfin_odd.subset hsub, (Set.ncard_le_ncard hsub hfin_odd).trans hcard_odd⟩

/-- **Planar half-disk closure-relative critical-set cardinality bound**: under the hypotheses of
`finite_ellipticCriticalSet_halfBall_and_ncard_le`, the closure-relative critical set in
`{0 ≤ z.im} ∩ ball z₀ r₀` is finite with cardinality `≤ ⌊C⌋₊`. -/
theorem finite_boundaryCriticalSet_halfBall_and_ncard_le {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z₀ : ℂ) {r₀ : ℝ} (u : ℂ → ℝ), z₀.im = 0 → 0 < r₀ →
      ContinuousOn u ({z : ℂ | 0 ≤ z.im} ∩ ball z₀ (4 * r₀)) →
      HarmonicOnNhd u ({z : ℂ | 0 < z.im} ∩ ball z₀ (4 * r₀)) →
      (∀ z ∈ ball z₀ (4 * r₀), z.im = 0 → u z = 0) →
      HasNormalizedBallL2DoublingOn (oddReflection u ∘ Complex.orthonormalBasisOneI.repr.symm)
        (Complex.orthonormalBasisOneI.repr z₀) r₀ N₀ →
      (∃ z ∈ {w : ℂ | 0 < w.im} ∩ ball z₀ (4 * r₀),
        ∃ w ∈ {y : ℂ | 0 < y.im} ∩ ball z₀ (4 * r₀), u z ≠ u w) →
      (boundaryCriticalSet u ({z : ℂ | 0 < z.im} ∩ ball z₀ (4 * r₀)) ∩
        ({z : ℂ | 0 ≤ z.im} ∩ ball z₀ r₀)).Finite ∧
        (boundaryCriticalSet u ({z : ℂ | 0 < z.im} ∩ ball z₀ (4 * r₀)) ∩
          ({z : ℂ | 0 ≤ z.im} ∩ ball z₀ r₀)).ncard ≤ ⌊C⌋₊ := by
  obtain ⟨C, hC_pos, hC⟩ := finite_ellipticCriticalSet_and_ncard_le_of_harmonicOnNhd hN₀
  refine ⟨C, hC_pos, fun z₀ r₀ u hz₀ hr₀ hu_cont hu_harm hu_zero hdoub hnc ↦ ?_⟩
  obtain ⟨hharm_odd, hnc_odd⟩ := oddReflection_halfBall_harm_and_nc hz₀ hu_cont hu_harm hu_zero hnc
  obtain ⟨hfin_odd, hcard_odd⟩ := hC z₀ (oddReflection u) hr₀ hharm_odd hdoub hnc_odd
  have hsub : boundaryCriticalSet u ({z : ℂ | 0 < z.im} ∩ ball z₀ (4 * r₀)) ∩
      ({z : ℂ | 0 ≤ z.im} ∩ ball z₀ r₀) ⊆
      ellipticCriticalSet (oddReflection u) (ball z₀ (4 * r₀)) ∩ ball z₀ r₀ := fun z ⟨hb, hi, hr⟩ ↦
    ⟨boundaryCriticalSet_oddReflection_inter_im_nonneg isOpen_ball
      (mapsTo_conj_ball_of_im_zero hz₀ (4 * r₀)) hu_cont hu_harm hu_zero
      ⟨hb, hi, ball_subset_ball (by linarith) hr⟩, hr⟩
  exact ⟨hfin_odd.subset hsub, (Set.ncard_le_ncard hsub hfin_odd).trans hcard_odd⟩

/-- **Conformal-cap interior critical-set cardinality bound**: if `Φ` is an injective holomorphic
map on open `Ω ⊆ ℂ` with `{0 < w.im} ∩ ball z₀ (4 * r₀) ⊆ Φ '' Ω`, `u` is harmonic on `Ω`, and
`u_hat` extends `u ∘ Function.invFunOn Φ Ω` continuously to `{0 ≤ w.im} ∩ ball z₀ (4 * r₀)` with
`u_hat = 0` on `w.im = 0`, non-constancy, and normalized doubling `N₀`, then for `S ⊆ Ω` with
`Φ '' S ⊆ {0 < w.im} ∩ ball z₀ r₀`, `ellipticCriticalSet u Ω ∩ S` has cardinality `≤ ⌊C⌋₊`. -/
theorem finite_ellipticCriticalSet_conformalCap_and_ncard_le {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω S : Set ℂ) (Φ : ℂ → ℂ) (z₀ : ℂ) {r₀ : ℝ} (u u_hat : ℂ → ℝ),
      IsOpen Ω → S ⊆ Ω → DifferentiableOn ℂ Φ Ω → InjOn Φ Ω → z₀.im = 0 → 0 < r₀ →
      {w : ℂ | 0 < w.im} ∩ ball z₀ (4 * r₀) ⊆ Φ '' Ω →
      Φ '' S ⊆ {w : ℂ | 0 < w.im} ∩ ball z₀ r₀ → HarmonicOnNhd u Ω →
      EqOn u_hat (u ∘ Function.invFunOn Φ Ω) ({w : ℂ | 0 < w.im} ∩ ball z₀ (4 * r₀)) →
      ContinuousOn u_hat ({w : ℂ | 0 ≤ w.im} ∩ ball z₀ (4 * r₀)) →
      (∀ w ∈ ball z₀ (4 * r₀), w.im = 0 → u_hat w = 0) →
      HasNormalizedBallL2DoublingOn (oddReflection u_hat ∘ Complex.orthonormalBasisOneI.repr.symm)
        (Complex.orthonormalBasisOneI.repr z₀) r₀ N₀ →
      (∃ z ∈ {w : ℂ | 0 < w.im} ∩ ball z₀ (4 * r₀),
        ∃ w ∈ {y : ℂ | 0 < y.im} ∩ ball z₀ (4 * r₀), u_hat z ≠ u_hat w) →
      (ellipticCriticalSet u Ω ∩ S).Finite ∧ (ellipticCriticalSet u Ω ∩ S).ncard ≤ ⌊C⌋₊ := by
  obtain ⟨C, hC_pos, hC⟩ := finite_ellipticCriticalSet_halfBall_and_ncard_le hN₀
  refine ⟨C, hC_pos, fun Ω S Φ z₀ r₀ u u_hat hΩ hSΩ hΦ hinj hz₀ hr₀ hcap hS_img hu heq
      hu_cont hu_zero hdoub hnc ↦ ?_⟩
  let H4 : Set ℂ := {w : ℂ | 0 < w.im} ∩ ball z₀ (4 * r₀)
  have hH4_open : IsOpen H4 := (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  have hu_hat_harm : HarmonicOnNhd u_hat H4 := fun w hw ↦
    (harmonicAt_congr_nhds <| eventually_of_mem (hH4_open.mem_nhds hw) fun y hy ↦ heq hy).mpr
      ((harmonicOnNhd_comp_invFunOn hΩ hΦ hinj hu).mono hcap w hw)
  obtain ⟨hfin_hat, hcard_hat⟩ := hC z₀ u_hat hz₀ hr₀ hu_cont hu_hat_harm hu_zero hdoub hnc
  let Ω₀ : Set ℂ := Ω ∩ Φ ⁻¹' H4
  have hS_sub_Ω₀ : S ⊆ Ω₀ := fun z hzS ↦ by
    have hΦz := hS_img (mem_image_of_mem Φ hzS)
    exact ⟨hSΩ hzS, hΦz.1, ball_subset_ball (by linarith) hΦz.2⟩
  have heq_on_Ω₀ : EqOn u (u_hat ∘ Φ) Ω₀ := fun z hz ↦ by
    dsimp only [Function.comp_apply]
    rw [heq hz.2, Function.comp_apply, hinj.leftInvOn_invFunOn hz.1]
  have hpush_crit := image_ellipticCriticalSet_comp_differentiableOn
    (hΦ.continuousOn.isOpen_inter_preimage hΩ hH4_open) hS_sub_Ω₀ (hΦ.mono inter_subset_left)
    (fun z hzS ↦ TauCeti.deriv_ne_zero_of_injOn hΦ hΩ hinj (hSΩ hzS)) heq_on_Ω₀
  have hcrit_eq : ellipticCriticalSet u Ω ∩ S = ellipticCriticalSet u Ω₀ ∩ S := by
    ext z; simp only [mem_inter_iff, mem_ellipticCriticalSet_iff]
    exact ⟨fun ⟨⟨_, hfd⟩, hzS⟩ ↦ ⟨⟨hS_sub_Ω₀ hzS, hfd⟩, hzS⟩,
      fun ⟨⟨hzΩ₀, hfd⟩, hzS⟩ ↦ ⟨⟨hzΩ₀.1, hfd⟩, hzS⟩⟩
  have himg_sub : Φ '' (ellipticCriticalSet u Ω ∩ S) ⊆
      ellipticCriticalSet u_hat H4 ∩ ball z₀ r₀ := by
    rw [hcrit_eq, hpush_crit]
    exact inter_subset_inter (ellipticCriticalSet_mono (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
      (hS_img.trans inter_subset_right)
  have hinj_crit : InjOn Φ (ellipticCriticalSet u Ω ∩ S) :=
    hinj.mono (inter_subset_right.trans hSΩ)
  refine ⟨(hfin_hat.subset himg_sub).of_finite_image hinj_crit, ?_⟩
  rw [← hinj_crit.ncard_image]; exact (Set.ncard_le_ncard himg_sub hfin_hat).trans hcard_hat

/-- **Conformal-cap closure-relative critical-set cardinality bound**: if `Ψ` is injective on
`S₀ ⊆ {0 ≤ w.im} ∩ ball z₀ r₀` and transfers closure-relative critical points of `u` on `closure Ω`
to interior critical points of `oddReflection u_hat`, then `boundaryCriticalSet u Ω ∩ Ψ '' S₀` is
finite with cardinality `≤ ⌊C⌋₊`. -/
theorem finite_boundaryCriticalSet_conformalCap_and_ncard_le {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω S₀ : Set ℂ) (Ψ : ℂ → ℂ) (z₀ : ℂ) {r₀ : ℝ} (u u_hat : ℂ → ℝ),
      z₀.im = 0 → 0 < r₀ → S₀ ⊆ {w : ℂ | 0 ≤ w.im} ∩ ball z₀ r₀ → InjOn Ψ S₀ →
      (∀ w ∈ S₀, fderivWithin ℝ u (closure Ω) (Ψ w) = 0 →
        fderiv ℝ (oddReflection u_hat) w = 0) →
      ContinuousOn u_hat ({w : ℂ | 0 ≤ w.im} ∩ ball z₀ (4 * r₀)) →
      HarmonicOnNhd u_hat ({w : ℂ | 0 < w.im} ∩ ball z₀ (4 * r₀)) →
      (∀ w ∈ ball z₀ (4 * r₀), w.im = 0 → u_hat w = 0) →
      HasNormalizedBallL2DoublingOn (oddReflection u_hat ∘ Complex.orthonormalBasisOneI.repr.symm)
        (Complex.orthonormalBasisOneI.repr z₀) r₀ N₀ →
      (∃ z ∈ {w : ℂ | 0 < w.im} ∩ ball z₀ (4 * r₀),
        ∃ w ∈ {y : ℂ | 0 < y.im} ∩ ball z₀ (4 * r₀), u_hat z ≠ u_hat w) →
      (boundaryCriticalSet u Ω ∩ Ψ '' S₀).Finite ∧
        (boundaryCriticalSet u Ω ∩ Ψ '' S₀).ncard ≤ ⌊C⌋₊ := by
  obtain ⟨C, hC_pos, hC⟩ := finite_ellipticCriticalSet_and_ncard_le_of_harmonicOnNhd hN₀
  refine ⟨C, hC_pos, fun Ω S₀ Ψ z₀ r₀ u u_hat hz₀ hr₀ hS₀ hinj hcrit hu_cont hu_harm hu_zero
      hdoub hnc ↦ ?_⟩
  obtain ⟨hharm_odd, hnc_odd⟩ := oddReflection_halfBall_harm_and_nc hz₀ hu_cont hu_harm hu_zero hnc
  obtain ⟨hfin_odd, hcard_odd⟩ := hC z₀ (oddReflection u_hat) hr₀ hharm_odd hdoub hnc_odd
  let E_odd : Set ℂ := ellipticCriticalSet (oddReflection u_hat) (ball z₀ (4 * r₀)) ∩ S₀
  have hE_sub : E_odd ⊆ ellipticCriticalSet (oddReflection u_hat) (ball z₀ (4 * r₀)) ∩ ball z₀ r₀ :=
    inter_subset_inter_right _ (hS₀.trans inter_subset_right)
  have himg_sub : boundaryCriticalSet u Ω ∩ Ψ '' S₀ ⊆ Ψ '' E_odd := by
    rintro _ ⟨h_bdy, w, hwS₀, rfl⟩
    exact ⟨w, ⟨⟨ball_subset_ball (by linarith) (hS₀ hwS₀).2, hcrit w hwS₀ h_bdy.2⟩, hwS₀⟩, rfl⟩
  have hΨ_fin : (Ψ '' E_odd).Finite := (hfin_odd.subset hE_sub).image Ψ
  refine ⟨hΨ_fin.subset himg_sub, ?_⟩
  calc (boundaryCriticalSet u Ω ∩ Ψ '' S₀).ncard
      ≤ (Ψ '' E_odd).ncard := Set.ncard_le_ncard himg_sub hΨ_fin
    _ = E_odd.ncard := (hinj.mono inter_subset_right).ncard_image
    _ ≤ (ellipticCriticalSet (oddReflection u_hat) (ball z₀ (4 * r₀)) ∩ ball z₀ r₀).ncard :=
        Set.ncard_le_ncard hE_sub hfin_odd
    _ ≤ ⌊C⌋₊ := hcard_odd

/-- **Hopf boundary-point normal derivative negativity for harmonic imaginary parts**: if
`(Φ ·).im` is harmonic on `ball y R` (`R > 0`), continuous on `closedBall y R`, zero at
`p = y + R • e` (`‖e‖ = 1`), strictly positive on `closedBall y R \ {p}`, and real-differentiable
at `p`, then `fderiv ℝ (fun z ↦ (Φ z).im) (y + R • e) e < 0`. -/
theorem fderiv_im_neg_of_harmonicOnNhd_im_pos {Φ : ℂ → ℂ} {y e : ℂ} {R : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1) (hcont : ContinuousOn (fun z ↦ (Φ z).im) (closedBall y R))
    (hdiff : DifferentiableAt ℝ (fun z ↦ (Φ z).im) (y + R • e))
    (hharm : HarmonicOnNhd (fun z ↦ (Φ z).im) (ball y R)) (hp_zero : (Φ (y + R • e)).im = 0)
    (hpos : ∀ z ∈ closedBall y R, z ≠ y + R • e → 0 < (Φ z).im) :
    fderiv ℝ (fun z ↦ (Φ z).im) (y + R • e) e < 0 :=
  TauCeti.fderiv_neg_of_harmonicOnNhd_of_gt_closedBall hR he hcont hdiff hharm
    fun z hz hne ↦ hp_zero.symm ▸ hpos z hz hne

/-- **Hopf boundary-point derivative nonvanishing for conformal maps to the upper half-plane**: if
`Φ` is holomorphic on `ball y R` (`R > 0`), complex-differentiable at `p = y + R • e` (`‖e‖ = 1`),
and `(Φ ·).im` is continuous on `closedBall y R`, zero at `p`, and strictly positive on
`closedBall y R \ {p}`, then `0 < ‖deriv Φ (y + R • e)‖`. -/
theorem norm_deriv_pos_of_harmonicOnNhd_im_pos {Φ : ℂ → ℂ} {y e : ℂ} {R : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1) (hΦ_ball : DifferentiableOn ℂ Φ (ball y R))
    (hcont : ContinuousOn (fun z ↦ (Φ z).im) (closedBall y R))
    (hΦ_p : DifferentiableAt ℂ Φ (y + R • e)) (hp_zero : (Φ (y + R • e)).im = 0)
    (hpos : ∀ z ∈ closedBall y R, z ≠ y + R • e → 0 < (Φ z).im) :
    0 < ‖deriv Φ (y + R • e)‖ := by
  have hharm : HarmonicOnNhd (fun z ↦ (Φ z).im) (ball y R) := fun z hz ↦
    AnalyticAt.harmonicAt_im (hΦ_ball.analyticAt (isOpen_ball.mem_nhds hz))
  have him_diff : DifferentiableAt ℝ (fun z ↦ (Φ z).im) (y + R • e) :=
    Complex.imCLM.differentiableAt.comp (y + R • e) (hΦ_p.restrictScalars ℝ)
  have hneg := fderiv_im_neg_of_harmonicOnNhd_im_pos hR he hcont him_diff hharm hp_zero hpos
  rw [norm_pos_iff]; intro hderiv0
  have hfderiv0 : fderiv ℝ Φ (y + R • e) = 0 := by
    rw [hΦ_p.hasDerivAt.complexToReal_fderiv.fderiv, hderiv0]; simp
  have him_fderiv0 : fderiv ℝ (fun z ↦ (Φ z).im) (y + R • e) = 0 := by
    change fderiv ℝ (Complex.imCLM ∘ Φ) (y + R • e) = 0
    rw [fderiv_comp (y + R • e) Complex.imCLM.differentiableAt (hΦ_p.restrictScalars ℝ),
      hfderiv0, ContinuousLinearMap.comp_zero]
  rw [him_fderiv0, zero_apply] at hneg; exact lt_irrefl 0 hneg

end PlanarHalfBallAndConformalCap

end Complex

