/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.FrickeContinuity

import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement

/-!
# Symmetric-Cone Averaging and Equivariant Quotient Diffeomorphisms

Develops the positive-definite symmetric `2 × 2` matrix cone model `InCone ⊆ ℝ × ℝ × ℝ` with its
linear `PSL(2, ℝ)` action `pslConeAction`, smooth partition-of-unity equivariant averaging
`exists_cone_tube_map` over Fricke representations, and smooth descent `descendEquivariantDiffeo`
of bi-Lipschitz `(Γ₀, Γ_S)`-equivariant maps `ℍ → ℍ` to closed Riemannian quotient surfaces.

## Main definitions

* `PaperLib.WeilPetersson.uhpToCone`, `PaperLib.WeilPetersson.InCone`,
  `PaperLib.WeilPetersson.coneToUHP`, `PaperLib.WeilPetersson.coneToComplex`,
  `PaperLib.WeilPetersson.pslConeAction`: positive symmetric `2 × 2` matrix cone model on
  `ℝ × ℝ × ℝ` with its linear `PSL(2, ℝ)` action.

## Main results

* `PaperLib.WeilPetersson.coneToUHP_uhpToCone`, `PaperLib.WeilPetersson.uhpToCone_smul`,
  `PaperLib.WeilPetersson.inCone_pslConeAction`, `PaperLib.WeilPetersson.coneToUHP_pslConeAction`,
  `PaperLib.WeilPetersson.isOpen_inCone`, `PaperLib.WeilPetersson.contDiffAt_coneToComplex`,
  `PaperLib.WeilPetersson.contDiffAt_coneToUHP`, `PaperLib.WeilPetersson.contMDiff_uhpToCone`,
  `PaperLib.WeilPetersson.continuous_pslConeAction`: equivariance, smoothness, and inverse
  identities on the symmetric cone.
* `PaperLib.WeilPetersson.descendEquivariantDiffeo`: descends a smooth equivariant map `ℍ → ℍ`
  with uniform `(1 ± δ)` tangent distortion and quotient injectivity to a smooth diffeomorphism
  between closed Riemannian quotient surfaces.
* `PaperLib.WeilPetersson.exists_cone_tube_map`: constructs a globally smooth, jointly
  `C¹`-continuous, `(Γ₀, ρ)`-equivariant partition-of-unity cone map centered at `uhpToCone`.

## References

* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progr. Math. **106**, Birkhäuser,
  1992 (`doi:10.1007/978-0-8176-4992-0`).
* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Springer, 1992
  (`doi:10.1007/978-4-431-68174-8`).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology
  UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane WeilPetersson
open scoped ContDiff ENNReal InnerProductSpace Manifold MatrixGroups Pointwise

namespace PaperLib.WeilPetersson

/-! ### 1. Symmetric `2 × 2` Cone Model for Equivariant Averaging -/

private lemma uhp_ofComplex_coe {c : ℂ} (hc : 0 < c.im) : (ofComplex c : ℂ) = c :=
  congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hc)

private lemma uhp_ofComplex_self (z : ℍ) : ofComplex (z : ℂ) = z :=
  UpperHalfPlane.ext (uhp_ofComplex_coe z.im_pos)

private lemma contMDiffAt_ofComplex (z : ℍ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ofComplex (z : ℂ) := by
  rw [_root_.contMDiffAt_iff (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))]
  have ho : IsOpen {c : ℂ | 0 < c.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨by rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuousAt_iff]
             have hev : (fun c : ℂ ↦ (ofComplex c : ℂ)) =ᶠ[𝓝 (z : ℂ)] id := by
               filter_upwards [ho.mem_nhds z.im_pos] with c hc; exact uhp_ofComplex_coe hc
             exact continuousAt_id.congr hev.symm, ?_⟩
  have hloc : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (z : ℂ) ofComplex =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [ho.mem_nhds z.im_pos] with c hc
    simp only [writtenInExtChartAt, Function.comp_apply, id_eq]; exact uhp_ofComplex_coe hc
  exact contDiffWithinAt_id.congr_of_eventuallyEq (hloc.filter_mono nhdsWithin_le_nhds)
    hloc.self_of_nhds

private lemma contMDiffAt_coe_uhp (z : ℍ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℍ ↦ (w : ℂ)) z := by
  rw [_root_.contMDiffAt_iff (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))]
  refine ⟨UpperHalfPlane.continuous_coe.continuousAt, ?_⟩
  have ho : IsOpen {c : ℂ | 0 < c.im} := isOpen_lt continuous_const Complex.continuous_im
  have hloc : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z (fun w : ℍ ↦ (w : ℂ)) =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [ho.mem_nhds z.im_pos] with c hc
    have hs : (extChartAt 𝓘(ℝ, ℂ) z).symm c = ofComplex c := UpperHalfPlane.ext <|
      ((extChartAt 𝓘(ℝ, ℂ) z).right_inv (by simpa using hc)).trans (uhp_ofComplex_coe hc).symm
    simp only [writtenInExtChartAt, Function.comp_apply, hs, id_eq]; exact uhp_ofComplex_coe hc
  rw [show (extChartAt 𝓘(ℝ, ℂ) z) z = (z : ℂ) from by simp]
  exact contDiffWithinAt_id.congr_of_eventuallyEq (hloc.filter_mono nhdsWithin_le_nhds)
    hloc.self_of_nhds

/-- Embedding `ℍ → ℝ × ℝ × ℝ` sending `z = x + i y` to `((x² + y²)/y, x/y, 1/y)`. -/
@[expose] def uhpToCone (z : UpperHalfPlane) : ℝ × ℝ × ℝ :=
  ((z.re ^ 2 + z.im ^ 2) / z.im, z.re / z.im, 1 / z.im)

/-- Open positive-definite symmetric `2 × 2` matrix cone `{(a, b, c) | c > 0, ac - b² > 0}`. -/
@[expose] def InCone (v : ℝ × ℝ × ℝ) : Prop :=
  0 < v.snd.snd ∧ 0 < v.fst * v.snd.snd - v.snd.fst ^ 2

/-- Scale-invariant projection `InCone → ℍ` sending `(a, b, c)` to `(b + i √(ac - b²)) / c`. -/
@[expose] def coneToUHP (v : ℝ × ℝ × ℝ) (hv : InCone v) : UpperHalfPlane :=
  ⟨⟨v.snd.fst / v.snd.snd, Real.sqrt (v.fst * v.snd.snd - v.snd.fst ^ 2) / v.snd.snd⟩,
    div_pos (Real.sqrt_pos.mpr hv.right) hv.left⟩

/-- Every point in the image of `uhpToCone` lies in `InCone`. -/
theorem inCone_uhpToCone (z : UpperHalfPlane) : InCone (uhpToCone z) := by
  have hz : 0 < z.im := z.im_pos; refine ⟨div_pos one_pos hz, ?_⟩; simp only [uhpToCone]
  linarith [show (z.re ^ 2 + z.im ^ 2) / z.im * (1 / z.im) - (z.re / z.im) ^ 2 = 1 by
    field_simp; ring]

/-- `coneToUHP` is a left inverse to `uhpToCone`. -/
theorem coneToUHP_uhpToCone (z : UpperHalfPlane)
    (hv : InCone (uhpToCone z) := inCone_uhpToCone z) :
    coneToUHP (uhpToCone z) hv = z := by
  have hz : 0 < z.im := z.im_pos; apply UpperHalfPlane.ext_re_im
  · change z.re / z.im / (1 / z.im) = z.re; field_simp
  · change Real.sqrt ((z.re ^ 2 + z.im ^ 2) / z.im * (1 / z.im) - (z.re / z.im) ^ 2) /
      (1 / z.im) = z.im
    rw [show (z.re ^ 2 + z.im ^ 2) / z.im * (1 / z.im) - (z.re / z.im) ^ 2 = 1 by
      field_simp; ring, Real.sqrt_one]; field_simp

private def slConeFun (A : SL(2, ℝ)) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0; let b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0; let d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  let (p, q, r) := v
  (a ^ 2 * p + 2 * a * b * q + b ^ 2 * r, a * c * p + (a * d + b * c) * q + b * d * r,
    c ^ 2 * p + 2 * c * d * q + d ^ 2 * r)

private def slConeLinear (A : SL(2, ℝ)) : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun := slConeFun A
  map_add' _ _ := by ext <;> simp [slConeFun] <;> ring
  map_smul' _ _ := by ext <;> simp [slConeFun] <;> ring

private def slConeMonoidHom : SL(2, ℝ) →* ((ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) where
  toFun := slConeLinear
  map_one' := LinearMap.ext fun ⟨p, q, r⟩ ↦ by
    change slConeFun 1 (p, q, r) = (p, q, r)
    have : ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 ∧
        ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
        ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
        ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
    simp only [slConeFun, this.1, this.2.1, this.2.2.1, this.2.2.2]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  map_mul' A B := LinearMap.ext fun ⟨p, q, r⟩ ↦ by
    change slConeFun (A * B) (p, q, r) = slConeFun A (slConeFun B (p, q, r))
    have hmul : ∀ i j : Fin 2, ((A * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
        (A : Matrix (Fin 2) (Fin 2) ℝ) i 0 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
        (A : Matrix (Fin 2) (Fin 2) ℝ) i 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 j := fun i j ↦ by
      have := congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul A B) i) j
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [slConeFun, hmul 0 0, hmul 0 1, hmul 1 0, hmul 1 1]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma slConeMonoidHom_center {A : SL(2, ℝ)}
    (hA : A ∈ Subgroup.center SL(2, ℝ)) : slConeMonoidHom A = 1 := by
  obtain ⟨r, hr2, hrM⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  simp only [Fintype.card_fin] at hr2
  refine LinearMap.ext fun ⟨p, q, s⟩ ↦ ?_; change slConeFun A (p, q, s) = (p, q, s)
  simp only [slConeFun, show (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = r by
      simpa using (congrFun (congrFun hrM 0) 0).symm,
    show (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 by simpa using (congrFun (congrFun hrM 0) 1).symm,
    show (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 by simpa using (congrFun (congrFun hrM 1) 0).symm,
    show (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = r by simpa using (congrFun (congrFun hrM 1) 1).symm]
  exact Prod.ext (by linear_combination p * hr2)
    (Prod.ext (by linear_combination q * hr2) (by linear_combination s * hr2))

private def pslConeActionHom : PSL(2, ℝ) →* ((ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) :=
  QuotientGroup.lift (Subgroup.center SL(2, ℝ)) slConeMonoidHom
    (fun _ hA ↦ slConeMonoidHom_center hA)

/-- Linear action of `PSL(2, ℝ)` on `ℝ × ℝ × ℝ` induced by `X ↦ A X Aᵀ`. -/
def pslConeAction (q : PSL(2, ℝ)) : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) := pslConeActionHom q

/-- The identity in `PSL(2, ℝ)` acts trivially on `ℝ × ℝ × ℝ`. -/
@[simp] theorem pslConeAction_one : pslConeAction 1 = 1 := pslConeActionHom.map_one

/-- Multiplicativity of the linear `PSL(2, ℝ)` cone action. -/
theorem pslConeAction_mul (q₁ q₂ : PSL(2, ℝ)) :
    pslConeAction (q₁ * q₂) = pslConeAction q₁ * pslConeAction q₂ := pslConeActionHom.map_mul q₁ q₂

/-- Left-inverse identity for `pslConeAction`. -/
@[simp] theorem pslConeAction_inv_apply (q : PSL(2, ℝ)) (v : ℝ × ℝ × ℝ) :
    pslConeAction q⁻¹ (pslConeAction q v) = v := by
  have h : pslConeAction q⁻¹ * pslConeAction q = 1 := by
    rw [← pslConeAction_mul, inv_mul_cancel, pslConeAction_one]
  exact congrArg (fun f : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) ↦ f v) h

private lemma sl_det_entries (A : SL(2, ℝ)) :
    (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
  have h := A.det_coe; rwa [Matrix.det_fin_two] at h

/-- Equivariance of `uhpToCone` under `PSL(2, ℝ)`:
`uhpToCone (q • z) = pslConeAction q (uhpToCone z)`. -/
theorem uhpToCone_smul (q : PSL(2, ℝ)) (z : UpperHalfPlane) :
    uhpToCone (q • z) = pslConeAction q (uhpToCone z) := by
  induction q using QuotientGroup.induction_on with | H A =>
  rw [pslMk_smul]; change uhpToCone (A • z) = slConeLinear A (uhpToCone z)
  set a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0; set b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0; set d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet : a * d - b * c = 1 := sl_det_entries A; have hz : 0 < z.im := z.im_pos
  set denom_sq := (c * z.re + d) ^ 2 + (c * z.im) ^ 2
  have hdenom_pos : 0 < denom_sq := by
    by_cases hc : c = 0
    · have : 0 < d ^ 2 := sq_pos_of_ne_zero fun hd ↦ by rw [hc, hd] at hdet; norm_num at hdet
      dsimp only [denom_sq]; rw [hc]; simpa using this
    · have : 0 < (c * z.im) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hc hz.ne')
      dsimp only [denom_sq]; positivity
  have hcoe : ((A • z : UpperHalfPlane) : ℂ) =
      ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
    simpa [a, b, c, d] using UpperHalfPlane.coe_specialLinearGroup_apply A z
  have hns_den : Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) = denom_sq := by
    simp only [denom_sq, Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have hre_az : (A • z).re =
      ((a * z.re + b) * (c * z.re + d) + a * c * z.im ^ 2) / denom_sq := by
    change ((A • z : UpperHalfPlane) : ℂ).re = _; rw [hcoe, Complex.div_re, hns_den]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]; ring
  have him_az : (A • z).im = z.im / denom_sq := by
    change ((A • z : UpperHalfPlane) : ℂ).im = _; rw [hcoe, Complex.div_im, hns_den]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    calc a * z.im * (c * z.re + d) / denom_sq - (a * z.re + b) * (c * z.im) / denom_sq
        = ((a * d - b * c) * z.im) / denom_sq := by ring
      _ = z.im / denom_sq := by rw [hdet, one_mul]
  have hnorm_az : (A • z).re ^ 2 + (A • z).im ^ 2 =
      ((a * z.re + b) ^ 2 + (a * z.im) ^ 2) / denom_sq := by
    have hsq := congrArg Complex.normSq hcoe; rw [map_div₀, hns_den] at hsq
    rw [show Complex.normSq ((A • z : UpperHalfPlane) : ℂ) = (A • z).re ^ 2 + (A • z).im ^ 2 by
        rw [Complex.normSq_apply]; simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring,
      show Complex.normSq ((a : ℂ) * (z : ℂ) + (b : ℂ)) = (a * z.re + b) ^ 2 + (a * z.im) ^ 2 by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero,
          UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring] at hsq
    exact hsq
  simp only [uhpToCone, slConeLinear, LinearMap.coe_mk, AddHom.coe_mk, slConeFun]
  exact Prod.ext (by rw [hnorm_az, him_az]; field_simp; ring)
    (Prod.ext (by rw [hre_az, him_az]; field_simp; ring)
      (by rw [him_az]; dsimp only [denom_sq]; field_simp; ring))

/-- The positive cone `InCone` is invariant under `pslConeAction q` for all `q : PSL(2, ℝ)`. -/
theorem inCone_pslConeAction (q : PSL(2, ℝ)) {v : ℝ × ℝ × ℝ} (hv : InCone v) :
    InCone (pslConeAction q v) := by
  induction q using QuotientGroup.induction_on with | H A =>
  rcases v with ⟨p, s, r⟩; rcases hv with ⟨hr, hdet_v⟩; change InCone (slConeFun A (p, s, r))
  set a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0; set b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0; set d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdetA : a * d - b * c = 1 := sl_det_entries A
  dsimp only [InCone, slConeFun] at hr hdet_v ⊢; refine ⟨?_, ?_⟩
  · have hmul : (c ^ 2 * p + 2 * c * d * s + d ^ 2 * r) * r =
        c ^ 2 * (p * r - s ^ 2) + (c * s + d * r) ^ 2 := by ring
    have hpos : 0 < c ^ 2 * (p * r - s ^ 2) + (c * s + d * r) ^ 2 := by
      by_cases hc : c = 0
      · have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero fun hd ↦ by
          rw [hc, hd] at hdetA; norm_num at hdetA
        rw [hc]; simpa using (mul_pos hd2 (sq_pos_of_pos hr)).trans_eq (by ring)
      · have : 0 < c ^ 2 := sq_pos_of_ne_zero hc; nlinarith [sq_nonneg (c * s + d * r)]
    nlinarith
  · rwa [show (a ^ 2 * p + 2 * a * b * s + b ^ 2 * r) * (c ^ 2 * p + 2 * c * d * s + d ^ 2 * r) -
        (a * c * p + (a * d + b * c) * s + b * d * r) ^ 2 =
        (a * d - b * c) ^ 2 * (p * r - s ^ 2) by ring, hdetA, one_pow, one_mul]

private lemma coneToUHP_smul_pos {t : ℝ} (ht : 0 < t) {v : ℝ × ℝ × ℝ}
    (hv : InCone v) (htv : InCone (t • v)) : coneToUHP (t • v) htv = coneToUHP v hv := by
  rcases v with ⟨p, s, r⟩; have hr : 0 < r := hv.left; apply UpperHalfPlane.ext_re_im
  · change (t * s) / (t * r) = s / r; field_simp
  · change Real.sqrt ((t * p) * (t * r) - (t * s) ^ 2) / (t * r) = Real.sqrt (p * r - s ^ 2) / r
    rw [show (t * p) * (t * r) - (t * s) ^ 2 = t ^ 2 * (p * r - s ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]; field_simp

private lemma eq_sqrt_smul_uhpToCone {v : ℝ × ℝ × ℝ} (hv : InCone v) :
    v = Real.sqrt (v.fst * v.snd.snd - v.snd.fst ^ 2) • uhpToCone (coneToUHP v hv) := by
  rcases v with ⟨p, s, r⟩; rcases hv with ⟨hr, hdet⟩
  set t := Real.sqrt (p * r - s ^ 2); have ht_pos : 0 < t := Real.sqrt_pos.mpr hdet
  have ht_sq : t ^ 2 = p * r - s ^ 2 := Real.sq_sqrt hdet.le
  simp only [uhpToCone, coneToUHP, Prod.smul_mk, smul_eq_mul]
  change (p, s, r) = (t * (((s / r) ^ 2 + (t / r) ^ 2) / (t / r)),
    t * ((s / r) / (t / r)), t * (1 / (t / r)))
  exact Prod.ext (by field_simp; linear_combination -ht_sq)
    (Prod.ext (by field_simp) (by field_simp))

/-- Equivariance of `coneToUHP` under `PSL(2, ℝ)`:
`coneToUHP (pslConeAction q v) _ = q • coneToUHP v hv`. -/
theorem coneToUHP_pslConeAction (q : PSL(2, ℝ)) {v : ℝ × ℝ × ℝ} (hv : InCone v)
    (hqv : InCone (pslConeAction q v) := inCone_pslConeAction q hv) :
    coneToUHP (pslConeAction q v) hqv = q • coneToUHP v hv := by
  set t := Real.sqrt (v.fst * v.snd.snd - v.snd.fst ^ 2)
  have ht : 0 < t := Real.sqrt_pos.mpr hv.right
  have hact : pslConeAction q v = t • uhpToCone (q • coneToUHP v hv) := by
    calc pslConeAction q v = pslConeAction q (t • uhpToCone (coneToUHP v hv)) := by
            rw [← eq_sqrt_smul_uhpToCone hv]
      _ = t • uhpToCone (q • coneToUHP v hv) := by rw [map_smul, uhpToCone_smul]
  have hin : InCone (t • uhpToCone (q • coneToUHP v hv)) := hact ▸ hqv
  calc coneToUHP (pslConeAction q v) hqv
      = coneToUHP (t • uhpToCone (q • coneToUHP v hv)) hin := by congr 1
    _ = coneToUHP (uhpToCone (q • coneToUHP v hv)) (inCone_uhpToCone _) :=
          coneToUHP_smul_pos ht (inCone_uhpToCone _) hin
    _ = q • coneToUHP v hv := coneToUHP_uhpToCone _

/-- The positive symmetric `2 × 2` cone `InCone` is open in `ℝ × ℝ × ℝ`. -/
theorem isOpen_inCone : IsOpen {v : ℝ × ℝ × ℝ | InCone v} :=
  (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
    (isOpen_lt continuous_const ((continuous_fst.mul (continuous_snd.comp continuous_snd)).sub
      ((continuous_fst.comp continuous_snd).pow 2)))

/-- Complex-valued smooth extension of `coneToUHP` to `ℝ × ℝ × ℝ`. -/
@[expose] def coneToComplex (v : ℝ × ℝ × ℝ) : ℂ :=
  ((v.snd.fst / v.snd.snd : ℝ) : ℂ) +
    Complex.I * ((Real.sqrt (v.fst * v.snd.snd - v.snd.fst ^ 2) / v.snd.snd : ℝ) : ℂ)

/-- On `InCone`, `coneToComplex` coincides with the coercion of `coneToUHP` to `ℂ`. -/
theorem coneToComplex_eq_coneToUHP {v : ℝ × ℝ × ℝ} (hv : InCone v) :
    coneToComplex v = (coneToUHP v hv : ℂ) := by
  apply Complex.ext <;> simp [coneToComplex, coneToUHP]

/-- `coneToComplex` is `C^∞` smooth at every point of `InCone`. -/
theorem contDiffAt_coneToComplex {v : ℝ × ℝ × ℝ} (hv : InCone v) :
    ContDiffAt ℝ ∞ coneToComplex v := by
  have hp : ContDiff ℝ ∞ (fun w : ℝ × ℝ × ℝ ↦ w.fst) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff
  have hq : ContDiff ℝ ∞ (fun w : ℝ × ℝ × ℝ ↦ w.snd.fst) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff
  have hr : ContDiff ℝ ∞ (fun w : ℝ × ℝ × ℝ ↦ w.snd.snd) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff
  have hsqrt := ((hp.contDiffAt.mul hr.contDiffAt).sub (hq.contDiffAt.pow 2)).sqrt hv.right.ne'
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp v
    (hq.contDiffAt.div hr.contDiffAt hv.left.ne')).add
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp v
      (hsqrt.div hr.contDiffAt hv.left.ne')))

/-- `coneToUHP` is `C^∞` smooth on the open cone `InCone`. -/
theorem contDiffAt_coneToUHP [DecidablePred InCone] {v : ℝ × ℝ × ℝ} (hv : InCone v) :
    ContDiffAt ℝ ∞
      (fun w : ℝ × ℝ × ℝ ↦ if hw : InCone w then (coneToUHP w hw : ℂ) else 0) v := by
  refine (contDiffAt_coneToComplex hv).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_inCone.mem_nhds hv] with w hw
  rw [dite_eq_left hw, coneToComplex_eq_coneToUHP hw]

/-- `uhpToCone : ℍ → ℝ × ℝ × ℝ` is `C^∞` smooth. -/
theorem contMDiff_uhpToCone :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ uhpToCone := fun z ↦
  ((((Complex.reCLM.contDiff.contDiffAt.pow 2).add (Complex.imCLM.contDiff.contDiffAt.pow 2)).div
    Complex.imCLM.contDiff.contDiffAt z.im_ne_zero).prodMk
    ((Complex.reCLM.contDiff.contDiffAt.div Complex.imCLM.contDiff.contDiffAt z.im_ne_zero).prodMk
      (contDiffAt_const.div Complex.imCLM.contDiff.contDiffAt z.im_ne_zero))).contMDiffAt.comp z
    (contMDiffAt_coe_uhp z)

/-- Joint continuity of `(q, v) ↦ pslConeAction q v` on `PSL(2, ℝ) × (ℝ × ℝ × ℝ)`. -/
@[fun_prop] theorem continuous_pslConeAction :
    Continuous (fun p : PSL(2, ℝ) × (ℝ × ℝ × ℝ) ↦ pslConeAction p.fst p.snd) := by
  rw [(QuotientGroup.isOpenQuotientMap_mk.prodMap
    IsOpenQuotientMap.id).isQuotientMap.continuous_iff]
  have hent : ∀ i j : Fin 2, Continuous
      (fun p : SL(2, ℝ) × (ℝ × ℝ × ℝ) ↦ (p.fst : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
    fun i j ↦ (_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp
      (continuous_induced_dom.comp continuous_fst))
  change Continuous (fun p : SL(2, ℝ) × (ℝ × ℝ × ℝ) ↦ slConeFun p.fst p.snd)
  simp only [slConeFun]; fun_prop


/-! ### 2. Smooth Descent and Equivariant Partition-of-Unity Cone Averaging -/

private local instance instSpectrumContMDiffConstSMulRealPSL2 :
    ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ PSL(2, ℝ) ℍ :=
  ContMDiffConstSMul.restrictScalars ℝ UpperHalfPlane.instContMDiffConstSMulPSL2

private lemma isOpenMap_quotientSurface_mk (Γ : Subgroup PSL(2, ℝ)) :
    IsOpenMap (QuotientSurface.mk Γ) := fun U hU ↦ by
  change IsOpen (Quotient.mk (orbitRel Γ ℍ) '' U)
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have hpre : Quotient.mk (orbitRel Γ ℍ) ⁻¹' (Quotient.mk (orbitRel Γ ℍ) '' U) =
      ⋃ γ : Γ, (fun z : ℍ ↦ γ.val • z) ⁻¹' U := by
    ext w; simp only [mem_preimage, mem_image, mem_iUnion]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun ⟨γ, hγ⟩ ↦ ⟨γ.val • w, hγ, Quotient.sound ⟨γ, rfl⟩⟩⟩
    obtain ⟨γ, hγ⟩ := Quotient.exact heq; refine ⟨γ, ?_⟩; rw [show γ.val • w = u from hγ]; exact hu
  change IsOpen (Quotient.mk (orbitRel Γ ℍ) ⁻¹' (Quotient.mk (orbitRel Γ ℍ) '' U))
  rw [hpre]; exact isOpen_iUnion fun γ ↦ hU.preimage (continuous_const_smul γ.val)

private lemma chartAt_uhp_proj (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (x y : QuotientSurface Γ) (hy : y ∈ (chartAt ℍ x).source) :
    QuotientSurface.mk Γ (chartAt ℍ x y) = y := by
  obtain ⟨s, _, hs_eq, hs_proj⟩ := TauCeti.exists_trans_eq_of_mem_atlas_quotient (G := Γ) (M := ℍ)
    (H := ℍ) (chart_mem_atlas ℍ x)
  have hs : s = chartAt ℍ x := by simpa using hs_eq
  subst hs; exact hs_proj y hy

private lemma contMDiffAt_chartAt_symm (Δ : Subgroup PSL(2, ℝ)) [DiscreteTopology Δ]
    [IsCancelSMul Δ ℍ] (x : QuotientSurface Δ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℍ x).symm (chartAt ℍ x x) := by
  rw [_root_.contMDiffAt_iff (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))]
  refine ⟨(chartAt ℍ x).continuousAt_symm (mem_chart_target ℍ x), ?_⟩
  let z₀ : ℍ := chartAt ℍ x x; let ez := extChartAt 𝓘(ℝ, ℂ) z₀
  have hsrc : (chartAt ℍ x).symm z₀ = x := (chartAt ℍ x).left_inv (mem_chart_source ℍ x)
  have hloc : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z₀ (chartAt ℍ x).symm =ᶠ[𝓝 (ez z₀)] id := by
    have ho : IsOpen (ez.target ∩ ez.symm ⁻¹' (chartAt ℍ x).target) :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) z₀).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) _) (chartAt ℍ x).open_target
    have hmem : ez z₀ ∈ ez.target ∩ ez.symm ⁻¹' (chartAt ℍ x).target :=
      ⟨mem_extChartAt_target (I := 𝓘(ℝ, ℂ)) z₀, by
        change ez.symm (ez z₀) ∈ (chartAt ℍ x).target
        rw [ez.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)]; exact mem_chart_target ℍ x⟩
    filter_upwards [ho.mem_nhds hmem] with w hw
    simp only [writtenInExtChartAt, Function.comp_apply, id_eq, hsrc]
    change ez ((chartAt ℍ x) ((chartAt ℍ x).symm (ez.symm w))) = w
    rw [(chartAt ℍ x).right_inv hw.2, ez.right_inv hw.1]
  exact contDiffWithinAt_id.congr_of_eventuallyEq (hloc.filter_mono nhdsWithin_le_nhds)
    hloc.self_of_nhds

private lemma contMDiff_quotientSurface_mk (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (QuotientSurface.mk Γ) := fun z ↦ by
  set x := QuotientSurface.mk Γ z
  obtain ⟨γ, hγ⟩ := Quotient.exact (chartAt_uhp_proj Γ x x (mem_chart_source ℍ x))
  have hγ_eq : γ.val • z = chartAt ℍ x x := by simpa [Subgroup.smul_def] using hγ
  have hev : ∀ᶠ w in 𝓝 z, γ.val • w ∈ (chartAt ℍ x).target :=
    ((continuous_const_smul γ.val).continuousAt).eventually ((chartAt ℍ x).open_target.mem_nhds
      (by dsimp only; rw [hγ_eq]; exact mem_chart_target ℍ x))
  obtain ⟨_, hw₀⟩ := TauCeti.exists_symm_eq_quotientMk_of_mem_atlas_quotient (G := Γ) (M := ℍ)
    (H := ℍ) (chart_mem_atlas ℍ x)
  have hloc : QuotientSurface.mk Γ =ᶠ[𝓝 z] fun w ↦ (chartAt ℍ x).symm (γ.val • w) := by
    filter_upwards [hev] with w hw
    erw [(hw₀ (γ.val • w) hw).2]; exact Quotient.sound ⟨γ⁻¹, by simp [Subgroup.smul_def]⟩
  exact ((contMDiffAt_chartAt_symm Γ x).comp_of_eq
    ((contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := ∞) γ.val).contMDiffAt)
    hγ_eq).congr_of_eventuallyEq hloc

private def pslConeCLM (q : PSL(2, ℝ)) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (pslConeAction q).toContinuousLinearMap

private lemma continuous_pslConeCLM : Continuous pslConeCLM := by
  rw [continuous_iff_continuousAt]; intro q₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hce (e : ℝ × ℝ × ℝ) : Continuous (fun q ↦ pslConeAction q e) :=
    continuous_pslConeAction.comp (continuous_id.prodMk continuous_const)
  filter_upwards [Metric.tendsto_nhds.mp ((hce (1, 0, 0)).tendsto q₀) (ε / 4) (by linarith),
    Metric.tendsto_nhds.mp ((hce (0, 1, 0)).tendsto q₀) (ε / 4) (by linarith),
    Metric.tendsto_nhds.mp ((hce (0, 0, 1)).tendsto q₀) (ε / 4) (by linarith)] with q h₁ h₂ h₃
  rw [dist_eq_norm] at h₁ h₂ h₃ ⊢
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    (by linarith : 3 * (ε / 4) < ε)
  rw [show (pslConeCLM q - pslConeCLM q₀) v =
      v.fst • (pslConeAction q (1, 0, 0) - pslConeAction q₀ (1, 0, 0)) +
      v.snd.fst • (pslConeAction q (0, 1, 0) - pslConeAction q₀ (0, 1, 0)) +
      v.snd.snd • (pslConeAction q (0, 0, 1) - pslConeAction q₀ (0, 0, 1)) by
    conv_lhs => rw [show v = v.fst • (1, 0, 0) + v.snd.fst • (0, 1, 0) +
      v.snd.snd • (0, 0, 1) by ext <;> simp]
    simp only [sub_apply, pslConeCLM, LinearMap.coe_toContinuousLinearMap', map_add, map_smul]]
  have hfst : ‖v.fst‖ ≤ ‖v‖ := le_max_left _ _
  have hsnd₁ : ‖v.snd.fst‖ ≤ ‖v‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hsnd₂ : ‖v.snd.snd‖ ≤ ‖v‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hn₁ := (norm_smul_le v.fst _).trans (mul_le_mul hfst h₁.le (norm_nonneg _) (norm_nonneg v))
  have hn₂ := (norm_smul_le v.snd.fst _).trans
    (mul_le_mul hsnd₁ h₂.le (norm_nonneg _) (norm_nonneg v))
  have hn₃ := (norm_smul_le v.snd.snd _).trans
    (mul_le_mul hsnd₂ h₃.le (norm_nonneg _) (norm_nonneg v))
  calc ‖_‖ ≤ ‖v.fst • _ + v.snd.fst • _‖ + ‖v.snd.snd • _‖ := norm_add_le _ _
    _ ≤ (‖v.fst • _‖ + ‖v.snd.fst • _‖) + ‖v.snd.snd • _‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 3 * (ε / 4) * ‖v‖ := by linarith

private lemma continuousAt_smulRight_prod {X : Type*} [TopologicalSpace X]
    {L : X → (ℂ →L[ℝ] ℝ)} {v : X → ℝ × ℝ × ℝ} {x₀ : X}
    (hL : ContinuousAt L x₀) (hv : ContinuousAt v x₀) :
    ContinuousAt (fun x ↦ (L x).smulRight (v x)) x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  set M := max (‖v x₀‖ + 1) (‖L x₀‖ + 1)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  filter_upwards [Metric.tendsto_nhds.mp hL.tendsto (ε / (3 * M)) (by positivity),
    Metric.tendsto_nhds.mp hv.tendsto (min 1 (ε / (3 * M)))
      (lt_min one_pos (by positivity))] with x hxL hxv
  rw [dist_eq_norm] at hxL hxv ⊢
  have hv_le : ‖v x‖ ≤ M := by
    have : ‖v x‖ ≤ ‖v x₀‖ + ‖v x - v x₀‖ := by
      simpa [add_sub_cancel] using norm_add_le (v x₀) (v x - v x₀)
    exact (this.trans (by linarith [hxv.trans_le (min_le_left _ _)])).trans (le_max_left _ _)
  have hL_le : ‖L x₀‖ ≤ M := (le_add_of_le_of_nonneg le_rfl zero_le_one).trans (le_max_right _ _)
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_)
    (by linarith : (2 * ε / 3) < ε)
  rw [show ((L x).smulRight (v x) - (L x₀).smulRight (v x₀)) u =
      ((L x - L x₀) u) • v x + (L x₀ u) • (v x - v x₀) by
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply]; rw [sub_smul, smul_sub]; abel]
  have ht1 : ‖((L x - L x₀) u) • v x‖ ≤ (ε / (3 * M)) * ‖u‖ * M := by
    rw [norm_smul]; exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ u).trans (by gcongr))
      hv_le (norm_nonneg _) (by positivity)
  have ht2 : ‖(L x₀ u) • (v x - v x₀)‖ ≤ M * ‖u‖ * (ε / (3 * M)) := by
    rw [norm_smul]; exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ u).trans (by gcongr))
      (hxv.trans_le (min_le_right _ _)).le (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by field_simp; ring))

private lemma localInverse_open_smooth {f : ℂ → ℂ} {z₀ : ℂ} {c : ℝ} (hc0 : 0 < c)
    (hf : ContDiffAt ℝ ∞ f z₀) (hinv : ∀ w : ℂ, c * ‖w‖ ≤ ‖fderiv ℝ f z₀ w‖) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z₀ ∈ e.source ∧ f z₀ ∈ e.target ∧
      (∀ w ∈ e.source, e w = f w) ∧ ContDiffAt ℝ ∞ e.symm (f z₀) := by
  have hinj : Function.Injective (fderiv ℝ f z₀).toLinearMap := fun u v huv ↦ by
    have hle := hinv (u - v)
    rw [show (fderiv ℝ f z₀) (u - v) = 0 from by
      rw [map_sub, show (fderiv ℝ f z₀) u = (fderiv ℝ f z₀) v from huv, sub_self], norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))
  let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ f z₀).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hsfd : HasStrictFDerivAt f (eL : ℂ →L[ℝ] ℂ) z₀ :=
    hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
  refine ⟨hsfd.toOpenPartialHomeomorph f, hsfd.mem_toOpenPartialHomeomorph_source,
    hsfd.image_mem_toOpenPartialHomeomorph_target, fun _ _ ↦ rfl, ?_⟩
  have hsym_pt : (hsfd.toOpenPartialHomeomorph f).symm (f z₀) = z₀ := by
    simpa using (hsfd.toOpenPartialHomeomorph f).left_inv hsfd.mem_toOpenPartialHomeomorph_source
  exact (hsfd.toOpenPartialHomeomorph f).contDiffAt_symm (f₀' := eL) (n := ∞)
    hsfd.image_mem_toOpenPartialHomeomorph_target
    (by rw [hsym_pt]; exact (hf.differentiableAt (by simp)).hasFDerivAt) (by rwa [hsym_pt])

private lemma surjective_of_isOpenMap_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] [CompactSpace X] [T2Space Y] [ConnectedSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_open : IsOpenMap f) : Function.Surjective f :=
  Set.range_eq_univ.mp (IsClopen.eq_univ ⟨(isCompact_range hf_cont).isClosed, hf_open.isOpen_range⟩
    (Set.range_nonempty f))


private lemma t2Space_quotientSurface (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    T2Space (QuotientSurface Γ) := by
  let _ := instMetricSpaceQuotientSurface Γ
  exact ⟨fun {x y} hne ↦ have hp := half_pos (dist_pos.mpr hne)
    ⟨ball x _, ball y _, isOpen_ball, isOpen_ball, mem_ball_self hp, mem_ball_self hp,
      disjoint_left.mpr fun z hzx hzy ↦ by
        rw [mem_ball] at hzx hzy; linarith [dist_triangle x z y, dist_comm x z]⟩⟩

private lemma continuous_finset_sum' {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    ext x; exact Finset.sum_insert ha

/-- Any smooth `(Γ₀, Γ_S)`-equivariant map `F : ℍ → ℍ` with uniform `(1 ± δ)` tangent
distortion and quotient injectivity descends to a smooth diffeomorphism between the closed
Riemannian quotient surfaces with `(1 ± δ)²` squared-norm distortion. -/
theorem descendEquivariantDiffeo {g : ℕ} (S₀ S : MarkedClosedSurface g)
    {δ : ℝ} (hδ1 : δ < 1) (F : ℍ → ℍ)
    (hF_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hF_eq : ∀ (α : S₀.group) (z : ℍ),
      F (α.val • z) = ((S₀.marking.symm.trans S.marking) α).val • F z)
    (hF_dist : ∀ (z : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) z),
      (1 - δ) * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z v‖ ∧
        ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z v‖ ≤ (1 + δ) * ‖v‖)
    (hF_inj : ∀ z₁ z₂ : ℍ,
      QuotientSurface.mk S.group (F z₁) = QuotientSurface.mk S.group (F z₂) →
      QuotientSurface.mk S₀.group z₁ = QuotientSurface.mk S₀.group z₂) :
    ∃ Φ : RiemannianQuotientSurface S₀.isClosed ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
        RiemannianQuotientSurface S.isClosed,
      ∀ (x : RiemannianQuotientSurface S₀.isClosed) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        (1 - δ) ^ 2 * ‖v‖ ^ 2 ≤ ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v‖ ^ 2 ∧
        ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v‖ ^ 2 ≤ (1 + δ) ^ 2 * ‖v‖ ^ 2 := by
  have := S₀.isClosed.discrete; have := S₀.isClosed.cancelSMul
  have := S.isClosed.discrete; have := S.isClosed.cancelSMul
  have : CompactSpace (QuotientSurface S₀.group) := S₀.isClosed.compactQuotient
  have : T2Space (QuotientSurface S.group) := t2Space_quotientSurface S.group
  let φ := S₀.marking.symm.trans S.marking
  let π₁ := QuotientSurface.mk S.group
  let Φ₀ : QuotientSurface S₀.group → QuotientSurface S.group :=
    Quotient.lift (fun z ↦ π₁ (F z)) fun a b ⟨α, hα⟩ ↦ Quotient.sound ⟨φ α, by
      change (φ α).val • F b = F a; rw [← hF_eq α b, show α.val • b = a from hα]⟩
  have hloc : ∀ x : QuotientSurface S₀.group, ∃ q : PSL(2, ℝ),
      (fun y ↦ chartAt ℍ (Φ₀ x) (Φ₀ y)) =ᶠ[𝓝 x] (fun y ↦ q • F (chartAt ℍ x y)) ∧
      Φ₀ =ᶠ[𝓝 x] (fun y ↦ (chartAt ℍ (Φ₀ x)).symm (q • F (chartAt ℍ x y))) ∧
      q • F (chartAt ℍ x x) = chartAt ℍ (Φ₀ x) (Φ₀ x) := fun x ↦ by
    let e₀ := chartAt ℍ x; let e₁ := chartAt ℍ (Φ₀ x); let z := e₀ x
    have hproj : π₁ (e₁ (Φ₀ x)) = π₁ (F z) := by
      change QuotientSurface.mk S.group (chartAt ℍ (Φ₀ x) (Φ₀ x)) = π₁ (F z)
      rw [chartAt_uhp_proj S.group (Φ₀ x) (Φ₀ x) (mem_chart_source ℍ (Φ₀ x))]
      exact congrArg Φ₀ (chartAt_uhp_proj S₀.group x x (mem_chart_source ℍ x)).symm
    obtain ⟨γ₁, hγ₁⟩ := Quotient.exact hproj.symm; set q : PSL(2, ℝ) := γ₁⁻¹.val
    have hpt : q • F z = e₁ (Φ₀ x) := by
      change γ₁.val⁻¹ • F z = _; rw [← show γ₁.val • e₁ (Φ₀ x) = F z from hγ₁, inv_smul_smul]
    have hev : ∀ᶠ y in 𝓝 x, q • F (e₀ y) ∈ e₁.target :=
      (((continuous_const_smul q).continuousAt.comp (hF_smooth.continuous.continuousAt.comp
        (e₀.continuousAt (mem_chart_source ℍ x))))).eventually (e₁.open_target.mem_nhds
          (by dsimp only [Function.comp_apply]; rw [hpt]
              exact e₁.map_source (mem_chart_source ℍ (Φ₀ x))))
    obtain ⟨w₁, hw₁⟩ := TauCeti.exists_symm_eq_quotientMk_of_mem_atlas_quotient (G := S.group)
      (M := ℍ) (H := ℍ) (chart_mem_atlas ℍ (Φ₀ x))
    have hsym : Φ₀ =ᶠ[𝓝 x] fun y ↦ e₁.symm (q • F (e₀ y)) := by
      filter_upwards [e₀.open_source.mem_nhds (mem_chart_source ℍ x), hev] with y hy ht
      have hchart : (chartAt ℍ w₁).symm (q • F (e₀ y)) = q • F (e₀ y) := rfl
      calc Φ₀ y = Φ₀ (QuotientSurface.mk S₀.group (e₀ y)) :=
            congrArg Φ₀ (chartAt_uhp_proj S₀.group x y hy).symm
        _ = QuotientSurface.mk S.group (F (e₀ y)) := rfl
        _ = QuotientSurface.mk S.group ((chartAt ℍ w₁).symm (q • F (e₀ y))) :=
            Quotient.sound ⟨γ₁, by rw [hchart]; simp [q, Subgroup.smul_def, smul_inv_smul]⟩
        _ = e₁.symm (q • F (e₀ y)) := (hw₁ _ ht).2.symm
    refine ⟨q, ?_, hsym, hpt⟩
    filter_upwards [hev, hsym] with y ht hy_eq; rw [hy_eq, e₁.right_inv ht]
  have hΦ₀_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ₀ := fun x ↦ by
    obtain ⟨q, _, hsym, hpt⟩ := hloc x
    exact ((contMDiffAt_chartAt_symm S.group (Φ₀ x)).comp_of_eq
      ((contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := ∞) q).contMDiffAt.comp x
        (hF_smooth.contMDiffAt.comp x
          (TauCeti.contMDiffAt_chartAt_comp x))) hpt).congr_of_eventuallyEq hsym
  have hF_loc_inv : ∀ z : ℍ, ∃ e : OpenPartialHomeomorph ℂ ℂ, (z : ℂ) ∈ e.source ∧
      (F z : ℂ) ∈ e.target ∧ (∀ w ∈ e.source, e w = (F (ofComplex w) : ℂ)) ∧
      ContDiffAt ℝ ∞ e.symm (F z : ℂ) := fun z ↦ by
    let f : ℂ → ℂ := fun c ↦ (F (ofComplex c) : ℂ)
    have hf_eq : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z F =ᶠ[𝓝 (z : ℂ)] f := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos]
        with c hc
      have hs : (extChartAt 𝓘(ℝ, ℂ) z).symm c = ofComplex c := UpperHalfPlane.ext <|
        ((extChartAt 𝓘(ℝ, ℂ) z).right_inv (by simpa using hc)).trans (uhp_ofComplex_coe hc).symm
      simp only [writtenInExtChartAt, Function.comp_apply, hs, f]; rfl
    have hf_cd : ContDiffAt ℝ ∞ f (z : ℂ) := by
      have hcd := (contMDiffAt_iff.mp (hF_smooth z)).2
      rw [show (extChartAt 𝓘(ℝ, ℂ) z) z = (z : ℂ) from by simp] at hcd
      exact (hcd.contDiffAt (by simp)).congr_of_eventuallyEq hf_eq.symm
    have hinv : ∀ w : ℂ, ((1 - δ) * (F z).im / z.im) * ‖w‖ ≤ ‖fderiv ℝ f (z : ℂ) w‖ := fun w ↦ by
      let v : TangentSpace 𝓘(ℝ, ℂ) z := (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm w
      have hw : tangentSpaceCastModel 𝓘(ℝ, ℂ) z v = w :=
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).apply_symm_apply w
      have hmf : tangentSpaceCastModel 𝓘(ℝ, ℂ) (F z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z v) =
          fderiv ℝ f (z : ℂ) w := by
        rw [((hF_smooth z).mdifferentiableAt (by simp)).tangentSpaceCastModel_mfderiv_apply, hw,
          show (extChartAt 𝓘(ℝ, ℂ) z) z = (z : ℂ) from by simp, hf_eq.fderiv_eq]
      have hbd := (hF_dist z v).1
      rw [UpperHalfPlane.norm_tangentSpace z v, hw,
        UpperHalfPlane.norm_tangentSpace (F z), hmf] at hbd
      have hbd' := (le_div_iff₀ (F z).im_pos).mp hbd
      linarith [show (1 - δ) * (F z).im / z.im * ‖w‖ = (1 - δ) * (‖w‖ / z.im) * (F z).im by ring]
    simpa [f, uhp_ofComplex_self z] using localInverse_open_smooth
      (by positivity [sub_pos.mpr hδ1, (F z).im_pos, z.im_pos]) hf_cd hinv
  have hΦ₀_open : IsOpenMap Φ₀ := fun U hU ↦ by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hxU, rfl⟩
    let e₀ := chartAt ℍ x; let e₁ := chartAt ℍ (Φ₀ x); let z := e₀ x
    obtain ⟨q, _, hsym, hpt⟩ := hloc x; obtain ⟨e_inv, he_src, _, he_eq, _⟩ := hF_loc_inv z
    obtain ⟨W, hW_sub, hW_open, hxW⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem ((hU.inter e₀.open_source).mem_nhds ⟨hxU, mem_chart_source ℍ x⟩) hsym)
    set V_c : Set ℂ := UpperHalfPlane.coe '' (e₀ '' W) ∩ e_inv.source ∩ {c : ℂ | 0 < c.im}
    have hVc_open : IsOpen V_c := ((UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
      ((e₀.isOpen_image_iff_of_subset_source (fun y hy ↦ (hW_sub hy).1.2)).mpr hW_open)).inter
      e_inv.open_source).inter (isOpen_lt continuous_const Complex.continuous_im)
    set V₁ : Set ℍ := UpperHalfPlane.coe ⁻¹' (e_inv '' V_c)
    have hFz_V₁ : F z ∈ V₁ := ⟨(z : ℂ), ⟨⟨⟨z, ⟨x, hxW, rfl⟩, rfl⟩, he_src⟩, z.im_pos⟩,
      by rw [he_eq (z : ℂ) he_src, uhp_ofComplex_self z]⟩
    refine _root_.mem_nhds_iff.mpr ⟨e₁.symm '' ((q • ·) '' V₁ ∩ e₁.target), ?_,
      e₁.symm.isOpen_image_of_subset_source (((Homeomorph.smul q).isOpenMap _
        ((e_inv.isOpen_image_of_subset_source hVc_open (fun _ hc ↦ hc.1.2)).preimage
          UpperHalfPlane.continuous_coe)).inter e₁.open_target) (fun _ hw ↦ hw.2),
      ⟨e₁ (Φ₀ x), ⟨hpt ▸ ⟨F z, hFz_V₁, rfl⟩, e₁.map_source (mem_chart_source ℍ (Φ₀ x))⟩,
        e₁.left_inv (mem_chart_source ℍ (Φ₀ x))⟩⟩
    rintro _ ⟨w', ⟨⟨w₀, ⟨c, ⟨⟨⟨z', ⟨y, hyW, rfl⟩, hcz'⟩, hc_src⟩, hc_im⟩, hc_eq⟩, rfl⟩, _⟩, rfl⟩
    have he₀_eq : ofComplex c = e₀ y :=
      UpperHalfPlane.ext ((uhp_ofComplex_coe hc_im).trans hcz'.symm)
    have hF_eq_w₀ : F (e₀ y) = w₀ := UpperHalfPlane.ext (by rw [← he₀_eq, ← he_eq c hc_src, hc_eq])
    refine ⟨y, (hW_sub hyW).1.1, ?_⟩
    have hΦy : Φ₀ y = e₁.symm (q • F (e₀ y)) := (hW_sub hyW).2
    change Φ₀ y = e₁.symm (q • w₀); rw [hΦy, hF_eq_w₀]
  let e_bij : QuotientSurface S₀.group ≃ QuotientSurface S.group := Equiv.ofBijective Φ₀
    ⟨fun x₁ x₂ h ↦ by
      induction x₁ using Quotient.inductionOn with | h z₁ =>
      induction x₂ using Quotient.inductionOn with | h z₂ => exact hF_inj z₁ z₂ h,
    surjective_of_isOpenMap_compact hΦ₀_smooth.continuous hΦ₀_open⟩
  have hΦ₀_symm_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e_bij.symm := fun y' ↦ by
    let x := e_bij.symm y'; have hyx : Φ₀ x = y' := e_bij.apply_symm_apply y'
    let e₀ := chartAt ℍ x; let e₁ := chartAt ℍ y'; let z := e₀ x
    obtain ⟨q, hq_loc, _, hpt⟩ := hloc x
    have hq_loc' : (fun y ↦ e₁ (Φ₀ y)) =ᶠ[𝓝 x] (fun y ↦ q • F (e₀ y)) := by
      simpa only [e₁, hyx] using hq_loc
    have hpt' : q • F z = e₁ y' := by simpa only [e₁, hyx] using hpt
    obtain ⟨e_inv, he_src, he_tgt, he_eq, he_symm_cd⟩ := hF_loc_inv z
    have hq_cont : ContinuousAt (fun y'' ↦ (q⁻¹ • e₁ y'' : ℍ)) y' :=
      (continuous_const_smul q⁻¹).continuousAt.comp (e₁.continuousAt (mem_chart_source ℍ y'))
    have hq_pt : q⁻¹ • e₁ y' = F z := by rw [← hpt', inv_smul_smul]
    let g_inv : QuotientSurface S.group → ℂ := fun y'' ↦ e_inv.symm ((q⁻¹ • e₁ y'' : ℍ) : ℂ)
    have hg_pt : g_inv y' = (z : ℂ) := by
      change e_inv.symm ((q⁻¹ • e₁ y' : ℍ) : ℂ) = (z : ℂ)
      rw [hq_pt, ← uhp_ofComplex_self z, ← he_eq (z : ℂ) he_src, uhp_ofComplex_self z]
      exact e_inv.left_inv he_src
    have hg_cont : ContinuousAt g_inv y' := (e_inv.continuousAt_symm (hq_pt ▸ he_tgt)).comp
      (UpperHalfPlane.continuous_coe.continuousAt.comp hq_cont)
    have hof_cont : ContinuousAt ofComplex (g_inv y') := by
      rw [hg_pt]; exact (contMDiffAt_ofComplex z).continuousAt
    let x_cand : QuotientSurface S.group → QuotientSurface S₀.group :=
      fun y'' ↦ e₀.symm (ofComplex (g_inv y''))
    have hx_cand_pt : x_cand y' = x := by
      dsimp only [x_cand]; rw [hg_pt, uhp_ofComplex_self z]
      exact e₀.left_inv (mem_chart_source ℍ x)
    have hx_cand_cont : ContinuousAt x_cand y' :=
      (e₀.continuousAt_symm (e₀.map_source (mem_chart_source ℍ x))).comp_of_eq
        (hof_cont.comp hg_cont) (by rw [hg_pt, uhp_ofComplex_self z])
    have hloc_symm : e_bij.symm =ᶠ[𝓝 y'] x_cand := by
      filter_upwards [e₁.open_source.mem_nhds (mem_chart_source ℍ y'),
        (UpperHalfPlane.continuous_coe.continuousAt.comp hq_cont).eventually
          (e_inv.open_target.mem_nhds
            (by dsimp only [Function.comp_apply]; rw [hq_pt]; exact he_tgt)),
        (Complex.continuous_im.continuousAt.comp hg_cont).eventually
          ((isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).mem_nhds
            (by dsimp only [Function.comp_apply]; rw [hg_pt]; exact z.im_pos)),
        (hof_cont.comp hg_cont).eventually (e₀.open_target.mem_nhds (by
          dsimp only [Function.comp_apply]; rw [hg_pt, uhp_ofComplex_self z]
          exact e₀.map_source (mem_chart_source ℍ x))),
        (hx_cand_cont.tendsto.mono_right (hx_cand_pt ▸ le_rfl)).eventually hq_loc',
        (hΦ₀_smooth.continuous.continuousAt.comp_of_eq hx_cand_cont hx_cand_pt).eventually
          (by dsimp only [Function.comp_apply]; rw [hx_cand_pt, hyx]
              exact e₁.open_source.mem_nhds (mem_chart_source ℍ y'))]
        with y'' hy''_src hy''_tgt _ hy''_e₀ hy''_eq hy''_Φsrc
      dsimp only [Function.comp_apply] at hy''_tgt hy''_e₀ hy''_eq hy''_Φsrc
      apply e_bij.injective; rw [e_bij.apply_symm_apply]; symm; change Φ₀ (x_cand y'') = y''
      apply e₁.injOn hy''_Φsrc hy''_src; rw [hy''_eq]
      have hFz_uhp : F (e₀ (x_cand y'')) = q⁻¹ • e₁ y'' := UpperHalfPlane.ext <| by
        rw [e₀.right_inv hy''_e₀, ← he_eq (g_inv y'') (e_inv.map_target hy''_tgt),
          e_inv.right_inv hy''_tgt]
      rw [hFz_uhp, smul_inv_smul]
    have hcd_g : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g_inv y' :=
      he_symm_cd.contMDiffAt.comp_of_eq ((contMDiffAt_coe_uhp (q⁻¹ • e₁ y')).comp y'
        ((contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := ∞) q⁻¹).contMDiffAt.comp y'
          (TauCeti.contMDiffAt_chartAt_comp y'))) (by rw [hq_pt])
    exact ((contMDiffAt_chartAt_symm S₀.group x).comp_of_eq
      ((contMDiffAt_ofComplex z).comp_of_eq hcd_g hg_pt)
      (by dsimp only [Function.comp_apply]; rw [hg_pt, uhp_ofComplex_self z])).congr_of_eventuallyEq
      hloc_symm
  let Φ₀_diff : QuotientSurface S₀.group ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ QuotientSurface S.group :=
    ⟨e_bij, hΦ₀_smooth, hΦ₀_symm_smooth⟩
  let Φ : RiemannianQuotientSurface S₀.isClosed ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
      RiemannianQuotientSurface S.isClosed :=
    ((TauCeti.WithMetric.diffeomorph (quotientPoincareMetric S₀.isClosed) ∞).trans Φ₀_diff).trans
      (TauCeti.WithMetric.diffeomorph (quotientPoincareMetric S.isClosed) ∞).symm
  refine ⟨Φ, fun p v ↦ ?_⟩
  let x := p.ofWithMetric; let e₀ := chartAt ℍ x; let e₁ := chartAt ℍ (Φ₀ x); let z := e₀ x
  obtain ⟨q, hq_loc, _, hpt⟩ := hloc x
  have hd_Φ₀ := (Φ₀_diff.mdifferentiable (by simp) x).hasMFDerivAt
  have hd_Φ := (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (I := 𝓘(ℝ, ℂ))
    (g := quotientPoincareMetric S.isClosed) (Φ₀ x)).comp p (hd_Φ₀.comp p
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (I := 𝓘(ℝ, ℂ))
      (g := quotientPoincareMetric S₀.isClosed) p))
  rw [show TauCeti.WithMetric.toWithMetric (quotientPoincareMetric S.isClosed) ∘ Φ₀ ∘
      TauCeti.WithMetric.ofWithMetric = ⇑Φ from funext fun w ↦ by
    simp only [Φ, Diffeomorph.coe_trans, Function.comp_apply,
      TauCeti.WithMetric.coe_diffeomorph, TauCeti.WithMetric.coe_diffeomorph_symm]; rfl] at hd_Φ
  have hdf : ∀ u, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ p u = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ x u :=
    fun u ↦ (congrArg (· u) hd_Φ.mfderiv).trans rfl
  have hnorm_v : ‖v‖ ^ 2 = ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑e₀) x v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    let v' : TangentSpace 𝓘(ℝ, ℂ) x := v
    have h_inner_eq : (quotientPoincareMetric S₀.isClosed).inner p.ofWithMetric v v =
        (TauCeti.contMDiffChartRiemannianMetric 𝓘(ℝ, ℂ) ℍ (QuotientSurface S₀.group) ∞).inner
          x v' v' := rfl
    rw [h_inner_eq, TauCeti.contMDiffChartRiemannianMetric_inner,
      TauCeti.chartRiemannianMetric_inner]
  have hm_eq := hasMFDerivAt_unique
    (((TauCeti.hasMFDerivAt_chartAt_comp (I := 𝓘(ℝ, ℂ)) (X := ℍ) (N := QuotientSurface S.group)
      (Φ₀ x)).comp x hd_Φ₀).congr_of_eventuallyEq hq_loc.symm)
    (((((pslRiemannianIsometry q).mdifferentiableAt (F z)).hasMFDerivAt).comp z
      ((hF_smooth.mdifferentiableAt (by simp) (x := z)).hasMFDerivAt)).comp x
      (TauCeti.hasMFDerivAt_chartAt_comp (I := 𝓘(ℝ, ℂ)) (X := ℍ) (N := QuotientSurface S₀.group) x))
  have he₀_mf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑e₀) x =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x) :=
    (TauCeti.hasMFDerivAt_chartAt_comp (I := 𝓘(ℝ, ℂ)) (X := ℍ)
      (N := QuotientSurface S₀.group) x).mfderiv
  have he₁_mf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑e₁) (Φ₀ x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (Φ₀ x)) :=
    (TauCeti.hasMFDerivAt_chartAt_comp (I := 𝓘(ℝ, ℂ)) (X := ℍ) (N := QuotientSurface S.group)
      (Φ₀ x)).mfderiv
  have hm_app : tangentSpaceCast 𝓘(ℝ, ℂ) (e₁ (Φ₀ x)) (q • F z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ (Φ₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ x v)) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pslRiemannianIsometry q) (F z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₀ x v)) := by
    have h := congrArg (· v) hm_eq
    simp only [he₀_mf, he₁_mf, Function.comp_apply, e₀, e₁, z] at h ⊢
    exact h
  have hnorm_Φv : ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ p v‖ ^ 2 =
      ‖mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₀ x v)‖ ^ 2 := by
    have hΦp : (Φ p).ofWithMetric = Φ₀ x := by
      simp only [Φ, Diffeomorph.coe_trans, Function.comp_apply, TauCeti.WithMetric.coe_diffeomorph,
        TauCeti.WithMetric.coe_diffeomorph_symm, TauCeti.WithMetric.ofWithMetric_toWithMetric]
      rfl
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply, hdf v]
    have h_inner_eq : (quotientPoincareMetric S.isClosed).inner (Φ p).ofWithMetric
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ x v) =
        (TauCeti.contMDiffChartRiemannianMetric 𝓘(ℝ, ℂ) ℍ (QuotientSurface S.group) ∞).inner
          (Φ₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ x v) := by
      rw [hΦp]; rfl
    rw [h_inner_eq, TauCeti.contMDiffChartRiemannianMetric_inner,
      TauCeti.chartRiemannianMetric_inner]
    have hcast : @inner ℝ (TangentSpace 𝓘(ℝ, ℂ) (e₁ (Φ₀ x))) _
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ (Φ₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ x v))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ (Φ₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ x v)) =
        @inner ℝ (TangentSpace 𝓘(ℝ, ℂ) (q • F z)) _
          (tangentSpaceCast 𝓘(ℝ, ℂ) (e₁ (Φ₀ x)) (q • F z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ (Φ₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ x v)))
          (tangentSpaceCast 𝓘(ℝ, ℂ) (e₁ (Φ₀ x)) (q • F z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ (Φ₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ₀ x v))) := by
      rw [hpt]; rfl
    change @inner ℝ (TangentSpace 𝓘(ℝ, ℂ) (e₁ (Φ₀ x))) _ _ _ = _
    rw [hcast, hm_app]; exact (pslRiemannianIsometry q).inner_mfderiv (F z) _ _
  have hbd := hF_dist z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑e₀) x v)
  rw [hnorm_v, hnorm_Φv]
  exact ⟨by nlinarith [mul_self_le_mul_self (by positivity) hbd.1],
    by nlinarith [mul_self_le_mul_self (norm_nonneg _) hbd.2]⟩

/-- For every marked closed hyperbolic surface `S₀`, smooth partition-of-unity averaging in the
symmetric `2 × 2` matrix cone yields a family `G_ρ : ℍ → ℝ × ℝ × ℝ` equal to `uhpToCone` at `S₀`,
`(Γ₀, Γ_S)`-equivariant for every marked surface `S`, `C^∞` in `w`, and jointly continuous in
`(ρ, w)` together with its `w`-Fréchet derivative. -/
theorem exists_cone_tube_map {g : ℕ} (S₀ : MarkedClosedSurface g) :
    ∃ G_ρ : (Orientable g 0 → PSL(2, ℝ)) → ℍ → ℝ × ℝ × ℝ,
      (∀ w : ℍ, G_ρ (fun x ↦ (S₀.marking x).val) w = uhpToCone w) ∧
      (∀ (S : MarkedClosedSurface g) (α : S₀.group) (w : ℍ),
        G_ρ (fun x ↦ (S.marking x).val) (α.val • w) =
          pslConeAction ((S₀.marking.symm.trans S.marking) α).val
            (G_ρ (fun x ↦ (S.marking x).val) w)) ∧
      (∀ ρ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (G_ρ ρ)) ∧
      Continuous (fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ G_ρ p.fst p.snd) ∧
      Continuous (fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦
        fderiv ℝ (fun c : ℂ ↦ G_ρ p.fst (ofComplex c)) (p.snd : ℂ)) := by
  classical
  set Γ₀ := S₀.group; have := S₀.isClosed.discrete; have := S₀.isClosed.cancelSMul
  have : CompactSpace (QuotientSurface Γ₀) := S₀.isClosed.compactQuotient
  have : T2Space (QuotientSurface Γ₀) := t2Space_quotientSurface Γ₀
  set ρ₀ : Orientable g 0 → PSL(2, ℝ) := fun x ↦ (S₀.marking x).val
  set π₀ := QuotientSurface.mk Γ₀
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := S₀.isClosed.exists_pos_le_dist_smul
  set r_ball : ℝ := δ₀ / 4; have hr_ball : 0 < r_ball := div_pos hδ₀ (by norm_num)
  have hdisj (z₀ : ℍ) {γ₁ γ₂ : Γ₀} {w : ℍ}
      (h₁ : w ∈ γ₁.val • ball z₀ r_ball) (h₂ : w ∈ γ₂.val • ball z₀ r_ball) : γ₁ = γ₂ := by
    by_contra hne; have hγne : γ₂⁻¹ * γ₁ ≠ 1 := fun h ↦ hne (inv_mul_eq_one.mp h).symm
    obtain ⟨u₁, hu₁, rfl⟩ := h₁; obtain ⟨u₂, hu₂, hwu₂⟩ := h₂; dsimp only at hwu₂
    have h1 : dist (γ₁.val • z₀) (γ₁.val • u₁) < r_ball := by
      simpa [dist_smul, dist_comm] using mem_ball.mp hu₁
    have h2 : dist (γ₁.val • u₁) (γ₂.val • z₀) < r_ball := by
      rw [← hwu₂]; simpa [dist_smul] using mem_ball.mp hu₂
    have htri : dist (γ₁.val • z₀) (γ₂.val • z₀) < δ₀ / 2 :=
      (dist_triangle _ (γ₁.val • u₁) _).trans_lt (by dsimp only [r_ball] at h1 h2; linarith)
    have hlow := hδ₀_spec (γ₂⁻¹ * γ₁) hγne z₀
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul] at hlow
    rw [← dist_smul γ₂.val (γ₂.val⁻¹ • γ₁.val • z₀) z₀, smul_inv_smul] at hlow; linarith
  obtain ⟨t_cov, ht_cov⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (QuotientSurface Γ₀))).elim_finite_subcover
      (fun z : ℍ ↦ π₀ '' ball z r_ball) (fun _ ↦ isOpenMap_quotientSurface_mk Γ₀ _ isOpen_ball)
      fun x _ ↦ by
        induction x using Quotient.inductionOn with | h z =>
        exact mem_iUnion.mpr ⟨z, z, mem_ball_self hr_ball, rfl⟩
  set N : ℕ := t_cov.card; let z_pt : Fin N → ℍ := fun i ↦ (t_cov.equivFin.symm i).val
  obtain ⟨χ, hχ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun i : Fin N ↦ π₀ '' ball (z_pt i) r_ball)
    (fun _ ↦ isOpenMap_quotientSurface_mk Γ₀ _ isOpen_ball) fun x hx ↦ by
      obtain ⟨z, hz_t, hxz⟩ := mem_iUnion₂.mp (ht_cov hx)
      exact mem_iUnion.mpr ⟨t_cov.equivFin ⟨z, hz_t⟩, by simpa [z_pt] using hxz⟩
  have hχ_sum (w : ℍ) : ∑ i : Fin N, χ i (π₀ w) = 1 := by
    have h := χ.sum_eq_one (mem_univ (π₀ w)); rwa [finsum_eq_sum_of_fintype] at h
  let term : (Orientable g 0 → PSL(2, ℝ)) → Fin N → ℍ → ℝ × ℝ × ℝ := fun ρ i w ↦
    if h : ∃ γ : Γ₀, w ∈ γ.val • ball (z_pt i) r_ball then
      χ i (π₀ w) • pslConeAction (ρ (S₀.marking.symm h.choose)) (uhpToCone (h.choose.val⁻¹ • w))
    else 0
  let G_ρ : (Orientable g 0 → PSL(2, ℝ)) → ℍ → ℝ × ℝ × ℝ := fun ρ w ↦ ∑ i : Fin N, term ρ i w
  have hterm_ball (ρ) (i : Fin N) (γ : Γ₀) {w : ℍ} (hw : w ∈ γ.val • ball (z_pt i) r_ball) :
      term ρ i w = χ i (π₀ w) •
        pslConeAction (ρ (S₀.marking.symm γ)) (uhpToCone (γ.val⁻¹ • w)) := by
    have hex : ∃ γ' : Γ₀, w ∈ γ'.val • ball (z_pt i) r_ball := ⟨γ, hw⟩
    simp only [term, dite_eq_left hex]; rw [hdisj (z_pt i) hex.choose_spec hw]
  have hterm_zero (ρ) (i : Fin N) {w : ℍ} (hw : π₀ w ∉ tsupport (χ i)) : term ρ i w = 0 := by
    have h0 := image_eq_zero_of_notMem_tsupport hw
    by_cases hex : ∃ γ : Γ₀, w ∈ γ.val • ball (z_pt i) r_ball
    · simp only [term, dite_eq_left hex, h0, zero_smul]
    · simp only [term, dite_eq_right hex]
  have hcover_w (i : Fin N) (w : ℍ) :
      (π₀ w ∉ tsupport (χ i)) ∨ (∃ γ : Γ₀, w ∈ γ.val • ball (z_pt i) r_ball) := by
    by_cases hmem : π₀ w ∈ tsupport (χ i)
    · right; obtain ⟨u, hu, heq⟩ := hχ_sub i hmem; obtain ⟨γ, hγ⟩ := Quotient.exact heq.symm
      exact ⟨γ, ⟨u, hu, by simpa [Subgroup.smul_def] using hγ⟩⟩
    · exact Or.inl hmem
  have hpi₀_cd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π₀ := contMDiff_quotientSurface_mk Γ₀
  refine ⟨G_ρ, fun w ↦ ?_, fun S α w ↦ ?_, fun ρ w ↦ ContMDiffAt.sum fun i _ ↦ ?_, ?_, ?_⟩
  · have htb (i : Fin N) : term ρ₀ i w = χ i (π₀ w) • uhpToCone w := by
      rcases hcover_w i w with hw | ⟨γ, hw⟩
      · rw [hterm_zero ρ₀ i hw, image_eq_zero_of_notMem_tsupport hw, zero_smul]
      · rw [hterm_ball ρ₀ i γ hw, show ρ₀ (S₀.marking.symm γ) = γ.val by
          dsimp only [ρ₀]; rw [MulEquiv.apply_symm_apply], ← uhpToCone_smul, smul_inv_smul]
    simp only [G_ρ, htb, ← Finset.sum_smul, hχ_sum w, one_smul]
  · set ρ_S : Orientable g 0 → PSL(2, ℝ) := fun x ↦ (S.marking x).val
    set φ := S₀.marking.symm.trans S.marking
    have hπ : π₀ (α.val • w) = π₀ w := Quotient.sound ⟨α, rfl⟩
    have hterm_eq (i : Fin N) :
        term ρ_S i (α.val • w) = pslConeAction (φ α).val (term ρ_S i w) := by
      rcases hcover_w i w with hw | ⟨γ, hw⟩
      · rw [hterm_zero ρ_S i (by rwa [hπ]), hterm_zero ρ_S i hw, map_zero]
      · have hw' : α.val • w ∈ (α * γ).val • ball (z_pt i) r_ball := by
          obtain ⟨u, hu, rfl⟩ := hw; exact ⟨u, hu, by simp only [Subgroup.coe_mul, mul_smul]⟩
        rw [hterm_ball ρ_S i (α * γ) hw', hterm_ball ρ_S i γ hw, hπ,
          show (α * γ).val⁻¹ • (α.val • w) = γ.val⁻¹ • w by
            simp only [Subgroup.coe_mul, mul_inv_rev, mul_smul, inv_smul_smul],
          show ρ_S (S₀.marking.symm (α * γ)) = (φ α).val * ρ_S (S₀.marking.symm γ) by
            change (φ (α * γ)).val = (φ α).val * (φ γ).val; rw [map_mul, Subgroup.coe_mul],
          pslConeAction_mul, map_smul]; rfl
    simp only [G_ρ, map_sum, hterm_eq]
  · rcases hcover_w i w with hw | ⟨γ, hw⟩
    · refine (contMDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage hpi₀_cd.continuous).mem_nhds hw]
        with u hu; exact hterm_zero ρ i hu
    · refine (((χ i).contMDiff.comp hpi₀_cd).contMDiffAt.smul
        ((pslConeCLM (ρ (S₀.marking.symm γ))).contDiff.contDiffAt.contMDiffAt.comp w
          (contMDiff_uhpToCone.comp
            (contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := ∞) γ.val⁻¹) w))).congr_of_eventuallyEq ?_
      filter_upwards [((Homeomorph.smul γ.val).isOpenMap _ isOpen_ball).mem_nhds hw]
        with u hu; exact hterm_ball ρ i γ hu
  · refine continuous_finset_sum' Finset.univ _ fun i _ ↦
      continuous_iff_continuousAt.mpr fun ⟨ρ, w⟩ ↦ ?_
    rcases hcover_w i w with hw | ⟨γ, hw⟩
    · refine (continuousAt_const (y := (0 : ℝ × ℝ × ℝ))).congr ?_
      filter_upwards [(isOpen_univ.prod ((isClosed_tsupport _).isOpen_compl.preimage
        hpi₀_cd.continuous)).mem_nhds ⟨mem_univ _, hw⟩] with p hp
      exact (hterm_zero p.fst i hp.2).symm
    · refine (((χ i).2.continuous.comp (hpi₀_cd.continuous.comp continuous_snd)).smul
        (continuous_pslConeAction.comp (((_root_.continuous_apply (S₀.marking.symm γ)).comp
          continuous_fst).prodMk (contMDiff_uhpToCone.continuous.comp
            ((continuous_const_smul γ.val⁻¹).comp continuous_snd))))).continuousAt.congr ?_
      filter_upwards [(isOpen_univ.prod ((Homeomorph.smul γ.val).isOpenMap _ isOpen_ball)).mem_nhds
        ⟨mem_univ _, hw⟩] with p hp; exact (hterm_ball p.fst i γ hp.2).symm
  · have hterm_diff (ρ) (i : Fin N) (w : ℍ) :
        DifferentiableAt ℝ (fun c : ℂ ↦ term ρ i (ofComplex c)) (w : ℂ) := by
      rcases hcover_w i w with hw | ⟨γ, hw⟩
      · refine (differentiableAt_const (0 : ℝ × ℝ × ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [(contMDiffAt_ofComplex w).continuousAt.eventually
          (((isClosed_tsupport _).isOpen_compl.preimage hpi₀_cd.continuous).mem_nhds
            (by rw [uhp_ofComplex_self w]; exact hw))] with c hc; exact hterm_zero ρ i hc
      · have h1 := (contMDiffAt_iff_contDiffAt.mp
          (((χ i).contMDiff.comp hpi₀_cd).contMDiffAt.comp_of_eq
          (contMDiffAt_ofComplex w) (uhp_ofComplex_self w))).differentiableAt (by simp)
        have h2 := (contMDiffAt_iff_contDiffAt.mp
          ((pslConeCLM (ρ (S₀.marking.symm γ))).contDiff.contDiffAt.contMDiffAt.comp
          (w : ℂ) ((contMDiff_uhpToCone.comp (contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := ∞)
            γ.val⁻¹)).contMDiffAt.comp_of_eq (contMDiffAt_ofComplex w)
            (uhp_ofComplex_self w)))).differentiableAt (by simp)
        refine (h1.smul h2).congr_of_eventuallyEq ?_
        filter_upwards [(contMDiffAt_ofComplex w).continuousAt.eventually
          (((Homeomorph.smul γ.val).isOpenMap _ isOpen_ball).mem_nhds
            (by rw [uhp_ofComplex_self w]; exact hw))] with c hc; exact hterm_ball ρ i γ hc
    rw [show (fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦
        fderiv ℝ (fun c : ℂ ↦ G_ρ p.fst (ofComplex c)) (p.snd : ℂ)) =
        fun p ↦ ∑ i : Fin N, fderiv ℝ (fun c : ℂ ↦ term p.fst i (ofComplex c)) (p.snd : ℂ) from
      funext fun p ↦ (HasFDerivAt.fun_sum fun i _ ↦ (hterm_diff p.fst i p.snd).hasFDerivAt).fderiv]
    refine continuous_finset_sum' Finset.univ _ fun i _ ↦
      continuous_iff_continuousAt.mpr fun ⟨ρ, w⟩ ↦ ?_
    rcases hcover_w i w with hw | ⟨γ, hw⟩
    · have hU_w := (isClosed_tsupport (χ i)).isOpen_compl.preimage hpi₀_cd.continuous
      refine (continuousAt_const (y := (0 : ℂ →L[ℝ] ℝ × ℝ × ℝ))).congr ?_
      filter_upwards [(isOpen_univ.prod hU_w).mem_nhds ⟨mem_univ _, hw⟩] with p hp
      have hev_c : (fun c : ℂ ↦ term p.fst i (ofComplex c)) =ᶠ[𝓝 (p.snd : ℂ)] fun _ ↦ 0 := by
        filter_upwards [(contMDiffAt_ofComplex p.snd).continuousAt.eventually
          (hU_w.mem_nhds (by rw [uhp_ofComplex_self p.snd]; exact hp.2))] with _ hc
        exact hterm_zero p.fst i hc
      rw [hev_c.fderiv_eq, fderiv_fun_const]; rfl
    · have hU_w := (Homeomorph.smul γ.val).isOpenMap _ (isOpen_ball (x := z_pt i) (ε := r_ball))
      let α : ℂ → ℝ := fun c ↦ χ i (π₀ (ofComplex c))
      let β : ℂ → ℝ × ℝ × ℝ := fun c ↦ uhpToCone (γ.val⁻¹ • ofComplex c)
      have hα_cd (w' : ℍ) : ContDiffAt ℝ ∞ α (w' : ℂ) := contMDiffAt_iff_contDiffAt.mp
        (((χ i).contMDiff.comp hpi₀_cd).contMDiffAt.comp_of_eq
          (contMDiffAt_ofComplex w') (uhp_ofComplex_self w'))
      have hβ_cd (w' : ℍ) : ContDiffAt ℝ ∞ β (w' : ℂ) := contMDiffAt_iff_contDiffAt.mp
        ((contMDiff_uhpToCone.comp (contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := ∞)
          γ.val⁻¹)).contMDiffAt.comp_of_eq (contMDiffAt_ofComplex w') (uhp_ofComplex_self w'))
      have hloc_fd : (fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦
            fderiv ℝ (fun c : ℂ ↦ term p.fst i (ofComplex c)) (p.snd : ℂ)) =ᶠ[𝓝 (ρ, w)]
          fun p ↦ α (p.snd : ℂ) • ((pslConeCLM (p.fst (S₀.marking.symm γ))).comp
            (fderiv ℝ β (p.snd : ℂ))) + (fderiv ℝ α (p.snd : ℂ)).smulRight
              (pslConeCLM (p.fst (S₀.marking.symm γ)) (β (p.snd : ℂ))) := by
        filter_upwards [(isOpen_univ.prod hU_w).mem_nhds ⟨mem_univ _, hw⟩] with p hp
        have hev_c : (fun c : ℂ ↦ term p.fst i (ofComplex c)) =ᶠ[𝓝 (p.snd : ℂ)]
            fun c ↦ α c • pslConeCLM (p.fst (S₀.marking.symm γ)) (β c) := by
          filter_upwards [(contMDiffAt_ofComplex p.snd).continuousAt.eventually
            (hU_w.mem_nhds (by rw [uhp_ofComplex_self p.snd]; exact hp.2))] with c hc
          exact hterm_ball p.fst i γ hc
        rw [hev_c.fderiv_eq]
        exact (((hα_cd p.snd).differentiableAt (by simp)).hasFDerivAt.smul
          (((pslConeCLM (p.fst (S₀.marking.symm γ))).hasFDerivAt).comp (p.snd : ℂ)
            ((hβ_cd p.snd).differentiableAt (by simp)).hasFDerivAt)).fderiv
      refine ContinuousAt.congr ?_ hloc_fd.symm
      have hcoe : ContinuousAt (fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ (p.snd : ℂ)) (ρ, w) :=
        (UpperHalfPlane.continuous_coe.comp continuous_snd).continuousAt
      have hα_cont : ContinuousAt
          (fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ α (p.snd : ℂ)) (ρ, w) :=
        ((((χ i).2.continuous.comp hpi₀_cd.continuous).comp continuous_snd).congr fun p ↦ by
          simp only [α, Function.comp_apply, uhp_ofComplex_self]; rfl).continuousAt
      have hβ_cont : Continuous
          (fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ β (p.snd : ℂ)) :=
        ((contMDiff_uhpToCone.continuous.comp
          (continuous_const_smul γ.val⁻¹)).comp continuous_snd).congr fun p ↦ by
            simp only [β, Function.comp_apply, uhp_ofComplex_self]
      have hβ_fd : ContinuousAt
          (fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ fderiv ℝ β (p.snd : ℂ)) (ρ, w) :=
        ContinuousAt.comp (g := fderiv ℝ β)
          (f := fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ (p.snd : ℂ))
          ((hβ_cd w).continuousAt_fderiv (by simp)) hcoe
      have hα_fd : ContinuousAt
          (fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ fderiv ℝ α (p.snd : ℂ)) (ρ, w) :=
        ContinuousAt.comp (g := fderiv ℝ α)
          (f := fun p : (Orientable g 0 → PSL(2, ℝ)) × ℍ ↦ (p.snd : ℂ))
          ((hα_cd w).continuousAt_fderiv (by simp)) hcoe
      exact (hα_cont.smul
        ((continuous_pslConeCLM.comp ((_root_.continuous_apply (S₀.marking.symm γ)).comp
          continuous_fst)).continuousAt.clm_comp hβ_fd)).add
        (continuousAt_smulRight_prod hα_fd
          (continuous_pslConeAction.comp (((_root_.continuous_apply (S₀.marking.symm γ)).comp
            continuous_fst).prodMk hβ_cont)).continuousAt)


end PaperLib.WeilPetersson
