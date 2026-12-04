module

public import PaperLib.Geometry.SymplecticFloer.NonSqueezing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.Geometry.Symplectic.PlanarStarFold
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Open Toric Action Simplices and Traynor's Symplectic Ball Embedding

This module defines the open toric action-angle simplex
$$\Delta_{\mathrm{act}}^n(c) =
  \Bigl\{(J, \theta) \in (0, \infty)^n \times (0, 2\pi)^n \;\Big|\;
  2\pi \sum_{i=0}^{n-1} J_i < c\Bigr\}
  \subseteq \mathbb{R}^n \times \mathbb{R}^n$$
equipped with the standard symplectic form $\omega_0 = \sum_i dJ_i \wedge d\theta_i$, glues the
area-calibrated polar generating map into a smooth star-shaped half-disc folding
(`Symplectic.exists_starFold_symplecticEmbeddingOn`), composes with half-plane spinor coordinates
(`Symplectic.halfPlaneSpinorMap`), and proves **Traynor's symplectic ball-to-simplex embedding
theorem** (L. Traynor, *Symplectic packing constructions*, J. Differential Geom. 42 (1995),
411--429) in every dimension $2n \ge 2$ under standard Lean axioms:

* For every $n \ge 1$, $R > 0$, and $\varepsilon > 0$, the open symplectic ball $B^{2n}(R)$ embeds
  symplectically into $\Delta_{\mathrm{act}}^n(\pi R^2 + \varepsilon)$
  (`Symplectic.traynor_symplecticBall_openToricActionSimplex`).
* Combining Traynor's embedding with the action-angle polar embedding into $Z^{2n}(\sqrt{c/\pi})$
  and Gromov's non-squeezing theorem yields the exact Gromov width
  $c_G(\Delta_{\mathrm{act}}^n(c)) = c$ for all $c \ge 0$
  (`Symplectic.gromovWidth_openToricActionSimplex`).

## Main declarations

* `Symplectic.exists_starFold_symplecticEmbeddingOn`: smooth symplectic folding of the open
  Euclidean disc into the right half-plane with pointwise radial control.
* `Symplectic.halfPlaneSpinorMap`, `Symplectic.halfPlaneSpinorMap_def`,
  `Symplectic.isSymplecticEmbeddingOn_halfPlaneSpinorMap`,
  `Symplectic.exists_planar_traynor_embedding`: planar half-plane spinor coordinates and
  disc-to-strip symplectic embedding.
* `Symplectic.openToricActionSimplex`, `Symplectic.openToricActionSimplex_def`,
  `Symplectic.mem_openToricActionSimplex_iff`, `Symplectic.isOpen_openToricActionSimplex`,
  `Symplectic.openToricActionSimplex_mono`,
  `Symplectic.openToricActionSimplex_eq_empty_of_nonpos`: open toric action simplex API.
* `Symplectic.gromovWidth_openToricActionSimplex_le`,
  `Symplectic.traynor_symplecticBall_openToricActionSimplex`,
  `Symplectic.gromovWidth_openToricActionSimplex`: exact Gromov width
  $c_G(\Delta_{\mathrm{act}}^n(c)) = c$ ($c \ge 0$).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Symplectic

/-! ### 1. Polar Chart Gluing, Star-Shaped Folding, and Half-Plane Spinor Coordinates -/

section PlanarStarFoldAndSpinor

private lemma isSymplecticEmbeddingOn_real_iff {U V : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ} :
    (TauCeti.stdSymplecticForm (V := ℝ)).IsSymplecticEmbeddingOn U V f ↔
      ContDiffOn ℝ ∞ f U ∧ MapsTo f U V ∧ InjOn f U ∧
        ∀ z ∈ U, ∀ u v : ℝ × ℝ,
          (fderiv ℝ f z u).1 * (fderiv ℝ f z v).2 - (fderiv ℝ f z u).2 * (fderiv ℝ f z v).1 =
            u.1 * v.2 - u.2 * v.1 := by
  rw [TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp only [TauCeti.stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial]
  constructor <;> intro h <;> linarith

private lemma planarSymplectic_of_det_eq_one {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hdet : (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 = 1)
    (u v : ℝ × ℝ) :
    (L u).1 * (L v).2 - (L u).2 * (L v).1 = u.1 * v.2 - u.2 * v.1 := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  linear_combination (u.1 * v.2 - u.2 * v.1) * hdet

private lemma norm_sq_pos_of_ne_zero {z : ℝ × ℝ} (hz : z ≠ (0, 0)) :
    0 < z.1 ^ 2 + z.2 ^ 2 := by
  by_contra hle; push Not at hle
  exact hz (Prod.ext (by nlinarith) (by nlinarith))

private lemma hasFDerivAt_fst_sq (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 ^ 2)
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  have h : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 * w.1) (z.1 • fstL + z.1 • fstL) z :=
    fstL.hasFDerivAt.mul fstL.hasFDerivAt
  simpa only [sq] using h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul]; ring)

private lemma hasFDerivAt_snd_sq (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 ^ 2)
      ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 * w.2) (z.2 • sndL + z.2 • sndL) z :=
    sndL.hasFDerivAt.mul sndL.hasFDerivAt
  simpa only [sq] using h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul]; ring)

private noncomputable def outPolarMap (δ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (δ₀ + √(2 * p.1) * Real.cos p.2, √(2 * p.1) * Real.sin p.2)

private lemma contDiffOn_outPolarMap (δ₀ : ℝ) :
    ContDiffOn ℝ ∞ (outPolarMap δ₀) {p : ℝ × ℝ | 0 < p.1} := by
  have hrt : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ √(2 * p.1)) {p | 0 < p.1} :=
    ContDiffOn.sqrt (contDiffOn_const.mul contDiffOn_fst) fun _ hp ↦ (mul_pos two_pos hp).ne'
  exact (contDiffOn_const.add (hrt.mul (Real.contDiff_cos.comp contDiff_snd).contDiffOn)).prodMk
    (hrt.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn)

private lemma outPolarMap_det (δ₀ : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) (u v : ℝ × ℝ) :
    (fderiv ℝ (outPolarMap δ₀) p u).1 * (fderiv ℝ (outPolarMap δ₀) p v).2 -
      (fderiv ℝ (outPolarMap δ₀) p u).2 * (fderiv ℝ (outPolarMap δ₀) p v).1 =
        u.1 * v.2 - u.2 * v.1 := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h2p_pos : 0 < 2 * p.1 := mul_pos two_pos hp
  set rt := √(2 * p.1)
  have hrt_ne : rt ≠ 0 := (Real.sqrt_pos.mpr h2p_pos).ne'
  have hd_rt : HasFDerivAt (fun q : ℝ × ℝ ↦ √(2 * q.1)) ((1 / rt) • fstL) p := by
    have h := HasDerivAt.comp_hasFDerivAt (h₂ := Real.sqrt) p
      (Real.hasDerivAt_sqrt h2p_pos.ne') (fstL.hasFDerivAt.const_mul 2)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    have hfp : fstL p = p.1 := rfl
    simp only [smul_apply, smul_eq_mul, hfp]
    change 1 / (2 * rt) * (2 * fstL w) = 1 / rt * fstL w
    field_simp [hrt_ne]
  have hd_cos : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.2) ((-Real.sin p.2) • sndL) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) p (Real.hasDerivAt_cos p.2) sndL.hasFDerivAt
  have hd_sin : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.2) (Real.cos p.2 • sndL) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) p (Real.hasDerivAt_sin p.2) sndL.hasFDerivAt
  have hout : HasFDerivAt (outPolarMap δ₀) _ p :=
    ((hasFDerivAt_const δ₀ p).add (hd_rt.mul hd_cos)).prodMk (hd_rt.mul hd_sin)
  rw [hout.fderiv]
  refine planarSymplectic_of_det_eq_one ?_ u v
  have hcs : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    zero_add, fstL, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero]
  change (Real.cos p.2 * (1 / rt)) * (rt * Real.cos p.2) -
      (Real.sin p.2 * (1 / rt)) * (rt * -Real.sin p.2) = 1
  field_simp [hrt_ne]
  linear_combination hcs

private noncomputable def locPolarChart (z₀ z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 ^ 2 + z.2 ^ 2) / 2,
    Complex.arg (⟨z₀.1, z₀.2⟩ : ℂ) +
      Real.arctan ((z₀.1 * z.2 - z₀.2 * z.1) / (z₀.1 * z.1 + z₀.2 * z.2)))

private lemma contDiffOn_locPolarChart (z₀ : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (locPolarChart z₀) {z : ℝ × ℝ | 0 < z₀.1 * z.1 + z₀.2 * z.2} := by
  have hc1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1 ^ 2 + z.2 ^ 2) / 2) :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const 2
  have hc_num : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ z₀.1 * z.2 - z₀.2 * z.1) :=
    (contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)
  have hc_den : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ z₀.1 * z.1 + z₀.2 * z.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  have hc_atan : ContDiff ℝ ∞ Real.arctan :=
    contDiff_infty.mpr fun _ ↦ Real.contDiff_arctan
  have hc2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦
      Complex.arg (⟨z₀.1, z₀.2⟩ : ℂ) +
        Real.arctan ((z₀.1 * z.2 - z₀.2 * z.1) / (z₀.1 * z.1 + z₀.2 * z.2)))
      {z : ℝ × ℝ | 0 < z₀.1 * z.1 + z₀.2 * z.2} :=
    contDiffOn_const.add (hc_atan.comp_contDiffOn
      (hc_num.contDiffOn.div hc_den.contDiffOn fun _ hz ↦ hz.ne'))
  exact hc1.contDiffOn.prodMk hc2

private lemma locPolarChart_det {z₀ z : ℝ × ℝ}
    (hdot : 0 < z₀.1 * z.1 + z₀.2 * z.2) (u v : ℝ × ℝ) :
    (fderiv ℝ (locPolarChart z₀) z u).1 * (fderiv ℝ (locPolarChart z₀) z v).2 -
      (fderiv ℝ (locPolarChart z₀) z u).2 * (fderiv ℝ (locPolarChart z₀) z v).1 =
        u.1 * v.2 - u.2 * v.1 := by
  have hpos_z : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    by_contra hle; push Not at hle
    have hx0 : z.1 = 0 := by nlinarith
    have hy0 : z.2 = 0 := by nlinarith
    rw [hx0, hy0] at hdot; linarith
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hd1 : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) / 2)
      (z.1 • fstL + z.2 • sndL) z := by
    have hdiv : (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) / 2) =
        fun w : ℝ × ℝ ↦ (1 / 2 : ℝ) * (w.1 ^ 2 + w.2 ^ 2) := by ext w; ring
    rw [hdiv]
    refine (((hasFDerivAt_fst_sq z).add (hasFDerivAt_snd_sq z)).const_mul
      (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  set A := z₀.1 * z.2 - z₀.2 * z.1
  set B := z₀.1 * z.1 + z₀.2 * z.2
  have hB_pos : 0 < B := hdot
  set Q := 1 + (A / B) ^ 2
  have hQ_pos : 0 < Q := by positivity
  have hQB : Q * B ^ 2 = (z₀.1 ^ 2 + z₀.2 ^ 2) * (z.1 ^ 2 + z.2 ^ 2) := by
    dsimp [Q]; rw [div_pow]; field_simp [hB_pos.ne']; dsimp [A, B]; ring
  have hd_num : HasFDerivAt (fun w : ℝ × ℝ ↦ z₀.1 * w.2 - z₀.2 * w.1)
      ((-z₀.2) • fstL + z₀.1 • sndL) z := by
    refine ((sndL.hasFDerivAt.const_mul z₀.1).sub
      (fstL.hasFDerivAt.const_mul z₀.2)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hd_den : HasFDerivAt (fun w : ℝ × ℝ ↦ z₀.1 * w.1 + z₀.2 * w.2)
      (z₀.1 • fstL + z₀.2 • sndL) z :=
    (fstL.hasFDerivAt.const_mul z₀.1).add (sndL.hasFDerivAt.const_mul z₀.2)
  have hd_inv : HasFDerivAt (fun w : ℝ × ℝ ↦ (z₀.1 * w.1 + z₀.2 * w.2)⁻¹)
      ((-(1 / B ^ 2)) • (z₀.1 • fstL + z₀.2 • sndL)) z :=
    (HasDerivAt.comp_hasFDerivAt (h₂ := Inv.inv) z (hasDerivAt_inv hB_pos.ne')
      hd_den).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
        simp only [add_apply, smul_apply, smul_eq_mul]; ring)
  have hd_quot : HasFDerivAt (fun w : ℝ × ℝ ↦
      (z₀.1 * w.2 - z₀.2 * w.1) / (z₀.1 * w.1 + z₀.2 * w.2))
      ((-(z.2 * (z₀.1 ^ 2 + z₀.2 ^ 2) / B ^ 2)) • fstL +
        (z.1 * (z₀.1 ^ 2 + z₀.2 ^ 2) / B ^ 2) • sndL) z := by
    simp only [div_eq_mul_inv]
    refine (hd_num.mul hd_inv).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul]
    change (z₀.1 * z.2 - z₀.2 * z.1) * (-(1 / B ^ 2) * (z₀.1 * fstL w + z₀.2 * sndL w)) +
        (z₀.1 * z.1 + z₀.2 * z.2)⁻¹ * (-z₀.2 * fstL w + z₀.1 * sndL w) =
      -(z.2 * (z₀.1 ^ 2 + z₀.2 ^ 2) / B ^ 2) * fstL w +
        z.1 * (z₀.1 ^ 2 + z₀.2 ^ 2) / B ^ 2 * sndL w
    have hB_def : z₀.1 * z.1 + z₀.2 * z.2 = B := rfl
    rw [hB_def]; field_simp [hB_pos.ne']
    have hB_exp : B = z₀.1 * z.1 + z₀.2 * z.2 := rfl
    rw [hB_exp]; ring
  let φ₀ : ℝ := Complex.arg (⟨z₀.1, z₀.2⟩ : ℂ)
  have hd2 : HasFDerivAt (fun w : ℝ × ℝ ↦
      φ₀ + Real.arctan ((z₀.1 * w.2 - z₀.2 * w.1) / (z₀.1 * w.1 + z₀.2 * w.2)))
      ((-(z.2 / (z.1 ^ 2 + z.2 ^ 2))) • fstL + (z.1 / (z.1 ^ 2 + z.2 ^ 2)) • sndL) z := by
    have hatan : HasFDerivAt (fun w : ℝ × ℝ ↦
        Real.arctan ((z₀.1 * w.2 - z₀.2 * w.1) / (z₀.1 * w.1 + z₀.2 * w.2)))
        ((1 / Q) • ((-(z.2 * (z₀.1 ^ 2 + z₀.2 ^ 2) / B ^ 2)) • fstL +
          (z.1 * (z₀.1 ^ 2 + z₀.2 ^ 2) / B ^ 2) • sndL)) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) z (Real.hasDerivAt_arctan (A / B)) hd_quot
    refine ((hasFDerivAt_const φ₀ z).add hatan).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, smul_apply, zero_add, smul_eq_mul]
    field_simp [hQ_pos.ne', hB_pos.ne', hpos_z.ne']
    linear_combination (z.1 * sndL w - z.2 * fstL w) * hQB.symm
  have hloc : HasFDerivAt (locPolarChart z₀) _ z := hd1.prodMk hd2
  rw [hloc.fderiv]
  refine planarSymplectic_of_det_eq_one ?_ u v
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, fstL, sndL,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one,
    mul_zero, add_zero, zero_add]
  field_simp [hpos_z.ne']
  ring

private lemma locPolarChart_angle_shift {z₀ z : ℝ × ℝ} (hz₀_ne : z₀ ≠ (0, 0))
    (hdot : 0 < z₀.1 * z.1 + z₀.2 * z.2) :
    ∃ k : ℤ, (locPolarChart z₀ z).2 = Complex.arg (⟨z.1, z.2⟩ : ℂ) + k * (2 * Real.pi) := by
  have hnorm0_pos : 0 < z₀.1 ^ 2 + z₀.2 ^ 2 := norm_sq_pos_of_ne_zero hz₀_ne
  have hpos_z : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    by_contra hle; push Not at hle
    have hx0 : z.1 = 0 := by nlinarith
    have hy0 : z.2 = 0 := by nlinarith
    rw [hx0, hy0] at hdot; linarith
  have hz_ne : z ≠ (0, 0) := fun h ↦ by simp [h] at hpos_z
  let w₀ : ℂ := ⟨z₀.1, z₀.2⟩
  let w : ℂ := ⟨z.1, z.2⟩
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ hz₀_ne (Prod.ext (congr_arg Complex.re h)
    (congr_arg Complex.im h))
  have hw_ne : w ≠ 0 := fun h ↦ hz_ne (Prod.ext (congr_arg Complex.re h)
    (congr_arg Complex.im h))
  set q := (z₀.1 * z.2 - z₀.2 * z.1) / (z₀.1 * z.1 + z₀.2 * z.2)
  let φ₀ := Complex.arg w₀
  let α := Real.arctan q
  have hcos_φ₀ : Real.cos φ₀ = z₀.1 / ‖w₀‖ := Complex.cos_arg hw₀_ne
  have hsin_φ₀ : Real.sin φ₀ = z₀.2 / ‖w₀‖ := Complex.sin_arg w₀
  have hnorm0_eq : ‖w₀‖ = √(z₀.1 ^ 2 + z₀.2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have hnorm_eq : ‖w‖ = √(z.1 ^ 2 + z.2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have h1q_eq : 1 + q ^ 2 =
      (z₀.1 ^ 2 + z₀.2 ^ 2) * (z.1 ^ 2 + z.2 ^ 2) / (z₀.1 * z.1 + z₀.2 * z.2) ^ 2 := by
    dsimp [q]; rw [div_pow, one_add_div (sq_pos_of_pos hdot).ne']
    congr 1; ring
  have hrt_1q : √(1 + q ^ 2) = ‖w₀‖ * ‖w‖ / (z₀.1 * z.1 + z₀.2 * z.2) := by
    rw [h1q_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hdot.le, ← hnorm0_eq, ← hnorm_eq]
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw₀_sq : ‖w₀‖ ^ 2 = z₀.1 ^ 2 + z₀.2 ^ 2 := by
    rw [hnorm0_eq, Real.sq_sqrt hnorm0_pos.le]
  have hre : w.re = z.1 := rfl
  have him : w.im = z.2 := rfl
  have hcos_sum : Real.cos (φ₀ + α) = Real.cos (Complex.arg w) := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, hcos_φ₀, hsin_φ₀,
      Complex.cos_arg hw_ne, hrt_1q, hre]
    dsimp [q]; field_simp [hw₀_pos.ne', hw_pos.ne', hdot.ne']; rw [hw₀_sq]; ring
  have hsin_sum : Real.sin (φ₀ + α) = Real.sin (Complex.arg w) := by
    rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan, hcos_φ₀, hsin_φ₀,
      Complex.sin_arg w, hrt_1q, him]
    dsimp [q]; field_simp [hw₀_pos.ne', hw_pos.ne', hdot.ne']; rw [hw₀_sq]; ring
  have hexp_eq : Complex.exp ((↑(φ₀ + α) : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_sum, hsin_sum]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  refine ⟨k, ?_⟩
  have h := congr_arg Complex.im hk
  simpa [locPolarChart, φ₀, α, q, mul_assoc] using h

/-- **Star-shaped half-disc folding:** for every $R > 0$ and $\varepsilon > 0$, there exists a
symplectic embedding $\Phi$ of the open disc $\{z \in \mathbb{R}^2 \mid z_1^2 + z_2^2 < R^2\}$ into
the open right half-plane $\{w \in \mathbb{R}^2 \mid w_1 > 0\}$ satisfying the pointwise radial
bound $(\Phi(z))_1^2 + (\Phi(z))_2^2 < 2(z_1^2 + z_2^2) + \varepsilon$. -/
theorem exists_starFold_symplecticEmbeddingOn {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ Φ : ℝ × ℝ → ℝ × ℝ,
      (TauCeti.stdSymplecticForm (V := ℝ)).IsSymplecticEmbeddingOn
        {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < R ^ 2} {w : ℝ × ℝ | 0 < w.1} Φ ∧
      ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < R ^ 2 →
        (Φ z).1 ^ 2 + (Φ z).2 ^ 2 < 2 * (z.1 ^ 2 + z.2 ^ 2) + ε := by
  obtain ⟨δ, δ₀, G, hδ_pos, hδ₀_pos, hδ₀_sq, hG_symp, hG_shift, hG_bounds, hG_small, hG_rec⟩ :=
    exists_starFold_polarGenMap hR hε
  obtain ⟨hG_sm, hG_maps, _, hG_pres⟩ := isSymplecticEmbeddingOn_real_iff.mp hG_symp
  let M₁ : Set (ℝ × ℝ) := Ioo 0 (R ^ 2 / 2) ×ˢ univ
  have hM₁_open : IsOpen M₁ := isOpen_Ioo.prod isOpen_univ
  let D_R : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 < R ^ 2}
  have hDR_open : IsOpen D_R :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z ↦
    if z = (0, 0) then (δ₀, 0)
    else outPolarMap δ₀ (G ((z.1 ^ 2 + z.2 ^ 2) / 2, Complex.arg ⟨z.1, z.2⟩))
  have hout_G_shift : ∀ s ∈ Ioo 0 (R ^ 2 / 2), ∀ φ (k : ℤ),
      outPolarMap δ₀ (G (s, φ + k * (2 * Real.pi))) = outPolarMap δ₀ (G (s, φ)) := by
    intro s hs φ k
    rw [hG_shift s hs φ k]
    have hcos_sh : Real.cos ((G (s, φ)).2 + k * (2 * Real.pi)) = Real.cos (G (s, φ)).2 := by
      simpa [mul_comm (k : ℝ)] using Real.cos_periodic.int_mul k (G (s, φ)).2
    have hsin_sh : Real.sin ((G (s, φ)).2 + k * (2 * Real.pi)) = Real.sin (G (s, φ)).2 := by
      simpa [mul_comm (k : ℝ)] using Real.sin_periodic.int_mul k (G (s, φ)).2
    dsimp [outPolarMap]; rw [hcos_sh, hsin_sh]
  have hΦ_near_zero : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < δ ^ 2 → Φ z = (δ₀ + z.1, z.2) := by
    intro z hz
    by_cases hz0 : z = (0, 0)
    · subst hz0; simp [Φ]
    · simp only [Φ, hz0, ite_false]
      have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := norm_sq_pos_of_ne_zero hz0
      let s := (z.1 ^ 2 + z.2 ^ 2) / 2
      have hs_δ : s ∈ Ioo 0 (δ ^ 2 / 2) := ⟨half_pos hpos, div_lt_div_of_pos_right hz two_pos⟩
      rw [hG_small s hs_δ]
      dsimp [outPolarMap]
      rw [show 2 * s = z.1 ^ 2 + z.2 ^ 2 by dsimp [s]; ring]
      let w : ℂ := ⟨z.1, z.2⟩
      have hnorm_w : √(z.1 ^ 2 + z.2 ^ 2) = ‖w‖ := by
        rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
      rw [hnorm_w]
      exact Prod.ext (by rw [Complex.norm_mul_cos_arg w]) (Complex.norm_mul_sin_arg w)
  have hΦ_bounds : ∀ z ∈ D_R, 0 < (Φ z).1 ∧ (Φ z).1 ^ 2 + (Φ z).2 ^ 2 <
      2 * (z.1 ^ 2 + z.2 ^ 2) + ε := by
    intro z hz
    by_cases hz0 : z = (0, 0)
    · subst hz0; simp only [Φ, ite_true]; exact ⟨hδ₀_pos, by linarith⟩
    · simp only [Φ, hz0, ite_false]
      have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := norm_sq_pos_of_ne_zero hz0
      let s := (z.1 ^ 2 + z.2 ^ 2) / 2
      have hs_R : s ∈ Ioo 0 (R ^ 2 / 2) := ⟨half_pos hpos, div_lt_div_of_pos_right hz two_pos⟩
      obtain ⟨hu_pos, hnorm_lt⟩ := hG_bounds s hs_R (Complex.arg ⟨z.1, z.2⟩)
      refine ⟨hu_pos, ?_⟩
      dsimp [outPolarMap]
      have h4s : 4 * s = 2 * (z.1 ^ 2 + z.2 ^ 2) := by dsimp [s]; ring
      linarith
  have hΦ_smooth_and_det : ContDiffOn ℝ ∞ Φ D_R ∧
      ∀ z ∈ D_R, ∀ u v : ℝ × ℝ,
        (fderiv ℝ Φ z u).1 * (fderiv ℝ Φ z v).2 - (fderiv ℝ Φ z u).2 * (fderiv ℝ Φ z v).1 =
          u.1 * v.2 - u.2 * v.1 := by
    have hlocal_all : ∀ z₀ ∈ D_R, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ z₀ ∈ V ∧
        ∃ Floc : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ Floc V ∧ EqOn Φ Floc V ∧
          ∀ z ∈ V, ∀ u v : ℝ × ℝ,
            (fderiv ℝ Floc z u).1 * (fderiv ℝ Floc z v).2 -
              (fderiv ℝ Floc z u).2 * (fderiv ℝ Floc z v).1 = u.1 * v.2 - u.2 * v.1 := by
      intro z₀ hz₀
      by_cases hz₀_ne : z₀ = (0, 0)
      · subst hz₀_ne
        let V : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 < δ ^ 2}
        have hVo : IsOpen V :=
          isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
        refine ⟨V, hVo, by simp [V, hδ_pos], fun z ↦ (δ₀ + z.1, z.2),
          ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn,
          fun z hz ↦ hΦ_near_zero z hz, fun z _ u v ↦ ?_⟩
        have hdf : HasFDerivAt (fun w : ℝ × ℝ ↦ (δ₀ + w.1, w.2))
            (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
          (((hasFDerivAt_const δ₀ z).add
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
            (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp)
        rw [hdf.fderiv]; simp
      · have hnorm0_pos : 0 < z₀.1 ^ 2 + z₀.2 ^ 2 := norm_sq_pos_of_ne_zero hz₀_ne
        let H₀ : Set (ℝ × ℝ) := {z ∈ D_R | 0 < z₀.1 * z.1 + z₀.2 * z.2}
        have hH₀_open : IsOpen H₀ := hDR_open.inter (isOpen_lt continuous_const
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
        have hloc_sm : ContDiffOn ℝ ∞ (locPolarChart z₀) H₀ :=
          (contDiffOn_locPolarChart z₀).mono fun _ hz ↦ hz.2
        have hpos_on_H₀ : ∀ z ∈ H₀, 0 < z.1 ^ 2 + z.2 ^ 2 := fun z hz ↦
          norm_sq_pos_of_ne_zero fun h ↦ by have hd := hz.2; simp [h] at hd
        have hloc_maps : MapsTo (locPolarChart z₀) H₀ M₁ := fun z hz ↦
          ⟨⟨half_pos (hpos_on_H₀ z hz), div_lt_div_of_pos_right hz.1 two_pos⟩, trivial⟩
        have heq_H₀ : EqOn Φ (outPolarMap δ₀ ∘ G ∘ locPolarChart z₀) H₀ := fun z hz ↦ by
          have hpos_z := hpos_on_H₀ z hz
          have hz_ne : z ≠ (0, 0) := fun h ↦ by simp [h] at hpos_z
          simp only [Φ, hz_ne, ite_false, Function.comp_apply]
          obtain ⟨k, hk⟩ := locPolarChart_angle_shift hz₀_ne hz.2
          have hs_mem : (z.1 ^ 2 + z.2 ^ 2) / 2 ∈ Ioo 0 (R ^ 2 / 2) :=
            ⟨half_pos hpos_z, div_lt_div_of_pos_right hz.1 two_pos⟩
          have hpair : locPolarChart z₀ z =
              ((z.1 ^ 2 + z.2 ^ 2) / 2, Complex.arg ⟨z.1, z.2⟩ + k * (2 * Real.pi)) :=
            Prod.ext rfl hk
          rw [hpair, hout_G_shift _ hs_mem _ k]
        have hcomp_sm : ContDiffOn ℝ ∞ (outPolarMap δ₀ ∘ G ∘ locPolarChart z₀) H₀ :=
          (contDiffOn_outPolarMap δ₀).comp (hG_sm.comp hloc_sm hloc_maps)
            (hG_maps.comp hloc_maps)
        refine ⟨H₀, hH₀_open, ⟨hz₀, by simpa only [sq] using hnorm0_pos⟩,
          outPolarMap δ₀ ∘ G ∘ locPolarChart z₀, hcomp_sm, heq_H₀, fun z hz u v ↦ ?_⟩
        have hd_loc : DifferentiableAt ℝ (locPolarChart z₀) z :=
          (hloc_sm.contDiffAt (hH₀_open.mem_nhds hz)).differentiableAt (by simp)
        have hd_G : DifferentiableAt ℝ G (locPolarChart z₀ z) :=
          (hG_sm.contDiffAt (hM₁_open.mem_nhds (hloc_maps hz))).differentiableAt (by simp)
        have hp_pos : 0 < (G (locPolarChart z₀ z)).1 := hG_maps (hloc_maps hz)
        have hd_out : DifferentiableAt ℝ (outPolarMap δ₀) (G (locPolarChart z₀ z)) :=
          ((contDiffOn_outPolarMap δ₀).contDiffAt
            ((isOpen_lt continuous_const continuous_fst).mem_nhds hp_pos)).differentiableAt
            (by simp)
        rw [fderiv_comp z hd_out (hd_G.comp z hd_loc), fderiv_comp z hd_G hd_loc]
        simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
        rw [outPolarMap_det δ₀ hp_pos, hG_pres _ (hloc_maps hz), locPolarChart_det hz.2]
    refine ⟨fun z hz ↦ ?_, fun z hz u v ↦ ?_⟩
    · obtain ⟨V, hVo, hzV, Floc, hF_sm, heq_V, _⟩ := hlocal_all z hz
      exact ((hF_sm.contDiffAt (hVo.mem_nhds hzV)).congr_of_eventuallyEq
        (heq_V.eventuallyEq_of_mem (hVo.mem_nhds hzV))).contDiffWithinAt
    · obtain ⟨V, hVo, hzV, Floc, _, heq_V, hdet_V⟩ := hlocal_all z hz
      rw [(heq_V.eventuallyEq_of_mem (hVo.mem_nhds hzV)).fderiv_eq]
      exact hdet_V z hzV u v
  have hΦ_inj : InjOn Φ D_R := by
    have hnorm_out : ∀ z ∈ D_R, z ≠ (0, 0) → 0 < ((Φ z).1 - δ₀) ^ 2 + (Φ z).2 ^ 2 := by
      intro z hz hzne; simp only [Φ, hzne, ite_false]
      have hs_R : (z.1 ^ 2 + z.2 ^ 2) / 2 ∈ Ioo 0 (R ^ 2 / 2) :=
        ⟨half_pos (norm_sq_pos_of_ne_zero hzne), div_lt_div_of_pos_right hz two_pos⟩
      set p := G ((z.1 ^ 2 + z.2 ^ 2) / 2, Complex.arg ⟨z.1, z.2⟩)
      have hp_pos : 0 < p.1 := hG_maps ⟨hs_R, trivial⟩
      dsimp [outPolarMap]
      have hsq : (δ₀ + √(2 * p.1) * Real.cos p.2 - δ₀) ^ 2 +
          (√(2 * p.1) * Real.sin p.2) ^ 2 = 2 * p.1 := by
        rw [add_sub_cancel_left, mul_pow, mul_pow, Real.sq_sqrt (mul_pos two_pos hp_pos).le,
          ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      linarith
    intro z₁ hz₁ z₂ hz₂ heq
    by_cases hz₁0 : z₁ = (0, 0)
    · subst hz₁0; by_contra hz₂_ne
      have hgt := hnorm_out z₂ hz₂ (Ne.symm hz₂_ne); rw [← heq] at hgt; simp [Φ] at hgt
    · have hz₂0 : z₂ ≠ (0, 0) := fun h ↦ by
        subst h; have hgt := hnorm_out z₁ hz₁ hz₁0; rw [heq] at hgt; simp [Φ] at hgt
      simp only [Φ, hz₁0, hz₂0, ite_false] at heq
      let s₁ := (z₁.1 ^ 2 + z₁.2 ^ 2) / 2; let s₂ := (z₂.1 ^ 2 + z₂.2 ^ 2) / 2
      have hs₁_R : s₁ ∈ Ioo 0 (R ^ 2 / 2) :=
        ⟨half_pos (norm_sq_pos_of_ne_zero hz₁0), div_lt_div_of_pos_right hz₁ two_pos⟩
      have hs₂_R : s₂ ∈ Ioo 0 (R ^ 2 / 2) :=
        ⟨half_pos (norm_sq_pos_of_ne_zero hz₂0), div_lt_div_of_pos_right hz₂ two_pos⟩
      let φ₁ := Complex.arg (⟨z₁.1, z₁.2⟩ : ℂ); let φ₂ := Complex.arg (⟨z₂.1, z₂.2⟩ : ℂ)
      let p₁ := G (s₁, φ₁); let p₂ := G (s₂, φ₂)
      have hp₁_pos : 0 < p₁.1 := hG_maps ⟨hs₁_R, trivial⟩
      have hp₂_pos : 0 < p₂.1 := hG_maps ⟨hs₂_R, trivial⟩
      have heq1 : √(2 * p₁.1) * Real.cos p₁.2 = √(2 * p₂.1) * Real.cos p₂.2 := by
        have h := congr_arg Prod.fst heq; dsimp [outPolarMap] at h; linarith
      have heq2 : √(2 * p₁.1) * Real.sin p₁.2 = √(2 * p₂.1) * Real.sin p₂.2 :=
        congr_arg Prod.snd heq
      have hp_fst : p₁.1 = p₂.1 := by
        have hsq1 : (√(2 * p₁.1) * Real.cos p₁.2) ^ 2 +
            (√(2 * p₁.1) * Real.sin p₁.2) ^ 2 = 2 * p₁.1 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos two_pos hp₁_pos).le, ← mul_add,
            Real.cos_sq_add_sin_sq, mul_one]
        have hsq2 : (√(2 * p₂.1) * Real.cos p₂.2) ^ 2 +
            (√(2 * p₂.1) * Real.sin p₂.2) ^ 2 = 2 * p₂.1 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos two_pos hp₂_pos).le, ← mul_add,
            Real.cos_sq_add_sin_sq, mul_one]
        linarith [congr_arg (· ^ 2) heq1, congr_arg (· ^ 2) heq2]
      have hrt_ne : √(2 * p₁.1) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos two_pos hp₁_pos)).ne'
      rw [← hp_fst] at heq1 heq2
      have hexp_p : Complex.exp ((p₁.2 : ℂ) * Complex.I) =
          Complex.exp ((p₂.2 : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          mul_left_cancel₀ hrt_ne heq1, mul_left_cancel₀ hrt_ne heq2]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_p
      have hp_snd : p₁.2 = p₂.2 + k * (2 * Real.pi) := by
        have h := congr_arg Complex.im hk; simpa [mul_assoc] using h
      obtain ⟨hs_eq, hφ_shift⟩ := hG_rec s₁ hs₁_R s₂ hs₂_R φ₁ φ₂ k hp_fst hp_snd
      have hnorm_eq : ‖(⟨z₁.1, z₁.2⟩ : ℂ)‖ = ‖(⟨z₂.1, z₂.2⟩ : ℂ)‖ := by
        have hsq_eq : z₁.1 ^ 2 + z₁.2 ^ 2 = z₂.1 ^ 2 + z₂.2 ^ 2 := by
          dsimp [s₁, s₂] at hs_eq; linarith
        simp only [Complex.norm_def, Complex.normSq_mk]
        exact congr_arg Real.sqrt (by linarith)
      have hcos_φ : Real.cos φ₁ = Real.cos φ₂ := by
        rw [hφ_shift]; simpa [mul_comm (k : ℝ)] using Real.cos_periodic.int_mul k φ₂
      have hsin_φ : Real.sin φ₁ = Real.sin φ₂ := by
        rw [hφ_shift]; simpa [mul_comm (k : ℝ)] using Real.sin_periodic.int_mul k φ₂
      have hre1 : ‖(⟨z₁.1, z₁.2⟩ : ℂ)‖ * Real.cos φ₁ = z₁.1 := Complex.norm_mul_cos_arg _
      have hre2 : ‖(⟨z₂.1, z₂.2⟩ : ℂ)‖ * Real.cos φ₂ = z₂.1 := Complex.norm_mul_cos_arg _
      have him1 : ‖(⟨z₁.1, z₁.2⟩ : ℂ)‖ * Real.sin φ₁ = z₁.2 := Complex.norm_mul_sin_arg _
      have him2 : ‖(⟨z₂.1, z₂.2⟩ : ℂ)‖ * Real.sin φ₂ = z₂.2 := Complex.norm_mul_sin_arg _
      exact Prod.ext (by rw [← hre1, ← hre2, hnorm_eq, hcos_φ])
        (by rw [← him1, ← him2, hnorm_eq, hsin_φ])
  exact ⟨Φ, isSymplecticEmbeddingOn_real_iff.mpr
    ⟨hΦ_smooth_and_det.1, fun z hz ↦ (hΦ_bounds z hz).1, hΦ_inj, hΦ_smooth_and_det.2⟩,
    fun z hz ↦ (hΦ_bounds z hz).2⟩

/-- The half-plane spinor coordinate map
$(u, v) \mapsto ((u^2 + v^2)/4,\; \pi + 2\arctan(v / u))$ from $\{u > 0\} \subseteq \mathbb{R}^2$
into $(0, \infty) \times (0, 2\pi)$. -/
noncomputable def halfPlaneSpinorMap (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 ^ 2 + z.2 ^ 2) / 4, Real.pi + 2 * Real.arctan (z.2 / z.1))

/-- Definitional characterization of `halfPlaneSpinorMap`. -/
theorem halfPlaneSpinorMap_def (z : ℝ × ℝ) :
    halfPlaneSpinorMap z =
      ((z.1 ^ 2 + z.2 ^ 2) / 4, Real.pi + 2 * Real.arctan (z.2 / z.1)) := by rfl

/-- `halfPlaneSpinorMap` is a symplectic embedding of the open right half-plane $\{u > 0\}$ into the
open action-angle strip $(0, \infty) \times (0, 2\pi)$. -/
theorem isSymplecticEmbeddingOn_halfPlaneSpinorMap :
    (TauCeti.stdSymplecticForm (V := ℝ)).IsSymplecticEmbeddingOn
      {z : ℝ × ℝ | 0 < z.1}
      {w : ℝ × ℝ | 0 < w.1 ∧ w.2 ∈ Ioo 0 (2 * Real.pi)} halfPlaneSpinorMap := by
  rw [isSymplecticEmbeddingOn_real_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1 ^ 2 + z.2 ^ 2) / 4) {z | 0 < z.1} :=
      (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const 4).contDiffOn
    have hc_div : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ z.2 / z.1) {z | 0 < z.1} :=
      contDiffOn_snd.div contDiffOn_fst fun _ hz ↦ hz.ne'
    have hc_atan : ContDiff ℝ ∞ Real.arctan :=
      contDiff_infty.mpr fun _ ↦ Real.contDiff_arctan
    have hc2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ Real.pi + 2 * Real.arctan (z.2 / z.1))
        {z | 0 < z.1} :=
      contDiffOn_const.add (contDiffOn_const.mul (hc_atan.comp_contDiffOn hc_div))
    exact hc1.prodMk hc2
  · intro z hz
    change 0 < z.1 at hz
    have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hz) (sq_nonneg _)
    have hlt1 : -(Real.pi / 2) < Real.arctan (z.2 / z.1) := Real.neg_pi_div_two_lt_arctan _
    have hlt2 : Real.arctan (z.2 / z.1) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    exact ⟨by dsimp [halfPlaneSpinorMap]; positivity,
      ⟨by dsimp [halfPlaneSpinorMap]; linarith, by dsimp [halfPlaneSpinorMap]; linarith⟩⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    change 0 < z₁.1 at hz₁; change 0 < z₂.1 at hz₂
    have h1 : (z₁.1 ^ 2 + z₁.2 ^ 2) / 4 = (z₂.1 ^ 2 + z₂.2 ^ 2) / 4 := congr_arg Prod.fst heq
    have h2 : Real.pi + 2 * Real.arctan (z₁.2 / z₁.1) =
        Real.pi + 2 * Real.arctan (z₂.2 / z₂.1) := congr_arg Prod.snd heq
    have hatan : Real.arctan (z₁.2 / z₁.1) = Real.arctan (z₂.2 / z₂.1) := by linarith
    have hratio : z₁.2 / z₁.1 = z₂.2 / z₂.1 := by
      have htan := congr_arg Real.tan hatan
      rwa [Real.tan_arctan, Real.tan_arctan] at htan
    set m := z₂.2 / z₂.1
    have hz₁2 : z₁.2 = m * z₁.1 := (div_eq_iff hz₁.ne').mp hratio
    have hz₂2 : z₂.2 = m * z₂.1 := (div_eq_iff hz₂.ne').mp rfl
    have hsq_eq : z₁.1 ^ 2 * (1 + m ^ 2) = z₂.1 ^ 2 * (1 + m ^ 2) := by
      have hsum : z₁.1 ^ 2 + z₁.2 ^ 2 = z₂.1 ^ 2 + z₂.2 ^ 2 := by linarith
      rw [hz₁2, hz₂2] at hsum; linarith
    have h1m_pos : 0 < 1 + m ^ 2 := by positivity
    have hx_sq : z₁.1 ^ 2 = z₂.1 ^ 2 := mul_right_cancel₀ h1m_pos.ne' hsq_eq
    have hx_eq : z₁.1 = z₂.1 := (sq_eq_sq₀ hz₁.le hz₂.le).mp hx_sq
    ext
    · exact hx_eq
    · rw [hz₁2, hz₂2, hx_eq]
  · intro z hz u v
    change 0 < z.1 at hz
    have hz_ne : z.1 ≠ 0 := hz.ne'
    have hnorm_pos : 0 < z.1 ^ 2 + z.2 ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hz) (sq_nonneg _)
    let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
    let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hd1 : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) / 4)
        ((z.1 / 2) • fstL + (z.2 / 2) • sndL) z := by
      have hdiv : (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) / 4) =
          fun w : ℝ × ℝ ↦ (1 / 4 : ℝ) * (w.1 ^ 2 + w.2 ^ 2) := by ext w; ring
      rw [hdiv]
      refine (((hasFDerivAt_fst_sq z).add (hasFDerivAt_snd_sq z)).const_mul
        (1 / 4 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hd_inv : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1)⁻¹) ((-(1 / z.1 ^ 2)) • fstL) z :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := Inv.inv) z (hasDerivAt_inv hz_ne)
        fstL.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
          simp only [smul_apply, smul_eq_mul]; ring)
    have hd_quot : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 / w.1)
        ((-(z.2 / z.1 ^ 2)) • fstL + (1 / z.1) • sndL) z := by
      simp only [div_eq_mul_inv]
      refine (sndL.hasFDerivAt.mul hd_inv).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      have hsz : sndL z = z.2 := rfl
      simp only [add_apply, smul_apply, smul_eq_mul, hsz]; ring
    have hd2 : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.pi + 2 * Real.arctan (w.2 / w.1))
        ((-(2 * z.2 / (z.1 ^ 2 + z.2 ^ 2))) • fstL +
          (2 * z.1 / (z.1 ^ 2 + z.2 ^ 2)) • sndL) z := by
      have hatan := HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) z
        (Real.hasDerivAt_arctan (z.2 / z.1)) hd_quot
      refine ((hasFDerivAt_const Real.pi z).add (hatan.const_mul 2)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [add_apply, smul_apply, zero_add, smul_eq_mul]
      field_simp [hz_ne, hnorm_pos.ne']
    have hdf : HasFDerivAt halfPlaneSpinorMap _ z := hd1.prodMk hd2
    rw [hdf.fderiv]
    refine planarSymplectic_of_det_eq_one ?_ u v
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, fstL, sndL,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]
    field_simp [hnorm_pos.ne']
    ring

/-- **Planar Traynor disc-to-strip symplectic embedding:** for every $R > 0$ and $\varepsilon > 0$,
there exists a symplectic embedding $\beta$ of the open disc $\{z \in \mathbb{R}^2 \mid
z_1^2 + z_2^2 < R^2\}$ into $(0, \infty) \times (0, 2\pi)$ satisfying
$2\pi (\beta(z))_1 < \pi(z_1^2 + z_2^2) + \varepsilon$ for all $z$ in the disc. -/
theorem exists_planar_traynor_embedding {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ β : ℝ × ℝ → ℝ × ℝ,
      (TauCeti.stdSymplecticForm (V := ℝ)).IsSymplecticEmbeddingOn
        {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < R ^ 2}
        {w : ℝ × ℝ | 0 < w.1 ∧ w.2 ∈ Ioo 0 (2 * Real.pi)} β ∧
      ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < R ^ 2 →
        2 * Real.pi * (β z).1 < Real.pi * (z.1 ^ 2 + z.2 ^ 2) + ε := by
  obtain ⟨Φ, hΦ_symp, hΦ_bound⟩ :=
    exists_starFold_symplecticEmbeddingOn (R := R) (ε := 2 * ε / Real.pi) hR
      (div_pos (by positivity) Real.pi_pos)
  have hDR_open : IsOpen {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < R ^ 2} :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hH_open : IsOpen {w : ℝ × ℝ | 0 < w.1} := isOpen_lt continuous_const continuous_fst
  refine ⟨halfPlaneSpinorMap ∘ Φ,
    isSymplecticEmbeddingOn_halfPlaneSpinorMap.comp hDR_open hH_open hΦ_symp, fun z hz ↦ ?_⟩
  have hb := hΦ_bound z hz
  simp only [Function.comp_apply, halfPlaneSpinorMap]
  have hmul := mul_lt_mul_of_pos_left hb (half_pos Real.pi_pos)
  have hsimp : (Real.pi / 2) * (2 * (z.1 ^ 2 + z.2 ^ 2) + 2 * ε / Real.pi) =
      Real.pi * (z.1 ^ 2 + z.2 ^ 2) + ε := by
    field_simp [Real.pi_pos.ne']
  linarith

end PlanarStarFoldAndSpinor

/-! ### 2. Open Toric Action Simplex and Cylindrical Upper Bound -/

section OpenToricSimplex

/-- The open toric action-angle simplex
$\Delta_{\mathrm{act}}^n(c) = \{(J, \theta) \in (0, \infty)^n \times (0, 2\pi)^n \mid
2\pi \sum_i J_i < c\} \subseteq \mathbb{R}^n \times \mathbb{R}^n$. -/
def openToricActionSimplex (n : ℕ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, 0 < x.1 i) ∧ (∀ i, x.2 i ∈ Ioo 0 (2 * Real.pi)) ∧
    2 * Real.pi * ∑ i, x.1 i < c}

/-- Definitional characterization of `openToricActionSimplex`. -/
theorem openToricActionSimplex_def (n : ℕ) (c : ℝ) :
    openToricActionSimplex n c =
      {x | (∀ i, 0 < x.1 i) ∧ (∀ i, x.2 i ∈ Ioo 0 (2 * Real.pi)) ∧
        2 * Real.pi * ∑ i, x.1 i < c} := by rfl

/-- Membership criterion for `openToricActionSimplex`. -/
@[simp]
theorem mem_openToricActionSimplex_iff {n : ℕ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    x ∈ openToricActionSimplex n c ↔
      (∀ i, 0 < x.1 i) ∧ (∀ i, x.2 i ∈ Ioo 0 (2 * Real.pi)) ∧
        2 * Real.pi * ∑ i, x.1 i < c := Iff.rfl

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] {m : ℕ}
    (g : Fin m → X → ℝ) (hg : ∀ i, Continuous (g i)) :
    Continuous fun x ↦ ∑ i, g i x := by
  have hfin : ∀ s : Finset (Fin m), Continuous fun x ↦ ∑ i ∈ s, g i x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]; exact (hg a).add ih
  exact hfin Finset.univ

/-- `openToricActionSimplex n c` is an open subset of $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem isOpen_openToricActionSimplex (n : ℕ) (c : ℝ) :
    IsOpen (openToricActionSimplex n c) := by
  have hcoord1 : ∀ i : Fin n,
      Continuous fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ x.1 i :=
    fun i ↦ (EuclideanSpace.proj i).continuous.comp continuous_fst
  have hcoord2 : ∀ i : Fin n,
      Continuous fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ x.2 i :=
    fun i ↦ (EuclideanSpace.proj i).continuous.comp continuous_snd
  have h1 : IsOpen {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x.1 i} := by
    have heq : {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x.1 i} =
        ⋂ i, {x | 0 < x.1 i} := by ext x; simp
    rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcoord1 i)
  have h2 : IsOpen {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      ∀ i, x.2 i ∈ Ioo 0 (2 * Real.pi)} := by
    have heq : {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        ∀ i, x.2 i ∈ Ioo 0 (2 * Real.pi)} = ⋂ i, {x | x.2 i ∈ Ioo 0 (2 * Real.pi)} := by
      ext x; simp
    rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (hcoord2 i)
  have h3 : IsOpen {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      2 * Real.pi * ∑ i, x.1 i < c} :=
    isOpen_lt (continuous_const.mul (continuous_sum_fin _ hcoord1)) continuous_const
  exact h1.inter (h2.inter h3)

/-- Monotonicity of `openToricActionSimplex` in the capacity parameter. -/
theorem openToricActionSimplex_mono {n : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    openToricActionSimplex n c₁ ⊆ openToricActionSimplex n c₂ := fun _ ⟨h1, h2, h3⟩ ↦
  ⟨h1, h2, h3.trans_le hc⟩

/-- For $n \ge 1$ and $c \le 0$, `openToricActionSimplex n c` is empty. -/
theorem openToricActionSimplex_eq_empty_of_nonpos {n : ℕ} [NeZero n] {c : ℝ} (hc : c ≤ 0) :
    openToricActionSimplex n c = ∅ := by
  ext x
  simp only [mem_openToricActionSimplex_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro h1 _
  have hsum_pos : 0 < ∑ i : Fin n, x.1 i :=
    Finset.sum_pos (fun i _ ↦ h1 i) ⟨0, Finset.mem_univ 0⟩
  exact hc.trans (mul_pos (mul_pos two_pos Real.pi_pos) hsum_pos).le

private lemma eq_of_cos_sin_eq_mem_Ioo {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Ioo 0 (2 * Real.pi)) (h₂ : θ₂ ∈ Ioo 0 (2 * Real.pi))
    (hcos : Real.cos θ₁ = Real.cos θ₂) (hsin : Real.sin θ₁ = Real.sin θ₂) :
    θ₁ = θ₂ := by
  have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : θ₁ = θ₂ + k * (2 * Real.pi) := by
    have h := congr_arg Complex.im hk; simpa [mul_assoc] using h
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hklt | hkgt
    · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
      nlinarith [Real.pi_pos, h₁.1, h₂.2]
    · have hkge : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hkgt
      nlinarith [Real.pi_pos, h₁.2, h₂.1]
  simp [him, hk0]

/-- **Cylindrical non-squeezing upper bound:** for every $n \ge 1$ and $c \ge 0$,
$c_G(\Delta_{\mathrm{act}}^n(c)) \le c$. -/
theorem gromovWidth_openToricActionSimplex_le (n : ℕ) [NeZero n] {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.gromovWidth n (openToricActionSimplex n c) ≤ ENNReal.ofReal c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [openToricActionSimplex_eq_empty_of_nonpos le_rfl, ENNReal.ofReal_zero,
      TauCeti.gromovWidth_def]
    refine iSup₂_le fun R hR ↦ iSup_le fun ⟨f, hf⟩ ↦ ?_
    exfalso
    have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
        TauCeti.symplecticBall n R := TauCeti.zero_mem_symplecticBall hR
    exact notMem_empty (f 0) ((TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mp hf).2.1 h0)
  set R : ℝ := √(c / Real.pi)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hc_pos Real.pi_pos)
  have hR_sq : R ^ 2 = c / Real.pi := Real.sq_sqrt (div_nonneg hc_pos.le Real.pi_pos.le)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  let p₁ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin n)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  let p₂ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin n)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  let f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := fun z ↦
    (z.1 + (√(2 * p₁ z) * Real.cos (p₂ z) - p₁ z) • e₀,
      z.2 + (√(2 * p₁ z) * Real.sin (p₂ z) - p₂ z) • e₀)
  let U₀ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := {z | 0 < p₁ z}
  have hsub_U₀ : openToricActionSimplex n c ⊆ U₀ := fun z hz ↦ hz.1 0
  have hf_smooth : ContDiffOn ℝ ∞ f U₀ := by
    have hrt : ContDiffOn ℝ ∞ (fun z ↦ √(2 * p₁ z)) U₀ :=
      ContDiffOn.sqrt (contDiffOn_const.mul p₁.contDiff.contDiffOn) fun _ hz ↦
        (mul_pos two_pos hz).ne'
    have hc1 : ContDiffOn ℝ ∞ (fun z ↦ √(2 * p₁ z) * Real.cos (p₂ z) - p₁ z) U₀ :=
      (hrt.mul (Real.contDiff_cos.comp p₂.contDiff).contDiffOn).sub p₁.contDiff.contDiffOn
    have hc2 : ContDiffOn ℝ ∞ (fun z ↦ √(2 * p₁ z) * Real.sin (p₂ z) - p₂ z) U₀ :=
      (hrt.mul (Real.contDiff_sin.comp p₂.contDiff).contDiffOn).sub p₂.contDiff.contDiffOn
    exact (contDiffOn_fst.add (hc1.smul contDiffOn_const)).prodMk
      (contDiffOn_snd.add (hc2.smul contDiffOn_const))
  have hf_coord : ∀ z, (f z).1 0 = √(2 * z.1 0) * Real.cos (z.2 0) ∧
      (f z).2 0 = √(2 * z.1 0) * Real.sin (z.2 0) ∧
      ∀ i : Fin n, i ≠ 0 → (f z).1 i = z.1 i ∧ (f z).2 i = z.2 i := fun z ↦
    ⟨by simp [f, e₀, p₁, p₂], by simp [f, e₀, p₁, p₂],
      fun i hi ↦ ⟨by simp [f, e₀, hi], by simp [f, e₀, hi]⟩⟩
  have hf_emb : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (openToricActionSimplex n c) (TauCeti.symplecticCylinder n R) f := by
    refine TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mpr
      ⟨hf_smooth.mono hsub_U₀, ?_, ?_, ?_⟩
    · intro z hz
      rw [TauCeti.mem_symplecticCylinder_iff_sq hR_pos, (hf_coord z).1, (hf_coord z).2.1, hR_sq]
      have hz0_pos : 0 < z.1 0 := hz.1 0
      have hsq : (√(2 * z.1 0) * Real.cos (z.2 0)) ^ 2 +
          (√(2 * z.1 0) * Real.sin (z.2 0)) ^ 2 = 2 * z.1 0 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_add, Real.cos_sq_add_sin_sq,
          mul_one]
      have hle_sum : z.1 0 ≤ ∑ i : Fin n, z.1 i :=
        Finset.single_le_sum (fun i _ ↦ (hz.1 i).le) (Finset.mem_univ 0)
      rw [hsq, lt_div_iff₀ Real.pi_pos]
      nlinarith [hz.2.2, Real.pi_pos]
    · intro z₁ hz₁ z₂ hz₂ hfeq
      have h10 : √(2 * z₁.1 0) * Real.cos (z₁.2 0) = √(2 * z₂.1 0) * Real.cos (z₂.2 0) := by
        rw [← (hf_coord z₁).1, ← (hf_coord z₂).1, hfeq]
      have h20 : √(2 * z₁.1 0) * Real.sin (z₁.2 0) = √(2 * z₂.1 0) * Real.sin (z₂.2 0) := by
        rw [← (hf_coord z₁).2.1, ← (hf_coord z₂).2.1, hfeq]
      have hJ0 : z₁.1 0 = z₂.1 0 := by
        have hsq1 : (√(2 * z₁.1 0) * Real.cos (z₁.2 0)) ^ 2 +
            (√(2 * z₁.1 0) * Real.sin (z₁.2 0)) ^ 2 = 2 * z₁.1 0 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos two_pos (hz₁.1 0)).le, ← mul_add,
            Real.cos_sq_add_sin_sq, mul_one]
        have hsq2 : (√(2 * z₂.1 0) * Real.cos (z₂.2 0)) ^ 2 +
            (√(2 * z₂.1 0) * Real.sin (z₂.2 0)) ^ 2 = 2 * z₂.1 0 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos two_pos (hz₂.1 0)).le, ← mul_add,
            Real.cos_sq_add_sin_sq, mul_one]
        linarith [congr_arg (· ^ 2) h10, congr_arg (· ^ 2) h20]
      have hrt_ne : √(2 * z₁.1 0) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos two_pos (hz₁.1 0))).ne'
      rw [← hJ0] at h10 h20
      have hθ0 : z₁.2 0 = z₂.2 0 :=
        eq_of_cos_sin_eq_mem_Ioo (hz₁.2.1 0) (hz₂.2.1 0)
          (mul_left_cancel₀ hrt_ne h10) (mul_left_cancel₀ hrt_ne h20)
      ext i
      · by_cases hi : i = 0
        · subst hi; exact hJ0
        · rw [← ((hf_coord z₁).2.2 i hi).1, ← ((hf_coord z₂).2.2 i hi).1, hfeq]
      · by_cases hi : i = 0
        · subst hi; exact hθ0
        · rw [← ((hf_coord z₁).2.2 i hi).2, ← ((hf_coord z₂).2.2 i hi).2, hfeq]
    · intro z hz u v
      have hz0_pos : 0 < p₁ z := hz.1 0
      have h2z_pos : 0 < 2 * p₁ z := mul_pos two_pos hz0_pos
      set rt := √(2 * p₁ z)
      have hrt_ne : rt ≠ 0 := (Real.sqrt_pos.mpr h2z_pos).ne'
      have hsq_rt : rt ^ 2 = 2 * p₁ z := Real.sq_sqrt h2z_pos.le
      have hd_rt : HasFDerivAt (fun w ↦ √(2 * p₁ w)) ((1 / rt) • p₁) z := by
        have h := HasDerivAt.comp_hasFDerivAt (h₂ := Real.sqrt) z
          (Real.hasDerivAt_sqrt h2z_pos.ne') (p₁.hasFDerivAt.const_mul 2)
        refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp only [smul_apply, smul_eq_mul]; change 1 / (2 * rt) * (2 * p₁ w) = 1 / rt * p₁ w
        field_simp [hrt_ne]
      have hd_cos : HasFDerivAt (fun w ↦ Real.cos (p₂ w)) ((-Real.sin (p₂ z)) • p₂) z :=
        HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) z (Real.hasDerivAt_cos (p₂ z)) p₂.hasFDerivAt
      have hd_sin : HasFDerivAt (fun w ↦ Real.sin (p₂ w)) (Real.cos (p₂ z) • p₂) z :=
        HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) z (Real.hasDerivAt_sin (p₂ z)) p₂.hasFDerivAt
      let c₁ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
        (Real.cos (p₂ z) / rt - 1) • p₁ - (rt * Real.sin (p₂ z)) • p₂
      let c₂ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
        (Real.sin (p₂ z) / rt) • p₁ + (rt * Real.cos (p₂ z) - 1) • p₂
      have hd_c₁ : HasFDerivAt (fun w ↦ √(2 * p₁ w) * Real.cos (p₂ w) - p₁ w) c₁ z :=
        ((hd_rt.mul hd_cos).sub p₁.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
          simp only [c₁, add_apply, sub_apply, smul_apply, smul_eq_mul]; ring)
      have hd_c₂ : HasFDerivAt (fun w ↦ √(2 * p₁ w) * Real.sin (p₂ w) - p₂ w) c₂ z :=
        ((hd_rt.mul hd_sin).sub p₂.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
          simp only [c₂, add_apply, sub_apply, smul_apply, smul_eq_mul]; ring)
      have hdf : HasFDerivAt f
          ((ContinuousLinearMap.fst ℝ _ _ + c₁.smulRight e₀).prod
            (ContinuousLinearMap.snd ℝ _ _ + c₂.smulRight e₀)) z :=
        ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.add (hd_c₁.smul_const e₀)).prodMk
          ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.add (hd_c₂.smul_const e₀))
      rw [hdf.fderiv]
      simp only [TauCeti.stdSymplecticForm_apply, ContinuousLinearMap.prod_apply,
        add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.smulRight_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi
        have hcs : Real.cos (p₂ z) ^ 2 + Real.sin (p₂ z) ^ 2 = 1 := Real.cos_sq_add_sin_sq (p₂ z)
        simp only [e₀, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          ite_true, c₁, c₂, add_apply, sub_apply, smul_apply, smul_eq_mul, mul_one]
        have hp₁u : p₁ u = u.1.ofLp 0 := rfl
        have hp₁v : p₁ v = v.1.ofLp 0 := rfl
        have hp₂u : p₂ u = u.2.ofLp 0 := rfl
        have hp₂v : p₂ v = v.2.ofLp 0 := rfl
        rw [hp₁u, hp₁v, hp₂u, hp₂v]
        field_simp [hrt_ne]
        linear_combination
          rt ^ 2 * (v.2.ofLp 0 * u.1.ofLp 0 - v.1.ofLp 0 * u.2.ofLp 0) * hcs
      · simp [e₀, EuclideanSpace.single, hi]
  rw [TauCeti.gromovWidth_def]
  refine iSup₂_le fun r hr ↦ iSup_le fun ⟨g, hg⟩ ↦ ?_
  have hcomp := hf_emb.comp (TauCeti.isOpen_symplecticBall n r)
    (isOpen_openToricActionSimplex n c) hg
  have hrR : r ≤ R := TauCeti.gromov_nonSqueezing hr hR_pos hcomp
  have hcap_le : Real.pi * r ^ 2 ≤ c := by
    calc Real.pi * r ^ 2
      _ ≤ Real.pi * R ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hrR) Real.pi_pos.le
      _ = c := by rw [hR_sq, mul_div_cancel₀ _ Real.pi_pos.ne']
  exact ENNReal.ofReal_le_ofReal hcap_le

end OpenToricSimplex

/-! ### 3. Traynor's Ball-to-Simplex Symplectic Embedding and Exact Gromov Width -/

section TraynorSimplex

/-- **Traynor's symplectic ball-to-simplex embedding theorem:** for every dimension $n \ge 1$,
every radius $R > 0$, and every slack $\varepsilon > 0$, the open symplectic ball $B^{2n}(R)$
embeds symplectically into `openToricActionSimplex n (Real.pi * R ^ 2 + ε)`. -/
theorem traynor_symplecticBall_openToricActionSimplex (n : ℕ) [NeZero n]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ f, (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
      (TauCeti.symplecticBall n R) (openToricActionSimplex n (Real.pi * R ^ 2 + ε)) f := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨β, hβ_symp, hβ_bound⟩ :=
    exists_planar_traynor_embedding (R := R) (ε := ε / n) hR (div_pos hε hn_pos)
  obtain ⟨hβ_sm, hβ_maps, hβ_inj, hβ_pres⟩ :=
    TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mp hβ_symp
  let coordPair : ∀ (i : Fin n),
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] (ℝ × ℝ) := fun i ↦
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _))
  let f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := fun z ↦
    (WithLp.toLp 2 fun i ↦ (β (coordPair i z)).1,
      WithLp.toLp 2 fun i ↦ (β (coordPair i z)).2)
  have hcoord_in_DR : ∀ z ∈ TauCeti.symplecticBall n R, ∀ i : Fin n,
      (coordPair i z).1 ^ 2 + (coordPair i z).2 ^ 2 < R ^ 2 := fun z hz i ↦ by
    rw [TauCeti.mem_symplecticBall_iff_sq hR] at hz
    have hle1 : (z.1 i) ^ 2 ≤ ‖z.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z.1 j‖) (Finset.mem_univ i)
    have hle2 : (z.2 i) ^ 2 ≤ ‖z.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z.2 j‖) (Finset.mem_univ i)
    dsimp [coordPair]; linarith
  let toEuc : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hf_eq : f = fun z ↦
      (toEuc (fun i ↦ (β (coordPair i z)).1), toEuc (fun i ↦ (β (coordPair i z)).2)) := rfl
  refine ⟨f, TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hf_eq]
    have hc1 : ContDiffOn ℝ ∞ (fun z ↦ fun i ↦ (β (coordPair i z)).1)
        (TauCeti.symplecticBall n R) :=
      contDiffOn_pi.mpr fun i ↦ contDiff_fst.contDiffOn.comp
        (hβ_sm.comp (coordPair i).contDiff.contDiffOn fun z hz ↦ hcoord_in_DR z hz i)
        (mapsTo_univ _ _)
    have hc2 : ContDiffOn ℝ ∞ (fun z ↦ fun i ↦ (β (coordPair i z)).2)
        (TauCeti.symplecticBall n R) :=
      contDiffOn_pi.mpr fun i ↦ contDiff_snd.contDiffOn.comp
        (hβ_sm.comp (coordPair i).contDiff.contDiffOn fun z hz ↦ hcoord_in_DR z hz i)
        (mapsTo_univ _ _)
    exact (toEuc.contDiff.comp_contDiffOn hc1).prodMk (toEuc.contDiff.comp_contDiffOn hc2)
  · intro z hz
    rw [mem_openToricActionSimplex_iff]
    refine ⟨fun i ↦ (hβ_maps (hcoord_in_DR z hz i)).1,
      fun i ↦ (hβ_maps (hcoord_in_DR z hz i)).2, ?_⟩
    have hsum_lt : ∑ i : Fin n, 2 * Real.pi * (β (coordPair i z)).1 <
        ∑ i : Fin n, (Real.pi * ((coordPair i z).1 ^ 2 + (coordPair i z).2 ^ 2) + ε / n) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ fun i _ ↦
        hβ_bound (coordPair i z) (hcoord_in_DR z hz i)
    rw [← Finset.mul_sum] at hsum_lt
    have hp : ∀ (w : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        EuclideanSpace.proj i w = w.ofLp i := fun _ _ ↦ rfl
    have hrhs : (∑ i : Fin n,
        (Real.pi * ((coordPair i z).1 ^ 2 + (coordPair i z).2 ^ 2) + ε / n)) =
        Real.pi * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) + ε := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, coordPair,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hp]
    rw [hrhs] at hsum_lt
    have hball_sq := (TauCeti.mem_symplecticBall_iff_sq hR).mp hz
    have hmul_lt := mul_lt_mul_of_pos_left hball_sq Real.pi_pos
    change 2 * Real.pi * ∑ i : Fin n, (β (coordPair i z)).1 < Real.pi * R ^ 2 + ε
    linarith
  · intro z₁ hz₁ z₂ hz₂ hfeq
    have hpair_eq : ∀ i : Fin n, coordPair i z₁ = coordPair i z₂ := fun i ↦ by
      have h1 : (β (coordPair i z₁)).1 = (β (coordPair i z₂)).1 :=
        congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (congr_arg Prod.fst hfeq)
      have h2 : (β (coordPair i z₁)).2 = (β (coordPair i z₂)).2 :=
        congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (congr_arg Prod.snd hfeq)
      exact hβ_inj (hcoord_in_DR z₁ hz₁ i) (hcoord_in_DR z₂ hz₂ i) (Prod.ext h1 h2)
    ext i
    · exact congr_arg Prod.fst (hpair_eq i)
    · exact congr_arg Prod.snd (hpair_eq i)
  · intro z hz u v
    have hDR_open : IsOpen {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < R ^ 2} :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hd_i : ∀ i : Fin n, DifferentiableAt ℝ β (coordPair i z) := fun i ↦
      (hβ_sm.contDiffAt (hDR_open.mem_nhds (hcoord_in_DR z hz i))).differentiableAt (by simp)
    have hd_pi1 : HasFDerivAt (fun w ↦ fun i : Fin n ↦ (β (coordPair i w)).1)
        (ContinuousLinearMap.pi fun i ↦
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ β (coordPair i z)).comp (coordPair i)))
        z :=
      hasFDerivAt_pi.mpr fun i ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z
        ((hd_i i).hasFDerivAt.comp z (coordPair i).hasFDerivAt)
    have hd_pi2 : HasFDerivAt (fun w ↦ fun i : Fin n ↦ (β (coordPair i w)).2)
        (ContinuousLinearMap.pi fun i ↦
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((fderiv ℝ β (coordPair i z)).comp (coordPair i)))
        z :=
      hasFDerivAt_pi.mpr fun i ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z
        ((hd_i i).hasFDerivAt.comp z (coordPair i).hasFDerivAt)
    have hdf : HasFDerivAt f _ z :=
      (toEuc.hasFDerivAt.comp z hd_pi1).prodMk (toEuc.hasFDerivAt.comp z hd_pi2)
    rw [hdf.fderiv]
    have htoEuc : ∀ (a : Fin n → ℝ) (i : Fin n), (toEuc a).ofLp i = a i := fun _ _ ↦ rfl
    simp only [TauCeti.stdSymplecticForm_apply, ContinuousLinearMap.prod_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
      ContinuousLinearMap.comp_apply, htoEuc, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpres_i := hβ_pres (coordPair i z) (hcoord_in_DR z hz i) (coordPair i u) (coordPair i v)
    simp only [TauCeti.stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial] at hpres_i
    have hcp : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        coordPair i w = (w.1.ofLp i, w.2.ofLp i) := fun _ ↦ rfl
    rw [hcp u, hcp v] at hpres_i ⊢
    linarith

/-- **Exact Gromov width of the open toric action simplex:** for every $n \ge 1$ and $c \ge 0$,
$c_G(\Delta_{\mathrm{act}}^n(c)) = c$. -/
theorem gromovWidth_openToricActionSimplex (n : ℕ) [NeZero n] {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.gromovWidth n (openToricActionSimplex n c) = ENNReal.ofReal c := by
  refine le_antisymm (gromovWidth_openToricActionSimplex_le n hc) ?_
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let δr : ℝ := (δ : ℝ)
    have hδr_pos : 0 < δr := δ.coe_pos.mpr hδ
    by_cases hδc : c ≤ δr
    · have h1 : ENNReal.ofReal c ≤ (δ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hδc
      exact h1.trans (le_add_of_nonneg_left zero_le)
    · push Not at hδc
      set a : ℝ := c - δr
      have ha_pos : 0 < a := sub_pos.mpr hδc
      set R : ℝ := √(a / Real.pi)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos ha_pos Real.pi_pos)
      have hpiR2 : Real.pi * R ^ 2 = a := by
        simp only [R, Real.sq_sqrt (div_nonneg ha_pos.le Real.pi_pos.le)]
        field_simp [Real.pi_pos.ne']
      obtain ⟨f, hf⟩ :=
        traynor_symplecticBall_openToricActionSimplex n (R := R) (ε := δr) hR_pos hδr_pos
      have hcap_eq : Real.pi * R ^ 2 + δr = c := by rw [hpiR2]; dsimp [a]; ring
      rw [hcap_eq] at hf
      have hle := TauCeti.le_gromovWidth_of_isSymplecticEmbeddingOn hR_pos hf
      rw [hpiR2] at hle
      have hc_add : ENNReal.ofReal c = ENNReal.ofReal a + (δ : ℝ≥0∞) := by
        have hc_eq : c = a + δr := by dsimp [a]; ring
        rw [hc_eq, ENNReal.ofReal_add ha_pos.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [hc_add]
      gcongr

end TraynorSimplex

end Symplectic
