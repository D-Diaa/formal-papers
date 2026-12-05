module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic
import PaperLib.Geometry.Hyperbolic.WeilPetersson.BorderedRigidity
import PaperLib.Geometry.Hyperbolic.WeilPetersson.PuncturedModularTorus
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct

/-! # Hyperbolic Axis Intersections and Geodesic Lengths on the Punctured Modular Torus

Establishes the exact Fricke–Goldman commutator-trace criterion for transverse intersection of
hyperbolic axes in `ℍ` and applies it under standard Lean axioms to explicit essential closed
geodesics on the once-punctured modular torus `Y₀ ∈ BorderedTeichmullerSpace 1 1 ![0]` of
hyperbolic area `2π`.

## Main results

* `PaperLib.WeilPetersson.not_eq_and_not_disjoint_pslAxis_iff_trace_comm_lt_two`: for hyperbolic
  matrices `X, Y ∈ SL(2, ℝ)`, their axes `pslAxis X` and `pslAxis Y` intersect transversely in `ℍ`
  (neither equal nor disjoint) if and only if `tr(X Y X⁻¹ Y⁻¹) < 2`.
* `PaperLib.WeilPetersson.disjoint_pslAxis_of_le_two_arsinh_one`: hyperbolic collar disjointness
  criterion for pairs of hyperbolic elements of `PSL(2, ℝ)` of length `≤ 2 arsinh 1` whose
  commutator is trivial or hyperbolic.
* `PaperLib.WeilPetersson.short_unorientedGeodesicImage_disjoint`: standard-axiom disjointness of
  distinct unoriented primitive closed geodesics of length `≤ 2 arsinh 1` on `X : ModuliSpace g`.
* `PaperLib.WeilPetersson.puncturedModularTorus_generator_length_lt_area`: on the punctured
  modular torus `Y₀`, the handle generator `a` realizes a simple, non-filling essential closed
  geodesic `η` with `2 cosh(curveLength Y₀ η / 2) = 3` and
  `2 * curveLength Y₀ η < borderedArea 1 1`, refuting the conclusion when `IsFillingCurve` is
  dropped.
* `PaperLib.WeilPetersson.puncturedModularTorus_fillingWord_length_ge_area`: on `Y₀`, the filling
  word `a² b a⁻¹ b` realizes an essential closed geodesic `η` with
  `2 cosh(curveLength Y₀ η / 2) = 18`, `totalBoundaryLength ![0] ≤ 2 * curveLength Y₀ η`,
  `borderedArea 1 1 ≤ 2 * curveLength Y₀ η`, transverse self-intersection, and transverse
  intersections with `a`, `b`, and `a b²`.

## References

* A. F. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics **91**,
  Springer, 1983, §§4.3 and 7.34–7.35, DOI `10.1007/978-1-4612-1146-4`.
* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
  Birkhäuser, 1992 (2010 reprint), §§1.5–1.6, DOI `10.1007/978-0-8176-4992-0`.
* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series
  **49**, Princeton University Press, 2012, §§1.2–1.3, DOI `10.1515/9781400839049`. -/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane WeilPetersson
open scoped MatrixGroups Pointwise

namespace PaperLib.WeilPetersson

private lemma two_mul_cosh_pslTranslationLength_sl2r {M : SL(2, ℝ)}
    (hM : 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    0 < pslTranslationLength (M : PSL(2, ℝ)) ∧
      2 * Real.cosh (pslTranslationLength (M : PSL(2, ℝ)) / 2) =
        |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  obtain ⟨σ, s, hs, heq⟩ := exists_eq_conj_dilation_of_two_lt_abs_trace hM
  have hlen : pslTranslationLength (M : PSL(2, ℝ)) = |s| := by
    rw [heq, pslTranslationLength_conj, pslTranslationLength_dilation]
  refine ⟨hlen ▸ abs_pos.mpr hs, ?_⟩
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective σ
  have hker : M⁻¹ * (G * dilation s * G⁻¹) ∈ Subgroup.center SL(2, ℝ) := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv]
    have hG' : (G : PSL(2, ℝ)) = σ := hG
    rw [hG', heq]; group
  have habs_tr : |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| =
      |((dilation s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    have hconj_tr : ((G * dilation s * G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
        ((dilation s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace :=
      Matrix.SpecialLinearGroup.trace_mul_mul_inv G (dilation s)
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hker with h1 | hneg1
    · rw [inv_mul_eq_one.mp h1, hconj_tr]
    · have hM_eq : G * dilation s * G⁻¹ = -M := by
        simpa using congrArg (M * ·) hneg1
      have htr_neg : ((-M : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
          -(M : Matrix (Fin 2) (Fin 2) ℝ).trace := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
      rw [← abs_neg, ← htr_neg, ← hM_eq, hconj_tr]
  rw [hlen, habs_tr, Matrix.SpecialLinearGroup.trace_dilation]
  have hcosh : Real.exp (s / 2) + Real.exp (-(s / 2)) = 2 * Real.cosh (|s| / 2) := by
    rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_div, Real.cosh_abs, Real.cosh_eq]
    norm_num; ring
  rw [hcosh, abs_of_pos (mul_pos two_pos (Real.cosh_pos _))]

private lemma mem_pslAxis_sl2r_iff_semicircle {M : SL(2, ℝ)}
    (hM : 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|) (z : ℍ) :
    z ∈ pslAxis (M : PSL(2, ℝ)) ↔
      -((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * (z.re ^ 2 + z.im ^ 2) +
        ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) * z.re +
        (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
  let g : GL (Fin 2) ℝ := mapGL ℝ M
  set a : ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b : ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c : ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d : ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet : a * d - b * c = 1 := by
    have hd := M.det_coe; rw [Matrix.det_fin_two] at hd; exact hd
  obtain ⟨hlen_pos, hcosh⟩ := two_mul_cosh_pslTranslationLength_sl2r hM
  have htr_sq : |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| ^ 2 = (a + d) ^ 2 := by
    rw [sq_abs]; simp [Matrix.trace_fin_two, a, d]
  have hsinh_len : 4 * Real.sinh (pslTranslationLength (M : PSL(2, ℝ)) / 2) ^ 2 =
      (a + d) ^ 2 - 4 := by
    have hcs := Real.cosh_sq_sub_sinh_sq (pslTranslationLength (M : PSL(2, ℝ)) / 2)
    have hc2 : 4 * Real.cosh (pslTranslationLength (M : PSL(2, ℝ)) / 2) ^ 2 = (a + d) ^ 2 := by
      calc 4 * Real.cosh (pslTranslationLength (M : PSL(2, ℝ)) / 2) ^ 2
          = (2 * Real.cosh (pslTranslationLength (M : PSL(2, ℝ)) / 2)) ^ 2 := by ring
        _ = (a + d) ^ 2 := by rw [hcosh, htr_sq]
    linarith
  have hg_smul : (M : PSL(2, ℝ)) • z = g • z := by
    rw [pslMk_smul, MulAction.compHom_smul_def]
  have hg_det : (0 : ℝ) < g.det.val := by simp [g, det_mapGL]
  have hdn_pos : 0 < Complex.normSq (denom g z) := Complex.normSq_pos.mpr (denom_ne_zero g z)
  have hcoe_w : ((g • z : ℍ) : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hg_det z]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g, a, b, c, d]
  have hdenom_eq : denom g z = (c : ℂ) * z + d := by
    simp [UpperHalfPlane.denom, g, c, d]
  have him_w : (g • z).im = z.im / Complex.normSq ((c : ℂ) * z + d) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, hdenom_eq]; simp [g, det_mapGL]
  have hcd_ne : ((c : ℂ) * z + d) ≠ 0 := hdenom_eq ▸ denom_ne_zero g z
  have hdiff : ((g • z : ℍ) : ℂ) - (z : ℂ) =
      (-(c : ℂ) * (z : ℂ) ^ 2 + ((a : ℂ) - d) * z + b) / ((c : ℂ) * z + d) := by
    rw [hcoe_w, div_sub' hcd_ne]; congr 1; ring
  have hdist_sq : dist ((g • z : ℍ) : ℂ) (z : ℂ) ^ 2 / (4 * (g • z).im * z.im) =
      Complex.normSq (-(c : ℂ) * (z : ℂ) ^ 2 + ((a : ℂ) - d) * z + b) / (4 * z.im ^ 2) := by
    rw [Complex.dist_eq, Complex.sq_norm, hdiff, map_div₀, him_w]
    have hiz : z.im ≠ 0 := z.im_ne_zero
    have hnsq_ne : Complex.normSq ((c : ℂ) * z + d) ≠ 0 := (hdenom_eq ▸ hdn_pos).ne'
    field_simp [hiz, hnsq_ne]
  set S : ℝ := -c * (z.re ^ 2 + z.im ^ 2) + (a - d) * z.re + b
  have hpoly : Complex.normSq (-(c : ℂ) * (z : ℂ) ^ 2 + ((a : ℂ) - d) * z + b) =
      S ^ 2 + ((a + d) ^ 2 - 4) * z.im ^ 2 := by
    have hz_eq : (z : ℂ) = ⟨z.re, z.im⟩ := rfl
    rw [Complex.normSq_apply]
    simp only [hz_eq, sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, S]
    linear_combination -4 * z.im ^ 2 * hdet
  rw [mem_pslAxis_iff, hg_smul, UpperHalfPlane.dist_eq_iff_eq_sq_sinh hlen_pos.le, hdist_sq, hpoly]
  have hy2 : 0 < 4 * z.im ^ 2 := by positivity [z.im_pos]
  rw [div_eq_iff hy2.ne']
  have hrhs : Real.sinh (pslTranslationLength (M : PSL(2, ℝ)) / 2) ^ 2 * (4 * z.im ^ 2) =
      ((a + d) ^ 2 - 4) * z.im ^ 2 := by linear_combination z.im ^ 2 * hsinh_len
  rw [hrhs]
  exact ⟨fun h ↦ sq_eq_zero_iff.mp (by linarith), fun hS ↦ by rw [hS]; ring⟩

private lemma trace_comm_dilation (s : ℝ) (Y : SL(2, ℝ)) :
    ((dilation s * Y * (dilation s)⁻¹ * Y⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 - (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 *
        ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Y : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
  set a : ℝ := (Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b : ℝ := (Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c : ℝ := (Y : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d : ℝ := (Y : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet : a * d - b * c = 1 := by
    have hd := Y.det_coe; rw [Matrix.det_fin_two] at hd; exact hd
  have hinv : ((Y⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![d, -b; -c, a] := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, a, b, c, d]
  have hdil_inv : (((dilation s)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.exp (-(s / 2)), 0; 0, Real.exp (s / 2)] := by
    rw [Matrix.SpecialLinearGroup.dilation_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div]
  have hdil : ((dilation s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.exp (s / 2), 0; 0, Real.exp (-(s / 2))] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hY : (Y : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; c, d] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [Matrix.SpecialLinearGroup.coe_mul, hdil, hdil_inv, hY, hinv,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hexp_mul : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination 2 * hdet + (2 * a * d - 2 * b * c) * hexp_mul

/-- **Fricke–Goldman Commutator-Trace Criterion for Intersecting Hyperbolic Axes**:
for hyperbolic matrices `X, Y ∈ SL(2, ℝ)` (`2 < |tr(X)|`, `2 < |tr(Y)|`), their hyperbolic axes
`pslAxis X` and `pslAxis Y` intersect transversely in `ℍ` (neither equal nor disjoint) if and only
if `tr(X Y X⁻¹ Y⁻¹) < 2`. -/
theorem not_eq_and_not_disjoint_pslAxis_iff_trace_comm_lt_two {X Y : SL(2, ℝ)}
    (hX : 2 < |(X : Matrix (Fin 2) (Fin 2) ℝ).trace|)
    (hY : 2 < |(Y : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    (pslAxis (X : PSL(2, ℝ)) ≠ pslAxis (Y : PSL(2, ℝ)) ∧
      ¬ Disjoint (pslAxis (X : PSL(2, ℝ))) (pslAxis (Y : PSL(2, ℝ)))) ↔
      ((X * Y * X⁻¹ * Y⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace < 2 := by
  obtain ⟨σ, s, hs, hX_conj⟩ := exists_eq_conj_dilation_of_two_lt_abs_trace hX
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective σ
  have hG' : (G : PSL(2, ℝ)) = σ := hG
  let Y' : SL(2, ℝ) := G⁻¹ * Y * G
  have hY'_tr : 2 < |(Y' : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    have htr : (Y' : Matrix (Fin 2) (Fin 2) ℝ).trace = (Y : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      simpa [Y'] using Matrix.SpecialLinearGroup.trace_mul_mul_inv G⁻¹ Y
    rwa [htr]
  have hker : (G⁻¹ * X * G) * (dilation s)⁻¹ ∈ Subgroup.center SL(2, ℝ) := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_inv, hG', hX_conj]
    group
  have hcomm_eq : ((X * Y * X⁻¹ * Y⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      ((dilation s * Y' * (dilation s)⁻¹ * Y'⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    have hconj : ((X * Y * X⁻¹ * Y⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
        ((G⁻¹ * (X * Y * X⁻¹ * Y⁻¹) * G : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      simpa using (Matrix.SpecialLinearGroup.trace_mul_mul_inv G⁻¹ (X * Y * X⁻¹ * Y⁻¹)).symm
    have hrearr : G⁻¹ * (X * Y * X⁻¹ * Y⁻¹) * G =
        (G⁻¹ * X * G) * Y' * (G⁻¹ * X * G)⁻¹ * Y'⁻¹ := by
      dsimp only [Y']; group
    rw [hconj, hrearr]
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hker with h1 | hneg1
    · have hXg : G⁻¹ * X * G = dilation s := mul_inv_eq_one.mp h1
      rw [hXg]
    · have hXg : G⁻¹ * X * G = -(dilation s) := by
        calc G⁻¹ * X * G = (G⁻¹ * X * G * (dilation s)⁻¹) * dilation s := by group
          _ = (-1) * dilation s := by rw [hneg1]
          _ = -(dilation s) := by simp
      have hneg_cancel : (-(dilation s)) * Y' * (-(dilation s))⁻¹ * Y'⁻¹ =
          dilation s * Y' * (dilation s)⁻¹ * Y'⁻¹ := by
        apply Subtype.ext
        have hinv_neg : (((-(dilation s))⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
            -(((dilation s)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j
          rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv,
            Matrix.SpecialLinearGroup.coe_neg]
          fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, hinv_neg,
          Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [hXg, hneg_cancel]
  have haxX : pslAxis (X : PSL(2, ℝ)) = σ • pslAxis (dilation s : PSL(2, ℝ)) := by
    rw [hX_conj, pslAxis_conj]
  have haxY : pslAxis (Y : PSL(2, ℝ)) = σ • pslAxis (Y' : PSL(2, ℝ)) := by
    have hY_eq : (Y : PSL(2, ℝ)) = σ * (Y' : PSL(2, ℝ)) * σ⁻¹ := by
      simp only [Y', QuotientGroup.mk_mul, QuotientGroup.mk_inv, hG']; group
    rw [hY_eq, pslAxis_conj]
  have hax_dil : pslAxis (dilation s : PSL(2, ℝ)) = {z : ℍ | z.re = 0} := by
    have h1 := pslAxis_conj_dilation (1 : PSL(2, ℝ)) hs
    simp only [one_mul, inv_one, mul_one] at h1
    rw [h1]; ext z; simpa using mem_range_geodesicLine_iff 1 z
  have hsmul_eq : ∀ A B : Set ℍ, σ • A = σ • B ↔ A = B := fun A B ↦
    ⟨fun h ↦ by simpa [inv_smul_smul] using congrArg (σ⁻¹ • ·) h, fun h ↦ by rw [h]⟩
  have hiff_smul : (pslAxis (X : PSL(2, ℝ)) ≠ pslAxis (Y : PSL(2, ℝ)) ∧
        ¬ Disjoint (pslAxis (X : PSL(2, ℝ))) (pslAxis (Y : PSL(2, ℝ)))) ↔
      ({z : ℍ | z.re = 0} ≠ pslAxis (Y' : PSL(2, ℝ)) ∧
        ¬ Disjoint {z : ℍ | z.re = 0} (pslAxis (Y' : PSL(2, ℝ)))) := by
    rw [haxX, haxY, hax_dil]
    simp only [ne_eq, hsmul_eq, Set.disjoint_smul_set]
  rw [hiff_smul, hcomm_eq, trace_comm_dilation]
  set b : ℝ := (Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c : ℝ := (Y' : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  have hsq_pos : 0 < (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 := by
    have hne : Real.exp (s / 2) ≠ Real.exp (-(s / 2)) := fun h ↦
      hs (by have := Real.exp_injective h; linarith)
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hlt_iff : 2 - (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 * (b * c) < 2 ↔ 0 < b * c := by
    constructor
    · intro hlt
      have hpos : 0 < (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 * (b * c) := by linarith
      exact pos_of_mul_pos_right hpos hsq_pos.le
    · intro hbc; nlinarith
  rw [hlt_iff]
  constructor
  · rintro ⟨hne, hndisj⟩
    rw [Set.not_disjoint_iff] at hndisj
    obtain ⟨z, hz_re, hz_ax⟩ := hndisj
    have hsemi := (mem_pslAxis_sl2r_iff_semicircle hY'_tr z).mp hz_ax
    simp only [Set.mem_ofPred_eq] at hz_re
    rw [hz_re] at hsemi
    have hbc_eq : b = c * z.im ^ 2 := by dsimp only [b, c]; linarith
    by_contra hle
    have hbc_le : b * c ≤ 0 := le_of_not_gt hle
    have hc0 : c = 0 := by
      by_contra hcn
      have : 0 < c ^ 2 * z.im ^ 2 := mul_pos (sq_pos_of_ne_zero hcn) (sq_pos_of_pos z.im_pos)
      have : b * c = c ^ 2 * z.im ^ 2 := by rw [hbc_eq]; ring
      linarith
    have hb0 : b = 0 := by rw [hbc_eq, hc0, zero_mul]
    apply hne
    ext w
    rw [mem_pslAxis_sl2r_iff_semicircle hY'_tr w]
    change w.re = 0 ↔ -c * (w.re ^ 2 + w.im ^ 2) +
      ((Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - (Y' : Matrix (Fin 2) (Fin 2) ℝ) 1 1) * w.re + b = 0
    rw [hb0, hc0]
    have had_ne :
        (Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - (Y' : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
      intro hsub
      have ha_eq : (Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (Y' : Matrix (Fin 2) (Fin 2) ℝ) 1 1 :=
        sub_eq_zero.mp hsub
      have hdet := Y'.det_coe
      rw [Matrix.det_fin_two] at hdet
      have hsq : (Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 = 1 := by
        change (Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Y' : Matrix (Fin 2) (Fin 2) ℝ) 1 1 - b * c = 1
          at hdet
        rw [hb0, hc0, ← ha_eq] at hdet; nlinarith
      have htr :
          (Y' : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * (Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
        simp [Matrix.trace_fin_two, ha_eq]; ring
      rw [htr, abs_mul, abs_of_pos two_pos] at hY'_tr
      have habs : |(Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0| = 1 := by
        nlinarith [sq_abs ((Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
          abs_nonneg ((Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0)]
      linarith
    simp [had_ne]
  · intro hbc
    have hc_ne : c ≠ 0 := right_ne_zero_of_mul hbc.ne'
    have hb_ne : b ≠ 0 := left_ne_zero_of_mul hbc.ne'
    have hdiv_pos : 0 < b / c := div_pos_iff.mpr (mul_pos_iff.mp hbc)
    let y : ℝ := Real.sqrt (b / c)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hdiv_pos
    let z : ℍ := ⟨⟨0, y⟩, hy_pos⟩
    have hz_re : z ∈ {w : ℍ | w.re = 0} := rfl
    have hz_ax : z ∈ pslAxis (Y' : PSL(2, ℝ)) := by
      rw [mem_pslAxis_sl2r_iff_semicircle hY'_tr z]
      have hy2 : y ^ 2 = b / c := Real.sq_sqrt hdiv_pos.le
      change -c * (0 ^ 2 + y ^ 2) + _ * 0 + b = 0
      rw [hy2, zero_pow two_ne_zero, zero_add, mul_zero, add_zero]
      field_simp [hc_ne]; ring
    let z₂ : ℍ := ⟨⟨0, 2 * y⟩, by positivity⟩
    have hz₂_re : z₂ ∈ {w : ℍ | w.re = 0} := rfl
    have hz₂_not : z₂ ∉ pslAxis (Y' : PSL(2, ℝ)) := by
      rw [mem_pslAxis_sl2r_iff_semicircle hY'_tr z₂]
      have hy2 : y ^ 2 = b / c := Real.sq_sqrt hdiv_pos.le
      change -c * (0 ^ 2 + (2 * y) ^ 2) + _ * 0 + b ≠ 0
      have hval : -c * (0 ^ 2 + (2 * y) ^ 2) +
          ((Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - (Y' : Matrix (Fin 2) (Fin 2) ℝ) 1 1) * 0 + b =
          -3 * b := by
        have hc_mul : c * (b / c) = b := mul_div_cancel₀ b hc_ne
        calc -c * (0 ^ 2 + (2 * y) ^ 2) +
              ((Y' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - (Y' : Matrix (Fin 2) (Fin 2) ℝ) 1 1) * 0 + b
            = -4 * (c * y ^ 2) + b := by ring
          _ = -4 * (c * (b / c)) + b := by rw [hy2]
          _ = -3 * b := by rw [hc_mul]; ring
      rw [hval]
      exact mul_ne_zero (by norm_num) hb_ne
    refine ⟨fun heq ↦ hz₂_not (heq ▸ hz₂_re), Set.not_disjoint_iff.mpr ⟨z, hz_re, hz_ax⟩⟩

/-- **Collar Disjointness Criterion for Hyperbolic Elements without Parabolic/Elliptic
Commutators**: if `g₁, g₂ : PSL(2, ℝ)` are hyperbolic (conjugate to positive dilations) with
distinct axes `pslAxis g₁ ≠ pslAxis g₂`, translation lengths
`pslTranslationLength g₁ ≤ 2 * Real.arsinh 1` and `pslTranslationLength g₂ ≤ 2 * Real.arsinh 1`,
and commutator `g₁ * g₂ * g₁⁻¹ * g₂⁻¹` either trivial (`= 1`) or hyperbolic, then
`Disjoint (pslAxis g₁) (pslAxis g₂)`. -/
theorem disjoint_pslAxis_of_le_two_arsinh_one {g₁ g₂ : PSL(2, ℝ)}
    (hg₁ : ∃ (σ₁ : PSL(2, ℝ)) (s₁ : ℝ), 0 < s₁ ∧ g₁ = σ₁ * ↑(dilation s₁) * σ₁⁻¹)
    (hg₂ : ∃ (σ₂ : PSL(2, ℝ)) (s₂ : ℝ), 0 < s₂ ∧ g₂ = σ₂ * ↑(dilation s₂) * σ₂⁻¹)
    (hne : pslAxis g₁ ≠ pslAxis g₂)
    (hl₁ : pslTranslationLength g₁ ≤ 2 * Real.arsinh 1)
    (hl₂ : pslTranslationLength g₂ ≤ 2 * Real.arsinh 1)
    (hcomm : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = 1 ∨
      ∃ (σ₃ : PSL(2, ℝ)) (s₃ : ℝ), 0 < s₃ ∧
        g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = σ₃ * ↑(dilation s₃) * σ₃⁻¹) :
    Disjoint (pslAxis g₁) (pslAxis g₂) := by
  by_contra hndisj
  obtain ⟨σ₁, s₁, hs₁, hg₁_eq⟩ := hg₁
  obtain ⟨σ₂, s₂, hs₂, hg₂_eq⟩ := hg₂
  have hs₁_eq : pslTranslationLength g₁ = s₁ := by
    rw [hg₁_eq, pslTranslationLength_conj, pslTranslationLength_dilation, abs_of_pos hs₁]
  have hs₂_eq : pslTranslationLength g₂ = s₂ := by
    rw [hg₂_eq, pslTranslationLength_conj, pslTranslationLength_dilation, abs_of_pos hs₂]
  have hs₁_le : s₁ ≤ 2 * Real.arsinh 1 := hs₁_eq ▸ hl₁
  have hs₂_le : s₂ ≤ 2 * Real.arsinh 1 := hs₂_eq ▸ hl₂
  obtain ⟨G₂, hG₂⟩ := QuotientGroup.mk_surjective (σ₁⁻¹ * σ₂)
  let X : SL(2, ℝ) := dilation s₁
  let Y : SL(2, ℝ) := G₂ * dilation s₂ * G₂⁻¹
  have hX_psl : (X : PSL(2, ℝ)) = σ₁⁻¹ * g₁ * σ₁ := by
    simp only [X, hg₁_eq]; group
  have hY_psl : (Y : PSL(2, ℝ)) = σ₁⁻¹ * g₂ * σ₁ := by
    have hG₂' : (G₂ : PSL(2, ℝ)) = σ₁⁻¹ * σ₂ := hG₂
    simp only [Y, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hG₂', hg₂_eq]; group
  have hX_tr : (X : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh (s₁ / 2) := by
    simp only [X, Matrix.SpecialLinearGroup.trace_dilation, Real.cosh_eq]
    ring
  have hY_tr : (Y : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh (s₂ / 2) := by
    rw [show (Y : Matrix (Fin 2) (Fin 2) ℝ).trace =
        ((dilation s₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace from
      Matrix.SpecialLinearGroup.trace_mul_mul_inv G₂ (dilation s₂)]
    simp only [Matrix.SpecialLinearGroup.trace_dilation, Real.cosh_eq]
    ring
  have hX_gt : 2 < |(X : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    have hc : 1 < Real.cosh (s₁ / 2) := Real.one_lt_cosh.mpr (half_pos hs₁).ne'
    rw [hX_tr, abs_of_pos (by positivity)]
    linarith
  have hY_gt : 2 < |(Y : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    have hc : 1 < Real.cosh (s₂ / 2) := Real.one_lt_cosh.mpr (half_pos hs₂).ne'
    rw [hY_tr, abs_of_pos (by positivity)]
    linarith
  have haxX : pslAxis (X : PSL(2, ℝ)) = σ₁⁻¹ • pslAxis g₁ := by
    rw [hX_psl]; simpa using pslAxis_conj σ₁⁻¹ g₁
  have haxY : pslAxis (Y : PSL(2, ℝ)) = σ₁⁻¹ • pslAxis g₂ := by
    rw [hY_psl]; simpa using pslAxis_conj σ₁⁻¹ g₂
  have hne' : pslAxis (X : PSL(2, ℝ)) ≠ pslAxis (Y : PSL(2, ℝ)) := by
    rw [haxX, haxY]
    intro heq
    apply hne
    simpa [inv_smul_smul] using congrArg (σ₁ • ·) heq
  have hndisj' : ¬ Disjoint (pslAxis (X : PSL(2, ℝ))) (pslAxis (Y : PSL(2, ℝ))) := by
    rw [haxX, haxY, Set.disjoint_smul_set]
    exact hndisj
  have hlt2 : ((X * Y * X⁻¹ * Y⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace < 2 :=
    (not_eq_and_not_disjoint_pslAxis_iff_trace_comm_lt_two hX_gt hY_gt).mp ⟨hne', hndisj'⟩
  let C : SL(2, ℝ) := X * Y * X⁻¹ * Y⁻¹
  have hC_psl : (C : PSL(2, ℝ)) = σ₁⁻¹ * (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * σ₁ := by
    simp only [C, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hX_psl, hY_psl]
    group
  have hC_lt : (C : Matrix (Fin 2) (Fin 2) ℝ).trace < -2 := by
    rcases hcomm with h1 | ⟨σ₃, s₃, hs₃, h3⟩
    · have hC1 : (C : PSL(2, ℝ)) = 1 := by rw [hC_psl, h1]; group
      have hker : C ∈ Subgroup.center SL(2, ℝ) := (QuotientGroup.eq_one_iff C).mp hC1
      rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hker with hC | hC
      · have htr2 : (C : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
          rw [hC]; simp
        linarith
      · have hconjY : X * Y * X⁻¹ = -Y := by
          calc X * Y * X⁻¹ = C * Y := by simp only [C]; group
            _ = (-1) * Y := by rw [hC]
            _ = -Y := by simp
        have htrY : (Y : Matrix (Fin 2) (Fin 2) ℝ).trace =
            -(Y : Matrix (Fin 2) (Fin 2) ℝ).trace := by
          calc (Y : Matrix (Fin 2) (Fin 2) ℝ).trace
              = ((X * Y * X⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace :=
                (Matrix.SpecialLinearGroup.trace_mul_mul_inv X Y).symm
            _ = ((-Y : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by rw [hconjY]
            _ = -(Y : Matrix (Fin 2) (Fin 2) ℝ).trace := by
                rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
        have htrY0 : (Y : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by linarith
        rw [htrY0, abs_zero] at hY_gt
        linarith
    · obtain ⟨G₃, hG₃⟩ := QuotientGroup.mk_surjective (σ₁⁻¹ * σ₃)
      have hG₃' : (G₃ : PSL(2, ℝ)) = σ₁⁻¹ * σ₃ := hG₃
      have hker : C⁻¹ * (G₃ * dilation s₃ * G₃⁻¹) ∈ Subgroup.center SL(2, ℝ) := by
        refine (QuotientGroup.eq_one_iff _).mp ?_
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hC_psl, QuotientGroup.mk_mul,
          QuotientGroup.mk_mul, QuotientGroup.mk_inv, h3, hG₃']
        group
      have habs_tr : |(C : Matrix (Fin 2) (Fin 2) ℝ).trace| =
          |((dilation s₃ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
        have hconj_tr : ((G₃ * dilation s₃ * G₃⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
            ((dilation s₃ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace :=
          Matrix.SpecialLinearGroup.trace_mul_mul_inv G₃ (dilation s₃)
        rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hker with
          h1 | hneg1
        · rw [inv_mul_eq_one.mp h1, hconj_tr]
        · have hC_eq : G₃ * dilation s₃ * G₃⁻¹ = -C := by simpa using congrArg (C * ·) hneg1
          have htr_neg : ((-C : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
              -(C : Matrix (Fin 2) (Fin 2) ℝ).trace := by
            rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
          rw [← abs_neg, ← htr_neg, ← hC_eq, hconj_tr]
      have hC_gt : 2 < |(C : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
        have hdil_tr : ((dilation s₃ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
            2 * Real.cosh (s₃ / 2) := by
          simp only [Matrix.SpecialLinearGroup.trace_dilation, Real.cosh_eq]; ring
        have hc : 1 < Real.cosh (s₃ / 2) := Real.one_lt_cosh.mpr (half_pos hs₃).ne'
        rw [habs_tr, hdil_tr, abs_of_pos (by positivity)]
        linarith
      rcases lt_or_ge (C : Matrix (Fin 2) (Fin 2) ℝ).trace 0 with hneg | hnonneg
      · rw [abs_of_neg hneg] at hC_gt; linarith
      · rw [abs_of_nonneg hnonneg] at hC_gt; linarith
  have htrC_eq : (C : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 - 4 * Real.sinh (s₁ / 2) ^ 2 *
        ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Y : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
    have htr := trace_comm_dilation s₁ Y
    have hsinh : Real.exp (s₁ / 2) - Real.exp (-(s₁ / 2)) = 2 * Real.sinh (s₁ / 2) := by
      rw [Real.sinh_eq]; ring
    change ((dilation s₁ * Y * (dilation s₁)⁻¹ * Y⁻¹ : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ).trace = _
    rw [htr, hsinh]; ring
  have hbc_gt : 1 < Real.sinh (s₁ / 2) ^ 2 *
      ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Y : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
    linarith
  set a : ℝ := (Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b : ℝ := (Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c : ℝ := (Y : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d : ℝ := (Y : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet : a * d - b * c = 1 := by
    have hd := Y.det_coe; rw [Matrix.det_fin_two] at hd; exact hd
  have had_sum : a + d = 2 * Real.cosh (s₂ / 2) := by
    simpa [Matrix.trace_fin_two, a, d] using hY_tr
  have had_le : a * d ≤ Real.cosh (s₂ / 2) ^ 2 := by
    have h1 : 4 * (a * d) = (a + d) ^ 2 - (a - d) ^ 2 := by ring
    rw [had_sum] at h1
    nlinarith [sq_nonneg (a - d)]
  have hbc_le : b * c ≤ Real.sinh (s₂ / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (s₂ / 2)]
  have hs₁_sinh : Real.sinh (s₁ / 2) ≤ 1 := by
    calc Real.sinh (s₁ / 2) ≤ Real.sinh (Real.arsinh 1) :=
          Real.sinh_le_sinh.mpr (by linarith)
      _ = 1 := Real.sinh_arsinh 1
  have hs₂_sinh : Real.sinh (s₂ / 2) ≤ 1 := by
    calc Real.sinh (s₂ / 2) ≤ Real.sinh (Real.arsinh 1) :=
          Real.sinh_le_sinh.mpr (by linarith)
      _ = 1 := Real.sinh_arsinh 1
  have hs₁_nonneg : 0 ≤ Real.sinh (s₁ / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hs₂_nonneg : 0 ≤ Real.sinh (s₂ / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hs₁_sq : Real.sinh (s₁ / 2) ^ 2 ≤ 1 := by nlinarith
  have hs₂_sq : Real.sinh (s₂ / 2) ^ 2 ≤ 1 := by nlinarith
  have hprod_le : Real.sinh (s₁ / 2) ^ 2 * (b * c) ≤
      Real.sinh (s₁ / 2) ^ 2 * Real.sinh (s₂ / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hbc_le (sq_nonneg _)
  have hprod_le_one : Real.sinh (s₁ / 2) ^ 2 * Real.sinh (s₂ / 2) ^ 2 ≤ 1 := by
    calc Real.sinh (s₁ / 2) ^ 2 * Real.sinh (s₂ / 2) ^ 2
        ≤ 1 * Real.sinh (s₂ / 2) ^ 2 := mul_le_mul_of_nonneg_right hs₁_sq (sq_nonneg _)
      _ = Real.sinh (s₂ / 2) ^ 2 := one_mul _
      _ ≤ 1 := hs₂_sq
  linarith

/-- **Buser's Collar Disjointness Theorem for Short Closed Geodesics** on `ModuliSpace g`:
distinct unoriented primitive closed geodesics of length `≤ 2 * Real.arsinh 1` on `X` are
pairwise disjoint under standard Lean axioms. -/
theorem short_unorientedGeodesicImage_disjoint (g : ℕ) (X : ModuliSpace g)
    (γ₁ γ₂ : UnorientedPrimitiveGeodesic X) (hne : γ₁ ≠ γ₂)
    (h₁ : unorientedPrimitiveLength γ₁ ≤ 2 * Real.arsinh 1)
    (h₂ : unorientedPrimitiveLength γ₂ ≤ 2 * Real.arsinh 1) :
    Disjoint (unorientedGeodesicImage γ₁) (unorientedGeodesicImage γ₂) := by
  induction γ₁ using Quotient.inductionOn with | h p₁ =>
  induction γ₂ using Quotient.inductionOn with | h p₂ =>
  induction p₁ using Quotient.inductionOn with | h a₁ =>
  induction p₂ using Quotient.inductionOn with | h a₂ =>
  rw [Set.disjoint_left]
  rintro q ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hq⟩
  obtain ⟨δ, hδ⟩ := Quotient.exact (s := MulAction.orbitRel (moduliGroup X) ℍ) hq
  have hδ' : δ⁻¹.1 • z₂ = z₁ := by
    change (δ⁻¹ : moduliGroup X) • z₂ = z₁
    exact inv_smul_eq_iff.mpr hδ.symm
  let b₂ : moduliGroup X := δ⁻¹ * a₂.1 * δ
  have hb₂_val : b₂.1 = δ⁻¹.1 * a₂.1.1 * (δ⁻¹.1)⁻¹ := by simp [b₂]
  have hz₁_b₂ : z₁ ∈ pslAxis b₂.1 := by
    have hax : pslAxis b₂.1 = δ⁻¹.1 • pslAxis a₂.1.1 := by
      rw [hb₂_val, pslAxis_conj]
    rw [hax]
    exact ⟨z₂, hz₂, hδ'⟩
  have hax_ne : pslAxis a₁.1.1 ≠ pslAxis b₂.1 := by
    intro hax_eq
    have him : QuotientSurface.mk (moduliGroup X) '' pslAxis a₁.1.1 =
        QuotientSurface.mk (moduliGroup X) '' pslAxis a₂.1.1 := by
      rw [hax_eq, hb₂_val, pslAxis_conj]
      ext w
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, Quotient.sound (s := MulAction.orbitRel (moduliGroup X) ℍ)
          ⟨δ, by simp [Subgroup.smul_def]⟩⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨δ⁻¹.1 • z, ⟨z, hz, rfl⟩,
          Quotient.sound (s := MulAction.orbitRel (moduliGroup X) ℍ) ⟨δ⁻¹, rfl⟩⟩
    obtain ⟨σ₁, s₁, hs₁, heq₁⟩ :=
      exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) a₁.2.1
    obtain ⟨σ₂, s₂, hs₂, heq₂⟩ :=
      exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) a₂.2.1
    obtain ⟨δ', hconj | hconj⟩ :=
      (moduliIsClosed X).conj_or_conj_inv_of_quotient_pslAxis_eq
        a₁.2.1 a₁.2.2 a₂.2.1 a₂.2.2 hs₁ hs₂ heq₁ heq₂ him
    · exact hne (congrArg (Quotient.mk (unorientedPrimitiveSetoid X))
        (Quotient.sound (s := Setoid.comap Subtype.val (conjSetoid (moduliGroup X)))
          ⟨δ', hconj⟩))
    · have hp₂_rev : Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) a₂ =
          PrimitiveGeodesic.rev
            (Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) a₁) := by
        have hinv_prim : IsPrimitiveIn a₁.1⁻¹ :=
          ⟨inv_ne_one.mpr a₁.2.1, fun d k hk heq ↦
            a₁.2.2 d⁻¹ k hk (by rw [inv_pow, ← inv_inv a₁.1, heq])⟩
        rw [PrimitiveGeodesic.rev_mk a₁ hinv_prim]
        exact Quotient.sound (s := Setoid.comap Subtype.val (conjSetoid (moduliGroup X)))
          ⟨δ'⁻¹, by rw [hconj]; group⟩
      have hp₁_rev : Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) a₁ =
          PrimitiveGeodesic.rev
            (Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) a₂) := by
        let p₁' : PrimitiveGeodesic X :=
          Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) a₁
        change p₁' = PrimitiveGeodesic.rev _
        rw [← PrimitiveGeodesic.rev_rev p₁', hp₂_rev]
      exact hne (Quotient.sound (s := unorientedPrimitiveSetoid X) (Or.inr hp₁_rev))
  have hb₂_ne : b₂ ≠ 1 := fun h1 ↦ a₂.2.1 (by
    have h0 := congrArg (fun u : moduliGroup X ↦ δ * u * δ⁻¹) h1
    simpa [b₂, mul_assoc] using h0)
  have hg₁ := exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) a₁.2.1
  have hg₂ := exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hb₂_ne
  have hl₁ : pslTranslationLength a₁.1.1 ≤ 2 * Real.arsinh 1 := h₁
  have hl₂ : pslTranslationLength b₂.1 ≤ 2 * Real.arsinh 1 := by
    rw [hb₂_val, pslTranslationLength_conj]
    exact h₂
  have hcomm : a₁.1.1 * b₂.1 * a₁.1.1⁻¹ * b₂.1⁻¹ = 1 ∨
      ∃ (σ₃ : PSL(2, ℝ)) (s₃ : ℝ), 0 < s₃ ∧
        a₁.1.1 * b₂.1 * a₁.1.1⁻¹ * b₂.1⁻¹ = σ₃ * ↑(dilation s₃) * σ₃⁻¹ := by
    let c : moduliGroup X := a₁.1 * b₂ * a₁.1⁻¹ * b₂⁻¹
    by_cases hc : c = 1
    · exact Or.inl (congrArg Subtype.val hc)
    · exact Or.inr (exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hc)
  exact Set.disjoint_left.mp
    (disjoint_pslAxis_of_le_two_arsinh_one hg₁ hg₂ hax_ne hl₁ hl₂ hcomm) hz₁ hz₁_b₂

private lemma trace_map_intCast {R : Type*} [CommRing R] (M : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom R) M : SL(2, R)) :
      Matrix (Fin 2) (Fin 2) R).trace = ((M : Matrix (Fin 2) (Fin 2) ℤ).trace : R) := by
  simp [Matrix.trace_fin_two]

private lemma not_eq_and_not_disjoint_pslAxis_sl2z_iff {X Y : SL(2, ℤ)}
    (hX : 2 < |(X : Matrix (Fin 2) (Fin 2) ℤ).trace|)
    (hY : 2 < |(Y : Matrix (Fin 2) (Fin 2) ℤ).trace|) :
    (pslAxis (sl2zToPSL2R X) ≠ pslAxis (sl2zToPSL2R Y) ∧
      ¬ Disjoint (pslAxis (sl2zToPSL2R X)) (pslAxis (sl2zToPSL2R Y))) ↔
      ((X * Y * X⁻¹ * Y⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace < 2 := by
  let XR : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) X
  let YR : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) Y
  have hXR : 2 < |(XR : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [trace_map_intCast, ← Int.cast_abs]; exact_mod_cast hX
  have hYR : 2 < |(YR : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [trace_map_intCast, ← Int.cast_abs]; exact_mod_cast hY
  have hcomm_cast : ((XR * YR * XR⁻¹ * YR⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (((X * Y * X⁻¹ * Y⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
    have hmap : XR * YR * XR⁻¹ * YR⁻¹ =
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (X * Y * X⁻¹ * Y⁻¹) := by
      simp only [XR, YR, map_mul, map_inv]
    rw [hmap, trace_map_intCast]
  rw [sl2zToPSL2R_apply, sl2zToPSL2R_apply,
    not_eq_and_not_disjoint_pslAxis_iff_trace_comm_lt_two hXR hYR, hcomm_cast]
  exact_mod_cast Iff.rfl

private def modTorusGenA : SL(2, ℤ) := ⟨!![1, 1; 1, 2], by decide⟩

private def modTorusGenB : SL(2, ℤ) := ⟨!![1, -1; -1, 2], by decide⟩

private def modTorusLiftSL2Z : Orientable 1 1 →* SL(2, ℤ) :=
  Orientable.lift ![modTorusGenA] ![modTorusGenB]
    ![(modTorusGenA⁻¹ * modTorusGenB⁻¹ * modTorusGenA * modTorusGenB)⁻¹] (by
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero]
      simp [mul_assoc])

private lemma sl2zToPSL2R_modTorusLiftSL2Z (w : Orientable 1 1) :
    sl2zToPSL2R (modTorusLiftSL2Z w) = (puncturedModularTorus.marking w).1 := by
  let f₁ : Orientable 1 1 →* PSL(2, ℝ) := sl2zToPSL2R.comp modTorusLiftSL2Z
  let f₂ : Orientable 1 1 →* PSL(2, ℝ) :=
    puncturedModularTorus.group.subtype.comp puncturedModularTorus.marking.toMonoidHom
  suffices h : f₁ = f₂ from DFunLike.congr_fun h w
  have ha : f₁ (Orientable.a 1 1 0) = f₂ (Orientable.a 1 1 0) := by
    simpa [f₁, f₂, modTorusLiftSL2Z, modTorusGenA] using puncturedModularTorus_a.symm
  have hb : f₁ (Orientable.b 1 1 0) = f₂ (Orientable.b 1 1 0) := by
    simpa [f₁, f₂, modTorusLiftSL2Z, modTorusGenB] using puncturedModularTorus_b.symm
  refine Orientable.hom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_)
  · fin_cases i; exact ha
  · fin_cases i; exact hb
  · fin_cases j
    change f₁ (Orientable.peripheral 1 1 0) = f₂ (Orientable.peripheral 1 1 0)
    have hrel := Orientable.orientableWord_a_b_peripheral 1 1
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one] at hrel
    have hp : Orientable.peripheral 1 1 0 =
        ((Orientable.a 1 1 0)⁻¹ * (Orientable.b 1 1 0)⁻¹ *
          Orientable.a 1 1 0 * Orientable.b 1 1 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right hrel
    rw [hp, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv,
      map_inv, map_mul, map_mul, map_mul, map_inv, map_inv, ha, hb]

private def toQuad {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) : R × R × R × R :=
  (M 0 0, M 0 1, M 1 0, M 1 1)

private def mulQuad {R : Type*} [CommRing R] (x y : R × R × R × R) : R × R × R × R :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private def adjQuad {R : Type*} [CommRing R] (x : R × R × R × R) : R × R × R × R :=
  (x.2.2.2, -x.2.1, -x.2.2.1, x.1)

private lemma toQuad_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    toQuad (A * B) = mulQuad (toQuad A) (toQuad B) := by
  simp [toQuad, mulQuad, Matrix.mul_apply, Fin.sum_univ_two]

private lemma toQuad_adjugate {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    toQuad (Matrix.adjugate A) = adjQuad (toQuad A) := by
  simp [toQuad, adjQuad, Matrix.adjugate_fin_two]

private def gammaPrimeMod3List : List (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :=
  [(0, 1, 2, 0), (0, 2, 1, 0), (1, 0, 0, 1), (1, 1, 1, 2),
   (1, 2, 2, 2), (2, 0, 0, 2), (2, 1, 1, 1), (2, 2, 2, 1)]

private def gammaPrimeMod4List : List (ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) :=
  [(0, 1, 3, 3), (0, 3, 1, 3), (1, 0, 0, 1), (1, 1, 1, 2),
   (1, 2, 2, 1), (1, 3, 3, 2), (2, 1, 1, 1), (2, 3, 3, 1),
   (3, 0, 2, 3), (3, 1, 3, 0), (3, 2, 0, 3), (3, 3, 1, 0)]

private lemma orientableOneOne_closure_eq_top :
    Subgroup.closure ({Orientable.a 1 1 0, Orientable.b 1 1 0,
      Orientable.peripheral 1 1 0} : Set (Orientable 1 1)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  let H := Subgroup.closure ({Orientable.a 1 1 0, Orientable.b 1 1 0,
    Orientable.peripheral 1 1 0} : Set (Orientable 1 1))
  let f : Orientable 1 1 →* H :=
    Orientable.lift ![⟨Orientable.a 1 1 0, Subgroup.subset_closure (by simp)⟩]
      ![⟨Orientable.b 1 1 0, Subgroup.subset_closure (by simp)⟩]
      ![⟨Orientable.peripheral 1 1 0, Subgroup.subset_closure (by simp)⟩] (by
        apply Subtype.ext
        have hrel := Orientable.orientableWord_a_b_peripheral 1 1
        simpa [orientableWord_def] using hrel)
  have hcomp : H.subtype.comp f = MonoidHom.id (Orientable 1 1) := by
    refine Orientable.hom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_)
    · fin_cases i; simp [f]
    · fin_cases i; simp [f]
    · fin_cases j; simp [f]
  have hu : (f u : Orientable 1 1) = u := DFunLike.congr_fun hcomp u
  exact hu ▸ (f u).2

private def gammaPrimeMod3Subgroup : Subgroup SL(2, ZMod 3) where
  carrier := {A | toQuad (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈ gammaPrimeMod3List}
  one_mem' := by
    change toQuad ((1 : SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈ gammaPrimeMod3List
    decide
  mul_mem' {A B} hA hB := by
    change toQuad (((A * B : SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3))) ∈
      gammaPrimeMod3List
    rw [Matrix.SpecialLinearGroup.coe_mul, toQuad_mul]
    have hcl : ∀ x ∈ gammaPrimeMod3List, ∀ y ∈ gammaPrimeMod3List,
        mulQuad x y ∈ gammaPrimeMod3List := by decide
    exact hcl _ hA _ hB
  inv_mem' {A} hA := by
    change toQuad (((A⁻¹ : SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3))) ∈ gammaPrimeMod3List
    rw [Matrix.SpecialLinearGroup.coe_inv, toQuad_adjugate]
    have hinv : ∀ x ∈ gammaPrimeMod3List, adjQuad x ∈ gammaPrimeMod3List := by decide
    exact hinv _ hA

private def gammaPrimeMod4Subgroup : Subgroup SL(2, ZMod 4) where
  carrier := {A | toQuad (A : Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈ gammaPrimeMod4List}
  one_mem' := by
    change toQuad ((1 : SL(2, ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈ gammaPrimeMod4List
    decide
  mul_mem' {A B} hA hB := by
    change toQuad (((A * B : SL(2, ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈
      gammaPrimeMod4List
    rw [Matrix.SpecialLinearGroup.coe_mul, toQuad_mul]
    have hcl : ∀ x ∈ gammaPrimeMod4List, ∀ y ∈ gammaPrimeMod4List,
        mulQuad x y ∈ gammaPrimeMod4List := by
      intro x hx y hy
      simp only [gammaPrimeMod4List, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    exact hcl _ hA _ hB
  inv_mem' {A} hA := by
    change toQuad (((A⁻¹ : SL(2, ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4))) ∈ gammaPrimeMod4List
    rw [Matrix.SpecialLinearGroup.coe_inv, toQuad_adjugate]
    have hinv : ∀ x ∈ gammaPrimeMod4List, adjQuad x ∈ gammaPrimeMod4List := by
      intro x hx
      simp only [gammaPrimeMod4List, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    exact hinv _ hA

private lemma modTorusLiftSL2Z_mem_mod3 (w : Orientable 1 1) :
    toQuad ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) (modTorusLiftSL2Z w) :
        SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈ gammaPrimeMod3List := by
  let ψ : Orientable 1 1 →* SL(2, ZMod 3) :=
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))).comp modTorusLiftSL2Z
  change w ∈ Subgroup.comap ψ gammaPrimeMod3Subgroup
  have hsub : Subgroup.closure ({Orientable.a 1 1 0, Orientable.b 1 1 0,
      Orientable.peripheral 1 1 0} : Set (Orientable 1 1)) ≤
      Subgroup.comap ψ gammaPrimeMod3Subgroup := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · change toQuad ((ψ (Orientable.a 1 1 0) : SL(2, ZMod 3)) :
          Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈ gammaPrimeMod3List
      simp only [ψ, MonoidHom.comp_apply, modTorusLiftSL2Z, Orientable.lift_a, Matrix.cons_val_zero]
      decide
    · change toQuad ((ψ (Orientable.b 1 1 0) : SL(2, ZMod 3)) :
          Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈ gammaPrimeMod3List
      simp only [ψ, MonoidHom.comp_apply, modTorusLiftSL2Z, Orientable.lift_b, Matrix.cons_val_zero]
      decide
    · change toQuad ((ψ (Orientable.peripheral 1 1 0) : SL(2, ZMod 3)) :
          Matrix (Fin 2) (Fin 2) (ZMod 3)) ∈ gammaPrimeMod3List
      simp only [ψ, MonoidHom.comp_apply, modTorusLiftSL2Z, Orientable.lift_peripheral,
        Matrix.cons_val_zero]
      decide
  exact hsub (orientableOneOne_closure_eq_top ▸ trivial)

private lemma modTorusLiftSL2Z_mem_mod4 (w : Orientable 1 1) :
    toQuad ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) (modTorusLiftSL2Z w) :
        SL(2, ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈ gammaPrimeMod4List := by
  let ψ : Orientable 1 1 →* SL(2, ZMod 4) :=
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4))).comp modTorusLiftSL2Z
  change w ∈ Subgroup.comap ψ gammaPrimeMod4Subgroup
  have hsub : Subgroup.closure ({Orientable.a 1 1 0, Orientable.b 1 1 0,
      Orientable.peripheral 1 1 0} : Set (Orientable 1 1)) ≤
      Subgroup.comap ψ gammaPrimeMod4Subgroup := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · change toQuad ((ψ (Orientable.a 1 1 0) : SL(2, ZMod 4)) :
          Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈ gammaPrimeMod4List
      simp only [ψ, MonoidHom.comp_apply, modTorusLiftSL2Z, Orientable.lift_a, Matrix.cons_val_zero]
      decide
    · change toQuad ((ψ (Orientable.b 1 1 0) : SL(2, ZMod 4)) :
          Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈ gammaPrimeMod4List
      simp only [ψ, MonoidHom.comp_apply, modTorusLiftSL2Z, Orientable.lift_b, Matrix.cons_val_zero]
      decide
    · change toQuad ((ψ (Orientable.peripheral 1 1 0) : SL(2, ZMod 4)) :
          Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈ gammaPrimeMod4List
      simp only [ψ, MonoidHom.comp_apply, modTorusLiftSL2Z, Orientable.lift_peripheral,
        Matrix.cons_val_zero]
      decide
  exact hsub (orientableOneOne_closure_eq_top ▸ trivial)

private lemma trace_comm_eq_fricke_sl2z (X Y : SL(2, ℤ)) :
    ((X * Y * X⁻¹ * Y⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (X : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 + (Y : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 +
        ((X * Y : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 -
        (X : Matrix (Fin 2) (Fin 2) ℤ).trace * (Y : Matrix (Fin 2) (Fin 2) ℤ).trace *
          ((X * Y : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace - 2 := by
  have hXdet : (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (X : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (X : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    have hd := X.det_coe; rw [Matrix.det_fin_two] at hd; exact hd
  have hYdet : (Y : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (Y : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (Y : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (Y : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    have hd := Y.det_coe; rw [Matrix.det_fin_two] at hd; exact hd
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set x00 := (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set x01 := (X : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set x10 := (X : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set x11 := (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  set y00 := (Y : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set y01 := (Y : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set y10 := (Y : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set y11 := (Y : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  linear_combination
    (y00 ^ 2 + y11 ^ 2 + 2 * y01 * y10 + 4 * (y00 * y11 - y01 * y10) - 4) * hXdet +
    (x00 ^ 2 + x11 ^ 2 + 2 * x01 * x10 - 2 * (x00 * x11 - x01 * x10) + 2) * hYdet

private lemma isEssential_orientableOneOne {x : Orientable 1 1}
    (va vb : Multiplicative ℤ)
    (hne : Orientable.lift ![va] ![vb] ![1] (by
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero,
        List.ofFn_succ, List.ofFn_zero]; simp [mul_comm]) x ≠ 1) :
    IsEssentialElement x := by
  let ab := Orientable.lift ![va] ![vb] ![1] (by
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero,
      List.ofFn_succ, List.ofFn_zero]; simp [mul_comm])
  refine ⟨fun h1 ↦ hne (by rw [h1, map_one]), fun ⟨i, k, h, hh⟩ ↦ ?_⟩
  fin_cases i
  exact hne (by simpa [ab] using congrArg ab hh)

private lemma puncturedModularTorus_two_mul_cosh {x : Orientable 1 1}
    (hx : IsEssentialElement x) (M : SL(2, ℤ))
    (hM : 2 < |(M : Matrix (Fin 2) (Fin 2) ℤ).trace|)
    (heq : (puncturedModularTorus.marking x).1 = sl2zToPSL2R M) :
    2 * Real.cosh (curveLength (Quotient.mk (borderedTeichmullerSetoid 1 1 ![0])
      puncturedModularTorus) (Quotient.mk (unorientedConjSetoid 1 1) ⟨x, hx⟩) / 2) =
      ((|(M : Matrix (Fin 2) (Fin 2) ℤ).trace| : ℤ) : ℝ) := by
  change 2 * Real.cosh (pslTranslationLength (puncturedModularTorus.marking x).1 / 2) = _
  rw [heq]
  exact (two_mul_cosh_pslTranslationLength_sl2z hM).2

/-- On the punctured modular torus `Y : BorderedTeichmullerSpace 1 1 ![0]`, the handle generator
`a` realizes a simple, non-filling essential closed geodesic `η` with
`2 * cosh (curveLength Y η / 2) = 3` and `2 * curveLength Y η < borderedArea 1 1 = 2π`, showing
that `IsFillingCurve` cannot be dropped from `casson_bleiler_filling_curve_cutting`. -/
theorem puncturedModularTorus_generator_length_lt_area :
    ∃ (Y : BorderedTeichmullerSpace 1 1 ![0]) (η : EssentialCurve 1 1),
      IsSimpleEssentialCurve 1 1 η ∧ ¬ IsFillingCurve 1 1 η ∧
      2 * Real.cosh (curveLength Y η / 2) = 3 ∧ 2 * curveLength Y η < borderedArea 1 1 ∧
      ¬ (totalBoundaryLength (![0] : Fin 1 → ℝ) ≤ 2 * curveLength Y η ∧
        borderedArea 1 1 ≤ 2 * curveLength Y η) := by
  have ha_ess : IsEssentialElement (Orientable.a 1 1 0) :=
    isEssential_orientableOneOne (Multiplicative.ofAdd 1) 1 (by simp)
  let Y : BorderedTeichmullerSpace 1 1 ![0] :=
    Quotient.mk (borderedTeichmullerSetoid 1 1 ![0]) puncturedModularTorus
  let η : EssentialCurve 1 1 :=
    Quotient.mk (unorientedConjSetoid 1 1) ⟨Orientable.a 1 1 0, ha_ess⟩
  have hsimple : IsSimpleEssentialCurve 1 1 η := by
    refine ⟨![0], puncturedModularTorus, fun δ ↦ ?_⟩
    obtain ⟨w, hw⟩ := puncturedModularTorus.marking.surjective δ
    set D : SL(2, ℤ) := modTorusLiftSL2Z w
    have hδ : δ.1 = sl2zToPSL2R D := by
      rw [← hw]; exact (sl2zToPSL2R_modTorusLiftSL2Z w).symm
    have ha_eq : (puncturedModularTorus.marking (Orientable.a 1 1 0)).1 =
        sl2zToPSL2R modTorusGenA := puncturedModularTorus_a
    have hax_eq : δ.1 • pslAxis (puncturedModularTorus.marking (Orientable.a 1 1 0)).1 =
        pslAxis (sl2zToPSL2R (D * modTorusGenA * D⁻¹)) := by
      rw [hδ, ha_eq, ← pslAxis_conj, ← map_inv, ← map_mul, ← map_mul]
    rw [hax_eq, ha_eq]
    by_contra hnot
    rw [not_or] at hnot
    have htrA : (modTorusGenA : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by decide
    have htrY : ((D * modTorusGenA * D⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by
      have hconj := Matrix.SpecialLinearGroup.trace_mul_mul_inv D modTorusGenA
      simpa [htrA] using hconj
    have hA_gt : 2 < |(modTorusGenA : Matrix (Fin 2) (Fin 2) ℤ).trace| := by rw [htrA]; norm_num
    have hY_gt : 2 < |((D * modTorusGenA * D⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
      rw [htrY]; norm_num
    have hcomm_lt :
        ((modTorusGenA * (D * modTorusGenA * D⁻¹) * modTorusGenA⁻¹ *
          (D * modTorusGenA * D⁻¹)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace < 2 := by
      refine (not_eq_and_not_disjoint_pslAxis_sl2z_iff hA_gt hY_gt).mp ⟨?_, ?_⟩
      · exact fun h ↦ hnot.1 h.symm
      · exact fun h ↦ hnot.2 h.symm
    have hfricke := trace_comm_eq_fricke_sl2z modTorusGenA (D * modTorusGenA * D⁻¹)
    rw [htrA, htrY] at hfricke
    set t : ℤ := ((modTorusGenA * (D * modTorusGenA * D⁻¹) : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ).trace
    have ht_quad : t ^ 2 - 9 * t + 14 < 0 := by linarith
    have ht_cases : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by
      rcases lt_or_ge t 3 with h1 | h1
      · nlinarith [ht_quad]
      · rcases lt_or_ge 6 t with h2 | h2
        · nlinarith [ht_quad]
        · omega
    have hmod3 : ((t : ZMod 3)) ≠ 0 := by
      have hD3 := modTorusLiftSL2Z_mem_mod3 w
      have hcheck3 : ∀ x ∈ gammaPrimeMod3List,
          let p := mulQuad (1, 1, 1, 2) (mulQuad (mulQuad x (1, 1, 1, 2)) (adjQuad x))
          p.1 + p.2.2.2 ≠ (0 : ZMod 3) := by
        intro x hx
        simp only [gammaPrimeMod3List, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hcast3 : (t : ZMod 3) =
          let q := toQuad ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) D :
            SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3))
          let p := mulQuad (1, 1, 1, 2) (mulQuad (mulQuad q (1, 1, 1, 2)) (adjQuad q))
          p.1 + p.2.2.2 := by
        have hmap : ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))
            (modTorusGenA * (D * modTorusGenA * D⁻¹)) : SL(2, ZMod 3)) :
            Matrix (Fin 2) (Fin 2) (ZMod 3)).trace = (t : ZMod 3) :=
          trace_map_intCast _
        have hA3 : toQuad ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) modTorusGenA :
            SL(2, ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = (1, 1, 1, 2) := by decide
        rw [← hmap, map_mul, map_mul, map_mul, map_inv]
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
        have htr_q : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 3),
            M.trace = (toQuad M).1 + (toQuad M).2.2.2 := fun M ↦ by
          simp [toQuad, Matrix.trace_fin_two]
        rw [htr_q, toQuad_mul, toQuad_mul, toQuad_mul, toQuad_adjugate, hA3]
      rw [hcast3]
      exact hcheck3 _ hD3
    have hmod4 : ((t : ZMod 4)) = 3 := by
      have hD4 := modTorusLiftSL2Z_mem_mod4 w
      have hcheck4 : ∀ x ∈ gammaPrimeMod4List,
          let p := mulQuad (1, 1, 1, 2) (mulQuad (mulQuad x (1, 1, 1, 2)) (adjQuad x))
          p.1 + p.2.2.2 = (3 : ZMod 4) := by
        intro x hx
        simp only [gammaPrimeMod4List, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      have hcast4 : (t : ZMod 4) =
          let q := toQuad ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) D :
            SL(2, ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4))
          let p := mulQuad (1, 1, 1, 2) (mulQuad (mulQuad q (1, 1, 1, 2)) (adjQuad q))
          p.1 + p.2.2.2 := by
        have hmap : ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4))
            (modTorusGenA * (D * modTorusGenA * D⁻¹)) : SL(2, ZMod 4)) :
            Matrix (Fin 2) (Fin 2) (ZMod 4)).trace = (t : ZMod 4) :=
          trace_map_intCast _
        have hA4 : toQuad ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) modTorusGenA :
            SL(2, ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4)) = (1, 1, 1, 2) := by decide
        rw [← hmap, map_mul, map_mul, map_mul, map_inv]
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
        have htr_q : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 4),
            M.trace = (toQuad M).1 + (toQuad M).2.2.2 := fun M ↦ by
          simp [toQuad, Matrix.trace_fin_two]
        rw [htr_q, toQuad_mul, toQuad_mul, toQuad_mul, toQuad_adjugate, hA4]
      rw [hcast4]
      exact hcheck4 _ hD4
    rcases ht_cases with ht | ht | ht | ht
    · rw [ht] at hmod3; exact hmod3 (by decide)
    · rw [ht] at hmod4; exact absurd hmod4 (by decide)
    · rw [ht] at hmod4; exact absurd hmod4 (by decide)
    · rw [ht] at hmod4; exact absurd hmod4 (by decide)
  have hnot_fill : ¬ IsFillingCurve 1 1 η := by
    intro hfill
    rcases hsimple with ⟨L₀, S₀, hdisj⟩
    exact hfill L₀ S₀ η ⟨L₀, S₀, hdisj⟩ hdisj
  have hcosh3 : 2 * Real.cosh (curveLength Y η / 2) = 3 := by
    have h := puncturedModularTorus_two_mul_cosh ha_ess modTorusGenA (by decide)
      puncturedModularTorus_a
    simpa [Y, η, show |(modTorusGenA : Matrix (Fin 2) (Fin 2) ℤ).trace| = 3 by decide] using h
  have hcosh1 : (3 / 2 : ℝ) < Real.cosh 1 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hlo := Real.exp_one_gt_d9; have hhi := Real.exp_one_lt_d9
    have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith)
    linarith
  have hhalf : curveLength Y η / 2 < 1 := by
    by_contra hge
    have hmono : Real.cosh 1 ≤ Real.cosh (curveLength Y η / 2) :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg zero_le_one, abs_of_nonneg (by linarith [curveLength_pos Y η])]; linarith)
    linarith
  have harea : borderedArea 1 1 = 2 * Real.pi := by
    change 2 * Real.pi * (2 * ((1 : ℕ) : ℝ) - 2 + ((1 : ℕ) : ℝ)) = _; norm_num
  exact ⟨Y, η, hsimple, hnot_fill, hcosh3, by linarith [Real.two_le_pi],
    fun h ↦ by linarith [h.2, Real.two_le_pi]⟩

/-- On the punctured modular torus `S = puncturedModularTorus`
(`Y ∈ BorderedTeichmullerSpace 1 1 ![0]`), the filling word `w = a² b a⁻¹ b` represents an
essential closed geodesic `η` satisfying `2 * cosh (curveLength Y η / 2) = 18`,
`totalBoundaryLength ![0] ≤ 2 * curveLength Y η`, and `borderedArea 1 1 ≤ 2 * curveLength Y η`,
together with explicit transverse self-intersection on `S` and transverse intersections on `S` with
the axes of `a`, `b`, and the homology-parallel simple curve `a b²`. -/
theorem puncturedModularTorus_fillingWord_length_ge_area :
    ∃ (S : MarkedBorderedSurface 1 1 ![0])
      (x : {z : Orientable 1 1 // IsEssentialElement z}),
      let Y : BorderedTeichmullerSpace 1 1 ![0] :=
        Quotient.mk (borderedTeichmullerSetoid 1 1 ![0]) S
      let η : EssentialCurve 1 1 := Quotient.mk (unorientedConjSetoid 1 1) x
      2 * Real.cosh (curveLength Y η / 2) = 18 ∧
      totalBoundaryLength (![0] : Fin 1 → ℝ) ≤ 2 * curveLength Y η ∧
      borderedArea 1 1 ≤ 2 * curveLength Y η ∧
      (∃ δ : S.group,
        δ.1 • pslAxis (S.marking x.1).1 ≠ pslAxis (S.marking x.1).1 ∧
        ¬ Disjoint (δ.1 • pslAxis (S.marking x.1).1) (pslAxis (S.marking x.1).1)) ∧
      (∀ y ∈ ({Orientable.a 1 1 0, Orientable.b 1 1 0,
          Orientable.a 1 1 0 * Orientable.b 1 1 0 ^ 2} : Set (Orientable 1 1)),
        ∃ δ : S.group,
          δ.1 • pslAxis (S.marking x.1).1 ≠ pslAxis (S.marking y).1 ∧
          ¬ Disjoint (δ.1 • pslAxis (S.marking x.1).1) (pslAxis (S.marking y).1)) := by
  let a := Orientable.a 1 1 0
  let b := Orientable.b 1 1 0
  let w : Orientable 1 1 := a * a * b * a⁻¹ * b
  let M₁ : SL(2, ℤ) := ⟨!![-11, 16; -20, 29], by decide⟩
  have hprod : modTorusGenA * modTorusGenA * modTorusGenB * modTorusGenA⁻¹ * modTorusGenB = M₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hw_ess : IsEssentialElement w :=
    isEssential_orientableOneOne (Multiplicative.ofAdd 1) 1 (by
      have heq : Orientable.lift ![Multiplicative.ofAdd 1] ![1] ![1] (by
          rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero,
            List.ofFn_succ, List.ofFn_zero]; simp [mul_comm]) w =
          Multiplicative.ofAdd (1 : ℤ) := by
        simp [w, a, b, ← ofAdd_neg, ← ofAdd_add]
      rw [heq]; decide)
  let Y : BorderedTeichmullerSpace 1 1 ![0] :=
    Quotient.mk (borderedTeichmullerSetoid 1 1 ![0]) puncturedModularTorus
  let η : EssentialCurve 1 1 := Quotient.mk (unorientedConjSetoid 1 1) ⟨w, hw_ess⟩
  have hmw : (puncturedModularTorus.marking w).1 = sl2zToPSL2R M₁ := by
    rw [← hprod]
    simp only [w, a, b, map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv]
    rw [puncturedModularTorus_a, puncturedModularTorus_b]
    rfl
  have hcosh18 : 2 * Real.cosh (curveLength Y η / 2) = 18 := by
    have h := puncturedModularTorus_two_mul_cosh hw_ess M₁ (by decide) hmw
    simpa [Y, η, show |(M₁ : Matrix (Fin 2) (Fin 2) ℤ).trace| = 18 by decide] using h
  have hcosh2 : Real.cosh 2 < 9 := by
    rw [Real.cosh_eq, Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hhi := Real.exp_one_lt_d9; have hlo := Real.exp_one_gt_d9
    have hinv : (Real.exp 1 * Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    nlinarith
  have hhalf : 2 < curveLength Y η / 2 := by
    by_contra hle
    have hmono : Real.cosh (curveLength Y η / 2) ≤ Real.cosh 2 :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (by linarith [curveLength_pos Y η])]; linarith)
    linarith
  have harea : borderedArea 1 1 = 2 * Real.pi := by
    change 2 * Real.pi * (2 * ((1 : ℕ) : ℝ) - 2 + ((1 : ℕ) : ℝ)) = _; norm_num
  have hbd : totalBoundaryLength (![0] : Fin 1 → ℝ) = 0 := by
    change ∑ j : Fin 1, (![0] : Fin 1 → ℝ) j = 0; simp
  have hcross_of_mat : ∀ (y : Orientable 1 1) (My D : SL(2, ℤ)) (d : Orientable 1 1),
      (puncturedModularTorus.marking y).1 = sl2zToPSL2R My →
      (puncturedModularTorus.marking d).1 = sl2zToPSL2R D →
      2 < |(My : Matrix (Fin 2) (Fin 2) ℤ).trace| →
      ((D * M₁ * D⁻¹ * My * (D * M₁ * D⁻¹)⁻¹ * My⁻¹ : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ).trace < 2 →
      ∃ δ : puncturedModularTorus.group,
        δ.1 • pslAxis (puncturedModularTorus.marking w).1 ≠
          pslAxis (puncturedModularTorus.marking y).1 ∧
        ¬ Disjoint (δ.1 • pslAxis (puncturedModularTorus.marking w).1)
          (pslAxis (puncturedModularTorus.marking y).1) := by
    intro y My D d hmy hmd hMy_gt hlt
    refine ⟨puncturedModularTorus.marking d, ?_⟩
    rw [hmd, hmw, hmy, ← pslAxis_conj]
    have hconj_eq : sl2zToPSL2R D * sl2zToPSL2R M₁ * (sl2zToPSL2R D)⁻¹ =
        sl2zToPSL2R (D * M₁ * D⁻¹) := by simp [map_mul, map_inv]
    rw [hconj_eq]
    have hDM_gt : 2 < |((D * M₁ * D⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
      have hc := Matrix.SpecialLinearGroup.trace_mul_mul_inv D M₁
      rw [hc]; decide
    exact (not_eq_and_not_disjoint_pslAxis_sl2z_iff hDM_gt hMy_gt).mpr hlt
  have hself : ∃ δ : puncturedModularTorus.group,
      δ.1 • pslAxis (puncturedModularTorus.marking w).1 ≠
        pslAxis (puncturedModularTorus.marking w).1 ∧
      ¬ Disjoint (δ.1 • pslAxis (puncturedModularTorus.marking w).1)
        (pslAxis (puncturedModularTorus.marking w).1) :=
    hcross_of_mat w M₁ modTorusGenB b hmw puncturedModularTorus_b (by decide) (by decide)
  have hcross_three : ∀ y ∈ ({a, b, a * b ^ 2} : Set (Orientable 1 1)),
      ∃ δ : puncturedModularTorus.group,
        δ.1 • pslAxis (puncturedModularTorus.marking w).1 ≠
          pslAxis (puncturedModularTorus.marking y).1 ∧
        ¬ Disjoint (δ.1 • pslAxis (puncturedModularTorus.marking w).1)
          (pslAxis (puncturedModularTorus.marking y).1) := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact hcross_of_mat a modTorusGenA 1 1 puncturedModularTorus_a
        (by simp [map_one]) (by decide) (by decide)
    · exact hcross_of_mat b modTorusGenB modTorusGenA⁻¹ a⁻¹ puncturedModularTorus_b
        (by rw [← sl2zToPSL2R_modTorusLiftSL2Z]; simp [modTorusLiftSL2Z, a]) (by decide) (by decide)
    · have hmb2 : (puncturedModularTorus.marking (a * b ^ 2)).1 =
          sl2zToPSL2R (modTorusGenA * modTorusGenB ^ 2) := by
        rw [← sl2zToPSL2R_modTorusLiftSL2Z]; simp [modTorusLiftSL2Z, a, b]
      exact hcross_of_mat (a * b ^ 2) (modTorusGenA * modTorusGenB ^ 2) modTorusGenB b
        hmb2 puncturedModularTorus_b (by decide) (by decide)
  exact ⟨puncturedModularTorus, ⟨w, hw_ess⟩, hcosh18, by linarith [curveLength_pos Y η],
    by linarith [Real.pi_lt_d2], hself, hcross_three⟩

example : (∃ (Y : BorderedTeichmullerSpace 1 1 ![0]) (η : EssentialCurve 1 1),
      IsSimpleEssentialCurve 1 1 η ∧ ¬ IsFillingCurve 1 1 η ∧
      2 * curveLength Y η < borderedArea 1 1) ∧
    (∃ (Y : BorderedTeichmullerSpace 1 1 ![0]) (η : EssentialCurve 1 1),
      totalBoundaryLength (![0] : Fin 1 → ℝ) ≤ 2 * curveLength Y η ∧
      borderedArea 1 1 ≤ 2 * curveLength Y η) := by
  obtain ⟨Y₁, η₁, hsimp, hnfill, -, hlt, -⟩ := puncturedModularTorus_generator_length_lt_area
  obtain ⟨S₂, x₂, -, hbd, hge, -, -⟩ := puncturedModularTorus_fillingWord_length_ge_area
  exact ⟨⟨Y₁, η₁, hsimp, hnfill, hlt⟩, ⟨Quotient.mk _ S₂, Quotient.mk _ x₂, hbd, hge⟩⟩

end PaperLib.WeilPetersson
