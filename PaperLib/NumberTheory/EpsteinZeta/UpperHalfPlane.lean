module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Modular

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Real-Analytic 2D Epstein Zeta Function and Modular Symmetry

This module develops the real-analytic two-dimensional Epstein zeta function on the upper half
plane `ℍ`:
$$\zeta(s, z) = \sum_{(m, n) \in \mathbb{Z}^2 \setminus \{(0, 0)\}}
\frac{(\mathrm{Im} z)^s}{|m z + n|^{2s}}$$
for real exponents `1 < s`. We establish absolute convergence, positivity, continuity, invariance
under `SL(2, ℤ)` and the reflection `UpperHalfPlane.J` ($z \mapsto -\overline{z}$), reduction to
the reflection fundamental domain `UpperHalfPlane.halfFundDom`, and differentiability on the upper
half plane with vanishing boundary partial derivatives at `i` and `(1 + i√3)/2`.

## Main declarations

* `UpperHalfPlane.epsteinZeta`, `UpperHalfPlane.epsteinZeta_def`,
  `UpperHalfPlane.summable_epsteinZeta`, `UpperHalfPlane.epsteinZeta_pos`,
  `UpperHalfPlane.epsteinZeta_nonneg`, `UpperHalfPlane.epsteinZeta_eq_tsum_prod`,
  `UpperHalfPlane.epsteinZeta_eq_tsum_inv_norm_rpow`,
  `UpperHalfPlane.continuous_epsteinZeta`: definition, summability, positivity, and continuity of
  $\zeta(s, z)$ for `1 < s`.
* `UpperHalfPlane.epsteinZeta_sl2z_smul`, `UpperHalfPlane.epsteinZeta_S_smul`,
  `UpperHalfPlane.epsteinZeta_T_smul`, `UpperHalfPlane.epsteinZeta_T_zpow_smul`,
  `UpperHalfPlane.epsteinZeta_J_smul`, `UpperHalfPlane.epsteinZeta_I_mul_inv`,
  `UpperHalfPlane.epsteinZeta_half_add_I_inv`,
  `UpperHalfPlane.epsteinZeta_on_unit_circle`: invariance under `SL(2, ℤ)` and `J`, together with
  axis and unit-circle boundary identities.
* `UpperHalfPlane.halfFundDom`, `UpperHalfPlane.halfFundDom_def`,
  `UpperHalfPlane.mem_halfFundDom_iff`, `UpperHalfPlane.halfFundDom_subset_fd`,
  `UpperHalfPlane.isClosed_halfFundDom`, `UpperHalfPlane.isCompact_halfFundDom_inter_im_le`,
  `UpperHalfPlane.three_div_four_le_im_sq_of_mem_halfFundDom`,
  `UpperHalfPlane.sqrt_three_div_two_le_im_of_mem_halfFundDom`,
  `UpperHalfPlane.exists_smul_or_J_mem_halfFundDom`,
  `UpperHalfPlane.exists_mem_halfFundDom_eq_of_sl2z_J_invariant`: closed fundamental domain of
  `⟨SL(2, ℤ), J⟩` and domain reduction.
* `UpperHalfPlane.differentiableAt_epsteinZeta_ofComplex`,
  `UpperHalfPlane.deriv_re_epsteinZeta_zero`, `UpperHalfPlane.deriv_re_epsteinZeta_half`,
  `UpperHalfPlane.deriv_im_epsteinZeta_I`, `UpperHalfPlane.deriv_im_epsteinZeta_half_half`,
  `UpperHalfPlane.deriv_im_epsteinZeta_rhoPrime`: total differentiability on `ℍ` and boundary
  critical-point identities.
-/

public section

noncomputable section

open Complex Filter Real Set Topology
open scoped BigOperators MatrixGroups Modular UpperHalfPlane

namespace UpperHalfPlane

/-! ### Definition, Summability, Positivity, and Continuity -/

private lemma normSq_linear_pos (z : ℍ) {p : ℤ × ℤ} (hp : p ≠ 0) :
    0 < Complex.normSq ((p.1 : ℂ) * z + p.2) := by
  refine Complex.normSq_pos.mpr fun h ↦ hp ?_
  have him : ((p.1 : ℂ) * z + p.2).im = 0 := by rw [h, Complex.zero_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    UpperHalfPlane.coe_im, zero_mul, add_zero] at him
  have hp1 : p.1 = 0 := by
    rcases mul_eq_zero.mp him with h1 | h2
    · exact_mod_cast h1
    · exact absurd h2 z.im_ne_zero
  have hre : ((p.1 : ℂ) * z + p.2).re = 0 := by rw [h, Complex.zero_re]
  simp only [hp1, Int.cast_zero, zero_mul, zero_add, Complex.intCast_re] at hre
  have hp2 : p.2 = 0 := by exact_mod_cast hre
  exact Prod.ext hp1 hp2

private lemma normSq_linear_eq_add_sq (z : ℍ) (m n : ℤ) :
    Complex.normSq ((m : ℂ) * z + n) = (m * z.re + n) ^ 2 + (m * z.im) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im]
  ring

/-- Real-analytic two-dimensional Epstein zeta function on the upper half plane `ℍ`:
$$\zeta(s, z) = \sum_{(m, n) \in \mathbb{Z}^2 \setminus \{(0, 0)\}}
\frac{(\mathrm{Im} z)^s}{|m z + n|^{2s}}.$$ -/
def epsteinZeta (s : ℝ) (z : ℍ) : ℝ :=
  ∑' p : {p : ℤ × ℤ // p ≠ 0},
    z.im ^ s * Complex.normSq ((p.1.1 : ℂ) * z + p.1.2) ^ (-s)

/-- Unfolding identity for `UpperHalfPlane.epsteinZeta`. -/
theorem epsteinZeta_def (s : ℝ) (z : ℍ) :
    epsteinZeta s z =
      ∑' p : {p : ℤ × ℤ // p ≠ 0},
        z.im ^ s * Complex.normSq ((p.1.1 : ℂ) * z + p.1.2) ^ (-s) := by
  rfl

private lemma normSq_rpow_eq_norm_rpow (z : ℍ) (s : ℝ) (m n : ℤ) :
    Complex.normSq ((m : ℂ) * z + n) ^ (-s) = ‖(m : ℂ) * z + n‖ ^ (-2 * s) := by
  rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast ‖(m : ℂ) * z + n‖ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

/-- Summability of the full `ℤ × ℤ` Epstein zeta summands for `1 < s`. -/
private lemma summable_epsteinZeta_prod {s : ℝ} (hs : 1 < s) (z : ℍ) :
    Summable fun p : ℤ × ℤ ↦
      if p = 0 then (0 : ℝ) else z.im ^ s * Complex.normSq ((p.1 : ℂ) * z + p.2) ^ (-s) := by
  have hs0 : 0 ≤ 2 * s := by linarith
  have hs2 : 2 < 2 * s := by linarith
  have hnorm : Summable fun x : Fin 2 → ℤ ↦
      (EisensteinSeries.r z) ^ (-2 * s) * ‖x‖ ^ (-2 * s) := by
    simpa only [neg_mul] using (EisensteinSeries.summable_one_div_norm_rpow hs2).mul_left _
  have hfin2 : Summable fun x : Fin 2 → ℤ ↦ ‖(x 0 : ℂ) * z + x 1‖ ^ (-2 * s) := by
    refine hnorm.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun x ↦ ?_)
    simpa only [neg_mul] using EisensteinSeries.summand_bound z hs0 x
  have hprod : Summable fun p : ℤ × ℤ ↦
      z.im ^ s * Complex.normSq ((p.1 : ℂ) * z + p.2) ^ (-s) := by
    have h1 : Summable fun p : ℤ × ℤ ↦ ‖(p.1 : ℂ) * z + p.2‖ ^ (-2 * s) :=
      hfin2.comp_injective (i := fun p : ℤ × ℤ ↦ ![p.1, p.2]) fun p q hpq ↦
        Prod.ext (congrFun hpq 0) (congrFun hpq 1)
    refine (h1.mul_left (z.im ^ s)).congr fun p ↦ ?_
    rw [normSq_rpow_eq_norm_rpow]
  refine hprod.of_nonneg_of_le (fun p ↦ by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg z.im_pos.le _)
        (Real.rpow_nonneg (Complex.normSq_nonneg _) _))
    (fun p ↦ by
      split_ifs
      · exact mul_nonneg (Real.rpow_nonneg z.im_pos.le _)
          (Real.rpow_nonneg (Complex.normSq_nonneg _) _)
      · exact le_rfl)

/-- Summability of the defining series of `UpperHalfPlane.epsteinZeta s z` for `1 < s`. -/
theorem summable_epsteinZeta {s : ℝ} (hs : 1 < s) (z : ℍ) :
    Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      z.im ^ s * Complex.normSq ((p.1.1 : ℂ) * z + p.1.2) ^ (-s) :=
  ((summable_epsteinZeta_prod hs z).subtype (fun p : ℤ × ℤ ↦ p ≠ 0)).congr fun p ↦ by
    simp [p.2]

/-- Expression of `UpperHalfPlane.epsteinZeta` as a sum over all `p : ℤ × ℤ` (vanishing at `0`). -/
theorem epsteinZeta_eq_tsum_prod (s : ℝ) (z : ℍ) :
    epsteinZeta s z =
      ∑' p : ℤ × ℤ,
        if p = 0 then (0 : ℝ) else z.im ^ s * Complex.normSq ((p.1 : ℂ) * z + p.2) ^ (-s) := by
  rw [epsteinZeta_def]
  have h := tsum_subtype_eq_of_support_subset (f := fun p : ℤ × ℤ ↦
    if p = 0 then (0 : ℝ) else z.im ^ s * Complex.normSq ((p.1 : ℂ) * z + p.2) ^ (-s))
    (s := {p : ℤ × ℤ | p ≠ 0})
    (fun p hp ↦ by simpa [Function.mem_support] using fun h0 ↦ hp (by simp [h0]))
  rw [← h]
  refine tsum_congr fun p ↦ ?_
  simp [p.2]

/-- Lattice-vector norm form: `ζ(s, z) = ∑' p ≠ 0, ((z.im)⁻¹/² * |p.1 * z + p.2|)^(-2*s)`. -/
theorem epsteinZeta_eq_tsum_inv_norm_rpow (s : ℝ) (z : ℍ) :
    epsteinZeta s z =
      ∑' p : {p : ℤ × ℤ // p ≠ 0},
        ((Real.sqrt z.im)⁻¹ * ‖(p.1.1 : ℂ) * z + p.1.2‖) ^ (-2 * s) := by
  rw [epsteinZeta_def]
  refine tsum_congr fun p ↦ ?_
  rw [Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _),
    Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul z.im_pos.le,
    ← Real.rpow_neg z.im_pos.le, normSq_rpow_eq_norm_rpow,
    show -(1 / 2 * (-2 * s)) = s by ring]

/-- Strict positivity `0 < epsteinZeta s z` for `1 < s`. -/
theorem epsteinZeta_pos {s : ℝ} (hs : 1 < s) (z : ℍ) : 0 < epsteinZeta s z := by
  rw [epsteinZeta_def]
  have hp0 : ((0 : ℤ), (1 : ℤ)) ≠ (0, 0) := by decide
  have hterm : 0 < z.im ^ s * Complex.normSq ((((0 : ℤ) : ℂ) * z + (1 : ℤ))) ^ (-s) := by
    have hz : 0 < z.im ^ s := Real.rpow_pos_of_pos z.im_pos s
    have hns : 0 < Complex.normSq (((0 : ℤ) : ℂ) * z + (1 : ℤ)) :=
      normSq_linear_pos z hp0
    exact mul_pos hz (Real.rpow_pos_of_pos hns (-s))
  exact hterm.trans_le ((summable_epsteinZeta hs z).le_tsum ⟨(0, 1), hp0⟩
    fun _ _ ↦ mul_nonneg (Real.rpow_nonneg z.im_pos.le _)
      (Real.rpow_nonneg (Complex.normSq_nonneg _) _))

/-- Nonnegativity `0 ≤ epsteinZeta s z` for `1 < s`. -/
theorem epsteinZeta_nonneg {s : ℝ} (hs : 1 < s) (z : ℍ) : 0 ≤ epsteinZeta s z :=
  (epsteinZeta_pos hs z).le

/-- Continuity of `z ↦ epsteinZeta s z` on `ℍ` for `1 < s`. -/
theorem continuous_epsteinZeta {s : ℝ} (hs : 1 < s) : Continuous (epsteinZeta s) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let A : ℝ := |z₀.re| + 1
  let B : ℝ := z₀.im / 2
  have hB : 0 < B := half_pos z₀.im_pos
  let S : Set ℍ := {z : ℍ | |z.re| < A ∧ B < z.im}
  have hS_open : IsOpen S :=
    (isOpen_lt (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const).inter
      (isOpen_lt continuous_const UpperHalfPlane.continuous_im)
  have hz₀_S : z₀ ∈ S := ⟨by dsimp [A]; linarith, half_lt_self z₀.im_pos⟩
  let V : Set ℍ := UpperHalfPlane.verticalStrip A B
  have hSV : S ⊆ V := fun z hz ↦ (mem_verticalStrip_iff A B z).mpr ⟨hz.1.le, hz.2.le⟩
  let f : {p : ℤ × ℤ // p ≠ 0} → ℍ → ℝ :=
    fun p z ↦ Complex.normSq ((p.1.1 : ℂ) * z + p.1.2) ^ (-s)
  let r0 : ℝ := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩
  have hr0 : 0 < r0 := EisensteinSeries.r_pos _
  let u : {p : ℤ × ℤ // p ≠ 0} → ℝ :=
    fun p ↦ r0 ^ (-2 * s) * ‖![p.1.1, p.1.2]‖ ^ (-2 * s)
  have hu : Summable u := by
    have hs2 : 2 < 2 * s := by linarith
    have h1 : Summable fun x : Fin 2 → ℤ ↦ r0 ^ (-2 * s) * ‖x‖ ^ (-2 * s) := by
      simpa only [neg_mul] using (EisensteinSeries.summable_one_div_norm_rpow hs2).mul_left
        (r0 ^ (-2 * s))
    exact h1.comp_injective (i := fun p : {p : ℤ × ℤ // p ≠ 0} ↦ ![p.1.1, p.1.2]) fun p q hpq ↦
      Subtype.ext (Prod.ext (congrFun hpq 0) (congrFun hpq 1))
  have hfu : ∀ p z, z ∈ S → ‖f p z‖ ≤ u p := by
    intro p z hz
    dsimp only [f, u]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Complex.normSq_nonneg _) _),
      normSq_rpow_eq_norm_rpow]
    simpa [r0, neg_mul] using EisensteinSeries.summand_bound_of_mem_verticalStrip
      (by linarith : 0 ≤ 2 * s) ![p.1.1, p.1.2] hB (hSV hz)
  have hcont_f : ∀ p, ContinuousOn (f p) S := by
    intro p
    refine Continuous.continuousOn ?_
    refine Continuous.rpow_const ?_ fun z ↦ Or.inl (normSq_linear_pos z p.2).ne'
    exact Complex.continuous_normSq.comp
      ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const)
  have hcont_sum : ContinuousOn (fun z : ℍ ↦ ∑' p, f p z) S :=
    continuousOn_tsum hcont_f hu hfu
  have heq : (epsteinZeta s) = fun z : ℍ ↦ z.im ^ s * ∑' p, f p z := by
    ext z
    rw [epsteinZeta_def, tsum_mul_left]
  have him_cont : ContinuousAt (fun z : ℍ ↦ z.im ^ s) z₀ :=
    (UpperHalfPlane.continuous_im.continuousAt.rpow_const (Or.inl z₀.im_pos.ne'))
  rw [heq]
  exact him_cont.mul ((hcont_sum z₀ hz₀_S).continuousAt (hS_open.mem_nhds hz₀_S))

/-! ### Modular and Reflection Symmetries -/

/-- `SL(2, ℤ)` modular invariance: `ζ(s, g • z) = ζ(s, z)` for `1 < s`. -/
theorem epsteinZeta_sl2z_smul {s : ℝ} (_hs : 1 < s) (g : SL(2, ℤ)) (z : ℍ) :
    epsteinZeta s (g • z) = epsteinZeta s z := by
  let a : ℤ := g 0 0
  let b : ℤ := g 0 1
  let c : ℤ := g 1 0
  let d : ℤ := g 1 1
  have hdet : a * d - b * c = 1 := by
    have hd := g.prop
    rw [Matrix.det_fin_two] at hd
    exact hd
  let L : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 * a + p.2 * c, p.1 * b + p.2 * d)
      invFun := fun q ↦ (q.1 * d - q.2 * c, -q.1 * b + q.2 * a)
      left_inv := fun ⟨m, n⟩ ↦ by
        ext <;> dsimp only
        · linear_combination m * hdet
        · linear_combination n * hdet
      right_inv := fun ⟨u, v⟩ ↦ by
        ext <;> dsimp only
        · linear_combination u * hdet
        · linear_combination v * hdet }
  have hL0 : L (0, 0) = (0, 0) := by simp [L]
  let e : {p : ℤ × ℤ // p ≠ 0} ≃ {q : ℤ × ℤ // q ≠ 0} :=
    { toFun := fun p ↦ ⟨L p.1, fun h ↦ p.2 (L.injective (h.trans hL0.symm))⟩
      invFun := fun q ↦ ⟨L.symm q.1, fun h ↦ q.2 (by
        have : q.1 = L (0, 0) := (L.apply_symm_apply q.1).symm.trans (congrArg L h)
        exact this.trans hL0)⟩
      left_inv := fun p ↦ Subtype.ext (L.symm_apply_apply p.1)
      right_inv := fun q ↦ Subtype.ext (L.apply_symm_apply q.1) }
  let w : ℂ := (c : ℂ) * z + d
  have hw : w ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z
    simpa [w, c, d, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL] using this
  have hDw : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have him : (g • z).im = z.im / Complex.normSq w := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ g) z
    have hdet1 : |(Matrix.SpecialLinearGroup.mapGL ℝ g).det.val| = 1 := by
      have : (Matrix.SpecialLinearGroup.mapGL ℝ g).det.val = 1 := by
        simp [Matrix.SpecialLinearGroup.mapGL]
      rw [this, abs_one]
    change (g • z).im = _ at h1
    rw [hdet1, one_mul] at h1
    simpa [w, c, d, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL] using h1
  have hcoe : ((g • z : ℍ) : ℂ) = ((a : ℂ) * z + b) / w := by
    simpa [a, b, c, d, w] using UpperHalfPlane.coe_specialLinearGroup_apply g z
  rw [epsteinZeta_def, epsteinZeta_def]
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hlin : (p.1.1 : ℂ) * (g • z : ℍ) + p.1.2 =
      (((e p).1.1 : ℂ) * z + (e p).1.2) / w := by
    rw [hcoe]
    dsimp [e, L]
    push_cast
    field_simp [hw]
    ring
  have hN : 0 < Complex.normSq (((e p).1.1 : ℂ) * z + (e p).1.2) :=
    normSq_linear_pos z (e p).2
  have hDw_ne : Complex.normSq w ^ s ≠ 0 := (Real.rpow_pos_of_pos hDw s).ne'
  rw [him, hlin, map_div₀ Complex.normSq, Real.div_rpow z.im_pos.le hDw.le,
    Real.div_rpow hN.le hDw.le, Real.rpow_neg hDw.le]
  field_simp [hDw_ne]

/-- Inversion symmetry `ζ(s, S • z) = ζ(s, z)` for `1 < s`. -/
theorem epsteinZeta_S_smul {s : ℝ} (hs : 1 < s) (z : ℍ) :
    epsteinZeta s (ModularGroup.S • z) = epsteinZeta s z :=
  epsteinZeta_sl2z_smul hs ModularGroup.S z

/-- Translation symmetry `ζ(s, T • z) = ζ(s, z)` for `1 < s`. -/
theorem epsteinZeta_T_smul {s : ℝ} (hs : 1 < s) (z : ℍ) :
    epsteinZeta s (ModularGroup.T • z) = epsteinZeta s z :=
  epsteinZeta_sl2z_smul hs ModularGroup.T z

/-- Integer translation symmetry `ζ(s, (T ^ k) • z) = ζ(s, z)` for `1 < s`. -/
theorem epsteinZeta_T_zpow_smul {s : ℝ} (hs : 1 < s) (k : ℤ) (z : ℍ) :
    epsteinZeta s (ModularGroup.T ^ k • z) = epsteinZeta s z :=
  epsteinZeta_sl2z_smul hs (ModularGroup.T ^ k) z

/-- Reflection symmetry `ζ(s, J • z) = ζ(s, z)` (under $z \mapsto -\overline{z}$) for `1 < s`. -/
theorem epsteinZeta_J_smul {s : ℝ} (_hs : 1 < s) (z : ℍ) :
    epsteinZeta s (UpperHalfPlane.J • z) = epsteinZeta s z := by
  let e : {p : ℤ × ℤ // p ≠ 0} ≃ {q : ℤ × ℤ // q ≠ 0} :=
    { toFun := fun p ↦ ⟨(p.1.1, -p.1.2), fun h ↦ p.2 (by
        have h1 : p.1.1 = 0 := congrArg Prod.fst h
        have h2 : -p.1.2 = 0 := congrArg Prod.snd h
        exact Prod.ext h1 (neg_eq_zero.mp h2))⟩
      invFun := fun q ↦ ⟨(q.1.1, -q.1.2), fun h ↦ q.2 (by
        have h1 : q.1.1 = 0 := congrArg Prod.fst h
        have h2 : -q.1.2 = 0 := congrArg Prod.snd h
        exact Prod.ext h1 (neg_eq_zero.mp h2))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  rw [epsteinZeta_def, epsteinZeta_def, ← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have him : (UpperHalfPlane.J • z).im = z.im := UpperHalfPlane.J_smul_im z
  have hre : (UpperHalfPlane.J • z).re = -z.re := UpperHalfPlane.J_smul_re z
  rw [him]
  congr 2
  rw [normSq_linear_eq_add_sq, normSq_linear_eq_add_sq, hre, him]
  dsimp [e]
  push_cast
  ring_nf

/-- Imaginary-axis inversion equation `ζ(s, i / y) = ζ(s, i * y)` for `1 < s` and `0 < y`. -/
theorem epsteinZeta_I_mul_inv {s : ℝ} (hs : 1 < s) {y : ℝ} (hy : 0 < y) :
    epsteinZeta s (UpperHalfPlane.mk (Complex.I * (y⁻¹ : ℝ)) (by simp [hy])) =
      epsteinZeta s (UpperHalfPlane.mk (Complex.I * y) (by simp [hy])) := by
  let z : ℍ := UpperHalfPlane.mk (Complex.I * y) (by simp [hy])
  have hS : ModularGroup.S • z =
      UpperHalfPlane.mk (Complex.I * (y⁻¹ : ℝ)) (by simp [hy]) := by
    apply UpperHalfPlane.ext
    rw [ModularGroup.coe_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk]
    calc
      -1 / (Complex.I * y) = (-1 / Complex.I) * (y : ℂ)⁻¹ := by ring
      _ = Complex.I * ((y⁻¹ : ℝ) : ℂ) := by
          rw [div_I, Complex.ofReal_inv]; ring
  rw [← hS, epsteinZeta_S_smul hs z]

/-- Half-line inversion equation `ζ(s, 1/2 + i/(4y)) = ζ(s, 1/2 + iy)` for `1 < s`, `0 < y`. -/
theorem epsteinZeta_half_add_I_inv {s : ℝ} (hs : 1 < s) {y : ℝ} (hy : 0 < y) :
    epsteinZeta s (UpperHalfPlane.mk (1 / 2 + Complex.I * (1 / (4 * y) : ℝ))
      (by simp [hy])) =
      epsteinZeta s (UpperHalfPlane.mk (1 / 2 + Complex.I * y) (by simp [hy])) := by
  let g : SL(2, ℤ) := ⟨Matrix.of ![![1, -1], ![2, -1]], by norm_num [Matrix.det_fin_two]⟩
  let z : ℍ := UpperHalfPlane.mk (1 / 2 + Complex.I * y) (by simp [hy])
  have hg : g • z =
      UpperHalfPlane.mk (1 / 2 + Complex.I * (1 / (4 * y) : ℝ)) (by simp [hy]) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_mk]
    simp only [g, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_int_eq,
      Int.coe_castRingHom]
    push_cast
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hden : (2 : ℂ) * (1 / 2 + Complex.I * y) + (-1 : ℂ) = 2 * Complex.I * y := by ring
    have hnum : (1 : ℂ) * (1 / 2 + Complex.I * y) + (-1 : ℂ) = -1 / 2 + Complex.I * y := by ring
    rw [hden, hnum]
    field_simp [hyC, Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← hg, epsteinZeta_sl2z_smul hs g z]

/-- Unit-circle to half-line Cayley identity:
for `u ∈ (-1, 1)`, `ζ(s, u + i√(1 - u²)) = ζ(s, 1/2 + i/2 √((1 + u)/(1 - u)))`. -/
theorem epsteinZeta_on_unit_circle {s : ℝ} (hs : 1 < s) {u : ℝ} (hu₁ : -1 < u) (hu₂ : u < 1) :
    epsteinZeta s (UpperHalfPlane.mk (u + Complex.I * Real.sqrt (1 - u ^ 2))
      (by simp [Real.sqrt_pos.mpr (by nlinarith : 0 < 1 - u ^ 2)])) =
      epsteinZeta s (UpperHalfPlane.mk
        (1 / 2 + Complex.I * ((1 / 2 : ℝ) * Real.sqrt ((1 + u) / (1 - u))))
        (by simp [div_pos (by linarith : 0 < 1 + u) (by linarith : 0 < 1 - u)])) := by
  let g : SL(2, ℤ) := ⟨Matrix.of ![![0, 1], ![-1, 1]], by norm_num [Matrix.det_fin_two]⟩
  have h1u : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have hsq : 0 < 1 - u ^ 2 := by nlinarith
  let v : ℝ := Real.sqrt (1 - u ^ 2)
  have hv : 0 < v := Real.sqrt_pos.mpr hsq
  have hv2 : v ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hsq.le
  let z : ℍ := UpperHalfPlane.mk (u + Complex.I * v) (by simp [hv])
  have hg : g • z = UpperHalfPlane.mk
      (1 / 2 + Complex.I * ((1 / 2 : ℝ) * Real.sqrt ((1 + u) / (1 - u))))
      (by simp [div_pos h1pu h1u]) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_mk]
    simp only [g, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_int_eq,
      Int.coe_castRingHom]
    push_cast
    have hsqrt : Real.sqrt ((1 + u) / (1 - u)) = v / (1 - u) := by
      have hdiv : (1 + u) / (1 - u) = v ^ 2 / (1 - u) ^ 2 := by
        rw [hv2]; field_simp [h1u.ne']; ring
      rw [hdiv, Real.sqrt_div (sq_nonneg v), Real.sqrt_sq hv.le, Real.sqrt_sq h1u.le]
    rw [hsqrt]
    have hden_ne : (-(u + Complex.I * v) + 1 : ℂ) ≠ 0 := by
      intro h0
      have him : (-(u + Complex.I * v) + 1 : ℂ).im = 0 := by rw [h0, Complex.zero_im]
      simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, add_zero, one_mul, Complex.one_im] at him
      have hv0 : v = 0 := by
        have : ((v : ℂ).re) = v := rfl
        linarith
      linarith
    have hid : ((1 - u : ℝ) : ℂ) ^ 2 + (v : ℂ) ^ 2 = 2 * ((1 - u : ℝ) : ℂ) := by
      have hidR : (1 - u) ^ 2 + v ^ 2 = 2 * (1 - u) := by linarith [hv2]
      exact_mod_cast hidR
    have hden_mul : (-(u + Complex.I * v) + 1 : ℂ) * ((1 - u : ℝ) + Complex.I * v) =
        2 * ((1 - u : ℝ) : ℂ) := by
      have h1 : (-(u + Complex.I * v) + 1 : ℂ) = ((1 - u : ℝ) - Complex.I * v) := by
        push_cast; ring
      rw [h1]
      calc
        ((1 - u : ℝ) - Complex.I * v) * ((1 - u : ℝ) + Complex.I * v)
            = ((1 - u : ℝ) : ℂ) ^ 2 - (Complex.I * v) ^ 2 := by ring
        _ = ((1 - u : ℝ) : ℂ) ^ 2 + (v : ℂ) ^ 2 := by
            rw [mul_pow, Complex.I_sq]; ring
        _ = 2 * ((1 - u : ℝ) : ℂ) := hid
    have h1uC : (1 - (u : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr h1u.ne'
    have hnum : (0 : ℂ) * ((u : ℂ) + Complex.I * v) + 1 = 1 := by ring
    have hden : (-1 : ℂ) * ((u : ℂ) + Complex.I * v) + 1 = -(u + Complex.I * v) + 1 := by ring
    rw [hnum, hden]
    calc
      1 / (-(u + Complex.I * v) + 1)
          = ((1 - u : ℝ) + Complex.I * v) /
              ((-(u + Complex.I * v) + 1) * ((1 - u : ℝ) + Complex.I * v)) := by
            rw [div_eq_div_iff hden_ne (mul_ne_zero hden_ne (by
              intro h0
              have him : ((1 - u : ℝ) + Complex.I * v).im = 0 := by rw [h0, Complex.zero_im]
              simp at him
              linarith))]
            ring
      _ = ((1 - u : ℝ) + Complex.I * v) / (2 * ((1 - u : ℝ) : ℂ)) := by rw [hden_mul]
      _ = 1 / 2 + Complex.I * (1 / 2 * ((v / (1 - u) : ℝ) : ℂ)) := by
          push_cast; field_simp [h1uC]
  rw [← hg, epsteinZeta_sl2z_smul hs g z]

/-! ### Reflection Fundamental Domain -/

/-- Closed fundamental domain of the reflection-extended modular group `⟨SL(2, ℤ), J⟩`:
$\overline{\mathcal{D}_{\mathcal{G}}} =
\{z \in \mathbb{H} \mid |z| \ge 1,\; 0 \le \mathrm{Re} z \le \tfrac{1}{2}\}$. -/
def halfFundDom : Set ℍ :=
  {z : ℍ | 1 ≤ Complex.normSq (z : ℂ) ∧ 0 ≤ z.re ∧ z.re ≤ 1 / 2}

/-- Unfolding identity for `UpperHalfPlane.halfFundDom`. -/
theorem halfFundDom_def :
    halfFundDom = {z : ℍ | 1 ≤ Complex.normSq (z : ℂ) ∧ 0 ≤ z.re ∧ z.re ≤ 1 / 2} := by
  rfl

/-- Membership characterization for `UpperHalfPlane.halfFundDom`. -/
@[simp, grind =]
theorem mem_halfFundDom_iff {z : ℍ} :
    z ∈ halfFundDom ↔ 1 ≤ Complex.normSq (z : ℂ) ∧ 0 ≤ z.re ∧ z.re ≤ 1 / 2 :=
  Iff.rfl

/-- `halfFundDom` is contained in the standard `SL(2, ℤ)` fundamental domain `𝒟`. -/
theorem halfFundDom_subset_fd : halfFundDom ⊆ 𝒟 := by
  intro z ⟨hn, hr0, hr1⟩
  exact ⟨hn, abs_le.mpr ⟨by linarith, hr1⟩⟩

/-- `halfFundDom` is closed in `ℍ`. -/
theorem isClosed_halfFundDom : IsClosed halfFundDom := by
  have heq : halfFundDom = 𝒟 ∩ {z : ℍ | 0 ≤ z.re} := by
    ext z
    simp only [mem_halfFundDom_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hn, hr0, hr1⟩
      exact ⟨⟨hn, abs_le.mpr ⟨by linarith, hr1⟩⟩, hr0⟩
    · rintro ⟨⟨hn, habs⟩, hr0⟩
      exact ⟨hn, hr0, (abs_le.mp habs).2⟩
  rw [heq]
  exact ModularGroup.isClosed_fd.inter (isClosed_le continuous_const UpperHalfPlane.continuous_re)

/-- For any `M : ℝ`, `{z ∈ halfFundDom | z.im ≤ M}` is compact. -/
theorem isCompact_halfFundDom_inter_im_le (M : ℝ) :
    IsCompact {z : ℍ | z ∈ halfFundDom ∧ z.im ≤ M} := by
  have hsub : {z : ℍ | z ∈ halfFundDom ∧ z.im ≤ M} ⊆
      ModularGroup.truncatedFundamentalDomain M := by
    intro z ⟨hz, him⟩
    exact ⟨halfFundDom_subset_fd hz, him⟩
  have hclosed : IsClosed {z : ℍ | z ∈ halfFundDom ∧ z.im ≤ M} :=
    isClosed_halfFundDom.inter (isClosed_le UpperHalfPlane.continuous_im continuous_const)
  exact (ModularGroup.isCompact_truncatedFundamentalDomain M).of_isClosed_subset hclosed hsub

/-- Lower bound `3 / 4 ≤ z.im ^ 2` for `z ∈ halfFundDom`. -/
theorem three_div_four_le_im_sq_of_mem_halfFundDom {z : ℍ} (hz : z ∈ halfFundDom) :
    3 / 4 ≤ z.im ^ 2 := by
  linarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd (halfFundDom_subset_fd hz)]

/-- Lower bound `√3 / 2 ≤ z.im` for `z ∈ halfFundDom`. -/
theorem sqrt_three_div_two_le_im_of_mem_halfFundDom {z : ℍ} (hz : z ∈ halfFundDom) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have him2 : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
    exact three_div_four_le_im_sq_of_mem_halfFundDom hz
  nlinarith [z.im_pos, Real.sqrt_nonneg 3]

/-- Every point `z : ℍ` is equivalent to some `w ∈ halfFundDom` via `g • z` or `J • (g • z)`
for some `g : SL(2, ℤ)`. -/
theorem exists_smul_or_J_mem_halfFundDom (z : ℍ) :
    ∃ g : SL(2, ℤ), g • z ∈ halfFundDom ∨ UpperHalfPlane.J • (g • z) ∈ halfFundDom := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  refine ⟨g, ?_⟩
  rcases le_or_gt 0 (g • z).re with hre | hre
  · exact Or.inl ⟨hg.1, hre, (abs_le.mp hg.2).2⟩
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · have hcoe := UpperHalfPlane.coe_J_smul (g • z)
      have hnorm : Complex.normSq ((UpperHalfPlane.J • (g • z) : ℍ) : ℂ) =
          Complex.normSq ((g • z : ℍ) : ℂ) := by
        rw [hcoe, Complex.normSq_neg, Complex.normSq_conj]
      rw [hnorm]
      exact hg.1
    · rw [UpperHalfPlane.J_smul_re]; linarith
    · rw [UpperHalfPlane.J_smul_re]; linarith [(abs_le.mp hg.2).1]

/-- Any `SL(2, ℤ)`- and `J`-invariant function on `ℍ` attains every value on `halfFundDom`. -/
theorem exists_mem_halfFundDom_eq_of_sl2z_J_invariant (F : ℍ → ℝ)
    (hsl : ∀ g : SL(2, ℤ), ∀ z : ℍ, F (g • z) = F z)
    (hJ : ∀ z : ℍ, F (UpperHalfPlane.J • z) = F z) (z : ℍ) :
    ∃ w ∈ halfFundDom, F w = F z := by
  obtain ⟨g, hg | hg⟩ := exists_smul_or_J_mem_halfFundDom z
  · exact ⟨g • z, hg, hsl g z⟩
  · exact ⟨UpperHalfPlane.J • (g • z), hg, (hJ _).trans (hsl g z)⟩

/-! ### Differentiability and Boundary Critical Points -/

/-- Real Fréchet differentiability of `z ↦ epsteinZeta s z` (extended by `0` outside `ℍ`) at any
point `w : ℂ` with `0 < w.im` for `1 < s`. -/
theorem differentiableAt_epsteinZeta_ofComplex {s : ℝ} (hs : 1 < s) {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℝ
      (fun u : ℂ ↦ if hu : 0 < u.im then epsteinZeta s ⟨u, hu⟩ else 0) w := by
  let A : ℝ := |w.re| + 1
  let B : ℝ := w.im / 2
  have hB : 0 < B := half_pos hw
  let S : Set ℂ := {u : ℂ | |u.re| < A ∧ B < u.im}
  have hS_open : IsOpen S :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
      rw [hre]
      calc |a * x.re + b * y.re|
          ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
        _ = a * |x.re| + b * |y.re| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * A + b * A := by
            rcases eq_or_lt_of_le ha with rfl | ha0
            · have hb1 : b = 1 := by linarith
              subst hb1; simpa using hy.1
            · rcases eq_or_lt_of_le hb with rfl | hb0
              · have ha1 : a = 1 := by linarith
                subst ha1; simpa using hx.1
              · exact add_lt_add (mul_lt_mul_of_pos_left hx.1 ha0)
                  (mul_lt_mul_of_pos_left hy.1 hb0)
        _ = A := by rw [← add_mul, hab, one_mul]
    · have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
      rw [him]
      have hB_eq : B = a * B + b * B := by rw [← add_mul, hab, one_mul]
      rcases eq_or_lt_of_le ha with rfl | ha0
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.2
      · rcases eq_or_lt_of_le hb with rfl | hb0
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hx.2
        · linarith [mul_lt_mul_of_pos_left hx.2 ha0, mul_lt_mul_of_pos_left hy.2 hb0]
  have hw_S : w ∈ S := ⟨by dsimp [A]; linarith, half_lt_self hw⟩
  let r0 : ℝ := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩
  have hr0 : 0 < r0 := EisensteinSeries.r_pos _
  let L : {p : ℤ × ℤ // p ≠ 0} → ℂ → ℂ := fun p u ↦ (p.1.1 : ℂ) * u + p.1.2
  let dL : {p : ℤ × ℤ // p ≠ 0} → ℂ →L[ℝ] ℂ :=
    fun p ↦ (p.1.1 : ℝ) • ContinuousLinearMap.id ℝ ℂ
  let normSqDeriv : ℂ → ℂ →L[ℝ] ℝ :=
    fun v ↦ (2 * v.re) • Complex.reCLM + (2 * v.im) • Complex.imCLM
  let f : {p : ℤ × ℤ // p ≠ 0} → ℂ → ℝ := fun p u ↦ Complex.normSq (L p u) ^ (-s)
  let df : {p : ℤ × ℤ // p ≠ 0} → ℂ → ℂ →L[ℝ] ℝ := fun p u ↦
    (-s * Complex.normSq (L p u) ^ (-s - 1)) • ((normSqDeriv (L p u)).comp (dL p))
  have hdf : ∀ p u, u ∈ S → HasFDerivAt (f p) (df p u) u := by
    intro p u hu
    have hu_im : 0 < u.im := hB.trans hu.2
    have hL_deriv : HasFDerivAt (L p) (dL p) u := by
      simpa [L, dL, Complex.real_smul] using
        ((dL p).hasFDerivAt).add_const (p.1.2 : ℂ)
    have hns_deriv : HasFDerivAt Complex.normSq (normSqDeriv (L p u)) (L p u) := by
      have hre : HasFDerivAt (fun v : ℂ ↦ v.re ^ 2) ((2 * (L p u).re) • Complex.reCLM)
          (L p u) := by
        simpa [pow_one] using Complex.reCLM.hasFDerivAt.pow 2
      have him : HasFDerivAt (fun v : ℂ ↦ v.im ^ 2) ((2 * (L p u).im) • Complex.imCLM)
          (L p u) := by
        simpa [pow_one] using Complex.imCLM.hasFDerivAt.pow 2
      have hadd : (fun v : ℂ ↦ v.re ^ 2) + (fun v : ℂ ↦ v.im ^ 2) = Complex.normSq := by
        ext v; simp [Complex.normSq_apply, sq]
      exact hadd ▸ hre.add him
    have hcomp := hns_deriv.comp u hL_deriv
    have hpos : Complex.normSq (L p u) ≠ 0 :=
      (normSq_linear_pos ⟨u, hu_im⟩ p.2).ne'
    simpa [f, df, smul_smul, neg_smul] using hcomp.rpow_const (p := -s) (Or.inl hpos)
  let C : ℝ := 2 * s * r0 ^ (-(2 * s + 1))
  let u_bd : {p : ℤ × ℤ // p ≠ 0} → ℝ := fun p ↦ C * ‖![p.1.1, p.1.2]‖ ^ (-2 * s)
  have hu_bd : Summable u_bd := by
    have hs2 : 2 < 2 * s := by linarith
    have h1 : Summable fun x : Fin 2 → ℤ ↦ C * ‖x‖ ^ (-2 * s) := by
      simpa only [neg_mul] using (EisensteinSeries.summable_one_div_norm_rpow hs2).mul_left C
    exact h1.comp_injective (i := fun p : {p : ℤ × ℤ // p ≠ 0} ↦ ![p.1.1, p.1.2]) fun p q hpq ↦
      Subtype.ext (Prod.ext (congrFun hpq 0) (congrFun hpq 1))
  have hs_pos : 0 < s := by linarith
  have hnorm_bd : ∀ p u, u ∈ S → ‖df p u‖ ≤ u_bd p := by
    intro p u hu
    have hu_im : 0 < u.im := hB.trans hu.2
    have hstrip : (⟨u, hu_im⟩ : ℍ) ∈ UpperHalfPlane.verticalStrip A B :=
      (mem_verticalStrip_iff A B ⟨u, hu_im⟩).mpr ⟨hu.1.le, hu.2.le⟩
    have hL_pos : 0 < ‖L p u‖ := norm_pos_iff.mpr (by
      intro h0
      exact (normSq_linear_pos ⟨u, hu_im⟩ p.2).ne' (by simp [L, h0]))
    have hns_le : ‖normSqDeriv (L p u)‖ ≤ 2 * ‖L p u‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
      change |(2 * (L p u).re) * h.re + (2 * (L p u).im) * h.im| ≤ 2 * ‖L p u‖ * ‖h‖
      have hsq : ((L p u).re * h.re + (L p u).im * h.im) ^ 2 ≤
          ‖L p u‖ ^ 2 * ‖h‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        nlinarith [sq_nonneg ((L p u).re * h.im - (L p u).im * h.re)]
      have habs : |(L p u).re * h.re + (L p u).im * h.im| ≤ ‖L p u‖ * ‖h‖ :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
          (by simpa [sq_abs, mul_pow] using hsq)
      calc |(2 * (L p u).re) * h.re + (2 * (L p u).im) * h.im|
          = 2 * |(L p u).re * h.re + (L p u).im * h.im| := by
              rw [show (2 * (L p u).re) * h.re + (2 * (L p u).im) * h.im =
                2 * ((L p u).re * h.re + (L p u).im * h.im) by ring, abs_mul,
                abs_of_pos (by norm_num)]
        _ ≤ 2 * (‖L p u‖ * ‖h‖) := by linarith
        _ = 2 * ‖L p u‖ * ‖h‖ := by ring
    have hdL_le : ‖dL p‖ ≤ |(p.1.1 : ℝ)| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun h ↦ ?_
      have hsmul : dL p h = (p.1.1 : ℝ) • h := rfl
      rw [hsmul, norm_smul, Real.norm_eq_abs]
    have hp_norm_pos : 0 < ‖![p.1.1, p.1.2]‖ := by
      rw [norm_pos_iff]
      intro h0
      exact p.2 (Prod.ext (congrFun h0 0) (congrFun h0 1))
    have hp1_le : |(p.1.1 : ℝ)| ≤ ‖![p.1.1, p.1.2]‖ := by
      simpa [Int.norm_eq_abs] using norm_le_pi_norm ![p.1.1, p.1.2] 0
    have hsb := EisensteinSeries.summand_bound_of_mem_verticalStrip
      (by linarith : 0 ≤ 2 * s + 1) ![p.1.1, p.1.2] hB hstrip
    have hL_pow : Complex.normSq (L p u) ^ (-s - 1) * ‖L p u‖ =
        ‖L p u‖ ^ (-(2 * s + 1)) := by
      rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast ‖L p u‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      nth_rw 2 [← Real.rpow_one ‖L p u‖]
      rw [← Real.rpow_add hL_pos]
      congr 1; push_cast; ring
    have hprod_pow : ‖![p.1.1, p.1.2]‖ ^ (-(2 * s + 1)) * ‖![p.1.1, p.1.2]‖ =
        ‖![p.1.1, p.1.2]‖ ^ (-2 * s) := by
      nth_rw 2 [← Real.rpow_one ‖![p.1.1, p.1.2]‖]
      rw [← Real.rpow_add hp_norm_pos]
      congr 1; ring
    calc ‖df p u‖
        ≤ ‖-s * Complex.normSq (L p u) ^ (-s - 1)‖ *
            (‖normSqDeriv (L p u)‖ * ‖dL p‖) := by
            refine (norm_smul_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _)
      _ ≤ (s * Complex.normSq (L p u) ^ (-s - 1)) * (2 * ‖L p u‖ * |(p.1.1 : ℝ)|) := by
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hs_pos,
              abs_of_nonneg (Real.rpow_nonneg (Complex.normSq_nonneg _) _)]
            have h1 : 0 ≤ s * Complex.normSq (L p u) ^ (-s - 1) :=
              mul_nonneg hs_pos.le (Real.rpow_nonneg (Complex.normSq_nonneg _) _)
            gcongr
      _ = 2 * s * (Complex.normSq (L p u) ^ (-s - 1) * ‖L p u‖) * |(p.1.1 : ℝ)| := by ring
      _ = 2 * s * ‖L p u‖ ^ (-(2 * s + 1)) * |(p.1.1 : ℝ)| := by rw [hL_pow]
      _ ≤ 2 * s * (r0 ^ (-(2 * s + 1)) * ‖![p.1.1, p.1.2]‖ ^ (-(2 * s + 1))) *
            ‖![p.1.1, p.1.2]‖ := by
            have hsb' : ‖L p u‖ ^ (-(2 * s + 1)) ≤
                r0 ^ (-(2 * s + 1)) * ‖![p.1.1, p.1.2]‖ ^ (-(2 * s + 1)) := by
              simpa [L, r0] using hsb
            gcongr
      _ = u_bd p := by
            dsimp [u_bd, C]
            calc 2 * s * (r0 ^ (-(2 * s + 1)) * ‖![p.1.1, p.1.2]‖ ^ (-(2 * s + 1))) *
                  ‖![p.1.1, p.1.2]‖
                = 2 * s * r0 ^ (-(2 * s + 1)) *
                    (‖![p.1.1, p.1.2]‖ ^ (-(2 * s + 1)) * ‖![p.1.1, p.1.2]‖) := by ring
              _ = 2 * s * r0 ^ (-(2 * s + 1)) * ‖![p.1.1, p.1.2]‖ ^ (-2 * s) := by
                    rw [hprod_pow]
  have hf_sum : Summable (fun p ↦ f p w) := by
    have hsum := (summable_epsteinZeta hs ⟨w, hw⟩).mul_left (w.im ^ (-s))
    refine hsum.congr fun p ↦ ?_
    dsimp [f, L]
    have hwi : (w.im) ^ (-s) * (w.im ^ s * Complex.normSq ((p.1.1 : ℂ) * w + p.1.2) ^ (-s)) =
        Complex.normSq ((p.1.1 : ℂ) * w + p.1.2) ^ (-s) := by
      rw [← mul_assoc, ← Real.rpow_add hw, neg_add_cancel, Real.rpow_zero, one_mul]
    exact hwi
  have hsum_deriv : HasFDerivAt (fun u : ℂ ↦ ∑' p, f p u) (∑' p, df p w) w :=
    hasFDerivAt_tsum_of_isPreconnected hu_bd hS_open hS_conv.isPreconnected hdf hnorm_bd hw_S
      hf_sum hw_S
  have him_diff : DifferentiableAt ℝ (fun u : ℂ ↦ u.im ^ s) w :=
    (Complex.imCLM.differentiableAt).rpow_const (Or.inl hw.ne')
  have hprod_diff : DifferentiableAt ℝ (fun u : ℂ ↦ u.im ^ s * ∑' p, f p u) w :=
    him_diff.mul hsum_deriv.differentiableAt
  refine hprod_diff.congr_of_eventuallyEq ?_
  filter_upwards [hS_open.mem_nhds hw_S] with u hu
  have hu_im : 0 < u.im := hB.trans hu.2
  simp only [hu_im, ↓reduceDIte, epsteinZeta_def, tsum_mul_left]
  rfl

/-- Horizontal symmetry critical point along the imaginary axis `Re z = 0`:
`∂ₓ ζ(s, x + iy)|_{x = 0} = 0` for `1 < s` and `0 < y`. -/
theorem deriv_re_epsteinZeta_zero {s : ℝ} (hs : 1 < s) {y : ℝ} (hy : 0 < y) :
    deriv (fun x : ℝ ↦ epsteinZeta s (UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy])))
      0 = 0 := by
  let f : ℝ → ℝ :=
    fun x ↦ epsteinZeta s (UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy]))
  have heven : ∀ x : ℝ, f (-x) = f x := by
    intro x
    dsimp [f]
    have hJ : UpperHalfPlane.J •
        UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy]) =
        UpperHalfPlane.mk (-x + Complex.I * y) (by simp [hy]) := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_J_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk]
      simp [Complex.conj_ofReal]
      ring
    simpa only [Complex.ofReal_neg, ← hJ] using epsteinZeta_J_smul hs _
  have hdiff : DifferentiableAt ℝ f 0 := by
    let E : ℂ → ℝ := fun u ↦ if hu : 0 < u.im then epsteinZeta s ⟨u, hu⟩ else 0
    let γ : ℝ → ℂ := fun x ↦ x + Complex.I * y
    have hE : DifferentiableAt ℝ E (γ 0) :=
      differentiableAt_epsteinZeta_ofComplex hs (by simp [γ, hy])
    have hγ : DifferentiableAt ℝ γ 0 :=
      (Complex.ofRealCLM.differentiableAt).add_const (Complex.I * y)
    have hcomp : DifferentiableAt ℝ (E ∘ γ) 0 := hE.comp 0 hγ
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    have him : 0 < (γ x).im := by simp [γ, hy]
    simp only [Function.comp_apply, E, f, him, ↓reduceDIte]; rfl
  have hneg : deriv (fun x : ℝ ↦ f (-x)) 0 = -deriv f 0 := by
    simpa using (deriv_comp_neg f 0)
  have heq : (fun x : ℝ ↦ f (-x)) = f := funext heven
  rw [heq] at hneg
  linarith

/-- Horizontal symmetry critical point along the half line `Re z = 1 / 2`:
`∂ₓ ζ(s, x + iy)|_{x = 1 / 2} = 0` for `1 < s` and `0 < y`. -/
theorem deriv_re_epsteinZeta_half {s : ℝ} (hs : 1 < s) {y : ℝ} (hy : 0 < y) :
    deriv (fun x : ℝ ↦ epsteinZeta s (UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy])))
      (1 / 2) = 0 := by
  let f : ℝ → ℝ :=
    fun x ↦ epsteinZeta s (UpperHalfPlane.mk (x + Complex.I * y) (by simp [hy]))
  have hsym : ∀ u : ℝ, f (1 / 2 - u) = f (1 / 2 + u) := by
    intro u
    dsimp [f]
    let z : ℍ := UpperHalfPlane.mk ((1 / 2 + u : ℝ) + Complex.I * y) (by simp [hy])
    have hTJ : ModularGroup.T • (UpperHalfPlane.J • z) =
        UpperHalfPlane.mk ((1 / 2 - u : ℝ) + Complex.I * y) (by simp [hy]) := by
      apply UpperHalfPlane.ext
      rw [ModularGroup.coe_T_smul, UpperHalfPlane.coe_J_smul]
      simp only [z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [← hTJ, epsteinZeta_T_smul hs, epsteinZeta_J_smul hs]
  let g : ℝ → ℝ := fun u ↦ f (1 / 2 + u)
  have hdiff : DifferentiableAt ℝ g 0 := by
    let E : ℂ → ℝ := fun u ↦ if hu : 0 < u.im then epsteinZeta s ⟨u, hu⟩ else 0
    let γ : ℝ → ℂ := fun u ↦ (1 / 2 + u : ℝ) + Complex.I * y
    have hE : DifferentiableAt ℝ E (γ 0) :=
      differentiableAt_epsteinZeta_ofComplex hs (by simp [γ, hy])
    have hγ : DifferentiableAt ℝ γ 0 := by
      have : γ = fun u : ℝ ↦ Complex.ofRealCLM u + ((1 / 2 : ℂ) + Complex.I * y) := by
        ext u; simp only [γ, Complex.ofRealCLM_apply]; push_cast; ring
      rw [this]
      exact Complex.ofRealCLM.differentiableAt.add_const _
    refine (hE.comp 0 hγ).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    have him : 0 < (γ u).im := by simp [γ, hy]
    simp only [Function.comp_apply, E, g, f, him, ↓reduceDIte]; rfl
  have hneg : deriv (fun u : ℝ ↦ g (-u)) 0 = -deriv g 0 := by
    simpa using (deriv_comp_neg g 0)
  have heq : (fun u : ℝ ↦ g (-u)) = g := funext fun u ↦ by simpa [g, sub_eq_add_neg] using hsym u
  rw [heq] at hneg
  have hg0 : deriv g 0 = 0 := by linarith
  have hshift : deriv (fun u : ℝ ↦ f (1 / 2 + u)) 0 = deriv f (1 / 2 + 0) := by
    simpa using (deriv_comp_const_add f (1 / 2) 0)
  simpa [g] using hshift.symm.trans hg0

/-- Vertical critical point at the square lattice `z = i`:
`∂_y ζ(s, iy)|_{y = 1} = 0` for `1 < s`. -/
theorem deriv_im_epsteinZeta_I {s : ℝ} (hs : 1 < s) :
    deriv (fun y : ℝ ↦ if hy : 0 < y then
      epsteinZeta s (UpperHalfPlane.mk (Complex.I * y) (by simp [hy])) else 0) 1 = 0 := by
  let g : ℝ → ℝ := fun y ↦
    if hy : 0 < y then epsteinZeta s (UpperHalfPlane.mk (Complex.I * y) (by simp [hy])) else 0
  have hdiff : DifferentiableAt ℝ g 1 := by
    let E : ℂ → ℝ := fun u ↦ if hu : 0 < u.im then epsteinZeta s ⟨u, hu⟩ else 0
    let γ : ℝ → ℂ := fun y ↦ Complex.I * y
    have hE : DifferentiableAt ℝ E (γ 1) :=
      differentiableAt_epsteinZeta_ofComplex hs (by simp [γ])
    have hγ : DifferentiableAt ℝ γ 1 :=
      (Complex.ofRealCLM.differentiableAt.const_mul Complex.I)
    refine (hE.comp 1 hγ).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with y hy
    have him : 0 < (γ y).im := by simp [γ, hy]
    simp only [Function.comp_apply, E, γ, g, hy, him, ↓reduceDIte]
  have hinv_eq : (fun y : ℝ ↦ g y⁻¹) =ᶠ[𝓝 1] g := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with y hy
    have hyinv : 0 < y⁻¹ := inv_pos.mpr hy
    simp only [g, hy, hyinv, ↓reduceDIte]
    exact epsteinZeta_I_mul_inv hs hy
  have hd_inv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-1) 1 :=
    (hasDerivAt_inv one_ne_zero).congr_deriv (by norm_num)
  have hg1 : HasDerivAt g (deriv g 1) ((1 : ℝ)⁻¹) := by simpa using hdiff.hasDerivAt
  have hd_comp : HasDerivAt g (deriv g 1 * (-1)) 1 :=
    (hg1.comp 1 hd_inv).congr_of_eventuallyEq hinv_eq.symm
  have hd_eq : deriv g 1 * (-1) = deriv g 1 := hd_comp.deriv.symm
  linarith

/-- Vertical critical point at `z = 1 / 2 + i / 2` (equivalent to `z = i`):
`∂_y ζ(s, 1/2 + iy)|_{y = 1/2} = 0` for `1 < s`. -/
theorem deriv_im_epsteinZeta_half_half {s : ℝ} (hs : 1 < s) :
    deriv (fun y : ℝ ↦ if hy : 0 < y then
      epsteinZeta s (UpperHalfPlane.mk (1 / 2 + Complex.I * y) (by simp [hy])) else 0)
      (1 / 2) = 0 := by
  let h : ℝ → ℝ := fun y ↦
    if hy : 0 < y then
      epsteinZeta s (UpperHalfPlane.mk (1 / 2 + Complex.I * y) (by simp [hy]))
    else 0
  have hdiff : DifferentiableAt ℝ h (1 / 2) := by
    let E : ℂ → ℝ := fun u ↦ if hu : 0 < u.im then epsteinZeta s ⟨u, hu⟩ else 0
    let γ : ℝ → ℂ := fun y ↦ 1 / 2 + Complex.I * y
    have hE : DifferentiableAt ℝ E (γ (1 / 2)) :=
      differentiableAt_epsteinZeta_ofComplex hs (by simp [γ])
    have hγ : DifferentiableAt ℝ γ (1 / 2) :=
      (Complex.ofRealCLM.differentiableAt.const_mul Complex.I).const_add (1 / 2)
    refine (hE.comp (1 / 2) hγ).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have him : 0 < (γ y).im := by simp [γ, hy]
    simp only [Function.comp_apply, E, γ, h, hy, him, ↓reduceDIte]
  have hinv_eq : (fun y : ℝ ↦ h (1 / (4 * y))) =ᶠ[𝓝 (1 / 2)] h := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have hy4 : 0 < 1 / (4 * y) := by positivity
    simp only [h, hy, hy4, ↓reduceDIte]
    exact epsteinZeta_half_add_I_inv hs hy
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (4 * y)) (-1) (1 / 2) := by
    have hd1 := (hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul (1 / 4 : ℝ)
    exact (hd1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)).congr_deriv
      (by norm_num)
  have hd_comp : HasDerivAt (fun y : ℝ ↦ h (1 / (4 * y))) (deriv h (1 / 2) * (-1)) (1 / 2) := by
    have h12 : HasDerivAt h (deriv h (1 / 2)) (1 / (4 * (1 / 2 : ℝ))) := by
      convert hdiff.hasDerivAt using 1
      norm_num
    exact h12.comp (1 / 2) hd_inv
  have hd_eq : deriv h (1 / 2) * (-1) = deriv h (1 / 2) :=
    hd_comp.deriv.symm.trans hinv_eq.deriv_eq
  linarith

/-- Vertical critical point at the hexagonal lattice `ρ' = 1 / 2 + i√3 / 2`:
`∂_y ζ(s, 1/2 + iy)|_{y = √3 / 2} = 0` for `1 < s`. -/
theorem deriv_im_epsteinZeta_rhoPrime {s : ℝ} (hs : 1 < s) :
    deriv (fun y : ℝ ↦ if hy : 0 < y then
      epsteinZeta s (UpperHalfPlane.mk (1 / 2 + Complex.I * y) (by simp [hy])) else 0)
      (Real.sqrt 3 / 2) = 0 := by
  let y₀ : ℝ := Real.sqrt 3 / 2
  have hy₀ : 0 < y₀ := by positivity
  let ρ' : ℂ := 1 / 2 + Complex.I * y₀
  have hρ'_im : 0 < ρ'.im := by simp [ρ', hy₀]
  let E : ℂ → ℝ := fun u ↦ if hu : 0 < u.im then epsteinZeta s ⟨u, hu⟩ else 0
  have hE_diff : DifferentiableAt ℝ E ρ' := differentiableAt_epsteinZeta_ofComplex hs hρ'_im
  let D : ℂ →L[ℝ] ℝ := fderiv ℝ E ρ'
  have hE_fderiv : HasFDerivAt E D ρ' := hE_diff.hasFDerivAt
  let γ : ℝ → ℂ := fun y ↦ 1 / 2 + Complex.I * y
  have hγ_eq : γ y₀ = ρ' := rfl
  have hγ_deriv : HasDerivAt γ Complex.I y₀ := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 y₀ := by
      simpa only [Complex.ofRealCLM_apply] using! Complex.ofRealCLM.hasDerivAt (x := y₀)
    simpa [γ] using (h1.const_mul Complex.I).const_add (1 / 2 : ℂ)
  have hD_one : D 1 = 0 := by
    let α : ℝ → ℂ := fun x ↦ x + Complex.I * y₀
    have hα_deriv : HasDerivAt α 1 (1 / 2) := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 (1 / 2) := by
        simpa only [Complex.ofRealCLM_apply] using! Complex.ofRealCLM.hasDerivAt (x := (1 / 2 : ℝ))
      exact h1.add_const (Complex.I * y₀)
    have hα_val : α (1 / 2) = ρ' := by simp [α, ρ']
    have hE_at : HasFDerivAt E D (α (1 / 2)) := by rwa [hα_val]
    have hcomp := hE_at.comp_hasDerivAt (1 / 2) hα_deriv
    have hcomp' : deriv (E ∘ α) (1 / 2) = D 1 := by simpa using hcomp.deriv
    have hderiv0 := deriv_re_epsteinZeta_half hs hy₀
    have heq : (E ∘ α) = fun x : ℝ ↦
        epsteinZeta s (UpperHalfPlane.mk (x + Complex.I * y₀) (by simp [hy₀])) := by
      ext x
      have him : 0 < (α x).im := by simp [α, hy₀]
      simp only [Function.comp_apply, E, α, him, ↓reduceDIte]
    rw [heq] at hcomp'
    exact hcomp'.symm.trans hderiv0
  let Φ : ℝ → ℂ := fun y ↦ (1 : ℂ) / (1 / 2 - Complex.I * y)
  have hΦ_val : Φ y₀ = ρ' := by
    dsimp [Φ, ρ', y₀]
    have hns : ((1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℝ)) *
        ((1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℝ)) = 1 := by
      have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      calc
        ((1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℝ)) *
            ((1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℝ))
            = (1 / 4 : ℂ) - Complex.I ^ 2 * ((Real.sqrt 3 : ℂ) ^ 2 / 4) := by push_cast; ring
        _ = 1 := by rw [Complex.I_sq, hs3]; ring
    exact div_eq_of_eq_mul (by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, Complex.zero_im] at him
      have hsq : Real.sqrt 3 / 2 = 0 := by linarith
      have : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      linarith) (by rw [mul_comm]; exact hns.symm)
  have hΦ_inv : ∀ (y : ℝ) (hy : 0 < y),
      Φ y = ((UpperHalfPlane.J • (ModularGroup.S •
        UpperHalfPlane.mk (1 / 2 + Complex.I * y) (by simp [hy])) : ℍ) : ℂ) := by
    intro y hy
    rw [UpperHalfPlane.coe_J_smul, ModularGroup.coe_S_smul, UpperHalfPlane.coe_mk]
    simp only [Φ, map_div₀, map_neg, map_one, map_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have hE_eq : (fun y : ℝ ↦ E (Φ y)) =ᶠ[𝓝 y₀] (fun y : ℝ ↦ E (γ y)) := by
    filter_upwards [eventually_gt_nhds hy₀] with y hy
    have hγ_im : 0 < (γ y).im := by simp [γ, hy]
    have hΦ_coe := hΦ_inv y hy
    have hΦ_im : 0 < (Φ y).im := by
      rw [hΦ_coe]
      exact UpperHalfPlane.im_pos _
    simp only [E, hγ_im, hΦ_im, ↓reduceDIte]
    have hz_eq : (⟨Φ y, hΦ_im⟩ : ℍ) = UpperHalfPlane.J • (ModularGroup.S •
        UpperHalfPlane.mk (1 / 2 + Complex.I * y) (by simp [hy])) :=
      UpperHalfPlane.ext hΦ_coe
    rw [hz_eq, epsteinZeta_J_smul hs, epsteinZeta_S_smul hs]
  let w' : ℂ := (-Real.sqrt 3 / 2 : ℝ) + (-1 / 2 : ℝ) * Complex.I
  have hΦ_deriv : HasDerivAt Φ w' y₀ := by
    have hden_ne : (1 / 2 - Complex.I * (y₀ : ℂ)) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, Complex.zero_im] at him
      linarith [hy₀]
    have hden_d : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℂ) - Complex.I * y) (-Complex.I) y₀ := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 y₀ := by
        simpa only [Complex.ofRealCLM_apply] using! Complex.ofRealCLM.hasDerivAt (x := y₀)
      simpa using (h1.const_mul Complex.I).const_sub (1 / 2 : ℂ)
    have hdiv := hden_d.inv hden_ne
    refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [Φ])).congr_deriv ?_
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hinv_val : (1 / 2 - Complex.I * (y₀ : ℂ))⁻¹ = ρ' := by
      simpa [Φ, one_div] using hΦ_val
    calc -(-Complex.I) / (1 / 2 - Complex.I * (y₀ : ℂ)) ^ 2
        = Complex.I * ((1 / 2 - Complex.I * (y₀ : ℂ))⁻¹) ^ 2 := by
            rw [neg_neg, div_eq_mul_inv, inv_pow]
      _ = Complex.I * ρ' ^ 2 := by rw [hinv_val]
      _ = Complex.I * (1 / 4 + Complex.I * (Real.sqrt 3 / 2 : ℂ) +
            Complex.I ^ 2 * ((Real.sqrt 3 : ℂ) ^ 2 / 4)) := by
            dsimp [ρ', y₀]; push_cast; ring
      _ = Complex.I * (-1 / 2 + Complex.I * (Real.sqrt 3 / 2 : ℂ)) := by
            rw [Complex.I_sq, hsq3]; ring
      _ = w' := by
            dsimp [w']; push_cast; rw [mul_add, ← mul_assoc, Complex.I_mul_I]; ring
  have hd_left : deriv (fun y ↦ E (Φ y)) y₀ = D w' :=
    ((by rwa [hΦ_val] : HasFDerivAt E D (Φ y₀)).comp_hasDerivAt y₀ hΦ_deriv).deriv
  have hd_right : deriv (fun y ↦ E (γ y)) y₀ = D Complex.I :=
    ((by rwa [hγ_eq] : HasFDerivAt E D (γ y₀)).comp_hasDerivAt y₀ hγ_deriv).deriv
  have hDeq : D w' = D Complex.I :=
    hd_left.symm.trans (hE_eq.deriv_eq.trans hd_right)
  have hw' : w' = (-Real.sqrt 3 / 2 : ℝ) • (1 : ℂ) + (-1 / 2 : ℝ) • Complex.I := by
    simp [w', Complex.real_smul]
  rw [hw', map_add, map_smul, map_smul, hD_one, smul_zero, zero_add, smul_eq_mul] at hDeq
  have hDI0 : D Complex.I = 0 := by linarith
  have hfin : (fun y : ℝ ↦ if hy : 0 < y then
      epsteinZeta s (UpperHalfPlane.mk (1 / 2 + Complex.I * y) (by simp [hy])) else 0) =ᶠ[𝓝 y₀]
      (fun y : ℝ ↦ E (γ y)) := by
    filter_upwards [eventually_gt_nhds hy₀] with y hy
    have him : 0 < (γ y).im := by simp [γ, hy]
    simp only [E, γ, hy, him, ↓reduceDIte]
  exact hfin.deriv_eq.trans (hd_right.trans hDI0)

end UpperHalfPlane

end
