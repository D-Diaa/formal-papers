module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smoothly Decaying Polynomial Weights on Euclidean Space

This module develops the basic algebraic, scaling, Peetre-type, integrability, and continuous
averaging properties of the smoothly decaying polynomial weights
$w_{r, R, x_0}(x) = (1 + \|x - x_0\| / R)^{-r}$ on finite-dimensional Euclidean space
$\mathbb{R}^d$, proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.hpPolyWt10`: the polynomial weight
  $w_{r, R, x_0}(x) = (1 + \|x - x_0\| / R)^{-r}$ on `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.MeasureTheory.hpPolyWtMass14`: the total unit-scale integral mass
  $\int_{\mathbb{R}^d} (1 + \|x\|)^{-r}\,dx$.

## Main results

* `PaperLib.MeasureTheory.hpPolyWt10_pos`, `PaperLib.MeasureTheory.hpPolyWt10_nonneg`,
  `PaperLib.MeasureTheory.hpPolyWt10_le_one`: positivity, nonnegativity, and unit upper bound.
* `PaperLib.MeasureTheory.polyWeight_symm`, `PaperLib.MeasureTheory.polyWeight_mul`,
  `PaperLib.MeasureTheory.polyWeight_rpow`: symmetry, exponent additivity, and power law.
* `PaperLib.MeasureTheory.polyWeight_antitone_exp`, `PaperLib.MeasureTheory.hpPolyWt10_mono_radius`,
  `PaperLib.MeasureTheory.polyWeight_radius_ratio_le`: exponent antitonicity, scale monotonicity,
  and two-radii comparison.
* `PaperLib.MeasureTheory.hpPolyWt10_peetre`, `PaperLib.MeasureTheory.polyWeight_peetre_le`:
  multiplicative and center-shifting forms of Peetre's inequality.
* `PaperLib.MeasureTheory.integrable_one_add_norm_euclid`,
  `PaperLib.MeasureTheory.hpPolyWtMass14_pos`, `PaperLib.MeasureTheory.integrable_polyWeight`,
  `PaperLib.MeasureTheory.integral_polyWeight`, `PaperLib.MeasureTheory.lintegral_hpPolyWt20`,
  `PaperLib.MeasureTheory.continuous_hpPolyWt21`,
  `PaperLib.MeasureTheory.lintegral_eq_avg_polyWeight`: integrability for $r > d$, strict
  positivity of the unit mass, exact $R^d$ integral scaling, joint continuity, and continuous
  averaging over spatial translations.

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ Decoupling Conjecture*, Ann. of Math. **182**
  (2015), no. 1, 351–389, doi:10.4007/annals.2015.182.1.9.
* J. Bourgain and C. Demeter, *A study guide for the $l^2$ decoupling theorem*, Chin. Ann. Math.
  Ser. B **38** (2017), no. 1, 173–200, doi:10.1007/s11401-016-1066-1.
* C. Demeter, *Fourier Restriction, Decoupling, and Applications*,
  Cambridge Stud. Adv. Math. **184**, Cambridge University Press, 2019,
  doi:10.1017/9781108584401.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Grad. Texts in Math. **249**, Springer, 2014,
  doi:10.1007/978-1-4939-1194-3.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Math. Ser. **43**, Princeton University Press, 1993,
  doi:10.1515/9781400883929.
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open scoped ENNReal

section PolyWeights

variable {d : ℕ}

/-- Smoothly decaying polynomial weight $w_{r, R, x_0}(x) = (1 + \|x - x_0\| / R)^{-r}$. -/
@[expose] noncomputable def hpPolyWt10 (r R : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖x - x₀‖ / R) ^ (-r)

/-- Unfolding identity for the polynomial weight `hpPolyWt10`. -/
lemma hpPolyWt10_def (r R : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    hpPolyWt10 r R x₀ x = (1 + ‖x - x₀‖ / R) ^ (-r) := rfl

/-- Strict positivity of the polynomial weight `hpPolyWt10 r R x₀ x` for `R > 0`. -/
lemma hpPolyWt10_pos {r R : ℝ} (hR : 0 < R) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    0 < hpPolyWt10 r R x₀ x :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Nonnegativity of the polynomial weight `hpPolyWt10 r R x₀ x` for `R > 0`. -/
lemma hpPolyWt10_nonneg {r R : ℝ} (hR : 0 < R) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ hpPolyWt10 r R x₀ x :=
  (hpPolyWt10_pos hR x₀ x).le

/-- Upper bound `hpPolyWt10 r R x₀ x ≤ 1` for `r ≥ 0` and `R > 0`. -/
lemma hpPolyWt10_le_one {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    hpPolyWt10 r R x₀ x ≤ 1 := by
  dsimp only [hpPolyWt10]
  rw [Real.rpow_neg (by positivity)]
  exact inv_le_one_of_one_le₀
    (Real.one_le_rpow (by linarith [div_nonneg (norm_nonneg (x - x₀)) hR.le]) hr)

/-- Symmetry of the polynomial weight in its two spatial arguments. -/
lemma polyWeight_symm (r R : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    hpPolyWt10 r R x₀ x = hpPolyWt10 r R x x₀ := by
  simp only [hpPolyWt10, norm_sub_rev]

/-- Multiplicative law in the decay exponent for `hpPolyWt10`. -/
lemma polyWeight_mul {r₁ r₂ R : ℝ} (hR : 0 < R) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    hpPolyWt10 r₁ R x₀ x * hpPolyWt10 r₂ R x₀ x = hpPolyWt10 (r₁ + r₂) R x₀ x := by
  dsimp only [hpPolyWt10]
  rw [← Real.rpow_add (by positivity), neg_add]

/-- Power law `(hpPolyWt10 r R x₀ x) ^ a = hpPolyWt10 (r * a) R x₀ x`. -/
lemma polyWeight_rpow {r a R : ℝ} (hR : 0 < R) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    (hpPolyWt10 r R x₀ x) ^ a = hpPolyWt10 (r * a) R x₀ x := by
  dsimp only [hpPolyWt10]
  rw [← Real.rpow_mul (by positivity), neg_mul]

/-- Antitonicity of `hpPolyWt10 r R x₀ x` in the decay exponent `r`. -/
lemma polyWeight_antitone_exp {r₁ r₂ R : ℝ} (hr : r₁ ≤ r₂) (hR : 0 < R)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    hpPolyWt10 r₂ R x₀ x ≤ hpPolyWt10 r₁ R x₀ x := by
  dsimp only [hpPolyWt10]
  exact Real.rpow_le_rpow_of_exponent_le
    (by linarith [div_nonneg (norm_nonneg (x - x₀)) hR.le]) (by linarith)

/-- Monotonicity of `hpPolyWt10 r R x₀ x` in the spatial scale `R` for `r ≥ 0`. -/
lemma hpPolyWt10_mono_radius {r R₁ R₂ : ℝ} (hr : 0 ≤ r) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    hpPolyWt10 r R₁ x₀ x ≤ hpPolyWt10 r R₂ x₀ x := by
  have hR₂ : 0 < R₂ := hR₁.trans_le hR
  dsimp only [hpPolyWt10]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  refine inv_anti₀ (by positivity) ?_
  gcongr

/-- Comparison of polynomial weights at two radii `0 < R₁ ≤ R₂` up to `(R₂ / R₁) ^ r`. -/
lemma polyWeight_radius_ratio_le {r R₁ R₂ : ℝ} (hr : 0 ≤ r) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    hpPolyWt10 r R₂ x₀ x ≤ (R₂ / R₁) ^ r * hpPolyWt10 r R₁ x₀ x := by
  have hR₂ : 0 < R₂ := hR₁.trans_le hR
  have hle : 1 + ‖x - x₀‖ / R₁ ≤ (R₂ / R₁) * (1 + ‖x - x₀‖ / R₂) := by
    have h1 : (1 : ℝ) ≤ R₂ / R₁ := (one_le_div hR₁).mpr hR
    have h2 : (R₂ / R₁) * (‖x - x₀‖ / R₂) = ‖x - x₀‖ / R₁ := by field_simp
    nlinarith
  have hpow : (1 + ‖x - x₀‖ / R₁) ^ r ≤ ((R₂ / R₁) * (1 + ‖x - x₀‖ / R₂)) ^ r :=
    Real.rpow_le_rpow (by positivity) hle hr
  rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
  dsimp only [hpPolyWt10]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  linarith

/-- Peetre's inequality in multiplicative form:
`hpPolyWt10 r R x y * hpPolyWt10 r R y z ≤ hpPolyWt10 r R x z`. -/
lemma hpPolyWt10_peetre {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    hpPolyWt10 r R x y * hpPolyWt10 r R y z ≤ hpPolyWt10 r R x z := by
  have htri : ‖z - x‖ ≤ ‖y - x‖ + ‖z - y‖ := by
    have hs : z - x = (y - x) + (z - y) := by abel
    rw [hs]; exact norm_add_le _ _
  have hprod : 1 + ‖z - x‖ / R ≤ (1 + ‖y - x‖ / R) * (1 + ‖z - y‖ / R) := by
    have hdiv : ‖z - x‖ / R ≤ ‖y - x‖ / R + ‖z - y‖ / R := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri hR.le
    nlinarith [div_nonneg (norm_nonneg (y - x)) hR.le, div_nonneg (norm_nonneg (z - y)) hR.le]
  dsimp only [hpPolyWt10]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), ← mul_inv, ← Real.mul_rpow (by positivity) (by positivity)]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hprod hr)

/-- Center-shifting form of Peetre's inequality for `hpPolyWt10`. -/
lemma polyWeight_peetre_le {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    hpPolyWt10 r R x z ≤ (1 + ‖x - y‖ / R) ^ r * hpPolyWt10 r R y z := by
  have hp := hpPolyWt10_peetre hr hR y x z
  rw [polyWeight_symm r R y x] at hp
  dsimp only [hpPolyWt10] at hp ⊢
  rw [Real.rpow_neg (by positivity)] at hp
  have hpos : 0 < (1 + ‖x - y‖ / R) ^ r := by positivity
  calc (1 + ‖z - x‖ / R) ^ (-r)
      = (1 + ‖x - y‖ / R) ^ r * ((1 + ‖x - y‖ / R) ^ r)⁻¹ *
          (1 + ‖z - x‖ / R) ^ (-r) := by
        rw [mul_inv_cancel₀ hpos.ne', one_mul]
    _ = (1 + ‖x - y‖ / R) ^ r *
          (((1 + ‖x - y‖ / R) ^ r)⁻¹ * (1 + ‖z - x‖ / R) ^ (-r)) := by
        ring
    _ ≤ (1 + ‖x - y‖ / R) ^ r * (1 + ‖z - y‖ / R) ^ (-r) := by
        gcongr
        simpa [norm_sub_rev] using hp

/-- Total integral mass $\int_{\mathbb{R}^d} (1 + \|x\|)^{-r}\,dx$ of the unit polynomial
weight. -/
@[expose] noncomputable def hpPolyWtMass14 (d : ℕ) (r : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖) ^ (-r)

/-- Integrability of `x ↦ (1 + ‖x‖) ^ (-r)` on `ℝ^d` whenever `d < r`. -/
lemma integrable_one_add_norm_euclid {r : ℝ} (hr : (d : ℝ) < r) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖) ^ (-r)) volume := by
  apply integrable_one_add_norm
  simpa [finrank_euclideanSpace_fin] using hr

/-- Strict positivity of the unit polynomial weight mass `hpPolyWtMass14 d r` for `d < r`. -/
lemma hpPolyWtMass14_pos {r : ℝ} (hr : (d : ℝ) < r) : 0 < hpPolyWtMass14 d r := by
  have hint := integrable_one_add_norm_euclid (d := d) hr
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖) ^ (-r)) := by
    refine Continuous.rpow (continuous_const.add continuous_norm) continuous_const ?_
    intro x; left; positivity
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun x ↦ Real.rpow_nonneg (by positivity) _)
    (x := 0) (by positivity)

/-- Integrability of the scaled polynomial weight `hpPolyWt10 r R x₀` for `d < r` and `R > 0`. -/
lemma integrable_polyWeight {r R : ℝ} (hr : (d : ℝ) < r) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (hpPolyWt10 r R x₀) volume := by
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖R⁻¹ • x‖) ^ (-r)) volume :=
    (integrable_one_add_norm_euclid (d := d) hr).comp_smul (inv_ne_zero hR.ne')
  have h2 := h1.comp_sub_right x₀
  refine h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [hpPolyWt10, norm_smul, abs_of_pos hR, div_eq_inv_mul]

/-- Exact Lebesgue integral scaling `∫ x, hpPolyWt10 r R x₀ x = R ^ d * hpPolyWtMass14 d r`. -/
lemma integral_polyWeight {r R : ℝ} (_hr : (d : ℝ) < r) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), hpPolyWt10 r R x₀ x = R ^ d * hpPolyWtMass14 d r := by
  have hsub : ∫ x : EuclideanSpace ℝ (Fin d), hpPolyWt10 r R x₀ x =
      ∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖R⁻¹ • x‖) ^ (-r) := by
    rw [← integral_sub_right_eq_self (fun x ↦ (1 + ‖R⁻¹ • x‖) ^ (-r)) x₀]
    congr 1 with x
    simp [hpPolyWt10, norm_smul, abs_of_pos hR, div_eq_inv_mul]
  rw [hsub, Measure.integral_comp_inv_smul volume (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖x‖) ^ (-r)) R]
  simp [hpPolyWtMass14, abs_of_pos hR]

/-- Exact `ENNReal` lower-integral scaling of `hpPolyWt10 r R x₀`. -/
lemma lintegral_hpPolyWt20 {r R : ℝ} (hr : (d : ℝ) < r) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (hpPolyWt10 r R x₀ x) =
      ENNReal.ofReal (R ^ d * hpPolyWtMass14 d r) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_polyWeight hr hR x₀)
    (Filter.Eventually.of_forall fun x ↦ hpPolyWt10_nonneg hR x₀ x), integral_polyWeight hr hR]

/-- Joint continuity of `(x₀, x) ↦ hpPolyWt10 r R x₀ x` for `R > 0`. -/
@[fun_prop]
lemma continuous_hpPolyWt21 {r R : ℝ} (hR : 0 < R) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      hpPolyWt10 r R p.1 p.2) := by
  dsimp only [hpPolyWt10]
  refine Continuous.rpow (continuous_const.add
    ((continuous_snd.sub continuous_fst).norm.div_const R)) continuous_const ?_
  intro p; left; positivity

/-- Continuous averaging identity: integrating `∫⁻ x, g x * hpPolyWt10 r R y x` over `y ∈ ℝ^d`
recovers `(R^d * hpPolyWtMass14 d r) * ∫⁻ x, g x` identically. -/
theorem lintegral_eq_avg_polyWeight {r R : ℝ} (hr : (d : ℝ) < r) (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∫⁻ x : EuclideanSpace ℝ (Fin d), g x * ENNReal.ofReal (hpPolyWt10 r R y x)) =
      ENNReal.ofReal (R ^ d * hpPolyWtMass14 d r) * ∫⁻ x : EuclideanSpace ℝ (Fin d), g x := by
  have hm : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.2 * ENNReal.ofReal (hpPolyWt10 r R p.1 p.2)) (volume.prod volume) :=
    hg.comp_snd.mul
      (ENNReal.continuous_ofReal.comp (continuous_hpPolyWt21 hR)).measurable.aemeasurable
  rw [lintegral_lintegral_swap hm]
  calc ∫⁻ x, ∫⁻ y, g x * ENNReal.ofReal (hpPolyWt10 r R y x)
      = ∫⁻ x, g x * ∫⁻ y, ENNReal.ofReal (hpPolyWt10 r R x y) := by
        refine lintegral_congr fun x ↦ ?_
        have hsym : (fun y ↦ g x * ENNReal.ofReal (hpPolyWt10 r R y x)) =
            fun y ↦ g x * ENNReal.ofReal (hpPolyWt10 r R x y) := by
          ext y; rw [polyWeight_symm]
        rw [hsym]
        exact lintegral_const_mul'' (g x)
          (ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR).comp
            (continuous_const.prodMk continuous_id))).measurable.aemeasurable
    _ = ∫⁻ x, g x * ENNReal.ofReal (R ^ d * hpPolyWtMass14 d r) := by
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_hpPolyWt20 hr hR x]
    _ = ENNReal.ofReal (R ^ d * hpPolyWtMass14 d r) * ∫⁻ x, g x := by
        rw [lintegral_mul_const'' _ hg, mul_comm]

end PolyWeights

end PaperLib.MeasureTheory
